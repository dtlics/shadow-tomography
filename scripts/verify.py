"""Check the built library. Run with lake env python3 scripts/verify.py."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / ".lake/build/lib/lean"


def require(test, message):
    if not test:
        raise RuntimeError(message)


def modules():
    sources = [ROOT / "WUP.lean", *(ROOT / "WUP").rglob("*.lean")]
    return {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sources}


def lean(file, **variables):
    process = subprocess.run(
        ["lean", "-j1", "-s", "16384", file],
        cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1", **variables),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
    )
    if process.returncode:
        raise RuntimeError(f"{file} {variables}\n{process.stdout[-8000:]}")
    return process.stdout


def inventory(expected):
    output = lean("checks/Axioms.lean")
    loaded = set(re.findall(r"^MODULE (\S+) \d+$", output, re.M))
    require(loaded == expected, f"Source/import mismatch: {sorted(loaded ^ expected)}")
    result = re.search(
        r"^ALL_MODULES (\d+) CONSTANTS (\d+) THEOREMS (\d+) VIOLATIONS 0$", output, re.M
    )
    require(result and int(result[1]) == len(expected), "Incomplete axiom report")
    print(result[0], flush=True)


def replay(module):
    output = lean("checks/Replay.lean", WUP_REPLAY_TARGET=module)
    require("CHECKED " + module in output.splitlines(), f"Replay failed for {module}")
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay each project module")
    parser.add_argument("--jobs", type=int, default=1, help="maximum parallel replays")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    expected = modules()
    objects = {m: LIB.joinpath(*m.split(".")).with_suffix(".olean") for m in expected}
    missing = [m for m, p in objects.items() if not p.is_file()]
    require(not missing, f"Run lake build first. Missing {len(missing)} compiled modules.")
    for file in ["MainTheorems.lean", "Paper.lean"]:
        lean(file)
        print("Checked", file, flush=True)
    inventory(expected)
    if args.replay:
        # Start large modules early. Each replay gets its own Lean process.
        ordered = sorted(objects, key=lambda m: (-objects[m].stat().st_size, m))
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks = [pool.submit(replay, name) for name in ordered]
            for count, task in enumerate(concurrent.futures.as_completed(tasks), 1):
                print(f"[{count}/{len(tasks)}] CHECKED {task.result()}", flush=True)


if __name__ == "__main__":
    main()
