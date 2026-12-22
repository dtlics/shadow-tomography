# Verification

[Project overview](../README.md) · [Paper to Lean](Results.md) · [Proof guide](README.md)

## Which paper is indexed?

This library accompanies Dantong Li’s *The One and the Many: Polynomial-Time Shadow Tomography*, [arXiv:2612.32995v1](https://arxiv.org/abs/2612.32995v1). All page references in the [index](Results.md) refer to the [73-page PDF](https://arxiv.org/pdf/2612.32995v1).

The arXiv source download and the original submitted archive have 46 files in common. Their SHA-256 digests agree for every shared file, including every TeX source. The submitted archive contains `main.bbl` and the arXiv download contains `00README.json` in its place. The extracted text agrees page by page after removing whitespace and the arXiv stamp on page 1.

| File | SHA-256 |
| --- | --- |
| [arXiv v1 source](https://arxiv.org/src/2612.32995v1) | `f400256829cabe4ab99e91d5933cb031b2f3f8fada740ea96175fc999981ca83` |
| [arXiv v1 PDF](https://arxiv.org/pdf/2612.32995v1) | `fa2695e94ff84bf03c2a05ca35ab2918af8ac5969068bf2b462ada7ff7cedfab` |
| Original submitted source archive | `e6e1fd1b64da49b616e507aa223f2ee6c670415d5fce88c2ab62c9574d864e6f` |

The file hashes identify the downloads checked on 22 December 2026. Repackaging or regenerating a file can change its digest.

## Checked revision

The [21 December 2026 proof revision](https://github.com/dtlics/shadow-tomography/tree/78752dcd43ae2c21dcc3f9626cd3d245d677608c) built with Lean 4.35.0 and the pinned dependencies. Both [main statements](../MainTheorems.lean) passed, along with all 332 checks in the [paper index](../Paper.lean). Some declarations occur in more than one place in the index.

| Check | Result |
| --- | --- |
| Distinct indexed declarations | 303 |
| Project declarations inspected, including generated constants | 77,397 |
| Unexpected axioms | 0 |
| Modules replayed against their imports | 989 of 989 |
| Build errors | 0 |

The module count includes the aggregate import `WUP.lean`. The build emitted nonfatal warnings, including suggestions about Lean’s module system, unused arguments and deprecated names. The replayed object files were checked against the final build by SHA-256.

## Release v1.0.0

The [release](https://github.com/dtlics/shadow-tomography/releases/tag/v1.0.0) uses exactly the Lean sources, verification scripts, toolchain and dependency pins of the checked revision. The only change to the Lake configuration is the package version. On 22 December 2026 a separate cluster workspace used the existing build cache to run `lake build` and `lake env python3 scripts/verify.py` again. All 989 compiled module digests matched the objects replayed on 21 December.

The [evidence archive](https://github.com/dtlics/shadow-tomography/releases/download/v1.0.0/Shadow-Tomography-v1.0.0-evidence.zip) contains the build and check logs, the replay record, the list of source hashes and the paper-to-Lean index. To verify the release downloads, save the three artifacts and [SHA256SUMS](https://github.com/dtlics/shadow-tomography/releases/download/v1.0.0/SHA256SUMS) in the same directory. Then run the following command.

```sh
sha256sum -c SHA256SUMS
```

## Reproduce the checks

Start from the repository root with [elan](https://lean-lang.org/install/) available. [The toolchain](../lean-toolchain) pins Lean 4.35.0. The [Lake manifest](../lake-manifest.json) pins the dependency graph, including [Physlib](https://github.com/leanprover-community/physlib/tree/20806447fa2826cefef52789ddff124ecf618c98) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

```sh
lake exe cache get
lake build
lake env lean MainTheorems.lean
```

[MainTheorems.lean](../MainTheorems.lean) prints the types and axiom dependencies of both main theorems. [Paper.lean](../Paper.lean) groups the formal statements by the paper’s numbering. Open it in a Lean editor or run `lake env lean Paper.lean` to print the types.

For all project declarations, run the following after the build. The script uses Python 3.9 or later and only its standard library.

```sh
lake env python3 scripts/verify.py
```

The [driver](../scripts/verify.py) checks both entry files, compares imported modules with the source tree and runs the [axiom inventory](../checks/Axioms.lean). This includes private and generated constants. A declared project axiom or any dependency outside `propext`, `Classical.choice` and `Quot.sound` fails the check. This also catches proofs depending on `sorryAx`.

## Replay the proofs

```sh
lake env python3 scripts/verify.py --replay --jobs 4
```

This repeats the preceding checks and runs [LeanChecker](../checks/Replay.lean) on every project module in a fresh process, relative to its imports. The default is one replay at a time. Increase `--jobs` only when there is enough memory for concurrent Lean processes. The replay scope is the project itself. The pinned dependencies are imported.

## Scope

Lean checks the formal definitions and the proofs of the propositions that use them. The [index](Results.md) explains how to read those propositions against the manuscript. That correspondence requires mathematical judgment. The resource statements refer to the formal input, circuit and bit-cost models.

For example, [E.3](pauli.md#proposition-e3) records the precise position allocation used in the ideal proof. [H.3](general.md#proposition-h3) explains the level schedule. [I.1](bounds.md#lemma-i1) uses Mathlib’s relative entropy for both the finite measurement and the stopped transcript. The [noisy-averages comparison](arguments.md#noisy-averages) retains the cited statistical guarantee as a hypothesis. Results quoted from earlier papers are not part of the proof inventory.
