# Verification

[Project overview](../README.md) · [Paper to Lean](Results.md) · [Proof guide](README.md)

## Which paper is indexed?

This library accompanies Dantong Li’s *The One and the Many: Polynomial-Time Shadow Tomography*. The index follows the 73-page arXiv submission from December 2026. Its source archive has SHA-256 digest

```text
e6e1fd1b64da49b616e507aa223f2ee6c670415d5fce88c2ab62c9574d864e6f
```

The digest identifies the submitted archive. A new tarball made from the same files can have a different digest.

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
