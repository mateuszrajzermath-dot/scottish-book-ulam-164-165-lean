# Solutions to Ulam's Problems 164 and 165 from the Scottish Book — Lean 4 Formalization

This project accompanies Mateusz Rajzer's preprint,
*Solutions to Ulam's Problems 164 and 165 from the Scottish Book* (2026).
The manuscript is included as
[Scottish_Book_Ulam_164_165.pdf](Scottish_Book_Ulam_164_165.pdf).

The formalization proves negative answers to both problems. For Problem 164,
the construction works even for fixed-point-free involutions on equally
spaced grids, and gives an order-sharp linear bound on the worst-case escape
time among permutations. For Problem 165, explicit rational initial data
extend to smooth diffeomorphisms, but every greedy minimizer at a specified
step destroys extendability to a continuous injection. The Lipschitz
objectives then diverge along any dense rational continuation.

## Requirements

- Lean 4 version `v4.37.0-rc2` (see `lean-toolchain`).
- Mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`.
- Lake and Git.

The dependency revisions are pinned in `lakefile.toml` and
`lake-manifest.json`.

## Build and verification

Run from the root of this project:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v Spec Proofs Audit
```

On machines with limited memory, reduce parallelism before building
(PowerShell: `$env:LEAN_NUM_THREADS = "2"`; POSIX shell:
`export LEAN_NUM_THREADS=2`).

The default Lake targets are `Spec`, `Proofs` and `Audit`.
The audit checks the types of the 18 result declarations against their
specifications and prints the axiom dependencies of those declarations
and three additional topological theorems.

## Project structure

| Path | Contents |
| --- | --- |
| `Spec/P164.lean` | Permissible steps, finite grids, involutions and escape time |
| `Spec/P164Statements.lean` | Five statements for Problem 164 |
| `Spec/P165.lean` | Lipschitz objectives, greedy choices, continuations and explicit data |
| `Spec/P165Statements.lean` | Thirteen statements for Problem 165 |
| `Proofs/P164/` | Finite counterexample, grid construction and sharp escape-time bounds |
| `Proofs/P165/General/` | Existence of minimizers and extensions of bounded bi-Lipschitz assignments |
| `Proofs/P165/CircleDiffeo/` | Smooth diffeomorphisms of the circle |
| `Proofs/P165/CircleGreedy/` | Critical fourth step, cyclic-order obstruction and robustness |
| `Proofs/P165/BallDiffeo/` | Compactly supported smooth diffeomorphisms |
| `Proofs/P165/BallGreedy/` | Critical third step in the closed ball |
| `Proofs/P165/Continuations/` | Existence of dense rational continuations and greedy sequences |
| `Proofs/Topology/` | Smooth no-retraction theorem, Brouwer fixed point theorem and local invariance of domain |
| `Proofs/Final.lean` | Divergence and final assembly |
| `Audit.lean` | Type checks and axiom-dependency report |
| `verification/` | Local verification logs |

## Formalized results

### Problem 164

All declarations below are in the namespace `Ulam.P164`.

| Manuscript result | Declaration |
| --- | --- |
| Proposition 1: infinite escape time without bijectivity | `prop1` |
| Theorem 2: fixed-point-free involution on an equally spaced grid | `thm2` |
| Negative answer to the original question | `negativeAnswer` |
| Proposition 3: strong connectivity and escape for permutations | `prop3` |
| Sharp linear order of the worst-case escape time | `sharpOrder` |

### Problem 165

All declarations below are in the namespace `Ulam.P165`.

| Manuscript result | Declaration |
| --- | --- |
| Existence of minimizing choices | `minimizersExist` |
| Bounded objectives imply a unique bi-Lipschitz extension | `boundedExtends` |
| Theorem 4: rational data and orientation-reversing smooth diffeomorphism | `thm4Diffeo` |
| Theorem 4: every greedy minimizer destroys extendability | `thm4GreedyStep` |
| Theorem 4: divergence for all greedy sequences along every dense rational continuation | `thm4Divergence` |
| Remark 5: robustness under inexact minimization | `remark5Robust` |
| Remark 5: orientation-preserving variant | `remark5Orientation` |
| Existence of a dense rational continuation and greedy sequence on the circle | `circleContinuationExists` |
| Theorem 6: rational data and smooth diffeomorphism of the closed ball | `thm6Diffeo` |
| Theorem 6: every greedy minimizer lies on the boundary | `thm6GreedyStep` |
| Theorem 6: a continuous injection of the ball cannot map an interior point to its boundary | `thm6NoInteriorToBoundary` |
| Theorem 6: nonextendability and divergence for all greedy sequences along every dense rational continuation | `thm6Divergence` |
| Existence of a dense rational continuation and greedy sequence on the ball | `ballContinuationExists` |

The existence results explicitly establish that the hypotheses of the
divergence statements can be satisfied.

### Additional topological theorems

The following declarations, in the `Ulam.InvDom` namespace, are proved
within the project using Mathlib rather than assumed:

| Theorem | Declaration |
| --- | --- |
| Smooth no-retraction theorem for the closed unit ball | `no_C1_retraction` |
| Brouwer fixed point theorem for the closed Euclidean unit ball | `brouwer` |
| Local invariance of domain at the center of the closed unit ball | `image_closedBall_mem_nhds` |

The local invariance statement is the form required to show that a
continuous injection of a closed ball into itself sends interior points
to interior points. The proof follows the strategy of deriving local
invariance of domain from Brouwer's fixed point theorem; see
[Terence Tao's discussion of these theorems](https://terrytao.wordpress.com/2011/06/13/brouwers-fixed-point-and-invariance-of-domain-theorems-and-hilberts-fifth-problem/).

## Verification record

Verification was performed on Windows on 20 December 2026.

- The local build completed successfully with exit status zero.
- The axiom report contains 21 distinct declarations: the 18 results of the
  paper and three additional topological theorems.
- All 21 declarations depend only on `propext`, `Classical.choice`
  and `Quot.sound`.
- No audited declaration depends on `sorryAx`, generated `native_decide`
  axioms, or user-declared axioms.
- The full `leanchecker` replay returned exit status zero and lists exactly
  the 39 source modules: 33 in `Proofs` (including its root module), 5 in
  `Spec` (including its root module), and `Audit`. Each appears once.
- The project contains 4,483 lines of Lean source, excluding dependencies.

The full replay uses Lean's own kernel and is an additional check of the
compiled environments, not verification by a different proof assistant.

## Scope of the formalization

The formal statements use zero-based sequence indices. The escape time
takes values in the extended natural numbers, including infinity.
For Problem 165 the minimization is over the entire circle or closed
ball, not restricted to rational images; rationality is imposed on the
input sequences and the specified finite data. The closed-ball result
is stated in every positive finite dimension.

Smooth circle diffeomorphisms are constructed by inversion and reflection,
while the ball diffeomorphisms are built from smooth, compactly supported
small translations. These constructions differ from the proofs in the
manuscript, but establish the required existence statements. The
orientation of the circle is expressed by the signed determinant of
triples in cyclic order.

The verification concerns the mathematical statements in the specification,
not the historical question of priority.

## Citation

Mateusz Rajzer, *Solutions to Ulam's Problems 164 and 165 from the
Scottish Book*, preprint, 2026.
[DOI: 10.5281/zenodo.25448935](https://doi.org/10.5281/zenodo.25448935).

## Acknowledgements and AI assistance

The Lean formalization was generated with the assistance of Aristotle
(Harmonic). ChatGPT assisted with reviewing the formal statements,
organizing the verification procedure and preparing the accompanying
documentation. The author takes responsibility for the mathematical
content and the correspondence between the formal statements and the
preprint.

## License

The Lean source code is licensed under the [Apache License 2.0](LICENSE).
The manuscript PDF retains its Zenodo license.
See [NOTICE](NOTICE).

