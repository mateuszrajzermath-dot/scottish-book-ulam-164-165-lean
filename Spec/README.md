# Formal specification — Ulam's Problems 164 and 165

This directory contains the public definitions and statement specifications
for Mateusz Rajzer's preprint *Solutions to Ulam's Problems 164 and 165
from the Scottish Book* (2026).

- `P164.lean` defines permissible steps, paths, escape time, the
  admissible systems, equally spaced grids and fixed-point-free
  involutions, and Ulam's question.
- `P164Statements.lean` contains five result specifications.
- `P165.lean` defines the forward and inverse Lipschitz constants,
  objective, greedy choices and sequences, continuous injective
  extensions, and the explicit circle and ball data.
- `P165Statements.lean` contains thirteen result specifications,
  including the existence of dense rational continuations and greedy
  sequences.

The first input has index zero. The smooth diffeomorphism of the closed
ball is represented by a global smooth diffeomorphism of Euclidean space
that maps the closed ball onto itself and equals the identity near and
outside its boundary. Cyclic orientation on the circle is expressed
using the sign of a two-dimensional determinant.

The proofs are in the companion `Proofs/` directory.
The root `Audit.lean` checks the proof declarations against these
specifications and reports their axiom dependencies.

See the [project README](../README.md) for the full verification
record, build commands and precise scope. There is no need to change
the Lake configuration to build the specifications separately:
`lake build Spec` suffices.
