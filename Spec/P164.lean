module

public import Mathlib

@[expose] public section

/-!
# Problem 164 of the Scottish Book (permissible steps)

Definitions and statements of Section 2 of M. Rajzer, *Solutions to Ulam's problems 164
and 165 from the Scottish Book*.

A finite set `X ⊆ [0,1]` is a `Finset ℝ`; the transformation `T : X → X` is a function
`T : ℝ → ℝ` that maps `X` into itself (its values off `X` play no role).
A permissible path of length `ℓ` is a sequence `γ 0, γ 1, …, γ ℓ` (the values `γ i` for
`i > ℓ` are irrelevant); its displacement is `|γ ℓ - γ 0|`.
-/

namespace Ulam.P164

/-- `z` is an immediate predecessor or an immediate successor of `y` in the natural order of
`X`: `z ∈ X`, `z ≠ y`, and no element of `X` lies strictly between `y` and `z`. -/
def IsImmediateNeighbor (X : Finset ℝ) (y z : ℝ) : Prop :=
  z ∈ X ∧ ((z < y ∧ ∀ w ∈ X, ¬ (z < w ∧ w < y)) ∨ (y < z ∧ ∀ w ∈ X, ¬ (y < w ∧ w < z)))

/-- A permissible step from `p` leads to `T p` or to an immediate predecessor or successor of
`T p` in `X`. -/
def PermissibleStep (X : Finset ℝ) (T : ℝ → ℝ) (p q : ℝ) : Prop :=
  q = T p ∨ IsImmediateNeighbor X (T p) q

/-- `γ 0, …, γ ℓ` is a permissible path of length `ℓ`: it starts in `X` and each of its `ℓ`
steps is permissible. -/
def IsPermissiblePath (X : Finset ℝ) (T : ℝ → ℝ) (γ : ℕ → ℝ) (ℓ : ℕ) : Prop :=
  γ 0 ∈ X ∧ ∀ i < ℓ, PermissibleStep X T (γ i) (γ (i + 1))

/-- The escape time `τ(X,T)`: the least `ℓ` such that some permissible path of length `ℓ` has
displacement at least `1/3`, and `⊤` (= `∞`) if there is no such path. -/
noncomputable def escapeTime (X : Finset ℝ) (T : ℝ → ℝ) : ℕ∞ :=
  ⨅ (ℓ : ℕ) (_ : ∃ γ : ℕ → ℝ, IsPermissiblePath X T γ ℓ ∧ 1 / 3 ≤ |γ ℓ - γ 0|), (ℓ : ℕ∞)

/-- Some permissible path of length at most `m` has displacement at least `1/3`. -/
def CanEscapeWithin (X : Finset ℝ) (T : ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ (γ : ℕ → ℝ) (ℓ : ℕ), ℓ ≤ m ∧ IsPermissiblePath X T γ ℓ ∧ 1 / 3 ≤ |γ ℓ - γ 0|

/-- The hypotheses of Problem 164: `X ⊆ [0,1]` finite with `0, 1 ∈ X`, `T` maps `X` into `X`,
`ε > 0`, and condition (1): `|T p - p| > ε` for every `p ∈ X`. -/
def IsUlamSystem (X : Finset ℝ) (T : ℝ → ℝ) (ε : ℝ) : Prop :=
  (∀ p ∈ X, p ∈ Set.Icc (0 : ℝ) 1) ∧ (0 : ℝ) ∈ X ∧ (1 : ℝ) ∈ X ∧ (∀ p ∈ X, T p ∈ X) ∧
    0 < ε ∧ ∀ p ∈ X, ε < |T p - p|

/-- `X` is an equally spaced grid in `[0,1]` containing `0` and `1`:
`X = {j/N : 0 ≤ j ≤ N}` for some `N ≥ 1`. -/
def IsEquallySpacedGrid (X : Finset ℝ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ X = (Finset.range (N + 1)).image (fun j : ℕ => (j : ℝ) / N)

/-- `T` is a fixed-point-free involution of `X`. -/
def IsFixedPointFreeInvolution (X : Finset ℝ) (T : ℝ → ℝ) : Prop :=
  (∀ p ∈ X, T p ∈ X) ∧ (∀ p ∈ X, T (T p) = p) ∧ ∀ p ∈ X, T p ≠ p

/-- Ulam's question (Problem 164): is there an absolute constant `k > 0` such that for every
system satisfying (1), some starting point can reach distance at least `1/3` within
`⌊k/ε⌋` permissible steps? -/
def UlamQuestion164 : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ (X : Finset ℝ) (T : ℝ → ℝ) (ε : ℝ), IsUlamSystem X T ε →
    CanEscapeWithin X T ⌊k / ε⌋₊

end Ulam.P164

end
