module

public import Spec.P164

@[expose] public section

/-!
# Problem 164: statements (Proposition 1, Theorem 2, Proposition 3 and corollaries)
-/

namespace Ulam.P164

/-- **Proposition 1.** There are `X, T, ε` satisfying (1) with `τ(X,T) = ∞`. -/
def Prop1Statement : Prop :=
  ∃ (X : Finset ℝ) (T : ℝ → ℝ) (ε : ℝ), IsUlamSystem X T ε ∧ escapeTime X T = ⊤

/-- **Theorem 2.** For every integer `M ≥ 1` there are an equally spaced grid `X_M ⊆ [0,1]`
with `0, 1 ∈ X_M` and `|X_M| = 40(M+1)`, and a fixed-point-free involution `T_M` of `X_M`, such
that (1) `|T_M p - p| > 1/40` for all `p ∈ X_M` (so the system satisfies (1) with `ε = 1/40`);
(2) every permissible path of length at most `M + 1` has displacement `< 1/5`;
(3) `τ(X_M, T_M) ≥ 2M + 3 = |X_M|/20 + 1`. -/
def Thm2Statement : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ (X : Finset ℝ) (T : ℝ → ℝ),
    IsEquallySpacedGrid X ∧ X.card = 40 * (M + 1) ∧ IsFixedPointFreeInvolution X T ∧
    IsUlamSystem X T (1 / 40) ∧
    (∀ p ∈ X, 1 / 40 < |T p - p|) ∧
    (∀ (γ : ℕ → ℝ) (ℓ : ℕ), ℓ ≤ M + 1 → IsPermissiblePath X T γ ℓ → |γ ℓ - γ 0| < 1 / 5) ∧
    ((2 * M + 3 : ℕ) : ℕ∞) ≤ escapeTime X T ∧ 2 * M + 3 = X.card / 20 + 1

/-- **Negative answer to Problem 164** (consequence of Theorem 2): no absolute constant `k`
exists, even if `T² = id` without fixed points, `X` is an equally spaced grid and `ε = 1/40` is
fixed. For every `k > 0` there is such a system in which no permissible path of length at most
`⌊k/ε⌋ = ⌊40k⌋` reaches distance `1/3`. In particular Ulam's question has a negative answer. -/
def NegativeAnswerStatement : Prop :=
  (∀ k : ℝ, 0 < k → ∃ (X : Finset ℝ) (T : ℝ → ℝ),
      IsEquallySpacedGrid X ∧ IsFixedPointFreeInvolution X T ∧ IsUlamSystem X T (1 / 40) ∧
      ¬ CanEscapeWithin X T ⌊k / (1 / 40)⌋₊) ∧
    ¬ UlamQuestion164

/-- **Proposition 3.** For every finite `X ⊆ [0,1]` containing `0, 1` and every permutation `T`
of `X`, the directed graph of permissible steps is strongly connected (any point reaches any
other along a permissible path of length at most `|X| - 1`), and every starting point admits an
escape path (displacement at least `1/3`) of length at most `|X| - 1`. No displacement
condition (1) is assumed. -/
def Prop3Statement : Prop :=
  ∀ (X : Finset ℝ) (T : ℝ → ℝ), (∀ p ∈ X, p ∈ Set.Icc (0 : ℝ) 1) → (0 : ℝ) ∈ X → (1 : ℝ) ∈ X →
    Set.BijOn T X X →
    (∀ p ∈ X, ∀ q ∈ X, ∃ (γ : ℕ → ℝ) (ℓ : ℕ),
        ℓ ≤ X.card - 1 ∧ IsPermissiblePath X T γ ℓ ∧ γ 0 = p ∧ γ ℓ = q) ∧
    (∀ p ∈ X, ∃ (γ : ℕ → ℝ) (ℓ : ℕ),
        ℓ ≤ X.card - 1 ∧ IsPermissiblePath X T γ ℓ ∧ γ 0 = p ∧ 1 / 3 ≤ |γ ℓ - γ 0|)

/-- **Sharpness of the linear order** (Theorem 2 with Proposition 3): every permutation `T` of
such an `X` has `τ(X,T) ≤ |X| - 1`, and for every `M ≥ 1` the family of Theorem 2 (equally
spaced, fixed-point-free involution, `ε = 1/40`, `n_M = |X_M| = 40(M+1)`) satisfies
`n_M/20 + 1 ≤ τ(X_M, T_M) ≤ n_M - 1`. -/
def SharpOrderStatement : Prop :=
  (∀ (X : Finset ℝ) (T : ℝ → ℝ), (∀ p ∈ X, p ∈ Set.Icc (0 : ℝ) 1) → (0 : ℝ) ∈ X →
      (1 : ℝ) ∈ X → Set.BijOn T X X → escapeTime X T ≤ ((X.card - 1 : ℕ) : ℕ∞)) ∧
  ∀ M : ℕ, 1 ≤ M → ∃ (X : Finset ℝ) (T : ℝ → ℝ),
    IsEquallySpacedGrid X ∧ X.card = 40 * (M + 1) ∧ IsFixedPointFreeInvolution X T ∧
    IsUlamSystem X T (1 / 40) ∧
    ((X.card / 20 + 1 : ℕ) : ℕ∞) ≤ escapeTime X T ∧ escapeTime X T ≤ ((X.card - 1 : ℕ) : ℕ∞)

end Ulam.P164

end
