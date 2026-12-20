module

public import Mathlib

@[expose] public section

/-!
# Problem 165 of the Scottish Book (greedy bi-Lipschitz extension): definitions

Definitions of Section 3 of M. Rajzer, *Solutions to Ulam's problems 164 and 165 from the
Scottish Book*. Points live in the Euclidean space `ℝ^d = EuclideanSpace ℝ (Fin d)`.

Indexing: the paper's points `p₁, p₂, …` and images `q₁, q₂, …` are the values
`p 0, p 1, …` and `q 0, q 1, …` of sequences `p q : ℕ → ℝ^d`. The paper's constants
`L_n`, `L'_n` (computed from the first `n` pairs) are `forwardLip p q n`, `inverseLip p q n`.
-/

namespace Ulam.P165

open Metric

/-- The forward Lipschitz constant `L_n = max_{i<j≤n} ‖qᵢ - qⱼ‖ / ‖pᵢ - pⱼ‖` of the first `n`
pairs (indices `0, …, n-1`). For `n ≤ 1` the value is `0`. -/
noncomputable def forwardLip {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  ⨆ (i : Fin n) (j : Fin n), if i < j then ‖q i - q j‖ / ‖p i - p j‖ else 0

/-- The inverse Lipschitz constant `L'_n = max_{i<j≤n} ‖pᵢ - pⱼ‖ / ‖qᵢ - qⱼ‖`. -/
noncomputable def inverseLip {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  forwardLip q p n

/-- Ulam's objective (3): `L_n + L'_n`. -/
noncomputable def objective {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  forwardLip p q n + inverseLip p q n

/-- A point with rational coordinates. -/
def IsRationalPoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : Fin d, ∃ r : ℚ, x k = r

/-- `q n` is a greedy choice at step `n` (the image of the `(n+1)`-st point `p n`, with
`q 0, …, q (n-1)` already fixed): `q n ∈ K`, it differs from all previous images, and it
minimizes `L_{n+1} + L'_{n+1}` over all `x ∈ K` different from the previous images. -/
def IsGreedyChoice {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Prop :=
  q n ∈ K ∧ (∀ i < n, q n ≠ q i) ∧
    ∀ x ∈ K, (∀ i < n, x ≠ q i) → objective p q (n + 1) ≤ objective p (Function.update q n x) (n + 1)

/-- After the first `N` prescribed images, every subsequent image is a greedy choice
(ties may be broken arbitrarily: any minimizer is allowed). -/
def IsGreedySequence {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (p q : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → IsGreedyChoice K p q n

/-- `F` is a continuous injection of `K` into itself (given as a map of the ambient space whose
restriction to `K` is continuous, maps `K` into `K` and is injective on `K`). -/
def IsContinuousInjectionOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn F K ∧ Set.MapsTo F K K ∧ Set.InjOn F K

/-- The assignment `p i ↦ q i` (`i < n`) extends to a continuous injection `K → K`. -/
def ExtendsToContinuousInjection {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Prop :=
  ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    IsContinuousInjectionOn K F ∧ ∀ i < n, F (p i) = q i

/-- The unit circle `S¹ ⊆ ℝ²`. -/
noncomputable abbrev circle : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1

/-- The closed unit ball `B^d ⊆ ℝ^d`. -/
noncomputable abbrev ball (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 1

/-- The determinant `det(u, v) = u₁v₂ - u₂v₁` in `ℝ²`; for three points `a, b, c` of the circle,
`det(b - a, c - a) > 0` means that `a, b, c` occur in counterclockwise cyclic order. -/
def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Input points of Theorem 4: `p₁ = (1,0)`, `p₂ = (4/5,3/5)`, `p₃ = (3/5,4/5)`,
`p₄ = (0,1)` (the value for indices `≥ 4` is an unused placeholder). -/
noncomputable def circleP : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[4 / 5, 3 / 5]
  | 2 => !₂[3 / 5, 4 / 5]
  | 3 => !₂[0, 1]
  | _ => 0

/-- Initial images of Theorem 4: `q₁ = (1,0)`, `q₂ = (3/5,4/5)`, `q₃ = (4/5,3/5)`
(the value for indices `≥ 3` is an unused placeholder). -/
noncomputable def circleQ : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[3 / 5, 4 / 5]
  | 2 => !₂[4 / 5, 3 / 5]
  | _ => 0

/-- The exhibited minimizer `q₄ = (0,1)` of Theorem 4. -/
noncomputable def circleMinimizer : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- Reflected initial images (Remark 5): `circleQ` reflected in the first coordinate axis,
`(x, y) ↦ (x, -y)`. -/
noncomputable def circleQReflected : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[3 / 5, -4 / 5]
  | 2 => !₂[4 / 5, -3 / 5]
  | _ => 0

/-- The first coordinate vector `e₁` of `ℝ^d` (`d ≥ 1`). -/
noncomputable def e1 (d : ℕ) [NeZero d] : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1

/-- Input points of Theorem 6: `p₁ = -(3/4)e₁`, `p₂ = -(1/2)e₁`, `p₃ = (3/4)e₁`
(the value for indices `≥ 3` is an unused placeholder). -/
noncomputable def ballP (d : ℕ) [NeZero d] : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => (-3 / 4 : ℝ) • e1 d
  | 1 => (-1 / 2 : ℝ) • e1 d
  | 2 => (3 / 4 : ℝ) • e1 d
  | _ => 0

/-- Initial images of Theorem 6: `q₁ = 0`, `q₂ = (1/4)e₁`
(the value for indices `≥ 2` is an unused placeholder). -/
noncomputable def ballQ (d : ℕ) [NeZero d] : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | 1 => (1 / 4 : ℝ) • e1 d
  | _ => 0

end Ulam.P165

end
