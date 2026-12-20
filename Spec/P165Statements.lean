module

public import Spec.P165

@[expose] public section

/-!
# Problem 165: statements (preliminary observations, Theorems 4 and 6, Remarks 5 and 7)

Smoothness is `C^∞`. The circle `S¹ = sphere 0 1 ⊆ ℝ²` carries Mathlib's standard smooth
manifold structure; a smooth diffeomorphism of `S¹` is a `Diffeomorph` of this manifold.
-/

namespace Ulam.P165

open Metric Filter Set
open scoped Manifold ContDiff

/-- **Existence of minimizers** (first preliminary observation of Section 3). For a compact
infinite `K ⊆ ℝ^d` (such as the unit circle or the closed unit ball), distinct input points
`p i`, and any `N` distinct prescribed images in `K`, the greedy procedure can always be
carried out: there is a sequence of images extending the prescribed ones in which every
subsequent image is a minimizer of (3) over the points of `K` distinct from earlier images. -/
def MinimizersExistStatement : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))), IsCompact K → K.Infinite →
    ∀ (p : ℕ → EuclideanSpace ℝ (Fin d)), Function.Injective p →
    ∀ (N : ℕ) (q₀ : ℕ → EuclideanSpace ℝ (Fin d)), (∀ i < N, q₀ i ∈ K) →
      (∀ i < N, ∀ j < N, q₀ i = q₀ j → i = j) →
      ∃ q : ℕ → EuclideanSpace ℝ (Fin d), (∀ i < N, q i = q₀ i) ∧ IsGreedySequence K p q N

/-- **Bounded constants give a bi-Lipschitz extension** (second preliminary observation,
inequality (4)). Let `K ⊆ ℝ^d` be closed, let `p` be a sequence of distinct points of `K` that is
dense in `K`, and `q` a sequence of distinct points of `K`. If the sums `L_n + L'_n` are bounded,
then there is `C ≥ 1` with `C⁻¹‖pᵢ - pⱼ‖ ≤ ‖qᵢ - qⱼ‖ ≤ C‖pᵢ - pⱼ‖` for all `i, j`, and the map
`pᵢ ↦ qᵢ` extends to a map `F : K → K`, continuous on `K`, satisfying the same two-sided
inequality on all of `K` (so `F` is bi-Lipschitz onto its image, in particular injective);
any map continuous on `K` with `pᵢ ↦ qᵢ` agrees with `F` on `K`. -/
def BoundedExtendsStatement : Prop :=
  ∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (p q : ℕ → EuclideanSpace ℝ (Fin d)),
    IsClosed K → (∀ i, p i ∈ K) → (∀ i, q i ∈ K) → Function.Injective p →
    Function.Injective q → K ⊆ closure (range p) → BddAbove (range (objective p q)) →
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ i j, C⁻¹ * ‖p i - p j‖ ≤ ‖q i - q j‖ ∧ ‖q i - q j‖ ≤ C * ‖p i - p j‖) ∧
      ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContinuousOn F K ∧ MapsTo F K K ∧ (∀ i, F (p i) = q i) ∧
        (∀ x ∈ K, ∀ y ∈ K, C⁻¹ * ‖x - y‖ ≤ ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ C * ‖x - y‖) ∧
        ∀ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          ContinuousOn G K → (∀ i, G (p i) = q i) → EqOn G F K

/-- **Theorem 4, data and smooth extension.** The four input points `p₁, …, p₄` and the three
initial images `q₁, q₂, q₃` are distinct rational points of `S¹`, the exhibited minimizer
`(0,1)` is a rational point of `S¹`, and the three initial pairs `pᵢ ↦ qᵢ` extend to a smooth
(`C^∞`) diffeomorphism `Φ` of `S¹` that reverses cyclic order (is orientation-reversing):
whenever `a, b, c ∈ S¹` are in counterclockwise order, `Φ a, Φ b, Φ c` are in clockwise order. -/
def Thm4DiffeoStatement : Prop :=
  (∀ i < 4, circleP i ∈ circle ∧ IsRationalPoint (circleP i)) ∧
  (∀ i < 4, ∀ j < 4, circleP i = circleP j → i = j) ∧
  (∀ i < 3, circleQ i ∈ circle ∧ IsRationalPoint (circleQ i)) ∧
  (∀ i < 3, ∀ j < 3, circleQ i = circleQ j → i = j) ∧
  (circleMinimizer ∈ circle ∧ IsRationalPoint circleMinimizer) ∧
  ∃ Φ : Diffeomorph (𝓡 1) (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞,
    (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : ℕ), i < 3 →
        (x : EuclideanSpace ℝ (Fin 2)) = circleP i → (Φ x : EuclideanSpace ℝ (Fin 2)) = circleQ i) ∧
    ∀ a b c : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      0 < det2 ((b : EuclideanSpace ℝ (Fin 2)) - a) ((c : EuclideanSpace ℝ (Fin 2)) - a) →
      det2 ((Φ b : EuclideanSpace ℝ (Fin 2)) - Φ a) ((Φ c : EuclideanSpace ℝ (Fin 2)) - Φ a) < 0

/-- **Theorem 4, the critical fourth step.** With `p₁, …, p₄` and `q₁, q₂, q₃` as above:
`L₃ = L'₃ = √2`; the point `(0,1)` is a greedy choice at the fourth step with objective
`L₄ + L'₄ = 2√2` (so the minimum of (3) at this step is `2√2`); and every minimizer `q₄`
satisfies `L₄ = L'₄ = √2` (equation (5)) and produces an assignment `p₁, …, p₄ ↦ q₁, …, q₄`
that has no extension to a continuous injection `S¹ → S¹`. -/
def Thm4GreedyStepStatement : Prop :=
  ∀ p q : ℕ → EuclideanSpace ℝ (Fin 2), (∀ i < 4, p i = circleP i) → (∀ i < 3, q i = circleQ i) →
    forwardLip p q 3 = √2 ∧ inverseLip p q 3 = √2 ∧
    IsGreedyChoice circle p (Function.update q 3 circleMinimizer) 3 ∧
    objective p (Function.update q 3 circleMinimizer) 4 = 2 * √2 ∧
    (IsGreedyChoice circle p q 3 →
      forwardLip p q 4 = √2 ∧ inverseLip p q 4 = √2 ∧ ¬ ExtendsToContinuousInjection circle p q 4)

/-- **Theorem 4, divergence.** For any continuation of `p₁, …, p₄` by distinct rational points of
`S¹` forming a dense sequence in `S¹`, and for every choice of subsequent minimizers (every
greedy sequence starting from `q₁, q₂, q₃`), `L_n + L'_n → ∞`. -/
def Thm4DivergenceStatement : Prop :=
  ∀ p q : ℕ → EuclideanSpace ℝ (Fin 2),
    (∀ i, p i ∈ circle) → (∀ i, IsRationalPoint (p i)) → Function.Injective p →
    circle ⊆ closure (range p) →
    (∀ i < 4, p i = circleP i) → (∀ i < 3, q i = circleQ i) → IsGreedySequence circle p q 3 →
    Tendsto (objective p q) atTop atTop

/-- **Remark 5, robustness.** With the data of Theorem 4, any fourth image `q₄ ∈ S¹` distinct
from `q₁, q₂, q₃` whose assignment extends to a continuous injection `S¹ → S¹` has
`L'₄ ≥ √5` and `L₄ ≥ √2`; consequently every such choice with `L₄ + L'₄ < √2 + √5` (not
necessarily optimal) destroys extendability. -/
def Remark5RobustStatement : Prop :=
  ∀ p q : ℕ → EuclideanSpace ℝ (Fin 2), (∀ i < 4, p i = circleP i) → (∀ i < 3, q i = circleQ i) →
    q 3 ∈ circle → (∀ i < 3, q 3 ≠ q i) →
    (ExtendsToContinuousInjection circle p q 4 → √5 ≤ inverseLip p q 4 ∧ √2 ≤ forwardLip p q 4) ∧
    (objective p q 4 < √2 + √5 → ¬ ExtendsToContinuousInjection circle p q 4)

/-- **Remark 5, orientation-preserving variant.** Reflecting the initial images in the first
coordinate axis gives rational initial images `q̄₁, q̄₂, q̄₃ ∈ S¹` such that the three pairs
`pᵢ ↦ q̄ᵢ` extend to a smooth diffeomorphism of `S¹` that preserves cyclic order
(is orientation-preserving), every minimizer at the fourth step destroys extendability to a
continuous injection `S¹ → S¹`, and along every dense rational continuation and every choice of
minimizers `L_n + L'_n → ∞`. -/
def Remark5OrientationStatement : Prop :=
  (∀ i < 3, circleQReflected i ∈ circle ∧ IsRationalPoint (circleQReflected i)) ∧
  (∃ Φ : Diffeomorph (𝓡 1) (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞,
    (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : ℕ), i < 3 →
        (x : EuclideanSpace ℝ (Fin 2)) = circleP i →
        (Φ x : EuclideanSpace ℝ (Fin 2)) = circleQReflected i) ∧
    ∀ a b c : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      0 < det2 ((b : EuclideanSpace ℝ (Fin 2)) - a) ((c : EuclideanSpace ℝ (Fin 2)) - a) →
      0 < det2 ((Φ b : EuclideanSpace ℝ (Fin 2)) - Φ a) ((Φ c : EuclideanSpace ℝ (Fin 2)) - Φ a)) ∧
  (∀ p q : ℕ → EuclideanSpace ℝ (Fin 2), (∀ i < 4, p i = circleP i) →
      (∀ i < 3, q i = circleQReflected i) → IsGreedyChoice circle p q 3 →
      ¬ ExtendsToContinuousInjection circle p q 4) ∧
  ∀ p q : ℕ → EuclideanSpace ℝ (Fin 2),
    (∀ i, p i ∈ circle) → (∀ i, IsRationalPoint (p i)) → Function.Injective p →
    circle ⊆ closure (range p) →
    (∀ i < 4, p i = circleP i) → (∀ i < 3, q i = circleQReflected i) →
    IsGreedySequence circle p q 3 → Tendsto (objective p q) atTop atTop

/-- **Theorem 4, hypotheses are satisfiable.** There is a continuation of `p₁, …, p₄` by distinct
rational points of `S¹` that is dense in `S¹`, together with a greedy sequence of images
starting from `q₁, q₂, q₃` (so Theorem 4's divergence statement is not vacuous). -/
def CircleContinuationExistsStatement : Prop :=
  ∃ p q : ℕ → EuclideanSpace ℝ (Fin 2),
    (∀ i, p i ∈ circle) ∧ (∀ i, IsRationalPoint (p i)) ∧ Function.Injective p ∧
    circle ⊆ closure (range p) ∧
    (∀ i < 4, p i = circleP i) ∧ (∀ i < 3, q i = circleQ i) ∧ IsGreedySequence circle p q 3

/-- **Theorem 6, data and smooth extension.** For every `d ≥ 1`: `p₁, p₂, p₃` are distinct
rational points of `B^d` with `‖p₃‖ = 3/4 < 1`, `q₁, q₂` are distinct rational points of `B^d`,
`-e₁` is a rational point of `B^d`, and the two initial pairs are restrictions of a smooth
diffeomorphism of `B^d` that is the identity near its boundary. The latter is formalized as a
`C^∞` diffeomorphism `Φ` of `ℝ^d` mapping `B^d` onto `B^d` and equal to the identity on
`{x : r ≤ ‖x‖}` for some `r < 1`, with `Φ p₁ = q₁`, `Φ p₂ = q₂`. -/
def Thm6DiffeoStatement : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (∀ i < 3, ballP d i ∈ ball d ∧ IsRationalPoint (ballP d i)) ∧
    (∀ i < 3, ∀ j < 3, ballP d i = ballP d j → i = j) ∧ ‖ballP d 2‖ = 3 / 4 ∧
    (∀ i < 2, ballQ d i ∈ ball d ∧ IsRationalPoint (ballQ d i)) ∧ ballQ d 0 ≠ ballQ d 1 ∧
    (-e1 d ∈ ball d ∧ IsRationalPoint (-e1 d)) ∧
    ∃ Φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞,
      Φ '' ball d = ball d ∧ (∃ r : ℝ, r < 1 ∧ ∀ x, r ≤ ‖x‖ → Φ x = x) ∧
      Φ (ballP d 0) = ballQ d 0 ∧ Φ (ballP d 1) = ballQ d 1

/-- **Theorem 6, the critical third step.** For every `d ≥ 1`: `L₂ = L'₂ = 1`; the point `-e₁`
is a greedy choice at the third step with objective `L₃ + L'₃ = 5/2` (so the minimum of (3) at
this step is `5/2`); and every minimizer `q₃` lies on the boundary sphere, `‖q₃‖ = 1`. -/
def Thm6GreedyStepStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (p q : ℕ → EuclideanSpace ℝ (Fin d)),
    (∀ i < 3, p i = ballP d i) → (∀ i < 2, q i = ballQ d i) →
    forwardLip p q 2 = 1 ∧ inverseLip p q 2 = 1 ∧
    IsGreedyChoice (ball d) p (Function.update q 2 (-e1 d)) 2 ∧
    objective p (Function.update q 2 (-e1 d)) 3 = 5 / 2 ∧
    (IsGreedyChoice (ball d) p q 2 → ‖q 2‖ = 1)

/-- **Theorem 6, topological step.** For every `d ≥ 1`, no continuous injection
`F : B^d → B^d` sends an interior point to the boundary. -/
def Thm6NoInteriorToBoundaryStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    IsContinuousInjectionOn (ball d) F → ∀ x, ‖x‖ < 1 → ‖F x‖ < 1

/-- **Theorem 6, divergence.** For every `d ≥ 1`, any continuation of `p₁, p₂, p₃` by distinct
rational points of `B^d` forming a dense sequence in `B^d`, and every choice of subsequent
minimizers (every greedy sequence starting from `q₁, q₂`): the assignment `p₁, p₂, p₃ ↦ q₁, q₂, q₃`
has no extension to a continuous injection `B^d → B^d`, and `L_n + L'_n → ∞`. -/
def Thm6DivergenceStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (p q : ℕ → EuclideanSpace ℝ (Fin d)),
    (∀ i, p i ∈ ball d) → (∀ i, IsRationalPoint (p i)) → Function.Injective p →
    ball d ⊆ closure (range p) →
    (∀ i < 3, p i = ballP d i) → (∀ i < 2, q i = ballQ d i) → IsGreedySequence (ball d) p q 2 →
    ¬ ExtendsToContinuousInjection (ball d) p q 3 ∧ Tendsto (objective p q) atTop atTop

/-- **Theorem 6, hypotheses are satisfiable.** For every `d ≥ 1` there is a continuation of
`p₁, p₂, p₃` by distinct rational points of `B^d` that is dense in `B^d`, together with a greedy
sequence of images starting from `q₁, q₂`. -/
def BallContinuationExistsStatement : Prop :=
  ∀ (d : ℕ) [NeZero d], ∃ p q : ℕ → EuclideanSpace ℝ (Fin d),
    (∀ i, p i ∈ ball d) ∧ (∀ i, IsRationalPoint (p i)) ∧ Function.Injective p ∧
    ball d ⊆ closure (range p) ∧
    (∀ i < 3, p i = ballP d i) ∧ (∀ i < 2, q i = ballQ d i) ∧ IsGreedySequence (ball d) p q 2

end Ulam.P165

end
