module

public import Proofs.P165.CircleGreedy.Main
public import Proofs.P165.CircleDiffeo.Inversion
public import Proofs.P165.General.All
public import Proofs.P165.Continuations.Circle
public import Proofs.P165.Continuations.Ball
public import Proofs.P165.BallGreedy.Main
public import Proofs.P165.BallDiffeo.Main
public import Proofs.Topology.Main

/-!
# Assembly of the Problem 165 results that combine several pieces
-/

open Filter Set

namespace Ulam.P165.Final

open Ulam.P165

private theorem circle_divergence_core (Q : ℕ → EuclideanSpace ℝ (Fin 2))
    (hQK : ∀ i < 3, Q i ∈ circle) (hQinj : ∀ i < 3, ∀ j < 3, Q i = Q j → i = j)
    (hne : ∀ p q : ℕ → EuclideanSpace ℝ (Fin 2), (∀ i < 4, p i = circleP i) →
      (∀ i < 3, q i = Q i) → IsGreedyChoice circle p q 3 →
      ¬ ExtendsToContinuousInjection circle p q 4)
    (p q : ℕ → EuclideanSpace ℝ (Fin 2))
    (hpK : ∀ i, p i ∈ circle) (hinj : Function.Injective p)
    (hdense : circle ⊆ closure (range p))
    (hp : ∀ i < 4, p i = circleP i) (hq : ∀ i < 3, q i = Q i)
    (hg : IsGreedySequence circle p q 3) :
    Tendsto (objective p q) atTop atTop := by
  have hqK : ∀ i, q i ∈ circle :=
    greedy_mem (fun i hi => by rw [hq i hi]; exact hQK i hi) hg
  have hqinj : Function.Injective q :=
    greedy_injective (fun i hi j hj h => hQinj i hi j hj (by rwa [← hq i hi, ← hq j hj])) hg
  exact tendsto_of_not_extends Metric.isClosed_sphere hpK hqK hinj hqinj hdense
    (hne p q hp hq (hg 3 le_rfl))

end Ulam.P165.Final

namespace Ulam.P165

open Ulam.P165.Final

/-- **Theorem 4, divergence.** -/
public theorem thm4Divergence : Thm4DivergenceStatement := by
  intro p q hpK _ hinj hdense hp hq hg
  exact circle_divergence_core circleQ (fun i hi => (thm4Diffeo.2.2.1 i hi).1)
    thm4Diffeo.2.2.2.1 circle_greedy_not_extends p q hpK hinj hdense hp hq hg

/-- **Remark 5, orientation-preserving variant.** -/
public theorem remark5Orientation : Remark5OrientationStatement := by
  refine ⟨remark5Diffeo.1, remark5Diffeo.2, remark5Greedy, ?_⟩
  intro p q hpK _ hinj hdense hp hq hg
  refine circle_divergence_core circleQReflected (fun i hi => (remark5Diffeo.1 i hi).1) ?_
    circle_greedy_not_extends_reflected p q hpK hinj hdense hp hq hg
  intro i hi j hj h
  interval_cases i <;> interval_cases j <;>
    first | rfl | (revert h; simp [circleQReflected]; norm_num) | (revert h; simp [circleQReflected])

/-- **Theorem 4, hypotheses are satisfiable.** -/
public theorem circleContinuationExists : CircleContinuationExistsStatement :=
  circleContinuationExists_of minimizersExist

/-- **Theorem 6, hypotheses are satisfiable.** -/
public theorem ballContinuationExists : BallContinuationExistsStatement :=
  ballContinuationExists_of minimizersExist

/-- **Theorem 6, divergence.** -/
public theorem thm6Divergence : Thm6DivergenceStatement := by
  intro d _ p q hpK _ hinj hdense hp hq hg
  have hdata := thm6Diffeo d
  have hne : ¬ ExtendsToContinuousInjection (ball d) p q 3 := by
    rintro ⟨F, hF, hFv⟩
    have h1 : ‖q 2‖ = 1 := ball_greedy_boundary d p q hp hq (hg 2 le_rfl)
    have h2 : ‖p 2‖ < 1 := by
      rw [hp 2 (by norm_num), hdata.2.2.1]; norm_num
    have h3 := thm6NoInteriorToBoundary d F hF (p 2) h2
    rw [hFv 2 (by norm_num), h1] at h3
    exact lt_irrefl _ h3
  refine ⟨hne, ?_⟩
  have hqK : ∀ i, q i ∈ ball d :=
    greedy_mem (fun i hi => by rw [hq i hi]; exact (hdata.2.2.2.1 i hi).1) hg
  have hqinj : Function.Injective q := by
    refine greedy_injective (fun i hi j hj h => ?_) hg
    rw [hq i hi, hq j hj] at h
    interval_cases i <;> interval_cases j
    · rfl
    · exact absurd h hdata.2.2.2.2.1
    · exact absurd h.symm hdata.2.2.2.2.1
    · rfl
  exact tendsto_of_not_extends Metric.isClosed_closedBall hpK hqK hinj hqinj hdense hne

end Ulam.P165
