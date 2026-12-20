module

public import Spec.P165Statements
public import Proofs.Topology.InvarianceOfDomain

/-!
# Theorem 6: a continuous injection of the ball maps interior points to interior points
-/

namespace Ulam.P165

open Set Metric Filter Topology

public theorem thm6NoInteriorToBoundary : Thm6NoInteriorToBoundaryStatement := by
  intro d _ F ⟨hc, hm, hi⟩ x hx
  set ρ := (1 - ‖x‖) / 2 with hρ
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  set φ := fun y : EuclideanSpace ℝ (Fin d) => x + ρ • y with hφ
  have hφB : MapsTo φ (closedBall 0 1) (closedBall 0 1) := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy ⊢
    calc ‖x + ρ • y‖ ≤ ‖x‖ + ρ * ‖y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρpos]
      _ ≤ ‖x‖ + ρ * 1 := by gcongr
      _ ≤ 1 := by rw [hρ]; linarith
  have hφc : Continuous φ := continuous_const.add (continuous_id.const_smul ρ)
  have hφi : Function.Injective φ := by
    intro a b hab
    simp only [hφ, add_right_inj] at hab
    exact smul_right_injective _ hρpos.ne' hab
  have hcomp_c : ContinuousOn (F ∘ φ) (closedBall 0 1) := hc.comp hφc.continuousOn hφB
  have hcomp_i : InjOn (F ∘ φ) (closedBall 0 1) := hi.comp hφi.injOn hφB
  have key := Ulam.InvDom.image_closedBall_mem_nhds (F ∘ φ) hcomp_c hcomp_i
  have h0 : (F ∘ φ) 0 = F x := by simp [hφ]
  rw [h0] at key
  have hsub : (F ∘ φ) '' closedBall 0 1 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hm (hφB hy)
  have : F x ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset key hsub)
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
  exact this

end Ulam.P165
