module

public import Mathlib

/-!
# A map into the sphere has singular derivative
-/

namespace Ulam.InvDom

open MeasureTheory Set Metric

/-- If `r` is `C¹` on an open `U ⊇ B` and maps `B` into the unit sphere, then `det Dr = 0` on `B`. -/
public theorem det_fderiv_eq_zero_of_mapsTo_sphere {n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hBU : closedBall 0 1 ⊆ U)
    (hr : ContDiffOn ℝ 1 r U) (hmaps : MapsTo r (closedBall 0 1) (sphere 0 1)) :
    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, (fderiv ℝ r x).det = 0 := by
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ r x := fun x hx =>
    (hr.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  -- interior
  have hint : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (fderiv ℝ r x).det = 0 := by
    intro x hx
    have hxU : x ∈ U := hBU (ball_subset_closedBall hx)
    have hrx := hdiff x hxU
    have hev : (fun y => inner ℝ (r y) (r y)) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      have := hmaps (ball_subset_closedBall hy)
      rw [mem_sphere_zero_iff_norm] at this
      rw [real_inner_self_eq_norm_sq, this]; norm_num
    have hfd : fderiv ℝ (fun y => inner ℝ (r y) (r y)) x = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply _
    have horth : ∀ h, inner ℝ (r x) (fderiv ℝ r x h) = (0:ℝ) := by
      intro h
      have := fderiv_inner_apply ℝ hrx hrx h
      rw [hfd] at this
      have hc := real_inner_comm (r x) ((fderiv ℝ r x) h)
      simp at this
      linarith
    by_contra hne
    have hu : IsUnit ((fderiv ℝ r x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
      rw [LinearMap.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr hne
    obtain ⟨h, hh⟩ := (Module.End.isUnit_iff _).mp hu |>.2 (r x)
    have := horth h
    simp only [ContinuousLinearMap.coe_coe] at hh
    rw [hh, real_inner_self_eq_norm_sq] at this
    have h1 := hmaps (ball_subset_closedBall hx)
    rw [mem_sphere_zero_iff_norm] at h1
    rw [h1] at this; norm_num at this
  intro x hx
  have hxU := hBU hx
  have hcont : ContinuousAt (fun y => (fderiv ℝ r y).det) x :=
    (ContinuousLinearMap.continuous_det.continuousAt).comp
      ((hr.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hxU))
  have hcl : x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [closure_ball _ one_ne_zero]; exact hx
  have := hcont.continuousWithinAt.mem_closure_image hcl
  have hsub : (fun y => (fderiv ℝ r y).det) '' ball 0 1 ⊆ {0} := by
    rintro _ ⟨y, hy, rfl⟩; exact hint y hy
  have := closure_mono hsub this
  simpa using this

end Ulam.InvDom
