module

public import Proofs.Topology.Lagrange
public import Proofs.Topology.VolumeSmall
public import Proofs.Topology.DetZero

/-!
# Smooth no-retraction theorem
-/

namespace Ulam.InvDom

open MeasureTheory Set Metric

/-- There is no `C¹` retraction of the closed unit ball onto the unit sphere (defined and `C¹` on
an open neighbourhood of the ball). -/
public theorem no_C1_retraction {n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hBU : closedBall 0 1 ⊆ U)
    (hr : ContDiffOn ℝ 1 r U) (hmaps : MapsTo r (closedBall 0 1) (sphere 0 1))
    (hid : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) : False := by
  obtain ⟨t₀, ht₀, h⟩ := integral_det_small_eq_volume r U hU hBU hr hmaps hid
  have hE : ContinuousOn (fun x => fderiv ℝ r x - 1) (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ((hr.continuousOn_fderiv_of_isOpen hU le_rfl).mono hBU).sub continuousOn_const
  have key := integral_det_one_add_eq_of_small (isCompact_closedBall 0 1) _ hE _ t₀ ht₀ h
  have h0 : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, (1 + (fderiv ℝ r x - 1)).det = 0 := by
    rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx
      simp only [add_sub_cancel]
      exact det_fderiv_eq_zero_of_mapsTo_sphere r U hU hBU hr hmaps x hx
  rw [h0] at key
  have hpos : 0 < (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne
  linarith

end Ulam.InvDom
