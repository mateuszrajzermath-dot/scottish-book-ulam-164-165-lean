module

public import Proofs.Topology.Approx

/-!
# Perturbing a map to be nonvanishing on a sphere (null image of a `C¹` map of a sphere)
-/

namespace Ulam.InvDom

open Set Metric MeasureTheory

/-- Given `G` continuous on `S ∪ sphere c ε` with `‖G‖ ≥ δ > 0` on the compact `S`, there is a
continuous `H` on `S ∪ sphere c ε`, `δ`-close to `G` and nowhere zero there. -/
public theorem exists_nonvanishing_approx {n : ℕ} [NeZero n] (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : IsCompact S) (c : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hG : ContinuousOn G (S ∪ sphere c ε))
    {δ : ℝ} (hδ : 0 < δ) (hGS : ∀ y ∈ S, δ ≤ ‖G y‖) :
    ∃ H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContinuousOn H (S ∪ sphere c ε) ∧
      (∀ y ∈ S ∪ sphere c ε, ‖H y - G y‖ < δ) ∧ ∀ y ∈ S ∪ sphere c ε, H y ≠ 0 := by
  have hK : IsCompact (S ∪ sphere c ε) := hS.union (isCompact_sphere c ε)
  obtain ⟨P, hP, hPG⟩ := exists_contDiff_approx hK G hG (half_pos hδ)
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))) (P '' sphere c ε) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hP.differentiable one_ne_zero).differentiableOn (Measure.addHaar_sphere volume c ε)
  obtain ⟨v, hv, hvP⟩ : ∃ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2), v ∉ P '' sphere c ε := by
    by_contra h
    push Not at h
    have h0 := measure_mono_null h hnull
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) (half_pos hδ)).ne' h0
  rw [mem_ball_zero_iff] at hv
  have hclose : ∀ y ∈ S ∪ sphere c ε, ‖(P y - v) - G y‖ < δ := by
    intro y hy
    have h1 := hPG y hy
    calc ‖(P y - v) - G y‖ = ‖(P y - G y) - v‖ := by congr 1; abel
      _ ≤ ‖P y - G y‖ + ‖v‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 hv
      _ = δ := add_halves δ
  refine ⟨fun y => P y - v, (hP.continuous.sub continuous_const).continuousOn, hclose, ?_⟩
  intro y hy hzero
  rcases hy with hyS | hyS
  · have h1 := hclose y (Or.inl hyS)
    have h2 := hGS y hyS
    simp only at hzero
    rw [hzero, zero_sub, norm_neg] at h1
    linarith
  · apply hvP
    refine ⟨y, hyS, ?_⟩
    exact (sub_eq_zero.mp hzero)

end Ulam.InvDom
