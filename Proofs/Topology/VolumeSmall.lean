module

public import Mathlib

/-!
# Small perturbations of the identity by a retraction preserve the volume of the ball

For a `C¹` map `r` on an open `U ⊇ B` with `r(B) ⊆ ∂B` and `r = id` on `∂B`, the maps
`f_t = id + t (r - id)` are, for small `t ≥ 0`, injective on `B` with `f_t(B) = B`, and
`det Df_t > 0`; by the change of variables formula `∫_B det Df_t = vol B`.
-/

namespace Ulam.InvDom

open MeasureTheory Set Metric

namespace VolumeSmall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `det (1 + s • A) > 0` when `s * ‖A‖ < 1`, `s ≥ 0`. -/
private theorem det_one_add_smul_pos (A : E →L[ℝ] E) (t : ℝ) (ht0 : 0 ≤ t) (ht : t * ‖A‖ < 1) :
    0 < (1 + t • A).det := by
  have hne : ∀ s ∈ Icc (0:ℝ) t, (1 + s • A).det ≠ 0 := by
    intro s hs
    have hsA : s * ‖A‖ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)) ht
    have hinj : Function.Injective ((1 + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hv' : v + s • A v = 0 := by simpa using hv
      have h1 : v = -(s • A v) := eq_neg_of_add_eq_zero_left hv'
      have h2 : ‖v‖ ≤ s * ‖A‖ * ‖v‖ := by
        calc ‖v‖ = ‖s • A v‖ := by conv_lhs => rw [h1, norm_neg]
          _ = |s| * ‖A v‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ s * (‖A‖ * ‖v‖) := by
            rw [abs_of_nonneg hs.1]
            exact mul_le_mul_of_nonneg_left (A.le_opNorm v) hs.1
          _ = s * ‖A‖ * ‖v‖ := by ring
      have : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
      exact norm_le_zero_iff.mp this
    have := LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ hinj)
    have heq : ((LinearEquiv.ofInjectiveEndo _ hinj : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E)
        = ((1 + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      ext v; simp [LinearEquiv.coe_ofInjectiveEndo]
    rw [heq] at this
    exact this.ne_zero
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (fun s : ℝ => (1 + s • A).det) (Icc 0 t) := by
    apply Continuous.continuousOn
    exact ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (1 + (0:ℝ) • A).det = 1 := by
    rw [zero_smul, add_zero]
    exact LinearMap.det_id
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht0 hcont ⟨hle, by rw [h0]; norm_num⟩
  exact hne c hc hc0


end VolumeSmall

/-- Volume identity for small `t`. -/
public theorem integral_det_small_eq_volume {n : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hBU : closedBall 0 1 ⊆ U)
    (hr : ContDiffOn ℝ 1 r U) (hmaps : MapsTo r (closedBall 0 1) (sphere 0 1))
    (hid : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ico (0 : ℝ) t₀,
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, (1 + t • (fderiv ℝ r x - 1)).det =
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hB
  have hcB : IsCompact B := isCompact_closedBall 0 1
  have hcont : ContinuousOn (fderiv ℝ r) U := hr.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨M0, hM0⟩ := hcB.exists_bound_of_continuousOn (hcont.mono hBU)
  set K := max M0 0 + 1 with hK
  have hK1 : 1 ≤ K := by simp [hK]
  have hKpos : 0 < K := by linarith
  have hM : ∀ x ∈ B, ‖fderiv ℝ r x - 1‖ ≤ K := fun x hx =>
    (norm_sub_le _ _).trans (add_le_add ((hM0 x hx).trans (le_max_left _ _))
      (ContinuousLinearMap.norm_id_le))
  have hdiff : ∀ x ∈ U, HasFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    ((hr.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hgd : ∀ x ∈ U, HasFDerivAt (fun y => r y - y) (fderiv ℝ r x - 1) x := fun x hx =>
    (hdiff x hx).sub (hasFDerivAt_id x)
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖(r x - x) - (r y - y)‖ ≤ K * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y => r y - y) (fun z hz => (hgd z (hBU hz)).hasFDerivWithinAt) hM hy hx
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  rintro t ⟨ht0, ht⟩
  have htK : t * K < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at ht
    linarith
  have ht1 : t < 1 / 2 := by nlinarith
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x + t • (r x - x) with hf
  have hf_eq : ∀ x, f x = (1 - t) • x + t • r x := by
    intro x; simp only [hf, smul_sub, sub_smul, one_smul]; abel
  have hfS : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f x = x := by
    intro x hx; simp [hf, hid x hx]
  have hnorm : ∀ x, ‖f x‖ ≤ (1 - t) * ‖x‖ + t * ‖r x‖ := by
    intro x
    rw [hf_eq]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
  have hrB : ∀ x ∈ B, ‖r x‖ = 1 := fun x hx => by simpa using hmaps hx
  have hfB : MapsTo f B B := by
    intro x hx
    have h1 : ‖x‖ ≤ 1 := by simpa [hB] using hx
    have := hnorm x
    rw [hrB x hx] at this
    simp only [hB, mem_closedBall, dist_zero_right]
    nlinarith
  have hfball : MapsTo f (ball 0 1) (ball 0 1) := by
    intro x hx
    have h1 : ‖x‖ < 1 := by simpa using hx
    have := hnorm x
    rw [hrB x (ball_subset_closedBall hx)] at this
    simp only [mem_ball, dist_zero_right]
    nlinarith
  have hfd : ∀ x ∈ U, HasFDerivAt f (1 + t • (fderiv ℝ r x - 1)) x := fun x hx =>
    (hasFDerivAt_id x).add ((hgd x hx).const_smul t)
  have hfc : ContinuousOn f B := fun x hx => (hfd x (hBU hx)).continuousAt.continuousWithinAt
  have hkey : ∀ x ∈ B, ∀ y ∈ B, ‖f x - f y - (x - y)‖ ≤ t * K * ‖x - y‖ := by
    intro x hx y hy
    have : f x - f y - (x - y) = t • ((r x - x) - (r y - y)) := by
      simp only [hf, smul_sub]; abel
    rw [this, norm_smul, Real.norm_of_nonneg ht0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip x hx y hy) ht0
  have hinj : InjOn f B := by
    intro x hx y hy hxy
    have h := hkey x hx y hy
    rw [hxy, sub_self, zero_sub, norm_neg] at h
    have : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have happrox : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (ball 0 1)
      (Real.toNNReal (t * K)) := by
    intro x hx y hy
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hkey x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
  have hopen : IsOpen (f '' ball 0 1) := by
    refine happrox.open_image
      { toFun := id, nnNorm := 1, bound' := fun y => by simp, right_inv' := fun y => rfl }
      isOpen_ball (Or.inr ?_)
    show Real.toNNReal (t * K) < (1 : NNReal)⁻¹
    rw [inv_one]
    exact Real.toNNReal_lt_one.mpr (by linarith)
  have hclosed : IsClosed (f '' B) := (hcB.image_of_continuousOn hfc).isClosed
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ f '' B := by
    by_contra hns
    obtain ⟨y, hy, hyn⟩ := not_subset.mp hns
    have hpc : IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
    have hcov : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ f '' ball 0 1 ∪ (f '' B)ᶜ := by
      intro z hz
      by_cases hzB : z ∈ f '' B
      · left
        obtain ⟨x, hx, rfl⟩ := hzB
        by_cases hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
        · exact ⟨x, hxb, rfl⟩
        · exfalso
          have hxs : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            simp only [mem_ball, dist_zero_right, not_lt] at hxb
            simp only [hB, mem_closedBall, dist_zero_right] at hx
            simp only [mem_sphere, dist_zero_right]; linarith
          rw [hfS x hxs] at hz
          simp only [mem_ball, dist_zero_right] at hz
          simp only [mem_sphere, dist_zero_right] at hxs
          linarith
      · right; exact hzB
    obtain ⟨z, hz, hz1, hz2⟩ := hpc _ _ hopen hclosed.isOpen_compl hcov
      ⟨f 0, hfball (mem_ball_self one_pos), 0, mem_ball_self one_pos, rfl⟩ ⟨y, hy, hyn⟩
    exact hz2 (image_mono ball_subset_closedBall hz1)
  have himage : f '' B = B := by
    refine Subset.antisymm (image_subset_iff.mpr hfB) ?_
    intro y hy
    by_cases hyb : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · exact hball_sub hyb
    · have hys : y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp only [mem_ball, dist_zero_right, not_lt] at hyb
        simp only [hB, mem_closedBall, dist_zero_right] at hy
        simp only [mem_sphere, dist_zero_right]; linarith
      exact ⟨y, hy, hfS y hys⟩
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
    (fun x hx => (hfd x (hBU hx)).hasFDerivWithinAt) hinj (fun _ => (1:ℝ))
  rw [himage, setIntegral_const] at hcov
  have hpos : ∀ x ∈ B, 0 < (1 + t • (fderiv ℝ r x - 1)).det := fun x hx =>
    VolumeSmall.det_one_add_smul_pos _ t ht0 (by nlinarith [hM x hx, norm_nonneg (fderiv ℝ r x - 1)])
  rw [setIntegral_congr_fun measurableSet_closedBall
    (g := fun x => |(1 + t • (fderiv ℝ r x - 1)).det| • (1:ℝ))]
  · rw [← hcov]; simp [Measure.real]
  · intro x hx
    simp [abs_of_pos (hpos x hx)]

end Ulam.InvDom
