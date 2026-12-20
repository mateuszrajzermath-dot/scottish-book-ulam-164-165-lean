module

public import Spec.P165Statements
public import Proofs.P165.Continuations.Enum

@[expose] public section

namespace Ulam.P165.Continuations
open Set Function Metric

/-- Rational parametrization of the unit circle. -/
noncomputable def phi (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)]

theorem phi0 (t : ℝ) : phi t 0 = (1 - t ^ 2) / (1 + t ^ 2) := by simp [phi]
theorem phi1 (t : ℝ) : phi t 1 = 2 * t / (1 + t ^ 2) := by simp [phi]

theorem ext2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem norm_eq_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem mem_circle_iff (x : EuclideanSpace ℝ (Fin 2)) : x ∈ circle ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [circle, mem_sphere_zero_iff_norm, norm_eq_two, Real.sqrt_eq_one]

theorem phi_mem (t : ℝ) : phi t ∈ circle := by
  rw [mem_circle_iff, phi0, phi1]
  have : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

theorem phi_continuous : Continuous phi := by
  have hc0 : Continuous fun t : ℝ => (1 - t ^ 2) / (1 + t ^ 2) :=
    (continuous_const.sub (continuous_id.pow 2)).div (continuous_const.add (continuous_id.pow 2))
      (fun t => (by positivity : (0:ℝ) < 1 + t ^ 2).ne')
  have hc1 : Continuous fun t : ℝ => 2 * t / (1 + t ^ 2) :=
    (continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2))
      (fun t => (by positivity : (0:ℝ) < 1 + t ^ 2).ne')
  unfold phi
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simpa using hc0
  · simpa using hc1

theorem phi_inv (t : ℝ) : phi t 1 / (1 + phi t 0) = t := by
  rw [phi0, phi1]
  have : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

theorem phi_injective : Injective phi := by
  intro t s h
  rw [← phi_inv t, ← phi_inv s, h]

theorem phi_surj (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ circle) (h0 : x 0 ≠ -1) :
    phi (x 1 / (1 + x 0)) = x := by
  rw [mem_circle_iff] at hx
  have h1 : 1 + x 0 ≠ 0 := fun h => h0 (by linarith)
  have h2 : 1 + (x 1 / (1 + x 0)) ^ 2 ≠ 0 := by positivity
  apply ext2
  · rw [phi0, div_eq_iff h2]
    field_simp
    linear_combination (-(x 0) - 1) * hx
  · rw [phi1, div_eq_iff h2]
    field_simp
    linear_combination (-(x 1)) * hx

theorem range_subset_closure (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (hc : Continuous ψ)
    (hi : Injective ψ) (S F : Set (EuclideanSpace ℝ (Fin 2))) (hF : F.Finite)
    (hS : ∀ q : ℚ, ψ q ∈ S) : range ψ ⊆ closure (S \ F) := by
  rintro _ ⟨t, rfl⟩
  have hD : Dense (range ((↑) : ℚ → ℝ) \ ψ ⁻¹' F) :=
    Rat.denseRange_cast.sdiff_finite (hF.preimage hi.injOn)
  refine map_mem_closure hc (hD t) ?_
  rintro _ ⟨⟨q, rfl⟩, hq⟩
  exact ⟨hS q, hq⟩

/-- The countable set of rational points used to continue the sequence on the circle. -/
noncomputable def circleS : Set (EuclideanSpace ℝ (Fin 2)) :=
  range (fun q : ℚ => phi q) ∪ range (fun q : ℚ => -phi q)

theorem rat2 (a b : ℚ) (x : EuclideanSpace ℝ (Fin 2)) (h0 : x 0 = a) (h1 : x 1 = b) :
    IsRationalPoint x := by
  intro k
  fin_cases k
  · exact ⟨a, h0⟩
  · exact ⟨b, h1⟩

theorem phi_rat (q : ℚ) : IsRationalPoint (phi q) :=
  rat2 ((1 - q ^ 2) / (1 + q ^ 2)) (2 * q / (1 + q ^ 2)) _ (by rw [phi0]; push_cast; ring)
    (by rw [phi1]; push_cast; ring)

theorem neg_rat (x : EuclideanSpace ℝ (Fin 2)) (hx : IsRationalPoint x) : IsRationalPoint (-x) := by
  intro k
  obtain ⟨r, hr⟩ := hx k
  exact ⟨-r, by simp [hr]⟩

theorem neg_mem_circle (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ circle) : -x ∈ circle := by
  simpa [circle] using hx

theorem circleS_countable : circleS.Countable :=
  (countable_range _).union (countable_range _)

theorem circleS_sub : circleS ⊆ circle := by
  rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
  · exact phi_mem q
  · exact neg_mem_circle _ (phi_mem q)

theorem circleS_rat : ∀ x ∈ circleS, IsRationalPoint x := by
  rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
  · exact phi_rat q
  · exact neg_rat _ (phi_rat q)

theorem circleS_dense (F : Set (EuclideanSpace ℝ (Fin 2))) (hF : F.Finite) :
    circle ⊆ closure (circleS \ F) := by
  intro x hx
  by_cases h0 : x 0 = -1
  · have hx' := neg_mem_circle x hx
    have h0' : (-x) 0 ≠ -1 := by simp [h0]; norm_num
    have := phi_surj (-x) hx' h0'
    refine range_subset_closure (fun t => -phi t) phi_continuous.neg
      (neg_injective.comp phi_injective) circleS F hF (fun q => Or.inr ⟨q, rfl⟩) ⟨(-x) 1 / (1 + (-x) 0), ?_⟩
    simp only [this, neg_neg]
  · exact range_subset_closure phi phi_continuous phi_injective circleS F hF
      (fun q => Or.inl ⟨q, rfl⟩) ⟨_, phi_surj x hx h0⟩

theorem circleP_facts :
    (∀ i < 4, circleP i ∈ circle ∧ IsRationalPoint (circleP i)) ∧
    (∀ i < 4, ∀ j < 4, circleP i = circleP j → i = j) := by
  constructor
  · intro i hi
    interval_cases i
    · exact ⟨by rw [mem_circle_iff]; simp [circleP], rat2 1 0 _ (by simp [circleP]) (by simp [circleP])⟩
    · exact ⟨by rw [mem_circle_iff]; simp [circleP]; norm_num,
        rat2 (4/5) (3/5) _ (by simp [circleP]) (by simp [circleP])⟩
    · exact ⟨by rw [mem_circle_iff]; simp [circleP]; norm_num,
        rat2 (3/5) (4/5) _ (by simp [circleP]) (by simp [circleP])⟩
    · exact ⟨by rw [mem_circle_iff]; simp [circleP], rat2 0 1 _ (by simp [circleP]) (by simp [circleP])⟩
  · intro i hi j hj hij
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hij
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hij
    interval_cases i <;> interval_cases j <;> simp [circleP] at h0 h1 ⊢ <;>
      norm_num at h0

theorem circleQ_facts :
    (∀ i < 3, circleQ i ∈ circle) ∧ (∀ i < 3, ∀ j < 3, circleQ i = circleQ j → i = j) := by
  constructor
  · intro i hi
    interval_cases i
    · rw [mem_circle_iff]; simp [circleQ]
    · rw [mem_circle_iff]; simp [circleQ]; norm_num
    · rw [mem_circle_iff]; simp [circleQ]; norm_num
  · intro i hi j hj hij
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hij
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hij
    interval_cases i <;> interval_cases j <;> simp [circleQ] at h0 h1 ⊢ <;>
      norm_num at h0

end Ulam.P165.Continuations

namespace Ulam.P165
open Set Function Metric Ulam.P165.Continuations

public theorem circleContinuationExists_of (h : MinimizersExistStatement) :
    CircleContinuationExistsStatement := by
  obtain ⟨hP, hPinj⟩ := circleP_facts
  obtain ⟨hQ, hQinj⟩ := circleQ_facts
  obtain ⟨p, hpK, hpR, hpinj, hpd, hp0⟩ :=
    exists_seq_prefix circle circleS IsRationalPoint circleS_countable circleS_sub circleS_rat
      circleS_dense ⟨_, phi_mem 0⟩ 4 circleP hP hPinj
  have hKinf : circle.Infinite :=
    (infinite_range_of_injective hpinj).mono (range_subset_iff.2 hpK)
  obtain ⟨q, hq0, hqg⟩ := h 2 circle (isCompact_sphere 0 1) hKinf p hpinj 3 circleQ hQ hQinj
  exact ⟨p, q, hpK, hpR, hpinj, hpd, hp0, hq0, hqg⟩

end Ulam.P165

end
