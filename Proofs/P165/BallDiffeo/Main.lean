module

public import Spec.P165Statements
import Proofs.P165.BallDiffeo.Step

/-!
# Theorem 6: data and smooth extension
-/

namespace Ulam.P165.BallDiffeo

open Metric Set
open scoped Manifold ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_iterate (φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞) (n : ℕ) :
    ∃ Φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞, ∀ x, Φ x = (⇑φ)^[n] x := by
  induction n with
  | zero => exact ⟨Diffeomorph.refl _ _ _, fun x => rfl⟩
  | succ n ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    exact ⟨Φ.trans φ, fun x => by rw [Function.iterate_succ_apply', ← hΦ]; rfl⟩

omit [NormedSpace ℝ E] in
theorem image_closedBall_eq (Φ : E ≃ E) (r : ℝ) (hr : r ≤ 1) (h : ∀ x, r ≤ ‖x‖ → Φ x = x) :
    Φ '' closedBall 0 1 = closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hy : r ≤ ‖Φ x‖
    · have h2 : Φ (Φ x) = Φ x := h _ hy
      have : Φ x = x := Φ.injective h2
      rw [this]; exact hx
    · rw [mem_closedBall_zero_iff]; rw [not_le] at hy; linarith
  · intro hy
    refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    by_cases hx : r ≤ ‖Φ.symm y‖
    · have h2 : Φ (Φ.symm y) = Φ.symm y := h _ hx
      rw [Φ.apply_symm_apply] at h2
      rw [← h2]; exact hy
    · rw [mem_closedBall_zero_iff]; rw [not_le] at hx; linarith

theorem e1_apply (d : ℕ) [NeZero d] (k : Fin d) : (e1 d) k = if k = 0 then 1 else 0 := by
  simp [e1]

theorem norm_e1 (d : ℕ) [NeZero d] : ‖e1 d‖ = 1 := by simp [e1]

theorem norm_smul_e1 (d : ℕ) [NeZero d] (t : ℝ) : ‖t • e1 d‖ = |t| := by
  rw [norm_smul, norm_e1, mul_one, Real.norm_eq_abs]

theorem isRational_smul_e1 (d : ℕ) [NeZero d] (t : ℚ) : IsRationalPoint ((t : ℝ) • e1 d) := by
  intro k
  by_cases hk : k = 0
  · exact ⟨t, by simp [e1_apply, hk]⟩
  · exact ⟨0, by simp [e1_apply, hk]⟩

theorem smul_e1_inj (d : ℕ) [NeZero d] {a b : ℝ} (h : a • e1 d = b • e1 d) : a = b := by
  have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x 0) h
  simpa [e1_apply] using this


/-- The plateau iteration: on the segment `[-3/4, 1/4] e₁` the step map translates by `s e₁`. -/
theorem iterate_plateau (d : ℕ) [NeZero d] (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) (hφ : ∀ t : ℝ, -3/4 ≤ t → t ≤ 1/4 → φ (t • e1 d) = (t + s) • e1 d) :
    ∀ k : ℕ, ∀ t : ℝ, (∀ j : ℕ, j < k → -3/4 ≤ t + j * s ∧ t + j * s ≤ 1/4) →
      φ^[k] (t • e1 d) = (t + k * s) • e1 d := by
  intro k
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    rw [Function.iterate_succ_apply]
    have h0 := ht 0 (Nat.succ_pos _)
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    rw [hφ t h0.1 h0.2, ih (t + s)]
    · congr 1; push_cast; ring
    · intro j hj
      have := ht (j + 1) (by omega)
      push_cast at this
      constructor <;> linarith [this.1, this.2]

theorem main (d : ℕ) [NeZero d] :
    ∃ Φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞,
      Φ '' ball d = ball d ∧ (∃ r : ℝ, r < 1 ∧ ∀ x, r ≤ ‖x‖ → Φ x = x) ∧
      Φ (ballP d 0) = ballQ d 0 ∧ Φ (ballP d 1) = ballQ d 1 := by
  set c : EuclideanSpace ℝ (Fin d) := (-1/4 : ℝ) • e1 d with hc
  let β : ContDiffBump c := ⟨1/2, 7/10, by norm_num, by norm_num⟩
  have hβs : ContDiff ℝ ∞ (β : EuclideanSpace ℝ (Fin d) → ℝ) := β.contDiff
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport β.hasCompactSupport hβs (by simp)
  set n : ℕ := ⌈(K : ℝ)⌉₊ + 1 with hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hKn : (K : ℝ) < n := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (K : ℝ)]
  set s : ℝ := 3 / (4 * n) with hs
  have hs0 : 0 ≤ s := by positivity
  have hns : (n : ℝ) * s = 3/4 := by rw [hs]; field_simp
  have hsK : s * K < 1 := by
    rw [hs, div_mul_eq_mul_div, div_lt_one (by positivity)]
    have := K.coe_nonneg
    nlinarith
  obtain ⟨φ, hφ⟩ := exists_step (β : EuclideanSpace ℝ (Fin d) → ℝ) hβs K hK (e1 d)
    (by rw [norm_e1]) s hs0 hsK
  obtain ⟨Φ, hΦ⟩ := exists_iterate φ n
  -- identity far out
  have hfix : ∀ x : EuclideanSpace ℝ (Fin d), 19/20 ≤ ‖x‖ → Φ x = x := by
    intro x hx
    have hφx : φ x = x := by
      rw [hφ]
      have : β x = 0 := by
        apply β.zero_of_le_dist
        show (7/10 : ℝ) ≤ dist x c
        rw [dist_eq_norm]
        have h1 : ‖c‖ = 1/4 := by rw [hc, norm_smul_e1]; norm_num [abs_of_neg]
        have h2 := norm_sub_norm_le x c
        linarith
      rw [this, mul_zero, zero_smul, add_zero]
    rw [hΦ]
    exact Function.iterate_fixed hφx n
  -- plateau
  have hplat : ∀ t : ℝ, -3/4 ≤ t → t ≤ 1/4 → φ (t • e1 d) = (t + s) • e1 d := by
    intro t h1 h2
    rw [hφ]
    have : β (t • e1 d) = 1 := by
      apply β.one_of_mem_closedBall
      show t • e1 d ∈ closedBall c (1/2)
      rw [mem_closedBall, dist_eq_norm, hc, ← sub_smul, norm_smul_e1, abs_le]
      constructor <;> linarith
    rw [this, mul_one, add_smul]
  refine ⟨Φ, ?_, ⟨19/20, by norm_num, hfix⟩, ?_, ?_⟩
  · have := image_closedBall_eq Φ.toEquiv (19/20) (by norm_num) hfix
    simpa using this
  · show Φ ((-3 / 4 : ℝ) • e1 d) = 0
    rw [hΦ, iterate_plateau d φ s hplat n (-3/4)]
    · rw [hns]; norm_num
    · intro j hj
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      constructor <;> nlinarith
  · show Φ ((-1 / 2 : ℝ) • e1 d) = (1 / 4 : ℝ) • e1 d
    rw [hΦ, iterate_plateau d φ s hplat n (-1/2)]
    · rw [hns]; norm_num
    · intro j hj
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      constructor <;> nlinarith

end Ulam.P165.BallDiffeo

namespace Ulam.P165

open Ulam.P165.BallDiffeo

public theorem thm6Diffeo : Thm6DiffeoStatement := by
  intro d _
  have hP : ∀ i < 3, ∃ t : ℚ, ballP d i = (t : ℝ) • e1 d ∧ |(t : ℝ)| ≤ 1 := by
    intro i hi
    interval_cases i
    · exact ⟨-3/4, by simp [ballP], by norm_num [abs_le]⟩
    · exact ⟨-1/2, by simp [ballP], by norm_num [abs_le]⟩
    · exact ⟨3/4, by simp [ballP], by norm_num [abs_le]⟩
  have hQ : ∀ i < 2, ∃ t : ℚ, ballQ d i = (t : ℝ) • e1 d ∧ |(t : ℝ)| ≤ 1 := by
    intro i hi
    interval_cases i
    · exact ⟨0, by simp [ballQ], by norm_num⟩
    · exact ⟨1/4, by simp [ballQ], by norm_num [abs_le]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, main d⟩
  · intro i hi
    obtain ⟨t, ht, ht1⟩ := hP i hi
    rw [ht]
    exact ⟨by rw [mem_closedBall_zero_iff, norm_smul_e1]; exact ht1, isRational_smul_e1 d t⟩
  · intro i hi j hj hij
    interval_cases i <;> interval_cases j <;> first
      | rfl
      | (exfalso; have := smul_e1_inj d hij; norm_num at this)
  · show ‖(3 / 4 : ℝ) • e1 d‖ = 3 / 4
    rw [norm_smul_e1]; norm_num
  · intro i hi
    obtain ⟨t, ht, ht1⟩ := hQ i hi
    rw [ht]
    exact ⟨by rw [mem_closedBall_zero_iff, norm_smul_e1]; exact ht1, isRational_smul_e1 d t⟩
  · show (0 : EuclideanSpace ℝ (Fin d)) ≠ (1 / 4 : ℝ) • e1 d
    intro h
    have : (0 : ℝ) • e1 d = (1 / 4 : ℝ) • e1 d := by rw [zero_smul]; exact h
    have := smul_e1_inj d this
    norm_num at this
  · have h : -e1 d = ((-1 : ℚ) : ℝ) • e1 d := by simp
    rw [h]
    exact ⟨by rw [mem_closedBall_zero_iff, norm_smul_e1]; norm_num, isRational_smul_e1 d (-1)⟩

end Ulam.P165
