module

public import Proofs.P165.CircleGreedy.Compute

@[expose] public section

namespace Ulam.P165.CircleGreedy

open Metric Real Set

theorem eq_mk (x : EuclideanSpace ℝ (Fin 2)) : x = !₂[x 0, x 1] := by
  ext i; fin_cases i <;> simp

/-- The circle point `(cos θ, sin θ)`. -/
noncomputable def gam (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[cos θ, sin θ]

theorem gam_mem (θ : ℝ) : gam θ ∈ circle :=
  mk_mem_circle _ _ (by rw [add_comm]; exact sin_sq_add_cos_sq θ)

theorem gam_cont : Continuous gam := continuous_mk continuous_cos continuous_sin

theorem gam_coord (θ : ℝ) : gam θ 0 = cos θ ∧ gam θ 1 = sin θ := by simp [gam]

/-- A circle point on the line `2x + y = 2` is `(1,0)` or `(3/5,4/5)`. -/
theorem line1 (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ circle) (h : 2 * x 0 + x 1 = 2) :
    x = !₂[1, 0] ∨ x = !₂[3 / 5, 4 / 5] := by
  rw [mem_circle_iff] at hx
  have h1 : x 1 = 2 - 2 * x 0 := by linarith
  have : (x 0 - 1) * (5 * x 0 - 3) = 0 := by rw [h1] at hx; nlinarith
  rcases mul_eq_zero.1 this with h0 | h0
  · left; rw [eq_mk x, h1]; congr 2 <;> simp <;> linarith
  · right; rw [eq_mk x, h1]; congr 2 <;> simp <;> linarith

/-- A circle point on the line `x + y = 7/5` is `(4/5,3/5)` or `(3/5,4/5)`. -/
theorem line2 (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ circle) (h : x 0 + x 1 = 7 / 5) :
    x = !₂[4 / 5, 3 / 5] ∨ x = !₂[3 / 5, 4 / 5] := by
  rw [mem_circle_iff] at hx
  have h1 : x 1 = 7 / 5 - x 0 := by linarith
  have : (5 * x 0 - 4) * (5 * x 0 - 3) = 0 := by rw [h1] at hx; nlinarith
  rcases mul_eq_zero.1 this with h0 | h0
  · left; rw [eq_mk x, h1]; congr 2 <;> simp <;> linarith
  · right; rw [eq_mk x, h1]; congr 2 <;> simp <;> linarith

theorem coord_eq {v w : EuclideanSpace ℝ (Fin 2)} (h : v = w) (k : Fin 2) : v k = w k := by rw [h]

/-- Core topological lemma: an extension forces `q₄` to satisfy `x > 4/5`. -/
theorem extends_core (p q : ℕ → EuclideanSpace ℝ (Fin 2)) (hp : ∀ i < 4, p i = circleP i)
    (hq : ∀ i < 3, q i = circleQ i) (hext : ExtendsToContinuousInjection circle p q 4) :
    q 3 ∈ circle ∧ q 3 ≠ q 0 ∧ 4 / 5 < q 3 0 := by
  obtain ⟨F, ⟨hFc, hFm, hFi⟩, hFp⟩ := hext
  obtain ⟨p0, p1, p2, p3⟩ := p_vals p hp
  obtain ⟨q0, q1, q2⟩ := q_vals q hq
  have hpc : ∀ i < 4, p i ∈ circle := by
    intro i hi
    interval_cases i
    · rw [p0]; exact mk_mem_circle _ _ (by norm_num)
    · rw [p1]; exact mk_mem_circle _ _ (by norm_num)
    · rw [p2]; exact mk_mem_circle _ _ (by norm_num)
    · rw [p3]; exact mk_mem_circle _ _ (by norm_num)
  have hq3 : q 3 ∈ circle := hFp 3 (by norm_num) ▸ hFm (hpc 3 (by norm_num))
  have hq30 : q 3 ≠ q 0 := by
    intro h
    rw [← hFp 3 (by norm_num), ← hFp 0 (by norm_num)] at h
    have := hFi (hpc 3 (by norm_num)) (hpc 0 (by norm_num)) h
    rw [p3, p0] at this
    exact mk_ne _ _ _ _ (by norm_num) this
  set G : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => F (gam θ) with hG
  have hGc : Continuous G := hFc.comp_continuous gam_cont gam_mem
  have hGm : ∀ θ, G θ ∈ circle := fun θ => hFm (gam_mem θ)
  -- if `G θ = q i = F (p i)` then `gam θ = p i`
  have hinj : ∀ θ i, i < 4 → G θ = q i → gam θ = p i := by
    intro θ i hi h
    rw [← hFp i hi] at h
    exact hFi (gam_mem θ) (hpc i hi) h
  -- arc 1
  set a := arccos (3 / 5) with ha
  have ha0 : 0 ≤ a := arccos_nonneg _
  have ha1 : a ≤ π / 2 := arccos_le_pi_div_two.2 (by norm_num)
  have hgama : gam a = p 2 := by
    rw [p2, gam, ha, cos_arccos (by norm_num) (by norm_num), sin_arccos,
      show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hgam2 : gam (π / 2) = p 3 := by rw [p3, gam, cos_pi_div_two, sin_pi_div_two]
  have hgam3 : gam (2 * π) = p 0 := by rw [p0, gam, cos_two_pi, sin_two_pi]
  have hGa : G a = q 2 := by rw [hG]; simp only; rw [hgama, hFp 2 (by norm_num)]
  have hG2 : G (π / 2) = q 3 := by rw [hG]; simp only; rw [hgam2, hFp 3 (by norm_num)]
  have hG3 : G (2 * π) = q 0 := by rw [hG]; simp only; rw [hgam3, hFp 0 (by norm_num)]
  have hsin : ∀ θ ∈ Icc a (π / 2), 4 / 5 ≤ sin θ := by
    intro θ hθ
    have hc : cos θ ≤ 3 / 5 := by
      have := cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith [pi_pos, hθ.2]) hθ.1
      rwa [ha, cos_arccos (by norm_num) (by norm_num)] at this
    have hc0 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
    have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [pi_pos, hθ.2])
    have := sin_sq_add_cos_sq θ
    nlinarith
  have hℓ : 0 < 2 * q 3 0 + q 3 1 - 2 := by
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn (fun θ => 2 * G θ 0 + G θ 1 - 2) (Icc a (π / 2)) :=
      (((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp hGc)).add
        ((PiLp.continuous_apply 2 _ 1).comp hGc)).sub continuous_const).continuousOn
    have hmem : (0 : ℝ) ∈ Icc (2 * G (π / 2) 0 + G (π / 2) 1 - 2) (2 * G a 0 + G a 1 - 2) := by
      rw [hG2, hGa, q2]; constructor
      · exact hneg
      · simp; norm_num
    obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc' ha1 hcont hmem
    have hs := hsin θ hθ
    rcases line1 (G θ) (hGm θ) (by linarith) with h | h
    · have := coord_eq (hinj θ 0 (by norm_num) (h.trans q0.symm)) 1
      rw [p0, (gam_coord θ).2] at this; simp at this; linarith
    · have := coord_eq (hinj θ 1 (by norm_num) (h.trans q1.symm)) 1
      rw [p1, (gam_coord θ).2] at this; simp at this; linarith
  have hℓ' : q 3 0 + q 3 1 - 7 / 5 < 0 := by
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn (fun θ => G θ 0 + G θ 1 - 7 / 5) (Icc (π / 2) (2 * π)) :=
      ((((PiLp.continuous_apply 2 _ 0).comp hGc).add
        ((PiLp.continuous_apply 2 _ 1).comp hGc)).sub continuous_const).continuousOn
    have hmem : (0 : ℝ) ∈ Icc (G (2 * π) 0 + G (2 * π) 1 - 7 / 5)
        (G (π / 2) 0 + G (π / 2) 1 - 7 / 5) := by
      rw [hG2, hG3, q0]; constructor
      · simp; norm_num
      · exact hneg
    obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc' (by linarith [pi_pos]) hcont hmem
    have key : ∀ i, (i = 1 ∨ i = 2) → G θ = q i → False := by
      intro i hi h
      have hg := hinj θ i (by omega) h
      have c0 := coord_eq hg 0
      have c1 := coord_eq hg 1
      rw [(gam_coord θ).1] at c0
      rw [(gam_coord θ).2] at c1
      have hpos : 0 < p i 0 ∧ 0 < p i 1 := by
        rcases hi with rfl | rfl
        · rw [p1]; simp
        · rw [p2]; simp
      rcases le_total θ π with hθπ | hθπ
      · have := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_pos])
        linarith [hpos.1]
      · have := sin_nonpos_of_nonpos_of_neg_pi_le (x := θ - 2 * π) (by linarith [hθ.2])
          (by linarith)
        rw [sin_sub_two_pi] at this
        linarith [hpos.2]
    rcases line2 (G θ) (hGm θ) (by linarith) with h | h
    · exact key 2 (Or.inr rfl) (h.trans q2.symm)
    · exact key 1 (Or.inl rfl) (h.trans q1.symm)
  refine ⟨hq3, hq30, ?_⟩
  have hc := (mem_circle_iff _).1 hq3
  set x := q 3 0
  set y := q 3 1
  by_contra hx
  push Not at hx
  have hy : 2 - 2 * x < y := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : 3 / 5 < x := by nlinarith
  have h2 : y < 7 / 5 - x := by linarith
  nlinarith

end Ulam.P165.CircleGreedy

end
