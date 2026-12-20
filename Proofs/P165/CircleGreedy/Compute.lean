module

public import Proofs.P165.CircleGreedy.Lip

@[expose] public section

namespace Ulam.P165.CircleGreedy

open Metric

theorem p_vals (p : ℕ → EuclideanSpace ℝ (Fin 2)) (hp : ∀ i < 4, p i = circleP i) :
    p 0 = !₂[1, 0] ∧ p 1 = !₂[4 / 5, 3 / 5] ∧ p 2 = !₂[3 / 5, 4 / 5] ∧ p 3 = !₂[0, 1] :=
  ⟨hp 0 (by norm_num), hp 1 (by norm_num), hp 2 (by norm_num), hp 3 (by norm_num)⟩

theorem q_vals (q : ℕ → EuclideanSpace ℝ (Fin 2)) (hq : ∀ i < 3, q i = circleQ i) :
    q 0 = !₂[1, 0] ∧ q 1 = !₂[3 / 5, 4 / 5] ∧ q 2 = !₂[4 / 5, 3 / 5] :=
  ⟨hq 0 (by norm_num), hq 1 (by norm_num), hq 2 (by norm_num)⟩

theorem qr_vals (q : ℕ → EuclideanSpace ℝ (Fin 2)) (hq : ∀ i < 3, q i = circleQReflected i) :
    q 0 = !₂[1, 0] ∧ q 1 = !₂[3 / 5, -4 / 5] ∧ q 2 = !₂[4 / 5, -3 / 5] :=
  ⟨hq 0 (by norm_num), hq 1 (by norm_num), hq 2 (by norm_num)⟩

/-- Generic: if the first three images are `(1,0), (3/5, s*4/5), (4/5, s*3/5)` with `s = ±1`. -/
theorem lip3 (p q : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (hs : s ^ 2 = 1)
    (hp : ∀ i < 4, p i = circleP i)
    (h0 : q 0 = !₂[1, 0]) (h1 : q 1 = !₂[3 / 5, s * (4 / 5)]) (h2 : q 2 = !₂[4 / 5, s * (3 / 5)]) :
    forwardLip p q 3 = √2 ∧ inverseLip p q 3 = √2 := by
  obtain ⟨p0, p1, p2, -⟩ := p_vals p hp
  constructor
  · refine forwardLip_eq p q 3 (Real.sqrt_nonneg _) (fun i j hij hj => ?_) (i := 0) (j := 1)
      (by norm_num) (by norm_num) ?_
    · apply ratio_le_sqrt _ _ (by norm_num)
      interval_cases j <;> interval_cases i <;>
        simp only [p0, p1, p2, h0, h1, h2, nsq_sub] <;> nlinarith
    · apply sqrt_le_ratio _ _ (by norm_num)
      · rw [p0, p1]; apply norm_pos_iff.2; rw [sub_ne_zero]; exact mk_ne _ _ _ _ (by norm_num)
      · simp only [p0, p1, h0, h1, nsq_sub]; nlinarith
  · refine forwardLip_eq q p 3 (Real.sqrt_nonneg _) (fun i j hij hj => ?_) (i := 0) (j := 2)
      (by norm_num) (by norm_num) ?_
    · apply ratio_le_sqrt _ _ (by norm_num)
      interval_cases j <;> interval_cases i <;>
        simp only [p0, p1, p2, h0, h1, h2, nsq_sub] <;> nlinarith
    · apply sqrt_le_ratio _ _ (by norm_num)
      · rw [h0, h2]; apply norm_pos_iff.2; rw [sub_ne_zero]; exact mk_ne _ _ _ _ (by norm_num)
      · simp only [p0, p2, h0, h2, nsq_sub]; nlinarith

theorem lip4 (p q : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (hs : s ^ 2 = 1)
    (hp : ∀ i < 4, p i = circleP i)
    (h0 : q 0 = !₂[1, 0]) (h1 : q 1 = !₂[3 / 5, s * (4 / 5)]) (h2 : q 2 = !₂[4 / 5, s * (3 / 5)])
    (h3 : q 3 = !₂[0, s]) :
    forwardLip p q 4 = √2 ∧ inverseLip p q 4 = √2 := by
  obtain ⟨p0, p1, p2, p3⟩ := p_vals p hp
  constructor
  · refine forwardLip_eq p q 4 (Real.sqrt_nonneg _) (fun i j hij hj => ?_) (i := 0) (j := 1)
      (by norm_num) (by norm_num) ?_
    · apply ratio_le_sqrt _ _ (by norm_num)
      interval_cases j <;> interval_cases i <;>
        simp only [p0, p1, p2, p3, h0, h1, h2, h3, nsq_sub] <;> nlinarith
    · apply sqrt_le_ratio _ _ (by norm_num)
      · rw [p0, p1]; apply norm_pos_iff.2; rw [sub_ne_zero]; exact mk_ne _ _ _ _ (by norm_num)
      · simp only [p0, p1, h0, h1, nsq_sub]; nlinarith
  · refine forwardLip_eq q p 4 (Real.sqrt_nonneg _) (fun i j hij hj => ?_) (i := 0) (j := 2)
      (by norm_num) (by norm_num) ?_
    · apply ratio_le_sqrt _ _ (by norm_num)
      interval_cases j <;> interval_cases i <;>
        simp only [p0, p1, p2, p3, h0, h1, h2, h3, nsq_sub] <;> nlinarith
    · apply sqrt_le_ratio _ _ (by norm_num)
      · rw [h0, h2]; apply norm_pos_iff.2; rw [sub_ne_zero]; exact mk_ne _ _ _ _ (by norm_num)
      · simp only [p0, p2, h0, h2, nsq_sub]; nlinarith

end Ulam.P165.CircleGreedy

end
