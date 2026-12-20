module

public import Proofs.P165.CircleGreedy.Topology

@[expose] public section

namespace Ulam.P165.CircleGreedy

open Metric Real Set

theorem inv_ge_sqrt5 (p q : ℕ → EuclideanSpace ℝ (Fin 2)) (hp : ∀ i < 4, p i = circleP i)
    (h0 : q 0 = !₂[1, 0]) (hq3 : q 3 ∈ circle) (hne : q 3 ≠ q 0) (hx : 4 / 5 < q 3 0) :
    √5 ≤ inverseLip p q 4 := by
  obtain ⟨p0, -, -, p3⟩ := p_vals p hp
  refine le_trans ?_ (le_forwardLip q p (i := 0) (j := 3) (by norm_num) (by norm_num))
  apply sqrt_le_ratio _ _ (by norm_num)
  · exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  · have hc := (mem_circle_iff _).1 hq3
    rw [p0, p3, h0, eq_mk (q 3), nsq_sub, nsq_sub]
    nlinarith

theorem sqrt2_lt_sqrt5 : √2 < √5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem obj_ge (p q : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (hs : s ^ 2 = 1)
    (hp : ∀ i < 4, p i = circleP i)
    (h0 : q 0 = !₂[1, 0]) (h1 : q 1 = !₂[3 / 5, s * (4 / 5)]) (h2 : q 2 = !₂[4 / 5, s * (3 / 5)]) :
    √2 ≤ forwardLip p q 4 ∧ √2 ≤ inverseLip p q 4 := by
  obtain ⟨a, b⟩ := lip3 p q s hs hp h0 h1 h2
  exact ⟨a ▸ forwardLip_mono p q (by norm_num), b ▸ forwardLip_mono q p (by norm_num)⟩

theorem obj_upd (p q : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (hs : s ^ 2 = 1)
    (hp : ∀ i < 4, p i = circleP i)
    (h0 : q 0 = !₂[1, 0]) (h1 : q 1 = !₂[3 / 5, s * (4 / 5)]) (h2 : q 2 = !₂[4 / 5, s * (3 / 5)]) :
    forwardLip p (Function.update q 3 !₂[0, s]) 4 = √2 ∧
      inverseLip p (Function.update q 3 !₂[0, s]) 4 = √2 := by
  apply lip4 p _ s hs hp
  · rw [Function.update_of_ne (by norm_num), h0]
  · rw [Function.update_of_ne (by norm_num), h1]
  · rw [Function.update_of_ne (by norm_num), h2]
  · rw [Function.update_self]

/-- Greedy step bound: a greedy choice has objective `≤ 2√2`. -/
theorem greedy_obj_le (p q : ℕ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (hs : s ^ 2 = 1)
    (hp : ∀ i < 4, p i = circleP i)
    (h0 : q 0 = !₂[1, 0]) (h1 : q 1 = !₂[3 / 5, s * (4 / 5)]) (h2 : q 2 = !₂[4 / 5, s * (3 / 5)])
    (hg : IsGreedyChoice circle p q 3) : objective p q 4 ≤ 2 * √2 := by
  have hm : (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) ∈ circle := mk_mem_circle _ _ (by linarith)
  have hne : ∀ i < 3, (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) ≠ q i := by
    intro i hi
    interval_cases i
    · rw [h0]; exact mk_ne _ _ _ _ (Or.inl (by norm_num))
    · rw [h1]; exact mk_ne _ _ _ _ (Or.inl (by norm_num))
    · rw [h2]; exact mk_ne _ _ _ _ (Or.inl (by norm_num))
  have := hg.2.2 _ hm hne
  obtain ⟨a, b⟩ := obj_upd p q s hs hp h0 h1 h2
  unfold objective at this ⊢
  rw [a, b] at this
  linarith

/-- Reflection `(x, y) ↦ (x, -y)`. -/
noncomputable def refl (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[v 0, -(v 1)]

theorem refl_coord (v : EuclideanSpace ℝ (Fin 2)) : refl v 0 = v 0 ∧ refl v 1 = -(v 1) := by
  simp [refl]

theorem refl_refl (v : EuclideanSpace ℝ (Fin 2)) : refl (refl v) = v := by
  rw [eq_mk v]; simp [refl]

theorem refl_mem_iff (v : EuclideanSpace ℝ (Fin 2)) : refl v ∈ circle ↔ v ∈ circle := by
  rw [mem_circle_iff, mem_circle_iff, (refl_coord v).1, (refl_coord v).2, neg_sq]

theorem refl_cont : Continuous refl :=
  continuous_mk (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1).neg

/-- Extension facts for the reflected targets. -/
theorem extends_core_refl (p q : ℕ → EuclideanSpace ℝ (Fin 2)) (hp : ∀ i < 4, p i = circleP i)
    (hq : ∀ i < 3, q i = circleQReflected i) (hext : ExtendsToContinuousInjection circle p q 4) :
    q 3 ∈ circle ∧ q 3 ≠ q 0 ∧ 4 / 5 < q 3 0 := by
  obtain ⟨F, ⟨hFc, hFm, hFi⟩, hFp⟩ := hext
  obtain ⟨q0, q1, q2⟩ := qr_vals q hq
  have hext' : ExtendsToContinuousInjection circle p (fun i => refl (q i)) 4 := by
    refine ⟨fun v => refl (F v), ⟨refl_cont.comp_continuousOn hFc,
      fun v hv => (refl_mem_iff _).2 (hFm hv), fun v hv w hw h => hFi hv hw ?_⟩, ?_⟩
    · have := congrArg refl h; simpa only [refl_refl] using this
    · intro i hi; simp only [hFp i hi]
  have hq' : ∀ i < 3, (fun i => refl (q i)) i = circleQ i := by
    intro i hi
    interval_cases i
    · simp only [q0, refl, circleQ]; simp
    · simp only [q1, refl, circleQ]; simp; norm_num
    · simp only [q2, refl, circleQ]; simp; norm_num
  obtain ⟨a, b, c⟩ := extends_core p _ hp hq' hext'
  refine ⟨(refl_mem_iff _).1 a, fun h => b (by simp only [h]), ?_⟩
  simpa only [(refl_coord _).1] using c

end Ulam.P165.CircleGreedy

namespace Ulam.P165

open Metric Real Set CircleGreedy

/-- Every greedy choice at step 4 (index 3) for the data of Theorem 4 destroys extendability. -/
public theorem circle_greedy_not_extends (p q : ℕ → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ i < 4, p i = circleP i) (hq : ∀ i < 3, q i = circleQ i)
    (hg : IsGreedyChoice circle p q 3) : ¬ ExtendsToContinuousInjection circle p q 4 := by
  intro hext
  obtain ⟨q0, q1, q2⟩ := q_vals q hq
  have h1 : q 1 = !₂[3 / 5, 1 * (4 / 5)] := by rw [one_mul]; exact q1
  have h2 : q 2 = !₂[4 / 5, 1 * (3 / 5)] := by rw [one_mul]; exact q2
  obtain ⟨a, b, c⟩ := extends_core p q hp hq hext
  have h5 := inv_ge_sqrt5 p q hp q0 a b c
  have hf := (obj_ge p q 1 (by norm_num) hp q0 h1 h2).1
  have hle := greedy_obj_le p q 1 (by norm_num) hp q0 h1 h2 hg
  unfold objective at hle
  linarith [sqrt2_lt_sqrt5]

/-- Same for the reflected targets of Remark 5. -/
public theorem circle_greedy_not_extends_reflected (p q : ℕ → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ i < 4, p i = circleP i) (hq : ∀ i < 3, q i = circleQReflected i)
    (hg : IsGreedyChoice circle p q 3) : ¬ ExtendsToContinuousInjection circle p q 4 := by
  intro hext
  obtain ⟨q0, q1, q2⟩ := qr_vals q hq
  have h1 : q 1 = !₂[3 / 5, (-1) * (4 / 5)] := by rw [q1]; norm_num
  have h2 : q 2 = !₂[4 / 5, (-1) * (3 / 5)] := by rw [q2]; norm_num
  obtain ⟨a, b, c⟩ := extends_core_refl p q hp hq hext
  have h5 := inv_ge_sqrt5 p q hp q0 a b c
  have hf := (obj_ge p q (-1) (by norm_num) hp q0 h1 h2).1
  have hle := greedy_obj_le p q (-1) (by norm_num) hp q0 h1 h2 hg
  unfold objective at hle
  linarith [sqrt2_lt_sqrt5]

/-- Theorem 4, the critical fourth step. -/
public theorem thm4GreedyStep : Thm4GreedyStepStatement := by
  intro p q hp hq
  obtain ⟨q0, q1, q2⟩ := q_vals q hq
  have h1 : q 1 = !₂[3 / 5, 1 * (4 / 5)] := by rw [one_mul]; exact q1
  have h2 : q 2 = !₂[4 / 5, 1 * (3 / 5)] := by rw [one_mul]; exact q2
  obtain ⟨L3, L3'⟩ := lip3 p q 1 (by norm_num) hp q0 h1 h2
  have hmin : circleMinimizer = !₂[0, (1 : ℝ)] := rfl
  obtain ⟨U4, U4'⟩ := obj_upd p q 1 (by norm_num) hp q0 h1 h2
  rw [← hmin] at U4 U4'
  have hobj : objective p (Function.update q 3 circleMinimizer) 4 = 2 * √2 := by
    unfold objective; rw [U4, U4']; ring
  refine ⟨L3, L3', ⟨?_, ?_, ?_⟩, hobj, fun hg => ?_⟩
  · rw [Function.update_self, hmin]; exact mk_mem_circle _ _ (by norm_num)
  · intro i hi
    rw [Function.update_self, Function.update_of_ne (by omega), hmin]
    interval_cases i
    · rw [q0]; exact mk_ne _ _ _ _ (Or.inl (by norm_num))
    · rw [q1]; exact mk_ne _ _ _ _ (Or.inl (by norm_num))
    · rw [q2]; exact mk_ne _ _ _ _ (Or.inl (by norm_num))
  · intro x _ _
    show objective p (Function.update q 3 circleMinimizer) 4 ≤ _
    rw [hobj]
    have := obj_ge p (Function.update (Function.update q 3 circleMinimizer) 3 x) 1 (by norm_num) hp
      (by rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), q0])
      (by rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), h1])
      (by rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), h2])
    unfold objective; linarith [this.1, this.2]
  · have hle := greedy_obj_le p q 1 (by norm_num) hp q0 h1 h2 hg
    have hge := obj_ge p q 1 (by norm_num) hp q0 h1 h2
    unfold objective at hle
    exact ⟨by linarith [hge.1, hge.2], by linarith [hge.1, hge.2],
      circle_greedy_not_extends p q hp hq hg⟩

/-- Remark 5, robustness. -/
public theorem remark5Robust : Remark5RobustStatement := by
  intro p q hp hq _ _
  obtain ⟨q0, q1, q2⟩ := q_vals q hq
  have h1 : q 1 = !₂[3 / 5, 1 * (4 / 5)] := by rw [one_mul]; exact q1
  have h2 : q 2 = !₂[4 / 5, 1 * (3 / 5)] := by rw [one_mul]; exact q2
  have key : ExtendsToContinuousInjection circle p q 4 →
      √5 ≤ inverseLip p q 4 ∧ √2 ≤ forwardLip p q 4 := by
    intro hext
    obtain ⟨a, b, c⟩ := extends_core p q hp hq hext
    exact ⟨inv_ge_sqrt5 p q hp q0 a b c, (obj_ge p q 1 (by norm_num) hp q0 h1 h2).1⟩
  refine ⟨key, fun hlt hext => ?_⟩
  have := key hext
  unfold objective at hlt
  linarith [this.1, this.2]

/-- Remark 5, third part: every greedy choice for the reflected targets destroys
extendability (exactly the third conjunct of `Remark5OrientationStatement`). -/
public theorem remark5Greedy : ∀ p q : ℕ → EuclideanSpace ℝ (Fin 2), (∀ i < 4, p i = circleP i) →
    (∀ i < 3, q i = circleQReflected i) → IsGreedyChoice circle p q 3 →
    ¬ ExtendsToContinuousInjection circle p q 4 :=
  circle_greedy_not_extends_reflected

end Ulam.P165

end
