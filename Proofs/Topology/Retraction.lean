module

public import Mathlib

/-!
# The ray retraction of a fixed-point-free `C¹` self-map of the ball
-/

namespace Ulam.InvDom

open Set Metric

/-- If a `C¹` map `g` sends `B` into `B` without fixed points, the map sending `x` to the point
where the ray from `g x` through `x` leaves the ball is a `C¹` retraction on a neighbourhood. -/
public theorem exists_retraction_of_no_fixed {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : ContDiff ℝ 1 g)
    (hgB : MapsTo g (closedBall 0 1) (closedBall 0 1))
    (hfix : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x ≠ x) :
    ∃ (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (U : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen U ∧ closedBall 0 1 ⊆ U ∧ ContDiffOn ℝ 1 r U ∧
      MapsTo r (closedBall 0 1) (sphere 0 1) ∧
      ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x := by
  classical
  set w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x - g x with hw
  set a : EuclideanSpace ℝ (Fin n) → ℝ := fun x => inner ℝ (w x) (w x) with ha
  set b : EuclideanSpace ℝ (Fin n) → ℝ := fun x => inner ℝ x (w x) with hb
  set c : EuclideanSpace ℝ (Fin n) → ℝ := fun x => inner ℝ x x - 1 with hc
  set D : EuclideanSpace ℝ (Fin n) → ℝ := fun x => b x ^ 2 - a x * c x with hD
  set s : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (-b x + Real.sqrt (D x)) / a x with hs
  set U : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < a x ∧ 0 < D x} with hU
  have hwC : ContDiff ℝ 1 w := contDiff_id.sub hg
  have haC : ContDiff ℝ 1 a := hwC.inner ℝ hwC
  have hbC : ContDiff ℝ 1 b := contDiff_id.inner ℝ hwC
  have hcC : ContDiff ℝ 1 c := (contDiff_id.inner ℝ contDiff_id).sub contDiff_const
  have hDC : ContDiff ℝ 1 D := (hbC.pow 2).sub (haC.mul hcC)
  -- expansions
  have exp_a : ∀ x, a x = inner ℝ x x - 2 * inner ℝ x (g x) + inner ℝ (g x) (g x) := by
    intro x
    simp only [ha, hw, inner_sub_left, inner_sub_right, real_inner_comm x (g x)]
    ring
  have exp_b : ∀ x, b x = inner ℝ x x - inner ℝ x (g x) := by
    intro x
    simp only [hb, hw, inner_sub_right]
  have hBU : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ U := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    have hgx1 : ‖g x‖ ≤ 1 := by simpa using hgB hx
    have hXX : inner ℝ x x ≤ 1 := by
      rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg x]
    have hZZ : inner ℝ (g x) (g x) ≤ 1 := by
      rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg (g x)]
    have hapos : 0 < a x := by
      have hne : w x ≠ 0 := sub_ne_zero.mpr (hfix x hx).symm
      simpa [ha] using (real_inner_self_pos (x := w x)).mpr hne
    refine ⟨hapos, ?_⟩
    by_contra hDle
    push Not at hDle
    have hcle : c x ≤ 0 := by simp only [hc]; linarith
    have hac : a x * c x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hapos.le hcle
    have hDx : D x = b x ^ 2 - a x * c x := rfl
    have hb0 : b x ^ 2 = 0 := by nlinarith [sq_nonneg (b x)]
    have hac0 : a x * c x = 0 := by nlinarith [sq_nonneg (b x)]
    have hc0 : c x = 0 := by
      rcases mul_eq_zero.mp hac0 with h | h
      · exact absurd h hapos.ne'
      · exact h
    have hb0' : b x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb0
    have h1 : inner ℝ x x = 1 := by simp only [hc] at hc0; linarith
    rw [exp_b] at hb0'
    rw [exp_a] at hapos
    linarith
  refine ⟨fun x => x + s x • w x, U, ?_, hBU, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const haC.continuous).inter
      (isOpen_lt continuous_const hDC.continuous)
  · have hsC : ContDiffOn ℝ 1 s U := by
      have h1 : ContDiffOn ℝ 1 (fun x => -b x + Real.sqrt (D x)) U :=
        hbC.contDiffOn.neg.add (hDC.contDiffOn.sqrt fun x hx => hx.2.ne')
      exact h1.div haC.contDiffOn fun x hx => hx.1.ne'
    exact contDiffOn_id.add (hsC.smul hwC.contDiffOn)
  · intro x hx
    have hxU : x ∈ U := hBU hx
    have hapos : 0 < a x := hxU.1
    have hDpos : 0 < D x := hxU.2
    have hsq : (a x * s x + b x) = Real.sqrt (D x) := by
      simp only [hs]; field_simp; ring
    have hsq2 : (a x * s x + b x) ^ 2 = D x := by
      rw [hsq, Real.sq_sqrt hDpos.le]
    have hquad : a x * s x ^ 2 + 2 * b x * s x + c x = 0 := by
      have : a x * (a x * s x ^ 2 + 2 * b x * s x + c x) = 0 := by
        simp only [hD] at hsq2; nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hapos.ne'
      · exact h
    have hn : inner ℝ (x + s x • w x) (x + s x • w x) = 1 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      have : inner ℝ x x = c x + 1 := by simp only [hc]; ring
      have hbx : inner ℝ x (w x) = b x := rfl
      have hax : inner ℝ (w x) (w x) = a x := rfl
      rw [real_inner_comm x (w x), this, hbx, hax]
      linarith
    rw [real_inner_self_eq_norm_sq] at hn
    have : ‖x + s x • w x‖ = 1 := by
      have h0 := norm_nonneg (x + s x • w x)
      nlinarith
    simpa using this
  · intro x hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := sphere_subset_closedBall hx
    have hgx1 : ‖g x‖ ≤ 1 := by simpa using hgB hxB
    have hXX : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx1]; norm_num
    have hc0 : c x = 0 := by simp only [hc, hXX]; ring
    have hY : inner ℝ x (g x) ≤ 1 := by
      calc inner ℝ x (g x) ≤ ‖x‖ * ‖g x‖ := real_inner_le_norm _ _
        _ ≤ 1 := by rw [hx1, one_mul]; exact hgx1
    have hb0 : 0 ≤ b x := by rw [exp_b, hXX]; linarith
    have hDx : D x = b x ^ 2 := by simp only [hD, hc0, mul_zero, sub_zero]
    have hs0 : s x = 0 := by
      simp only [hs, hDx, Real.sqrt_sq hb0, neg_add_cancel, zero_div]
    simp [hs0]

end Ulam.InvDom
