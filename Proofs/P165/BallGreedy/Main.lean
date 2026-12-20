module

public import Spec.P165Statements

namespace Ulam.P165.BallGreedy

open Metric

variable {d : ℕ}

/-- Upper bound for `forwardLip` by a common bound. -/
theorem forwardLip_le {p q : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} (hn : 0 < n) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i j : Fin n, i < j → ‖q i - q j‖ / ‖p i - p j‖ ≤ C) :
    forwardLip p q n ≤ C := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold forwardLip
  refine ciSup_le fun i => ciSup_le fun j => ?_
  split_ifs with hij
  · exact h i j hij
  · exact hC

/-- Each ratio is a lower bound for `forwardLip`. -/
theorem le_forwardLip {p q : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} (i j : Fin n) (hij : i < j) :
    ‖q i - q j‖ / ‖p i - p j‖ ≤ forwardLip p q n := by
  unfold forwardLip
  have h1 : ∀ i' : Fin n, BddAbove (Set.range fun j' : Fin n =>
      if i' < j' then ‖q i' - q j'‖ / ‖p i' - p j'‖ else 0) := fun _ => Set.finite_range _ |>.bddAbove
  have h2 : BddAbove (Set.range fun i' : Fin n => ⨆ j' : Fin n,
      if i' < j' then ‖q i' - q j'‖ / ‖p i' - p j'‖ else 0) := Set.finite_range _ |>.bddAbove
  refine le_trans ?_ (le_ciSup h2 i)
  refine le_trans ?_ (le_ciSup (h1 i) j)
  simp [hij]

theorem forwardLip_two_eq {p q : ℕ → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (h : ‖q 0 - q 1‖ / ‖p 0 - p 1‖ = c) (hc : 0 ≤ c) : forwardLip p q 2 = c := by
  apply le_antisymm
  · apply forwardLip_le (by norm_num) hc
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have := le_forwardLip (p := p) (q := q) (n := 2) 0 1 (by decide)
    simpa [h] using this

theorem forwardLip_three_le {p q : ℕ → EuclideanSpace ℝ (Fin d)} {C : ℝ} (hC : 0 ≤ C)
    (h01 : ‖q 0 - q 1‖ / ‖p 0 - p 1‖ ≤ C) (h02 : ‖q 0 - q 2‖ / ‖p 0 - p 2‖ ≤ C)
    (h12 : ‖q 1 - q 2‖ / ‖p 1 - p 2‖ ≤ C) : forwardLip p q 3 ≤ C := by
  apply forwardLip_le (by norm_num) hC
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem le_forwardLip_three_01 {p q : ℕ → EuclideanSpace ℝ (Fin d)} :
    ‖q 0 - q 1‖ / ‖p 0 - p 1‖ ≤ forwardLip p q 3 := by
  simpa using le_forwardLip (p := p) (q := q) (n := 3) 0 1 (by decide)

theorem le_forwardLip_three_02 {p q : ℕ → EuclideanSpace ℝ (Fin d)} :
    ‖q 0 - q 2‖ / ‖p 0 - p 2‖ ≤ forwardLip p q 3 := by
  simpa using le_forwardLip (p := p) (q := q) (n := 3) 0 2 (by decide)

theorem le_forwardLip_three_12 {p q : ℕ → EuclideanSpace ℝ (Fin d)} :
    ‖q 1 - q 2‖ / ‖p 1 - p 2‖ ≤ forwardLip p q 3 := by
  simpa using le_forwardLip (p := p) (q := q) (n := 3) 1 2 (by decide)

theorem norm_e1 [NeZero d] : ‖e1 d‖ = 1 := by
  simp [e1, PiLp.norm_single]

theorem norm_smul_e1_sub [NeZero d] (a b : ℝ) : ‖a • e1 d - b • e1 d‖ = |a - b| := by
  rw [← sub_smul, norm_smul, norm_e1, mul_one, Real.norm_eq_abs]

theorem e1_ne_zero [NeZero d] : e1 d ≠ 0 := by
  intro h; have := norm_e1 (d := d); rw [h, norm_zero] at this; norm_num at this

theorem smul_e1_inj [NeZero d] {a b : ℝ} (h : a • e1 d = b • e1 d) : a = b := by
  have := norm_smul_e1_sub (d := d) a b
  rw [h, sub_self, norm_zero] at this
  have := abs_eq_zero.mp this.symm
  linarith

section data

variable [NeZero d] {p q : ℕ → EuclideanSpace ℝ (Fin d)}

theorem q0_eq (hq : ∀ i < 2, q i = ballQ d i) : q 0 = (0 : ℝ) • e1 d := by
  rw [hq 0 (by norm_num), zero_smul]; rfl

theorem q1_eq (hq : ∀ i < 2, q i = ballQ d i) : q 1 = (1 / 4 : ℝ) • e1 d := hq 1 (by norm_num)

theorem p0_eq (hp : ∀ i < 3, p i = ballP d i) : p 0 = (-3 / 4 : ℝ) • e1 d := hp 0 (by norm_num)
theorem p1_eq (hp : ∀ i < 3, p i = ballP d i) : p 1 = (-1 / 2 : ℝ) • e1 d := hp 1 (by norm_num)
theorem p2_eq (hp : ∀ i < 3, p i = ballP d i) : p 2 = (3 / 4 : ℝ) • e1 d := hp 2 (by norm_num)

theorem fwd2 (hp : ∀ i < 3, p i = ballP d i) (hq : ∀ i < 2, q i = ballQ d i) :
    forwardLip p q 2 = 1 := by
  apply forwardLip_two_eq _ zero_le_one
  rw [q0_eq hq, q1_eq hq, p0_eq hp, p1_eq hp, norm_smul_e1_sub, norm_smul_e1_sub]
  norm_num [abs_of_neg, abs_of_pos]

theorem inv2 (hp : ∀ i < 3, p i = ballP d i) (hq : ∀ i < 2, q i = ballQ d i) :
    inverseLip p q 2 = 1 := by
  unfold inverseLip
  apply forwardLip_two_eq _ zero_le_one
  rw [q0_eq hq, q1_eq hq, p0_eq hp, p1_eq hp, norm_smul_e1_sub, norm_smul_e1_sub]
  norm_num [abs_of_neg, abs_of_pos]

/-- Lower bound on the objective at step 3 for any third image `q 2 ≠ 0`. -/
theorem obj_lower (hp : ∀ i < 3, p i = ballP d i) (hq : ∀ i < 2, q i = ballQ d i) :
    1 + (3 / 2) / ‖q 2‖ ≤ objective p q 3 := by
  unfold objective inverseLip
  have h1 := le_forwardLip_three_01 (p := p) (q := q)
  have h2 := le_forwardLip_three_02 (p := q) (q := p)
  rw [q0_eq hq, q1_eq hq, p0_eq hp, p1_eq hp, norm_smul_e1_sub, norm_smul_e1_sub] at h1
  rw [q0_eq hq, p0_eq hp, p2_eq hp, norm_smul_e1_sub, zero_smul, zero_sub, norm_neg] at h2
  norm_num [abs_of_neg, abs_of_pos] at h1 h2
  linarith

theorem obj_eq (hp : ∀ i < 3, p i = ballP d i) (hq : ∀ i < 2, q i = ballQ d i)
    (h2 : q 2 = -e1 d) : objective p q 3 = 5 / 2 := by
  have hq2 : q 2 = (-1 : ℝ) • e1 d := by rw [h2, neg_one_smul]
  have hf : forwardLip p q 3 = 1 := by
    apply le_antisymm
    · apply forwardLip_three_le zero_le_one <;>
      · simp only [q0_eq hq, q1_eq hq, hq2, p0_eq hp, p1_eq hp, p2_eq hp, norm_smul_e1_sub]
        norm_num [abs_of_neg, abs_of_pos]
    · have h := le_forwardLip_three_01 (p := p) (q := q)
      rw [q0_eq hq, q1_eq hq, p0_eq hp, p1_eq hp, norm_smul_e1_sub, norm_smul_e1_sub] at h
      norm_num [abs_of_neg, abs_of_pos] at h
      exact h
  have hi : inverseLip p q 3 = 3 / 2 := by
    unfold inverseLip
    apply le_antisymm
    · apply forwardLip_three_le (by norm_num) <;>
      · simp only [q0_eq hq, q1_eq hq, hq2, p0_eq hp, p1_eq hp, p2_eq hp, norm_smul_e1_sub]
        norm_num [abs_of_neg, abs_of_pos]
    · have h := le_forwardLip_three_02 (p := q) (q := p)
      rw [q0_eq hq, hq2, p0_eq hp, p2_eq hp, norm_smul_e1_sub, norm_smul_e1_sub] at h
      norm_num [abs_of_neg, abs_of_pos] at h
      exact h
  unfold objective; rw [hf, hi]; norm_num

end data

end Ulam.P165.BallGreedy

namespace Ulam.P165

open Ulam.P165.BallGreedy

public theorem thm6GreedyStep : Thm6GreedyStepStatement := by
  intro d _ p q hp hq
  have hupd : ∀ x : EuclideanSpace ℝ (Fin d),
      ∀ i < 2, Function.update q 2 x i = ballQ d i := by
    intro x i hi
    rw [Function.update_of_ne (by omega)]; exact hq i hi
  have hne1 : -e1 d ≠ ballQ d 1 := by
    intro h
    have h' : (-1 : ℝ) • e1 d = (1 / 4 : ℝ) • e1 d := by rw [neg_one_smul]; exact h
    have := smul_e1_inj h'; norm_num at this
  have hne0 : -e1 d ≠ ballQ d 0 := by
    intro h; exact e1_ne_zero (neg_eq_zero.mp h)
  have hmem : -e1 d ∈ ball d := by
    simp [ball, norm_e1]
  have hobj : objective p (Function.update q 2 (-e1 d)) 3 = 5 / 2 :=
    obj_eq hp (hupd _) (by simp)
  refine ⟨fwd2 hp hq, inv2 hp hq, ⟨by simpa using hmem, ?_, ?_⟩, hobj, ?_⟩
  · intro i hi
    simp only [Function.update_self]
    rw [Function.update_of_ne (by omega), hq i hi]
    interval_cases i
    · exact hne0
    · exact hne1
  · intro x hx hxne
    rw [Function.update_idem, hobj]
    have hx0 : x ≠ 0 := by
      have := hxne 0 (by norm_num)
      rwa [Function.update_of_ne (by omega), hq 0 (by norm_num)] at this
    have hlow := obj_lower hp (hupd x)
    simp only [Function.update_self] at hlow
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxle : ‖x‖ ≤ 1 := by simpa [ball] using hx
    have : 3 / 2 ≤ (3 / 2) / ‖x‖ := by
      rw [le_div_iff₀ hxpos]; nlinarith
    linarith
  · rintro ⟨hmem2, hne, hmin⟩
    have h := hmin (-e1 d) hmem (by
      intro i hi; rw [hq i hi]; interval_cases i
      · exact hne0
      · exact hne1)
    rw [hobj] at h
    have hlow := obj_lower hp hq
    have hq20 : q 2 ≠ 0 := by
      have := hne 0 (by norm_num); rwa [hq 0 (by norm_num)] at this
    have hpos : 0 < ‖q 2‖ := norm_pos_iff.mpr hq20
    have hle : ‖q 2‖ ≤ 1 := by simpa [ball] using hmem2
    have : (3 / 2) / ‖q 2‖ ≤ 3 / 2 := by linarith
    rw [div_le_iff₀ hpos] at this
    linarith

/-- Every minimizer at the third step of Theorem 6 lies on the boundary sphere. -/
public theorem ball_greedy_boundary : ∀ (d : ℕ) [NeZero d] (p q : ℕ → EuclideanSpace ℝ (Fin d)),
    (∀ i < 3, p i = ballP d i) → (∀ i < 2, q i = ballQ d i) →
    IsGreedyChoice (ball d) p q 2 → ‖q 2‖ = 1 := by
  intro d _ p q hp hq
  exact (thm6GreedyStep d p q hp hq).2.2.2.2

end Ulam.P165
