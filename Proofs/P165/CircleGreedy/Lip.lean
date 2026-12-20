module

public import Spec.P165Statements

@[expose] public section

namespace Ulam.P165.CircleGreedy

open Metric

theorem term_nonneg {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (i j : Fin n) :
    0 ≤ (if i < j then ‖q i - q j‖ / ‖p i - p j‖ else 0) := by
  split_ifs <;> positivity

theorem forwardLip_nonneg {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 ≤ forwardLip p q n :=
  Real.iSup_nonneg fun i => Real.iSup_nonneg fun j => term_nonneg p q i j

theorem forwardLip_le {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i j, i < j → j < n → ‖q i - q j‖ / ‖p i - p j‖ ≤ C) :
    forwardLip p q n ≤ C := by
  unfold forwardLip
  refine Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) hC) hC
  split_ifs with hij
  · exact h i j hij j.isLt
  · exact hC

theorem le_forwardLip {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} {i j : ℕ}
    (hij : i < j) (hj : j < n) : ‖q i - q j‖ / ‖p i - p j‖ ≤ forwardLip p q n := by
  unfold forwardLip
  have hb : ∀ a : Fin n, BddAbove (Set.range fun b : Fin n =>
      if a < b then ‖q a - q b‖ / ‖p a - p b‖ else 0) := fun a => (Set.finite_range _).bddAbove
  have hb2 : BddAbove (Set.range fun a : Fin n => ⨆ b : Fin n,
      if a < b then ‖q a - q b‖ / ‖p a - p b‖ else 0) := (Set.finite_range _).bddAbove
  refine le_ciSup_of_le hb2 ⟨i, hij.trans hj⟩ (le_ciSup_of_le (hb _) ⟨j, hj⟩ ?_)
  have : (⟨i, hij.trans hj⟩ : Fin n) < ⟨j, hj⟩ := hij
  simp [this]

theorem forwardLip_mono {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) {n m : ℕ} (hnm : n ≤ m) :
    forwardLip p q n ≤ forwardLip p q m :=
  forwardLip_le p q n (forwardLip_nonneg p q m)
    (fun _ _ hij hj => le_forwardLip p q hij (lt_of_lt_of_le hj hnm))

theorem forwardLip_eq {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i j, i < j → j < n → ‖q i - q j‖ / ‖p i - p j‖ ≤ C)
    {i j : ℕ} (hij : i < j) (hj : j < n) (he : C ≤ ‖q i - q j‖ / ‖p i - p j‖) :
    forwardLip p q n = C :=
  le_antisymm (forwardLip_le p q n hC h) (he.trans (le_forwardLip p q hij hj))

theorem ratio_le_sqrt {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : 0 ≤ C)
    (h : ‖u‖ ^ 2 ≤ C * ‖v‖ ^ 2) : ‖u‖ / ‖v‖ ≤ √C := by
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · rw [← hv, div_zero]; exact Real.sqrt_nonneg _
  rw [div_le_iff₀ hv]
  have h1 : √(‖u‖ ^ 2) ≤ √(C * ‖v‖ ^ 2) := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

theorem sqrt_le_ratio {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : 0 ≤ C)
    (hv : 0 < ‖v‖) (h : C * ‖v‖ ^ 2 ≤ ‖u‖ ^ 2) : √C ≤ ‖u‖ / ‖v‖ := by
  rw [le_div_iff₀ hv]
  have h1 : √(C * ‖v‖ ^ 2) ≤ √(‖u‖ ^ 2) := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

theorem nsq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem nsq_sub (a b c e : ℝ) : ‖!₂[a, b] - !₂[c, e]‖ ^ 2 = (a - c) ^ 2 + (b - e) ^ 2 := by
  rw [nsq]; simp

theorem nsq_mk (a b : ℝ) : ‖!₂[a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [nsq]; simp

theorem mem_circle_iff (x : EuclideanSpace ℝ (Fin 2)) : x ∈ circle ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← nsq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have := norm_nonneg x
    nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ + 1)]

theorem mk_mem_circle (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : !₂[a, b] ∈ circle := by
  rw [mem_circle_iff]; simpa using h

theorem mk_ne (a b c e : ℝ) (h : a ≠ c ∨ b ≠ e) : !₂[a, b] ≠ !₂[c, e] := by
  intro hh
  rcases h with h | h
  · exact h (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hh)
  · exact h (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hh)

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => (!₂[f x, g x] : EuclideanSpace ℝ (Fin 2)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg

end Ulam.P165.CircleGreedy

end
