module

public import Spec.P165Statements

/-!
# An explicit smooth orientation-reversing diffeomorphism of the circle

Inversion in the circle centred at `(1, 2/5)` with squared radius `4/25` (orthogonal to the
unit circle). It fixes `(1,0)` and swaps `(4/5,3/5)` and `(3/5,4/5)`.
-/

open Metric Set
open scoped Manifold ContDiff

namespace Ulam.P165.CircleDiffeo

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def N (x : E2) : ℝ := (x 0 - 1) ^ 2 + (x 1 - 2 / 5) ^ 2

/-- Inversion in the circle with centre `(1, 2/5)` and squared radius `4/25`. -/
noncomputable def inv (x : E2) : E2 :=
  !₂[1 + 4 / 25 * (x 0 - 1) / N x, 2 / 5 + 4 / 25 * (x 1 - 2 / 5) / N x]

/-- Reflection in the first coordinate axis. -/
noncomputable def refl (x : E2) : E2 := !₂[x 0, -x 1]

lemma inv0 (x : E2) : inv x 0 = 1 + 4 / 25 * (x 0 - 1) / N x := by simp [inv]
lemma inv1 (x : E2) : inv x 1 = 2 / 5 + 4 / 25 * (x 1 - 2 / 5) / N x := by simp [inv]
lemma refl0 (x : E2) : refl x 0 = x 0 := by simp [refl]
lemma refl1 (x : E2) : refl x 1 = - x 1 := by simp [refl]

lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun x : E2 => x i) :=
  contDiff_piLp_apply (p := 2)

lemma contDiffOn_inv : ContDiffOn ℝ ∞ inv {x | N x ≠ 0} := by
  have h0 := contDiff_coord 0
  have h1 := contDiff_coord 1
  apply contDiffOn_piLp'
  intro i
  fin_cases i
  · simp only [inv]
    simp
    apply ContDiffOn.add contDiffOn_const
    apply ContDiffOn.div
    · fun_prop
    · unfold N; fun_prop
    · intro x hx; exact hx
  · simp only [inv]
    simp
    apply ContDiffOn.add contDiffOn_const
    apply ContDiffOn.div
    · fun_prop
    · unfold N; fun_prop
    · intro x hx; exact hx

lemma contDiff_refl : ContDiff ℝ ∞ refl := by
  have h0 := contDiff_coord 0
  have h1 := contDiff_coord 1
  apply contDiff_piLp'
  intro i
  fin_cases i
  · simpa [refl] using h0
  · simpa [refl] using h1.neg

lemma normsq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

lemma mem_sphere_iff' (x : E2) : x ∈ sphere (0 : E2) 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← normsq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have := norm_nonneg x
    nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ + 1)]

lemma N_eq (x : E2) (hx : x 0 ^ 2 + x 1 ^ 2 = 1) : N x = 54 / 25 - 2 * x 0 - 4 / 5 * x 1 := by
  unfold N; linear_combination hx

lemma N_pos (x : E2) (hx : x 0 ^ 2 + x 1 ^ 2 = 1) : 0 < N x := by
  unfold N
  rcases (add_nonneg (sq_nonneg (x 0 - 1)) (sq_nonneg (x 1 - 2/5))).lt_or_eq with h | h
  · exact h
  · exfalso
    have a : x 0 - 1 = 0 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 2/5)]
    have b : x 1 - 2/5 = 0 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 2/5)]
    have : x 0 = 1 := by linarith
    have : x 1 = 2/5 := by linarith
    nlinarith

lemma real_sphere (u v : ℝ) (hc : u^2 + v^2 = 1) (hn : (u - 1) ^ 2 + (v - 2 / 5) ^ 2 ≠ 0) :
    (1 + 4 / 25 * (u - 1) / ((u - 1) ^ 2 + (v - 2 / 5) ^ 2)) ^ 2 +
    (2 / 5 + 4 / 25 * (v - 2 / 5) / ((u - 1) ^ 2 + (v - 2 / 5) ^ 2)) ^ 2 = 1 := by
  generalize hn' : (u - 1) ^ 2 + (v - 2 / 5) ^ 2 = n at hn ⊢
  have key : (n + 4/25*(u-1))^2 + (2/5*n + 4/25*(v-2/5))^2 = n^2 := by
    subst hn'; linear_combination (4/25 * ((u - 1) ^ 2 + (v - 2 / 5) ^ 2)) * hc
  rw [show 1 + 4/25*(u-1)/n = (n + 4/25*(u-1))/n by field_simp,
    show 2/5 + 4/25*(v-2/5)/n = (2/5*n + 4/25*(v-2/5))/n by field_simp,
    div_pow, div_pow, ← add_div, key, div_self (pow_ne_zero 2 hn)]

lemma real_invol (u v : ℝ) (hn : (u - 1) ^ 2 + (v - 2 / 5) ^ 2 ≠ 0) :
    let u' := 1 + 4 / 25 * (u - 1) / ((u - 1) ^ 2 + (v - 2 / 5) ^ 2)
    let v' := 2 / 5 + 4 / 25 * (v - 2 / 5) / ((u - 1) ^ 2 + (v - 2 / 5) ^ 2)
    1 + 4 / 25 * (u' - 1) / ((u' - 1) ^ 2 + (v' - 2 / 5) ^ 2) = u ∧
    2 / 5 + 4 / 25 * (v' - 2 / 5) / ((u' - 1) ^ 2 + (v' - 2 / 5) ^ 2) = v := by
  intro u' v'
  have h1 : u' - 1 = 4 / 25 * (u - 1) / ((u - 1) ^ 2 + (v - 2 / 5) ^ 2) := by simp [u']
  have h2 : v' - 2/5 = 4 / 25 * (v - 2 / 5) / ((u - 1) ^ 2 + (v - 2 / 5) ^ 2) := by simp [v']
  clear_value u' v'
  generalize hn' : (u - 1) ^ 2 + (v - 2 / 5) ^ 2 = n at hn h1 h2
  have h3 : (u' - 1) ^ 2 + (v' - 2 / 5) ^ 2 = (4/25)^2 / n := by
    rw [h1, h2]; field_simp; rw [← hn']; ring
  rw [h3, h1, h2]
  constructor
  · field_simp; ring
  · field_simp; ring

lemma real_det (a0 a1 b0 b1 c0 c1 na nb nc : ℝ) (ha : na ≠ 0) (hb : nb ≠ 0) (hc : nc ≠ 0)
    (ea : na = 54 / 25 - 2 * a0 - 4 / 5 * a1)
    (eb : nb = 54 / 25 - 2 * b0 - 4 / 5 * b1) (ec : nc = 54 / 25 - 2 * c0 - 4 / 5 * c1) :
    ((1 + 4 / 25 * (b0 - 1) / nb) - (1 + 4 / 25 * (a0 - 1) / na)) *
      ((2 / 5 + 4 / 25 * (c1 - 2 / 5) / nc) - (2 / 5 + 4 / 25 * (a1 - 2 / 5) / na)) -
    ((2 / 5 + 4 / 25 * (b1 - 2 / 5) / nb) - (2 / 5 + 4 / 25 * (a1 - 2 / 5) / na)) *
      ((1 + 4 / 25 * (c0 - 1) / nc) - (1 + 4 / 25 * (a0 - 1) / na)) =
      - (4/25)^3 * ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) / (na * nb * nc) := by
  field_simp
  subst ea eb ec
  ring

lemma inv_sphere (x : E2) (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
    inv x 0 ^ 2 + inv x 1 ^ 2 = 1 := by
  rw [inv0, inv1]
  exact real_sphere _ _ hx (N_pos x hx).ne'

lemma inv_inv (x : E2) (hx : N x ≠ 0) : inv (inv x) = x := by
  obtain ⟨h0, h1⟩ := real_invol (x 0) (x 1) hx
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [inv0, N, inv0, inv1]
    exact h0
  · simp only [Fin.mk_one, Fin.isValue]
    rw [inv1, N, inv0, inv1]
    exact h1

lemma refl_refl (x : E2) : refl (refl x) = x := by
  ext i; fin_cases i <;> simp [refl]

lemma refl_sphere (x : E2) (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
    refl x 0 ^ 2 + refl x 1 ^ 2 = 1 := by
  rw [refl0, refl1]; linear_combination hx

lemma det_inv (a b c : E2) (ha : a 0 ^ 2 + a 1 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 = 1)
    (hc : c 0 ^ 2 + c 1 ^ 2 = 1) :
    det2 (inv b - inv a) (inv c - inv a) =
      - (4/25)^3 * det2 (b - a) (c - a) / (N a * N b * N c) := by
  unfold det2
  simp only [PiLp.sub_apply, inv0, inv1]
  exact real_det _ _ _ _ _ _ _ _ _ (N_pos a ha).ne' (N_pos b hb).ne' (N_pos c hc).ne'
    (N_eq a ha) (N_eq b hb) (N_eq c hc)

lemma det_inv_neg (a b c : E2) (ha : a 0 ^ 2 + a 1 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 = 1)
    (hc : c 0 ^ 2 + c 1 ^ 2 = 1) (h : 0 < det2 (b - a) (c - a)) :
    det2 (inv b - inv a) (inv c - inv a) < 0 := by
  rw [det_inv a b c ha hb hc]
  apply div_neg_of_neg_of_pos
  · nlinarith
  · exact mul_pos (mul_pos (N_pos a ha) (N_pos b hb)) (N_pos c hc)

lemma det_refl (a b c : E2) :
    det2 (refl b - refl a) (refl c - refl a) = - det2 (b - a) (c - a) := by
  unfold det2
  simp only [PiLp.sub_apply, refl0, refl1]
  ring

/-! ### Building diffeomorphisms of the circle from ambient maps -/

noncomputable abbrev S1 := sphere (0 : E2) 1

noncomputable instance factFinrank : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨by simp⟩

lemma cmdiff_restrict (f : E2 → E2) (U : Set E2) (hS : ∀ x ∈ sphere (0 : E2) 1, x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hfS : ∀ x : S1, f x ∈ sphere (0 : E2) 1) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (Set.codRestrict (fun x : S1 => f x) _ hfS) := by
  apply ContMDiff.codRestrict_sphere
  exact hf.contMDiffOn.comp_contMDiff (contMDiff_coe_sphere (n := 1)) (fun x => hS x x.2)

/-- A diffeomorphism of the circle built from ambient maps `f`, `g`, smooth on neighbourhoods
of the circle, preserving the circle and mutually inverse on it. -/
noncomputable def mkDiffeo (f g : E2 → E2) (U V : Set E2)
    (hSU : ∀ x ∈ sphere (0 : E2) 1, x ∈ U) (hSV : ∀ x ∈ sphere (0 : E2) 1, x ∈ V)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    (hfS : ∀ x : S1, f x ∈ sphere (0 : E2) 1) (hgS : ∀ x : S1, g x ∈ sphere (0 : E2) 1)
    (hgf : ∀ x : S1, g (f x) = x) (hfg : ∀ x : S1, f (g x) = x) :
    Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞ where
  toFun := Set.codRestrict (fun x : S1 => f x) _ hfS
  invFun := Set.codRestrict (fun x : S1 => g x) _ hgS
  left_inv x := Subtype.ext (hgf x)
  right_inv x := Subtype.ext (hfg x)
  contMDiff_toFun := cmdiff_restrict f U hSU hf hfS
  contMDiff_invFun := cmdiff_restrict g V hSV hg hgS

lemma mkDiffeo_apply (f g : E2 → E2) (U V : Set E2) (hSU hSV hf hg hfS hgS hgf hfg) (x : S1) :
    ((mkDiffeo f g U V hSU hSV hf hg hfS hgS hgf hfg x : S1) : E2) = f x := rfl

lemma onS (x : S1) : (x : E2) 0 ^ 2 + (x : E2) 1 ^ 2 = 1 := (mem_sphere_iff' _).1 x.2

/-- The inversion as a diffeomorphism of the circle. -/
noncomputable def invDiffeo : Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞ :=
  mkDiffeo inv inv {x | N x ≠ 0} {x | N x ≠ 0}
    (fun x hx => (N_pos x ((mem_sphere_iff' x).1 hx)).ne')
    (fun x hx => (N_pos x ((mem_sphere_iff' x).1 hx)).ne')
    contDiffOn_inv contDiffOn_inv
    (fun x => (mem_sphere_iff' _).2 (inv_sphere _ (onS x)))
    (fun x => (mem_sphere_iff' _).2 (inv_sphere _ (onS x)))
    (fun x => inv_inv _ (N_pos _ (onS x)).ne')
    (fun x => inv_inv _ (N_pos _ (onS x)).ne')

/-- Reflection after inversion, as a diffeomorphism of the circle. -/
noncomputable def reflInvDiffeo : Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞ :=
  mkDiffeo (fun x => refl (inv x)) (fun x => inv (refl x)) {x | N x ≠ 0} {x | N (refl x) ≠ 0}
    (fun x hx => (N_pos x ((mem_sphere_iff' x).1 hx)).ne')
    (fun x hx => (N_pos _ (refl_sphere x ((mem_sphere_iff' x).1 hx))).ne')
    (contDiff_refl.comp_contDiffOn contDiffOn_inv)
    (contDiffOn_inv.comp contDiff_refl.contDiffOn (fun x hx => hx))
    (fun x => (mem_sphere_iff' _).2 (refl_sphere _ (inv_sphere _ (onS x))))
    (fun x => (mem_sphere_iff' _).2 (inv_sphere _ (refl_sphere _ (onS x))))
    (fun x => by
      rw [refl_refl, inv_inv _ (N_pos _ (onS x)).ne'])
    (fun x => by
      rw [inv_inv _ (N_pos _ (refl_sphere _ (onS x))).ne', refl_refl])

/-! ### Data -/

lemma isRat_of (x : E2) (a b : ℚ) (h0 : x 0 = a) (h1 : x 1 = b) : IsRationalPoint x := by
  intro k; fin_cases k
  · exact ⟨a, h0⟩
  · exact ⟨b, h1⟩

lemma inv_P (i : ℕ) (hi : i < 3) : inv (circleP i) = circleQ i := by
  interval_cases i <;> (ext k; fin_cases k <;> norm_num [inv, N, circleP, circleQ])

lemma refl_Q (i : ℕ) (hi : i < 3) : refl (circleQ i) = circleQReflected i := by
  interval_cases i <;> (ext k; fin_cases k <;> norm_num [refl, circleQ, circleQReflected])

end Ulam.P165.CircleDiffeo

namespace Ulam.P165

open Ulam.P165.CircleDiffeo

public theorem thm4Diffeo : Thm4DiffeoStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleP]),
        isRat_of _ 1 0 (by simp [circleP]) (by simp [circleP])⟩
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleP]; norm_num),
        isRat_of _ (4/5) (3/5) (by simp [circleP]) (by simp [circleP])⟩
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleP]; norm_num),
        isRat_of _ (3/5) (4/5) (by simp [circleP]) (by simp [circleP])⟩
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleP]),
        isRat_of _ 0 1 (by simp [circleP]) (by simp [circleP])⟩
  · intro i hi j hj h
    have h0 := congrArg (fun v : E2 => v 0) h
    have h1 := congrArg (fun v : E2 => v 1) h
    interval_cases i <;> interval_cases j <;> first | rfl | norm_num [circleP] at h0
  · intro i hi
    interval_cases i
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleQ]),
        isRat_of _ 1 0 (by simp [circleQ]) (by simp [circleQ])⟩
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleQ]; norm_num),
        isRat_of _ (3/5) (4/5) (by simp [circleQ]) (by simp [circleQ])⟩
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleQ]; norm_num),
        isRat_of _ (4/5) (3/5) (by simp [circleQ]) (by simp [circleQ])⟩
  · intro i hi j hj h
    have h0 := congrArg (fun v : E2 => v 0) h
    have h1 := congrArg (fun v : E2 => v 1) h
    interval_cases i <;> interval_cases j <;> first | rfl | norm_num [circleQ] at h0
  · exact ⟨(mem_sphere_iff' _).2 (by simp [circleMinimizer]),
      isRat_of _ 0 1 (by simp [circleMinimizer]) (by simp [circleMinimizer])⟩
  · refine ⟨invDiffeo, ?_, ?_⟩
    · intro x i hi hx
      change inv (x : E2) = circleQ i
      rw [hx, inv_P i hi]
    · intro a b c h
      exact det_inv_neg a b c (onS a) (onS b) (onS c) h

public theorem remark5Diffeo :
    (∀ i < 3, circleQReflected i ∈ circle ∧ IsRationalPoint (circleQReflected i)) ∧
    (∃ Φ : Diffeomorph (𝓡 1) (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞,
      (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : ℕ), i < 3 →
          (x : EuclideanSpace ℝ (Fin 2)) = circleP i →
          (Φ x : EuclideanSpace ℝ (Fin 2)) = circleQReflected i) ∧
      ∀ a b c : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        0 < det2 ((b : EuclideanSpace ℝ (Fin 2)) - a) ((c : EuclideanSpace ℝ (Fin 2)) - a) →
        0 < det2 ((Φ b : EuclideanSpace ℝ (Fin 2)) - Φ a) ((Φ c : EuclideanSpace ℝ (Fin 2)) - Φ a)) := by
  refine ⟨?_, reflInvDiffeo, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleQReflected]),
        isRat_of _ 1 0 (by simp [circleQReflected]) (by simp [circleQReflected])⟩
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleQReflected]; norm_num),
        isRat_of _ (3/5) (-4/5) (by simp [circleQReflected]) (by simp [circleQReflected])⟩
    · exact ⟨(mem_sphere_iff' _).2 (by simp [circleQReflected]; norm_num),
        isRat_of _ (4/5) (-3/5) (by simp [circleQReflected]) (by simp [circleQReflected])⟩
  · intro x i hi hx
    change refl (inv (x : E2)) = circleQReflected i
    rw [hx, inv_P i hi, refl_Q i hi]
  · intro a b c h
    change 0 < det2 (refl (inv (b : E2)) - refl (inv (a : E2)))
      (refl (inv (c : E2)) - refl (inv (a : E2)))
    rw [det_refl]
    exact neg_pos.2 (det_inv_neg a b c (onS a) (onS b) (onS c) h)

end Ulam.P165
