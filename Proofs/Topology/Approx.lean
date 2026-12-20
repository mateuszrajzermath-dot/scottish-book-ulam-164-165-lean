module

public import Mathlib

/-!
# Uniform approximation of continuous maps on compact sets by `C¹` maps
-/

namespace Ulam.InvDom

open Set Metric

namespace Approx

variable {n : ℕ}

/-- The subalgebra of `C(K, ℝ)` of restrictions of `C¹` functions. -/
private def c1Subalg (K : Set (EuclideanSpace ℝ (Fin n))) : Subalgebra ℝ C(K, ℝ) where
  carrier := {f | ∃ p : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 p ∧ ∀ x : K, f x = p x}
  mul_mem' := by
    rintro f g ⟨p, hp, hfp⟩ ⟨q, hq, hgq⟩
    exact ⟨fun x => p x * q x, hp.mul hq, fun x => by simp [hfp, hgq]⟩
  add_mem' := by
    rintro f g ⟨p, hp, hfp⟩ ⟨q, hq, hgq⟩
    exact ⟨fun x => p x + q x, hp.add hq, fun x => by simp [hfp, hgq]⟩
  algebraMap_mem' := by
    intro r
    exact ⟨fun _ => r, contDiff_const, fun x => by simp⟩

private lemma c1Subalg_separates (K : Set (EuclideanSpace ℝ (Fin n))) :
    (c1Subalg K).SeparatesPoints := by
  intro x y hxy
  have hne : (x : EuclideanSpace ℝ (Fin n)) - y ≠ 0 := sub_ne_zero.2 (fun h => hxy (Subtype.ext h))
  let p : EuclideanSpace ℝ (Fin n) → ℝ := fun z => inner ℝ ((x : EuclideanSpace ℝ (Fin n)) - y) z
  have hp : ContDiff ℝ 1 p := (innerSL ℝ ((x : EuclideanSpace ℝ (Fin n)) - y)).contDiff
  let f : C(K, ℝ) := ⟨fun z => p z, hp.continuous.comp continuous_subtypeVal⟩
  refine ⟨f, ⟨f, ⟨p, hp, fun z => rfl⟩, rfl⟩, ?_⟩
  intro h
  have h2 : p x - p y = 0 := sub_eq_zero.2 h
  simp only [p, ← inner_sub_right, real_inner_self_eq_norm_sq] at h2
  exact hne (by simpa using h2)

private lemma scalar_approx {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ContinuousOn g K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 p ∧ ∀ x ∈ K, |p x - g x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let gK : C(K, ℝ) := ⟨K.domRestrict g, hg.domRestrict⟩
  obtain ⟨⟨f, ⟨p, hp, hfp⟩⟩, hf⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints (c1Subalg K)
      (c1Subalg_separates K) gK ε hε
  refine ⟨p, hp, fun x hx => ?_⟩
  have h1 := (ContinuousMap.norm_coe_le_norm (f - gK) ⟨x, hx⟩)
  have : (f - gK) ⟨x, hx⟩ = p x - g x := by rw [sub_apply, hfp]; rfl
  rw [this, Real.norm_eq_abs] at h1
  exact lt_of_le_of_lt h1 hf

end Approx

open Approx in
/-- Stone–Weierstrass: a map continuous on a compact set is uniformly approximable there by
`C¹` (indeed smooth) maps. -/
public theorem exists_contDiff_approx {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hG : ContinuousOn G K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m), ContDiff ℝ 1 P ∧
      ∀ x ∈ K, ‖P x - G x‖ < ε := by
  set δ : ℝ := ε / (m + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hcoord : ∀ j : Fin m, ContinuousOn (fun x => G x j) K := fun j =>
    ((PiLp.continuous_apply 2 _ j).comp_continuousOn hG)
  choose p hp hpK using fun j : Fin m => scalar_approx hK (fun x => G x j) (hcoord j) hδpos
  refine ⟨fun x => WithLp.toLp 2 (fun j => p j x), ?_, ?_⟩
  · exact (contDiff_piLp 2).2 (fun j => by simpa using hp j)
  · intro x hx
    have hsq : ‖WithLp.toLp 2 (fun j => p j x) - G x‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hle : ∑ j : Fin m, ‖(WithLp.toLp 2 (fun j => p j x) - G x) j‖ ^ 2
          ≤ ∑ _j : Fin m, δ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have := hpK j x hx
        simp only [PiLp.sub_apply, Real.norm_eq_abs]
        rw [sq_abs]
        nlinarith [abs_nonneg (p j x - G x j), sq_abs (p j x - G x j)]
      refine lt_of_le_of_lt hle ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hδ, div_pow]
      have hm : (0:ℝ) ≤ m := by positivity
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hm (sq_nonneg ε), mul_nonneg (mul_nonneg hm hm) (sq_nonneg ε), pow_pos hε 2]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end Ulam.InvDom
