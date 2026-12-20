module

public import Mathlib

/-!
# A single smooth push step `x ↦ x + s β(x) v`
-/

namespace Ulam.P165.BallDiffeo

open Metric Set
open scoped Manifold ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

public theorem exists_step (β : E → ℝ) (hβ : ContDiff ℝ ∞ β) (K : ℝ≥0) (hK : LipschitzWith K β)
    (v : E) (hv : ‖v‖ ≤ 1) (s : ℝ) (hs0 : 0 ≤ s) (hs : s * K < 1) :
    ∃ Φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞, ∀ x, Φ x = x + (s * β x) • v := by
  set f : E → E := fun x => x + (s * β x) • v with hf
  have happrox : ApproximatesLinearOn f
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (Real.toNNReal (s * K)) := by
    intro x _ y _
    simp only [hf, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    have : x + (s * β x) • v - (y + (s * β y) • v) - (x - y) = (s * (β x - β y)) • v := by
      rw [mul_sub, sub_smul]; abel
    rw [this, norm_smul]
    have h1 := hK.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h1
    rw [Real.coe_toNNReal _ (by positivity)]
    calc ‖s * (β x - β y)‖ * ‖v‖ ≤ ‖s * (β x - β y)‖ * 1 := by gcongr
      _ = s * |β x - β y| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0, mul_one]
      _ ≤ s * (K * ‖x - y‖) := by gcongr
      _ = s * K * ‖x - y‖ := by ring
  have hc : Subsingleton E ∨
      Real.toNNReal (s * K) < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        simp
      rw [this, inv_one]
      exact Real.toNNReal_lt_one.2 hs
  let H : E ≃ₜ E := happrox.toHomeomorph f hc
  have hfd : ContDiff ℝ ∞ f := contDiff_id.add ((contDiff_const.mul hβ).smul contDiff_const)
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  let T : E → (E →L[ℝ] E) := fun a => -((s • fderiv ℝ β a).smulRight v)
  have hT : ∀ a, ‖T a‖ < 1 := by
    intro a
    simp only [T, norm_neg, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs0]
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := a) hK
    calc s * ‖fderiv ℝ β a‖ * ‖v‖ ≤ s * K * 1 := by gcongr
      _ < 1 := by simpa using hs
  let D : E → (E ≃L[ℝ] E) := fun a =>
    ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (T a) (hT a))
  have hD : ∀ a, HasFDerivAt (H : E → E) (D a : E →L[ℝ] E) a := by
    intro a
    have h1 : HasFDerivAt f (ContinuousLinearMap.id ℝ E + (s • fderiv ℝ β a).smulRight v) a :=
      (hasFDerivAt_id a).add (((hβd a).hasFDerivAt.const_mul s).smul_const v)
    have hDa : (D a : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + (s • fderiv ℝ β a).smulRight v := by
      ext w
      simp [D, T, Units.val_oneSub]
    rw [hDa]
    exact h1
  have hsymm : ContDiff ℝ ∞ (H.symm : E → E) := H.contDiff_symm hD hfd
  exact ⟨Diffeomorph.mk H.toEquiv hfd.contMDiff hsymm.contMDiff, fun x => rfl⟩

end Ulam.P165.BallDiffeo
