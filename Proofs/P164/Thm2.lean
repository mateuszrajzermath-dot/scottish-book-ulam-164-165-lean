module

public import Spec.P164Statements
import Proofs.P164.Grid
import Proofs.P164.Thm2Index

/-! Theorem 2 of Problem 164. -/

namespace Ulam.P164.Thm2Impl

open Ulam.P164 Ulam.P164.GridImpl

theorem idx_path {M : ℕ} (hM : 1 ≤ M) {γ : ℕ → ℝ} {ℓ : ℕ}
    (h : IsPermissiblePath (grid (40 * M + 39)) (liftT (40 * M + 39) (F M)) γ ℓ) :
    ∃ a b : ℕ, a ≤ 40 * M + 39 ∧ b ≤ 40 * M + 39 ∧ γ ℓ = (a : ℝ) / (40 * M + 39 : ℕ) ∧
      γ 0 = (b : ℝ) / (40 * M + 39 : ℕ) ∧ |Hgt M a - Hgt M b| ≤ ℓ := by
  have hN : 1 ≤ 40 * M + 39 := by omega
  have hf : ∀ j ≤ 40 * M + 39, F M j ≤ 40 * M + 39 := fun j hj => F_le hM hj
  obtain ⟨idx, hidx, hstep⟩ := path_idx hN (F M) hf h
  refine ⟨idx ℓ, idx 0, (hidx ℓ le_rfl).1, (hidx 0 (Nat.zero_le _)).1, (hidx ℓ le_rfl).2,
    (hidx 0 (Nat.zero_le _)).2, ?_⟩
  exact height_bound (N := 40 * M + 39) (F M) (Hgt M) (fun j _ => Hgt_succ hM)
    (fun j _ => Hgt_F hM) idx ℓ (fun i hi => (hidx i hi).1) hf hstep

end Ulam.P164.Thm2Impl

open Ulam.P164 Ulam.P164.GridImpl Ulam.P164.Thm2Impl in
public theorem Ulam.P164.thm2 : Ulam.P164.Thm2Statement := by
  intro M hM
  have hN : 1 ≤ 40 * M + 39 := by omega
  have hNpos : (0 : ℝ) < ((40 * M + 39 : ℕ) : ℝ) := by positivity
  have hf : ∀ j ≤ 40 * M + 39, F M j ≤ 40 * M + 39 := fun j hj => F_le hM hj
  have hcard : (grid (40 * M + 39)).card = 40 * (M + 1) := by rw [card_grid hN]; ring
  have hU : IsUlamSystem (grid (40 * M + 39)) (liftT (40 * M + 39) (F M)) (1 / 40) := by
    refine ulamSystem_of_index hN (F M) hf _ (by norm_num) ?_
    intro j _
    have h1 := F_dist (j := j) hM
    have h2 : ((M : ℝ) + 1) ≤ (|((F M j : ℤ) - j : ℤ)| : ℝ) := by exact_mod_cast h1
    rw [lt_div_iff₀ hNpos]
    push_cast at h2 ⊢
    linarith
  refine ⟨grid (40 * M + 39), liftT (40 * M + 39) (F M), grid_isEquallySpaced hN, hcard,
    fpfInvolution_of_index hN (F M) hf (fun j _ => F_F hM) (fun j _ => F_ne hM), hU,
    hU.2.2.2.2.2, ?_, ?_, by rw [hcard]; omega⟩
  · intro γ ℓ hℓ hγ
    obtain ⟨a, b, ha, hb, hγa, hγb, hH⟩ := idx_path hM hγ
    have hab := near hM ha hb (by
      have : (ℓ : ℤ) ≤ M + 1 := by exact_mod_cast hℓ
      linarith)
    rw [hγa, hγb, disp_idx hN, div_lt_iff₀ hNpos]
    have : (|((a : ℤ) - b : ℤ)| : ℝ) ≤ 8 * M + 7 := by exact_mod_cast hab
    push_cast at this ⊢
    linarith
  · unfold escapeTime
    refine le_iInf₂ (fun ℓ hex => ?_)
    obtain ⟨γ, hγ, hd⟩ := hex
    obtain ⟨a, b, ha, hb, hγa, hγb, hH⟩ := idx_path hM hγ
    rw [hγa, hγb, disp_idx hN, le_div_iff₀ hNpos] at hd
    have h3 : (40 * M + 39 : ℤ) ≤ 3 * |(a : ℤ) - b| := by
      have : ((40 * M + 39 : ℤ) : ℝ) ≤ ((3 * |(a : ℤ) - b| : ℤ) : ℝ) := by
        push_cast at hd ⊢; linarith
      exact_mod_cast this
    have := far hM ha hb h3
    have hl : 2 * M + 3 ≤ ℓ := by omega
    exact_mod_cast hl
