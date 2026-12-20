module

public import Spec.P164Statements
import Proofs.P164.Grid

/-! Proposition 1 of Problem 164. -/

namespace Ulam.P164.Prop1Impl

open Ulam.P164 Ulam.P164.GridImpl

def f1 (j : ℕ) : ℕ := 4 * (j / 4) + (if j % 4 < 2 then 2 else 1)

theorem f1_le : ∀ j ≤ 15, f1 j ≤ 15 := by intro j hj; unfold f1; split_ifs <;> omega

theorem no_escape (γ : ℕ → ℝ) (ℓ : ℕ) (h : IsPermissiblePath (grid 15) (liftT 15 f1) γ ℓ) :
    |γ ℓ - γ 0| < 1 / 3 := by
  obtain ⟨idx, hidx, hstep⟩ := path_idx (by norm_num) f1 f1_le h
  have inv : ∀ i ≤ ℓ, idx i / 4 = idx 0 / 4 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have hs := hstep i (by omega)
      unfold f1 at hs
      split_ifs at hs <;> omega
  have h1 := inv ℓ le_rfl
  rw [(hidx ℓ le_rfl).2, (hidx 0 (Nat.zero_le _)).2, disp_idx (by norm_num)]
  have : |((idx ℓ : ℤ) - idx 0 : ℤ)| ≤ 3 := by rw [abs_le]; constructor <;> omega
  have : (|((idx ℓ : ℤ) - idx 0 : ℤ)| : ℝ) ≤ 3 := by exact_mod_cast this
  push_cast at this ⊢
  rw [div_lt_iff₀ (by norm_num)]
  linarith

end Ulam.P164.Prop1Impl

open Ulam.P164.GridImpl Ulam.P164.Prop1Impl in
public theorem Ulam.P164.prop1 : Ulam.P164.Prop1Statement := by
  refine ⟨grid 15, liftT 15 f1, 1 / 30, ?_, ?_⟩
  · refine ulamSystem_of_index (by norm_num) f1 f1_le _ (by norm_num) ?_
    intro j hj
    have : (1 : ℤ) ≤ |((f1 j : ℤ) - j : ℤ)| := by
      unfold f1; rw [le_abs]; split_ifs <;> omega
    have : (1 : ℝ) ≤ (|((f1 j : ℤ) - j : ℤ)| : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  · unfold Ulam.P164.escapeTime
    simp only [iInf_eq_top]
    intro ℓ ⟨γ, hγ, hd⟩
    exact absurd hd (not_le.2 (no_escape γ ℓ hγ))
