module

public import Spec.P164Statements
public import Proofs.P164.Prop1
public import Proofs.P164.Thm2
public import Proofs.P164.Prop3

/-! Problem 164: negative answer and sharpness of the linear order. -/

namespace Ulam.P164.MainImpl

open Ulam.P164

theorem escapeTime_le_of_path {X : Finset ℝ} {T : ℝ → ℝ} {γ : ℕ → ℝ} {ℓ : ℕ}
    (h : IsPermissiblePath X T γ ℓ) (hd : 1 / 3 ≤ |γ ℓ - γ 0|) : escapeTime X T ≤ ℓ := by
  unfold escapeTime
  exact iInf₂_le ℓ ⟨γ, h, hd⟩

end Ulam.P164.MainImpl

open Ulam.P164 Ulam.P164.MainImpl in
public theorem Ulam.P164.negativeAnswer : Ulam.P164.NegativeAnswerStatement := by
  have part1 : ∀ k : ℝ, 0 < k → ∃ (X : Finset ℝ) (T : ℝ → ℝ),
      IsEquallySpacedGrid X ∧ IsFixedPointFreeInvolution X T ∧ IsUlamSystem X T (1 / 40) ∧
      ¬ CanEscapeWithin X T ⌊k / (1 / 40)⌋₊ := by
    intro k _
    obtain ⟨X, T, hG, _, hI, hU, _, _, hE, _⟩ := thm2 (⌊k / (1 / 40)⌋₊ + 1) (by omega)
    refine ⟨X, T, hG, hI, hU, ?_⟩
    rintro ⟨γ, ℓ, hℓ, hγ, hd⟩
    have h1 := le_trans hE (escapeTime_le_of_path hγ hd)
    have h2 : 2 * (⌊k / (1 / 40)⌋₊ + 1) + 3 ≤ ℓ := by exact_mod_cast h1
    omega
  refine ⟨part1, ?_⟩
  rintro ⟨k, hk, hall⟩
  obtain ⟨X, T, _, _, hU, hno⟩ := part1 k hk
  exact hno (hall X T (1 / 40) hU)

open Ulam.P164 in
public theorem Ulam.P164.sharpOrder : Ulam.P164.SharpOrderStatement := by
  refine ⟨fun X T hX h0 h1 hT => escapeTime_le_card_sub_one X T hX h0 h1 hT, ?_⟩
  intro M hM
  obtain ⟨X, T, hG, hc, hI, hU, _, _, hE, hcard⟩ := thm2 M hM
  refine ⟨X, T, hG, hc, hI, hU, ?_, ?_⟩
  · rw [← hcard]; exact hE
  · refine escapeTime_le_card_sub_one X T hU.1 hU.2.1 hU.2.2.1 ?_
    refine ⟨hI.1, ?_, ?_⟩
    · intro p hp q hq hpq
      rw [← hI.2.1 p hp, ← hI.2.1 q hq, hpq]
    · intro p hp
      exact ⟨T p, hI.1 p hp, hI.2.1 p hp⟩
