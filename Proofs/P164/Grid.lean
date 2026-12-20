module

public import Spec.P164Statements

/-! Grid transport framework for Problem 164 constructions. -/

namespace Ulam.P164.GridImpl

open Ulam.P164

/-- The grid `{j/N : 0 ≤ j ≤ N}`. -/
public noncomputable def grid (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1)).image (fun j : ℕ => (j : ℝ) / N)

/-- Lift an index map to a real map. -/
public noncomputable def liftT (N : ℕ) (f : ℕ → ℕ) : ℝ → ℝ :=
  fun x => (f ⌊x * N⌋₊ : ℝ) / N

public theorem mem_grid {N : ℕ} {x : ℝ} : x ∈ grid N ↔ ∃ j ≤ N, x = (j : ℝ) / N := by
  unfold grid
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩

public theorem floor_idx {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : ⌊((j : ℝ) / N) * N⌋₊ = j := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ this]; simp

public theorem liftT_apply {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℕ) (j : ℕ) :
    liftT N f ((j : ℝ) / N) = (f j : ℝ) / N := by
  unfold liftT; rw [floor_idx hN]

public theorem div_inj {N : ℕ} (hN : 1 ≤ N) {a b : ℕ} : (a : ℝ) / N = (b : ℝ) / N ↔ a = b := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [div_left_inj₀ this]; exact_mod_cast Iff.rfl

public theorem div_lt {N : ℕ} (hN : 1 ≤ N) {a b : ℕ} : (a : ℝ) / N < (b : ℝ) / N ↔ a < b := by
  have : (0 : ℝ) < N := by positivity
  rw [div_lt_div_iff_of_pos_right this]; exact_mod_cast Iff.rfl

public theorem card_grid {N : ℕ} (hN : 1 ≤ N) : (grid N).card = N + 1 := by
  unfold grid
  rw [Finset.card_image_of_injective _ (fun a b h => (div_inj hN).1 h)]
  simp

public theorem neighbor {N : ℕ} (hN : 1 ≤ N) {a : ℕ} (ha : a ≤ N) {z : ℝ}
    (h : IsImmediateNeighbor (grid N) ((a : ℝ) / N) z) :
    ∃ k ≤ N, z = (k : ℝ) / N ∧ (k + 1 = a ∨ k = a + 1) := by
  obtain ⟨hz, h⟩ := h
  obtain ⟨k, hk, rfl⟩ := mem_grid.1 hz
  refine ⟨k, hk, rfl, ?_⟩
  rcases h with ⟨hlt, hw⟩ | ⟨hlt, hw⟩
  · rw [div_lt hN] at hlt
    by_contra hc
    exact hw ((k + 1 : ℕ) / N) (mem_grid.2 ⟨k+1, by omega, rfl⟩)
      ⟨(div_lt hN).2 (by omega), (div_lt hN).2 (by omega)⟩
  · rw [div_lt hN] at hlt
    by_contra hc
    exact hw ((a + 1 : ℕ) / N) (mem_grid.2 ⟨a+1, by omega, rfl⟩)
      ⟨(div_lt hN).2 (by omega), (div_lt hN).2 (by omega)⟩

public theorem step {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℕ) {a : ℕ} (hfa : f a ≤ N) {z : ℝ}
    (h : PermissibleStep (grid N) (liftT N f) ((a : ℝ) / N) z) :
    ∃ k ≤ N, z = (k : ℝ) / N ∧ (k = f a ∨ k + 1 = f a ∨ k = f a + 1) := by
  rw [PermissibleStep, liftT_apply hN] at h
  rcases h with h | h
  · exact ⟨f a, hfa, h, Or.inl rfl⟩
  · obtain ⟨k, hk, hz, h'⟩ := neighbor hN hfa h
    exact ⟨k, hk, hz, by omega⟩

/-- Index form of a permissible path in a lifted grid system. -/
public theorem path_idx {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℕ) (hf : ∀ j ≤ N, f j ≤ N)
    {γ : ℕ → ℝ} {ℓ : ℕ} (h : IsPermissiblePath (grid N) (liftT N f) γ ℓ) :
    ∃ idx : ℕ → ℕ, (∀ i ≤ ℓ, idx i ≤ N ∧ γ i = (idx i : ℝ) / N) ∧
      ∀ i < ℓ, (idx (i+1) = f (idx i) ∨ idx (i+1) + 1 = f (idx i) ∨ idx (i+1) = f (idx i) + 1) := by
  have key : ∀ i ≤ ℓ, ∃ j ≤ N, γ i = (j : ℝ) / N := by
    intro i
    induction i with
    | zero => intro _; exact mem_grid.1 h.1
    | succ i ih =>
      intro hi
      obtain ⟨j, hj, hγ⟩ := ih (by omega)
      have hs := h.2 i (by omega)
      rw [hγ] at hs
      obtain ⟨k, hk, hz, _⟩ := step hN f (hf j hj) hs
      exact ⟨k, hk, hz⟩
  refine ⟨fun i => ⌊γ i * N⌋₊, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hγ⟩ := key i hi
    simp only [hγ, floor_idx hN]
    exact ⟨hj, trivial⟩
  · intro i hi
    obtain ⟨j, hj, hγ⟩ := key i (by omega)
    have hs := h.2 i hi
    rw [hγ] at hs
    obtain ⟨k, hk, hz, hk'⟩ := step hN f (hf j hj) hs
    simp only [hγ, hz, floor_idx hN]
    exact hk'

/-- Height bound along an index path. -/
public theorem height_bound {N : ℕ} (f : ℕ → ℕ) (H : ℕ → ℤ)
    (hH1 : ∀ j < N, |H (j+1) - H j| ≤ 1) (hHf : ∀ j ≤ N, H (f j) = H j)
    (idx : ℕ → ℕ) (ℓ : ℕ) (hidx : ∀ i ≤ ℓ, idx i ≤ N) (hf : ∀ j ≤ N, f j ≤ N)
    (hstep : ∀ i < ℓ, (idx (i+1) = f (idx i) ∨ idx (i+1) + 1 = f (idx i) ∨
      idx (i+1) = f (idx i) + 1)) :
    |H (idx ℓ) - H (idx 0)| ≤ ℓ := by
  have : ∀ i ≤ ℓ, |H (idx i) - H (idx 0)| ≤ i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have hfi := hHf (idx i) (hidx i (by omega))
      have hb : |H (idx (i+1)) - H (idx i)| ≤ 1 := by
        rcases hstep i (by omega) with h | h | h
        · rw [h, hfi]; simp
        · have := hH1 (idx (i+1)) (by have := hf _ (hidx i (by omega)); omega)
          rw [← hfi, ← h]; rw [abs_sub_comm]; exact this
        · have := hH1 (f (idx i)) (by have := hidx (i+1) hi; omega)
          rw [← hfi, h]; exact this
      have := abs_sub_le (H (idx (i+1))) (H (idx i)) (H (idx 0))
      push_cast
      linarith
  exact this ℓ le_rfl

public theorem grid_isEquallySpaced {N : ℕ} (hN : 1 ≤ N) : IsEquallySpacedGrid (grid N) :=
  ⟨N, hN, rfl⟩

public theorem grid_Icc {N : ℕ} (hN : 1 ≤ N) : ∀ p ∈ grid N, p ∈ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := mem_grid.1 hp
  have : (0 : ℝ) < N := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one this]; exact_mod_cast hj

public theorem zero_mem_grid (N : ℕ) : (0 : ℝ) ∈ grid N :=
  mem_grid.2 ⟨0, Nat.zero_le _, by simp⟩

public theorem one_mem_grid {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ∈ grid N := by
  have : (N : ℝ) ≠ 0 := by positivity
  exact mem_grid.2 ⟨N, le_rfl, by rw [div_self this]⟩

public theorem liftT_mem {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℕ) (hf : ∀ j ≤ N, f j ≤ N) :
    ∀ p ∈ grid N, liftT N f p ∈ grid N := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := mem_grid.1 hp
  rw [liftT_apply hN]
  exact mem_grid.2 ⟨f j, hf j hj, rfl⟩

public theorem liftT_disp {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℕ) (j : ℕ) :
    |liftT N f ((j : ℝ) / N) - (j : ℝ) / N| = |((f j : ℤ) - j : ℤ)| / N := by
  have : (0 : ℝ) < N := by positivity
  rw [liftT_apply hN, ← sub_div, abs_div, abs_of_pos this]
  push_cast; rfl

public theorem ulamSystem_of_index {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℕ) (hf : ∀ j ≤ N, f j ≤ N)
    (ε : ℝ) (hε : 0 < ε) (hdisp : ∀ j ≤ N, ε < |((f j : ℤ) - j : ℤ)| / N) :
    IsUlamSystem (grid N) (liftT N f) ε := by
  refine ⟨grid_Icc hN, zero_mem_grid N, one_mem_grid hN, liftT_mem hN f hf, hε, ?_⟩
  intro p hp
  obtain ⟨j, hj, rfl⟩ := mem_grid.1 hp
  rw [liftT_disp hN]; exact hdisp j hj

public theorem fpfInvolution_of_index {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℕ) (hf : ∀ j ≤ N, f j ≤ N)
    (hff : ∀ j ≤ N, f (f j) = j) (hne : ∀ j ≤ N, f j ≠ j) :
    IsFixedPointFreeInvolution (grid N) (liftT N f) := by
  refine ⟨liftT_mem hN f hf, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_grid.1 hp
    rw [liftT_apply hN, liftT_apply hN, hff j hj]
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_grid.1 hp
    rw [liftT_apply hN, Ne, div_inj hN]; exact hne j hj

/-- Displacement of a path in index form. -/
public theorem disp_idx {N : ℕ} (hN : 1 ≤ N) (a b : ℕ) :
    |(a : ℝ) / N - (b : ℝ) / N| = |((a : ℤ) - b : ℤ)| / N := by
  have : (0 : ℝ) < N := by positivity
  rw [← sub_div, abs_div, abs_of_pos this]
  push_cast; rfl

end Ulam.P164.GridImpl
