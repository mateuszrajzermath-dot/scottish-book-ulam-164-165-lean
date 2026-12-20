module

public import Mathlib

/-! Index-level combinatorics for Theorem 2 of Problem 164. -/

namespace Ulam.P164.Thm2Impl

/-- Label of position `p` inside a block of length `4(M+1)`. -/
public def L (M p : ℕ) : ℕ :=
  if p < 2 * (M / 2) + 2 then p / 2
  else if p < M + M / 2 + 2 then p - M / 2 - 1
  else if p < 2 * M + M / 2 + 3 then 2 * M + M / 2 + 2 - p
  else if p < 2 * M + 2 * (M / 2) + 4 then p - (2 * M + M / 2 + 3)
  else M / 2 + 1 + (p - (2 * M + 2 * (M / 2) + 4)) / 2

/-- Matching inside a block. -/
public def g (M p : ℕ) : ℕ :=
  if p < 2 * (M / 2) + 2 then
    (if p % 2 = 0 then (M + M / 2 + 2) + M - p / 2 else 2 * M + M / 2 + 3 + p / 2)
  else if p < M + M / 2 + 2 then 2 * (M + 1) + 2 * (p - M / 2 - 1)
  else if p < 2 * M + M / 2 + 3 then
    (if 2 * M + M / 2 + 2 - p ≤ M / 2 then 2 * (2 * M + M / 2 + 2 - p)
     else 2 * (M + 1) + 2 * (2 * M + M / 2 + 2 - p) + 1)
  else if p < 2 * M + 2 * (M / 2) + 4 then 2 * (p - (2 * M + M / 2 + 3)) + 1
  else
    (if p % 2 = 0 then (M / 2 + 1 + (p - (2 * M + 2 * (M / 2) + 4)) / 2) + M / 2 + 1
     else (M + M / 2 + 2) + M - (M / 2 + 1 + (p - (2 * M + 2 * (M / 2) + 4)) / 2))

theorem g_spec (M p : ℕ) :
    (p < 2 * (M / 2) + 2 ∧ p % 2 = 0 ∧ g M p = (M + M / 2 + 2) + M - p / 2) ∨
    (p < 2 * (M / 2) + 2 ∧ p % 2 = 1 ∧ g M p = 2 * M + M / 2 + 3 + p / 2) ∨
    (2 * (M / 2) + 2 ≤ p ∧ p < M + M / 2 + 2 ∧ g M p = 2 * (M + 1) + 2 * (p - M / 2 - 1)) ∨
    (M + M / 2 + 2 ≤ p ∧ p < 2 * M + M / 2 + 3 ∧ 2 * M + M / 2 + 2 - p ≤ M / 2 ∧
      g M p = 2 * (2 * M + M / 2 + 2 - p)) ∨
    (M + M / 2 + 2 ≤ p ∧ p < 2 * M + M / 2 + 3 ∧ M / 2 < 2 * M + M / 2 + 2 - p ∧
      g M p = 2 * (M + 1) + 2 * (2 * M + M / 2 + 2 - p) + 1) ∨
    (2 * M + M / 2 + 3 ≤ p ∧ p < 2 * M + 2 * (M / 2) + 4 ∧
      g M p = 2 * (p - (2 * M + M / 2 + 3)) + 1) ∨
    (2 * M + 2 * (M / 2) + 4 ≤ p ∧ p % 2 = 0 ∧
      g M p = (M / 2 + 1 + (p - (2 * M + 2 * (M / 2) + 4)) / 2) + M / 2 + 1) ∨
    (2 * M + 2 * (M / 2) + 4 ≤ p ∧ p % 2 = 1 ∧
      g M p = (M + M / 2 + 2) + M - (M / 2 + 1 + (p - (2 * M + 2 * (M / 2) + 4)) / 2)) := by
  unfold g; split_ifs <;>
    first
    | (left; exact ⟨by omega, by omega, rfl⟩)
    | (right; left; exact ⟨by omega, by omega, rfl⟩)
    | (right; right; left; exact ⟨by omega, by omega, rfl⟩)
    | (right; right; right; left; exact ⟨by omega, by omega, by omega, rfl⟩)
    | (right; right; right; right; left; exact ⟨by omega, by omega, by omega, rfl⟩)
    | (right; right; right; right; right; left; exact ⟨by omega, by omega, rfl⟩)
    | (right; right; right; right; right; right; left; exact ⟨by omega, by omega, rfl⟩)
    | (right; right; right; right; right; right; right; exact ⟨by omega, by omega, rfl⟩)

theorem L_spec (M p : ℕ) :
    (p < 2 * (M / 2) + 2 ∧ L M p = p / 2) ∨
    (2 * (M / 2) + 2 ≤ p ∧ p < M + M / 2 + 2 ∧ L M p = p - M / 2 - 1) ∨
    (M + M / 2 + 2 ≤ p ∧ p < 2 * M + M / 2 + 3 ∧ L M p = 2 * M + M / 2 + 2 - p) ∨
    (2 * M + M / 2 + 3 ≤ p ∧ p < 2 * M + 2 * (M / 2) + 4 ∧ L M p = p - (2 * M + M / 2 + 3)) ∨
    (2 * M + 2 * (M / 2) + 4 ≤ p ∧ L M p = M / 2 + 1 + (p - (2 * M + 2 * (M / 2) + 4)) / 2) := by
  unfold L; split_ifs <;>
    first
    | (left; exact ⟨by omega, rfl⟩)
    | (right; left; exact ⟨by omega, by omega, rfl⟩)
    | (right; right; left; exact ⟨by omega, by omega, rfl⟩)
    | (right; right; right; left; exact ⟨by omega, by omega, rfl⟩)
    | (right; right; right; right; exact ⟨by omega, rfl⟩)

theorem g_lt {M p : ℕ} (hM : 1 ≤ M) (hp : p < 4 * M + 4) : g M p < 4 * M + 4 := by
  have := g_spec M p; omega

theorem g_g {M p : ℕ} (hM : 1 ≤ M) (hp : p < 4 * M + 4) : g M (g M p) = p := by
  have h1 := g_spec M p
  have h2 := g_spec M (g M p)
  generalize g M (g M p) = s at *
  generalize g M p = q at *
  omega

theorem g_dist {M p : ℕ} (hM : 1 ≤ M) (hp : p < 4 * M + 4) :
    p + M + 1 ≤ g M p ∨ g M p + M + 1 ≤ p := by
  have := g_spec M p; omega

theorem L_g {M p : ℕ} (hM : 1 ≤ M) (hp : p < 4 * M + 4) : L M (g M p) = L M p := by
  have h1 := g_spec M p
  have h2 := L_spec M (g M p)
  have h3 := L_spec M p
  generalize L M (g M p) = s at *
  generalize L M p = t at *
  generalize g M p = q at *
  omega

theorem L_le {M p : ℕ} (hM : 1 ≤ M) (hp : p < 4 * M + 4) : L M p ≤ M := by
  have := L_spec M p; omega

theorem L_succ {M p : ℕ} (hM : 1 ≤ M) (hp : p + 1 < 4 * M + 4) :
    L M (p + 1) ≤ L M p + 1 ∧ L M p ≤ L M (p + 1) + 1 := by
  have h1 := L_spec M p
  have h2 := L_spec M (p + 1)
  generalize L M (p + 1) = s at *
  generalize L M p = t at *
  omega

theorem L_zero (M : ℕ) : L M 0 = 0 := by have := L_spec M 0; omega

theorem L_last {M : ℕ} (hM : 1 ≤ M) : L M (4 * M + 3) = M := by
  have := L_spec M (4 * M + 3); omega

/-- The global matching on `0, …, 40(M+1)-1`. -/
public def F (M j : ℕ) : ℕ := (j / (4 * M + 4)) * (4 * M + 4) + g M (j % (4 * M + 4))

/-- The height function. -/
public def Hgt (M j : ℕ) : ℤ := ((j / (4 * M + 4)) * (M + 1) + L M (j % (4 * M + 4)) : ℕ)

theorem div_of {r b p : ℕ} (hp : p < r) : (b * r + p) / r = b := by
  have hr : 0 < r := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hp, zero_add]

theorem mod_of {r b p : ℕ} (hp : p < r) : (b * r + p) % r = p := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

theorem decomp (M j : ℕ) : ∃ b p, p < 4 * M + 4 ∧ j = b * (4 * M + 4) + p :=
  ⟨j / (4 * M + 4), j % (4 * M + 4), Nat.mod_lt _ (by omega),
    by rw [mul_comm]; exact (Nat.div_add_mod j _).symm⟩

theorem F_of {M b p : ℕ} (hp : p < 4 * M + 4) :
    F M (b * (4 * M + 4) + p) = b * (4 * M + 4) + g M p := by
  unfold F; rw [div_of hp, mod_of hp]

theorem Hgt_of {M b p : ℕ} (hp : p < 4 * M + 4) :
    Hgt M (b * (4 * M + 4) + p) = ((b * (M + 1) + L M p : ℕ) : ℤ) := by
  unfold Hgt; rw [div_of hp, mod_of hp]

theorem blk_lt {M b p : ℕ} (hj : b * (4 * M + 4) + p ≤ 40 * M + 39) : b < 10 := by
  by_contra h
  have : 10 * (4 * M + 4) ≤ b * (4 * M + 4) := Nat.mul_le_mul_right _ (by omega)
  omega

public theorem F_le {M j : ℕ} (hM : 1 ≤ M) (hj : j ≤ 40 * M + 39) : F M j ≤ 40 * M + 39 := by
  obtain ⟨b, p, hp, rfl⟩ := decomp M j
  have hb := blk_lt hj
  have hg := g_lt hM hp
  rw [F_of hp]
  interval_cases b <;> omega

public theorem F_F {M j : ℕ} (hM : 1 ≤ M) : F M (F M j) = j := by
  obtain ⟨b, p, hp, rfl⟩ := decomp M j
  rw [F_of hp, F_of (g_lt hM hp), g_g hM hp]

public theorem F_dist {M j : ℕ} (hM : 1 ≤ M) : (M + 1 : ℤ) ≤ |((F M j : ℕ) : ℤ) - j| := by
  obtain ⟨b, p, hp, rfl⟩ := decomp M j
  have hd := g_dist hM hp
  rw [F_of hp, le_abs]
  push_cast
  omega

public theorem F_ne {M j : ℕ} (hM : 1 ≤ M) : F M j ≠ j := by
  intro h
  have := F_dist (j := j) hM
  rw [h, sub_self, abs_zero] at this
  omega

public theorem Hgt_F {M j : ℕ} (hM : 1 ≤ M) : Hgt M (F M j) = Hgt M j := by
  obtain ⟨b, p, hp, rfl⟩ := decomp M j
  rw [F_of hp, Hgt_of (g_lt hM hp), Hgt_of hp, L_g hM hp]

public theorem Hgt_succ {M j : ℕ} (hM : 1 ≤ M) : |Hgt M (j + 1) - Hgt M j| ≤ 1 := by
  obtain ⟨b, p, hp, rfl⟩ := decomp M j
  rw [abs_le]
  by_cases h : p + 1 < 4 * M + 4
  · have e : b * (4 * M + 4) + p + 1 = b * (4 * M + 4) + (p + 1) := by ring
    rw [e, Hgt_of h, Hgt_of hp]
    have := L_succ hM h
    push_cast; constructor <;> omega
  · have hp' : p = 4 * M + 3 := by omega
    subst hp'
    have e : b * (4 * M + 4) + (4 * M + 3) + 1 = (b + 1) * (4 * M + 4) + 0 := by ring
    rw [e, Hgt_of (by omega), Hgt_of hp, L_zero, L_last hM]
    push_cast; constructor <;> nlinarith

/-- Paths of height difference at most `M + 1` stay within two adjacent blocks. -/
public theorem near {M a b : ℕ} (hM : 1 ≤ M) (ha : a ≤ 40 * M + 39) (hb : b ≤ 40 * M + 39)
    (h : |Hgt M a - Hgt M b| ≤ M + 1) : |(a : ℤ) - b| ≤ 8 * M + 7 := by
  obtain ⟨x, p, hp, rfl⟩ := decomp M a
  obtain ⟨y, q, hq, rfl⟩ := decomp M b
  have hx := blk_lt ha
  have hy := blk_lt hb
  have la := L_le hM hp
  have lb := L_le hM hq
  rw [Hgt_of hp, Hgt_of hq] at h
  rw [abs_le] at h ⊢
  push_cast at h ⊢
  interval_cases x <;> interval_cases y <;> omega

/-- Points at distance at least `N/3` have heights differing by at least `2M + 3`. -/
public theorem far {M a b : ℕ} (hM : 1 ≤ M) (ha : a ≤ 40 * M + 39) (hb : b ≤ 40 * M + 39)
    (h : (40 * M + 39 : ℤ) ≤ 3 * |(a : ℤ) - b|) : (2 * M + 3 : ℤ) ≤ |Hgt M a - Hgt M b| := by
  obtain ⟨x, p, hp, rfl⟩ := decomp M a
  obtain ⟨y, q, hq, rfl⟩ := decomp M b
  have hx := blk_lt ha
  have hy := blk_lt hb
  have la := L_le hM hp
  have lb := L_le hM hq
  rw [Hgt_of hp, Hgt_of hq, le_abs]
  have h' : (40 * M + 39 : ℤ) ≤ 3 * (((x * (4 * M + 4) + p : ℕ) : ℤ) - ((y * (4 * M + 4) + q : ℕ) : ℤ)) ∨
      (40 * M + 39 : ℤ) ≤ 3 * (((y * (4 * M + 4) + q : ℕ) : ℤ) - ((x * (4 * M + 4) + p : ℕ) : ℤ)) := by
    rcases abs_cases ((((x * (4 * M + 4) + p : ℕ) : ℤ)) - ((y * (4 * M + 4) + q : ℕ) : ℤ)) with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · left; rw [h1] at h; exact h
    · right; rw [h1] at h; linarith
  push_cast at h' ⊢
  interval_cases x <;> interval_cases y <;> omega

end Ulam.P164.Thm2Impl
