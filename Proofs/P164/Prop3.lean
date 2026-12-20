module

public import Spec.P164Statements

namespace Ulam.P164.Prop3Impl

open Ulam.P164

variable (X : Finset ℝ) (T : ℝ → ℝ)

/-- `q` is reachable from `p` along a permissible path of length at most `n`. -/
def R (n : ℕ) (p q : ℝ) : Prop :=
  ∃ (γ : ℕ → ℝ) (ℓ : ℕ), ℓ ≤ n ∧ IsPermissiblePath X T γ ℓ ∧ γ 0 = p ∧ γ ℓ = q

variable {X T}

theorem path_mem (hT : ∀ x ∈ X, T x ∈ X) {γ : ℕ → ℝ} {ℓ : ℕ}
    (h : IsPermissiblePath X T γ ℓ) : ∀ i ≤ ℓ, γ i ∈ X := by
  intro i hi
  induction i with
  | zero => exact h.1
  | succ i ih =>
    rcases h.2 i (by omega) with hs | hs
    · rw [hs]; exact hT _ (ih (by omega))
    · exact hs.1

theorem R_mem (hT : ∀ x ∈ X, T x ∈ X) {n : ℕ} {p q : ℝ} (h : R X T n p q) : q ∈ X := by
  obtain ⟨γ, ℓ, -, hγ, -, rfl⟩ := h
  exact path_mem hT hγ ℓ le_rfl

theorem R_mono {n m : ℕ} (hnm : n ≤ m) {p q : ℝ} (h : R X T n p q) : R X T m p q := by
  obtain ⟨γ, ℓ, hℓ, hγ, h0, h1⟩ := h
  exact ⟨γ, ℓ, hℓ.trans hnm, hγ, h0, h1⟩

theorem R_zero {p : ℝ} (hp : p ∈ X) : R X T 0 p p :=
  ⟨fun _ => p, 0, le_rfl, ⟨hp, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, rfl, rfl⟩

theorem R_succ {n : ℕ} {p r q : ℝ} (h : R X T n p r) (hs : PermissibleStep X T r q) :
    R X T (n+1) p q := by
  obtain ⟨γ, ℓ, hℓ, hγ, h0, h1⟩ := h
  refine ⟨fun i => if i ≤ ℓ then γ i else q, ℓ + 1, by omega, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using hγ.1
  · intro i hi
    by_cases hil : i < ℓ
    · have h1' : i ≤ ℓ := hil.le
      have h2' : i + 1 ≤ ℓ := hil
      simp only [h1', h2', ite_true]
      exact hγ.2 i hil
    · have : i = ℓ := by omega
      subst this
      simp only [le_refl, ite_true, show ¬ (i + 1 ≤ i) by omega, ite_false]
      rw [h1]; exact hs
  · simpa using h0
  · simp

theorem R_decomp {n : ℕ} {p q : ℝ} (h : R X T (n+1) p q) :
    R X T n p q ∨ ∃ r, R X T n p r ∧ PermissibleStep X T r q := by
  obtain ⟨γ, ℓ, hℓ, hγ, h0, h1⟩ := h
  by_cases hl : ℓ ≤ n
  · exact Or.inl ⟨γ, ℓ, hl, hγ, h0, h1⟩
  · have : ℓ = n + 1 := by omega
    subst this
    refine Or.inr ⟨γ n, ⟨γ, n, le_rfl, ⟨hγ.1, fun i hi => hγ.2 i (by omega)⟩, h0, rfl⟩, ?_⟩
    rw [← h1]; exact hγ.2 n (by omega)

variable (X T) in
/-- The set of points reachable from `p` within `n` steps. -/
noncomputable def A (p : ℝ) (n : ℕ) : Finset ℝ :=
  @Finset.filter ℝ (fun q => R X T n p q) (Classical.decPred _) X

theorem mem_A {p q : ℝ} {n : ℕ} : q ∈ A X T p n ↔ q ∈ X ∧ R X T n p q := by
  unfold A; exact @Finset.mem_filter ℝ _ (Classical.decPred _) X q

theorem A_sub {p : ℝ} {n : ℕ} : A X T p n ⊆ X := fun _ h => (mem_A.1 h).1

theorem A_mono {p : ℝ} {n m : ℕ} (h : n ≤ m) : A X T p n ⊆ A X T p m := by
  intro q hq
  rw [mem_A] at hq ⊢
  exact ⟨hq.1, R_mono h hq.2⟩

theorem A_stable (hT : ∀ x ∈ X, T x ∈ X) {p : ℝ} {n : ℕ} (h : A X T p (n+1) = A X T p n) :
    ∀ k, A X T p (n+k) = A X T p n := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    apply le_antisymm
    · intro q hq
      rw [mem_A] at hq
      rcases R_decomp (n := n + k) hq.2 with h' | ⟨r, hr, hs⟩
      · rw [← ih, mem_A]; exact ⟨hq.1, h'⟩
      · have hrA : r ∈ A X T p n := by rw [← ih, mem_A]; exact ⟨R_mem hT hr, hr⟩
        rw [mem_A] at hrA
        rw [← h, mem_A]; exact ⟨hq.1, R_succ hrA.2 hs⟩
    · exact A_mono (by omega)

theorem dich (hT : ∀ x ∈ X, T x ∈ X) {p : ℝ} (hp : p ∈ X) :
    ∀ m, (∀ m', A X T p m' ⊆ A X T p m) ∨ m + 1 ≤ (A X T p m).card := by
  intro m
  induction m with
  | zero =>
    right
    have hpA : p ∈ A X T p 0 := mem_A.2 ⟨hp, R_zero hp⟩
    have := Finset.card_pos.2 ⟨p, hpA⟩
    omega
  | succ m ih =>
    rcases ih with hs | hc
    · left; intro m'; exact (hs m').trans (A_mono (Nat.le_succ m))
    · by_cases heq : A X T p (m+1) = A X T p m
      · left
        intro m'
        rw [heq]
        rcases le_total m' m with h | h
        · exact A_mono h
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [A_stable hT heq k]
      · right
        have hss : A X T p m ⊂ A X T p (m+1) :=
          Finset.ssubset_iff_subset_ne.2 ⟨A_mono (Nat.le_succ m), fun h => heq h.symm⟩
        have := Finset.card_lt_card hss
        omega

theorem R_bound (hT : ∀ x ∈ X, T x ∈ X) {p : ℝ} (hp : p ∈ X) {n : ℕ} {q : ℝ}
    (h : R X T n p q) : R X T (X.card - 1) p q := by
  have hstab : ∀ m', A X T p m' ⊆ A X T p (X.card - 1) := by
    rcases dich hT hp (X.card - 1) with hs | hc
    · exact hs
    · have hpos := Finset.card_pos.2 ⟨p, hp⟩
      have hcard : X.card ≤ (A X T p (X.card - 1)).card := by omega
      have := Finset.eq_of_subset_of_card_le A_sub hcard
      intro m'; rw [this]; exact A_sub
  have := hstab n (mem_A.2 ⟨R_mem hT h, h⟩)
  exact (mem_A.1 this).2

theorem connected (hT : Set.BijOn T X X) {p : ℝ} (hp : p ∈ X) :
    ∀ q ∈ X, R X T (X.card - 1) p q := by
  have hmaps : ∀ x ∈ X, T x ∈ X := fun x hx => hT.mapsTo hx
  set S := A X T p (X.card - 1) with hS
  have hstep : ∀ r ∈ S, ∀ q, PermissibleStep X T r q → q ∈ S := by
    intro r hr q hs
    have h2 := R_succ (mem_A.1 hr).2 hs
    exact mem_A.2 ⟨R_mem hmaps h2, R_bound hmaps hp h2⟩
  have hpS : p ∈ S := mem_A.2 ⟨hp, R_bound hmaps hp (R_zero hp)⟩
  have himg : S.image T = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hstep x hx _ (Or.inl rfl)
    · rw [Finset.card_image_of_injOn]
      exact hT.injOn.mono (fun x hx => A_sub (Finset.mem_coe.1 hx))
  have hnb : ∀ r ∈ S, ∀ z, IsImmediateNeighbor X r z → z ∈ S := by
    intro r hr z hz
    have : r ∈ S.image T := by rw [himg]; exact hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 this
    exact hstep y hy z (Or.inr hz)
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hbX, hbS⟩ := hcon
  have hbS' : b ∉ S := fun h => hbS (mem_A.1 h).2
  obtain ⟨c, hcS, hcmin⟩ := S.exists_min_image (fun c => |c - b|) ⟨p, hpS⟩
  have hcb : c ≠ b := fun h => hbS' (h ▸ hcS)
  rcases lt_or_gt_of_ne hcb with hlt | hgt
  · have hbF : b ∈ X.filter (fun w => c < w) := Finset.mem_filter.2 ⟨hbX, hlt⟩
    obtain ⟨d, hdF, hdmin⟩ := (X.filter (fun w => c < w)).exists_min_image id ⟨b, hbF⟩
    rw [Finset.mem_filter] at hdF
    have hdS : d ∈ S := hnb c hcS d ⟨hdF.1, Or.inr ⟨hdF.2, fun w hw hw' => by
      have : d ≤ w := hdmin w (Finset.mem_filter.2 ⟨hw, hw'.1⟩)
      linarith [hw'.2]⟩⟩
    have hdb : d ≤ b := hdmin b hbF
    have hdb' : d ≠ b := fun h => hbS' (h ▸ hdS)
    have hdb2 : d < b := lt_of_le_of_ne hdb hdb'
    have := hcmin d hdS
    rw [abs_of_neg (by linarith : c - b < 0), abs_of_neg (by linarith : d - b < 0)] at this
    linarith [hdF.2]
  · have hbF : b ∈ X.filter (fun w => w < c) := Finset.mem_filter.2 ⟨hbX, hgt⟩
    obtain ⟨d, hdF, hdmax⟩ := (X.filter (fun w => w < c)).exists_max_image id ⟨b, hbF⟩
    rw [Finset.mem_filter] at hdF
    have hdS : d ∈ S := hnb c hcS d ⟨hdF.1, Or.inl ⟨hdF.2, fun w hw hw' => by
      have : w ≤ d := hdmax w (Finset.mem_filter.2 ⟨hw, hw'.2⟩)
      linarith [hw'.1]⟩⟩
    have hdb : b ≤ d := hdmax b hbF
    have hdb' : b ≠ d := fun h => hbS' (h ▸ hdS)
    have hdb2 : b < d := lt_of_le_of_ne hdb hdb'
    have := hcmin d hdS
    rw [abs_of_pos (by linarith : 0 < c - b), abs_of_pos (by linarith : 0 < d - b)] at this
    linarith [hdF.2]

end Ulam.P164.Prop3Impl

namespace Ulam.P164

public theorem prop3 : Prop3Statement := by
  intro X T hX h0 h1 hT
  have conn := fun p (hp : p ∈ X) q (hq : q ∈ X) => Prop3Impl.connected hT hp q hq
  refine ⟨fun p hp q hq => ?_, fun p hp => ?_⟩
  · obtain ⟨γ, ℓ, hℓ, hγ, h0', h1'⟩ := conn p hp q hq
    exact ⟨γ, ℓ, hℓ, hγ, h0', h1'⟩
  · have hpI := hX p hp
    by_cases hp2 : p ≤ 1/2
    · obtain ⟨γ, ℓ, hℓ, hγ, h0', h1'⟩ := conn p hp 1 h1
      refine ⟨γ, ℓ, hℓ, hγ, h0', ?_⟩
      rw [h0', h1', abs_of_nonneg (by linarith)]; linarith
    · obtain ⟨γ, ℓ, hℓ, hγ, h0', h1'⟩ := conn p hp 0 h0
      refine ⟨γ, ℓ, hℓ, hγ, h0', ?_⟩
      rw [h0', h1', abs_of_nonpos (by linarith [hpI.2])]; linarith

public theorem escapeTime_le_card_sub_one (X : Finset ℝ) (T : ℝ → ℝ)
    (hX : ∀ p ∈ X, p ∈ Set.Icc (0:ℝ) 1) (h0 : (0:ℝ) ∈ X) (h1 : (1:ℝ) ∈ X)
    (hT : Set.BijOn T X X) : escapeTime X T ≤ ((X.card - 1 : ℕ) : ℕ∞) := by
  obtain ⟨-, h2⟩ := prop3 X T hX h0 h1 hT
  obtain ⟨γ, ℓ, hℓ, hγ, -, hesc⟩ := h2 0 h0
  unfold escapeTime
  refine (iInf₂_le ℓ ⟨γ, hγ, hesc⟩).trans ?_
  exact_mod_cast hℓ

end Ulam.P164
