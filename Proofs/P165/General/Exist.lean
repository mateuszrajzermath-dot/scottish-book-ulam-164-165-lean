module

public import Proofs.P165.General.Basic

/-!
# Existence of greedy minimizers (Problem 165)
-/

@[expose] public section

namespace Ulam.P165.General

open Metric Filter Set

variable {d : ℕ}

theorem continuousOn_iSup_fintype {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    {f : ι → X → ℝ} {S : Set X} (h : ∀ i, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ⨆ i, f i x) S := by
  cases isEmpty_or_nonempty ι
  · simp only [Real.iSup_of_isEmpty]; exact continuousOn_const
  · have : (fun x => ⨆ i, f i x) =
        fun x => Finset.univ.sup' Finset.univ_nonempty (fun i => f i x) := by
      ext x; rw [Finset.sup'_univ_eq_ciSup]
    rw [this]; exact ContinuousOn.finset_sup'_apply _ (fun i _ => h i)

theorem continuous_update_apply (q : ℕ → EuclideanSpace ℝ (Fin d)) (n i : ℕ) :
    Continuous (fun x => Function.update q n x i) := by
  by_cases h : i = n
  · subst h; simp only [Function.update_self]; exact continuous_id
  · simpa [Function.update_of_ne h] using continuous_const

theorem exists_pos_le_all (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i < n, 0 < a i) :
    ∃ δ > 0, ∀ i < n, δ ≤ a i := by
  induction n with
  | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨δ, hδ, h⟩ := ih (fun i hi => ha i (by omega))
    refine ⟨min δ (a n), lt_min hδ (ha n (by omega)), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (min_le_left _ _).trans (h i hi)
    · exact min_le_right _ _

/-- The objective at step `n` as a function of the candidate image. -/
noncomputable def stepObj (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  objective p (Function.update q n x) (n + 1)

theorem stepObj_continuousOn (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hq : ∀ i < n, ∀ j < n, q i = q j → i = j) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : ∀ x ∈ S, ∀ i < n, x ≠ q i) : ContinuousOn (stepObj p q n) S := by
  unfold stepObj objective inverseLip
  refine ContinuousOn.add ?_ ?_
  · simp only [forwardLip]
    refine continuousOn_iSup_fintype fun i => continuousOn_iSup_fintype fun j => ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact (((continuous_update_apply q n i).sub
        (continuous_update_apply q n j)).norm.div_const _).continuousOn
    · simp only [if_neg hij]; exact continuousOn_const
  · simp only [forwardLip]
    refine continuousOn_iSup_fintype fun i => continuousOn_iSup_fintype fun j => ?_
    by_cases hij : i < j
    · simp only [if_pos hij]
      refine continuousOn_const.div (((continuous_update_apply q n i).sub
        (continuous_update_apply q n j)).norm.continuousOn) ?_
      intro x hx
      have hij' : (i : ℕ) < j := hij
      have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.2
      have hin : (i : ℕ) ≠ n := by omega
      rw [Function.update_of_ne hin, norm_ne_zero_iff, sub_ne_zero]
      rcases Nat.lt_or_eq_of_le hjn with hjn | hjn
      · rw [Function.update_of_ne hjn.ne]
        exact fun e => absurd (hq i (by omega) j hjn e) hij'.ne
      · rw [hjn, Function.update_self]
        exact fun e => hS x hx i (by omega) e.symm
    · simp only [if_neg hij]; exact continuousOn_const

theorem stepObj_nonneg (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (x) :
    0 ≤ stepObj p q n x :=
  add_nonneg (forwardLip_nonneg _ _ _) (inverseLip_nonneg _ _ _)

theorem stepObj_ge (p q : ℕ → EuclideanSpace ℝ (Fin d)) {n i : ℕ} (hi : i < n) (x) :
    ‖p i - p n‖ / ‖x - q i‖ ≤ stepObj p q n x := by
  have h := ratio_le_forwardLip (Function.update q n x) p hi (Nat.lt_succ_self n)
  rw [Function.update_of_ne hi.ne, Function.update_self, norm_sub_rev (q i)] at h
  exact h.trans (le_add_of_nonneg_left (forwardLip_nonneg _ _ _))

theorem exists_min (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKi : K.Infinite)
    (p : ℕ → EuclideanSpace ℝ (Fin d)) (hp : Function.Injective p)
    (q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (hq : ∀ i < n, ∀ j < n, q i = q j → i = j) :
    ∃ x ∈ K, (∀ i < n, x ≠ q i) ∧
      ∀ y ∈ K, (∀ i < n, y ≠ q i) → stepObj p q n x ≤ stepObj p q n y := by
  obtain ⟨x0, hx0K, hx0⟩ := (hKi.diff ((Finset.range n).finite_toSet.image q)).nonempty
  have hx0q : ∀ i < n, x0 ≠ q i := fun i hi e =>
    hx0 ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 hi), e.symm⟩
  set J0 := stepObj p q n x0
  have hJ0 : 0 < J0 + 1 := by linarith [stepObj_nonneg p q n x0]
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_all n
    (fun i => min ‖x0 - q i‖ (‖p i - p n‖ / (J0 + 1))) (fun i hi => by
      refine lt_min (norm_pos_iff.2 (sub_ne_zero.2 (hx0q i hi))) (div_pos ?_ hJ0)
      exact norm_pos_iff.2 (sub_ne_zero.2 (hp.ne hi.ne)))
  set S := K ∩ {x | ∀ i < n, δ ≤ ‖x - q i‖}
  have hSc : IsCompact S := by
    refine hK.inter_right ?_
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hSq : ∀ x ∈ S, ∀ i < n, x ≠ q i := fun x hx i hi e => by
    have := hx.2 i hi; rw [e, sub_self, norm_zero] at this; linarith
  have hx0S : x0 ∈ S := ⟨hx0K, fun i hi => (hδle i hi).trans (min_le_left _ _)⟩
  obtain ⟨xm, hxmS, hmin⟩ :=
    hSc.exists_isMinOn ⟨x0, hx0S⟩ (stepObj_continuousOn p q n hq S hSq)
  refine ⟨xm, hxmS.1, hSq xm hxmS, fun y hyK hyq => ?_⟩
  by_cases hy : ∀ i < n, δ ≤ ‖y - q i‖
  · exact hmin ⟨hyK, hy⟩
  · push_neg at hy
    obtain ⟨i, hi, hlt⟩ := hy
    have hpos : 0 < ‖y - q i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hyq i hi))
    have h1 : ‖y - q i‖ ≤ ‖p i - p n‖ / (J0 + 1) :=
      hlt.le.trans ((hδle i hi).trans (min_le_right _ _))
    have h2 : J0 + 1 ≤ ‖p i - p n‖ / ‖y - q i‖ := by
      rw [le_div_iff₀ hpos]; rw [le_div_iff₀ hJ0] at h1; linarith
    have h3 := stepObj_ge p q hi y
    have h4 : stepObj p q n xm ≤ J0 := hmin hx0S
    linarith

/-- The greedy step can always be carried out. -/
theorem exists_greedyChoice (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hKi : K.Infinite) (p : ℕ → EuclideanSpace ℝ (Fin d)) (hp : Function.Injective p)
    (q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (hq : ∀ i < n, ∀ j < n, q i = q j → i = j) :
    ∃ x, IsGreedyChoice K p (Function.update q n x) n := by
  obtain ⟨x, hxK, hxq, hmin⟩ := exists_min K hK hKi p hp q n hq
  refine ⟨x, ?_, ?_, ?_⟩
  · simpa using hxK
  · intro i hi; rw [Function.update_self, Function.update_of_ne hi.ne]; exact hxq i hi
  · intro y hyK hyq
    simp only [Function.update_idem]
    refine hmin y hyK fun i hi => ?_
    have := hyq i hi; rwa [Function.update_of_ne hi.ne] at this

section Construction

variable (K : Set (EuclideanSpace ℝ (Fin d))) (p : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ)
  (q₀ : ℕ → EuclideanSpace ℝ (Fin d))

open Classical in
/-- One greedy step (a default value if no greedy choice exists). -/
noncomputable def step (q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if h : ∃ x, IsGreedyChoice K p (Function.update q n x) n then h.choose else 0

theorem step_spec {q : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (h : ∃ x, IsGreedyChoice K p (Function.update q n x) n) :
    IsGreedyChoice K p (Function.update q n (step K p q n)) n := by
  unfold step; rw [dif_pos h]; exact h.choose_spec

/-- The partial sequences: `Qseq k` has its first `max k N` entries fixed. -/
noncomputable def Qseq : ℕ → ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => q₀
  | k + 1 => if k < N then Qseq k else Function.update (Qseq k) k (step K p (Qseq k) k)

theorem Qseq_succ_apply {k i : ℕ} (hi : i < k) : Qseq K p N q₀ (k + 1) i = Qseq K p N q₀ k i := by
  simp only [Qseq]; split_ifs
  · rfl
  · exact Function.update_of_ne hi.ne _ _

theorem Qseq_stable {k i : ℕ} (hi : i < k) : ∀ m, k ≤ m → Qseq K p N q₀ m i = Qseq K p N q₀ k i := by
  intro m hm
  induction m with
  | zero => rw [Nat.le_zero.1 hm]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hm with hm | hm
    · rw [Qseq_succ_apply K p N q₀ (by omega), ih (by omega)]
    · rw [hm]

theorem Qseq_le_N : ∀ k, k ≤ N → Qseq K p N q₀ k = q₀
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [Qseq, if_pos (show k < N by omega)]; exact Qseq_le_N k (by omega)

theorem Qseq_greedy (hK : IsCompact K) (hKi : K.Infinite) (hp : Function.Injective p)
    (hq₀ : ∀ i < N, ∀ j < N, q₀ i = q₀ j → i = j) :
    ∀ k, N ≤ k → (∀ i < k, ∀ j < k, Qseq K p N q₀ k i = Qseq K p N q₀ k j → i = j) ∧
      IsGreedyChoice K p (Qseq K p N q₀ (k + 1)) k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hD : ∀ i < N, ∀ j < N, Qseq K p N q₀ N i = Qseq K p N q₀ N j → i = j := by
      rw [Qseq_le_N K p N q₀ N le_rfl]; exact hq₀
    refine ⟨hD, ?_⟩
    have := step_spec K p (exists_greedyChoice K hK hKi p hp _ N hD)
    simpa only [Qseq, lt_irrefl, if_false] using this
  | succ k hk ih =>
    obtain ⟨hD, hG⟩ := ih
    have hD' : ∀ i < k + 1, ∀ j < k + 1,
        Qseq K p N q₀ (k + 1) i = Qseq K p N q₀ (k + 1) j → i = j := by
      have key : ∀ i < k, Qseq K p N q₀ (k + 1) k ≠ Qseq K p N q₀ (k + 1) i := hG.2.1
      intro i hi j hj e
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Qseq_succ_apply K p N q₀ hi, Qseq_succ_apply K p N q₀ hj] at e
        exact hD i hi j hj e
      · exact absurd e.symm (key i hi)
      · exact absurd e (key j hj)
      · rfl
    refine ⟨hD', ?_⟩
    have := step_spec K p (exists_greedyChoice K hK hKi p hp _ (k + 1) hD')
    simpa only [Qseq, show ¬ (k + 1 < N) by omega, if_false] using this

end Construction

end Ulam.P165.General

namespace Ulam.P165

open Ulam.P165.General

/-- **Existence of minimizers**: the greedy procedure can always be carried out. -/
theorem minimizersExist : MinimizersExistStatement := by
  intro d K hK hKi p hp N q₀ _ hq₀
  refine ⟨fun n => Qseq K p N q₀ (n + 1) n, fun i hi => ?_, fun n hn => ?_⟩
  · show Qseq K p N q₀ (i + 1) i = q₀ i
    rw [← Qseq_stable K p N q₀ (Nat.lt_succ_self i) N hi, Qseq_le_N K p N q₀ N le_rfl]
  · refine isGreedyChoice_congr (fun i hi => ?_) (Qseq_greedy K p N q₀ hK hKi hp hq₀ n hn).2
    exact Qseq_stable K p N q₀ (Nat.lt_succ_self i) (n + 1) (by omega)

end Ulam.P165

end
