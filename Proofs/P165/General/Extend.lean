module

public import Proofs.P165.General.Basic

/-!
# Bounded constants give a bi-Lipschitz extension; divergence criterion (Problem 165)
-/

@[expose] public section

namespace Ulam.P165.General

open Metric Filter Set Topology

variable {d : ℕ}

theorem pair_bounds {p q : ℕ → EuclideanSpace ℝ (Fin d)} (hp : Function.Injective p)
    (hq : Function.Injective q) {C : ℝ} (hobj : ∀ n, objective p q n ≤ C) :
    ∀ i j, ‖q i - q j‖ ≤ C * ‖p i - p j‖ ∧ ‖p i - p j‖ ≤ C * ‖q i - q j‖ := by
  have hlt : ∀ i j, i < j → ‖q i - q j‖ ≤ C * ‖p i - p j‖ ∧ ‖p i - p j‖ ≤ C * ‖q i - q j‖ := by
    intro i j hij
    have hpp : 0 < ‖p i - p j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hp.ne hij.ne))
    have hqq : 0 < ‖q i - q j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hq.ne hij.ne))
    have h1 := ratio_le_forwardLip p q hij (Nat.lt_succ_self j)
    have h2 := ratio_le_forwardLip q p hij (Nat.lt_succ_self j)
    have h3 := hobj (j + 1)
    have h4 := forwardLip_nonneg p q (j + 1)
    have h5 := forwardLip_nonneg q p (j + 1)
    simp only [objective, inverseLip] at h3
    rw [div_le_iff₀ hpp] at h1
    rw [div_le_iff₀ hqq] at h2
    constructor <;> nlinarith
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt i j h
  · simp
  · rw [norm_sub_rev (q i), norm_sub_rev (p i)]; exact hlt j i h

end Ulam.P165.General

namespace Ulam.P165

open Ulam.P165.General Metric Filter Set Topology

/-- **Bounded constants give a bi-Lipschitz extension.** -/
theorem boundedExtends : BoundedExtendsStatement := by
  intro d K p q hK hpK hqK hp hq hdense ⟨B, hB⟩
  have hobj : ∀ n, objective p q n ≤ max B 1 := fun n => (hB ⟨n, rfl⟩).trans (le_max_left _ _)
  set C := max B 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := by linarith
  have hall := pair_bounds hp hq hobj
  have hall' : ∀ i j, C⁻¹ * ‖p i - p j‖ ≤ ‖q i - q j‖ ∧ ‖q i - q j‖ ≤ C * ‖p i - p j‖ :=
    fun i j => ⟨(inv_mul_le_iff₀ hCpos).2 (hall i j).2, (hall i j).1⟩
  refine ⟨C, hC1, hall', ?_⟩
  -- the map `p i ↦ q i`
  set f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => q (Function.invFun p x)
    with hfdef
  have hf : ∀ i, f (p i) = q i := fun i => by
    simp only [hfdef, Function.leftInverse_invFun hp i]
  have hlip : ∀ k : Fin d, LipschitzOnWith (Real.toNNReal C) (fun x => f x k) (range p) := by
    intro k
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [Real.coe_toNNReal _ hCpos.le]
    simp only [hf]
    calc dist (q i k) (q j k) ≤ dist (q i) (q j) := PiLp.dist_apply_le _ _ _
      _ = ‖q i - q j‖ := dist_eq_norm _ _
      _ ≤ C * ‖p i - p j‖ := (hall i j).1
      _ = C * dist (p i) (p j) := by rw [dist_eq_norm]
  choose g hg using fun k => (hlip k).extend_real
  obtain ⟨F, hFc, hF⟩ : ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Continuous F ∧ ∀ i, F (p i) = q i := by
    refine ⟨fun x => WithLp.toLp 2 (fun k => g k x),
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => (hg k).1.continuous), ?_⟩
    intro i
    ext k
    show g k (p i) = q i k
    rw [← (hg k).2 ⟨i, rfl⟩]
    simp only [hf]
  -- the two-sided bound on `K`
  have hbound : ∀ x ∈ K, ∀ y ∈ K,
      C⁻¹ * ‖x - y‖ ≤ ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ C * ‖x - y‖ := by
    set P : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {z | C⁻¹ * ‖z.1 - z.2‖ ≤ ‖F z.1 - F z.2‖} ∩ {z | ‖F z.1 - F z.2‖ ≤ C * ‖z.1 - z.2‖}
    have hPc : IsClosed P := by
      refine IsClosed.inter (isClosed_le ?_ ?_) (isClosed_le ?_ ?_) <;> fun_prop
    have hsub : range p ×ˢ range p ⊆ P := by
      rintro ⟨_, _⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      simp only [P, mem_inter_iff, mem_setOf_eq, hF]
      exact hall' i j
    intro x hx y hy
    have hxy : (x, y) ∈ closure (range p ×ˢ range p) := by
      rw [closure_prod_eq]; exact ⟨hdense hx, hdense hy⟩
    have h := closure_minimal hsub hPc hxy
    exact ⟨h.1, h.2⟩
  refine ⟨F, hFc.continuousOn, ?_, hF, hbound, ?_⟩
  · intro x hx
    have : F x ∈ closure K :=
      map_mem_closure hFc (hdense hx) (by rintro _ ⟨i, rfl⟩; rw [hF]; exact hqK i)
    rwa [hK.closure_eq] at this
  · intro G hGc hG
    refine Set.EqOn.of_subset_closure (s := range p) ?_ hGc hFc.continuousOn
      (range_subset_iff.2 hpK) hdense
    rintro _ ⟨i, rfl⟩
    rw [hG, hF]

/-- **Divergence criterion.** If `p` is dense in the closed set `K` and the assignment
`p i ↦ q i` (`i < m`) has no extension to a continuous injection `K → K`, then
`L_n + L'_n → ∞`. -/
theorem tendsto_of_not_extends {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {p q : ℕ → EuclideanSpace ℝ (Fin d)} (hK : IsClosed K) (hpK : ∀ i, p i ∈ K)
    (hqK : ∀ i, q i ∈ K) (hp : Function.Injective p) (hq : Function.Injective q)
    (hdense : K ⊆ closure (range p)) {m : ℕ} (hm : ¬ ExtendsToContinuousInjection K p q m) :
    Tendsto (objective p q) atTop atTop := by
  have hnb : ¬ BddAbove (range (objective p q)) := by
    intro hb
    obtain ⟨C, hC1, -, F, hFc, hFm, hF, hFb, -⟩ :=
      boundedExtends d K p q hK hpK hqK hp hq hdense hb
    refine hm ⟨F, ⟨hFc, hFm, fun x hx y hy hxy => ?_⟩, fun i _ => hF i⟩
    have h := (hFb x hx y hy).1
    rw [hxy, sub_self, norm_zero] at h
    have hC : 0 < C⁻¹ := inv_pos.2 (by linarith)
    have : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  refine tendsto_atTop_atTop_of_monotone (objective_mono p q) fun b => ?_
  rw [not_bddAbove_iff] at hnb
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hnb b
  exact ⟨n, hn.le⟩

end Ulam.P165

end
