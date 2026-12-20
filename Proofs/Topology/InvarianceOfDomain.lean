module

public import Proofs.Topology.Brouwer
public import Proofs.Topology.Perturb

namespace Ulam.InvDom

open Set Metric Filter Topology

namespace IoD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- radial push-out map onto the sphere -/
noncomputable def push (c : E) (ε : ℝ) (y : E) : E := c + max 1 (ε / ‖y - c‖) • (y - c)

lemma push_of_le {c y : E} {ε : ℝ} (h : ε ≤ ‖y - c‖) : push c ε y = y := by
  unfold push
  rcases le_or_gt ε 0 with hε | hε
  · have : ε / ‖y - c‖ ≤ 1 := by
      have : ε / ‖y - c‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hε (norm_nonneg _)
      linarith
    rw [max_eq_left this]; simp
  · have hpos : 0 < ‖y - c‖ := lt_of_lt_of_le hε h
    have : ε / ‖y - c‖ ≤ 1 := (div_le_one hpos).2 h
    rw [max_eq_left this]; simp

lemma push_mem_sphere {c y : E} {ε : ℝ} (hε : 0 < ε) (hy : y ≠ c) (h : ‖y - c‖ < ε) :
    push c ε y ∈ sphere c ε := by
  have hpos : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h1 : 1 ≤ ε / ‖y - c‖ := (one_le_div hpos).2 h.le
  rw [mem_sphere, dist_eq_norm, push, max_eq_right h1, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos hε hpos), div_mul_cancel₀ _ hpos.ne']

lemma continuousOn_push (c : E) (ε : ℝ) {K : Set E} (hc : c ∉ K) : ContinuousOn (push c ε) K := by
  unfold push
  refine continuousOn_const.add (ContinuousOn.smul ?_ (continuousOn_id.sub continuousOn_const))
  refine ContinuousOn.sup continuousOn_const (continuousOn_const.div
    (continuous_norm.comp_continuousOn (continuousOn_id.sub continuousOn_const)) ?_)
  intro y hy
  simp only [ne_eq, norm_eq_zero, sub_eq_zero]
  rintro rfl
  exact hc hy

end IoD

open IoD in
/-- If `f` is continuous and injective on the closed unit ball, then `f 0` is an interior point
of `f '' B`. -/
public theorem image_closedBall_mem_nhds {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hc : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1)) :
    f '' closedBall 0 1 ∈ 𝓝 (f 0) := by
  set B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 1 with hBdef
  set K := f '' B with hKdef
  have hBc : IsCompact B := isCompact_closedBall 0 1
  have hKc : IsCompact K := hBc.image_of_continuousOn hc
  have hKcl : IsClosed K := hKc.isClosed
  set g := Function.invFunOn f B
  have hgf : ∀ x ∈ B, g (f x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hgK : ∀ y ∈ K, g y ∈ B ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hgc : ContinuousOn g K := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨f '' (t ∩ B), ((hBc.inter_left ht).image_of_continuousOn
      (hc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hyt, hyK⟩
      exact ⟨⟨g y, ⟨hyt, (hgK y hyK).1⟩, (hgK y hyK).2⟩, hyK⟩
    · rintro ⟨⟨x, ⟨hxt, hxB⟩, rfl⟩, hyK⟩
      refine ⟨?_, hyK⟩
      show g (f x) ∈ t
      rw [hgf x hxB]; exact hxt
  obtain ⟨G0, hG0⟩ := ContinuousMap.exists_restrict_eq hKcl ⟨K.domRestrict g, hgc.domRestrict⟩
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := ⇑G0
  have hGK : ∀ y ∈ K, G y = g y := fun y hy =>
    congrArg (fun F : C(K, EuclideanSpace ℝ (Fin n)) => F ⟨y, hy⟩) hG0
  have hGc : Continuous G := G0.continuous
  have hGf : ∀ x ∈ B, G (f x) = x := fun x hx => by
    rw [hGK _ (mem_image_of_mem f hx), hgf x hx]
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B := by simp [hBdef]
  have hG0' : G (f 0) = 0 := hGf 0 h0B
  by_contra hK
  obtain ⟨η, hη, hηG⟩ := Metric.continuousAt_iff.1 (hGc.continuousAt (x := f 0)) (1 / 10) (by norm_num)
  set ε := η / 3
  have hεη : ε = η / 3 := rfl
  have hε : 0 < ε := by positivity
  have hsmall : ∀ y, ‖y - f 0‖ ≤ 2 * ε → ‖G y‖ < 1 / 10 := by
    intro y hy
    have := hηG (x := y) (by rw [dist_eq_norm]; linarith [hεη])
    rwa [dist_eq_norm, hG0', sub_zero] at this
  obtain ⟨c, hcball, hcK⟩ : ∃ c ∈ ball (f 0) ε, c ∉ K := by
    by_contra hcon
    push Not at hcon
    exact hK (Metric.mem_nhds_iff.2 ⟨ε, hε, fun y hy => hcon y hy⟩)
  have hcf : ‖c - f 0‖ < ε := by rwa [mem_ball, dist_eq_norm] at hcball
  set S1 : Set (EuclideanSpace ℝ (Fin n)) := K ∩ {y | ε ≤ ‖y - c‖} with hS1def
  have hS1c : IsCompact S1 :=
    hKc.inter_right (isClosed_le continuous_const (continuous_norm.comp
      (continuous_id.sub continuous_const)))
  have hGne : ∀ y ∈ S1, G y ≠ 0 := by
    rintro y ⟨hyK, hyc⟩ hy0
    rw [hGK y hyK] at hy0
    have hyf : y = f 0 := by rw [← (hgK y hyK).2, hy0]
    simp only [mem_ofPred_eq] at hyc
    rw [hyf, norm_sub_rev] at hyc
    linarith
  obtain ⟨δ, hδ, hδ1, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ ∀ y ∈ S1, δ ≤ ‖G y‖ := by
    rcases S1.eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 10, by norm_num, le_rfl, by simp [he]⟩
    · obtain ⟨y0, hy0, hmin⟩ := hS1c.exists_isMinOn hne
        (continuous_norm.comp hGc).continuousOn
      refine ⟨min (1 / 10) ‖G y0‖, lt_min (by norm_num) (norm_pos_iff.2 (hGne y0 hy0)),
        min_le_left _ _, fun y hy => (min_le_right _ _).trans (hmin hy)⟩
  obtain ⟨H, hHc, hHG, hH0⟩ := exists_nonvanishing_approx S1 hS1c c hε G hGc.continuousOn hδ hδS
  have hΦc : ContinuousOn (push c ε) K := continuousOn_push c ε hcK
  have hΦm : MapsTo (push c ε) K (S1 ∪ sphere c ε) := by
    intro y hyK
    by_cases hy : ε ≤ ‖y - c‖
    · left; rw [push_of_le hy]; exact ⟨hyK, hy⟩
    · right
      exact push_mem_sphere hε (fun h : y = c => hcK (by rw [← h]; exact hyK)) (not_le.1 hy)
  set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x - H (push c ε (f x))
  have hhc : ContinuousOn h B :=
    continuousOn_id.sub (hHc.comp (hΦc.comp hc (mapsTo_image f B)) (hΦm.comp (mapsTo_image f B)))
  have hhm : MapsTo h B B := by
    intro x hx
    simp only [hBdef, mem_closedBall_zero_iff] at hx ⊢
    have hxB : x ∈ B := by simpa [hBdef] using hx
    have hfxK : f x ∈ K := mem_image_of_mem f hxB
    by_cases hfx : ε ≤ ‖f x - c‖
    · have e1 : h x = -(H (f x) - G (f x)) := by
        simp only [h, push_of_le hfx, hGf x hxB]; abel
      rw [e1, norm_neg]
      have := hHG (f x) (Or.inl ⟨hfxK, hfx⟩)
      linarith
    · push Not at hfx
      have hfx0 : ‖f x - f 0‖ ≤ 2 * ε := by
        have := norm_sub_le_norm_sub_add_norm_sub (f x) c (f 0)
        linarith
      have hxs : ‖x‖ < 1 / 10 := by
        have := hsmall (f x) hfx0
        rwa [hGf x hxB] at this
      have hsph := push_mem_sphere hε (fun h : f x = c => hcK (by rw [← h]; exact hfxK)) hfx
      set z := push c ε (f x)
      have hz : ‖z - c‖ = ε := by rwa [mem_sphere, dist_eq_norm] at hsph
      have hz0 : ‖z - f 0‖ ≤ 2 * ε := by
        have := norm_sub_le_norm_sub_add_norm_sub z c (f 0)
        linarith
      have hGz := hsmall z hz0
      have hHz := hHG z (Or.inr hsph)
      have hHz' : ‖H z‖ ≤ ‖H z - G z‖ + ‖G z‖ := by
        have := norm_add_le (H z - G z) (G z)
        rwa [sub_add_cancel] at this
      have : ‖h x‖ ≤ ‖x‖ + ‖H z‖ := norm_sub_le _ _
      linarith
  obtain ⟨x, hxB, hfix⟩ := brouwer h hhc hhm
  have hz : H (push c ε (f x)) = 0 := by
    have : x - H (push c ε (f x)) = x := hfix
    simpa using this
  exact hH0 _ (hΦm (mem_image_of_mem f hxB)) hz

end Ulam.InvDom
