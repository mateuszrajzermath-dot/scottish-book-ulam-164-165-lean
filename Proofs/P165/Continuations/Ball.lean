module

public import Spec.P165Statements
public import Proofs.P165.Continuations.Enum

@[expose] public section

namespace Ulam.P165.Continuations
open Set Function Metric


theorem smul_e1_apply (d : ℕ) [NeZero d] (c : ℝ) (k : Fin d) :
    (c • e1 d) k = if k = 0 then c else 0 := by
  simp [e1, PiLp.single_apply]

theorem norm_smul_e1 (d : ℕ) [NeZero d] (c : ℝ) : ‖c • e1 d‖ = |c| := by
  simp [e1, norm_smul, PiLp.norm_single]

theorem rat_smul_e1 (d : ℕ) [NeZero d] (c : ℚ) : IsRationalPoint ((c : ℝ) • e1 d) := by
  intro k
  rw [smul_e1_apply]
  split_ifs
  · exact ⟨c, rfl⟩
  · exact ⟨0, by simp⟩

theorem ballP_facts (d : ℕ) [NeZero d] :
    (∀ i < 3, ballP d i ∈ ball d ∧ IsRationalPoint (ballP d i)) ∧
    (∀ i < 3, ∀ j < 3, ballP d i = ballP d j → i = j) := by
  constructor
  · intro i hi
    interval_cases i
    · refine ⟨?_, ?_⟩
      · simp only [ballP, ball, mem_closedBall, dist_zero_right, norm_smul_e1]; norm_num
      · simpa [ballP] using rat_smul_e1 d (-3/4)
    · refine ⟨?_, ?_⟩
      · simp only [ballP, ball, mem_closedBall, dist_zero_right, norm_smul_e1]; norm_num
      · simpa [ballP] using rat_smul_e1 d (-1/2)
    · refine ⟨?_, ?_⟩
      · simp only [ballP, ball, mem_closedBall, dist_zero_right, norm_smul_e1]; norm_num
      · simpa [ballP] using rat_smul_e1 d (3/4)
  · intro i hi j hj hij
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x 0) hij
    interval_cases i <;> interval_cases j <;> simp [ballP, e1] at this ⊢ <;> norm_num at this

theorem ballQ_facts (d : ℕ) [NeZero d] :
    (∀ i < 2, ballQ d i ∈ ball d) ∧ (∀ i < 2, ∀ j < 2, ballQ d i = ballQ d j → i = j) := by
  constructor
  · intro i hi
    interval_cases i
    · simp [ballQ, ball]
    · simp only [ballQ, ball, mem_closedBall, dist_zero_right, norm_smul_e1]; norm_num
  · intro i hi j hj hij
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x 0) hij
    interval_cases i <;> interval_cases j <;> simp [ballQ, e1] at this ⊢


theorem rat_dense (d : ℕ) : Dense {x : EuclideanSpace ℝ (Fin d) | IsRationalPoint x} := by
  have h1 : Dense (Set.pi univ fun _ : Fin d => range ((↑) : ℚ → ℝ)) :=
    dense_pi univ fun _ _ => Rat.denseRange_cast
  have h2 := (WithLp.toLp_surjective 2).denseRange.dense_image (PiLp.continuous_toLp 2 _) h1
  refine h2.mono ?_
  rintro _ ⟨y, hy, rfl⟩ k
  obtain ⟨r, hr⟩ := hy k (mem_univ _)
  exact ⟨r, hr.symm⟩

theorem rat_countable (d : ℕ) : {x : EuclideanSpace ℝ (Fin d) | IsRationalPoint x}.Countable := by
  refine (countable_range fun r : Fin d → ℚ => WithLp.toLp 2 (fun k => (r k : ℝ))).mono ?_
  intro x hx
  choose r hr using hx
  exact ⟨r, by ext k; simp [hr k]⟩

theorem ballS_dense (d : ℕ) [NeZero d] (F : Set (EuclideanSpace ℝ (Fin d))) (hF : F.Finite) :
    ball d ⊆ closure (({x | IsRationalPoint x} ∩ Metric.ball 0 1) \ F) := by
  have hD : Dense ({x : EuclideanSpace ℝ (Fin d) | IsRationalPoint x} \ F) :=
    (rat_dense d).sdiff_finite hF
  have h := hD.open_subset_closure_inter (t := Metric.ball 0 1) isOpen_ball
  rw [ball, ← closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero]
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ ({x | IsRationalPoint x} \ F) ⊆
      ({x | IsRationalPoint x} ∩ Metric.ball 0 1) \ F := by
    rintro x ⟨hx1, hx2, hx3⟩
    exact ⟨⟨hx2, hx1⟩, hx3⟩
  refine (closure_mono h).trans ?_
  rw [closure_closure]
  exact closure_mono hsub

end Ulam.P165.Continuations

namespace Ulam.P165
open Set Function Metric Ulam.P165.Continuations

public theorem ballContinuationExists_of (h : MinimizersExistStatement) :
    BallContinuationExistsStatement := by
  intro d _
  obtain ⟨hP, hPinj⟩ := ballP_facts d
  obtain ⟨hQ, hQinj⟩ := ballQ_facts d
  obtain ⟨p, hpK, hpR, hpinj, hpd, hp0⟩ :=
    exists_seq_prefix (ball d) ({x | IsRationalPoint x} ∩ Metric.ball 0 1) IsRationalPoint
      ((rat_countable d).mono inter_subset_left)
      (inter_subset_right.trans ball_subset_closedBall) (fun x hx => hx.1)
      (ballS_dense d)
      ⟨0, by simp [ball]⟩ 3 (ballP d) hP hPinj
  have hKinf : (ball d).Infinite :=
    (infinite_range_of_injective hpinj).mono (range_subset_iff.2 hpK)
  obtain ⟨q, hq0, hqg⟩ := h d (ball d) (isCompact_closedBall 0 1) hKinf p hpinj 2 (ballQ d) hQ hQinj
  exact ⟨p, q, hpK, hpR, hpinj, hpd, hp0, hq0, hqg⟩

end Ulam.P165

end
