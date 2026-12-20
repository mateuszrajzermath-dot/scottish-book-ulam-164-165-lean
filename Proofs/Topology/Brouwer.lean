module

public import Proofs.Topology.NoRetraction
public import Proofs.Topology.Approx
public import Proofs.Topology.Retraction

/-!
# Brouwer fixed point theorem for the closed unit ball
-/

namespace Ulam.InvDom

open Set Metric

/-- **Brouwer fixed point theorem.** -/
public theorem brouwer {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hc : ContinuousOn h (closedBall 0 1)) (hm : MapsTo h (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, h x = x := by
  by_contra hne
  push Not at hne
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (hc.sub continuousOn_id).norm
  set m := ‖h x₀ - x₀‖ with hm_def
  have hmpos : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 (hne x₀ hx₀))
  set η := m / 3 with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨P, hP, hPh⟩ := exists_contDiff_approx (isCompact_closedBall 0 1) h hc hηpos
  set g := fun x => (1 + η)⁻¹ • P x with hg
  have hgC : ContDiff ℝ 1 g := hP.const_smul _
  have h1η : 0 < 1 + η := by linarith
  have hgB : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro x hx
    have hhx := mem_closedBall_zero_iff.1 (hm hx)
    have : ‖P x‖ ≤ 1 + η := by
      have := hPh x hx
      calc ‖P x‖ = ‖(P x - h x) + h x‖ := by rw [sub_add_cancel]
        _ ≤ ‖P x - h x‖ + ‖h x‖ := norm_add_le _ _
        _ ≤ 1 + η := by linarith
    rw [mem_closedBall_zero_iff, hg]
    simp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1η)]
    rw [inv_mul_le_iff₀ h1η]; linarith
  have hfix : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x ≠ x := by
    intro x hx hgx
    have hhx := mem_closedBall_zero_iff.1 (hm hx)
    have hPx := hPh x hx
    have e : g x - h x = (1 + η)⁻¹ • (P x - h x) + ((1 + η)⁻¹ - 1) • h x := by
      simp only [hg, smul_sub, sub_smul, one_smul]; abel
    have hb : ‖g x - h x‖ < 2 * η := by
      rw [e]
      have h2 : ‖((1 + η)⁻¹ - 1) • h x‖ ≤ η := by
        rw [norm_smul, Real.norm_eq_abs]
        have : |(1 + η)⁻¹ - 1| = η / (1 + η) := by
          rw [abs_of_nonpos]
          · field_simp; ring
          · rw [sub_nonpos]; exact inv_le_one_of_one_le₀ (by linarith)
        rw [this]
        calc η / (1 + η) * ‖h x‖ ≤ η / (1 + η) * 1 := by gcongr
          _ ≤ η := by rw [mul_one, div_le_iff₀ h1η]; nlinarith
      have h3 : ‖(1 + η)⁻¹ • (P x - h x)‖ < η := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1η), inv_mul_lt_iff₀ h1η]
        nlinarith [norm_nonneg (P x - h x)]
      calc _ ≤ _ := norm_add_le _ _
        _ < 2 * η := by linarith
    rw [hgx] at hb
    have := hmin hx
    simp only [mem_ofPred_eq, Pi.sub_apply, id] at this
    rw [norm_sub_rev] at hb
    linarith
  obtain ⟨r, U, hU, hBU, hr, hmaps, hid⟩ := exists_retraction_of_no_fixed g hgC hgB hfix
  exact no_C1_retraction r U hU hBU hr hmaps hid

end Ulam.InvDom
