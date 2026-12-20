module

public import Mathlib

/-!
# Polynomial dependence of `∫ det (1 + t • E)` on `t`

If `t ↦ ∫_K det (1 + t • E x) dx` is constant `= V` on an interval `[0, t₀)`, it equals `V` at
`t = 1` (it is a polynomial in `t` of degree `≤ n`; Lagrange interpolation at `n + 1` nodes).
-/

namespace Ulam.InvDom

open MeasureTheory Set Polynomial

private lemma exists_poly_det {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t : ℝ, p.eval t = (1 + t • A).det := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M := LinearMap.toMatrix b b (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C), ?_, ?_⟩
  · simpa using natDegree_det_X_add_C_le M (1 : Matrix (Fin n) (Fin n) ℝ)
  · intro t
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    have h1 : ((1 + t • A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1 + t • (A : _ →ₗ[ℝ] _) := by
      rfl
    rw [h1, map_add, map_smul, LinearMap.toMatrix_one]
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, M]
    split_ifs <;> simp [add_comm, mul_comm]

/-- Lagrange/polynomial argument. -/
public theorem integral_det_one_add_eq_of_small {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K)
    (E : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hE : ContinuousOn E K) (V t₀ : ℝ) (ht₀ : 0 < t₀)
    (h : ∀ t ∈ Ico 0 t₀, ∫ x in K, (1 + t • E x).det = V) :
    ∫ x in K, (1 + E x).det = V := by
  classical
  set s : Finset ℕ := Finset.range (n + 1) with hs
  let v : ℕ → ℝ := fun i => t₀ * i / (n + 1)
  have hvs : Set.InjOn v s := by
    intro i _ j _ hij
    simp only [v] at hij
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h2 := congrArg (fun y => y * (n + 1) / t₀) hij
    field_simp at h2
    exact_mod_cast h2
  have hv : ∀ i ∈ s, v i ∈ Ico 0 t₀ := by
    intro i hi
    have hi' : (i : ℝ) < n + 1 := by
      have := Finset.mem_range.mp hi; exact_mod_cast this
    have hn : (0 : ℝ) < n + 1 := by positivity
    constructor
    · positivity
    · simp only [v]
      rw [div_lt_iff₀ hn]
      nlinarith
  have hsn : s.Nonempty := ⟨0, by simp [hs]⟩
  let c : ℕ → ℝ := fun i => (Lagrange.basis s v i).eval 1
  have hc : ∑ i ∈ s, c i = 1 := by
    simp only [c, ← eval_finsetSum, Lagrange.sum_basis hvs hsn, eval_one]
  have key : ∀ x, (1 + E x).det = ∑ i ∈ s, (1 + v i • E x).det * c i := by
    intro x
    obtain ⟨p, hpdeg, hp⟩ := exists_poly_det (E x)
    have hdeg : p.degree < s.card := by
      rw [Finset.card_range]
      calc p.degree ≤ p.natDegree := degree_le_natDegree
        _ < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_of_le hpdeg
    have := congrArg (eval 1) (Lagrange.eq_interpolate hvs hdeg)
    rw [← one_smul ℝ (E x), ← hp 1, this]
    simp [Lagrange.interpolate_apply, eval_finsetSum, hp, c]
  have hint : ∀ t : ℝ, IntegrableOn (fun x => (1 + t • E x).det) K volume := by
    intro t
    refine ContinuousOn.integrableOn_compact hK ?_
    have h1 : ContinuousOn (fun x => (1 : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) + t • E x) K := continuousOn_const.add (hE.const_smul t)
    exact (ContinuousLinearMap.continuous_det (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n))).comp_continuousOn h1
  have hfun : (fun x => (1 + E x).det) = fun x => ∑ i ∈ s, (1 + v i • E x).det * c i :=
    funext key
  calc ∫ x in K, (1 + E x).det = ∫ x in K, ∑ i ∈ s, (1 + v i • E x).det * c i := by
        rw [hfun]
    _ = ∑ i ∈ s, ∫ x in K, (1 + v i • E x).det * c i :=
        integral_finsetSum _ (fun i _ => (hint (v i)).mul_const _)
    _ = ∑ i ∈ s, V * c i := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [integral_mul_const, h _ (hv i hi)]
    _ = V := by rw [← Finset.mul_sum, hc, mul_one]

end Ulam.InvDom
