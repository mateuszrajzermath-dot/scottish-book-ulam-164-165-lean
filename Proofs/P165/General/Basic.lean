module

public import Spec.P165Statements

/-!
# Basic facts about the greedy constants (Problem 165)
-/

@[expose] public section

namespace Ulam.P165.General

open Metric Filter Set

variable {d : ℕ}

/-- The summand of `forwardLip`. -/
noncomputable def term (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i j : Fin n) : ℝ :=
  if i < j then ‖q i - q j‖ / ‖p i - p j‖ else 0

theorem forwardLip_eq (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    forwardLip p q n = ⨆ (i : Fin n) (j : Fin n), term p q n i j := rfl

theorem term_nonneg (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i j : Fin n) :
    0 ≤ term p q n i j := by
  unfold term; split_ifs <;> positivity

theorem forwardLip_nonneg (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 ≤ forwardLip p q n :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => term_nonneg _ _ _ _ _

theorem inverseLip_nonneg (p q : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 ≤ inverseLip p q n := forwardLip_nonneg _ _ _

theorem ratio_le_forwardLip (p q : ℕ → EuclideanSpace ℝ (Fin d)) {n i j : ℕ} (hij : i < j)
    (hj : j < n) : ‖q i - q j‖ / ‖p i - p j‖ ≤ forwardLip p q n := by
  rw [forwardLip_eq]
  have h1 : ‖q i - q j‖ / ‖p i - p j‖ = term p q n ⟨i, by omega⟩ ⟨j, hj⟩ := by
    simp [term, Fin.lt_def, hij]
  rw [h1]
  refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨i, by omega⟩ ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨j, hj⟩ le_rfl

theorem forwardLip_le {p q : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, i < j → j < n → ‖q i - q j‖ / ‖p i - p j‖ ≤ B) : forwardLip p q n ≤ B := by
  rw [forwardLip_eq]
  refine Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) hB) hB
  unfold term
  split_ifs with hij
  · exact h i j hij j.2
  · exact hB

theorem forwardLip_mono (p q : ℕ → EuclideanSpace ℝ (Fin d)) : Monotone (forwardLip p q) :=
  fun _ _ hmn => forwardLip_le (forwardLip_nonneg _ _ _)
    fun _ _ hij hj => ratio_le_forwardLip p q hij (by omega)

theorem forwardLip_congr {p p' q q' : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hp : ∀ i < n, p i = p' i) (hq : ∀ i < n, q i = q' i) :
    forwardLip p q n = forwardLip p' q' n := by
  simp only [forwardLip]
  refine iSup_congr fun i => iSup_congr fun j => ?_
  rw [hp i i.2, hp j j.2, hq i i.2, hq j j.2]

theorem objective_congr {p q q' : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hq : ∀ i < n, q i = q' i) : objective p q n = objective p q' n := by
  simp only [objective, inverseLip]
  rw [forwardLip_congr (fun _ _ => rfl) hq, forwardLip_congr hq (fun _ _ => rfl)]

theorem isGreedyChoice_congr {K : Set (EuclideanSpace ℝ (Fin d))}
    {p q q' : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hq : ∀ i ≤ n, q i = q' i) (h : IsGreedyChoice K p q n) : IsGreedyChoice K p q' n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hq n le_rfl ▸ h1, fun i hi => ?_, fun x hx hx' => ?_⟩
  · rw [← hq n le_rfl, ← hq i hi.le]; exact h2 i hi
  · have hx'' : ∀ i < n, x ≠ q i := fun i hi => by rw [hq i hi.le]; exact hx' i hi
    have e1 : objective p q (n + 1) = objective p q' (n + 1) :=
      objective_congr fun i hi => hq i (by omega)
    have e2 : objective p (Function.update q n x) (n + 1) =
        objective p (Function.update q' n x) (n + 1) := by
      refine objective_congr fun i hi => ?_
      rcases eq_or_ne i n with rfl | hne
      · simp
      · simp [Function.update_of_ne hne, hq i (by omega)]
    rw [← e1, ← e2]; exact h3 x hx hx''

end Ulam.P165.General

namespace Ulam.P165

open Ulam.P165.General

/-- The objective `L_n + L'_n` is monotone nondecreasing in `n`. -/
theorem objective_mono {d : ℕ} (p q : ℕ → EuclideanSpace ℝ (Fin d)) :
    Monotone (objective p q) :=
  fun _ _ h => add_le_add (forwardLip_mono p q h) (forwardLip_mono q p h)

/-- Images of a greedy sequence lie in `K`. -/
theorem greedy_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {p q : ℕ → EuclideanSpace ℝ (Fin d)} {N : ℕ} (hK : ∀ i < N, q i ∈ K)
    (hg : IsGreedySequence K p q N) : ∀ i, q i ∈ K := by
  intro i
  rcases lt_or_ge i N with h | h
  · exact hK i h
  · exact (hg i h).1

/-- A greedy sequence with distinct prescribed images is injective. -/
theorem greedy_injective {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {p q : ℕ → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hinj : ∀ i < N, ∀ j < N, q i = q j → i = j)
    (hg : IsGreedySequence K p q N) : Function.Injective q := by
  have key : ∀ i j, i < j → q i ≠ q j := by
    intro i j hij
    rcases lt_or_ge j N with h | h
    · exact fun e => absurd (hinj i (by omega) j h e) hij.ne
    · exact fun e => (hg j h).2.1 i hij e.symm
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (key i j h)
  · exact h
  · exact absurd e.symm (key j i h)

end Ulam.P165

end
