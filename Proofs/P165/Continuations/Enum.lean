module

public import Mathlib

@[expose] public section

namespace Ulam.P165.Continuations

open Set Function

/-- Prepend finitely many prescribed points to an enumeration of a countable set that stays
dense after removing finitely many points. -/
theorem exists_seq_prefix {E : Type*} [TopologicalSpace E] (K S : Set E) (P : E → Prop)
    (hS : S.Countable) (hSK : S ⊆ K) (hSP : ∀ x ∈ S, P x)
    (hdense : ∀ F : Set E, F.Finite → K ⊆ closure (S \ F)) (hK : K.Nonempty)
    (m : ℕ) (a : ℕ → E) (ha : ∀ i < m, a i ∈ K ∧ P (a i))
    (hinj : ∀ i < m, ∀ j < m, a i = a j → i = j) :
    ∃ p : ℕ → E, (∀ i, p i ∈ K) ∧ (∀ i, P (p i)) ∧ Injective p ∧ K ⊆ closure (range p) ∧
      ∀ i < m, p i = a i := by
  classical
  set F : Set E := a '' Iio m with hFdef
  have hF : F.Finite := (finite_Iio m).image a
  have hSinf : S.Infinite := by
    intro hfin
    obtain ⟨x, hx⟩ := hK
    have := hdense S hfin hx
    simp at this
  set S' := S \ F with hS'def
  have hS'inf : S'.Infinite := hSinf.sdiff hF
  have : Infinite S' := hS'inf.to_subtype
  have : Countable S' := (hS.mono sdiff_subset).to_subtype
  obtain ⟨_⟩ := nonempty_denumerable S'
  let e : ℕ ≃ S' := (Denumerable.eqv S').symm
  let p : ℕ → E := fun i => if i < m then a i else (e (i - m) : E)
  have hmem : ∀ i, (e i : E) ∈ S' := fun i => (e i).2
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [p]
    split_ifs with h
    · exact (ha i h).1
    · exact hSK (hmem _).1
  · intro i
    simp only [p]
    split_ifs with h
    · exact (ha i h).2
    · exact hSP _ (hmem _).1
  · intro i j hij
    simp only [p] at hij
    split_ifs at hij with hi hj hj
    · exact hinj i hi j hj hij
    · exact ((hmem (j - m)).2 (show (e (j - m) : E) ∈ F from ⟨i, hi, hij⟩)).elim
    · exact ((hmem (i - m)).2 (show (e (i - m) : E) ∈ F from ⟨j, hj, hij.symm⟩)).elim
    · have := e.injective (Subtype.ext hij)
      omega
  · refine (hdense F hF).trans (closure_mono ?_)
    intro x hx
    refine ⟨m + e.symm ⟨x, hx⟩, ?_⟩
    simp [p]
  · intro i hi
    simp [p, hi]

end Ulam.P165.Continuations

end
