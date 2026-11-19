import Mathlib.Order.Hom.Lattice
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Powerset

/-! Finite-range retractions fixing a finite family of subsets. -/

noncomputable section

namespace FBLOverLattice

/-- Select one representative of each membership pattern of a finite family.
Pullback along this selection fixes that family and has finite range. -/
theorem powerset_finite_retractions {α : Type*} (n : ℕ) (x : Fin n → Set α) :
    ∃ r : LatticeHom (Set α) (Set α),
      (Set.range r).Finite ∧ ∀ i, r (x i) = x i := by
  classical
  let pattern : α → Set (Fin n) := fun a => {i | a ∈ x i}
  let P := Set.range pattern
  let pick : P → α := fun p => Classical.choose p.property
  have hpick (p : P) : pattern (pick p) = p.val := Classical.choose_spec p.property
  let q : α → P := fun a => ⟨pattern a, ⟨a, rfl⟩⟩
  let r : LatticeHom (Set α) (Set α) :=
    { toFun := fun A => (pick ∘ q) ⁻¹' A
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl }
  refine ⟨r, ?_, ?_⟩
  · apply (Set.finite_range (fun B : Set P => q ⁻¹' B)).subset
    rintro A ⟨B, rfl⟩
    exact ⟨pick ⁻¹' B, rfl⟩
  · intro i
    ext a
    change pick (q a) ∈ x i ↔ a ∈ x i
    have h := Set.ext_iff.mp (hpick (q a)) i
    exact h

end FBLOverLattice
