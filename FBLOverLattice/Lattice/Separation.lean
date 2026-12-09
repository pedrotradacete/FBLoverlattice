import Mathlib.Order.PrimeSeparator
import Mathlib.Order.Hom.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Separation by bounded real lattice homomorphisms -/

noncomputable section
universe u
namespace FBLOverLattice

/-- Prime-ideal construction used in the proof of Lemma 5.1: the characteristic function of the
complement of a prime ideal preserves the lattice operations. -/
def primeIdealCharacter {L : Type u} [DistribLattice L]
    (I : Order.Ideal L) (hI : Order.Ideal.IsPrime I) : LatticeHom L ℝ where
  toFun x := by classical exact if x ∈ I then 0 else 1
  map_sup' := by
    classical
    intro x y
    simp only [Order.Ideal.sup_mem_iff]
    split_ifs <;> simp_all
  map_inf' := by
    classical
    intro x y
    have hmem : x ⊓ y ∈ I ↔ x ∈ I ∨ y ∈ I :=
      ⟨hI.mem_or_mem, fun h => h.elim (I.lower inf_le_left) (I.lower inf_le_right)⟩
    simp only [hmem]
    split_ifs <;> simp_all

/-- Lemma 3.1 (`lem:strong-separation`), in bundled lattice-homomorphism form: if `y` is not below
`x`, there is a homomorphism with values in `[0, 1]` taking value zero at `x` and one at `y`. -/
theorem exists_separating_latticeHom {L : Type u} [DistribLattice L]
    (x y : L) (h : ¬ y ≤ x) :
    ∃ φ : LatticeHom L ℝ, φ x = 0 ∧ φ y = 1 ∧ ∀ z, 0 ≤ φ z ∧ φ z ≤ 1 := by
  classical
  have hd : Disjoint (Order.PFilter.principal y : Set L)
      (Order.Ideal.principal x : Set L) := by
    exact Set.disjoint_left.mpr fun z hy hx => h (hy.trans hx)
  obtain ⟨I, hI, hx, hy⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  refine ⟨primeIdealCharacter I hI, ?_, ?_, ?_⟩
  · simpa [primeIdealCharacter] using hx (Order.Ideal.mem_principal_self (x := x))
  · simpa [primeIdealCharacter] using Set.disjoint_left.mp hy (show y ∈ Order.PFilter.principal y from le_rfl)
  · intro z
    dsimp [primeIdealCharacter]
    split_ifs <;> norm_num

end FBLOverLattice
