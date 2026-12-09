import BanLat.Substructures.Ideal
import BanLat.Operators.Hom

/-! # Uniform norm bounds from strong order units -/

noncomputable section
universe u
namespace FBLOverLattice

/-- A separate type for the principal ideal carrying its gauge norm. -/
def PrincipalGauge {X : Type u} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [VectorLattice X] (e : X) : Type u :=
  ↥(OrderIdeal.principalSubmodule e)

/-- Uniform domination lemma used to justify the proof of Theorem 3.2: a strong order unit in a
Banach lattice dominates its entire norm unit ball with one constant, by automatic continuity
into its principal ideal. -/
theorem strongOrderUnit_norm_bound {X : Type u} [NormedAddCommGroup X]
    [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]
    (e : X) (he : StrongOrderUnit e) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X, |x| ≤ (C * ‖x‖) • e := by
  let : NormedAddCommGroup (PrincipalGauge e) :=
    OrderIdeal.principalNormedAddCommGroup e
  let : Lattice (PrincipalGauge e) := OrderIdeal.instLatticePrincipal e
  let : IsOrderedAddMonoid (PrincipalGauge e) := OrderIdeal.instIsOrderedAddMonoidPrincipal e
  let : NormedVectorLattice (PrincipalGauge e) :=
    OrderIdeal.principalNormedVectorLattice e
  have hmem : ∀ x : X, x ∈ OrderIdeal.principal e :=
    fun _ => (OrderIdeal.strongOrderUnit_iff_principal_eq_top.mp he).2 ▸ OrderIdeal.mem_top
  let T : VecLatHom X (PrincipalGauge e) :=
    { toFun := fun x => ⟨x, hmem x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl }
  let Tc : X →L[ℝ] (PrincipalGauge e) := T.toContinuousLinearMap
  refine ⟨‖Tc‖ + 1, by positivity, fun x => ?_⟩
  have hg : |x| ≤ ‖Tc x‖ • e := by
    change |x| ≤ OrderIdeal.gaugeNorm e x • e
    simpa only [abs_of_nonneg he.1] using OrderIdeal.abs_le_gaugeNorm_smul_abs e (hmem x)
  have hT : ‖Tc x‖ ≤ ‖Tc‖ * ‖x‖ := Tc.le_opNorm x
  exact hg.trans (smul_le_smul_of_nonneg_right
    (hT.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg x))) he.1)

end FBLOverLattice
