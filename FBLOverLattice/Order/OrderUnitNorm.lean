import BanLat.Substructures.Ideal
import BanLat.Operators.Hom

/-! # Uniform norm bounds from strong order units -/

noncomputable section
universe u
namespace FBLOverLattice

/-- A type for the principal ideal of all elements `x` in a vector lattice `X` such that
exists a constant `C` with `|x| ≤ C • e`. -/
def PrincipalGauge {X : Type u} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [VectorLattice X] (e : X) : Type u :=
  ↥(OrderIdeal.principalSubmodule e)

/-- If `e` is a strong order unit in a Banach lattice `X`, then there is `C>0` such that every
element `x` in `X` satisfies `|x| ≤ (C * ‖x‖) • e`. -/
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
