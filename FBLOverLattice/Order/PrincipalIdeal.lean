import BanLat.AMSpace.Characters
import BanLat.Convergences.Uniform
import FBLOverLattice.Order.OrderUnitNorm

/-! # Completeness of principal ideals with their order-unit norm -/

noncomputable section

namespace FBLOverLattice

variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]

/-- The order-unit norm on a principal ideal of a Banach lattice is complete.
BanLat supplies completeness for strictly positive generators; the zero ideal is
trivial, and replacing any other generator by its modulus preserves the gauge norm. -/
theorem principalGauge_complete (e : X) :
    let : NormedAddCommGroup (PrincipalGauge e) := OrderIdeal.principalNormedAddCommGroup e
    CompleteSpace (PrincipalGauge e) := by
  let : NormedAddCommGroup (PrincipalGauge e) := OrderIdeal.principalNormedAddCommGroup e
  by_cases he : e = 0
  · have hz (x : PrincipalGauge e) : x.val = 0 := by
      obtain ⟨c, _, hc⟩ := x.property
      exact (abs_eq_zero_iff_zero x.val).mp (le_antisymm (by simpa [he] using hc) (abs_nonneg _))
    have : Subsingleton (PrincipalGauge e) := ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
    exact inferInstance
  · let : NormedAddCommGroup (PrincipalGauge |e|) := OrderIdeal.principalNormedAddCommGroup |e|
    have : CompleteSpace (PrincipalGauge |e|) :=
      (isUniformlyCompleteVectorLattice_of_banachLattice X).complete_principal |e|
        (lt_of_le_of_ne (abs_nonneg e) (fun h => he ((abs_eq_zero_iff_zero e).mp h.symm)))
    let E : PrincipalGauge e ≃ PrincipalGauge |e| :=
      Equiv.subtypeEquivRight (fun x => by simp only [OrderIdeal.principalSubmodule,
        OrderIdeal.principal, abs_abs])
    have hE : Isometry E := Isometry.of_dist_eq fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      change OrderIdeal.gaugeNorm |e| (x.val - y.val) = OrderIdeal.gaugeNorm e (x.val - y.val)
      simp only [OrderIdeal.gaugeNorm, abs_abs]
    exact (show PrincipalGauge e ≃ᵢ PrincipalGauge |e| from ⟨E, hE⟩).completeSpace

end FBLOverLattice
