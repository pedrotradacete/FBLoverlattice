import FBLOverLattice.PrincipalIdeal
import BanLat.Operators.Hom

/-! # Scalar detection of bounded lattice-generated vector lattices -/

noncomputable section

namespace FBLOverLattice

variable {L X : Type*} [Lattice L] [Nonempty L]
  [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]

/-- Every finite expression in a bounded lattice image has a bounded scalar
lattice evaluation detecting its norm, up to the universal factor two. -/
theorem lattice_expression_norm_detect (T : LatticeHom L X) (hT : ∀ z, ‖T z‖ ≤ 1)
    {n : ℕ} (x : Fin n → L) (t : LLexpr n) :
    ∃ φ : LatticeHom L ℝ, (∀ z, |φ z| ≤ 1) ∧
      ‖LLexpr.eval (fun i => T (x i)) t‖ ≤
        2 * |LLexpr.eval (fun i => φ (x i)) t| := by
  let : DistribLattice X := AddCommGroup.toDistribLattice X
  obtain ⟨a, ha⟩ := (Set.finite_range x).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range x).bddAbove
  let e : X := |T a| ⊔ |T b|
  have he : 0 ≤ e := (abs_nonneg (T a)).trans le_sup_left
  have hy (i : Fin n) : |T (x i)| ≤ e := by
    apply abs_le'.mpr
    exact ⟨((OrderHomClass.monotone T (hb ⟨i, rfl⟩)).trans (le_abs_self _)).trans le_sup_right,
      ((neg_le_neg (OrderHomClass.monotone T (ha ⟨i, rfl⟩))).trans (neg_le_abs _)).trans le_sup_left⟩
  have hn : ‖e‖ ≤ 2 := by
    have hea : |e| ≤ |(|T a| + |T b|)| := by
      rw [abs_of_nonneg he, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact sup_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
    calc
      ‖e‖ ≤ ‖|T a| + |T b|‖ := norm_le_norm_of_abs_le_abs hea
      _ ≤ ‖T a‖ + ‖T b‖ := by simpa only [norm_abs_eq_norm] using norm_add_le |T a| |T b|
      _ ≤ 2 := by linarith [hT a, hT b]
  by_cases he0 : e = 0
  · have hy0 (i : Fin n) : T (x i) = 0 := (abs_eq_zero_iff_zero _).mp
      (le_antisymm (by simpa only [he0] using hy i) (abs_nonneg _))
    let φ : LatticeHom L ℝ :=
      { toFun := fun _ => 0
        map_sup' := fun _ _ => (sup_idem _).symm
        map_inf' := fun _ _ => (inf_idem _).symm }
    refine ⟨φ, by intro z; simp [φ], ?_⟩
    have hzero : LLexpr.eval (fun i => T (x i)) t = 0 := by
      induction t <;> simp_all [LLexpr.eval]
    simp [hzero]
  let : NormedAddCommGroup (PrincipalGauge e) := OrderIdeal.principalNormedAddCommGroup e
  let : Lattice (PrincipalGauge e) := OrderIdeal.instLatticePrincipal e
  let : IsOrderedAddMonoid (PrincipalGauge e) := OrderIdeal.instIsOrderedAddMonoidPrincipal e
  let : AMSpaceWithUnit (PrincipalGauge e) :=
    OrderIdeal.principalAMSpaceWithUnit he (principalGauge_complete e)
  let unit : PrincipalGauge e := ⟨e, OrderIdeal.self_mem_principal e⟩
  let : Nontrivial (PrincipalGauge e) := ⟨⟨unit, 0, by
    intro h
    apply he0
    exact congrArg (fun z : PrincipalGauge e => z.1) h⟩⟩
  let y : Fin n → PrincipalGauge e := fun i =>
    ⟨T (x i), OrderIdeal.mem_principal.mpr
      ⟨1, zero_le_one, by simpa only [one_smul, abs_of_nonneg he] using hy i⟩⟩
  let inclusion : VecLatHom (PrincipalGauge e) X :=
    { toFun := fun z => z.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl }
  let g : PrincipalGauge e := LLexpr.eval y t
  have hg : inclusion g = LLexpr.eval (fun i => T (x i)) t := LLexpr.map_eval inclusion y t
  obtain ⟨χ, hχ⟩ := AMSpaceWithUnit.LatticeCharacter.exists_abs_apply_eq_norm
    (X := PrincipalGauge e) g
  have hclip (z : L) : |(T z ⊓ e) ⊔ -e| ≤ e := by
    apply abs_le'.mpr
    exact ⟨sup_le inf_le_right ((neg_nonpos.mpr he).trans he),
      neg_le_of_neg_le (show -e ≤ (T z ⊓ e) ⊔ -e from le_sup_right)⟩
  let clip : LatticeHom L (PrincipalGauge e) :=
    { toFun := fun z => ⟨(T z ⊓ e) ⊔ -e, OrderIdeal.mem_principal.mpr
        ⟨1, zero_le_one, by simpa only [one_smul, abs_of_nonneg he] using hclip z⟩⟩
      map_sup' := by
        intro z w
        apply Subtype.ext
        change (T (z ⊔ w) ⊓ e) ⊔ -e = ((T z ⊓ e) ⊔ -e) ⊔ ((T w ⊓ e) ⊔ -e)
        rw [map_sup, inf_sup_right]
        simp only [sup_sup_sup_comm, sup_idem]
      map_inf' := by
        intro z w
        apply Subtype.ext
        change (T (z ⊓ w) ⊓ e) ⊔ -e = ((T z ⊓ e) ⊔ -e) ⊓ ((T w ⊓ e) ⊔ -e)
        rw [map_inf, ← sup_inf_right]
        congr 1
        simpa only [inf_idem] using (inf_inf_inf_comm (T z) e (T w) e).symm }
  let φ : LatticeHom L ℝ := χ.toVecLatHom.toLatticeHom.comp clip
  have hclip_le (z : L) : ‖clip z‖ ≤ 1 := by
    change OrderIdeal.gaugeNorm e ((T z ⊓ e) ⊔ -e) ≤ 1
    exact OrderIdeal.gaugeNorm_le_of_abs_le e zero_le_one
      (by simpa only [one_smul, abs_of_nonneg he] using hclip z)
  have hφ (z : L) : |φ z| ≤ 1 := (χ.abs_apply_le_norm (clip z)).trans (hclip_le z)
  have hclipx (i : Fin n) : clip (x i) = y i := by
    apply Subtype.ext
    change (T (x i) ⊓ e) ⊔ -e = T (x i)
    rw [inf_eq_left.mpr (abs_le'.mp (hy i)).1]
    exact sup_eq_left.mpr (neg_le_of_neg_le (abs_le'.mp (hy i)).2)
  have heval : LLexpr.eval (fun i => φ (x i)) t = χ g := by
    change LLexpr.eval (fun i => φ (x i)) t = χ.toVecLatHom (LLexpr.eval y t)
    rw [LLexpr.map_eval χ.toVecLatHom y t]
    congr 1
    funext i
    change χ (clip (x i)) = χ (y i)
    rw [hclipx]
  refine ⟨φ, hφ, ?_⟩
  rw [heval, hχ, ← hg]
  have hgle : |inclusion g| ≤ ‖g‖ • e := by
    change |g.1| ≤ OrderIdeal.gaugeNorm e g.1 • e
    simpa only [abs_of_nonneg he] using OrderIdeal.abs_le_gaugeNorm_smul_abs e g.2
  have hgabs : |inclusion g| ≤ |‖g‖ • e| := by
    rw [abs_of_nonneg (smul_nonneg (norm_nonneg g) he)]
    exact hgle
  calc
    ‖inclusion g‖ ≤ ‖‖g‖ • e‖ := norm_le_norm_of_abs_le_abs hgabs
    _ = ‖g‖ * ‖e‖ := by rw [norm_smul, norm_norm]
    _ ≤ 2 * ‖g‖ := by nlinarith [norm_nonneg g]

end FBLOverLattice
