/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SemistableGenusRank
public import SimplyBranched.Conductors.DDMM.SpecialFibreCohomology
public import SimplyBranched.Conductors.DDMM.WeilPairingOrthogonality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleDerivedSectionsRestriction

/-!
# Monodromy Trace Decomposition and `P_L`-Triviality (`semistable_specialization_and_PL_trace`)

Combines:
- Part 1 (`SemistableGenusRank.lean`): freeness, finiteness, and the semistable rank formula
  `finrank H¹(H_{K̄}, ℤ/ℓⁿ) = 2 (|E| - |V| + 1) + ∑_v finrank H¹(C_v, ℤ/ℓⁿ)`.
- Part 2 (`ZModPowLinearAlgebra.lean` & `WeilPairingOrthogonality.lean`): the cup-product Weil
  pairing `geomBaseChangeWeilPairing`, wild-inertia invariance, `p`-power order on `H¹(H_{K̄})`,
  orthogonal complement duality `V ⧸ W ≃ₗ Dual W₀`, trace duality, and `P_L`-triviality.
- Sibling modules (`SpecialFibreCohomology.lean` & `CospecializationInjection.lean`):
  the normalization exact sequence `0 → graphH1 → H¹(X₀) → ⊕_v H¹(C_v) → 0`, the degree-2
  pullback isomorphism `H²(X₀) ≃ ∏_v H²(C_v)`, all-degree Proper Base Change, and the
  wild-inertia equivariant cospecialization injection `cospecMap` compatible with `cospecExtMap`
  and cup products.

## Main Results
- `etaleHqPullback_eq_etaleConstantPullbackAddHom`: bridges `etaleHqPullback` (from
  `SpecialFibreNormalization.lean`) to `etaleConstantPullbackAddHom` (from
  `CospecializationInjection.lean`) in every degree `q`.
- `geomBaseChangeWeilPairing_cospec_graphH1_eq_zero`: `W_n ⊥ W_{0,n}` under the Weil pairing,
  proved via `cospecExtMap_comp` and `specialFibreH2EquivComponents`.
- `specialFibre_etaleH1_free_finite_finrank`: `H¹(X₀, ℤ/ℓⁿ)` is finite free of rank
  `(|E| - |V| + 1) + ∑_v finrank H¹(C_v, ℤ/ℓⁿ)`.
- `semistable_specialization_and_PL_trace`: all five conjuncts of the semistable specialization,
  `P_L`-triviality, and monodromy trace decomposition theorem.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open Stacks.EtaleCohomology

universe u

/-! ## Section 1: Compatibility of `etaleHqPullback` and `etaleConstantPullbackAddHom` -/

section PullbackBridge

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the constant-sheaf pullback isomorphism with respect to
`smallEtalePullbackAbIsoInverseImage f : smallEtalePullbackAb f ≅ etaleAbelianInverseImage f`. -/
lemma smallEtalePullbackAbConstantIso_inv_comp_iso {X Y : Scheme.{u}} (f : Y ⟶ X)
    (A : AddCommGrpCat.{u + 1}) :
    (smallEtalePullbackAbConstantIso f).inv.app A ≫
        (smallEtalePullbackAbIsoInverseImage f).hom.app (etaleConstObj X A) =
      (etaleAbelianInverseImageConstantIso.{u, 0} f).inv.app A := by
  have _ : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => inferInstance⟩
  let T_X : X.Etale := Scheme.Etale.mk (𝟙 X)
  let T_Y : Y.Etale := Scheme.Etale.mk (𝟙 Y)
  let hTX := etaleSiteTerminalIsTerminal X
  let hGT' := hTX.isTerminalObj (smallEtaleBaseChange f)
  let adjX := smallEtaleConstantAdj X
  let adjY := smallEtaleConstantAdj Y
  let adjX' := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hTX
  let adjGT' := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1} hGT'
  let adj1 := etaleAbelianInverseImageDirectImageAdj.{u, 0} f
  let adj2 := adjX'.comp adj1
  let θ : smallEtalePullbackAb f ≅ etaleAbelianInverseImage.{u, 0} f :=
    smallEtalePullbackAbIsoInverseImage f
  let F := etaleConstObj X A
  apply (adjY.homEquiv A _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hconj : conjugateEquiv (adjX.comp (smallEtaleAdjunctionAb f)) adjY
      (smallEtalePullbackAbConstantIso f).inv = (smallEtalePushforwardAbΓIso f).hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  have hu_conj :
      (adjX.comp (smallEtaleAdjunctionAb f)).unit.app A ≫
          (smallEtalePushforwardAbΓIso f).hom.app ((smallEtalePullbackAb f).obj F) =
        adjY.unit.app A ≫ ((smallEtalePullbackAbConstantIso f).inv.app A).hom.app (op T_Y) := by
    have h := unit_conjugateEquiv (adjX.comp (smallEtaleAdjunctionAb f)) adjY
      (smallEtalePullbackAbConstantIso f).inv A
    rw [hconj] at h
    exact h
  have hnatΓ :
      ((smallEtalePushforwardAb f).map (θ.hom.app F)).hom.app (op T_X) ≫
          (smallEtalePushforwardAbΓIso f).hom.app ((etaleAbelianInverseImage.{u, 0} f).obj F) =
        (smallEtalePushforwardAbΓIso f).hom.app ((smallEtalePullbackAb f).obj F) ≫
          (θ.hom.app F).hom.app (op T_Y) :=
    (smallEtalePushforwardAbΓIso f).hom.naturality (θ.hom.app F)
  have hu_uniq := Adjunction.unit_leftAdjointUniq_hom_app (smallEtaleAdjunctionAb f) adj1 F
  have hpush_app : ((smallEtaleAdjunctionAb f).unit.app F).hom.app (op T_X) ≫
      ((smallEtalePushforwardAb f).map (θ.hom.app F)).hom.app (op T_X) =
      (adj1.unit.app F).hom.app (op T_X) :=
    congrArg (fun m => m.hom.app (op T_X)) hu_uniq
  have hconst_gt : adjGT'.unit.app A ≫
      ((etaleAbelianInverseImageConstantIso.{u, 0} f).inv.app A).hom.app
        (op ((smallEtaleBaseChange f).obj (etaleSiteTerminal X))) = adj2.unit.app A := by
    have hconst := homEquiv_leftAdjointUniq_inv_app adj2 adjGT' A
    rw [← etaleAbelianInverseImageConstantIso_eq.{u, 0} f] at hconst
    exact (Adjunction.homEquiv_unit adjGT' A _ _).symm.trans hconst
  have hunit_rel : adjGT'.unit.app A ≫ (etaleConstObj Y A).obj.map (hGT'.from T_Y).op =
      adjY.unit.app A :=
    (congrArg (· ≫ (etaleConstObj Y A).obj.map (hGT'.from T_Y).op)
      (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq Y.smallEtaleTopology
        AddCommGrpCat.{u + 1} hGT' A)).trans
      ((Stacks.ConstantSheaf.constantSheafSection_restrict Y.smallEtaleTopology
          AddCommGrpCat.{u + 1} A (hGT'.from T_Y)).trans
        (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq Y.smallEtaleTopology
          AddCommGrpCat.{u + 1} (MorphismProperty.Over.mkIdTerminal _ _) A).symm)
  have hadjX_unit : adjX.unit.app A = adjX'.unit.app A :=
    (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq X.smallEtaleTopology
      AddCommGrpCat.{u + 1} (MorphismProperty.Over.mkIdTerminal _ _) A).trans
      (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq X.smallEtaleTopology
        AddCommGrpCat.{u + 1} hTX A).symm
  have hfrom_eq : hGT'.from T_Y = (smallEtaleBaseChangeFinalIsTerminal f).from T_Y :=
    hGT'.hom_ext _ _
  have hnat_inv := ((etaleAbelianInverseImageConstantIso.{u, 0} f).inv.app A).hom.naturality
    (hGT'.from T_Y).op
  have hlhs : adjY.unit.app A ≫
      ((smallEtalePullbackAbConstantIso f).inv.app A ≫ θ.hom.app F).hom.app (op T_Y) =
      adj2.unit.app A ≫
        (smallEtalePushforwardAbΓIso f).hom.app ((etaleAbelianInverseImage.{u, 0} f).obj F) := by
    change adjY.unit.app A ≫
      ((smallEtalePullbackAbConstantIso f).inv.app A).hom.app (op T_Y) ≫
      (θ.hom.app F).hom.app (op T_Y) = _
    rw [← Category.assoc, ← hu_conj, Category.assoc, ← hnatΓ, ← Category.assoc,
      Adjunction.comp_unit_app, Category.assoc]
    change adjX.unit.app A ≫
      (((smallEtaleAdjunctionAb f).unit.app F).hom.app (op T_X) ≫
        ((smallEtalePushforwardAb f).map (θ.hom.app F)).hom.app (op T_X)) ≫
      (smallEtalePushforwardAbΓIso f).hom.app ((etaleAbelianInverseImage.{u, 0} f).obj F) = _
    rw [hpush_app, hadjX_unit, ← Category.assoc]
    exact congrArg (· ≫ (smallEtalePushforwardAbΓIso f).hom.app
      ((etaleAbelianInverseImage.{u, 0} f).obj F)) (Adjunction.comp_unit_app adjX' adj1 A).symm
  have hrhs : adjY.unit.app A ≫
      ((etaleAbelianInverseImageConstantIso.{u, 0} f).inv.app A).hom.app (op T_Y) =
      adj2.unit.app A ≫
        (smallEtalePushforwardAbΓIso f).hom.app ((etaleAbelianInverseImage.{u, 0} f).obj F) :=
    (congrArg (· ≫ ((etaleAbelianInverseImageConstantIso.{u, 0} f).inv.app A).hom.app (op T_Y))
      hunit_rel.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (adjGT'.unit.app A ≫ ·) hnat_inv).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ ((etaleAbelianInverseImage.{u, 0} f).obj F).obj.map (hGT'.from T_Y).op)
                hconst_gt).trans
              ((congrArg (fun m => adj2.unit.app A ≫
                  ((etaleAbelianInverseImage.{u, 0} f).obj F).obj.map m.op) hfrom_eq).trans
                (congrArg (adj2.unit.app A ≫ ·)
                  (smallEtalePushforwardAbΓIso_hom_app f
                    ((etaleAbelianInverseImage.{u, 0} f).obj F)).symm))))))
  exact hlhs.trans hrhs.symm

set_option backward.isDefEq.respectTransparency false in
lemma smallEtalePullbackAbConstantIso_iso_comp_hom {X Y : Scheme.{u}} (f : Y ⟶ X)
    (A : AddCommGrpCat.{u + 1}) :
    (smallEtalePullbackAbIsoInverseImage f).hom.app (etaleConstObj X A) ≫
        (etaleAbelianInverseImageConstantIso.{u, 0} f).hom.app A =
      (smallEtalePullbackAbConstantIso f).hom.app A := by
  let θ := smallEtalePullbackAbIsoInverseImage f
  have h1 : (smallEtalePullbackAbConstantIso f).hom.app A ≫
      (smallEtalePullbackAbConstantIso f).inv.app A ≫ θ.hom.app (etaleConstObj X A) ≫
      (etaleAbelianInverseImageConstantIso.{u, 0} f).hom.app A =
      (smallEtalePullbackAbConstantIso f).hom.app A :=
    (congrArg ((smallEtalePullbackAbConstantIso f).hom.app A ≫ ·)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (etaleAbelianInverseImageConstantIso.{u, 0} f).hom.app A)
          (smallEtalePullbackAbConstantIso_inv_comp_iso f A)).trans
          (Iso.inv_hom_id_app (etaleAbelianInverseImageConstantIso.{u, 0} f) A)))).trans
      (Category.comp_id _)
  have h2 : (smallEtalePullbackAbConstantIso f).hom.app A ≫
      (smallEtalePullbackAbConstantIso f).inv.app A ≫ θ.hom.app (etaleConstObj X A) ≫
      (etaleAbelianInverseImageConstantIso.{u, 0} f).hom.app A =
      θ.hom.app (etaleConstObj X A) ≫ (etaleAbelianInverseImageConstantIso.{u, 0} f).hom.app A :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ θ.hom.app (etaleConstObj X A) ≫
          (etaleAbelianInverseImageConstantIso.{u, 0} f).hom.app A)
        (Iso.hom_inv_id_app (smallEtalePullbackAbConstantIso f) A)).trans
        (Category.id_comp _))
  exact h2.symm.trans h1

private lemma ext_pullback_bridge_abstract {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [HasExt 𝒞]
    {Z₀ Λ₀ A₁ B₁ A₂ B₂ : 𝒞} {q : ℕ}
    (iZ₁ : Z₀ ⟶ A₁) (hΛ₁ : B₁ ⟶ Λ₀) (iZ₂ : Z₀ ⟶ A₂) (hΛ₂ : B₂ ⟶ Λ₀)
    (θZ : A₁ ⟶ A₂) (θΛ : B₁ ⟶ B₂)
    (x₁ : Abelian.Ext A₁ B₁ q) (x₂ : Abelian.Ext A₂ B₂ q)
    (hZ : iZ₁ ≫ θZ = iZ₂) (hΛ : θΛ ≫ hΛ₂ = hΛ₁)
    (hnat : (Abelian.Ext.mk₀ θZ).comp x₂ (zero_add q) = x₁.comp (Abelian.Ext.mk₀ θΛ) (add_zero q)) :
    (Abelian.Ext.mk₀ iZ₁).comp (x₁.comp (Abelian.Ext.mk₀ hΛ₁) (add_zero q)) (zero_add q) =
    ((Abelian.Ext.mk₀ iZ₂).comp x₂ (zero_add q)).comp (Abelian.Ext.mk₀ hΛ₂) (add_zero q) :=
  calc (Abelian.Ext.mk₀ iZ₁).comp (x₁.comp (Abelian.Ext.mk₀ hΛ₁) (add_zero q)) (zero_add q)
      = (Abelian.Ext.mk₀ iZ₁).comp
          (x₁.comp ((Abelian.Ext.mk₀ θΛ).comp (Abelian.Ext.mk₀ hΛ₂) (add_zero 0)) (add_zero q))
          (zero_add q) := by rw [← hΛ, Abelian.Ext.mk₀_comp_mk₀]
    _ = (Abelian.Ext.mk₀ iZ₁).comp
          ((x₁.comp (Abelian.Ext.mk₀ θΛ) (add_zero q)).comp (Abelian.Ext.mk₀ hΛ₂) (add_zero q))
          (zero_add q) :=
          congrArg ((Abelian.Ext.mk₀ iZ₁).comp · (zero_add q))
            (Abelian.Ext.comp_assoc_of_third_deg_zero x₁ (Abelian.Ext.mk₀ θΛ) (Abelian.Ext.mk₀ hΛ₂)
              (add_zero q)).symm
    _ = (Abelian.Ext.mk₀ iZ₁).comp
          (((Abelian.Ext.mk₀ θZ).comp x₂ (zero_add q)).comp (Abelian.Ext.mk₀ hΛ₂) (add_zero q))
          (zero_add q) := by rw [← hnat]
    _ = (Abelian.Ext.mk₀ iZ₁).comp
          ((Abelian.Ext.mk₀ θZ).comp (x₂.comp (Abelian.Ext.mk₀ hΛ₂) (add_zero q)) (zero_add q))
          (zero_add q) :=
          congrArg ((Abelian.Ext.mk₀ iZ₁).comp · (zero_add q))
            (Abelian.Ext.comp_assoc_of_third_deg_zero (Abelian.Ext.mk₀ θZ) x₂ (Abelian.Ext.mk₀ hΛ₂)
              (zero_add q))
    _ = ((Abelian.Ext.mk₀ iZ₁).comp (Abelian.Ext.mk₀ θZ) (add_zero 0)).comp
          (x₂.comp (Abelian.Ext.mk₀ hΛ₂) (add_zero q)) (zero_add q) :=
          (Abelian.Ext.comp_assoc_of_second_deg_zero (Abelian.Ext.mk₀ iZ₁) (Abelian.Ext.mk₀ θZ)
            (x₂.comp (Abelian.Ext.mk₀ hΛ₂) (add_zero q)) (zero_add q)).symm
    _ = (Abelian.Ext.mk₀ iZ₂).comp
          (x₂.comp (Abelian.Ext.mk₀ hΛ₂) (add_zero q)) (zero_add q) := by
          rw [Abelian.Ext.mk₀_comp_mk₀, hZ]
    _ = ((Abelian.Ext.mk₀ iZ₂).comp x₂ (zero_add q)).comp (Abelian.Ext.mk₀ hΛ₂) (add_zero q) :=
          (Abelian.Ext.comp_assoc_of_third_deg_zero (Abelian.Ext.mk₀ iZ₂) x₂ (Abelian.Ext.mk₀ hΛ₂)
            (zero_add q)).symm

set_option backward.isDefEq.respectTransparency false in
/-- `etaleHqPullback f Λ q` (via `smallEtalePullbackAb`) agrees with
`etaleConstantPullbackAddHom f Λ q` (via `etaleAbelianInverseImage`) for every morphism of
schemes `f : Y ⟶ X` and every degree `q : ℕ`. -/
theorem etaleHqPullback_eq_etaleConstantPullbackAddHom {X Y : Scheme.{u}} (f : Y ⟶ X)
    (Λ : Type) [CommRing Λ] (q : ℕ) (x : Sheaf.H.{u + 1} (etaleConstSheaf X Λ) q) :
    etaleHqPullback f Λ q x = etaleConstantPullbackAddHom f Λ q x := by
  let θ : smallEtalePullbackAb f ≅ etaleAbelianInverseImage.{u, 0} f :=
    smallEtalePullbackAbIsoInverseImage f
  let A_Z := AddCommGrpCat.of (ULift.{u + 1, 0} ℤ)
  let A_Λ := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let C_Z := etaleConstObj X A_Z
  let C_Λ := etaleConstObj X A_Λ
  have _ : EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    CategoryTheory.IsGrothendieckAbelian.enoughInjectives
  let x' : Abelian.Ext.{u + 1} C_Z C_Λ q := x
  have hnat := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor θ.hom C_Z q x'
  exact ext_pullback_bridge_abstract
    ((smallEtalePullbackAbConstantIso f).inv.app A_Z)
    ((smallEtalePullbackAbConstantIso f).hom.app A_Λ)
    ((etaleAbelianInverseImageConstantIso.{u, 0} f).inv.app A_Z)
    ((etaleAbelianInverseImageConstantIso.{u, 0} f).hom.app A_Λ)
    (θ.hom.app C_Z) (θ.hom.app C_Λ)
    (x'.mapExactFunctor (smallEtalePullbackAb f))
    (x'.mapExactFunctor (etaleAbelianInverseImage.{u, 0} f))
    (smallEtalePullbackAbConstantIso_inv_comp_iso f A_Z)
    (smallEtalePullbackAbConstantIso_iso_comp_hom f A_Λ)
    hnat

end PullbackBridge

/-! ## Section 2: Orthogonality `W_n ⊥ W_{0,n}` via Degree-2 Proper Base Change and `H²(X₀) ≃ ∏_v H²(C_v)` -/

section WeilOrthogonality

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- **Cup-product orthogonality (`W_n ∪ W_{0,n} = 0`)**: for any `a₀ ∈ H¹(X₀, ℤ/ℓⁿ)` and
`b₀ ∈ range(graphH1ToSpecialFibre M (ZMod (ℓ ^ n)))`, the Weil pairing of `cospecMap M ℓ n a₀`
and `cospecMap M ℓ n b₀` vanishes. -/
theorem geomBaseChangeWeilPairing_cospec_graphH1_eq_zero (M : SemistableModel p L H)
    {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ)
    (a₀ : etaleH1 M.specialFibre (ZMod (ℓ ^ n)))
    (g : graphH1 M (ZMod (ℓ ^ n))) :
    geomBaseChangeWeilPairing p ℓ H n
      (cospecMap M ℓ n a₀)
      (cospecMap M ℓ n (graphH1ToSpecialFibre M (ZMod (ℓ ^ n)) g)) = 0 := by
  let Λ := ZMod (ℓ ^ n)
  let b₀ : etaleH1 M.specialFibre Λ := graphH1ToSpecialFibre M Λ g
  let eX := etaleModuleExtAddEquiv (geomBaseChange H) Λ 1
  let eX₀ := etaleModuleExtAddEquiv M.specialFibre Λ 1
  let a₀Ext := eX₀.symm a₀
  let b₀Ext := eX₀.symm b₀
  apply geomBaseChangeWeilPairing_eq_zero_of_ext_comp_eq_zero p ℓ H n
  have ha : eX.symm (cospecMap M ℓ n a₀) = cospecExtMap M ℓ n 1 a₀Ext :=
    eX.injective
      ((eX.apply_symm_apply (cospecMap M ℓ n a₀)).trans
        ((congrArg (cospecMap M ℓ n) (eX₀.apply_symm_apply a₀).symm).trans
          (cospecMap_eq_ext M ℓ n a₀Ext).symm))
  have hb : eX.symm (cospecMap M ℓ n b₀) = cospecExtMap M ℓ n 1 b₀Ext :=
    eX.injective
      ((eX.apply_symm_apply (cospecMap M ℓ n b₀)).trans
        ((congrArg (cospecMap M ℓ n) (eX₀.apply_symm_apply b₀).symm).trans
          (cospecMap_eq_ext M ℓ n b₀Ext).symm))
  have hcomp_cospec :
      (eX.symm (cospecMap M ℓ n b₀)).comp (eX.symm (cospecMap M ℓ n a₀)) (rfl : 1 + 1 = 2) =
        cospecExtMap M ℓ n 2 (b₀Ext.comp a₀Ext (rfl : 1 + 1 = 2)) :=
    ((congrArg (fun z => z.comp (eX.symm (cospecMap M ℓ n a₀)) (rfl : 1 + 1 = 2)) hb).trans
      (congrArg (fun z => (cospecExtMap M ℓ n 1 b₀Ext).comp z (rfl : 1 + 1 = 2)) ha)).trans
      (cospecExtMap_comp M ℓ n (rfl : 1 + 1 = 2) b₀Ext a₀Ext).symm
  suffices hcup0 : b₀Ext.comp a₀Ext (rfl : 1 + 1 = 2) = 0 by
    exact hcomp_cospec.trans ((congrArg (cospecExtMap M ℓ n 2) hcup0).trans (map_zero _))
  apply (etaleModuleExtAddEquiv M.specialFibre Λ 2).injective
  rw [map_zero]
  apply (specialFibreH2EquivComponents M Λ).injective
  rw [map_zero]
  funext v
  have hb_v : constantExtRestriction Λ (M.norm.ν_v v) 1 b₀Ext = 0 := by
    apply (etaleModuleExtAddEquiv (M.graph.C v).toScheme Λ 1).injective
    have hker : b₀ ∈ LinearMap.ker (specialFibreH1ToComponents M Λ) := by
      rw [← range_graphH1ToSpecialFibre_eq_ker]
      exact ⟨g, rfl⟩
    have hv : etaleHqPullback (M.norm.ν_v v) Λ 1 b₀ = 0 := congrFun (LinearMap.mem_ker.mp hker) v
    exact (etaleModuleExtAddEquiv_constantExtRestriction (M.norm.ν_v v) Λ 1 b₀Ext).trans
      (((etaleHqPullback_eq_etaleConstantPullbackAddHom (M.norm.ν_v v) Λ 1 (eX₀ b₀Ext)).symm.trans
        ((congrArg (etaleHqPullback (M.norm.ν_v v) Λ 1) (eX₀.apply_symm_apply b₀)).trans hv)).trans
        (map_zero _).symm)
  exact (etaleHqPullback_eq_etaleConstantPullbackAddHom (M.norm.ν_v v) Λ 2 _).trans
    ((etaleModuleExtAddEquiv_constantExtRestriction (M.norm.ν_v v) Λ 2
      (b₀Ext.comp a₀Ext (rfl : 1 + 1 = 2))).symm.trans
      ((congrArg (etaleModuleExtAddEquiv (M.graph.C v).toScheme Λ 2)
        ((constantExtRestriction_comp Λ (M.norm.ν_v v) b₀Ext a₀Ext (rfl : 1 + 1 = 2)).trans
          ((congrArg (fun z => z.comp (constantExtRestriction Λ (M.norm.ν_v v) 1 a₀Ext)
              (rfl : 1 + 1 = 2)) hb_v).trans
            (Abelian.Ext.zero_comp _ 1 _ 2 (rfl : 1 + 1 = 2))))).trans (map_zero _)))

end WeilOrthogonality

/-! ## Section 3: Freeness and Rank of `etaleH1 M.specialFibre (ZMod (ℓ ^ n))` -/

section SpecialFibreRank

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- Splitting equivalence `etaleH1 M.specialFibre Λ ≃ₗ[Λ] graphH1 M Λ × ∀ v, etaleH1 (C v) Λ`
from the normalization short exact sequence whenever every component `etaleH1 (C v) Λ` is
finite free over `Λ`. -/
def specialFibreH1SplitEquiv (M : SemistableModel p L H) {ℓ : ℕ} [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) (n : ℕ) (hn : 1 ≤ n) :
    let Λ := ZMod (ℓ ^ n)
    etaleH1 M.specialFibre Λ ≃ₗ[Λ]
      (graphH1 M Λ × (∀ v : M.graph.V, etaleH1 (M.graph.C v).toScheme Λ)) := by
  classical
  intro Λ
  have _ : Nontrivial Λ := nontrivial_zmod_pow_of_prime ℓ n hn
  have hℓk : IsUnit (ℓ : residueAlgCl L) := isUnit_ell_residueAlgCl p ℓ hpℓ L
  have _ : ∀ v : M.graph.V, Module.Free Λ (etaleH1 (M.graph.C v).toScheme Λ) := fun v =>
    (etaleH1_smoothCurve_free_finite_finrank (M.graph.C v) ℓ n hℓk hn).1
  have _ : ∀ v : M.graph.V, Module.Finite Λ (etaleH1 (M.graph.C v).toScheme Λ) := fun v =>
    (etaleH1_smoothCurve_free_finite_finrank (M.graph.C v) ℓ n hℓk hn).2.1
  let bC := Pi.basis (fun v : M.graph.V =>
    Module.Free.chooseBasis Λ (etaleH1 (M.graph.C v).toScheme Λ))
  let i := graphH1ToSpecialFibre M Λ
  let q := specialFibreH1ToComponents M Λ
  have hq_surj : Function.Surjective q := specialFibreH1ToComponents_surjective M Λ
  let s : (∀ v : M.graph.V, etaleH1 (M.graph.C v).toScheme Λ) →ₗ[Λ] etaleH1 M.specialFibre Λ :=
    bC.constr Λ (fun idx => (hq_surj (bC idx)).choose)
  have hqs : ∀ y, q (s y) = y := by
    intro y
    have hcomp : q.comp s = LinearMap.id := by
      apply bC.ext; intro idx
      simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
      exact (hq_surj (bC idx)).choose_spec
    exact congrFun (congrArg DFunLike.coe hcomp) y
  let e_inv : (graphH1 M Λ × (∀ v : M.graph.V, etaleH1 (M.graph.C v).toScheme Λ)) →ₗ[Λ]
      etaleH1 M.specialFibre Λ :=
    { toFun := fun x => i x.1 + s x.2
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] }
  have hqi : ∀ g, q (i g) = 0 := fun g => by
    have hmem : i g ∈ LinearMap.ker q :=
      (range_graphH1ToSpecialFibre_eq_ker M Λ) ▸ LinearMap.mem_range_self i g
    exact hmem
  have he_bij : Function.Bijective e_inv := by
    constructor
    · intro x y hxy
      have hq_eq := congrArg q hxy
      simp only [e_inv, LinearMap.coe_mk, AddHom.coe_mk, map_add, hqi, zero_add, hqs] at hq_eq
      have hi_eq : i x.1 = i y.1 := by
        have h1 : i x.1 + s x.2 = i y.1 + s y.2 := hxy
        rw [hq_eq] at h1
        exact add_right_cancel h1
      exact Prod.ext (graphH1ToSpecialFibre_injective M Λ hi_eq) hq_eq
    · intro m
      have hker : m - s (q m) ∈ LinearMap.ker q := by
        rw [LinearMap.mem_ker, map_sub, hqs, sub_self]
      rw [← range_graphH1ToSpecialFibre_eq_ker M Λ] at hker
      obtain ⟨g, hg⟩ := hker
      exact ⟨(g, q m), by change i g + s (q m) = m; rw [hg, sub_add_cancel]⟩
  exact (LinearEquiv.ofBijective e_inv he_bij).symm

/-- `etaleH1 M.specialFibre (ZMod (ℓ ^ n))` is finite free over `ZMod (ℓ ^ n)` of rank
`finrank (graphH1 M Λ) + ∑ v, finrank (etaleH1 (C v) Λ)`. -/
theorem specialFibre_etaleH1_free_finite_finrank (M : SemistableModel p L H) {ℓ : ℕ}
    [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) (n : ℕ) (hn : 1 ≤ n) :
    let Λ := ZMod (ℓ ^ n)
    Module.Free Λ (etaleH1 M.specialFibre Λ) ∧
    Module.Finite Λ (etaleH1 M.specialFibre Λ) ∧
    Module.finrank Λ (etaleH1 M.specialFibre Λ) =
      Module.finrank Λ (graphH1 M Λ) +
        ∑ v : M.graph.V, Module.finrank Λ (etaleH1 (M.graph.C v).toScheme Λ) := by
  intro Λ
  have _ : Nontrivial Λ := nontrivial_zmod_pow_of_prime ℓ n hn
  have hℓk : IsUnit (ℓ : residueAlgCl L) := isUnit_ell_residueAlgCl p ℓ hpℓ L
  have _ : ∀ v : M.graph.V, Module.Free Λ (etaleH1 (M.graph.C v).toScheme Λ) := fun v =>
    (etaleH1_smoothCurve_free_finite_finrank (M.graph.C v) ℓ n hℓk hn).1
  have _ : ∀ v : M.graph.V, Module.Finite Λ (etaleH1 (M.graph.C v).toScheme Λ) := fun v =>
    (etaleH1_smoothCurve_free_finite_finrank (M.graph.C v) ℓ n hℓk hn).2.1
  let e := specialFibreH1SplitEquiv M hpℓ n hn
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype]

end SpecialFibreRank

/-! ## Section 4: Main Theorem (`semistable_specialization_and_PL_trace`) -/

section MainTheorem

/-- Fixed-point cardinality is invariant under group inversion for a `MulAction`. -/
lemma natCard_fixed_inv {G α : Type*} [Group G] (act : MulAction G α) (g : G) :
    Nat.card {a : α // act.smul g⁻¹ a = a} = Nat.card {a : α // act.smul g a = a} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  constructor
  · intro h
    calc act.smul g a = act.smul g (act.smul g⁻¹ a) := by rw [h]
      _ = act.smul (g * g⁻¹) a := (act.mul_smul g g⁻¹ a).symm
      _ = act.smul 1 a := by rw [mul_inv_cancel]
      _ = a := act.one_smul a
  · intro h
    calc act.smul g⁻¹ a = act.smul g⁻¹ (act.smul g a) := by rw [h]
      _ = act.smul (g⁻¹ * g) a := (act.mul_smul g⁻¹ g a).symm
      _ = act.smul 1 a := by rw [inv_mul_cancel]
      _ = a := act.one_smul a

/-- Trace of `specialAut σ_I` on `H¹(X₀)` equals graph trace plus `componentsH1Aut` trace. -/
theorem trace_specialAut_eq_graph_add_components (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) (n : ℕ) (hn : 1 ≤ n)
    (σ_w : wildInertiaSubgroup p K L) :
    let Λ := ZMod (ℓ ^ n)
    let σ_I : inertiaSubgroup p K L := wildToInertia σ_w
    LinearMap.trace Λ (etaleH1 M.specialFibre Λ)
        (etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I)) =
      LinearMap.trace Λ (graphH1 M Λ) (graphH1Aut M Λ σ_I) +
      LinearMap.trace Λ (∀ v : M.graph.V, etaleH1 (M.graph.C v).toScheme Λ)
        (componentsH1Aut M Λ σ_I) := by
  intro Λ σ_I
  classical
  have _ : Nontrivial Λ := nontrivial_zmod_pow_of_prime ℓ n hn
  have hℓk : IsUnit (ℓ : residueAlgCl L) := isUnit_ell_residueAlgCl p ℓ hpℓ L
  have _ : ∀ v : M.graph.V, Module.Free Λ (etaleH1 (M.graph.C v).toScheme Λ) := fun v =>
    (etaleH1_smoothCurve_free_finite_finrank (M.graph.C v) ℓ n hℓk hn).1
  have _ : ∀ v : M.graph.V, Module.Finite Λ (etaleH1 (M.graph.C v).toScheme Λ) := fun v =>
    (etaleH1_smoothCurve_free_finite_finrank (M.graph.C v) ℓ n hℓk hn).2.1
  let bG := Module.Free.chooseBasis Λ (graphH1 M Λ)
  let bC := Pi.basis (fun v : M.graph.V =>
    Module.Free.chooseBasis Λ (etaleH1 (M.graph.C v).toScheme Λ))
  let sC : (∀ v : M.graph.V, etaleH1 (M.graph.C v).toScheme Λ) →ₗ[Λ]
      etaleH1 M.specialFibre Λ :=
    bC.constr Λ (fun idx => (specialFibreH1ToComponents_surjective M Λ (bC idx)).choose)
  have hqsC : ∀ y, specialFibreH1ToComponents M Λ (sC y) = y := by
    intro y
    have hcomp : (specialFibreH1ToComponents M Λ).comp sC = LinearMap.id := by
      apply bC.ext; intro idx
      simp only [LinearMap.comp_apply, LinearMap.id_apply, sC, Module.Basis.constr_basis]
      exact (specialFibreH1ToComponents_surjective M Λ (bC idx)).choose_spec
    exact congrFun (congrArg DFunLike.coe hcomp) y
  exact trace_add_of_split_shortExact bG bC
    (graphH1ToSpecialFibre M Λ) (specialFibreH1ToComponents M Λ) sC
    (graphH1ToSpecialFibre_injective M Λ) hqsC (range_graphH1ToSpecialFibre_eq_ker M Λ)
    (graphH1Aut M Λ σ_I) (etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I))
    (componentsH1Aut M Λ σ_I)
    (fun g => graphH1ToSpecialFibre_equivariant M Λ σ_w g)
    (fun x => (specialFibreH1ToComponents_equivariant M Λ σ_I x).symm)

/-- Trace of `componentsH1Aut` splits as the sum over fixed vertices `v ∈ V^{σ_I}`. -/
theorem trace_componentsH1Aut (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) (n : ℕ) (hn : 1 ≤ n)
    (σ_I : inertiaSubgroup p K L) :
    let Λ := ZMod (ℓ ^ n)
    LinearMap.trace Λ (∀ v : M.graph.V, etaleH1 (M.graph.C v).toScheme Λ)
        (componentsH1Aut M Λ σ_I) =
      ∑ v : { v : M.graph.V // M.graph.actionV.smul σ_I v = v },
        LinearMap.trace Λ (etaleH1 (M.graph.C v.1).toScheme Λ)
          (etaleH1AutOfIso (M.graph.C v.1).toScheme Λ (M.graph.compAut σ_I v.1 v.2)) := by
  intro Λ
  have _ : Nontrivial Λ := nontrivial_zmod_pow_of_prime ℓ n hn
  have hℓk : IsUnit (ℓ : residueAlgCl L) := isUnit_ell_residueAlgCl p ℓ hpℓ L
  have _ : ∀ v : M.graph.V, Module.Free Λ (etaleH1 (M.graph.C v).toScheme Λ) := fun v =>
    (etaleH1_smoothCurve_free_finite_finrank (M.graph.C v) ℓ n hℓk hn).1
  have _ : ∀ v : M.graph.V, Module.Finite Λ (etaleH1 (M.graph.C v).toScheme Λ) := fun v =>
    (etaleH1_smoothCurve_free_finite_finrank (M.graph.C v) ℓ n hℓk hn).2.1
  exact trace_pi_of_support_perm (M.graph.actionV.smul σ_I) (componentsH1Aut M Λ σ_I)
    (fun v hv => etaleH1AutOfIso (M.graph.C v).toScheme Λ (M.graph.compAut σ_I v hv))
    (fun v x hne => by
      dsimp only [componentsH1Aut, piPermLinearMap]
      rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Pi.single_eq_of_ne hne, map_zero])
    (fun v hv x => by
      rw [componentsH1Aut_fixed_apply M Λ σ_I v hv (Pi.single v x), Pi.single_eq_same])

/-- Trace of `specialAut σ_I` on `H¹(X₀, ℤ/ℓⁿ)` splits as graph trace plus fixed-component traces. -/
theorem trace_specialAut_specialFibre (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) (n : ℕ) (hn : 1 ≤ n)
    (σ_w : wildInertiaSubgroup p K L) :
    let Λ := ZMod (ℓ ^ n)
    let σ_I : inertiaSubgroup p K L := wildToInertia σ_w
    LinearMap.trace Λ (etaleH1 M.specialFibre Λ)
        (etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I)) =
      ((Nat.card { e : M.graph.E // M.graph.actionE.smul σ_I e = e } : ℤ) -
        (Nat.card { v : M.graph.V // M.graph.actionV.smul σ_I v = v } : ℤ) + 1 : Λ) +
      ∑ v : { v : M.graph.V // M.graph.actionV.smul σ_I v = v },
        LinearMap.trace Λ (etaleH1 (M.graph.C v.1).toScheme Λ)
          (etaleH1AutOfIso (M.graph.C v.1).toScheme Λ (M.graph.compAut σ_I v.1 v.2)) :=
  (trace_specialAut_eq_graph_add_components p ℓ hpℓ L H M n hn σ_w).trans
    (congrArg₂ (· + ·) (trace_graphH1Aut M (ZMod (ℓ ^ n)) (wildToInertia σ_w))
      (trace_componentsH1Aut p ℓ hpℓ L H M n hn (wildToInertia σ_w)))

/-- Rank additivity `finrank H¹(H_{K̄}, ℤ/ℓⁿ) = finrank W + finrank W₀` for a semistable model. -/
theorem semistable_cospec_rank_add (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) (n : ℕ) (hn : 1 ≤ n) :
    let Λ := ZMod (ℓ ^ n)
    let V := etaleH1 (geomBaseChange H) Λ
    let W : Submodule Λ V := LinearMap.range (cospecMap M ℓ n)
    let W₀ : Submodule Λ V := LinearMap.range ((cospecMap M ℓ n).comp (graphH1ToSpecialFibre M Λ))
    Module.finrank Λ V = Module.finrank Λ W + Module.finrank Λ W₀ := by
  intro Λ V W W₀
  have _ : Nontrivial Λ := nontrivial_zmod_pow_of_prime ℓ n hn
  obtain ⟨_, _, hV_rank⟩ := semistable_etaleH1_free_finite_rank p ℓ hpℓ L H M n hn
  obtain ⟨_, _, hX₀_rank⟩ := specialFibre_etaleH1_free_finite_finrank M hpℓ n hn
  let eW : etaleH1 M.specialFibre Λ ≃ₗ[Λ] W :=
    LinearEquiv.ofInjective (cospecMap M ℓ n) (cospecMap_injective M hpℓ n)
  let eW₀ : graphH1 M Λ ≃ₗ[Λ] W₀ :=
    LinearEquiv.ofInjective ((cospecMap M ℓ n).comp (graphH1ToSpecialFibre M Λ))
      ((cospecMap_injective M hpℓ n).comp (graphH1ToSpecialFibre_injective M Λ))
  have h1 : (Module.finrank Λ V : ℤ) = (Module.finrank Λ W : ℤ) + (Module.finrank Λ W₀ : ℤ) := by
    rw [← eW.finrank_eq, ← eW₀.finrank_eq, hX₀_rank, hV_rank]
    have hg := finrank_graphH1_int M Λ
    push_cast
    linarith
  exact Int.ofNat.inj (by simpa [Nat.cast_add] using h1)

/-- Conjunct 4 (`P_L`-triviality): every `τ ∈ P_K` restricting trivially to `L` acts as `id` on
`H¹_ét(H_{K̄}, ℤ/ℓⁿ)`. -/
theorem semistable_PL_trivial (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) (n : ℕ) (hn : 1 ≤ n)
    (τ : Field.absoluteGaloisGroup K) (hτ : τ ∈ absWildInertia p K)
    (hres : absGalRestrictNormed L τ = 1) :
    etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H τ) = LinearMap.id := by
  let Λ := ZMod (ℓ ^ n)
  let V := etaleH1 (geomBaseChange H) Λ
  have _ : Nontrivial Λ := nontrivial_zmod_pow_of_prime ℓ n hn
  have hV_all := semistable_etaleH1_free_finite_rank p ℓ hpℓ L H M n hn
  have _ : Module.Free Λ V := hV_all.1
  have _ : Module.Finite Λ V := hV_all.2.1
  have hX₀_all := specialFibre_etaleH1_free_finite_finrank M hpℓ n hn
  have _ : Module.Free Λ (etaleH1 M.specialFibre Λ) := hX₀_all.1
  have _ : Module.Finite Λ (etaleH1 M.specialFibre Λ) := hX₀_all.2.1
  let W : Submodule Λ V := LinearMap.range (cospecMap M ℓ n)
  let W₀ : Submodule Λ V := LinearMap.range ((cospecMap M ℓ n).comp (graphH1ToSpecialFibre M Λ))
  let eW : etaleH1 M.specialFibre Λ ≃ₗ[Λ] W :=
    LinearEquiv.ofInjective (cospecMap M ℓ n) (cospecMap_injective M hpℓ n)
  let eW₀ : graphH1 M Λ ≃ₗ[Λ] W₀ :=
    LinearEquiv.ofInjective ((cospecMap M ℓ n).comp (graphH1ToSpecialFibre M Λ))
      ((cospecMap_injective M hpℓ n).comp (graphH1ToSpecialFibre_injective M Λ))
  have _ : Module.Free Λ W := Module.Free.of_equiv eW
  have _ : Module.Finite Λ W := Module.Finite.equiv eW
  have _ : Module.Free Λ W₀ := Module.Free.of_equiv eW₀
  have _ : Module.Finite Λ W₀ := Module.Finite.equiv eW₀
  have hW₀_le_W : W₀ ≤ W := by
    rintro _ ⟨g, rfl⟩
    exact ⟨graphH1ToSpecialFibre M Λ g, rfl⟩
  have hrank_add := semistable_cospec_rank_add p ℓ hpℓ L H M n hn
  let e := geomBaseChangeWeilPairing p ℓ H n
  have he_nondeg := geomBaseChangeWeilPairing_left_nondegenerate p ℓ H n
  have horth : ∀ w ∈ W, ∀ w₀ ∈ W₀, e w w₀ = 0 := by
    rintro _ ⟨a₀, rfl⟩ _ ⟨g, rfl⟩
    rw [LinearMap.comp_apply]
    exact geomBaseChangeWeilPairing_cospec_graphH1_eq_zero M n a₀ g
  let T : V ≃ₗ[Λ] V := baseGalIsoEtaleH1Equiv H Λ τ
  have he_inv : ∀ x y : V, e (T x) (T y) = e x y :=
    geomBaseChangeWeilPairing_wild_invariant p ℓ hpℓ H n τ hτ
  have hT_W : ∀ w ∈ W, T w = w := by
    rintro _ ⟨a₀, rfl⟩
    exact cospecMap_eq_id_of_restrict_eq_one M ℓ n τ hτ hres a₀
  have hT_Q : ∀ v : V, T v - v ∈ W :=
    sub_mem_of_bilin_of_id_on_sub hn e he_nondeg W W₀ hW₀_le_W horth hrank_add T he_inv hT_W
  have hpow := exists_pow_p_etaleH1AutOfIso_eq_id p ℓ hpℓ H n τ hτ
  exact linearEquiv_eq_id_of_id_on_sub_and_quot_of_pow_p_eq_id hpℓ W T hT_W hT_Q hpow.choose_spec

/-- Trace of `σ₀^*` on `H¹(H_{K̄})` splits as `Tr(specialAut σ_I | H¹(X₀))` plus the graph trace. -/
theorem semistable_monodromy_trace_eq_special_add_graph (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) (n : ℕ) (hn : 1 ≤ n)
    (σ₀ : Field.absoluteGaloisGroup K) (hσ_abs : σ₀ ∈ absWildInertia p K)
    (hσ : absGalRestrictNormed L σ₀ ∈ wildInertiaSubgroup p K L) :
    let σ_I : inertiaSubgroup p K L :=
      wildToInertia ⟨(absGalRestrictNormed L σ₀)⁻¹, Subgroup.inv_mem _ hσ⟩
    LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)))
        (etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ₀)) =
      LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 M.specialFibre (ZMod (ℓ ^ n)))
        (etaleH1AutOfIso M.specialFibre (ZMod (ℓ ^ n)) (M.action.specialAut σ_I)) +
      ((Nat.card { e : M.graph.E // M.graph.actionE.smul σ_I e = e } : ℤ) -
        (Nat.card { v : M.graph.V // M.graph.actionV.smul σ_I v = v } : ℤ) + 1 : ZMod (ℓ ^ n)) := by
  intro σ_I
  let Λ := ZMod (ℓ ^ n)
  let V := etaleH1 (geomBaseChange H) Λ
  have _ : Nontrivial Λ := nontrivial_zmod_pow_of_prime ℓ n hn
  have hV_all := semistable_etaleH1_free_finite_rank p ℓ hpℓ L H M n hn
  have _ : Module.Free Λ V := hV_all.1
  have _ : Module.Finite Λ V := hV_all.2.1
  have hX₀_all := specialFibre_etaleH1_free_finite_finrank M hpℓ n hn
  have _ : Module.Free Λ (etaleH1 M.specialFibre Λ) := hX₀_all.1
  have _ : Module.Finite Λ (etaleH1 M.specialFibre Λ) := hX₀_all.2.1
  let ιW_map : etaleH1 M.specialFibre Λ →ₗ[Λ] V := cospecMap M ℓ n
  have hιW_inj : Function.Injective ιW_map := cospecMap_injective M hpℓ n
  let W : Submodule Λ V := LinearMap.range ιW_map
  let eW : etaleH1 M.specialFibre Λ ≃ₗ[Λ] W := LinearEquiv.ofInjective ιW_map hιW_inj
  let ι₀_map : graphH1 M Λ →ₗ[Λ] V := ιW_map.comp (graphH1ToSpecialFibre M Λ)
  have hι₀_inj : Function.Injective ι₀_map :=
    hιW_inj.comp (graphH1ToSpecialFibre_injective M Λ)
  let W₀ : Submodule Λ V := LinearMap.range ι₀_map
  let eW₀ : graphH1 M Λ ≃ₗ[Λ] W₀ := LinearEquiv.ofInjective ι₀_map hι₀_inj
  have _ : Module.Free Λ W := Module.Free.of_equiv eW
  have _ : Module.Finite Λ W := Module.Finite.equiv eW
  have _ : Module.Free Λ W₀ := Module.Free.of_equiv eW₀
  have _ : Module.Finite Λ W₀ := Module.Finite.equiv eW₀
  have hrank_add : Module.finrank Λ V = Module.finrank Λ W + Module.finrank Λ W₀ :=
    semistable_cospec_rank_add p ℓ hpℓ L H M n hn
  let e := geomBaseChangeWeilPairing p ℓ H n
  have he_nondeg : ∀ v : V, (∀ y : V, e v y = 0) → v = 0 :=
    geomBaseChangeWeilPairing_left_nondegenerate p ℓ H n
  have horth : ∀ w ∈ W, ∀ w₀ ∈ W₀, e w w₀ = 0 := by
    rintro _ ⟨a₀, rfl⟩ _ ⟨g, rfl⟩
    dsimp only [ι₀_map, ιW_map]
    rw [LinearMap.comp_apply]
    exact geomBaseChangeWeilPairing_cospec_graphH1_eq_zero M n a₀ g
  let Φ_quot : (V ⧸ W) ≃ₗ[Λ] Module.Dual Λ W₀ :=
    bilinQuotientEquivDual hn e he_nondeg W W₀ horth hrank_add
  have _ : Module.Free Λ (V ⧸ W) := by
    classical
    exact Module.Free.of_equiv
      ((Module.Free.chooseBasis Λ W₀).dualBasis.equivFun.symm.trans Φ_quot.symm)
  have _ : Module.Finite Λ (V ⧸ W) := by
    classical
    exact Module.Finite.equiv
      ((Module.Free.chooseBasis Λ W₀).dualBasis.equivFun.symm.trans Φ_quot.symm)
  let σ_w : wildInertiaSubgroup p K L := ⟨(absGalRestrictNormed L σ₀)⁻¹, Subgroup.inv_mem _ hσ⟩
  let T : V ≃ₗ[Λ] V := baseGalIsoEtaleH1Equiv H Λ σ₀
  have he_inv : ∀ x y : V, e (T x) (T y) = e x y :=
    geomBaseChangeWeilPairing_wild_invariant p ℓ hpℓ H n σ₀ hσ_abs
  have hcospec_eq := cospecMap_equivariant M ℓ n σ₀ hσ_abs
  dsimp only at hcospec_eq
  have hW_stab : ∀ w ∈ W, T w ∈ W := by
    rintro _ ⟨a₀, rfl⟩
    exact ⟨etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I) a₀, hcospec_eq a₀⟩
  have hW₀_stab : ∀ w₀ ∈ W₀, T w₀ ∈ W₀ := by
    rintro _ ⟨g, rfl⟩
    refine ⟨graphH1Aut M Λ σ_I g, ?_⟩
    change cospecMap M ℓ n (graphH1ToSpecialFibre M Λ (graphH1Aut M Λ σ_I g)) =
      T (cospecMap M ℓ n (graphH1ToSpecialFibre M Λ g))
    have hgr := graphH1ToSpecialFibre_equivariant M Λ σ_w g
    dsimp only at hgr
    rw [← hgr]
    exact hcospec_eq (graphH1ToSpecialFibre M Λ g)
  have htr_split := trace_eq_add_quotient_of_free_quotient W T.toLinearMap hW_stab
  dsimp only at htr_split
  have htr_quot_dual := trace_quotient_eq_trace_dual_inv hn e he_nondeg W W₀ horth hrank_add
    T he_inv hW_stab hW₀_stab
  dsimp only at htr_quot_dual
  have hσ₀_inv_abs : σ₀⁻¹ ∈ absWildInertia p K := Subgroup.inv_mem _ hσ_abs
  let σ_w_inv : wildInertiaSubgroup p K L := ⟨absGalRestrictNormed L σ₀, hσ⟩
  have hσ_I_inv_eq : wildToInertia σ_w_inv = σ_I⁻¹ := by
    apply Subtype.ext
    change absGalRestrictNormed L σ₀ = ((absGalRestrictNormed L σ₀)⁻¹)⁻¹
    rw [inv_inv]
  have hW₀_inv_eq : ∀ g : graphH1 M Λ,
      cospecMap M ℓ n (graphH1ToSpecialFibre M Λ (graphH1Aut M Λ σ_I⁻¹ g)) =
        etaleH1AutOfIso (geomBaseChange H) Λ (baseGalIso H σ₀⁻¹)
          (cospecMap M ℓ n (graphH1ToSpecialFibre M Λ g)) := by
    intro g
    have hcos_inv := cospecMap_equivariant M ℓ n σ₀⁻¹ hσ₀_inv_abs
    dsimp only at hcos_inv
    have hres_inv : (absGalRestrictNormed L σ₀⁻¹)⁻¹ = absGalRestrictNormed L σ₀ := by
      rw [map_inv, inv_inv]
    have hσ_eq : wildToInertia (⟨(absGalRestrictNormed L σ₀⁻¹)⁻¹, by
        rw [hres_inv]; exact hσ⟩ : wildInertiaSubgroup p K L) = σ_I⁻¹ := by
      rw [← hσ_I_inv_eq]
      exact congrArg wildToInertia (Subtype.ext hres_inv)
    have hgr_inv := graphH1ToSpecialFibre_equivariant M Λ σ_w_inv g
    dsimp only at hgr_inv
    rw [← hσ_I_inv_eq, ← hgr_inv, hσ_I_inv_eq, ← hσ_eq]
    exact hcos_inv (graphH1ToSpecialFibre M Λ g)
  have hT₀_inv_conj : eW₀.conj (graphH1Aut M Λ σ_I⁻¹) =
      LinearMap.restrict T.symm.toLinearMap (by
        rintro _ ⟨g, rfl⟩
        exact ⟨graphH1Aut M Λ σ_I⁻¹ g, hW₀_inv_eq g⟩) := by
    apply LinearMap.ext
    rintro ⟨_, ⟨g, rfl⟩⟩
    apply Subtype.ext
    have hsymm : eW₀.symm ⟨ι₀_map g, ⟨g, rfl⟩⟩ = g :=
      eW₀.injective (eW₀.apply_symm_apply _)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm]
    exact hW₀_inv_eq g
  have htr_W₀_inv : LinearMap.trace Λ (V ⧸ W)
      (Submodule.mapQ W W T.toLinearMap (fun w hw => hW_stab w hw)) =
      ((Nat.card { e : M.graph.E // M.graph.actionE.smul σ_I e = e } : ℤ) -
        (Nat.card { v : M.graph.V // M.graph.actionV.smul σ_I v = v } : ℤ) + 1 : Λ) := by
    rw [htr_quot_dual, ← hT₀_inv_conj, LinearMap.trace_conj', trace_graphH1Aut M Λ σ_I⁻¹,
      natCard_fixed_inv M.graph.actionE σ_I, natCard_fixed_inv M.graph.actionV σ_I]
  have hTW_conj : eW.conj (etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I)) =
      LinearMap.restrict T.toLinearMap hW_stab := by
    apply LinearMap.ext
    rintro ⟨_, ⟨a₀, rfl⟩⟩
    apply Subtype.ext
    have hsymm : eW.symm ⟨ιW_map a₀, ⟨a₀, rfl⟩⟩ = a₀ :=
      eW.injective (eW.apply_symm_apply _)
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm]
    exact hcospec_eq a₀
  have htr_W : LinearMap.trace Λ W (LinearMap.restrict T.toLinearMap hW_stab) =
      LinearMap.trace Λ (etaleH1 M.specialFibre Λ)
        (etaleH1AutOfIso M.specialFibre Λ (M.action.specialAut σ_I)) := by
    rw [← hTW_conj, LinearMap.trace_conj']
  exact htr_split.trans (congrArg₂ (· + ·) htr_W htr_W₀_inv)

/-- Conjunct 5 (monodromy trace decomposition for `σ₀ ∈ P_K`). -/
theorem semistable_monodromy_trace_decomp (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) (n : ℕ) (hn : 1 ≤ n)
    (σ₀ : Field.absoluteGaloisGroup K) (hσ_abs : σ₀ ∈ absWildInertia p K)
    (hσ : absGalRestrictNormed L σ₀ ∈ wildInertiaSubgroup p K L) :
    let σ_I : inertiaSubgroup p K L :=
      wildToInertia ⟨(absGalRestrictNormed L σ₀)⁻¹, Subgroup.inv_mem _ hσ⟩
    LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)))
        (etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ₀)) =
      (2 * ((Nat.card { e : M.graph.E // M.graph.actionE.smul σ_I e = e } : ℤ) -
        (Nat.card { v : M.graph.V // M.graph.actionV.smul σ_I v = v } : ℤ) + 1) : ZMod (ℓ ^ n)) +
      ∑ v : { v : M.graph.V // M.graph.actionV.smul σ_I v = v },
        LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v.1).toScheme (ZMod (ℓ ^ n)))
          (etaleH1AutOfIso (M.graph.C v.1).toScheme (ZMod (ℓ ^ n))
            (M.graph.compAut σ_I v.1 v.2)) := by
  intro σ_I
  let σ_w : wildInertiaSubgroup p K L := ⟨(absGalRestrictNormed L σ₀)⁻¹, Subgroup.inv_mem _ hσ⟩
  refine (semistable_monodromy_trace_eq_special_add_graph p ℓ hpℓ L H M n hn σ₀ hσ_abs hσ).trans ?_
  refine (congrArg (· + _) (trace_specialAut_specialFibre p ℓ hpℓ L H M n hn σ_w)).trans ?_
  push_cast
  ring

/-- **Semistable Specialization, `P_L`-Triviality, and Monodromy Trace Decomposition**:
for a smooth proper geometrically connected curve `H` over a finite extension `K / ℚ_[p]`,
a prime `ℓ ≠ p`, a finite Galois extension `L / K` carrying a semistable model `M` of `H`, and
any `n ≥ 1`:
1. `H¹_ét(H_{K̄}, ℤ/ℓⁿ)` is free over `ℤ/ℓⁿ`.
2. `H¹_ét(H_{K̄}, ℤ/ℓⁿ)` is finite over `ℤ/ℓⁿ`.
3. `finrank H¹_ét(H_{K̄}, ℤ/ℓⁿ) = 2 (|E| - |V| + 1) + ∑_v finrank H¹_ét(C_v, ℤ/ℓⁿ)`.
4. Every `τ ∈ P_K` restricting trivially to `L` acts as the identity on `H¹_ét(H_{K̄}, ℤ/ℓⁿ)`.
5. For every `σ₀ ∈ P_K` restricting to `σ ∈ G₁(L/K)` (`σ_I = σ⁻¹ ∈ G₀(L/K)`),
   `Tr(σ₀^* | H¹_ét(H_{K̄}, ℤ/ℓⁿ)) = 2 (|E^{σ_I}| - |V^{σ_I}| + 1) + ∑_{v ∈ V^{σ_I}} Tr(compAut σ_I v)`. -/
theorem semistable_specialization_and_PL_trace (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] [IsGalois K L]
    (H : SmoothCurve K) (M : SemistableModel p L H) (n : ℕ) (hn : 1 ≤ n) :
    Module.Free (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) ∧
    Module.Finite (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) ∧
    (Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n))) : ℤ) =
      2 * ((Fintype.card M.graph.E : ℤ) - (Fintype.card M.graph.V : ℤ) + 1) +
        ∑ v : M.graph.V,
          (Module.finrank (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v).toScheme (ZMod (ℓ ^ n))) : ℤ) ∧
    (∀ τ ∈ absWildInertia p K, absGalRestrictNormed L τ = 1 →
      etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H τ) = LinearMap.id) ∧
    (∀ (σ₀ : Field.absoluteGaloisGroup K) (_ : σ₀ ∈ absWildInertia p K)
      (hσ : absGalRestrictNormed L σ₀ ∈ wildInertiaSubgroup p K L),
      let σ_I : inertiaSubgroup p K L :=
        wildToInertia ⟨(absGalRestrictNormed L σ₀)⁻¹, Subgroup.inv_mem _ hσ⟩
      LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (geomBaseChange H) (ZMod (ℓ ^ n)))
          (etaleH1AutOfIso (geomBaseChange H) (ZMod (ℓ ^ n)) (baseGalIso H σ₀)) =
        (2 * ((Nat.card { e : M.graph.E // M.graph.actionE.smul σ_I e = e } : ℤ) -
          (Nat.card { v : M.graph.V // M.graph.actionV.smul σ_I v = v } : ℤ) + 1) : ZMod (ℓ ^ n)) +
        ∑ v : { v : M.graph.V // M.graph.actionV.smul σ_I v = v },
          LinearMap.trace (ZMod (ℓ ^ n)) (etaleH1 (M.graph.C v.1).toScheme (ZMod (ℓ ^ n)))
            (etaleH1AutOfIso (M.graph.C v.1).toScheme (ZMod (ℓ ^ n))
              (M.graph.compAut σ_I v.1 v.2))) :=
  have h := semistable_etaleH1_free_finite_rank p ℓ hpℓ L H M n hn
  ⟨h.1, h.2.1, h.2.2,
    fun τ hτ hres => semistable_PL_trivial p ℓ hpℓ L H M n hn τ hτ hres,
    fun σ₀ hσ_abs hσ => semistable_monodromy_trace_decomp p ℓ hpℓ L H M n hn σ₀ hσ_abs hσ⟩

end MainTheorem

end SimplyBranched.Conductors.DDMM
