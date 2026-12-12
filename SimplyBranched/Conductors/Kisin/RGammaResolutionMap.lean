/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.Kisin.StalkDerivedCoherence
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianPairRestriction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleSheafSideConditions
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.CurveStatementsFiniteDirectImage
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CocycleFormula

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

section RGammaResolutionMap

attribute [-instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale

local instance (priority := high) isGrothendieckAbelian_sheaf_smallEtale_rgm (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X

local instance (priority := high) hasSheafify_smallEtale_rgm (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  Stacks.ModuleSheaf.hasSheafify_addCommGrpCat.{u + 1} X.smallEtaleTopology

local instance (priority := high) hasExt_sheaf_smallEtale_rgm (X : Scheme.{u}) :
    HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  hasExt_sheaf_smallEtale_succ X

local instance preservesFiniteLimits_constantSheaf_smallEtale_rgm (Z : Scheme.{u}) :
    PreservesFiniteLimits (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  change PreservesFiniteLimits ((Functor.const _) ⋙ presheafToSheaf Z.smallEtaleTopology _)
  infer_instance

local instance preservesFiniteColimits_constantSheaf_smallEtale_rgm (Z : Scheme.{u}) :
    PreservesFiniteColimits (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  have _ : PreservesColimitsOfSize.{0, 0} (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    (constantSheafΓAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1}).leftAdjoint_preservesColimits
  infer_instance

local instance additive_Γ_smallEtale_rgm (Z : Scheme.{u}) :
    (Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Underived conjugate identification for `etaleAbelianInverseImageConstantIso`. -/
private lemma conjugate_etaleAbelianInverseImageConstantIso_eqv {Y X : Scheme.{u}} (i : Y ⟶ X) :
    conjugateIsoEquiv
      (constantSheafΓAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1})
      ((constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}).comp
        (etaleAbelianInverseImageDirectImageAdj.{u, 0} i))
      (etaleAbelianInverseImageConstantIso.{u, 0} i) =
    (etaleAbelianDirectImageCompΓIso.{u, 0} i).symm := by
  let adjX := constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}
  let adjY := constantSheafΓAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
  let adj_i := etaleAbelianInverseImageDirectImageAdj.{u, 0} i
  refine Iso.ext ?_
  change conjugateEquiv adjY (adjX.comp adj_i) (etaleAbelianInverseImageConstantIso.{u, 0} i).hom =
    (etaleAbelianDirectImageCompΓIso.{u, 0} i).inv
  rw [← Equiv.eq_symm_apply]
  refine NatTrans.ext (funext fun A => ?_)
  apply ((adjX.comp adj_i).homEquiv A _).injective
  have hu := unit_conjugateEquiv_symm adjY (adjX.comp adj_i)
    (etaleAbelianDirectImageCompΓIso.{u, 0} i).inv A
  rw [Adjunction.homEquiv_unit]
  change (adjX.comp adj_i).unit.app A ≫
      (etaleAbelianDirectImage.{u, 0} i ⋙
        Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).map
        ((etaleAbelianInverseImageConstantIso.{u, 0} i).hom.app A) =
    (adjX.comp adj_i).homEquiv A _
      (((conjugateEquiv adjY (adjX.comp adj_i)).symm
        (etaleAbelianDirectImageCompΓIso.{u, 0} i).inv).app A)
  rw [Adjunction.homEquiv_unit, ← hu]
  let hTX : IsTerminal (⊤_ X.Etale) := terminalIsTerminal
  let isoX := Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1} hTX
  let isoY := Sheaf.ΓNatIsoSheafSections Y.smallEtaleTopology AddCommGrpCat.{u + 1}
    (isTerminalSmallEtaleBaseChangeObj i hTX)
  apply (cancel_mono (isoX.app ((etaleAbelianDirectImage.{u, 0} i).obj
    ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A))).hom).1
  dsimp only [Iso.app_hom]
  have hR_iso : (etaleAbelianDirectImageCompΓIso.{u, 0} i).inv.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) ≫
      isoX.hom.app ((etaleAbelianDirectImage.{u, 0} i).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)) =
      isoY.hom.app ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) :=
    (Category.assoc _ _ _).trans
      ((congrArg (isoY.hom.app _ ≫ ·) (Iso.inv_hom_id_app isoX _)).trans (Category.comp_id _))
  have hR_unit : adjY.unit.app A ≫ isoY.hom.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) =
      Stacks.ConstantSheaf.constantSheafSection Y.smallEtaleTopology AddCommGrpCat.{u + 1} A
        ((smallEtaleBaseChange i).obj (⊤_ X.Etale)) :=
    (Adjunction.unit_rightAdjointUniq_hom_app adjY
      (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
        (isTerminalSmallEtaleBaseChangeObj i hTX)) A).trans
      (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq Y.smallEtaleTopology _ _ A)
  have hRHS : (adjY.unit.app A ≫ (etaleAbelianDirectImageCompΓIso.{u, 0} i).inv.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)) ≫
      isoX.hom.app ((etaleAbelianDirectImage.{u, 0} i).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)) =
      Stacks.ConstantSheaf.constantSheafSection Y.smallEtaleTopology AddCommGrpCat.{u + 1} A
        ((smallEtaleBaseChange i).obj (⊤_ X.Etale)) :=
    (Category.assoc _ _ _).trans ((congrArg (adjY.unit.app A ≫ ·) hR_iso).trans hR_unit)
  have hcomp_he : (adjX.comp adj_i).unit.app A ≫
        (etaleAbelianDirectImage.{u, 0} i ⋙
          Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).map
          ((etaleAbelianInverseImageConstantIso.{u, 0} i).hom.app A) =
      adjX.unit.app A ≫ (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).map
        (adj_i.homEquiv _ _ ((etaleAbelianInverseImageConstantIso.{u, 0} i).hom.app A)) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    rfl
  have hX_unit : adjX.unit.app A ≫ isoX.hom.app
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) =
      Stacks.ConstantSheaf.constantSheafSection X.smallEtaleTopology AddCommGrpCat.{u + 1} A
        (⊤_ X.Etale) :=
    (Adjunction.unit_rightAdjointUniq_hom_app adjX
      (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} hTX) A).trans
      (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq X.smallEtaleTopology _ _ A)
  have hLHS : ((adjX.comp adj_i).unit.app A ≫
        (etaleAbelianDirectImage.{u, 0} i ⋙
          Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).map
          ((etaleAbelianInverseImageConstantIso.{u, 0} i).hom.app A)) ≫
      isoX.hom.app ((etaleAbelianDirectImage.{u, 0} i).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)) =
      Stacks.ConstantSheaf.constantSheafSection Y.smallEtaleTopology AddCommGrpCat.{u + 1} A
        ((smallEtaleBaseChange i).obj (⊤_ X.Etale)) := by
    rw [hcomp_he, Category.assoc, isoX.hom.naturality, ← Category.assoc, hX_unit]
    exact Stacks.EtaleCohomology.constantSheafSection_comp_homEquiv_constantIso.{u, 0} i A
      (⊤_ X.Etale)
  exact hLHS.trans hRHS.symm

private lemma globalSections_homEquiv_unit_comp_directImageCompΓIso
    {X' : Scheme.{u}} (ã : X' ⟶ X')
    (B : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (f : (constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ B) :
    let J := X'.smallEtaleTopology
    let Z := AddCommGrpCat.of (ULift.{u + 1} ℤ)
    let adjX := constantSheafΓAdj J AddCommGrpCat.{u + 1}
    let adj_i := etaleAbelianInverseImageDirectImageAdj.{u, 0} ã
    let L := etaleAbelianInverseImage.{u, 0} ã
    adjX.homEquiv Z B f ≫ (Sheaf.Γ J AddCommGrpCat.{u + 1}).map (adj_i.unit.app B) ≫
        (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app (L.obj B) =
      adjX.homEquiv Z (L.obj B)
        ((etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app Z ≫ L.map f) := by
  intro J Z adjX adj_i L
  have hconj := congrArg Iso.inv (conjugate_etaleAbelianInverseImageConstantIso_eqv ã)
  change conjugateEquiv (adjX.comp adj_i) adjX
      (etaleAbelianInverseImageConstantIso.{u, 0} ã).inv =
    (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom at hconj
  have hsymm : (conjugateEquiv (adjX.comp adj_i) adjX).symm
      (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom =
    (etaleAbelianInverseImageConstantIso.{u, 0} ã).inv := by
    rw [← hconj, Equiv.symm_apply_apply]
  have hu := unit_conjugateEquiv_symm (adjX.comp adj_i) adjX
    (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom Z
  rw [hsymm] at hu; dsimp only [Functor.comp_obj] at hu
  rw [Adjunction.homEquiv_unit, Category.assoc, ← (Sheaf.Γ J AddCommGrpCat.{u + 1}).map_comp_assoc]
  have hnat_u : f ≫ adj_i.unit.app B =
      adj_i.unit.app ((constantSheaf J AddCommGrpCat.{u + 1}).obj Z) ≫
        (etaleAbelianDirectImage.{u, 0} ã).map (L.map f) := adj_i.unit.naturality f
  rw [hnat_u, (Sheaf.Γ J AddCommGrpCat.{u + 1}).map_comp_assoc]
  have hnat_d := (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.naturality (L.map f)
  dsimp only [Functor.comp_map] at hnat_d
  rw [hnat_d]
  have hcomp_unit : adjX.unit.app Z ≫ (Sheaf.Γ J AddCommGrpCat.{u + 1}).map
      (adj_i.unit.app ((constantSheaf J AddCommGrpCat.{u + 1}).obj Z)) =
      (adjX.comp adj_i).unit.app Z := rfl
  rw [← Category.assoc (adjX.unit.app Z), hcomp_unit, reassoc_of% hu,
    ← (Sheaf.Γ J AddCommGrpCat.{u + 1}).map_comp, ← Adjunction.homEquiv_unit]

/-- Corepresentation compatibility of `etaleAbelianDirectImageCompΓIso ã`:
under `globalSectionsCorepresentation`, `Γ(η_ã)` followed by `etaleAbelianDirectImageCompΓIso ã`
sends `f : ℤ ⟶ B` to `(constIso ã).inv ≫ ã⁻¹(f)`. -/
lemma globalSectionsCorepresentation_unit_comp_directImageCompΓIso
    {X' : Scheme.{u}} (ã : X' ⟶ X')
    (B : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (f : (constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ B) :
    (Stacks.Cohomology.GlobalSections.globalSectionsCorepresentation.{0}
        X'.smallEtaleTopology).hom.app ((etaleAbelianInverseImage.{u, 0} ã).obj B)
      ((etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app
        ((etaleAbelianInverseImage.{u, 0} ã).obj B)
        ((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).map
          ((etaleAbelianInverseImageDirectImageAdj.{u, 0} ã).unit.app B)
          ((Stacks.Cohomology.GlobalSections.globalSectionsCorepresentation.{0}
              X'.smallEtaleTopology).inv.app B f))) =
    (etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≫
      (etaleAbelianInverseImage.{u, 0} ã).map f := by
  let J := X'.smallEtaleTopology
  let Z := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let adjX := constantSheafΓAdj J AddCommGrpCat.{u + 1}
  let adj_i := etaleAbelianInverseImageDirectImageAdj.{u, 0} ã
  let L := etaleAbelianInverseImage.{u, 0} ã
  let c := Stacks.Cohomology.GlobalSections.globalSectionsCorepresentation.{0} J
  apply (ConcreteCategory.bijective_of_isIso (c.inv.app (L.obj B))).1
  have hcancel : c.inv.app (L.obj B) (c.hom.app (L.obj B)
      ((etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app (L.obj B)
        ((Sheaf.Γ J AddCommGrpCat.{u + 1}).map (adj_i.unit.app B) (c.inv.app B f)))) =
      (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app (L.obj B)
        ((Sheaf.Γ J AddCommGrpCat.{u + 1}).map (adj_i.unit.app B) (c.inv.app B f)) :=
    ConcreteCategory.congr_hom (c.hom_inv_id_app (L.obj B)) _
  have hc_inv (C : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})
      (g : (constantSheaf J AddCommGrpCat.{u + 1}).obj Z ⟶ C) :
      c.inv.app C g = (adjX.homEquiv Z C g) (ULift.up (1 : ℤ)) := rfl
  have h1 : c.inv.app (L.obj B) (c.hom.app (L.obj B)
      ((etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app (L.obj B)
        ((Sheaf.Γ J AddCommGrpCat.{u + 1}).map (adj_i.unit.app B) (c.inv.app B f)))) =
      (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app (L.obj B)
        ((Sheaf.Γ J AddCommGrpCat.{u + 1}).map (adj_i.unit.app B)
          ((adjX.homEquiv Z B f) (ULift.up (1 : ℤ)))) := hcancel
  have h2 := ConcreteCategory.congr_hom
    (globalSections_homEquiv_unit_comp_directImageCompΓIso ã B f) (ULift.up (1 : ℤ))
  exact h1.trans (h2.trans (hc_inv (L.obj B) _).symm)

private lemma etaleAbelianDerivedInverseImageConstantIso_inv_app_Qh_eqv {Y X : Scheme.{u}}
    (i : Y ⟶ X) (M : HomotopyCategory AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)) :
    let cX := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
    let cY := constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}
    let Li := etaleAbelianInverseImage.{u, 0} i
    (etaleAbelianDerivedInverseImageConstantIso i).inv.app (DerivedCategory.Qh.obj M) ≫
        Li.mapDerivedCategory.map (cX.mapDerivedCategoryFactorsh.hom.app M) ≫
        Li.mapDerivedCategoryFactorsh.hom.app ((cX.mapHomotopyCategory _).obj M) =
      cY.mapDerivedCategoryFactorsh.hom.app M ≫
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory (etaleAbelianInverseImageConstantIso.{u, 0} i).inv
              (ComplexShape.up ℤ)).app M ≫
            (Functor.mapHomotopyCategoryCompIso (Iso.refl (cX ⋙ Li)) (ComplexShape.up ℤ)).inv.app M) := by
  intro cX cY Li
  dsimp only [etaleAbelianDerivedInverseImageConstantIso, Localization.liftNatIso]
  rw [Localization.liftNatTrans_app]
  simp only [Localization.Lifting.iso, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv,
    Functor.isoWhiskerLeft_inv, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Li.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app, Li.mapDerivedCategory.map_id,
    Category.id_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id]
  rcases M with ⟨C⟩
  refine congrArg (cY.mapDerivedCategoryFactorsh.hom.app _ ≫ ·)
    (congrArg DerivedCategory.Qh.map (congrArg (HomotopyCategory.quotient _ _).map ?_))
  apply HomologicalComplex.hom_ext
  intro m
  simp [Functor.mapHomologicalComplexCompIso]
  exact (Category.comp_id _).symm

/-- Unit factorization of `RΓ(η_ã^L) ≫ rGammaCompDerivedDirectImageIso ã ≫ RΓ(L.factorsh)`
on any homotopy complex `K`. -/
private lemma rGamma_unit_Qh_eqv {X' : Scheme.{u}} (ã : X' ⟶ X')
    (K : HomotopyCategory (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) :
    let Γ := Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    let W := etaleAbelianQuasiIso.{u, 0} X'
    let α := (Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh W
    let L := etaleAbelianInverseImage.{u, 0} ã
    let adj := etaleAbelianInverseImageDirectImageAdj.{u, 0} ã
    α.app K ≫
        RΓ.map ((etaleAbelianDerivedAdjunction.{u, 0} ã).unit.app (DerivedCategory.Qh.obj K)) ≫
        (rGammaCompDerivedDirectImageIso ã).hom.app
          ((etaleAbelianDerivedInverseImage.{u, 0} ã).obj (DerivedCategory.Qh.obj K)) ≫
        RΓ.map (L.mapDerivedCategoryFactorsh.hom.app K) =
      DerivedCategory.Qh.map
          ((Γ.mapHomotopyCategory (ComplexShape.up ℤ)).map
              ((Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).unit.app K) ≫
            (Functor.mapHomotopyCategoryCompIso (etaleAbelianDirectImageCompΓIso.{u, 0} ã)
              (ComplexShape.up ℤ)).hom.app ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) ≫
        α.app ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) := by
  intro Γ RΓ W α L adj
  let R := etaleAbelianDirectImage.{u, 0} ã
  have hnat_rG := (rGammaCompDerivedDirectImageIso ã).hom.naturality
    (L.mapDerivedCategoryFactorsh.hom.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj, etaleAbelianDerivedInverseImage] at hnat_rG ⊢
  rw [← hnat_rG]
  have hunit :
      (etaleAbelianDerivedAdjunction.{u, 0} ã).unit.app (DerivedCategory.Qh.obj K) ≫
        (etaleAbelianDerivedDirectImage.{u, 0} ã).map (L.mapDerivedCategoryFactorsh.hom.app K) =
      DerivedCategory.Qh.map
          ((Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).unit.app K) ≫
        (etaleAbelianDerivedDirectImageUnit.{u, 0} ã).app
          ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) :=
    Stacks.DerivedFunctor.derivedAdjunction_unit_app adj
      (etaleAbelianDerivedDirectImage.{u, 0} ã) (etaleAbelianDerivedDirectImageUnit.{u, 0} ã)
      Stacks.DerivedFunctor.exists_quasiIso_isKInjective K
  rw [← RΓ.map_comp_assoc, hunit, RΓ.map_comp_assoc]
  have hnat_α := α.naturality
    ((Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).unit.app K)
  dsimp only [Functor.comp_map] at hnat_α
  rw [← reassoc_of% hnat_α]
  have hconj := abstract_derivedConjugate_unit
    (constantSheafΓAdj X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    adj
    (constantSheafΓAdj X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    RΓ α Stacks.DerivedFunctor.exists_quasiIso_isKInjective
    (etaleAbelianDerivedDirectImage.{u, 0} ã) (etaleAbelianDerivedDirectImageUnit.{u, 0} ã)
    RΓ α Stacks.DerivedFunctor.exists_quasiIso_isKInjective
    (etaleAbelianInverseImageConstantIso.{u, 0} ã)
    (etaleAbelianDirectImageCompΓIso.{u, 0} ã)
    (conjugate_etaleAbelianInverseImageConstantIso_eqv ã)
    (etaleAbelianDerivedInverseImageConstantIso ã)
    (etaleAbelianDerivedInverseImageConstantIso_inv_app_Qh_eqv ã)
    ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)
  have hconj' :
      α.app ((R.mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) ≫
        RΓ.map ((etaleAbelianDerivedDirectImageUnit.{u, 0} ã).app
          ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) ≫
        (rGammaCompDerivedDirectImageIso ã).hom.app
          (DerivedCategory.Qh.obj ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) =
      DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryCompIso (etaleAbelianDirectImageCompΓIso.{u, 0} ã)
            (ComplexShape.up ℤ)).hom.app ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) ≫
        α.app ((L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) := hconj
  rw [hconj', ← DerivedCategory.Qh.map_comp_assoc]

/-- The `ℕ`-chain map on global sections of injective resolutions induced by `ã` and a
resolution comparison `φ : L(I.cocomplex) ⟶ I'.cocomplex`. -/
def rGammaChainMapNat {X' : Scheme.{u}} (ã : X' ⟶ X')
    {M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M))
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex) :
    ((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I.cocomplex ⟶
      ((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I'.cocomplex where
  f k := (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).map
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} ã).unit.app (I.cocomplex.X k)) ≫
    (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app
      ((etaleAbelianInverseImage.{u, 0} ã).obj (I.cocomplex.X k)) ≫
    (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).map (φ.f k)
  comm' i j _ := by
    let Γ := Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}
    let adj := etaleAbelianInverseImageDirectImageAdj.{u, 0} ã
    have hnat_u := adj.unit.naturality (I.cocomplex.d i j)
    dsimp only [Functor.id_map, Functor.comp_map] at hnat_u
    have hnat_d := (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.naturality
      ((etaleAbelianInverseImage.{u, 0} ã).map (I.cocomplex.d i j))
    dsimp only [Functor.comp_map] at hnat_d
    dsimp only [Functor.mapHomologicalComplex_obj_d]
    rw [Category.assoc, Category.assoc, ← Γ.map_comp, φ.comm i j,
      Functor.mapHomologicalComplex_obj_d, Γ.map_comp,
      ← reassoc_of% hnat_d, ← Γ.map_comp_assoc, ← hnat_u, Γ.map_comp_assoc]

/-- The `ℤ`-chain map on global sections of `I.cochainComplex` induced by `ã` and `φ`. -/
private def rGammaChainMapInt {X' : Scheme.{u}} (ã : X' ⟶ X')
    {M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M))
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex) :
    ((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cochainComplex ⟶
      ((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I'.cochainComplex where
  f i := (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).map
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} ã).unit.app (I.cochainComplex.X i)) ≫
    (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app
      ((etaleAbelianInverseImage.{u, 0} ã).obj (I.cochainComplex.X i)) ≫
    (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).map
      ((Stacks.Cohomology.ModuleComparison.resolutionCochainMap
        (etaleAbelianInverseImage.{u, 0} ã) I I' φ).f i)
  comm' i j _ := by
    let Γ := Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}
    let adj := etaleAbelianInverseImageDirectImageAdj.{u, 0} ã
    let ψ := Stacks.Cohomology.ModuleComparison.resolutionCochainMap
      (etaleAbelianInverseImage.{u, 0} ã) I I' φ
    have hnat_u := adj.unit.naturality (I.cochainComplex.d i j)
    dsimp only [Functor.id_map, Functor.comp_map] at hnat_u
    have hnat_d := (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.naturality
      ((etaleAbelianInverseImage.{u, 0} ã).map (I.cochainComplex.d i j))
    dsimp only [Functor.comp_map] at hnat_d
    dsimp only [Functor.mapHomologicalComplex_obj_d]
    rw [Category.assoc, Category.assoc, ← Γ.map_comp, ψ.comm i j,
      Functor.mapHomologicalComplex_obj_d, Γ.map_comp,
      ← reassoc_of% hnat_d, ← Γ.map_comp_assoc, ← hnat_u, Γ.map_comp_assoc]

/-- Compatibility of `rGammaChainMapInt` with `rGammaChainMapNat` under `mapHomologicalComplexExtendNatIso`. -/
private lemma rGammaChainMapInt_extend {X' : Scheme.{u}} (ã : X' ⟶ X')
    {M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M))
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex) :
    let Γ := Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}
    (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I.cocomplex).inv ≫
        rGammaChainMapInt ã I I' φ ≫
        (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I'.cocomplex).hom =
      (ComplexShape.embeddingUpNat.extendFunctor _).map (rGammaChainMapNat ã I I' φ) := by
  intro Γ
  let L := etaleAbelianInverseImage.{u, 0} ã
  let adj := etaleAbelianInverseImageDirectImageAdj.{u, 0} ã
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : 0 ≤ i
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hi' : ComplexShape.embeddingUpNat.f k = (k : ℤ) := rfl
    have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hRHS : ((ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{u + 1}).map
        (rGammaChainMapNat ã I I' φ)).f (k : ℤ) =
        (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat hi').hom ≫ (rGammaChainMapNat ã I I' φ).f k ≫
        (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex).extendXIso
          ComplexShape.embeddingUpNat hi').inv :=
      HomologicalComplex.extendMap_f (rGammaChainMapNat ã I I' φ) ComplexShape.embeddingUpNat hi'
    have hinv : (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I.cocomplex).inv.f (k : ℤ) =
        (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat hi').hom ≫ Γ.map (I.cochainComplexXIso (k : ℤ) k rfl).inv := by
      dsimp only [Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso,
        HomologicalComplex.Hom.isoOfComponents_inv_f]
      rw [dite_eq_left hk]; simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
        Int.toNat_natCast, InjectiveResolution.cochainComplexXIso]; rfl
    have hhom : (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I'.cocomplex).hom.f (k : ℤ) =
        Γ.map (I'.cochainComplexXIso (k : ℤ) k rfl).hom ≫
        (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex).extendXIso
          ComplexShape.embeddingUpNat hi').inv := by
      dsimp only [Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso,
        HomologicalComplex.Hom.isoOfComponents_hom_f]
      rw [dite_eq_left hk]; simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        Int.toNat_natCast, InjectiveResolution.cochainComplexXIso]; rfl
    have hmid : Γ.map (I.cochainComplexXIso (k : ℤ) k rfl).inv ≫ (rGammaChainMapInt ã I I' φ).f (k : ℤ) ≫
        Γ.map (I'.cochainComplexXIso (k : ℤ) k rfl).hom = (rGammaChainMapNat ã I I' φ).f k := by
      dsimp only [rGammaChainMapInt, rGammaChainMapNat]
      rw [Stacks.Cohomology.ModuleComparison.resolutionCochainMap_f L I I' φ k]
      have hnat_u := adj.unit.naturality (I.cochainComplexXIso (k : ℤ) k rfl).inv
      dsimp only [Functor.id_map, Functor.comp_map] at hnat_u
      have hnat_d := (etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.naturality
        (L.map (I.cochainComplexXIso (k : ℤ) k rfl).inv)
      dsimp only [Functor.comp_map] at hnat_d
      simp only [Category.assoc]
      rw [← Γ.map_comp_assoc, hnat_u, Γ.map_comp_assoc, reassoc_of% hnat_d,
        ← Γ.map_comp_assoc, ← L.map_comp_assoc, Iso.inv_hom_id, L.map_id,
        Category.id_comp, ← Γ.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hLHS : (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I.cocomplex).inv.f (k : ℤ) ≫
        (rGammaChainMapInt ã I I' φ).f (k : ℤ) ≫
        (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I'.cocomplex).hom.f (k : ℤ) =
        (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat hi').hom ≫ (rGammaChainMapNat ã I I' φ).f k ≫
        (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex).extendXIso
          ComplexShape.embeddingUpNat hi').inv :=
      (congrArg₂ (· ≫ ·) hinv (congrArg _ hhom)).trans
        ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).symm.trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmid)))))
    exact hLHS.trans hRHS.symm
  · exact (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat i
      (fun k => by change (k : ℤ) ≠ i; omega)).eq_of_src _ _

/-- Step B: On `RΓ(M[0]) ⟶ RΓ((L M)[0])`, the derived unit conjugates the resolution isomorphisms
to `DerivedCategory.Q.map (rGammaChainMapInt ã I I' φ)`. -/
private lemma rGamma_unit_on_resolution {X' : Scheme.{u}} (ã : X' ⟶ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M))
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex)
    (hφ : (etaleAbelianInverseImage.{u, 0} ã).map (I.ι.f 0) ≫ φ.f 0 = I'.ι.f 0) :
    let Γ := Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    let W := etaleAbelianQuasiIso.{u, 0} X'
    let α := (Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh W
    let L := etaleAbelianInverseImage.{u, 0} ã
    let K := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I.cochainComplex
    let K' := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I'.cochainComplex
    let _ : IsIso (α.app K) :=
      (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective _
        Stacks.DerivedFunctor.exists_quasiIso_isKInjective).2 _ RΓ α I.cochainComplex
        (CochainComplex.isKInjective_of_injective _ 0)
    let _ : IsIso (α.app K') :=
      (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective _
        Stacks.DerivedFunctor.exists_quasiIso_isKInjective).2 _ RΓ α I'.cochainComplex
        (CochainComplex.isKInjective_of_injective _ 0)
    let e_M : (DerivedCategory.singleFunctor _ 0).obj M ≅ DerivedCategory.Qh.obj K :=
      (DerivedCategory.singleFunctorIsoCompQ _ 0).app M ≪≫ asIso (DerivedCategory.Q.map I.ι') ≪≫
        ((DerivedCategory.quotientCompQhIso _).app I.cochainComplex).symm
    let e_LM : (DerivedCategory.singleFunctor _ 0).obj (L.obj M) ≅ DerivedCategory.Qh.obj K' :=
      (DerivedCategory.singleFunctorIsoCompQ _ 0).app (L.obj M) ≪≫ asIso (DerivedCategory.Q.map I'.ι') ≪≫
        ((DerivedCategory.quotientCompQhIso _).app I'.cochainComplex).symm
    let e'_M : RΓ.obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
        DerivedCategory.Q.obj ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex) :=
      RΓ.mapIso e_M ≪≫ (asIso (α.app K)).symm ≪≫
        DerivedCategory.Qh.mapIso ((Γ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app I.cochainComplex) ≪≫
        (DerivedCategory.quotientCompQhIso AddCommGrpCat.{u + 1}).app _
    let e'_LM : RΓ.obj ((DerivedCategory.singleFunctor _ 0).obj (L.obj M)) ≅
        DerivedCategory.Q.obj ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I'.cochainComplex) :=
      RΓ.mapIso e_LM ≪≫ (asIso (α.app K')).symm ≪≫
        DerivedCategory.Qh.mapIso ((Γ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app I'.cochainComplex) ≪≫
        (DerivedCategory.quotientCompQhIso AddCommGrpCat.{u + 1}).app _
    e'_M.inv ≫
        (RΓ.map ((etaleAbelianDerivedAdjunction.{u, 0} ã).unit.app
            ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
          (rGammaCompDerivedDirectImageIso ã).hom.app
            ((etaleAbelianDerivedInverseImage.{u, 0} ã).obj
              ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
          RΓ.map ((L.mapDerivedCategorySingleFunctor 0).hom.app M)) ≫
        e'_LM.hom =
      DerivedCategory.Q.map (rGammaChainMapInt ã I I' φ) := by
  intro Γ RΓ W α L K K' _ _ e_M e_LM e'_M e'_LM
  let ψ_ℤ := Stacks.Cohomology.ModuleComparison.resolutionCochainMap L I I' φ
  let ψ_K : (L.mapHomotopyCategory (ComplexShape.up ℤ)).obj K ⟶ K' :=
    (L.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I.cochainComplex ≫
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map ψ_ℤ
  have hψ_ι := Stacks.Cohomology.ModuleComparison.ι'_comp_resolutionCochainMap L I I' φ hφ
  have he_comm :
      (etaleAbelianDerivedInverseImage.{u, 0} ã).map e_M.hom ≫
        L.mapDerivedCategoryFactorsh.hom.app K ≫
        DerivedCategory.Qh.map ψ_K =
      (L.mapDerivedCategorySingleFunctor 0).hom.app M ≫ e_LM.hom := by
    dsimp only [e_M, e_LM, Iso.trans_hom, Iso.symm_hom, asIso_hom, etaleAbelianDerivedInverseImage,
      Iso.app_hom, Iso.app_inv]
    rw [← cancel_epi ((L.mapDerivedCategorySingleFunctor 0).inv.app M)]
    simp only [Iso.inv_hom_id_app_assoc, Functor.map_comp, Category.assoc]
    have h1 := L.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app M
    have h2 := L.mapDerivedCategoryFactors.hom.naturality I.ι'
    dsimp only [Functor.comp_map] at h2
    have hfac :
        L.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso _).inv.app I.cochainComplex) ≫
          L.mapDerivedCategoryFactorsh.hom.app K =
        L.mapDerivedCategoryFactors.hom.app I.cochainComplex ≫
          ((DerivedCategory.quotientCompQhIso _).inv.app ((L.mapHomologicalComplex _).obj I.cochainComplex)) ≫
          DerivedCategory.Qh.map ((L.mapHomotopyCategoryFactors _).inv.app I.cochainComplex) := by
      rw [L.mapDerivedCategoryFactorsh_hom_app I.cochainComplex,
        ← L.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app,
        L.mapDerivedCategory.map_id, Category.id_comp]
    have hsingle_inv :
        (L.mapDerivedCategorySingleFunctor 0).inv.app M ≫
          L.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M) ≫
          L.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor _ 0).obj M) =
        (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (L.obj M) ≫
          DerivedCategory.Q.map (((L.mapCochainComplexSingleFunctor 0).app M).inv) := by
      have hsqM : (DerivedCategory.singleFunctorIsoCompQ
          (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).hom.app M = 𝟙 _ := rfl
      have hsqLM : (DerivedCategory.singleFunctorIsoCompQ
          (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).hom.app (L.obj M) = 𝟙 _ := rfl
      rw [hsqM, hsqLM, L.mapDerivedCategory.map_id, Category.id_comp]
      exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans h1
    have htriv :
        ((DerivedCategory.quotientCompQhIso _).inv.app ((L.mapHomologicalComplex _).obj I.cochainComplex)) ≫
          DerivedCategory.Qh.map ((L.mapHomotopyCategoryFactors _).inv.app I.cochainComplex) ≫
          DerivedCategory.Qh.map ψ_K =
        DerivedCategory.Q.map ψ_ℤ ≫
          (DerivedCategory.quotientCompQhIso _).inv.app I'.cochainComplex := by
      rw [← DerivedCategory.Qh.map_comp]
      dsimp only [ψ_K]
      rw [Iso.inv_hom_id_app_assoc]
      exact ((DerivedCategory.quotientCompQhIso _).inv.naturality ψ_ℤ).symm
    dsimp only [L] at hfac h2 hsingle_inv htriv ⊢
    rw [reassoc_of% hfac, reassoc_of% h2, reassoc_of% hsingle_inv, htriv,
      ← DerivedCategory.Q.map_comp_assoc, ← DerivedCategory.Q.map_comp_assoc,
      Category.assoc, hψ_ι]
  have hrG_K := rGamma_unit_Qh_eqv ã K
  have hnat_α := α.naturality ψ_K
  dsimp only [Functor.comp_map] at hnat_α
  have hcore :
      α.app K ≫
        RΓ.map (e_M.inv ≫
          (etaleAbelianDerivedAdjunction.{u, 0} ã).unit.app ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
        (rGammaCompDerivedDirectImageIso ã).hom.app
          ((etaleAbelianDerivedInverseImage.{u, 0} ã).obj ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
        RΓ.map ((L.mapDerivedCategorySingleFunctor 0).hom.app M ≫ e_LM.hom) =
      DerivedCategory.Qh.map
          ((Γ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I.cochainComplex ≫
            (HomotopyCategory.quotient AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)).map
              (rGammaChainMapInt ã I I' φ) ≫
            (Γ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app I'.cochainComplex) ≫
        α.app K' := by
    rw [← he_comm]
    have h1 : e_M.inv ≫ (etaleAbelianDerivedAdjunction.{u, 0} ã).unit.app
          ((DerivedCategory.singleFunctor _ 0).obj M) =
        (etaleAbelianDerivedAdjunction.{u, 0} ã).unit.app (DerivedCategory.Qh.obj K) ≫
          (etaleAbelianDerivedDirectImage.{u, 0} ã).map
            ((etaleAbelianDerivedInverseImage.{u, 0} ã).map e_M.inv) := by
      have h := (etaleAbelianDerivedAdjunction.{u, 0} ã).unit.naturality e_M.inv
      dsimp only [Functor.id_map, Functor.comp_map] at h
      exact h
    rw [h1, RΓ.map_comp_assoc]
    have hnat_inv := (rGammaCompDerivedDirectImageIso ã).hom.naturality
      ((etaleAbelianDerivedInverseImage.{u, 0} ã).map e_M.inv)
    dsimp only [Functor.comp_map] at hnat_inv
    rw [reassoc_of% hnat_inv, RΓ.map_comp, RΓ.map_comp, ← RΓ.map_comp_assoc,
      ← (etaleAbelianDerivedInverseImage.{u, 0} ã).map_comp, Iso.inv_hom_id,
      (etaleAbelianDerivedInverseImage.{u, 0} ã).map_id, RΓ.map_id, Category.id_comp,
      reassoc_of% hrG_K, ← hnat_α, ← DerivedCategory.Qh.map_comp_assoc]
    refine congrArg (· ≫ α.app K') (congrArg DerivedCategory.Qh.map ?_)
    have hψ_K_eq : ψ_K = (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map ψ_ℤ :=
      Category.id_comp _
    have hRHS_eq :
        (Γ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I.cochainComplex ≫
          (HomotopyCategory.quotient AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)).map
            (rGammaChainMapInt ã I I' φ) ≫
          (Γ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app I'.cochainComplex =
        (HomotopyCategory.quotient AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)).map
          (rGammaChainMapInt ã I I' φ) :=
      (Category.id_comp _).trans (Category.comp_id _)
    rw [hRHS_eq, hψ_K_eq]
    change (HomotopyCategory.quotient AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)).map _ =
      (HomotopyCategory.quotient AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)).map _
    congr 1
  dsimp only [e'_M, e'_LM, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Functor.mapIso_inv, Functor.mapIso_hom, asIso_hom, asIso_inv, Iso.app_hom, Iso.app_inv]
  simp only [Category.assoc]
  have hq_nat := ((DerivedCategory.quotientCompQhIso AddCommGrpCat.{u + 1}).hom.naturality
    (rGammaChainMapInt ã I I' φ))
  dsimp only [Functor.comp_map] at hq_nat
  rw [← cancel_epi ((DerivedCategory.quotientCompQhIso AddCommGrpCat.{u + 1}).hom.app _),
    Iso.hom_inv_id_app_assoc, ← hq_nat]
  rw [← RΓ.map_comp_assoc, ← Category.assoc _ (RΓ.map e_LM.hom), ← RΓ.map_comp,
    reassoc_of% hcore, IsIso.hom_inv_id_assoc]
  rw [← DerivedCategory.Qh.map_comp_assoc, ← DerivedCategory.Qh.map_comp_assoc,
    Iso.inv_hom_id_app_assoc, Category.assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id]

/-- Step C1: Passing `rGamma_unit_on_resolution` to `H^{n+1}` yields `H^{n+1}(rGammaChainMapNat)`
across `homologyTotalRightDerivedSingleIso`. -/
lemma rGamma_unit_homology_eq_θΓ {X' : Scheme.{u}} (ã : X' ⟶ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ)
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution M).cocomplex ⟶
      (injectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)).cocomplex)
    (hφ : (etaleAbelianInverseImage.{u, 0} ã).map ((injectiveResolution M).ι.f 0) ≫ φ.f 0 =
      (injectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)).ι.f 0) :
    let Γ := Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    let α := (Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (etaleAbelianQuasiIso.{u, 0} X')
    let L := etaleAbelianInverseImage.{u, 0} ã
    (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso Γ RΓ α
        Stacks.DerivedFunctor.exists_quasiIso_isKInjective M (n + 1)).inv ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
        (RΓ.map ((etaleAbelianDerivedAdjunction.{u, 0} ã).unit.app
            ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
          (rGammaCompDerivedDirectImageIso ã).hom.app
            ((etaleAbelianDerivedInverseImage.{u, 0} ã).obj
              ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
          RΓ.map ((L.mapDerivedCategorySingleFunctor 0).hom.app M)) ≫
      (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso Γ RΓ α
        Stacks.DerivedFunctor.exists_quasiIso_isKInjective (L.obj M) (n + 1)).hom =
    ((injectiveResolution M).isoRightDerivedObj Γ (n + 1)).hom ≫
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        (rGammaChainMapNat ã (injectiveResolution M) (injectiveResolution (L.obj M)) φ) ≫
      ((injectiveResolution (L.obj M)).isoRightDerivedObj Γ (n + 1)).inv := by
  intro Γ RΓ α L
  let I := injectiveResolution M
  let I' := injectiveResolution (L.obj M)
  have he' := rGamma_unit_on_resolution ã M I I' φ hφ
  have hH := congrArg (fun f => (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1}
    ((n + 1 : ℕ) : ℤ)).map f) he'
  rw [Functor.map_comp, Functor.map_comp] at hH
  have hθ_ext := rGammaChainMapInt_extend ã I I' φ
  have hfac_nat := (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u + 1}
    ((n + 1 : ℕ) : ℤ)).hom.naturality (rGammaChainMapInt ã I I' φ)
  dsimp only [Functor.comp_map] at hfac_nat
  have h_emb : ComplexShape.embeddingUpNat.f (n + 1) = ((n + 1 : ℕ) : ℤ) := rfl
  have h_inner :
      ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).app
          ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex)).inv ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
          (DerivedCategory.Q.map (rGammaChainMapInt ã I I' φ)) ≫
        ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).app
          ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I'.cochainComplex)).hom =
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
        ((n + 1 : ℕ) : ℤ)).map (rGammaChainMapInt ã I I' φ) := by
    dsimp only [Iso.app_inv, Iso.app_hom, Γ]
    rw [hfac_nat, Iso.inv_hom_id_app_assoc]
  have h_mid :
      (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
        ComplexShape.embeddingUpNat (j := n + 1) (j' := ((n + 1 : ℕ) : ℤ)) h_emb).inv ≫
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
          ((n + 1 : ℕ) : ℤ)).map
          (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I.cocomplex).inv ≫
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
          ((n + 1 : ℕ) : ℤ)).map (rGammaChainMapInt ã I I' φ) ≫
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
          ((n + 1 : ℕ) : ℤ)).map
          (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I'.cocomplex).hom ≫
        (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex).extendHomologyIso
          ComplexShape.embeddingUpNat (j := n + 1) (j' := ((n + 1 : ℕ) : ℤ)) h_emb).hom =
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        (rGammaChainMapNat ã I I' φ) := by
    have h3 :
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
          ((n + 1 : ℕ) : ℤ)).map
          (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I.cocomplex).inv ≫
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
          ((n + 1 : ℕ) : ℤ)).map (rGammaChainMapInt ã I I' φ) ≫
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
          ((n + 1 : ℕ) : ℤ)).map
          (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso Γ I'.cocomplex).hom =
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
          ((n + 1 : ℕ) : ℤ)).map
          ((ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{u + 1}).map
            (rGammaChainMapNat ã I I' φ)) :=
      (congrArg _ (Functor.map_comp _ _ _).symm).trans
        ((Functor.map_comp _ _ _).symm.trans (congrArg _ hθ_ext))
    have hnat_ext := HomologicalComplex.extendHomologyIso_hom_naturality
      (rGammaChainMapNat ã I I' φ) ComplexShape.embeddingUpNat (j := n + 1)
      (j' := ((n + 1 : ℕ) : ℤ)) h_emb
    exact (congrArg _ (((reassoc_of% h3) _).trans hnat_ext)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Iso.inv_hom_id _)).trans (Category.id_comp _)))
  -- Assemble from `homologyTotalRightDerivedSingleIso = H_D(e') ≪≫ fac ≪≫ H_ℤ(extNat) ≪≫ extHom ≪≫ isoRD.symm`.
  have htail : ∀ {A₀ A₁ A₂ A₃ A₄ A₅ B₀ B₁ B₂ B₃ B₄ B₅ : AddCommGrpCat.{u + 1}}
      (e₁ : A₀ ≅ A₁) (e₂ : A₁ ≅ A₂) (e₃ : A₂ ≅ A₃) (e₄ : A₃ ≅ A₄) (e₅ : A₄ ≅ A₅)
      (f₁ : B₀ ≅ B₁) (f₂ : B₁ ≅ B₂) (f₃ : B₂ ≅ B₃) (f₄ : B₃ ≅ B₄) (f₅ : B₄ ≅ B₅)
      (u : A₀ ⟶ B₀) (v₁ : A₁ ⟶ B₁) (v₂ : A₂ ⟶ B₂) (v₄ : A₄ ⟶ B₄)
      (_ : e₁.inv ≫ u ≫ f₁.hom = v₁)
      (_ : e₂.inv ≫ v₁ ≫ f₂.hom = v₂)
      (_ : e₄.inv ≫ e₃.inv ≫ v₂ ≫ f₃.hom ≫ f₄.hom = v₄),
      (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ e₅).inv ≫ u ≫ (f₁ ≪≫ f₂ ≪≫ f₃ ≪≫ f₄ ≪≫ f₅).hom =
        e₅.inv ≫ v₄ ≫ f₅.hom := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ f₁ f₂ f₃ f₄ f₅ u v₁ v₂ v₄ h₁ h₂ h₃
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃]
  unfold Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso
  exact htail _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH h_inner h_mid


end RGammaResolutionMap

end SimplyBranched.Conductors.Kisin
