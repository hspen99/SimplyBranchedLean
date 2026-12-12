/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.Kisin.StalkActionBaseChange
public import SimplyBranched.Conductors.Kisin.DerivedAbstractHelpers

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

/-! ## Section 3b: Derived-Category Lifting, Base-Change Tower, and `Ext` Identification -/

section DerivedEquivariance

attribute [-instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale

local instance (priority := high) isGrothendieckAbelian_sheaf_smallEtale_u (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

local instance additive_Γ_smallEtale (Z : Scheme.{u}) :
    (Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance preservesFiniteLimits_sheafFiber_ulift {Z : Scheme.{u}}
    (Φ : GrothendieckTopology.Point.{u + 1} Z.smallEtaleTopology) :
    PreservesFiniteLimits (Φ.sheafFiber (A := AddCommGrpCat.{u + 1})) := inferInstance

local instance additive_sheafFiber_ulift {Z : Scheme.{u}}
    (Φ : GrothendieckTopology.Point.{u + 1} Z.smallEtaleTopology) :
    (Φ.sheafFiber (A := AddCommGrpCat.{u + 1})).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance preservesFiniteColimits_sheafFiber_ulift {Z : Scheme.{u}}
    (Φ : GrothendieckTopology.Point.{u + 1} Z.smallEtaleTopology) :
    PreservesFiniteColimits (Φ.sheafFiber (A := AddCommGrpCat.{u + 1})) := inferInstance

/-- Exactness lift of `canA a` to the unbounded derived category `D(Spec Ω)`. -/
def canADerived (a : Spec (.of Ω) ⟶ Spec (.of Ω)) :
    (((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
        (A := AddCommGrpCat.{u + 1})).mapDerivedCategory ⟶
      etaleAbelianDerivedInverseImage.{u, 0} a ⋙
        (((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
          (A := AddCommGrpCat.{u + 1})).mapDerivedCategory :=
  let S := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
    (A := AddCommGrpCat.{u + 1})
  let La := etaleAbelianInverseImage.{u, 0} a
  let _ : Localization.Lifting DerivedCategory.Qh (etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω)))
      (La.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (S.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh))
      (La.mapDerivedCategory ⋙ S.mapDerivedCategory) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight La.mapDerivedCategoryFactorsh S.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (La.mapHomotopyCategory (ComplexShape.up ℤ))
        S.mapDerivedCategoryFactorsh⟩
  Localization.liftNatTrans DerivedCategory.Qh (etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω)))
    (S.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (La.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      (S.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh))
    S.mapDerivedCategory (La.mapDerivedCategory ⋙ S.mapDerivedCategory)
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory (canA a) (ComplexShape.up ℤ) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (La ⋙ S)) (ComplexShape.up ℤ)).inv)
      DerivedCategory.Qh ≫ (Functor.associator _ _ _).hom)

private lemma canADerived_app_Qh (a : Spec (.of Ω) ⟶ Spec (.of Ω))
    (K : HomotopyCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1})
      (ComplexShape.up ℤ)) :
    let S := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
      (A := AddCommGrpCat.{u + 1})
    let La := etaleAbelianInverseImage.{u, 0} a
    (canADerived a).app (DerivedCategory.Qh.obj K) ≫
        S.mapDerivedCategory.map (La.mapDerivedCategoryFactorsh.hom.app K) ≫
        S.mapDerivedCategoryFactorsh.hom.app ((La.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) =
      S.mapDerivedCategoryFactorsh.hom.app K ≫
        DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory (canA a) (ComplexShape.up ℤ)).app K ≫
          (Functor.mapHomotopyCategoryCompIso (Iso.refl (La ⋙ S)) (ComplexShape.up ℤ)).inv.app K) := by
  intro S La
  dsimp only [canADerived]
  rw [Localization.liftNatTrans_app]
  simp only [Localization.Lifting.iso, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv,
    Functor.isoWhiskerLeft_inv, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc]
  rw [← S.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app, S.mapDerivedCategory.map_id,
    Category.id_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id]

/-- Over `Spec Ω`, `RΓ(Spec Ω, -)` identifies canonically with `S_id.mapDerivedCategory`. -/
def rGammaSpecIsoStalkDerived (Ω : Type u) [Field Ω] [IsSepClosed Ω] :
    (((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
        (A := AddCommGrpCat.{u + 1})).mapDerivedCategory ≅
      Stacks.DerivedFunctor.totalRightDerived
        (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  let S := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
    (A := AddCommGrpCat.{u + 1})
  let Γ := Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
  let W := etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω))
  let hIso : S.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ≅
      Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh :=
    Functor.isoWhiskerRight
      (Stacks.Homology.mapHomotopyCategoryIso (sheafFiberUliftIdIsoGamma.{u, 0} Ω)
        (ComplexShape.up ℤ))
      DerivedCategory.Qh
  have _ : S.mapDerivedCategory.IsRightDerivedFunctor S.mapDerivedCategoryFactorsh.inv W :=
    Functor.isRightDerivedFunctor_of_inverts W S.mapDerivedCategory S.mapDerivedCategoryFactorsh
  Functor.rightDerivedNatIso S.mapDerivedCategory (Stacks.DerivedFunctor.totalRightDerived Γ)
    S.mapDerivedCategoryFactorsh.inv
    ((Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh W) W hIso

/-- **Lemma 2a (Derived `canA` matches the derived unit `η_a^L`)**:
`canADerived a ≫ (a⁻¹ ◁ rGammaSpecIsoStalkDerived.hom)` equals `S_id(η_a^L)` followed by
`etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso a`. -/
lemma canADerived_comp_rGammaSpecIso (a : Spec (.of Ω) ⟶ Spec (.of Ω)) :
    canADerived a ≫
        Functor.whiskerLeft (etaleAbelianDerivedInverseImage.{u, 0} a)
          (rGammaSpecIsoStalkDerived Ω).hom =
      Functor.whiskerRight (etaleAbelianDerivedAdjunction.{u, 0} a).unit
          ((((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
            (A := AddCommGrpCat.{u + 1})).mapDerivedCategory) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (etaleAbelianDerivedInverseImage.{u, 0} a)
          (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} a).hom := by
  let S := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
    (A := AddCommGrpCat.{u + 1})
  let La := etaleAbelianInverseImage.{u, 0} a
  let Ra := etaleAbelianDirectImage.{u, 0} a
  let Γ := Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
  let W := etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω))
  refine Localization.natTrans_ext DerivedCategory.Qh W fun K => ?_
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp, Functor.comp_obj]
  have hcanK : (canADerived a).app (DerivedCategory.Qh.obj K) ≫
      S.mapDerivedCategory.map (La.mapDerivedCategoryFactorsh.hom.app K) =
      S.mapDerivedCategoryFactorsh.hom.app K ≫
        DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory (canA a) (ComplexShape.up ℤ)).app K ≫
          (Functor.mapHomotopyCategoryCompIso (Iso.refl (La ⋙ S)) (ComplexShape.up ℤ)).inv.app K) ≫
        S.mapDerivedCategoryFactorsh.inv.app ((La.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) := by
    apply (cancel_mono (S.mapDerivedCategoryFactorsh.app
      ((La.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)).hom).1
    simpa only [Iso.app_hom, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
      Functor.comp_obj] using canADerived_app_Qh a K
  have hrG_fac : ∀ L : HomotopyCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1})
      (ComplexShape.up ℤ),
      S.mapDerivedCategoryFactorsh.inv.app L ≫
        (rGammaSpecIsoStalkDerived Ω).hom.app (DerivedCategory.Qh.obj L) =
      DerivedCategory.Qh.map ((Stacks.Homology.mapHomotopyCategoryIso
        (sheafFiberUliftIdIsoGamma.{u, 0} Ω) (ComplexShape.up ℤ)).hom.app L) ≫
        ((Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
          DerivedCategory.Qh W).app L := fun L => by
    have _ : S.mapDerivedCategory.IsRightDerivedFunctor S.mapDerivedCategoryFactorsh.inv W :=
      Functor.isRightDerivedFunctor_of_inverts W S.mapDerivedCategory S.mapDerivedCategoryFactorsh
    exact Functor.rightDerivedNatTrans_app S.mapDerivedCategory
      (Stacks.DerivedFunctor.totalRightDerived Γ) S.mapDerivedCategoryFactorsh.inv
      ((Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
        DerivedCategory.Qh W) W
      (Functor.isoWhiskerRight
        (Stacks.Homology.mapHomotopyCategoryIso (sheafFiberUliftIdIsoGamma.{u, 0} Ω)
          (ComplexShape.up ℤ)) DerivedCategory.Qh).hom L
  have hsf_fac : ∀ L : HomotopyCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1})
      (ComplexShape.up ℤ),
      S.mapDerivedCategory.map ((etaleAbelianDerivedDirectImageUnit.{u, 0} a).app L) ≫
        (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} a).hom.app
          (DerivedCategory.Qh.obj L) =
      S.mapDerivedCategoryFactorsh.hom.app ((Ra.mapHomotopyCategory (ComplexShape.up ℤ)).obj L) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso
          (etaleAbelianSheafFiberCompDirectImageIsoGamma.{u, 0} a) (ComplexShape.up ℤ)).hom.app L) ≫
        ((Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
          DerivedCategory.Qh W).app L := fun L => by
    have _ := Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp
      (etaleAbelianPushforwardToDerivedCategory.{u, 0} a) S.mapDerivedCategory
    have hL := Functor.rightDerivedNatTrans_app
      (etaleAbelianDerivedDirectImage.{u, 0} a ⋙ S.mapDerivedCategory)
      (Stacks.DerivedFunctor.totalRightDerived Γ)
      (Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit
        (etaleAbelianPushforwardToDerivedCategory.{u, 0} a) S.mapDerivedCategory)
      ((Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
        DerivedCategory.Qh W) W
      (Stacks.Cohomology.SiteCohomologyPresheaf.mapDerivedCategorySourceIsoOfIso Ra S Γ
        (etaleAbelianSheafFiberCompDirectImageIsoGamma.{u, 0} a)).hom L
    simpa [Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit,
      Stacks.Cohomology.SiteCohomologyPresheaf.mapDerivedCategorySourceIsoOfIso,
      etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso,
      Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedMapDerivedCategoryIsoOfIso,
      Category.assoc] using hL
  -- Postcompose with `(totalRightDerived Γ).map (La.mapDerivedCategoryFactorsh.hom.app K)` (an iso!).
  apply (cancel_mono ((Stacks.DerivedFunctor.totalRightDerived Γ).mapIso
    (La.mapDerivedCategoryFactorsh.app K)).hom).1
  dsimp only [Functor.mapIso_hom, Iso.app_hom]
  rw [Category.assoc, ← (rGammaSpecIsoStalkDerived Ω).hom.naturality, ← Category.assoc,
    hcanK, Category.assoc, Category.assoc]
  dsimp only [Functor.comp_obj]
  rw [hrG_fac]
  rw [Category.assoc, ← (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} a).hom.naturality,
    ← Category.assoc]
  dsimp only [Functor.comp_map, S]
  have hunit :
      (etaleAbelianDerivedAdjunction.{u, 0} a).unit.app (DerivedCategory.Qh.obj K) ≫
        (etaleAbelianDerivedDirectImage.{u, 0} a).map (La.mapDerivedCategoryFactorsh.hom.app K) =
      DerivedCategory.Qh.map
          ((Adjunction.mapHomotopyCategoryAdjunction
            (etaleAbelianInverseImageDirectImageAdj.{u, 0} a) (ComplexShape.up ℤ)).unit.app K) ≫
        (etaleAbelianDerivedDirectImageUnit.{u, 0} a).app
          ((La.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) :=
    Stacks.DerivedFunctor.derivedAdjunction_unit_app
      (etaleAbelianInverseImageDirectImageAdj.{u, 0} a)
      (etaleAbelianDerivedDirectImage.{u, 0} a)
      (etaleAbelianDerivedDirectImageUnit.{u, 0} a)
      Stacks.DerivedFunctor.exists_quasiIso_isKInjective K
  rw [← S.mapDerivedCategory.map_comp_assoc, hunit, S.mapDerivedCategory.map_comp_assoc, hsf_fac]
  have hnat_S := S.mapDerivedCategoryFactorsh.hom.naturality
    ((Adjunction.mapHomotopyCategoryAdjunction
      (etaleAbelianInverseImageDirectImageAdj.{u, 0} a) (ComplexShape.up ℤ)).unit.app K)
  dsimp only [Functor.comp_map] at hnat_S
  rw [reassoc_of% hnat_S]
  simp only [Category.assoc]
  rw [← DerivedCategory.Qh.map_comp_assoc, ← DerivedCategory.Qh.map_comp_assoc]
  -- Pure homotopy-category identity: check degreewise from definition of `canA a`!
  rcases K with ⟨C⟩
  refine congrArg (S.mapDerivedCategoryFactorsh.hom.app _ ≫ ·)
    (congrArg (· ≫ _) (congrArg DerivedCategory.Qh.map
      (congrArg (HomotopyCategory.quotient _ _).map ?_)))
  apply HomologicalComplex.hom_ext
  intro n
  change ((canA a).app (C.X n) ≫ 𝟙 _) ≫
      (sheafFiberUliftIdIsoGamma.{u, 0} Ω).hom.app (La.obj (C.X n)) =
    S.map ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app (C.X n)) ≫
      (etaleAbelianSheafFiberCompDirectImageIsoGamma.{u, 0} a).hom.app (La.obj (C.X n))
  dsimp only [S, La]
  simp only [canA, etaleAbelianSheafFiberCompDirectImageIsoGamma, Iso.trans_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.isoWhiskerLeft_hom, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  have hnat_n :
      ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber.map
          ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app (C.X n)) ≫
        (sheafFiberUliftIdIsoGamma.{u, 0} Ω).hom.app
          ((etaleAbelianDirectImage.{u, 0} a).obj ((etaleAbelianInverseImage.{u, 0} a).obj (C.X n))) =
      (sheafFiberUliftIdIsoGamma.{u, 0} Ω).hom.app (C.X n) ≫
        (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}).map
          ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app (C.X n)) :=
    (sheafFiberUliftIdIsoGamma.{u, 0} Ω).hom.naturality
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app (C.X n))
  exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))).trans
    ((reassoc_of% hnat_n)
      ((etaleAbelianDirectImageCompΓIso.{u, 0} a).hom.app
        ((etaleAbelianInverseImage.{u, 0} a).obj (C.X n)))).symm

/-- Naturality of `mapDerivedCategoryHomologyIso` for `canA a` and `canADerived a`. -/
lemma canA_mapDerivedCategoryHomologyIso (a : Spec (.of Ω) ⟶ Spec (.of Ω))
    (n : ℤ) (K : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1})) :
    (canA a).app ((DerivedCategory.homologyFunctor _ n).obj K) ≫
        (((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
          (A := AddCommGrpCat.{u + 1})).map
          (((etaleAbelianInverseImage.{u, 0} a).mapDerivedCategoryHomologyIso n).inv.app K) ≫
        ((((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
          (A := AddCommGrpCat.{u + 1})).mapDerivedCategoryHomologyIso n).inv.app
            ((etaleAbelianDerivedInverseImage.{u, 0} a).obj K) =
      ((((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
        (A := AddCommGrpCat.{u + 1})).mapDerivedCategoryHomologyIso n).inv.app K ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).map ((canADerived a).app K) :=
  abstract_mapDerivedCategoryHomologyIso_comm
    (etaleAbelianInverseImage.{u, 0} a)
    (((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
      (A := AddCommGrpCat.{u + 1}))
    (((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
      (A := AddCommGrpCat.{u + 1}))
    (canA a) (canADerived a)
    (abstract_liftNatTrans_Qh_app_Q _ _ _ (canA a) (canADerived a) (canADerived_app_Qh a))
    n K

private lemma derivedInverseImageCompIso'_app_Qh {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g)
    (K : HomotopyCategory (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) :
    let Lf := etaleAbelianInverseImage.{u, 0} f
    let Lg := etaleAbelianInverseImage.{u, 0} g
    let Lfg := etaleAbelianInverseImage.{u, 0} fg
    (etaleAbelianDerivedInverseImageCompIso'.{u, 0} f g fg hfg).hom.app (DerivedCategory.Qh.obj K) ≫
        Lf.mapDerivedCategory.map (Lg.mapDerivedCategoryFactorsh.hom.app K) ≫
        Lf.mapDerivedCategoryFactorsh.hom.app ((Lg.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) =
      Lfg.mapDerivedCategoryFactorsh.hom.app K ≫
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory (etaleAbelianInverseImageCompIso'.{u, 0} f g fg hfg).hom
              (ComplexShape.up ℤ)).app K ≫
            (Functor.mapHomotopyCategoryCompIso (Iso.refl (Lg ⋙ Lf)) (ComplexShape.up ℤ)).inv.app K) := by
  intro Lf Lg Lfg
  dsimp only [etaleAbelianDerivedInverseImageCompIso', Localization.liftNatIso]
  rw [Localization.liftNatTrans_app]
  simp only [Localization.Lifting.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
    Functor.isoWhiskerLeft_inv, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Lf.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app, Lf.mapDerivedCategory.map_id,
    Category.id_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id]
  rcases K with ⟨C⟩
  refine congrArg (Lfg.mapDerivedCategoryFactorsh.hom.app _ ≫ ·)
    (congrArg DerivedCategory.Qh.map (congrArg (HomotopyCategory.quotient _ _).map ?_))
  apply HomologicalComplex.hom_ext
  intro m
  simp [Functor.mapHomologicalComplexCompIso]
  exact (Category.comp_id _).symm

/-- Naturality of `mapDerivedCategoryHomologyIso` for `etaleAbelianInverseImageCompIso'`. -/
lemma compIso_mapDerivedCategoryHomologyIso {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g) (n : ℤ)
    (K : DerivedCategory (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    ((etaleAbelianInverseImage.{u, 0} f).mapDerivedCategoryHomologyIso n).inv.app
        ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K) ≫
      (DerivedCategory.homologyFunctor _ n).map
        ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} f g fg hfg).inv.app K) ≫
      ((etaleAbelianInverseImage.{u, 0} fg).mapDerivedCategoryHomologyIso n).hom.app K =
    (etaleAbelianInverseImage.{u, 0} f).map
        (((etaleAbelianInverseImage.{u, 0} g).mapDerivedCategoryHomologyIso n).hom.app K) ≫
      (etaleAbelianInverseImageCompIso'.{u, 0} f g fg hfg).inv.app
        ((DerivedCategory.homologyFunctor _ n).obj K) := by
  let Lf := etaleAbelianInverseImage.{u, 0} f
  let Lg := etaleAbelianInverseImage.{u, 0} g
  let Lfg := etaleAbelianInverseImage.{u, 0} fg
  have h := abstract_mapDerivedCategoryHomologyIso_comm Lg Lf Lfg
    (etaleAbelianInverseImageCompIso'.{u, 0} f g fg hfg).hom
    (etaleAbelianDerivedInverseImageCompIso'.{u, 0} f g fg hfg).hom
    (abstract_liftNatTrans_Qh_app_Q Lg Lf Lfg _ _ (derivedInverseImageCompIso'_app_Qh f g fg hfg))
    n K
  -- Rearrange the isomorphisms in `h`!
  apply (cancel_epi ((etaleAbelianInverseImageCompIso'.{u, 0} f g fg hfg).hom.app
    ((DerivedCategory.homologyFunctor _ n).obj K) ≫
    Lf.map ((Lg.mapDerivedCategoryHomologyIso n).inv.app K))).1
  rw [Category.assoc, Category.assoc]
  have hR : (etaleAbelianInverseImageCompIso'.{u, 0} f g fg hfg).hom.app
        ((DerivedCategory.homologyFunctor _ n).obj K) ≫
      Lf.map ((Lg.mapDerivedCategoryHomologyIso n).inv.app K) ≫
      Lf.map ((Lg.mapDerivedCategoryHomologyIso n).hom.app K) ≫
      (etaleAbelianInverseImageCompIso'.{u, 0} f g fg hfg).inv.app
        ((DerivedCategory.homologyFunctor _ n).obj K) = 𝟙 _ := by
    rw [← Lf.map_comp_assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    rw [Lf.map_id, Category.id_comp, Iso.hom_inv_id_app]
  rw [hR]
  rw [reassoc_of% h, ← (DerivedCategory.homologyFunctor _ n).map_comp_assoc,
    Iso.hom_inv_id_app, (DerivedCategory.homologyFunctor _ n).map_id, Category.id_comp,
    Iso.inv_hom_id_app]
  rfl

/-- Compatibility of `etaleAbelianDerivedInverseImageCompIso'` with `mapDerivedCategorySingleFunctor 0`. -/
lemma compIso_mapDerivedCategorySingleFunctor {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g)
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (etaleAbelianDerivedInverseImage.{u, 0} f).map
        (((etaleAbelianInverseImage.{u, 0} g).mapDerivedCategorySingleFunctor 0).hom.app F) ≫
      (((etaleAbelianInverseImage.{u, 0} f).mapDerivedCategorySingleFunctor 0).hom.app
        ((etaleAbelianInverseImage.{u, 0} g).obj F)) ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((etaleAbelianInverseImageCompIso'.{u, 0} f g fg hfg).inv.app F) =
    (etaleAbelianDerivedInverseImageCompIso'.{u, 0} f g fg hfg).inv.app
        ((DerivedCategory.singleFunctor _ 0).obj F) ≫
      ((etaleAbelianInverseImage.{u, 0} fg).mapDerivedCategorySingleFunctor 0).hom.app F :=
  abstract_compIso_singleFunctor
    (etaleAbelianInverseImage.{u, 0} g)
    (etaleAbelianInverseImage.{u, 0} f)
    (etaleAbelianInverseImage.{u, 0} fg)
    (etaleAbelianInverseImageCompIso'.{u, 0} f g fg hfg)
    (etaleAbelianDerivedInverseImageCompIso'.{u, 0} f g fg hfg)
    (abstract_liftNatTrans_Qh_app_Q _ _ _ _ _ (derivedInverseImageCompIso'_app_Qh f g fg hfg))
    F

/-- The constant-sheaf functor on `Z.smallEtaleTopology` preserves finite limits (since both
`Functor.const` and `presheafToSheaf` preserve finite limits). -/
local instance preservesFiniteLimits_constantSheaf_smallEtale (Z : Scheme.{u}) :
    PreservesFiniteLimits (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  change PreservesFiniteLimits ((Functor.const _) ⋙ presheafToSheaf Z.smallEtaleTopology _)
  infer_instance

/-- The constant-sheaf functor on `Z.smallEtaleTopology` preserves finite colimits (left adjoint
to `Sheaf.Γ`). -/
local instance preservesFiniteColimits_constantSheaf_smallEtale (Z : Scheme.{u}) :
    PreservesFiniteColimits (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  have _ : PreservesColimitsOfSize.{0, 0}
      (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    (constantSheafΓAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1}).leftAdjoint_preservesColimits
  inferInstance

/-- The constant-sheaf functor on `Z.smallEtaleTopology` is additive. -/
local instance additive_constantSheaf_smallEtale (Z : Scheme.{u}) :
    (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Derived global-sections adjunction `const_Z.mapDerivedCategory ⊣ RΓ(Z)` on `Z_étale`. -/
def etaleAbelianDerivedConstantΓAdj (Z : Scheme.{u}) :
    (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}).mapDerivedCategory ⊣
      Stacks.DerivedFunctor.totalRightDerived
        (Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  let Γ := Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}
  Stacks.DerivedFunctor.derivedAdjunction
    (constantSheafΓAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1})
    (Stacks.DerivedFunctor.totalRightDerived Γ)
    ((Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (etaleAbelianQuasiIso.{u, 0} Z))
    Stacks.DerivedFunctor.exists_quasiIso_isKInjective

/-- Lifting `etaleAbelianInverseImageConstantIso i` to derived categories:
`const_X.mapDerivedCategory ⋙ Li⁻¹ ≅ const_Y.mapDerivedCategory`. -/
def etaleAbelianDerivedInverseImageConstantIso {Y X : Scheme.{u}} (i : Y ⟶ X) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).mapDerivedCategory ⋙
        etaleAbelianDerivedInverseImage.{u, 0} i ≅
      (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).mapDerivedCategory :=
  let cX := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
  let Li := etaleAbelianInverseImage.{u, 0} i
  let _ : Localization.Lifting DerivedCategory.Qh
      (HomotopyCategory.quasiIso AddCommGrpCat.{u + 1} (ComplexShape.up ℤ))
      (cX.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (Li.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh))
      (cX.mapDerivedCategory ⋙ Li.mapDerivedCategory) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight cX.mapDerivedCategoryFactorsh Li.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (cX.mapHomotopyCategory (ComplexShape.up ℤ))
        Li.mapDerivedCategoryFactorsh⟩
  Localization.liftNatIso DerivedCategory.Qh
    (HomotopyCategory.quasiIso AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)) _ _ _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomotopyCategoryCompIso (etaleAbelianInverseImageConstantIso.{u, 0} i)
          (ComplexShape.up ℤ)) DerivedCategory.Qh)

private lemma etaleAbelianDerivedInverseImageConstantIso_inv_app_Qh {Y X : Scheme.{u}} (i : Y ⟶ X)
    (M : HomotopyCategory AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)) :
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

private lemma etaleAbelianDerivedInverseImageConstantIso_hom_app_Qh {Y X : Scheme.{u}} (i : Y ⟶ X)
    (M : HomotopyCategory AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)) :
    let cX := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
    let cY := constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}
    let Li := etaleAbelianInverseImage.{u, 0} i
    Li.mapDerivedCategory.map (cX.mapDerivedCategoryFactorsh.inv.app M) ≫
        (etaleAbelianDerivedInverseImageConstantIso i).hom.app (DerivedCategory.Qh.obj M) ≫
        cY.mapDerivedCategoryFactorsh.hom.app M =
      Li.mapDerivedCategoryFactorsh.hom.app ((cX.mapHomotopyCategory _).obj M) ≫
        DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryCompIso (etaleAbelianInverseImageConstantIso.{u, 0} i)
            (ComplexShape.up ℤ)).hom.app M) := by
  intro cX cY Li
  dsimp only [etaleAbelianDerivedInverseImageConstantIso, Localization.liftNatIso]
  rw [Localization.liftNatTrans_app]
  simp only [Localization.Lifting.iso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.assoc]
  rw [← Li.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app, Li.mapDerivedCategory.map_id,
    Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]

/-- Composition compatibility of `etaleAbelianDerivedInverseImageConstantIso` with
`etaleAbelianDerivedInverseImageCompIso'` (derived lift of `etaleAbelianInverseImageConstantIso_comp`). -/
lemma etaleAbelianDerivedInverseImageConstantIso_comp {X Y Z : Scheme.{u}}
    (a : Y ⟶ X) (b : Z ⟶ Y) (ba : Z ⟶ X) (hba : ba = b ≫ a) :
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (etaleAbelianDerivedInverseImageConstantIso a)
        (etaleAbelianDerivedInverseImage.{u, 0} b) ≪≫
      etaleAbelianDerivedInverseImageConstantIso b =
    Functor.isoWhiskerLeft
        (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).mapDerivedCategory
        (etaleAbelianDerivedInverseImageCompIso'.{u, 0} b a ba hba).symm ≪≫
      etaleAbelianDerivedInverseImageConstantIso ba := by
  let cX := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
  let cY := constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}
  let cZ := constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}
  let La := etaleAbelianInverseImage.{u, 0} a
  let Lb := etaleAbelianInverseImage.{u, 0} b
  let Lba := etaleAbelianInverseImage.{u, 0} ba
  refine Iso.ext (Localization.natTrans_ext DerivedCategory.Qh
    (HomotopyCategory.quasiIso AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)) fun M => ?_)
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.id_comp]
  -- Precompose with `Lb.mapDerivedCategory.map (La.mapDerivedCategory.map (cX.factorsh.inv.app M))`
  -- and `Lb.mapDerivedCategory.map (La.factorsh.inv.app _)`, and postcompose with `cZ.factorsh.hom.app M`!
  apply (cancel_epi (Lb.mapDerivedCategory.map (La.mapDerivedCategory.map
    (cX.mapDerivedCategoryFactorsh.app M).inv))).1
  apply (cancel_epi (Lb.mapDerivedCategory.map
    (La.mapDerivedCategoryFactorsh.app ((cX.mapHomotopyCategory _).obj M)).inv)).1
  apply (cancel_mono (cZ.mapDerivedCategoryFactorsh.app M).hom).1
  dsimp only [Iso.app_hom, Iso.app_inv]
  -- Simplify LHS via `etaleAbelianDerivedInverseImageConstantIso_hom_app_Qh` for `a` and `b`.
  have ha := etaleAbelianDerivedInverseImageConstantIso_hom_app_Qh a M
  have hb := etaleAbelianDerivedInverseImageConstantIso_hom_app_Qh b M
  have hba_c := etaleAbelianDerivedInverseImageConstantIso_hom_app_Qh ba M
  have hcomp := derivedInverseImageCompIso'_app_Qh b a ba hba ((cX.mapHomotopyCategory _).obj M)
  -- Move `cY.factorsh.hom.app M` into `Lb.mapDerivedCategory.map` using `ha`.
  have hLHS :
      Lb.mapDerivedCategory.map (La.mapDerivedCategoryFactorsh.inv.app ((cX.mapHomotopyCategory _).obj M)) ≫
        Lb.mapDerivedCategory.map (La.mapDerivedCategory.map (cX.mapDerivedCategoryFactorsh.inv.app M)) ≫
        Lb.mapDerivedCategory.map ((etaleAbelianDerivedInverseImageConstantIso a).hom.app (DerivedCategory.Qh.obj M)) ≫
        (etaleAbelianDerivedInverseImageConstantIso b).hom.app (DerivedCategory.Qh.obj M) ≫
        cZ.mapDerivedCategoryFactorsh.hom.app M =
      Lb.mapDerivedCategoryFactorsh.hom.app
          ((La.mapHomotopyCategory _).obj ((cX.mapHomotopyCategory _).obj M)) ≫
        DerivedCategory.Qh.map
          ((Lb.mapHomotopyCategory _).map
              ((Functor.mapHomotopyCategoryCompIso (etaleAbelianInverseImageConstantIso.{u, 0} a)
                (ComplexShape.up ℤ)).hom.app M) ≫
            (Functor.mapHomotopyCategoryCompIso (etaleAbelianInverseImageConstantIso.{u, 0} b)
              (ComplexShape.up ℤ)).hom.app M) := by
    have h1 :
        La.mapDerivedCategoryFactorsh.inv.app ((cX.mapHomotopyCategory _).obj M) ≫
          La.mapDerivedCategory.map (cX.mapDerivedCategoryFactorsh.inv.app M) ≫
          (etaleAbelianDerivedInverseImageConstantIso a).hom.app (DerivedCategory.Qh.obj M) =
        DerivedCategory.Qh.map
            ((Functor.mapHomotopyCategoryCompIso (etaleAbelianInverseImageConstantIso.{u, 0} a)
              (ComplexShape.up ℤ)).hom.app M) ≫
          cY.mapDerivedCategoryFactorsh.inv.app M := by
      apply (cancel_mono (cY.mapDerivedCategoryFactorsh.app M).hom).1
      dsimp only [Iso.app_hom]
      rw [Category.assoc, Category.assoc, ha, Category.assoc, Iso.inv_hom_id_app]
      dsimp only [Functor.comp_obj, La, cX]
      rw [Category.comp_id, Iso.inv_hom_id_app_assoc]
    rw [← Lb.mapDerivedCategory.map_comp_assoc, ← Lb.mapDerivedCategory.map_comp_assoc,
      Category.assoc, h1, Lb.mapDerivedCategory.map_comp_assoc, hb]
    have hnat_b := Lb.mapDerivedCategoryFactorsh.hom.naturality
      ((Functor.mapHomotopyCategoryCompIso (etaleAbelianInverseImageConstantIso.{u, 0} a)
        (ComplexShape.up ℤ)).hom.app M)
    dsimp only [Functor.comp_map] at hnat_b
    rw [reassoc_of% hnat_b, ← DerivedCategory.Qh.map_comp]
  -- Simplify RHS via `hcomp` and `hba_c`.
  have hRHS :
      Lb.mapDerivedCategory.map (La.mapDerivedCategoryFactorsh.inv.app ((cX.mapHomotopyCategory _).obj M)) ≫
        Lb.mapDerivedCategory.map (La.mapDerivedCategory.map (cX.mapDerivedCategoryFactorsh.inv.app M)) ≫
        (etaleAbelianDerivedInverseImageCompIso'.{u, 0} b a ba hba).inv.app (cX.mapDerivedCategory.obj (DerivedCategory.Qh.obj M)) ≫
        (etaleAbelianDerivedInverseImageConstantIso ba).hom.app (DerivedCategory.Qh.obj M) ≫
        cZ.mapDerivedCategoryFactorsh.hom.app M =
      Lb.mapDerivedCategoryFactorsh.hom.app
          ((La.mapHomotopyCategory _).obj ((cX.mapHomotopyCategory _).obj M)) ≫
        DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryCompIso (Iso.refl (La ⋙ Lb)) (ComplexShape.up ℤ)).hom.app
              ((cX.mapHomotopyCategory _).obj M) ≫
            (NatTrans.mapHomotopyCategory (etaleAbelianInverseImageCompIso'.{u, 0} b a ba hba).inv
              (ComplexShape.up ℤ)).app ((cX.mapHomotopyCategory _).obj M) ≫
            (Functor.mapHomotopyCategoryCompIso (etaleAbelianInverseImageConstantIso.{u, 0} ba)
              (ComplexShape.up ℤ)).hom.app M) := by
    have hnat_c := (etaleAbelianDerivedInverseImageCompIso'.{u, 0} b a ba hba).inv.naturality
      (cX.mapDerivedCategoryFactorsh.inv.app M)
    dsimp only [Functor.comp_map] at hnat_c
    rw [reassoc_of% hnat_c]
    have hcomp_inv :
        Lb.mapDerivedCategory.map (La.mapDerivedCategoryFactorsh.inv.app ((cX.mapHomotopyCategory _).obj M)) ≫
          (etaleAbelianDerivedInverseImageCompIso'.{u, 0} b a ba hba).inv.app
            (DerivedCategory.Qh.obj ((cX.mapHomotopyCategory _).obj M)) ≫
          Lba.mapDerivedCategoryFactorsh.hom.app ((cX.mapHomotopyCategory _).obj M) =
        Lb.mapDerivedCategoryFactorsh.hom.app ((La.mapHomotopyCategory _).obj ((cX.mapHomotopyCategory _).obj M)) ≫
          DerivedCategory.Qh.map
            ((Functor.mapHomotopyCategoryCompIso (Iso.refl (La ⋙ Lb)) (ComplexShape.up ℤ)).hom.app
                ((cX.mapHomotopyCategory _).obj M) ≫
              (NatTrans.mapHomotopyCategory (etaleAbelianInverseImageCompIso'.{u, 0} b a ba hba).inv
                (ComplexShape.up ℤ)).app ((cX.mapHomotopyCategory _).obj M)) := by
      apply (cancel_epi (Lb.mapDerivedCategory.map (La.mapDerivedCategoryFactorsh.app
        ((cX.mapHomotopyCategory _).obj M)).hom)).1
      apply (cancel_epi ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} b a ba hba).app
        (DerivedCategory.Qh.obj ((cX.mapHomotopyCategory _).obj M))).hom).1
      dsimp only [Iso.app_hom, Iso.app_inv]
      have hL :
          (etaleAbelianDerivedInverseImageCompIso'.{u, 0} b a ba hba).hom.app
              (DerivedCategory.Qh.obj ((cX.mapHomotopyCategory _).obj M)) ≫
            Lb.mapDerivedCategory.map (La.mapDerivedCategoryFactorsh.hom.app ((cX.mapHomotopyCategory _).obj M)) ≫
            Lb.mapDerivedCategory.map (La.mapDerivedCategoryFactorsh.inv.app ((cX.mapHomotopyCategory _).obj M)) ≫
            (etaleAbelianDerivedInverseImageCompIso'.{u, 0} b a ba hba).inv.app
              (DerivedCategory.Qh.obj ((cX.mapHomotopyCategory _).obj M)) ≫
            Lba.mapDerivedCategoryFactorsh.hom.app ((cX.mapHomotopyCategory _).obj M) =
          Lba.mapDerivedCategoryFactorsh.hom.app ((cX.mapHomotopyCategory _).obj M) := by
        rw [← Lb.mapDerivedCategory.map_comp_assoc, Iso.hom_inv_id_app]
        dsimp only [Functor.comp_obj]
        rw [Lb.mapDerivedCategory.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
      have hR :
          (etaleAbelianDerivedInverseImageCompIso'.{u, 0} b a ba hba).hom.app
              (DerivedCategory.Qh.obj ((cX.mapHomotopyCategory _).obj M)) ≫
            Lb.mapDerivedCategory.map (La.mapDerivedCategoryFactorsh.hom.app ((cX.mapHomotopyCategory _).obj M)) ≫
            Lb.mapDerivedCategoryFactorsh.hom.app ((La.mapHomotopyCategory _).obj ((cX.mapHomotopyCategory _).obj M)) ≫
            DerivedCategory.Qh.map
              ((Functor.mapHomotopyCategoryCompIso (Iso.refl (La ⋙ Lb)) (ComplexShape.up ℤ)).hom.app
                  ((cX.mapHomotopyCategory _).obj M) ≫
                (NatTrans.mapHomotopyCategory (etaleAbelianInverseImageCompIso'.{u, 0} b a ba hba).inv
                  (ComplexShape.up ℤ)).app ((cX.mapHomotopyCategory _).obj M)) =
          Lba.mapDerivedCategoryFactorsh.hom.app ((cX.mapHomotopyCategory _).obj M) := by
        rw [reassoc_of% hcomp, ← DerivedCategory.Qh.map_comp]
        have hid :
            ((NatTrans.mapHomotopyCategory (etaleAbelianInverseImageCompIso'.{u, 0} b a ba hba).hom
                (ComplexShape.up ℤ)).app ((cX.mapHomotopyCategory _).obj M) ≫
              (Functor.mapHomotopyCategoryCompIso (Iso.refl (La ⋙ Lb)) (ComplexShape.up ℤ)).inv.app
                ((cX.mapHomotopyCategory _).obj M)) ≫
              (Functor.mapHomotopyCategoryCompIso (Iso.refl (La ⋙ Lb)) (ComplexShape.up ℤ)).hom.app
                ((cX.mapHomotopyCategory _).obj M) ≫
              (NatTrans.mapHomotopyCategory (etaleAbelianInverseImageCompIso'.{u, 0} b a ba hba).inv
                (ComplexShape.up ℤ)).app ((cX.mapHomotopyCategory _).obj M) = 𝟙 _ := by
          rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← NatTrans.comp_app,
            ← NatTrans.mapHomotopyCategory_comp, Iso.hom_inv_id, NatTrans.mapHomotopyCategory_id,
            NatTrans.id_app]
        rw [hid, DerivedCategory.Qh.map_id, Category.comp_id]
      simpa only [Category.assoc] using hL.trans hR.symm
    dsimp only [etaleAbelianDerivedInverseImage]
    rw [hba_c]
    dsimp only [Lba, cX]
    rw [reassoc_of% hcomp_inv, ← DerivedCategory.Qh.map_comp, Category.assoc]
  dsimp only [etaleAbelianDerivedInverseImage]
  simp only [Category.id_comp, Category.assoc]
  rw [hLHS, hRHS]
  rcases M with ⟨C⟩
  refine congrArg (Lb.mapDerivedCategoryFactorsh.hom.app _ ≫ ·)
    (congrArg DerivedCategory.Qh.map (congrArg (HomotopyCategory.quotient _ _).map ?_))
  apply HomologicalComplex.hom_ext
  intro n
  change Lb.map ((etaleAbelianInverseImageConstantIso.{u, 0} a).hom.app (C.X n)) ≫
      (etaleAbelianInverseImageConstantIso.{u, 0} b).hom.app (C.X n) =
    𝟙 _ ≫ (etaleAbelianInverseImageCompIso'.{u, 0} b a ba hba).inv.app (cX.obj (C.X n)) ≫
      (etaleAbelianInverseImageConstantIso.{u, 0} ba).hom.app (C.X n)
  rw [Category.id_comp]
  exact etaleAbelianInverseImageConstantIso_comp.{u, 0} a b ba hba (C.X n)

/-- Derived direct-image global-sections comparison `Ri_* ⋙ RΓ(X) ≅ RΓ(Y)`, defined as the
conjugate of `etaleAbelianDerivedInverseImageConstantIso i` under the derived `const ⊣ RΓ` and
`i⁻¹ ⊣ Ri_*` adjunctions. -/
def rGammaCompDerivedDirectImageIso {Y X : Scheme.{u}} (i : Y ⟶ X) :
    etaleAbelianDerivedDirectImage.{u, 0} i ⋙
        Stacks.DerivedFunctor.totalRightDerived
          (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}) ≅
      Stacks.DerivedFunctor.totalRightDerived
        (Sheaf.Γ Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  (conjugateIsoEquiv
    (etaleAbelianDerivedConstantΓAdj Y)
    ((etaleAbelianDerivedConstantΓAdj X).comp (etaleAbelianDerivedAdjunction.{u, 0} i))
    (etaleAbelianDerivedInverseImageConstantIso i)).symm

/-- Composition compatibility of `rGammaCompDerivedDirectImageIso` with
`etaleAbelianDerivedDirectImageCompIso'`, obtained by taking conjugates of
`etaleAbelianDerivedInverseImageConstantIso_comp`. -/
lemma rGammaCompDerivedDirectImageIso_comp {X Y Z : Scheme.{u}}
    (a : Y ⟶ X) (b : Z ⟶ Y) (ba : Z ⟶ X) (hba : ba = b ≫ a) :
    Functor.isoWhiskerRight (etaleAbelianDerivedDirectImageCompIso'.{u, 0} b a ba hba).symm
        (Stacks.DerivedFunctor.totalRightDerived
          (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1})) ≪≫
      rGammaCompDerivedDirectImageIso ba =
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (etaleAbelianDerivedDirectImage.{u, 0} b)
        (rGammaCompDerivedDirectImageIso a) ≪≫
      rGammaCompDerivedDirectImageIso b :=
  abstract_conjugateIso_comp
    (etaleAbelianDerivedConstantΓAdj X)
    (etaleAbelianDerivedConstantΓAdj Y)
    (etaleAbelianDerivedConstantΓAdj Z)
    (etaleAbelianDerivedAdjunction.{u, 0} a)
    (etaleAbelianDerivedAdjunction.{u, 0} b)
    (etaleAbelianDerivedAdjunction.{u, 0} ba)
    (etaleAbelianDerivedInverseImageConstantIso a)
    (etaleAbelianDerivedInverseImageConstantIso b)
    (etaleAbelianDerivedInverseImageConstantIso ba)
    (etaleAbelianDerivedInverseImageCompIso'.{u, 0} b a ba hba)
    (etaleAbelianDerivedInverseImageConstantIso_comp a b ba hba)

/-- Underived conjugate identification: the conjugate of `etaleAbelianInverseImageConstantIso i`
under `constantSheafΓAdj Y` and `(constantSheafΓAdj X).comp (etaleAbelianInverseImageDirectImageAdj i)`
is `(etaleAbelianDirectImageCompΓIso i).symm`. -/
private lemma conjugate_etaleAbelianInverseImageConstantIso {Y X : Scheme.{u}} (i : Y ⟶ X) :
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
  -- Evaluate both sides via `Sheaf.ΓNatIsoSheafSections` at `terminalIsTerminal` of `X.Etale`.
  let hTX : IsTerminal (⊤_ X.Etale) := terminalIsTerminal
  let isoX := Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1} hTX
  let isoY := Sheaf.ΓNatIsoSheafSections Y.smallEtaleTopology AddCommGrpCat.{u + 1}
    (isTerminalSmallEtaleBaseChangeObj i hTX)
  apply (cancel_mono (isoX.app ((etaleAbelianDirectImage.{u, 0} i).obj
    ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A))).hom).1
  dsimp only [Iso.app_hom]
  -- Simplify RHS using definition of `etaleAbelianDirectImageCompΓIso` and `unit_rightAdjointUniq_hom_app`.
  have hR_iso : (etaleAbelianDirectImageCompΓIso.{u, 0} i).inv.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) ≫
      isoX.hom.app ((etaleAbelianDirectImage.{u, 0} i).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)) =
      isoY.hom.app ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) :=
    (Category.assoc _ _ _).trans
      ((congrArg (isoY.hom.app _ ≫ ·) (Iso.inv_hom_id_app isoX _)).trans
        (Category.comp_id _))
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

/-- Identification of `etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso f'` with
`rGammaSpecIsoStalkDerived` followed by `rGammaCompDerivedDirectImageIso f'`. -/
lemma stalkDerivedDirectImageIso_eq_rGammaComp {X' : Scheme.{u}} (f' : X' ⟶ Spec (.of Ω)) :
    etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f' =
      Functor.isoWhiskerLeft (etaleAbelianDerivedDirectImage.{u, 0} f')
          (rGammaSpecIsoStalkDerived Ω) ≪≫
        rGammaCompDerivedDirectImageIso f' := by
  let S := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
    (A := AddCommGrpCat.{u + 1})
  let ΓΩ := Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
  let ΓX := Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}
  let W := etaleAbelianQuasiIso.{u, 0} X'
  let Fh := etaleAbelianPushforwardToDerivedCategory.{u, 0} f'
  have _ : (etaleAbelianDerivedDirectImage.{u, 0} f' ⋙ S.mapDerivedCategory).IsRightDerivedFunctor
      (Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit Fh S.mapDerivedCategory) W :=
    Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp Fh
      S.mapDerivedCategory
  refine Iso.ext (Functor.rightDerived_ext
    (etaleAbelianDerivedDirectImage.{u, 0} f' ⋙ S.mapDerivedCategory)
    (Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit Fh S.mapDerivedCategory) W _ _ _ ?_)
  refine NatTrans.ext (funext fun K => ?_)
  have hLHS := Functor.rightDerivedNatTrans_app
    (etaleAbelianDerivedDirectImage.{u, 0} f' ⋙ S.mapDerivedCategory)
    (Stacks.DerivedFunctor.totalRightDerived ΓX)
    (Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit Fh S.mapDerivedCategory)
    ((ΓX.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh W) W
    (Stacks.Cohomology.SiteCohomologyPresheaf.mapDerivedCategorySourceIsoOfIso
      (etaleAbelianDirectImage.{u, 0} f') S ΓX
      (etaleAbelianSheafFiberCompDirectImageIsoGamma.{u, 0} f')).hom K
  have hRHS_unit := abstract_derivedConjugate_unit
    (constantSheafΓAdj (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (etaleAbelianInverseImageDirectImageAdj.{u, 0} f')
    (constantSheafΓAdj X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (Stacks.DerivedFunctor.totalRightDerived ΓΩ)
    ((ΓΩ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω))))
    Stacks.DerivedFunctor.exists_quasiIso_isKInjective
    (etaleAbelianDerivedDirectImage.{u, 0} f')
    (etaleAbelianDerivedDirectImageUnit.{u, 0} f')
    (Stacks.DerivedFunctor.totalRightDerived ΓX)
    ((ΓX.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh W)
    Stacks.DerivedFunctor.exists_quasiIso_isKInjective
    (etaleAbelianInverseImageConstantIso.{u, 0} f')
    (etaleAbelianDirectImageCompΓIso.{u, 0} f')
    (conjugate_etaleAbelianInverseImageConstantIso f')
    (etaleAbelianDerivedInverseImageConstantIso f')
    (etaleAbelianDerivedInverseImageConstantIso_inv_app_Qh f')
    K
  have _ : S.mapDerivedCategory.IsRightDerivedFunctor S.mapDerivedCategoryFactorsh.inv
      (etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω))) :=
    Functor.isRightDerivedFunctor_of_inverts (etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω)))
      S.mapDerivedCategory S.mapDerivedCategoryFactorsh
  have hSpec_fac := Functor.rightDerivedNatTrans_app S.mapDerivedCategory
    (Stacks.DerivedFunctor.totalRightDerived ΓΩ) S.mapDerivedCategoryFactorsh.inv
    ((ΓΩ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω))))
    (etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω)))
    (Functor.isoWhiskerRight
      (Stacks.Homology.mapHomotopyCategoryIso (sheafFiberUliftIdIsoGamma.{u, 0} Ω)
        (ComplexShape.up ℤ)) DerivedCategory.Qh).hom
    ((etaleAbelianDirectImage.{u, 0} f').mapHomotopyCategory (ComplexShape.up ℤ) |>.obj K)
  -- Match LHS and RHS!
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.comp_obj]
  change (Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit Fh S.mapDerivedCategory).app K ≫
      (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.app (DerivedCategory.Qh.obj K) =
    (Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit Fh S.mapDerivedCategory).app K ≫
      (rGammaSpecIsoStalkDerived Ω).hom.app ((etaleAbelianDerivedDirectImage.{u, 0} f').obj (DerivedCategory.Qh.obj K)) ≫
      (rGammaCompDerivedDirectImageIso f').hom.app (DerivedCategory.Qh.obj K)
  dsimp only [etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso,
    Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedMapDerivedCategoryIsoOfIso,
    Functor.rightDerivedNatIso]
  rw [hLHS]
  simp only [Stacks.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit_app,
    Stacks.Cohomology.SiteCohomologyPresheaf.mapDerivedCategorySourceIsoOfIso, Iso.trans_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc]
  dsimp only [S, Functor.comp_obj]
  rw [(rGammaSpecIsoStalkDerived Ω).hom.naturality_assoc]
  have hSpec_fac' :
      (rGammaSpecIsoStalkDerived Ω).hom.app
          (DerivedCategory.Qh.obj (((etaleAbelianDirectImage.{u, 0} f').mapHomotopyCategory _).obj K)) =
        S.mapDerivedCategoryFactorsh.hom.app (((etaleAbelianDirectImage.{u, 0} f').mapHomotopyCategory _).obj K) ≫
        DerivedCategory.Qh.map ((Stacks.Homology.mapHomotopyCategoryIso
          (sheafFiberUliftIdIsoGamma.{u, 0} Ω) (ComplexShape.up ℤ)).hom.app
          (((etaleAbelianDirectImage.{u, 0} f').mapHomotopyCategory _).obj K)) ≫
        ((ΓΩ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
          DerivedCategory.Qh (etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω)))).app
          (((etaleAbelianDirectImage.{u, 0} f').mapHomotopyCategory _).obj K) := by
    apply (cancel_epi (S.mapDerivedCategoryFactorsh.app
      (((etaleAbelianDirectImage.{u, 0} f').mapHomotopyCategory _).obj K)).inv).1
    dsimp only [Iso.app_inv]
    rw [Iso.inv_hom_id_app_assoc]
    exact hSpec_fac
  dsimp only [Fh, etaleAbelianPushforwardToDerivedCategory, Functor.comp_obj]
  have hRHS_unit' :
      ((ΓΩ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
          DerivedCategory.Qh (etaleAbelianQuasiIso.{u, 0} (Spec (.of Ω)))).app
          (((etaleAbelianDirectImage.{u, 0} f').mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        (Stacks.DerivedFunctor.totalRightDerived
          (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1})).map
          ((Fh.totalRightDerivedUnit DerivedCategory.Qh
            (HomotopyCategory.quasiIso (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})
              (ComplexShape.up ℤ))).app K) ≫
        (rGammaCompDerivedDirectImageIso f').hom.app (DerivedCategory.Qh.obj K) =
      DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryCompIso
            (etaleAbelianDirectImageCompΓIso.{u, 0} f') (ComplexShape.up ℤ)).hom.app K) ≫
        ((ΓX.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
          DerivedCategory.Qh W).app K := hRHS_unit
  rw [hSpec_fac']
  simp only [Category.assoc]
  rw [hRHS_unit', ← DerivedCategory.Qh.map_comp_assoc]
  rcases K with ⟨C⟩
  refine congrArg (S.mapDerivedCategoryFactorsh.hom.app _ ≫ ·)
    (congrArg (· ≫ _) (congrArg DerivedCategory.Qh.map
      (congrArg (HomotopyCategory.quotient _ _).map ?_)))
  apply HomologicalComplex.hom_ext
  intro n
  change (etaleAbelianSheafFiberCompDirectImageIsoGamma.{u, 0} f').hom.app (C.X n) =
    (sheafFiberUliftIdIsoGamma.{u, 0} Ω).hom.app
        ((etaleAbelianDirectImage.{u, 0} f').obj (C.X n)) ≫
      (etaleAbelianDirectImageCompΓIso.{u, 0} f').hom.app (C.X n)
  rfl

/-- **Lemma 3 (Coherence of `etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso` with
`etaleAbelianDerivedDirectImageCompIso'`)**:
immediate consequence of `stalkDerivedDirectImageIso_eq_rGammaComp` and
`rGammaCompDerivedDirectImageIso_comp`. -/
lemma stalkDerivedDirectImageIso_comp_coherence
    {X' : Scheme.{u}} (f' : X' ⟶ Spec (.of Ω)) (a : Spec (.of Ω) ⟶ Spec (.of Ω))
    (ã : X' ⟶ X') (P : X' ⟶ Spec (.of Ω)) (hP₁ : P = ã ≫ f') (hP₂ : P = f' ≫ a)
    (L : DerivedCategory (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    (((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
        (A := AddCommGrpCat.{u + 1})).mapDerivedCategory.map
      ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} ã f' P hP₁).inv.app L ≫
        (etaleAbelianDerivedDirectImageCompIso'.{u, 0} f' a P hP₂).hom.app L) ≫
    (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} a).hom.app
      ((etaleAbelianDerivedDirectImage.{u, 0} f').obj L) ≫
    (rGammaSpecIsoStalkDerived Ω).inv.app
      ((etaleAbelianDerivedDirectImage.{u, 0} f').obj L) ≫
    (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.app L =
    (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.app
      ((etaleAbelianDerivedDirectImage.{u, 0} ã).obj L) ≫
    (rGammaCompDerivedDirectImageIso ã).hom.app L := by
  rw [stalkDerivedDirectImageIso_eq_rGammaComp a, stalkDerivedDirectImageIso_eq_rGammaComp f']
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.assoc]
  have hnat := (rGammaSpecIsoStalkDerived Ω).hom.naturality
    ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} ã f' P hP₁).inv.app L ≫
      (etaleAbelianDerivedDirectImageCompIso'.{u, 0} f' a P hP₂).hom.app L)
  dsimp only [Functor.comp_obj] at hnat
  rw [reassoc_of% hnat]
  have h1 := congrArg (fun e => e.hom.app L) (rGammaCompDerivedDirectImageIso_comp f' ã P hP₁)
  have h2 := congrArg (fun e => e.hom.app L) (rGammaCompDerivedDirectImageIso_comp a f' P hP₂)
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] at h1 h2
  rw [← Category.assoc ((rGammaSpecIsoStalkDerived Ω).inv.app _), Iso.inv_hom_id_app,
    Category.id_comp]
  have h2' : (Stacks.DerivedFunctor.totalRightDerived
        (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1})).map
        ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} f' a P hP₂).hom.app L) ≫
      (rGammaCompDerivedDirectImageIso a).hom.app ((etaleAbelianDerivedDirectImage.{u, 0} f').obj L) ≫
      (rGammaCompDerivedDirectImageIso f').hom.app L =
      (rGammaCompDerivedDirectImageIso P).hom.app L := by
    rw [← h2, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      (Stacks.DerivedFunctor.totalRightDerived _).map_id, Category.id_comp]
  rw [Functor.map_comp, Category.assoc, h2', h1]

end DerivedEquivariance

end SimplyBranched.Conductors.Kisin
