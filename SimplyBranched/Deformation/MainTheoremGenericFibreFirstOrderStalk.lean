/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.GoodLocusBridge
public import SimplyBranched.Deformation.MainTheoremGenericFibreBase
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderAbs

/-! # Stalk-level first-order naive cotangent comparison

Concrete `π, z` stalk comparison (`conormalBaseMap`, `trivTensorBaseMap`, `L_u_0`, `L_u_0_comp_g`,
`L_u_negOne`, `L_u`, `conormalδ`, `toStalkExt`, `algebraSquareZero_stalk_extClass`,
`extOneToBaseΩ_stalk_eq`, `firstOrder_conormal_diff_eq`, `L_u_0_tensorDifferential`,
`conormalBaseMap_L_u_negOne_eq`, and `trivTensorBaseMap_td_var`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  SimplyBranched.Deformation SimplyBranched.CurveCover
open DerivedCategory (singleFunctor)
open HomologicalComplex (double doubleXIso₀ doubleXIso₁ mkHomFromDouble_f₁ from_double_hom_ext
  singleObjXSelf comp_f)
open AlgebraicGeometry.RingedSpaceThickening (conormalExtClass_sub AlgebraSquareZeroExtension
  inverseImageBaseRing structureRingMap naiveCotangentCompComplexMap
  relativeNaiveCotangentObjMap baseInverseImageRingMap baseInverseImageRingMap_comp)
open AlgebraicGeometry.RingedSpaceThickening.NaiveCotangentTwoTerm (ofDoubleNegOne
  conormalExtClass_ofDouble_eq_zero_iff)
open AlgebraicGeometry.RingedSpaceThickening.PresentedSquareZeroExtension (naiveCotangentIso)
open AlgebraicGeometry.SheafOfModules (stalkMap_germ)
open Stacks.Sites.Conormal (tensorDifferential conormalSequence_g_differential)
open Stacks.Sites.FreeAlgebra (freeAlgebraSheafVariable underlyingPresheaf canonicalPresentation)
open Stacks.Sheaves.RingedSpaceDifferentials (inverseImageSheaf universalDerivation)
open SemilinearStalk (commStalkRingEquiv)

universe u

namespace SimplyBranched.Deformation

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] CategoryTheory.sheafCompose

/-! ### Stalk comparison, inverse of `naiveCotangentComplexComparison`, and lift -/

section StalkComparison

section BaseRestrictionMaps

set_option backward.isDefEq.respectTransparency false in
/-- Ringed-space level canonical base-restriction morphism on the tensor differentials sheaf. -/
def trivTensorBaseMap_rs {X Y S : RingedSpace.{u, u}} (h₀ : X ⟶ Y) (j₀ : Y ⟶ S) :
    (presSeq (inverseImageBaseRing (h₀ ≫ j₀)) X.sheaf (structureRingMap (h₀ ≫ j₀))
      (underlyingPresheaf (siteTop X.carrier) X.sheaf) (𝟙 _)).X₂ ⟶
    (ringedSpaceCanSeq h₀).X₂ :=
  trivTensorBaseMapAbs (siteTop X.carrier)
    (inverseImageBaseRing (h₀ ≫ j₀)) (inverseImageSheaf h₀) X.sheaf
    (structureRingMap (h₀ ≫ j₀))
    (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀)
    (baseInverseImageRingMap h₀ j₀) (baseInverseImageRingMap_comp h₀ j₀).symm

variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)

set_option backward.isDefEq.respectTransparency false in
/-- Canonical base-restriction morphism on the canonical conormal sheaf for `h₀ ≫ j₀ ⟶ h₀`. -/
abbrev conormalBaseMap :=
  conormalBaseMapAbs (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier)
    (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (inverseImageSheaf (trivH₀ π))
    (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    (structureRingMap (trivH₀ π ≫ trivJ₀ K D))
    (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap (trivH₀ π))
    (baseInverseImageRingMap (trivH₀ π) (trivJ₀ K D))
    (baseInverseImageRingMap_comp (trivH₀ π) (trivJ₀ K D)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Canonical base-restriction morphism on the tensor differentials sheaf for `h₀ ≫ j₀ ⟶ h₀`. -/
abbrev trivTensorBaseMap := trivTensorBaseMap_rs (trivH₀ π) (trivJ₀ K D)

end BaseRestrictionMaps

section FirstOrderStalkSetup

private lemma conormal_g_comp_td {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B)
    [Presheaf.IsLocallySurjective J (canonicalPresentation J R B a).hom]
    (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))
    (φ : (Stacks.Sites.Conormal.conormalSequence.{u, u, u, u} J R
      (Stacks.Sites.FreeAlgebra.freeAlgebraSheaf J R (underlyingPresheaf J B)) B
      (Stacks.Sites.FreeAlgebra.freeAlgebraSheafCoefficientMap J R (underlyingPresheaf J B))
      (canonicalPresentation J R B a)).X₃ ⟶ M)
    (U : Cᵒᵖ) (s : B.obj.obj U) (d : B.obj.obj U → M.val.obj U)
    (hφ : ∀ y : (Stacks.Sites.FreeAlgebra.freeAlgebraSheaf J R (underlyingPresheaf J B)).obj.obj U,
      (φ.val.app U).hom (Stacks.Sites.Conormal.quotientDifferential.{u, u, u, u} J R
        (Stacks.Sites.FreeAlgebra.freeAlgebraSheaf J R (underlyingPresheaf J B)) B
        (Stacks.Sites.FreeAlgebra.freeAlgebraSheafCoefficientMap J R (underlyingPresheaf J B))
        (canonicalPresentation J R B a) U (Ideal.Quotient.mk _ y)) =
      d (((canonicalPresentation J R B a).hom.app U).hom y)) :
    (((Stacks.Sites.Conormal.conormalSequence.{u, u, u, u} J R
      (Stacks.Sites.FreeAlgebra.freeAlgebraSheaf J R (underlyingPresheaf J B)) B
      (Stacks.Sites.FreeAlgebra.freeAlgebraSheafCoefficientMap J R (underlyingPresheaf J B))
      (canonicalPresentation J R B a)).g ≫ φ).val.app U).hom
      (tensorDifferential.{u, u, u, u} J R
        (Stacks.Sites.FreeAlgebra.freeAlgebraSheaf J R (underlyingPresheaf J B)) B
        (Stacks.Sites.FreeAlgebra.freeAlgebraSheafCoefficientMap J R (underlyingPresheaf J B))
        (canonicalPresentation J R B a) U
        ((freeAlgebraSheafVariable J R (underlyingPresheaf J B)).app U s)) = d s := by
  have h1 := congrArg (φ.val.app U).hom (conormalSequence_g_differential.{u, u, u, u} J R
    (Stacks.Sites.FreeAlgebra.freeAlgebraSheaf J R (underlyingPresheaf J B)) B
    (Stacks.Sites.FreeAlgebra.freeAlgebraSheafCoefficientMap J R (underlyingPresheaf J B))
    (canonicalPresentation J R B a) U
    ((freeAlgebraSheafVariable J R (underlyingPresheaf J B)).app U s))
  have h2 := hφ ((freeAlgebraSheafVariable J R (underlyingPresheaf J B)).app U s)
  have h3 := congrArg d (congrArg (fun τ : _ ⟶ underlyingPresheaf J B => τ.app U s)
    (Stacks.SheafOfModules.freeAlgebraSheafVariable_comp_canonicalPresentation J R B a))
  exact (h1.trans h2).trans h3

private lemma stalkMap_germ_eq {X : TopCat.{u}} (B : Sheaf (siteTop X) CommRingCat.{u})
    {M N : SheafOfModules.{u} (tenRing B)} (φ : M ⟶ N) (x : X) (U : Opens X) (hx : x ∈ U)
    (s : M.val.presheaf.obj (op U)) (y : N.val.presheaf.obj (op U))
    (h : (φ.val.app (op U)).hom s = y) :
    ((stalkF B x).map φ).hom ((modGerm M U x hx).hom s) = (modGerm N U x hx).hom y :=
  (stalkMap_germ (tenRing B) x φ U hx s).trans (congrArg (modGerm N U x hx).hom h)

set_option backward.isDefEq.respectTransparency false in
private lemma canStalk_g_comp_x3_sch {X : Scheme.{u}} {Y : RingedSpace.{u, u}} (h₀ : X.toRingedSpace ⟶ Y)
    (x : X.carrier) (U : Opens X.carrier) (hx : x ∈ U) (s : X.sheaf.obj.obj (op U)) :
    ((stalkF X.sheaf x).map ((ringedSpaceCanSeq h₀).g ≫ canonicalConormalX3ToDifferentials h₀)).hom
      (canStalkGermTd (inverseImageSheaf h₀) X.sheaf
        (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀) x U hx s) =
      (modGerm (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h₀) U x hx).hom
        ((universalDerivation h₀).d s) :=
  stalkMap_germ_eq X.sheaf ((ringedSpaceCanSeq h₀).g ≫ canonicalConormalX3ToDifferentials h₀) x U hx _
    ((universalDerivation h₀).d s)
    (conormal_g_comp_td (siteTop X.carrier) (inverseImageSheaf h₀) X.sheaf
      (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀)
      (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h₀)
      (canonicalConormalX3ToDifferentials h₀) (op U) s (universalDerivation h₀).d
      (canonicalConormalX3ToDifferentials_quotientDifferential h₀ (op U)))

private lemma comp_comp_map_sub_comp {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    [Preadditive 𝒜] [Preadditive ℬ] (F : 𝒜 ⥤ ℬ) [F.Additive]
    {W X₀ Z : ℬ} {A B : 𝒜} (l₀ : W ⟶ X₀) (l₁ : X₀ ⟶ F.obj A) (r : F.obj B ⟶ Z)
    (f g : A ⟶ B) :
    l₀ ≫ l₁ ≫ F.map (f - g) ≫ r = l₀ ≫ l₁ ≫ F.map f ≫ r - l₀ ≫ l₁ ≫ F.map g ≫ r := by
  rw [F.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub]

private lemma single_map_inv_comp_singleFunctor {𝒜 𝒟 : Type*} [Category* 𝒜] [Category* 𝒟]
    [Abelian 𝒜] [Abelian 𝒟]
    (F : 𝒜 ⥤ 𝒟) [F.Additive] (M : 𝒜) :
    F.map (singleObjXSelf upC 0 M).inv ≫ ((F.mapCochainComplexSingleFunctor 0).hom.app M).f 0 =
      (singleObjXSelf upC 0 (F.obj M)).inv := by
  dsimp only [Functor.mapCochainComplexSingleFunctor, HomologicalComplex.singleMapHomologicalComplex,
    singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq, eqToIso.inv, NatIso.ofComponents]
  simp only [dite_true, eqToHom_map, eqToHom_trans]

private lemma comp_comp_lsmul {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (g : N ⟶ ModuleCat.of R R) (r : R) :
    f ≫ g ≫ ModuleCat.ofHom (LinearMap.lsmul R R r) = r • (f ≫ g) := by
  apply ModuleCat.hom_ext; ext x; rfl

set_option backward.isDefEq.respectTransparency false in
private lemma hchain_sch {X : Scheme.{u}} {Y : RingedSpace.{u, u}} (h₀ : X.toRingedSpace ⟶ Y)
    {𝒟 : Type*} [Category* 𝒟] [Abelian 𝒟]
    (F : SheafOfModules.{u} (tenRing X.sheaf) ⥤ 𝒟) [F.Additive]
    (S_u : ShortComplex 𝒟)
    (isoCot : F.obj (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h₀) ≅ S_u.X₃)
    (L_neg : F.obj (ringedSpaceCanSeq h₀).X₁ ⟶ S_u.X₁)
    (L_0 : F.obj (ringedSpaceCanSeq h₀).X₂ ⟶ S_u.X₂)
    (hlf : L_neg ≫ S_u.f = F.map (ringedSpaceCanSeq h₀).f ≫ L_0)
    (hlg : L_0 ≫ S_u.g = F.map ((ringedSpaceCanSeq h₀).g ≫ canonicalConormalX3ToDifferentials h₀) ≫ isoCot.hom) :
    (mapCanonDoubleIso (siteTop X.toRingedSpace.carrier) (inverseImageSheaf h₀) X.toRingedSpace.sheaf
        (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀) F).hom ≫
      (F.mapHomologicalComplex upC).map (nlChainToSingleZero h₀) ≫
      (F.mapCochainComplexSingleFunctor 0).hom.app _ ≫
      (HomologicalComplex.single 𝒟 upC 0).map isoCot.hom =
    mkDoubleHom L_neg L_0 hlf.symm ≫ mkHomToSingle S_u.g S_u.zero := by
  let J := siteTop X.toRingedSpace.carrier; let R₁ := inverseImageSheaf h₀
  let B_tot := X.toRingedSpace.sheaf
  let a₁ := Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀
  apply from_double_hom_ext
  · exact (HomologicalComplex.isZero_single_obj_X upC 0 _ (-1) (by decide)).eq_of_tgt _ _
  · have hc0 : eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_zero.{u, u, u, u} J R₁ B_tot a₁).symm ≫
        (doubleXIso₁ (ringedSpaceCanSeq h₀).f ComplexShape.upIntRelNegOneZero (by decide)).hom = 𝟙 _ := by
      dsimp only [doubleXIso₁, eqToIso.hom, Stacks.SheafOfModules.naiveCotangentComplex]
      exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    have hs0 := single_map_inv_comp_singleFunctor F
      (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h₀)
    have hL₀ : ((mapCanonDoubleIso J R₁ B_tot a₁ F).hom ≫ (F.mapHomologicalComplex upC).map
          (nlChainToSingleZero h₀) ≫ (F.mapCochainComplexSingleFunctor 0).hom.app _ ≫
          (HomologicalComplex.single 𝒟 upC 0).map isoCot.hom).f 0 =
        (doubleXIso₁ (F.map (ringedSpaceCanSeq h₀).f) upRel (by decide)).hom ≫
          (F.map ((ringedSpaceCanSeq h₀).g ≫ canonicalConormalX3ToDifferentials h₀) ≫ isoCot.hom) ≫
          (singleObjXSelf upC 0 _).inv := by
      dsimp only [mapCanonDoubleIso]
      rw [comp_f, comp_f, comp_f, mapTwoTermIso_hom_f₁, Functor.mapHomologicalComplex_map_f, nlChainToSingleZero_f_zero,
        ← Category.assoc (ringedSpaceCanSeq h₀).g, Category.assoc, F.map_comp_assoc, ← F.map_comp_assoc, hc0,
        CategoryTheory.Functor.map_id, Category.id_comp, F.map_comp_assoc,
        ← Category.assoc (F.map (singleObjXSelf upC 0 _).inv), hs0,
        HomologicalComplex.single_map_f_self _ 0 isoCot.hom, Iso.inv_hom_id_assoc,
        ← Category.assoc (F.map ((ringedSpaceCanSeq h₀).g ≫ canonicalConormalX3ToDifferentials h₀))]
    have hR₀ : (mkDoubleHom L_neg L_0 hlf.symm ≫ mkHomToSingle S_u.g S_u.zero).f 0 =
        (doubleXIso₁ (F.map (ringedSpaceCanSeq h₀).f) upRel (by decide)).hom ≫
          (L_0 ≫ S_u.g) ≫ (singleObjXSelf upC 0 _).inv := by
      dsimp only [mkHomToSingle]
      rw [comp_f, mkDoubleHom_f_zero, mkHomFromDouble_f₁, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← Category.assoc L_0]
    exact hL₀.trans (Eq.trans (congrArg (fun m => (doubleXIso₁ (F.map (ringedSpaceCanSeq h₀).f) upRel (by decide)).hom ≫
      m ≫ (singleObjXSelf upC 0 _).inv) hlg.symm) hR₀.symm)

set_option backward.isDefEq.respectTransparency false in
private lemma extOneToBaseΩ_stalk_derived_sch
    {X : Scheme.{u}} {Y S : RingedSpace.{u, u}} (h₀ : X.toRingedSpace ⟶ Y) (j₀ : Y ⟶ S)
    {𝒟 : Type*} [Category* 𝒟] [Abelian 𝒟] [HasExt.{u} 𝒟]
    (F : SheafOfModules.{u} (tenRing X.sheaf) ⥤ 𝒟) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F]
    {G_sh : SheafOfModules.{u} (tenRing X.sheaf)} (S_u : ShortComplex 𝒟) (hS_u : S_u.ShortExact) (G_tgt : 𝒟)
    (ext_sh : (singleFunctor _ 0).obj (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h₀) ⟶
      ((singleFunctor _ 0).obj G_sh)⟦(1 : ℤ)⟧)
    (isoCot : F.obj (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h₀) ≅ S_u.X₃)
    (isoG : F.obj G_sh ⟶ G_tgt)
    (L_neg : F.obj (ringedSpaceCanSeq h₀).X₁ ⟶ S_u.X₁)
    (L_0 : F.obj (ringedSpaceCanSeq h₀).X₂ ⟶ S_u.X₂)
    (hlf : L_neg ≫ S_u.f = F.map (ringedSpaceCanSeq h₀).f ≫ L_0)
    (hlg : L_0 ≫ S_u.g = F.map ((ringedSpaceCanSeq h₀).g ≫ canonicalConormalX3ToDifferentials h₀) ≫ isoCot.hom)
    (φ_ext : S_u.X₁ ⟶ G_tgt)
    (m_tgt : F.obj (presSeq (inverseImageBaseRing (h₀ ≫ j₀)) X.toRingedSpace.sheaf (structureRingMap (h₀ ≫ j₀))
      (underlyingPresheaf (siteTop X.toRingedSpace.carrier) X.toRingedSpace.sheaf) (𝟙 _)).X₁ ⟶ G_tgt)
    (hm : F.map (conormalBaseMapAbs (siteTop X.toRingedSpace.carrier) (inverseImageBaseRing (h₀ ≫ j₀))
      (inverseImageSheaf h₀) X.toRingedSpace.sheaf (structureRingMap (h₀ ≫ j₀))
      (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀)
      (baseInverseImageRingMap h₀ j₀) (baseInverseImageRingMap_comp h₀ j₀).symm) ≫ L_neg ≫ φ_ext = m_tgt)
    (hExt_hom : ((singleFunctor 𝒟 0).map isoCot.inv ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h₀) ≫
        F.mapDerivedCategory.map ext_sh ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫
        ((singleFunctor 𝒟 0).map isoG)⟦(1 : ℤ)⟧') =
      (hS_u.extClass.comp (Abelian.Ext.mk₀ φ_ext) (add_zero 1)).hom) :
    DerivedCategory.Q.map (mapCanonPresDoubleIso (siteTop X.carrier) (inverseImageBaseRing (h₀ ≫ j₀)) X.sheaf
        (structureRingMap (h₀ ≫ j₀)) F).hom ≫ F.mapDerivedCategoryFactors.inv.app _ ≫
      F.mapDerivedCategory.map (relativeNaiveCotangentObjMap h₀ j₀ ≫ nlToSingleZero h₀ ≫ ext_sh) ≫
      (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
      ((F.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫
      ((singleFunctor 𝒟 0).map isoG)⟦(1 : ℤ)⟧' =
    (ofDoubleNegOne (F.map (presSeq (inverseImageBaseRing (h₀ ≫ j₀)) X.toRingedSpace.sheaf
        (structureRingMap (h₀ ≫ j₀))
        (underlyingPresheaf (siteTop X.toRingedSpace.carrier) X.toRingedSpace.sheaf)
        (𝟙 _)).f)).conormalExtClass G_tgt m_tgt := by
  have hchain := hchain_sch h₀ F S_u isoCot L_neg L_0 hlf hlg
  exact (@extOneToBaseΩ_stalk_derived_abs X.toRingedSpace.carrier
    (inverseImageBaseRing (h₀ ≫ j₀)) (inverseImageSheaf h₀) X.toRingedSpace.sheaf
    (structureRingMap (h₀ ≫ j₀))
    (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀)
    (baseInverseImageRingMap h₀ j₀) (baseInverseImageRingMap_comp h₀ j₀).symm
    𝒟 inferInstance inferInstance inferInstance F _ _ _ _ _ S_u hS_u G_tgt
    (naiveCotangentCompComplexMap h₀ j₀) rfl (nlChainToSingleZero h₀) ext_sh
    isoCot isoG L_neg L_0 hlf.symm hchain φ_ext hExt_hom).trans
    (congrArg ((ofDoubleNegOne _).conormalExtClass G_tgt) hm)

private lemma ext_mk₀_comp_map_comp_mk₀_hom {𝒜 𝒟 : Type*} [Category* 𝒜] [Category* 𝒟]
    [Abelian 𝒜] [Abelian 𝒟] [HasExt.{u} 𝒜] [HasExt.{u} 𝒟]
    (F : 𝒜 ⥤ 𝒟) [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {X Y : 𝒜} {X' Y' : 𝒟} (f : X' ⟶ F.obj X) (g : F.obj Y ⟶ Y')
    (e : Abelian.Ext.{u} X Y 1) :
    (((Abelian.Ext.mk₀ f).comp (Abelian.Ext.mapExactFunctor F e) (zero_add 1)).comp
      (Abelian.Ext.mk₀ g) (add_zero 1)).hom =
      (singleFunctor 𝒟 0).map f ≫ (F.mapDerivedCategorySingleFunctor 0).inv.app X ≫
        F.mapDerivedCategory.map e.hom ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor 𝒜 0).obj Y) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app Y)⟦(1 : ℤ)⟧' ≫
        ((singleFunctor 𝒟 0).map g)⟦(1 : ℤ)⟧' := by
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, Abelian.Ext.mapExactFunctor_hom,
    ShiftedHom.map, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, Category.assoc]
  rfl

variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
  (z : ramSupport π)

set_option backward.isDefEq.respectTransparency false in
private lemma unitXΩ_add
    (M : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))) (x y : M) :
    unitXΩ π z M (x + y) = unitXΩ π z M x + unitXΩ π z M y := by
  let adj₁ := extAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let adj₂ := extAdj ((bcProj C).stalkMap z.1).hom
  let M₀ := (ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom).obj M
  exact (congrArg (adj₂.unit.app _).hom ((adj₁.unit.app M₀).hom.map_add x y)).trans
    ((adj₂.unit.app _).hom.map_add _ _)

set_option backward.isDefEq.respectTransparency false in
private lemma unitXΩ_scalar_map'
    {M N : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))}
    (f : M ⟶ N) (m : M) :
    ((scalarTransXΩ π z).map f).hom (unitXΩ π z M m) = unitXΩ π z N (f.hom m) := by
  let R₀ := (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom
  let F₀ := ModuleCat.restrictScalars R₀; let f₀ := F₀.map f
  let adj₁ := extAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let adj₂ := extAdj ((bcProj C).stalkMap z.1).hom
  dsimp only [unitXΩ, scalarTransXΩ, Functor.comp_map]
  have h₁ : ((extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).map f₀).hom ((adj₁.unit.app (F₀.obj M)).hom m) =
      (adj₁.unit.app (F₀.obj N)).hom (f.hom m) :=
    (congrArg (fun ψ => ψ.hom m) (adj₁.unit.naturality f₀)).symm
  exact (congrArg (fun ψ => ψ.hom ((adj₁.unit.app (F₀.obj M)).hom m))
    (adj₂.unit.naturality ((extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).map f₀))).symm.trans
    (congrArg (adj₂.unit.app _).hom h₁)

set_option backward.isDefEq.respectTransparency false in
private lemma unitXΩ_stalkModSmul
    {M : SheafOfModules.{u} (tenRing (triv𝒟₀ π).C_A.toScheme.sheaf)}
    (r : stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))
    (ξ : (stalkF (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z)).obj M) :
    unitXΩ π z ((stalkF (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z)).obj M)
        (stalkModSmul (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z) r ξ) =
      ((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
        (commStalkRingEquiv (triv𝒟₀ π).C_A.toScheme.sheaf.obj (ptX_K π z) r)) •
        unitXΩ π z ((stalkF (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z)).obj M) ξ := by
  dsimp only [stalkModSmul]
  have hinv : r = (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm
      (commStalkRingEquiv (triv𝒟₀ π).C_A.toScheme.sheaf.obj (ptX_K π z) r) := by
    rw [← ringStalkRingEquiv_eq_commStalkRingEquiv, RingEquiv.symm_apply_apply]
  conv_lhs => rw [hinv]
  exact unitXΩ_smul_comm π z _ _ ξ

set_option backward.isDefEq.respectTransparency false in
/-- Scalar-linearity compatibility for `L_u_0`. -/
lemma L_u_0_smul :
    let 𝒟₀ := triv𝒟₀ π; let x_K := ptX_K π z; let R_tot := inverseImageSheaf (trivH₀ π)
    let B_tot := 𝒟₀.C_A.toScheme.sheaf
    let a_tot := Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap (trivH₀ π)
    let Ω := algCl K; let R_z_Ω := (C.baseChange Ω).toScheme.presheaf.stalk z.1
    let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj x_K)
    let f_XtoRz : B_X →+* R_z_Ω := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    let _ : Algebra Ω R_z_Ω := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
    ∀ (r : stalkR B_tot x_K) (ξ : (stalkF B_tot x_K).obj (trivSeqTot π).X₂),
      canStalkToKaehler R_tot B_tot a_tot x_K Ω R_z_Ω f_XtoRz (r • ξ) =
        f_XtoRz (ringStalkRingEquiv 𝒟₀.C_A.toScheme x_K r) •
          canStalkToKaehler R_tot B_tot a_tot x_K Ω R_z_Ω f_XtoRz ξ := fun r ξ => by
  let 𝒟₀ := triv𝒟₀ π; let x_K := ptX_K π z; let R_tot := inverseImageSheaf (trivH₀ π)
  let B_tot := 𝒟₀.C_A.toScheme.sheaf
  let a_tot := Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap (trivH₀ π)
  let Ω := algCl K; let R_z_Ω := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj x_K)
  let f_XtoRz : B_X →+* R_z_Ω := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let _ : Algebra Ω R_z_Ω := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  change canStalkToKaehler R_tot B_tot a_tot x_K Ω R_z_Ω f_XtoRz (stalkModSmul B_tot x_K r ξ) =
    f_XtoRz (ringStalkRingEquiv 𝒟₀.C_A.toScheme x_K r) •
      canStalkToKaehler R_tot B_tot a_tot x_K Ω R_z_Ω f_XtoRz ξ
  rw [ringStalkRingEquiv_eq_commStalkRingEquiv]
  exact (canStalkToKaehler_smul R_tot B_tot a_tot x_K Ω R_z_Ω f_XtoRz r ξ).trans
    (by dsimp only [stalkRingEquiv]; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Degree-0 chain map `L_u_0` from the canonical presentation stalk to `Ω[R_z / Ω]`. -/
def L_u_0 : (stalkTotXΩ π z).obj (trivSeqTot π).X₂ ⟶ (ramShortComplex π z).X₂ :=
  let 𝒟₀ := triv𝒟₀ π; let x_K := ptX_K π z; let R_tot := inverseImageSheaf (trivH₀ π)
  let B_tot := 𝒟₀.C_A.toScheme.sheaf
  let a_tot := Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap (trivH₀ π)
  let Ω := algCl K; let R_z_Ω := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj x_K)
  let f_XtoRz : B_X →+* R_z_Ω := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let _ : Algebra Ω R_z_Ω := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  descSelfXΩ π z ((stalkF B_tot x_K).obj (trivSeqTot π).X₂) (N := ModuleCat.of R_z_Ω Ω[R_z_Ω ⁄ Ω])
    (canStalkToKaehler R_tot B_tot a_tot x_K Ω R_z_Ω f_XtoRz) (L_u_0_smul π z)

set_option backward.isDefEq.respectTransparency false in
private lemma L_u_0_unit
    (ξ : (stalkF (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z)).obj (trivSeqTot π).X₂) :
    let R_tot := inverseImageSheaf (trivH₀ π)
    let B_tot := (triv𝒟₀ π).C_A.toScheme.sheaf
    let a_tot := Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap (trivH₀ π)
    let Ω := algCl K; let R_z_Ω := (C.baseChange Ω).toScheme.presheaf.stalk z.1
    let _ : Algebra Ω R_z_Ω := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
    let f_XtoRz : ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z)) →+* R_z_Ω :=
      ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    (L_u_0 π z).hom (unitXΩ π z ((stalkF B_tot (ptX_K π z)).obj (trivSeqTot π).X₂) ξ) =
      canStalkToKaehler R_tot B_tot a_tot (ptX_K π z) Ω R_z_Ω f_XtoRz ξ :=
  descSelfXΩ_unit π z _ (N := ModuleCat.of ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1)
      (@KaehlerDifferential (algCl K) ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1) _ _
        (smoothCurveStalkAlgebra (C.baseChange (algCl K)) z.1)))
    _ (L_u_0_smul π z) ξ

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `L_u_0` with the quotient differential map `(trivSeqTot π).g` and `isoCot_XΩ`. -/
lemma L_u_0_comp_g :
    L_u_0 π z ≫ (ramShortComplex π z).g =
      (stalkTotXΩ π z).map ((trivSeqTot π).g ≫ canonicalConormalX3ToDifferentials (trivH₀ π)) ≫ (isoCot_XΩ π z).hom := by
  let x_K := ptX_K π z; let Ω := algCl K
  let πΩ := CurveCover.baseChange Ω π; let R_tot := inverseImageSheaf (trivH₀ π)
  let B_tot := (triv𝒟₀ π).C_A.toScheme.sheaf
  let a_tot := Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap (trivH₀ π)
  let R_z_Ω := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let B_b_Ω := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
  let _ := schemeStalkAlgebra πΩ.toHom z.1; let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1); let _ := smoothCurve_stalkScalarTower πΩ z.1
  let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj x_K)
  let f_XtoRz : B_X →+* R_z_Ω := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let _ : Algebra B_X R_z_Ω := f_XtoRz.toAlgebra
  let rhs := (stalkTotXΩ π z).map ((trivSeqTot π).g ≫ canonicalConormalX3ToDifferentials (trivH₀ π)) ≫ (isoCot_XΩ π z).hom
  let e_res' := RestrictScalars.addEquiv B_X R_z_Ω Ω[R_z_Ω ⁄ B_b_Ω]
  let mkHom : ((stalkTotXΩ π z).obj (trivSeqTot π).X₂ ⟶ (ramShortComplex π z).X₃) →
      ((stalkF B_tot x_K).obj (trivSeqTot π).X₂) →+ RestrictScalars B_X R_z_Ω Ω[R_z_Ω ⁄ B_b_Ω] := fun g =>
    AddMonoidHom.mk' (fun ξ => e_res'.symm (g.hom (unitXΩ π z ((stalkF B_tot x_K).obj (trivSeqTot π).X₂) ξ)))
      fun x y => (congrArg e_res'.symm ((congrArg g.hom (unitXΩ_add π z _ x y)).trans (g.hom.map_add _ _))).trans (map_add e_res'.symm _ _)
  have h_smul : ∀ g (r : stalkR B_tot x_K) (ξ : (stalkF B_tot x_K).obj (trivSeqTot π).X₂),
      mkHom g (stalkModSmul B_tot x_K r ξ) = stalkRingEquiv B_tot x_K r • mkHom g ξ := fun g r ξ => by
    dsimp only [mkHom, AddMonoidHom.mk', AddMonoidHom.coe_mk, ZeroHom.coe_mk, stalkRingEquiv]
    exact (congrArg e_res'.symm ((congrArg g.hom (unitXΩ_stalkModSmul π z r ξ)).trans
      (g.hom.map_smul _ _))).trans
      (RestrictScalars.addEquiv_symm_map_algebraMap_smul B_X R_z_Ω Ω[R_z_Ω ⁄ B_b_Ω] _ _)
  have heq_hom : mkHom (L_u_0 π z ≫ (ramShortComplex π z).g) = mkHom rhs :=
    canStalk_ext R_tot B_tot a_tot x_K _ _ (h_smul _) (h_smul _) fun U hx s_y => by
      dsimp only [mkHom, AddMonoidHom.mk', AddMonoidHom.coe_mk, ZeroHom.coe_mk]; apply congrArg e_res'.symm
      have hL : (L_u_0 π z ≫ (ramShortComplex π z).g).hom
            (unitXΩ π z ((stalkF B_tot x_K).obj (trivSeqTot π).X₂) (canStalkGermTd R_tot B_tot a_tot x_K U hx s_y)) =
          KaehlerDifferential.D B_b_Ω R_z_Ω (f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U x_K hx).hom s_y)) :=
        (congrArg (ramShortComplex π z).g.hom
          ((L_u_0_unit π z (canStalkGermTd R_tot B_tot a_tot x_K U hx s_y)).trans
            (canStalkToKaehler_germ_td R_tot B_tot a_tot x_K Ω R_z_Ω f_XtoRz U hx s_y))).trans
          (KaehlerDifferential.map_D Ω B_b_Ω R_z_Ω R_z_Ω _)
      have hR : rhs.hom
            (unitXΩ π z ((stalkF B_tot x_K).obj (trivSeqTot π).X₂) (canStalkGermTd R_tot B_tot a_tot x_K U hx s_y)) =
          KaehlerDifferential.D B_b_Ω R_z_Ω (f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U x_K hx).hom s_y)) := by
        have h1 := unitXΩ_scalar_map' π z
          ((stalkFunctorX₀ π z).map ((trivSeqTot π).g ≫ canonicalConormalX3ToDifferentials (trivH₀ π)))
          (canStalkGermTd R_tot B_tot a_tot x_K U hx s_y)
        have h2 := @canStalk_g_comp_x3_sch (triv𝒟₀ π).C_A.toScheme _ (trivH₀ π) x_K U hx s_y
        have h3 := congrArg (isoCot_XΩ π z).hom.hom (h1.trans (congrArg (unitXΩ π z _) h2))
        exact h3.trans (isoCot_XΩ_germ_d π z U hx s_y)
      exact hL.trans hR.symm
  refine extXΩ_of_unit π z fun ξ => e_res'.symm.injective (DFunLike.congr_fun heq_hom ξ)

set_option backward.isDefEq.respectTransparency false in
/-- Degree `-1` lift `L_u_negOne` into `S_u.X₁ = R_z`. -/
def L_u_negOne : (stalkTotXΩ π z).obj (trivSeqTot π).X₁ ⟶
    ModuleCat.of ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1)
      ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1) :=
  let hS_u := localConormalShortComplex_shortExact (CurveCover.baseChange (algCl K) π)
    (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange (algCl K) π) z.2)
    (ramChartGerm π z) (ramBranchChart π z).hu_irred
  let _ : (stalkTotXΩ π z).Additive := (stalkTotXΩ_preserves π z).1
  hS_u.fIsKernel.lift (KernelFork.ofι ((stalkTotXΩ π z).map (trivSeqTot π).f ≫ L_u_0 π z)
    (by rw [Category.assoc, L_u_0_comp_g, ← Category.assoc, ← (stalkTotXΩ π z).map_comp,
      ← Category.assoc, (trivSeqTot π).zero, zero_comp, (stalkTotXΩ π z).map_zero, zero_comp]))

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `L_u_negOne` with `(ramShortComplex π z).f`. -/
lemma L_u_negOne_comp_f :
    (L_u_negOne π z : (stalkTotXΩ π z).obj (trivSeqTot π).X₁ ⟶ (ramShortComplex π z).X₁) ≫
      (ramShortComplex π z).f =
      (stalkTotXΩ π z).map (trivSeqTot π).f ≫ L_u_0 π z := by
  let hS_u := localConormalShortComplex_shortExact (CurveCover.baseChange (algCl K) π)
    (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange (algCl K) π) z.2)
    (ramChartGerm π z) (ramBranchChart π z).hu_irred
  exact hS_u.fIsKernel.fac _ WalkingParallelPair.zero

set_option backward.isDefEq.respectTransparency false in
/-- Chain map `L_u` from `(stalkTotXΩ π z)` of `trivSeqTot` to `double S_u.f`. -/
def L_u : double ((stalkTotXΩ π z).map (trivSeqTot π).f) upRel ⟶ double (ramShortComplex π z).f upRel :=
  mkDoubleHom (L_u_negOne π z) (L_u_0 π z) (L_u_negOne_comp_f π z).symm

set_option backward.isDefEq.respectTransparency false in
/-- Stalk conormal map associated to a square-zero algebra extension. -/
def conormalδ (P : AlgebraSquareZeroExtension (trivH₀ π ≫ trivJ₀ K D)
      (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π))) :
    (stalkTotXΩ π z).obj (trivSeqComp π).X₁ ⟶
      ModuleCat.of ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1)
        ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1) :=
  let _ : Presheaf.IsLocallySurjective (siteTop (triv𝒟₀ π).C_A.toScheme.carrier)
      (presMap (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (triv𝒟₀ π).C_A.toScheme.sheaf
        (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) P.generators P.generatorsMap).hom := P.presentation_isLocallySurjective
  (scalarTransXΩ π z).map (stalkBackConormalHom (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (triv𝒟₀ π).C_A.toScheme.sheaf
      (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) P.generators P.generatorsMap (ptX_K π z) ≫
    (stalkFunctorX₀ π z).map P.toPresented.conormalToIdeal) ≫ (isoG_XΩ π z).hom

set_option backward.isDefEq.respectTransparency false in
/-- Pushforward of derived `Ext¹` classes on `𝒟₀.C_A` along the exact stalk functor `stalkTotXΩ`. -/
def toStalkExt (φ : DerivedCategory.Q.obj (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u}
        (siteTop (triv𝒟₀ π).C_A.toScheme.carrier) (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D))
        (triv𝒟₀ π).C_A.toScheme.sheaf (structureRingMap (trivH₀ π ≫ trivJ₀ K D))) ⟶
      ((singleFunctor _ 0).obj (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)))⟦(1 : ℤ)⟧) :
    DerivedCategory.Q.obj (double ((stalkTotXΩ π z).map (trivSeqComp π).f) upRel) ⟶
      ((singleFunctor (ModuleCat.{u} ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1)) 0).obj
        (ModuleCat.of ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1)
          ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1)))⟦(1 : ℤ)⟧ :=
  let _ := (stalkTotXΩ_preserves π z).1; let _ := (stalkTotXΩ_preserves π z).2.1; let _ := (stalkTotXΩ_preserves π z).2.2
  DerivedCategory.Q.map (mapCanonPresDoubleIso (siteTop (triv𝒟₀ π).C_A.toScheme.carrier)
      (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (triv𝒟₀ π).C_A.toScheme.sheaf
      (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) (stalkTotXΩ π z)).hom ≫
    (stalkTotXΩ π z).mapDerivedCategoryFactors.inv.app _ ≫ (stalkTotXΩ π z).mapDerivedCategory.map φ ≫
    ((stalkTotXΩ π z).mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app _ ≫
    (((stalkTotXΩ π z).mapDerivedCategorySingleFunctor 0).hom.app _)⟦(1 : ℤ)⟧' ≫
    ((singleFunctor (ModuleCat.{u} ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1)) 0).map (isoG_XΩ π z).hom)⟦(1 : ℤ)⟧'

set_option backward.isDefEq.respectTransparency false in
/-- Image of `P.toPresented.extClass` under `toStalkExt` equals the stalk `conormalExtClass` of
`conormalδ π z P`. -/
lemma algebraSquareZero_stalk_extClass
    (P : AlgebraSquareZeroExtension (trivH₀ π ≫ trivJ₀ K D)
      (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π))) :
    let _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology _)
      (AlgebraicGeometry.RingedSpaceThickening.generatorsPresentation (trivH₀ π ≫ trivJ₀ K D) P.generators P.generatorsMap).hom :=
      P.presentation_isLocallySurjective
    toStalkExt π z P.toPresented.extClass =
      (ofDoubleNegOne ((stalkTotXΩ π z).map (trivSeqComp π).f)).conormalExtClass _ (conormalδ π z P) := by
  intro _; let X := (triv𝒟₀ π).C_A.toScheme.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.sheaf
  let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
  let R_Ω := (C.baseChange (algCl K)).toScheme.presheaf.stalk z.1
  dsimp only [toStalkExt]
  exact @algebraSquareZero_stalk_extClass_abs X R₂ B_tot a₂ P.generators P.generatorsMap
    P.presentation_isLocallySurjective (ptX_K π z)
    (Classical.decEq (OrderDual (TopologicalSpace.OpenNhds (ptX_K π z))))
    (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)) R_Ω inferInstance
    (ModuleCat.of R_Ω R_Ω) (scalarTransXΩ π z) (scalarTransXΩ_preserves π z).1
    (scalarTransXΩ_preserves π z).2.1 (scalarTransXΩ_preserves π z).2.2 (stalkTotXΩ_preserves π z).1
    (stalkTotXΩ_preserves π z).2.1 (stalkTotXΩ_preserves π z).2.2 P.toPresented.conormalToIdeal
    (isoG_XΩ π z).hom (naiveCotangentIso (trivH₀ π ≫ trivJ₀ K D) P.generators P.generatorsMap) rfl

set_option backward.isDefEq.respectTransparency false in
/-- Image of `relativeNaiveCotangentObjMap ≫ nlToSingleZero ≫ (extOneToBaseΩ π ξ₀).hom` under
`toStalkExt` equals the stalk `conormalExtClass` of `r_ext • ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z)`. -/
lemma extOneToBaseΩ_stalk_eq
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    {r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1}
    (h_ext : (localConormalShortComplex_shortExact (CurveCover.baseChange (AlgebraicClosure K) π)
        (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange (AlgebraicClosure K) π) z.2)
        (ramChartGerm π z) (ramBranchChart π z).hu_irred).extClass.comp
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul _ _ r_ext))) (add_zero 1) =
      stalkExtDecomp (CurveCover.baseChange (AlgebraicClosure K) π) (extPullbackMap π (AlgebraicClosure K) ξ₀) z) :
    toStalkExt π z (relativeNaiveCotangentObjMap (trivH₀ π) (trivJ₀ K D) ≫ nlToSingleZero (trivH₀ π) ≫
        (extOneToBaseΩ π ξ₀).hom) =
      (ofDoubleNegOne ((stalkTotXΩ π z).map (trivSeqComp π).f)).conormalExtClass _
        (r_ext • ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z)) := by
  let F_tot := stalkTotXΩ π z; let Ω := algCl K; let iC := toSh (trivIso π).hom
  let instAdd : F_tot.Additive := (stalkTotXΩ_preserves π z).1
  let instFL : Limits.PreservesFiniteLimits F_tot := (stalkTotXΩ_preserves π z).2.1
  let instFC : Limits.PreservesFiniteColimits F_tot := (stalkTotXΩ_preserves π z).2.2
  let pb := RingedSpaceModuleAdjunction.modulePullback iC; let E_2 := extSc ((bcProj C).stalkMap z.1).hom
  let F_C := stalkExtDecompFunctor C (ptZ_K C π z)
  let hflat : AlgebraicGeometry.IsFlat iC := fun x => Flat.stalkMap (trivIso π).hom x
  let pbAdd : pb.Additive := RingedSpaceModuleAdjunction.modulePullback_additive iC
  let h_pb_fl : Limits.PreservesFiniteLimits pb := RingedSpaceModuleAdjunction.preservesFiniteLimits_modulePullback_of_isFlat iC hflat
  let h_pb_fc : Limits.PreservesFiniteColimits pb := @PreservesColimitsOfSize.preservesFiniteColimits.{0, 0}
    _ _ _ _ _ (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).leftAdjoint_preservesColimits
  let fcAdd : F_C.Additive := stalkExtDecompFunctor_additive C (ptZ_K C π z)
  let h_FC_fl : Limits.PreservesFiniteLimits F_C := stalkExtDecompFunctor_preservesFiniteLimits C (ptZ_K C π z)
  let h_FC_fc : Limits.PreservesFiniteColimits F_C := stalkExtDecompFunctor_preservesFiniteColimits C (ptZ_K C π z)
  let e2Add : E_2.Additive := inferInstance
  let h_E2_fl : Limits.PreservesFiniteLimits E_2 := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (Flat.stalkMap (bcProj C) z.1)
  let h_E2_fc : Limits.PreservesFiniteColimits E_2 := inferInstance
  let pbFC_add : (pb ⋙ F_C).Additive :=
    ⟨fun {X Y} {f g} => (congrArg F_C.map (pbAdd.map_add (f := f) (g := g))).trans (fcAdd.map_add)⟩
  let h_pbFC_fl : Limits.PreservesFiniteLimits (pb ⋙ F_C) := @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ pb F_C h_pb_fl h_FC_fl
  let h_pbFC_fc : Limits.PreservesFiniteColimits (pb ⋙ F_C) := @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ pb F_C h_pb_fc h_FC_fc
  let pbFCE2_add : ((pb ⋙ F_C) ⋙ E_2).Additive :=
    ⟨fun {X Y} {f g} => (congrArg E_2.map (pbFC_add.map_add (f := f) (g := g))).trans (e2Add.map_add)⟩
  let h_pbFCE2_fl : Limits.PreservesFiniteLimits ((pb ⋙ F_C) ⋙ E_2) :=
    @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ (pb ⋙ F_C) E_2 h_pbFC_fl h_E2_fl
  let h_pbFCE2_fc : Limits.PreservesFiniteColimits ((pb ⋙ F_C) ⋙ E_2) :=
    @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ (pb ⋙ F_C) E_2 h_pbFC_fc h_E2_fc
  let τ_tot : F_tot ≅ (pb ⋙ F_C) ⋙ E_2 := Functor.isoWhiskerRight (trivialZeroStalkPullbackNatIso π z).symm E_2
  let e_cot_C : F_C.obj (curveCoverCotangentSheaf π) ≅ StalkCotMod π (ptZ_K C π z) :=
    LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom (ptZ_K C π z))
  let eG := pb.mapIso (pulledIdeal_trivialZero_iso_unit π) ≪≫ RingedSpaceModuleAdjunction.modulePullbackUnitIso iC
  let 𝒜 := SheafOfModules.{u} (tenRing (triv𝒟₀ π).C_A.toScheme.sheaf)
  let ℬ := SheafOfModules.{u} C.toScheme.ringCatSheaf
  let 𝒞 := ModuleCat.{u} (C.toScheme.presheaf.stalk (ptZ_K C π z))
  let 𝒟 := ModuleCat.{u} ((C.baseChange Ω).toScheme.presheaf.stalk z.1)
  have hExt : ((Abelian.Ext.mk₀ (isoCot_XΩ π z).inv).comp (Abelian.Ext.mapExactFunctor F_tot (extOneToBaseΩ π ξ₀)) (zero_add 1)).comp
        (Abelian.Ext.mk₀ (isoG_XΩ π z).hom) (add_zero 1) = stalkExtDecomp (CurveCover.baseChange Ω π) (extPullbackMap π Ω ξ₀) z := by
    refine (@ext_stalk_decomp_abs 𝒜 ℬ 𝒞 𝒟 inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      F_tot pb F_C E_2 instAdd instFL instFC pbAdd h_pb_fl h_pb_fc fcAdd h_FC_fl h_FC_fc e2Add h_E2_fl h_E2_fc
      pbFC_add h_pbFC_fl h_pbFC_fc pbFCE2_add h_pbFCE2_fl h_pbFCE2_fc _ _ _ _ _ _ _ _
      τ_tot ξ₀ (extOneToBaseΩ π ξ₀) (trivialZeroPullbackCotangentIso π) eG e_cot_C
      (stalkUnitIso C.toScheme (ptZ_K C π z)) (stalkExtPullbackIsoCotangent π Ω z.1) (stalkExtPullbackIsoUnit C z.1)
      (isoCot_XΩ π z) (isoG_XΩ π z)
      (by dsimp only [isoCot_XΩ, τ_tot]; simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]; rfl)
      (by dsimp only [isoG_XΩ, τ_tot, eG]; simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]; rfl)
      (extOneToBaseΩ_pb_cancel π ξ₀)).trans ?_
    change stalkExtPullbackMap π Ω z (stalkExtDecomp π ξ₀
      ⟨ptZ_K C π z, (mem_ramificationSupportFinset_baseChange_iff π Ω z.1).mp z.2⟩) = _
    exact (stalkExtDecomp_extPullbackMap π Ω ξ₀ z).symm
  have _ := instAdd; have _ := instFL; have _ := instFC
  have hExt_hom := (ext_mk₀_comp_map_comp_mk₀_hom F_tot (isoCot_XΩ π z).inv (isoG_XΩ π z).hom
    (extOneToBaseΩ π ξ₀)).symm.trans (congrArg Abelian.Ext.hom (hExt.trans h_ext.symm))
  let hS_u := localConormalShortComplex_shortExact (CurveCover.baseChange Ω π)
    (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2) (ramChartGerm π z) (ramBranchChart π z).hu_irred
  dsimp only [toStalkExt]
  exact @extOneToBaseΩ_stalk_derived_sch (triv𝒟₀ π).C_A.toScheme _ _ (trivH₀ π) (trivJ₀ K D)
    𝒟 inferInstance inferInstance inferInstance F_tot instAdd instFL instFC _
    (ramShortComplex π z) hS_u
    (ModuleCat.of ((C.baseChange Ω).toScheme.presheaf.stalk z.1) ((C.baseChange Ω).toScheme.presheaf.stalk z.1))
    (extOneToBaseΩ π ξ₀).hom (isoCot_XΩ π z) (isoG_XΩ π z).hom
    (L_u_negOne π z) (L_u_0 π z) (L_u_negOne_comp_f π z) (L_u_0_comp_g π z)
    (ModuleCat.ofHom (LinearMap.lsmul _ _ r_ext))
    (r_ext • (F_tot.map (conormalBaseMap π) ≫ L_u_negOne π z))
    (comp_comp_lsmul (F_tot.map (conormalBaseMap π)) (L_u_negOne π z) r_ext)
    hExt_hom

set_option backward.isDefEq.respectTransparency false in
private lemma toStalkExt_sub
    (φ ψ : DerivedCategory.Q.obj (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u}
        (siteTop (triv𝒟₀ π).C_A.toScheme.carrier) (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D))
        (triv𝒟₀ π).C_A.toScheme.sheaf (structureRingMap (trivH₀ π ≫ trivJ₀ K D))) ⟶
      ((singleFunctor _ 0).obj (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)))⟦(1 : ℤ)⟧) :
    toStalkExt π z (φ - ψ) = toStalkExt π z φ - toStalkExt π z ψ := by
  let F_tot := stalkTotXΩ π z
  have _ := (stalkTotXΩ_preserves π z).1
  have _ := (stalkTotXΩ_preserves π z).2.1
  have _ := (stalkTotXΩ_preserves π z).2.2
  exact comp_comp_map_sub_comp F_tot.mapDerivedCategory _ _ _ φ ψ

set_option backward.isDefEq.respectTransparency false in
/-- First-order conormal difference equation `conormalδ P₁ - conormalδ P₀ = r_ext • l_u + f ≫ θ`. -/
lemma firstOrder_conormal_diff_eq
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1))
      (firstOrderDeformationOfExtClass π ξ₀))
    {r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1}
    (h_ext : (localConormalShortComplex_shortExact (CurveCover.baseChange (AlgebraicClosure K) π)
        (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange (AlgebraicClosure K) π) z.2)
        (ramChartGerm π z) (ramBranchChart π z).hu_irred).extClass.comp
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul _ _ r_ext))) (add_zero 1) =
      stalkExtDecomp (CurveCover.baseChange (AlgebraicClosure K) π) (extPullbackMap π (AlgebraicClosure K) ξ₀) z) :
    let P₁ := (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution.toAlgebraExtension
    let P₀ := (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))).toSolution.toAlgebraExtension
    ∃ θ : (stalkTotXΩ π z).obj (trivSeqComp π).X₂ ⟶ ModuleCat.of ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)
        ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1),
      conormalδ π z P₁ - conormalδ π z P₀ =
        r_ext • ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z) + (stalkTotXΩ π z).map (trivSeqComp π).f ≫ θ := by
  let P₁ := (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution.toAlgebraExtension
  let P₀ := (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))).toSolution.toAlgebraExtension
  let F_tot := stalkTotXΩ π z
  have _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology _)
      (AlgebraicGeometry.RingedSpaceThickening.generatorsPresentation (trivH₀ π ≫ trivJ₀ K D) P₁.generators P₁.generatorsMap).hom :=
    P₁.presentation_isLocallySurjective
  have _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology _)
      (AlgebraicGeometry.RingedSpaceThickening.generatorsPresentation (trivH₀ π ≫ trivJ₀ K D) P₀.generators P₀.generatorsMap).hom :=
    P₀.presentation_isLocallySurjective
  let G_tgt := ModuleCat.of ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)
    ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)
  have h1 := (toStalkExt_sub π z P₁.toPresented.extClass P₀.toPresented.extClass).symm.trans
    (congrArg (toStalkExt π z) (firstOrderDiff_restrictBase_eq π 𝒟_inf hcompat1))
  have h2 : (ofDoubleNegOne (F_tot.map (trivSeqComp π).f)).conormalExtClass G_tgt (conormalδ π z P₁ - conormalδ π z P₀) =
      (ofDoubleNegOne (F_tot.map (trivSeqComp π).f)).conormalExtClass G_tgt
        (r_ext • (F_tot.map (conormalBaseMap π) ≫ L_u_negOne π z)) :=
    (conormalExtClass_sub _ _ _ _).trans
      ((congrArg₂ (· - ·) (algebraSquareZero_stalk_extClass π z P₁).symm
        (algebraSquareZero_stalk_extClass π z P₀).symm).trans
        (h1.trans (extOneToBaseΩ_stalk_eq π z h_ext)))
  have h3 : (ofDoubleNegOne (F_tot.map (trivSeqComp π).f)).conormalExtClass G_tgt
        ((conormalδ π z P₁ - conormalδ π z P₀) - r_ext • (F_tot.map (conormalBaseMap π) ≫ L_u_negOne π z)) = 0 :=
    (conormalExtClass_sub _ _ _ _).trans (sub_eq_zero.mpr h2)
  obtain ⟨θ, hθ⟩ := (conormalExtClass_ofDouble_eq_zero_iff (F_tot.map (trivSeqComp π).f) upRel G_tgt _).mp h3
  exact ⟨θ, (sub_add_cancel (conormalδ π z P₁ - conormalδ π z P₀)
    (r_ext • (F_tot.map (conormalBaseMap π) ≫ L_u_negOne π z))).symm.trans
    ((congrArg (· + _) hθ.symm).trans (add_comm _ _))⟩

end FirstOrderStalkSetup

section LocalChartStalkHelpers

variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}

/-- Evaluating `L_u_0` on `1 ⊗ d([s])` yields the Kähler differential `D(f_XtoRz(s))`. -/
lemma L_u_0_tensorDifferential (π : CurveCover K C D) (z : ramSupport π)
    (U : (triv𝒟₀ π).C_A.toScheme.Opens) (hx : ptX_K π z ∈ U) (s : Γ((triv𝒟₀ π).C_A.toScheme, U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier
    let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let R_tot := inverseImageSheaf (trivH₀ π)
    let a_tot := Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap (trivH₀ π)
    let Ω := AlgebraicClosure K; let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1
    let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
    let f_XtoRz : ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z)) →+* R_z :=
      ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    (L_u_0 π z).hom (unitXΩ π z _ ((modGerm (trivSeqTot π).X₂ U (ptX_K π z) hx).hom
      (tensorDifferential.{u, u, u, u} J R_tot (presFree R_tot (underlyingPresheaf J B_tot)) B_tot
        (presCoeff R_tot (underlyingPresheaf J B_tot)) (canonicalPresentation J R_tot B_tot a_tot)
        (op U) ((freeAlgebraSheafVariable J R_tot (underlyingPresheaf J B_tot)).app (op U) s)))) =
      KaehlerDifferential.D Ω R_z (f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s)) := by
  intro J B_tot R_tot a_tot Ω R_z _ f_XtoRz
  exact (L_u_0_unit π z (canStalkGermTd R_tot B_tot a_tot (ptX_K π z) U hx s)).trans
    (canStalkToKaehler_germ_td R_tot B_tot a_tot (ptX_K π z) Ω R_z f_XtoRz U hx s)

set_option backward.isDefEq.respectTransparency false in
private lemma map_comp_lift_split {X : Scheme.{u}} {Y S : RingedSpace.{u, u}}
    (h₀ : X.toRingedSpace ⟶ Y) (j₀ : Y ⟶ S)
    {𝒟 : Type*} [Category* 𝒟] (F : SheafOfModules.{u} (tenRing X.sheaf) ⥤ 𝒟)
    {C₁ C₂ : 𝒟}
    (L₁ : F.obj (ringedSpaceCanSeq h₀).X₁ ⟶ C₁)
    (L₀ : F.obj (ringedSpaceCanSeq h₀).X₂ ⟶ C₂)
    (fC : C₁ ⟶ C₂)
    (hl : L₁ ≫ fC = F.map (ringedSpaceCanSeq h₀).f ≫ L₀) :
    (F.map (conormalBaseMapAbs (siteTop X.toRingedSpace.carrier)
        (inverseImageBaseRing (h₀ ≫ j₀)) (inverseImageSheaf h₀) X.toRingedSpace.sheaf
        (structureRingMap (h₀ ≫ j₀))
        (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀)
        (baseInverseImageRingMap h₀ j₀) (baseInverseImageRingMap_comp h₀ j₀).symm) ≫ L₁) ≫ fC =
      (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} (siteTop X.toRingedSpace.carrier)
        (inverseImageBaseRing (h₀ ≫ j₀)) X.toRingedSpace.sheaf (structureRingMap (h₀ ≫ j₀))
        (underlyingPresheaf (siteTop X.toRingedSpace.carrier) X.toRingedSpace.sheaf) (𝟙 _)).f ≫
        F.map (trivTensorBaseMap_rs h₀ j₀)) ≫ L₀ := by
  rw [Category.assoc, hl, ← Category.assoc, ← F.map_comp]
  dsimp only [trivTensorBaseMap_rs]
  rw [conormalBaseMapAbs_comp_f (siteTop X.toRingedSpace.carrier)
      (inverseImageBaseRing (h₀ ≫ j₀)) (inverseImageSheaf h₀) X.toRingedSpace.sheaf
      (structureRingMap (h₀ ≫ j₀))
      (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀)
      (baseInverseImageRingMap h₀ j₀) (baseInverseImageRingMap_comp h₀ j₀).symm,
    F.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Commutativity of `conormalBaseMap` and `L_u_negOne` with `(trivSeqComp π).f` and
`trivTensorBaseMap`. -/
lemma conormalBaseMap_L_u_negOne_eq (π : CurveCover K C D) (z : ramSupport π) :
    ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ (L_u_negOne π z : _ ⟶ (ramShortComplex π z).X₁)) ≫
        (ramShortComplex π z).f =
      ((stalkTotXΩ π z).map (trivSeqComp π).f ≫ (stalkTotXΩ π z).map (trivTensorBaseMap π)) ≫ L_u_0 π z :=
  @map_comp_lift_split (triv𝒟₀ π).C_A.toScheme _ _ (trivH₀ π) (trivJ₀ K D)
    _ _ (stalkTotXΩ π z) _ _ (L_u_negOne π z) (L_u_0 π z) (ramShortComplex π z).f (L_u_negOne_comp_f π z)

private lemma trivTensorBaseMap_rs_td_var {X Y S : RingedSpace.{u, u}} (h₀ : X ⟶ Y) (j₀ : Y ⟶ S)
    (U : Opens X.carrier) (s : X.sheaf.obj.obj (op U)) :
    let J := siteTop X.carrier
    let B_tot := X.sheaf
    let R₂ := inverseImageBaseRing (h₀ ≫ j₀); let R₁ := inverseImageSheaf h₀
    ((trivTensorBaseMap_rs h₀ j₀).val.app (op U))
      (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot
        (presCoeff R₂ (underlyingPresheaf J B_tot))
        (presMap R₂ B_tot (structureRingMap (h₀ ≫ j₀)) (underlyingPresheaf J B_tot) (𝟙 _)) (op U)
        ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)) =
      tensorDifferential.{u, u, u, u} J R₁ (presFree R₁ (underlyingPresheaf J B_tot)) B_tot
        (presCoeff R₁ (underlyingPresheaf J B_tot))
        (canonicalPresentation J R₁ B_tot (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀))
        (op U) ((freeAlgebraSheafVariable J R₁ (underlyingPresheaf J B_tot)).app (op U) s) := by
  dsimp only [trivTensorBaseMap_rs]
  exact trivTensorBaseMapAbs_td_var (siteTop X.carrier) (inverseImageBaseRing (h₀ ≫ j₀)) (inverseImageSheaf h₀)
    X.sheaf (structureRingMap (h₀ ≫ j₀))
    (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h₀)
    (baseInverseImageRingMap h₀ j₀) (baseInverseImageRingMap_comp h₀ j₀).symm (op U) s

omit [CharZero K] in
/-- Compatibility of `trivTensorBaseMap` on variable tensor differentials `1 ⊗ d([s])`. -/
lemma trivTensorBaseMap_td_var (π : CurveCover K C D)
    (U : (triv𝒟₀ π).C_A.toScheme.Opens) (s : Γ((triv𝒟₀ π).C_A.toScheme, U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier
    let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let R₁ := inverseImageSheaf (trivH₀ π)
    ((trivTensorBaseMap_rs (trivH₀ π) (trivJ₀ K D)).val.app (op U))
      (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot
        (presCoeff R₂ (underlyingPresheaf J B_tot))
        (presMap R₂ B_tot (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf J B_tot) (𝟙 _)) (op U)
        ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)) =
      tensorDifferential.{u, u, u, u} J R₁ (presFree R₁ (underlyingPresheaf J B_tot)) B_tot
        (presCoeff R₁ (underlyingPresheaf J B_tot))
        (canonicalPresentation J R₁ B_tot (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap (trivH₀ π)))
        (op U) ((freeAlgebraSheafVariable J R₁ (underlyingPresheaf J B_tot)).app (op U) s) :=
  trivTensorBaseMap_rs_td_var (trivH₀ π) (trivJ₀ K D) U s

end LocalChartStalkHelpers

end StalkComparison

end SimplyBranched.Deformation
