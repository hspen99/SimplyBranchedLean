/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderBridgeBase

/-!
# Derived-to-stalk bridge for first-order formal deformation compatibility (Part 2)

Sections 3–5: exact functor transport of `twoTerm` and stalk homotopy inverses,
power-series coefficient extraction, and first-order stalk transport setup / pullback cancellation.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SimplyBranched.Deformation SimplyBranched.CurveCover
open scoped TensorProduct SimplexCategory
universe u
namespace SimplyBranched.Deformation
attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] CategoryTheory.sheafCompose
open DerivedCategory (Q singleFunctor Q_map_eq_of_homotopy descShortComplex_triangleOfSESδ_assoc)
open HomologicalComplex (double doubleXIso₀ doubleXIso₁ mkHomFromDouble mkHomFromDouble_f₀ mkHomFromDouble_f₁
  isZero_double_X from_double_hom_ext double_d double_d_eq_zero₀ singleObjXSelf comp_f)
open CochainComplex (mappingCone doubleProjQ doubleProjQ_naturality doubleToMappingCone)
open Algebra.Extension (Cotangent CotangentSpace)
open AlgebraicGeometry.RingedSpaceThickening (structureRingMap inverseImageBaseRing AlgebraSquareZeroExtension prescribedIdealSection)
open AlgebraicGeometry.RingedSpaceThickening.NaiveCotangentTwoTerm (ofDoubleNegOne conormalExtClass)
open AlgebraicGeometry.SheafOfModules (stalkMap_germ stalkFunctor_additive)
open Stacks.SheafOfModules (canonicalConormalSequence naiveCotangentComplexComparison presentationConormalMap presentationTensorMap
  freeAlgebraMap freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap freeAlgebraMap_comp_presentation
  freeAlgebraStalkBackHom stalkExtensionHomBack)
open Stacks.Sites.Conormal (conormalSequence conormalSheafMapOfFac tensorSheafMapOfFac
  conormalSequenceStalkMapF conormalSequenceStalkMapF_eq_cotangentComplex'
  conormalSheafMapOfFacStalk_eq_cotangentMap tensorSheafMapOfFacStalk_eq_cotangentSpaceMap
  conormalSheafStalk_ringCat_smul_eq tensorDifferentialsSheafStalk_ringCat_smul_eq stalkExtension stalkExtensionHom
  stalkAlgebraBase kernelIdeal stalkKernelIdeal conormalSheaf tensorDifferentialsSheaf conormalDesc_conormalClass
  conormalSheafStalkLinearEquiv conormalSheafStalkLinearEquiv_germ_conormalClass cotangentSpaceStalkLinearEquiv
  conormalClass stalkMap_surjective)
open Stacks.Sites.FreeAlgebra (underlyingPresheaf freeAlgebraSheafCoefficientMap_comp_desc)
open Stacks.Sheaves.RingedSpaceDifferentials (inverseImageSheaf inverseImageStructureMap moduleOfDifferentials
  universalDerivation differentialMap_isDifferentialMap)
open SemilinearStalk (commStalkRingEquiv)
open Stacks.RelativeDifferentialStalk (algebraStalk)
open Stacks.RingedSpace (stalkRingMap stalkModulePullbackFunctorIso stalkBaseChange)
open SimplyBranched (stalkModulePullbackFunctorIso_inv_app_unit)
open TopCat.Presheaf (exists_germ_eq stalkCongr_hom germ_stalkSpecializes_apply)

/-! ### Section 3: Exact functor transport of `twoTerm` and stalk homotopy inverses -/
section StalkDerivedComparison
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
/-- An additive functor `F` commutes with `HomologicalComplex.double` in degrees `-1` and `0`. -/
def mapDoubleIso (F : C ⥤ D) [F.Additive] {X₀ X₁ : C} (d : X₀ ⟶ X₁) : double (F.map d) upRel ≅ (F.mapHomologicalComplex upC).obj (double d upRel) :=
  let hi : upC.Rel (-1) 0 := upRel
  let h : (-1 : ℤ) ≠ 0 := by decide
  let φ : double (F.map d) hi ⟶ (F.mapHomologicalComplex upC).obj (double d hi) := mkHomFromDouble hi h (F.map (doubleXIso₀ d hi).inv) (F.map (doubleXIso₁ d hi h).inv)
    (by dsimp only [Functor.mapHomologicalComplex_obj_d]; rw [double_d d hi h, ← F.map_comp, ← F.map_comp, Iso.inv_hom_id_assoc])
    (fun k _ => by dsimp only [Functor.mapHomologicalComplex_obj_d]; rw [double_d_eq_zero₀ d hi 0 k h.symm, F.map_zero, Limits.comp_zero])
  have _ : ∀ n, IsIso (φ.f n) := fun n => by
    by_cases h0 : n = (-1 : ℤ)
    · subst h0; rw [mkHomFromDouble_f₀]; infer_instance
    · by_cases h1 : n = 0
      · subst h1; rw [mkHomFromDouble_f₁]; infer_instance
      · have hz₁ := isZero_double_X (F.map d) hi n h0 h1; rw [hz₁.eq_of_src (φ.f n) (hz₁.iso (F.map_isZero (isZero_double_X d hi n h0 h1))).hom]; infer_instance
  have _ : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ; asIso φ
@[simp] lemma mapDoubleIso_hom_f₀ (F : C ⥤ D) [F.Additive] {X₀ X₁ : C} (d : X₀ ⟶ X₁) : (mapDoubleIso F d).hom.f (-1) = (doubleXIso₀ (F.map d) upRel).hom ≫ F.map (doubleXIso₀ d upRel).inv := by
  dsimp only [mapDoubleIso, asIso_hom]; exact mkHomFromDouble_f₀ _ _ _ _ _ _
@[simp] lemma mapDoubleIso_hom_f₁ (F : C ⥤ D) [F.Additive] {X₀ X₁ : C} (d : X₀ ⟶ X₁) : (mapDoubleIso F d).hom.f 0 = (doubleXIso₁ (F.map d) upRel (by decide)).hom ≫ F.map (doubleXIso₁ d upRel (by decide)).inv := by
  dsimp only [mapDoubleIso, asIso_hom]; exact mkHomFromDouble_f₁ _ _ _ _ _ _
lemma mapDoubleIso_inv_f₀ (F : C ⥤ D) [F.Additive] {X₀ X₁ : C} (d : X₀ ⟶ X₁) : (mapDoubleIso F d).inv.f (-1) = F.map (doubleXIso₀ d upRel).hom ≫ (doubleXIso₀ (F.map d) upRel).inv := by
  let L := F.map (doubleXIso₀ d upRel).hom ≫ (doubleXIso₀ (F.map d) upRel).inv
  have hL : L ≫ (mapDoubleIso F d).hom.f (-1) = 𝟙 _ := by simp only [L, mapDoubleIso_hom_f₀, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id]
  have hid := congrArg (·.f (-1)) (mapDoubleIso F d).hom_inv_id; simp only [comp_f, HomologicalComplex.id_f] at hid
  rw [← Category.id_comp ((mapDoubleIso F d).inv.f (-1))]; change 𝟙 (F.obj ((double d upRel).X (-1))) ≫ _ = _; rw [← hL, Category.assoc, hid, Category.comp_id]
lemma mapDoubleIso_inv_f₁ (F : C ⥤ D) [F.Additive] {X₀ X₁ : C} (d : X₀ ⟶ X₁) : (mapDoubleIso F d).inv.f 0 = F.map (doubleXIso₁ d upRel (by decide)).hom ≫ (doubleXIso₁ (F.map d) upRel (by decide)).inv := by
  let L := F.map (doubleXIso₁ d upRel (by decide)).hom ≫ (doubleXIso₁ (F.map d) upRel (by decide)).inv
  have hL : L ≫ (mapDoubleIso F d).hom.f 0 = 𝟙 _ := by simp only [L, mapDoubleIso_hom_f₁, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id]
  have hid := congrArg (·.f 0) (mapDoubleIso F d).hom_inv_id; simp only [comp_f, HomologicalComplex.id_f] at hid
  rw [← Category.id_comp ((mapDoubleIso F d).inv.f 0)]; change 𝟙 (F.obj ((double d upRel).X 0)) ≫ _ = _; rw [← hL, Category.assoc, hid, Category.comp_id]
set_option backward.isDefEq.respectTransparency false in
/-- An exact functor transports `(ofDoubleNegOne d).conormalExtClass G f` to `(ofDoubleNegOne (F.map d)).conormalExtClass (F.obj G) (F.map f)`. -/
theorem mapDerivedCategory_conormalExtClass [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {X₀ X₁ G : C} (d : X₀ ⟶ X₁) (f : X₀ ⟶ G) :
    Q.map (mapDoubleIso F d).hom ≫ F.mapDerivedCategoryFactors.inv.app _ ≫ F.mapDerivedCategory.map ((ofDoubleNegOne d).conormalExtClass G f) ≫ (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app _ ≫ ((F.mapDerivedCategorySingleFunctor 0).hom.app G)⟦(1 : ℤ)⟧' =
      (ofDoubleNegOne (F.map d)).conormalExtClass (F.obj G) (F.map f) := by
  let hi : upC.Rel (-1) 0 := upRel
  let FC := F.mapHomologicalComplex upC; let FD := F.mapDerivedCategory; let εD := F.mapDerivedCategoryFactors; let σ := FD.commShiftIso (1 : ℤ); let ξ₁ := (F.mapCochainComplexSingleFunctor 0).hom
  let φ := (HomologicalComplex.single C upC 0).map d; let φ' := (HomologicalComplex.single D upC 0).map (F.map d); let η₀ := ξ₁.app X₀; let η₁ := ξ₁.app X₁
  have hnat : FC.map φ ≫ η₁ = η₀ ≫ φ' := ξ₁.naturality d
  let δφ : mappingCone φ ⟶ ((HomologicalComplex.single C upC 0).obj X₀)⟦(1 : ℤ)⟧ := (mappingCone.triangle φ).mor₃
  let δφF : mappingCone (FC.map φ) ⟶ (FC.obj ((HomologicalComplex.single C upC 0).obj X₀))⟦(1 : ℤ)⟧ := (mappingCone.triangle (FC.map φ)).mor₃
  have hη₀ : F.map (singleObjXSelf upC 0 X₀).inv ≫ η₀.f 0 = (singleObjXSelf upC 0 (F.obj X₀)).inv := by simp [η₀, ξ₁, Functor.mapCochainComplexSingleFunctor, HomologicalComplex.singleMapHomologicalComplex, singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]; exact F.map_id _
  have hη₁ : F.map (singleObjXSelf upC 0 X₁).inv ≫ η₁.f 0 = (singleObjXSelf upC 0 (F.obj X₁)).inv := by simp [η₁, ξ₁, Functor.mapCochainComplexSingleFunctor, HomologicalComplex.singleMapHomologicalComplex, singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]; exact F.map_id _
  have hd2m : (mapDoubleIso F d).hom ≫ FC.map (doubleToMappingCone d hi) ≫ (mappingCone.mapHomologicalComplexIso φ F).hom ≫ mappingCone.map _ φ' η₀ η₁ hnat = doubleToMappingCone (F.map d) hi := by
    apply from_double_hom_ext
    · rw [comp_f, comp_f, comp_f, Functor.mapHomologicalComplex_map_f, doubleToMappingCone, mkHomFromDouble_f₀]; change (mapDoubleIso F d).hom.f (-1) ≫ F.map ((doubleXIso₀ d hi).hom ≫ (singleObjXSelf upC 0 X₀).inv ≫ (mappingCone.inl φ).v 0 (-1) (by decide)) ≫ _ = _
      have hinl : F.map ((mappingCone.inl φ).v 0 (-1) (by decide)) ≫ (mappingCone.mapHomologicalComplexIso φ F).hom.f (-1) = (mappingCone.inl (FC.map φ)).v 0 (-1) (by decide) := by
        change _ ≫ (mappingCone.mapHomologicalComplexXIso φ F (-1)).hom = _; rw [mappingCone.mapHomologicalComplexXIso_eq φ F (-1) 0 rfl, mappingCone.mapHomologicalComplexXIso'_hom, Preadditive.comp_add, ← F.map_comp_assoc, ← F.map_comp_assoc, mappingCone.inl_v_fst_v, mappingCone.inl_v_snd_v, F.map_id, F.map_zero, Category.id_comp, Limits.zero_comp, add_zero]
      rw [mapDoubleIso_hom_f₀, Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id_assoc, F.map_comp, Category.assoc, ← Category.assoc _ ((mappingCone.mapHomologicalComplexIso φ F).hom.f (-1)), hinl, mappingCone.map, mappingCone.inl_v_desc_f _ _ _ _ 0 (-1) (by decide)]
      rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add (-1)) 0 0 (-1) (add_zero 0) (zero_add (-1)), CochainComplex.HomComplex.Cochain.ofHom_v]
      rw [← Category.assoc (F.map (singleObjXSelf upC 0 X₀).inv), hη₀, doubleToMappingCone, mkHomFromDouble_f₀]
    · rw [comp_f, comp_f, comp_f, Functor.mapHomologicalComplex_map_f, doubleToMappingCone, mkHomFromDouble_f₁]; change (mapDoubleIso F d).hom.f 0 ≫ F.map ((doubleXIso₁ d hi (by decide)).hom ≫ (singleObjXSelf upC 0 X₁).inv ≫ (mappingCone.inr φ).f 0) ≫ _ = _
      rw [mapDoubleIso_hom_f₁, Category.assoc, ← F.map_comp_assoc, Iso.inv_hom_id_assoc, F.map_comp, Category.assoc, ← Category.assoc (F.map ((mappingCone.inr φ).f 0)),
        show F.map ((mappingCone.inr φ).f 0) ≫ (mappingCone.mapHomologicalComplexIso φ F).hom.f 0 = (mappingCone.inr (FC.map φ)).f 0 from HomologicalComplex.congr_hom (mappingCone.map_inr φ F) 0]
      dsimp only [mappingCone.map]; rw [mappingCone.inr_f_desc_f, comp_f, ← Category.assoc (F.map (singleObjXSelf upC 0 X₁).inv), hη₁]; rw [doubleToMappingCone, mkHomFromDouble_f₁]
  have htri : Q.map (mappingCone.map _ φ' η₀ η₁ hnat) ≫ (Q.mapTriangle.obj (mappingCone.triangle φ')).mor₃ = (Q.mapTriangle.obj (mappingCone.triangle (FC.map φ))).mor₃ ≫ (Q.map η₀)⟦(1 : ℤ)⟧' := ((Q.mapTriangle.map (mappingCone.triangleMap _ φ' η₀ η₁ hnat)).comm₃).symm
  have he : (Q.mapIso (CochainComplex.doubleIsoMappingCone d upRel)).hom = Q.map (doubleToMappingCone d upRel) := rfl
  dsimp only [conormalExtClass, ofDoubleNegOne, AlgebraicGeometry.RingedSpaceThickening.NaiveCotangentTwoTerm.ofDouble, CochainComplex.doubleProjQ]
  rw [he]; simp only [Functor.map_comp, Category.assoc]
  change _ ≫ εD.inv.app _ ≫ FD.map (Q.map (doubleToMappingCone d hi)) ≫ _ = _
  dsimp only [FD, εD]
  have hε₁ := εD.inv.naturality (doubleToMappingCone d hi); dsimp only [Functor.comp_map, εD, FD] at hε₁
  rw [← Category.assoc _ (F.mapDerivedCategory.map _), ← hε₁, Category.assoc]
  change _ ≫ Q.map (FC.map (doubleToMappingCone d hi)) ≫ _ = _
  rw [show (Q.mapTriangle.obj (mappingCone.triangle φ)).mor₃ = Q.map δφ ≫ (Q.commShiftIso (1 : ℤ)).hom.app _ from rfl, Functor.map_comp, Category.assoc]
  have hε₂ := εD.inv.naturality δφ; dsimp only [Functor.comp_map, εD, FD] at hε₂
  rw [← Category.assoc _ (F.mapDerivedCategory.map _), ← hε₂, Category.assoc]
  have hinv_f : εD.inv.app ((HomologicalComplex.single C upC 0).obj X₀) ≫ FD.map ((singleFunctor C 0).map f) ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app G = Q.map η₀ ≫ (singleFunctor D 0).map (F.map f) := by
    change εD.inv.app _ ≫ FD.map (Q.map ((HomologicalComplex.single C _ 0).map f)) ≫ _ = _
    dsimp only [FD, εD]
    have hε₃ := εD.inv.naturality ((HomologicalComplex.single C upC 0).map f); dsimp only [Functor.comp_map, εD, FD] at hε₃
    rw [← Category.assoc _ (F.mapDerivedCategory.map _), ← hε₃, Category.assoc, Functor.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app, ← Functor.map_comp]
    change Q.map _ = Q.map η₀ ≫ Q.map ((HomologicalComplex.single D upC 0).map (F.map f)); rw [← Functor.map_comp]; exact congrArg Q.map (ξ₁.naturality f)
  have hsingle_f : (εD.inv.app ((HomologicalComplex.single C upC 0).obj X₀))⟦(1 : ℤ)⟧' ≫ σ.inv.app ((singleFunctor C 0).obj X₀) ≫ FD.map (((singleFunctor C 0).map f)⟦(1 : ℤ)⟧') ≫ σ.hom.app ((singleFunctor C 0).obj G) ≫ ((F.mapDerivedCategorySingleFunctor 0).hom.app G)⟦(1 : ℤ)⟧' = (Q.map η₀)⟦(1 : ℤ)⟧' ≫ ((singleFunctor D 0).map (F.map f))⟦(1 : ℤ)⟧' := by
    have hσ := σ.inv.naturality ((singleFunctor C 0).map f); dsimp only [Functor.comp_map] at hσ
    have h1 : σ.inv.app ((singleFunctor C 0).obj X₀) ≫ FD.map (((singleFunctor C 0).map f)⟦(1 : ℤ)⟧') ≫ σ.hom.app ((singleFunctor C 0).obj G) = (FD.map ((singleFunctor C 0).map f))⟦(1 : ℤ)⟧' := by
      rw [← Category.assoc, ← hσ, Category.assoc, σ.inv_hom_id_app, Category.comp_id]
    calc _ = (εD.inv.app ((HomologicalComplex.single C upC 0).obj X₀))⟦(1 : ℤ)⟧' ≫
          (σ.inv.app ((singleFunctor C 0).obj X₀) ≫ FD.map (((singleFunctor C 0).map f)⟦(1 : ℤ)⟧') ≫ σ.hom.app ((singleFunctor C 0).obj G)) ≫
          ((F.mapDerivedCategorySingleFunctor 0).hom.app G)⟦(1 : ℤ)⟧' := by simp only [Category.assoc]
      _ = (εD.inv.app ((HomologicalComplex.single C upC 0).obj X₀))⟦(1 : ℤ)⟧' ≫ (FD.map ((singleFunctor C 0).map f))⟦(1 : ℤ)⟧' ≫ ((F.mapDerivedCategorySingleFunctor 0).hom.app G)⟦(1 : ℤ)⟧' := by rw [h1]
      _ = (εD.inv.app ((HomologicalComplex.single C upC 0).obj X₀))⟦(1 : ℤ)⟧' ≫ (FD.map ((singleFunctor C 0).map f) ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app G)⟦(1 : ℤ)⟧' := by rw [← (CategoryTheory.shiftFunctor (DerivedCategory D) (1 : ℤ)).map_comp]
      _ = (εD.inv.app ((HomologicalComplex.single C upC 0).obj X₀) ≫ FD.map ((singleFunctor C 0).map f) ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app G)⟦(1 : ℤ)⟧' := by rw [← (CategoryTheory.shiftFunctor (DerivedCategory D) (1 : ℤ)).map_comp]
      _ = (Q.map η₀ ≫ (singleFunctor D 0).map (F.map f))⟦(1 : ℤ)⟧' := congrArg (CategoryTheory.shiftFunctor (DerivedCategory D) (1 : ℤ)).map hinv_f
      _ = (Q.map η₀)⟦(1 : ℤ)⟧' ≫ ((singleFunctor D 0).map (F.map f))⟦(1 : ℤ)⟧' := (CategoryTheory.shiftFunctor (DerivedCategory D) (1 : ℤ)).map_comp _ _
  have hcomm : εD.inv.app ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj ((HomologicalComplex.single C upC 0).obj X₀)) ≫ FD.map ((Q.commShiftIso (1 : ℤ)).hom.app ((HomologicalComplex.single C upC 0).obj X₀)) ≫ σ.hom.app ((singleFunctor C 0).obj X₀) =
      Q.map ((FC.commShiftIso (1 : ℤ)).hom.app ((HomologicalComplex.single C upC 0).obj X₀)) ≫ (Q.commShiftIso (1 : ℤ)).hom.app (FC.obj ((HomologicalComplex.single C upC 0).obj X₀)) ≫ (εD.inv.app ((HomologicalComplex.single C upC 0).obj X₀))⟦(1 : ℤ)⟧' := by
    simp [εD, σ, FC, FD, NatTrans.shift_app, Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_inv_app, ← Functor.map_comp_assoc]
  have hmid : εD.inv.app ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj ((HomologicalComplex.single C upC 0).obj X₀)) ≫ FD.map ((Q.commShiftIso (1 : ℤ)).hom.app ((HomologicalComplex.single C upC 0).obj X₀)) ≫ FD.map (((singleFunctor C 0).map f)⟦(1 : ℤ)⟧') ≫ σ.hom.app ((singleFunctor C 0).obj G) ≫ ((F.mapDerivedCategorySingleFunctor 0).hom.app G)⟦(1 : ℤ)⟧' =
      Q.map ((FC.commShiftIso (1 : ℤ)).hom.app ((HomologicalComplex.single C upC 0).obj X₀)) ≫ (Q.commShiftIso (1 : ℤ)).hom.app (FC.obj ((HomologicalComplex.single C upC 0).obj X₀)) ≫ (Q.map η₀)⟦(1 : ℤ)⟧' ≫ ((singleFunctor D 0).map (F.map f))⟦(1 : ℤ)⟧' := by
    calc _ = (εD.inv.app ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj ((HomologicalComplex.single C upC 0).obj X₀)) ≫ FD.map ((Q.commShiftIso (1 : ℤ)).hom.app ((HomologicalComplex.single C upC 0).obj X₀)) ≫ σ.hom.app ((singleFunctor C 0).obj X₀)) ≫
          σ.inv.app ((singleFunctor C 0).obj X₀) ≫ FD.map (((singleFunctor C 0).map f)⟦(1 : ℤ)⟧') ≫ σ.hom.app ((singleFunctor C 0).obj G) ≫ ((F.mapDerivedCategorySingleFunctor 0).hom.app G)⟦(1 : ℤ)⟧' := by
            simp only [Category.assoc, σ.hom_inv_id_app_assoc]
      _ = Q.map ((FC.commShiftIso (1 : ℤ)).hom.app ((HomologicalComplex.single C upC 0).obj X₀)) ≫ (Q.commShiftIso (1 : ℤ)).hom.app (FC.obj ((HomologicalComplex.single C upC 0).obj X₀)) ≫ (εD.inv.app ((HomologicalComplex.single C upC 0).obj X₀))⟦(1 : ℤ)⟧' ≫
          σ.inv.app ((singleFunctor C 0).obj X₀) ≫ FD.map (((singleFunctor C 0).map f)⟦(1 : ℤ)⟧') ≫ σ.hom.app ((singleFunctor C 0).obj G) ≫ ((F.mapDerivedCategorySingleFunctor 0).hom.app G)⟦(1 : ℤ)⟧' := by
            rw [hcomm]; simp only [Category.assoc]
      _ = _ := by rw [hsingle_f]
  have h1' : (Q.mapTriangle.obj (mappingCone.triangle (FC.map φ))).mor₃ = Q.map δφF ≫ (Q.commShiftIso (1 : ℤ)).hom.app _ := rfl
  calc _ = Q.map (mapDoubleIso F d).hom ≫ Q.map (FC.map (doubleToMappingCone d hi)) ≫ Q.map (FC.map δφ) ≫ Q.map ((FC.commShiftIso (1 : ℤ)).hom.app _) ≫ (Q.commShiftIso (1 : ℤ)).hom.app _ ≫ (Q.map η₀)⟦(1 : ℤ)⟧' ≫ ((singleFunctor D 0).map (F.map f))⟦(1 : ℤ)⟧' := by rw [hmid]
    _ = Q.map (mapDoubleIso F d).hom ≫ Q.map (FC.map (doubleToMappingCone d hi)) ≫ Q.map (mappingCone.mapHomologicalComplexIso φ F).hom ≫ (Q.mapTriangle.obj (mappingCone.triangle (FC.map φ))).mor₃ ≫ (Q.map η₀)⟦(1 : ℤ)⟧' ≫ ((singleFunctor D 0).map (F.map f))⟦(1 : ℤ)⟧' := by
      rw [← Category.assoc (Q.map (FC.map δφ)) (Q.map ((FC.commShiftIso (1 : ℤ)).hom.app _)), ← Functor.map_comp Q (FC.map δφ) ((FC.commShiftIso (1 : ℤ)).hom.app _),
        show FC.map δφ ≫ (FC.commShiftIso (1 : ℤ)).hom.app _ = (mappingCone.mapHomologicalComplexIso φ F).hom ≫ δφF from mappingCone.map_δ φ F, Functor.map_comp, Category.assoc, ← Category.assoc (Q.map δφF) ((Q.commShiftIso (1 : ℤ)).hom.app _), ← h1']
    _ = Q.map ((mapDoubleIso F d).hom ≫ FC.map (doubleToMappingCone d hi) ≫ (mappingCone.mapHomologicalComplexIso φ F).hom) ≫ (Q.mapTriangle.obj (mappingCone.triangle (FC.map φ))).mor₃ ≫ (Q.map η₀)⟦(1 : ℤ)⟧' ≫ ((singleFunctor D 0).map (F.map f))⟦(1 : ℤ)⟧' := by simp only [Category.assoc, Functor.map_comp]
    _ = Q.map ((mapDoubleIso F d).hom ≫ FC.map (doubleToMappingCone d hi) ≫ (mappingCone.mapHomologicalComplexIso φ F).hom ≫ mappingCone.map _ φ' η₀ η₁ hnat) ≫ (Q.mapTriangle.obj (mappingCone.triangle φ')).mor₃ ≫ ((singleFunctor D 0).map (F.map f))⟦(1 : ℤ)⟧' := by
      have h := congrArg (Q.map ((mapDoubleIso F d).hom ≫ FC.map (doubleToMappingCone d hi) ≫ (mappingCone.mapHomologicalComplexIso φ F).hom) ≫ · ≫ ((singleFunctor D 0).map (F.map f))⟦(1 : ℤ)⟧') htri.symm
      simpa only [Category.assoc, Functor.map_comp] using h
    _ = _ := by rw [hd2m]; rfl
end
lemma mapDoubleIso_comp_hom {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Abelian 𝒜] [Abelian ℬ] [Abelian 𝒞] (F : 𝒜 ⥤ ℬ) (G : ℬ ⥤ 𝒞) [F.Additive] [G.Additive] {X₀ X₁ : 𝒜} (d : X₀ ⟶ X₁) :
    (mapDoubleIso (F ⋙ G) d).hom = (mapDoubleIso G (F.map d)).hom ≫ (G.mapHomologicalComplex _).map (mapDoubleIso F d).hom := by apply from_double_hom_ext <;> simp [comp_f, mapDoubleIso_hom_f₀, mapDoubleIso_hom_f₁, Category.assoc]
lemma exact_Q_comp_eq_id {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Abelian 𝒞] [Abelian 𝒟] [HasDerivedCategory 𝒞] [HasDerivedCategory 𝒟] (H : 𝒞 ⥤ 𝒟) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {K L : CochainComplex 𝒞 ℤ} (g : L ⟶ K) (f : K ⟶ L) (h : Q.map g ≫ Q.map f = 𝟙 _) : Q.map ((H.mapHomologicalComplex _).map g) ≫ Q.map ((H.mapHomologicalComplex _).map f) = 𝟙 _ := by
  have hm := congrArg H.mapDerivedCategory.map h; rw [H.mapDerivedCategory.map_comp, H.mapDerivedCategory.map_id] at hm; have h1 := H.mapDerivedCategoryFactors.inv.naturality g; have h2 := H.mapDerivedCategoryFactors.inv.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map] at h1 h2; apply (cancel_mono (H.mapDerivedCategoryFactors.inv.app L)).mp
  rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc, hm, Category.comp_id, Category.id_comp]
/-- Two chain maps between two-term `ModuleCat` complexes differing by a homotopy `h : X₁ ⟶ Y₀` agree in the derived category. -/
theorem doubleHomotopy_of_twoTerm {R : Type u} [CommRing R] {X₀ X₁ Y₀ Y₁ : ModuleCat.{u} R} {d₁ : X₀ ⟶ X₁} {d₂ : Y₀ ⟶ Y₁} (f g : double d₁ upRel ⟶ double d₂ upRel) (h : X₁ ⟶ Y₀)
    (hf1 : f.f (-1) - g.f (-1) = (doubleXIso₀ d₁ _).hom ≫ (d₁ ≫ h) ≫ (doubleXIso₀ d₂ _).inv) (hf0 : f.f 0 - g.f 0 = (doubleXIso₁ d₁ _ (by decide)).hom ≫ (h ≫ d₂) ≫ (doubleXIso₁ d₂ _ (by decide)).inv) : Q.map f = Q.map g := by
  let hi : upC.Rel (-1) 0 := by decide
  refine Q_map_eq_of_homotopy (ModuleCat.{u} R) ({
    hom := fun i j => if hi0 : i = 0 then if hj1 : j = -1 then eqToHom (by rw [hi0]) ≫ (doubleXIso₁ d₁ hi (by decide)).hom ≫ h ≫ (doubleXIso₀ d₂ hi).inv ≫ eqToHom (by rw [hj1]) else 0 else 0
    zero := fun i j w => by
      split_ifs with hi0 hj1
      · exact False.elim (w (by subst hi0 hj1; decide))
      · rfl
      · rfl
    comm := fun i => by
      by_cases hi1 : i = (-1 : ℤ)
      · subst hi1; rw [dNext_eq _ (show upC.Rel (-1) 0 from by decide), prevD_eq _ (show upC.Rel (-2) (-1) from by decide)]; simp only [↓reduceDIte, show (-1 : ℤ) ≠ 0 by decide, Category.id_comp, Category.comp_id, eqToHom_refl, Limits.zero_comp, add_zero]
        rw [double_d d₁ hi (by decide)]; exact eq_add_of_sub_eq (by rw [hf1]; simp only [Category.assoc, Iso.inv_hom_id_assoc])
      · by_cases hi0 : i = 0
        · subst hi0; rw [dNext_eq _ (show upC.Rel 0 1 from by decide), prevD_eq _ (show upC.Rel (-1) 0 from by decide)]; simp only [↓reduceDIte, show (1 : ℤ) ≠ 0 by decide, Category.id_comp, Category.comp_id, eqToHom_refl, Limits.comp_zero, zero_add]
          rw [double_d d₂ hi (by decide)]; exact eq_add_of_sub_eq (by rw [hf0]; simp only [Category.assoc, Iso.inv_hom_id_assoc])
        · exact (isZero_double_X d₁ hi i hi1 hi0).eq_of_src _ _ } : Homotopy f g)
section
variable {C : Type*} [Category* C] [Abelian C]
/-- Build a chain map between two-term `HomologicalComplex.double` objects in degrees `-1, 0`. -/
def mkDoubleHom {X₀ X₁ Y₀ Y₁ : C} {d₁ : X₀ ⟶ X₁} {d₂ : Y₀ ⟶ Y₁} (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁) (h : d₁ ≫ q = p ≫ d₂) : double d₁ upRel ⟶ double d₂ upRel :=
  mkHomFromDouble upRel (by decide) (p ≫ (doubleXIso₀ d₂ upRel).inv) (q ≫ (doubleXIso₁ d₂ upRel (by decide)).inv)
    (by rw [double_d _ upRel (by decide), Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc p, h.symm, Category.assoc])
    (fun k _ => by rw [double_d_eq_zero₀ d₂ upRel 0 k (by decide), Limits.comp_zero])
lemma mkDoubleHom_f_negOne {X₀ X₁ Y₀ Y₁ : C} {d₁ : X₀ ⟶ X₁} {d₂ : Y₀ ⟶ Y₁} (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁) (h : d₁ ≫ q = p ≫ d₂) :
    (mkDoubleHom p q h).f (-1) = (doubleXIso₀ d₁ upRel).hom ≫ p ≫ (doubleXIso₀ d₂ upRel).inv := by
  dsimp only [mkDoubleHom]; exact mkHomFromDouble_f₀ upRel (by decide) _ _ _ _
lemma mkDoubleHom_f_zero {X₀ X₁ Y₀ Y₁ : C} {d₁ : X₀ ⟶ X₁} {d₂ : Y₀ ⟶ Y₁} (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁) (h : d₁ ≫ q = p ≫ d₂) :
    (mkDoubleHom p q h).f 0 = (doubleXIso₁ d₁ upRel (by decide)).hom ≫ q ≫ (doubleXIso₁ d₂ upRel (by decide)).inv := by
  dsimp only [mkDoubleHom]; exact mkHomFromDouble_f₁ upRel (by decide) _ _ _ _
/-- Degree-0 map from `double f` to `single 0 X₃` associated to `g : X₁ ⟶ X₃` (`f ≫ g = 0`). -/
def mkHomToSingle {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} (g : X₂ ⟶ X₃) (hfg : f ≫ g = 0) : double f upRel ⟶ (HomologicalComplex.single C upC 0).obj X₃ :=
  mkHomFromDouble upRel (by decide) (0 : X₁ ⟶ _) (g ≫ (singleObjXSelf upC 0 X₃).inv)
    (by rw [← Category.assoc, hfg, zero_comp, zero_comp])
    (fun k _ => by rw [HomologicalComplex.single_obj_d, Limits.comp_zero])
set_option backward.isDefEq.respectTransparency false in
/-- Relating a short exact sequence's `Ext¹` class to `(ofDoubleNegOne S.f).conormalExtClass`. -/
theorem Q_map_mkHomToSingle_comp_extClass [HasExt.{u} C] [HasDerivedCategory C] (S : ShortComplex C) (hS : S.ShortExact) (Z : C) (φ : S.X₁ ⟶ Z) :
    Q.map (mkHomToSingle S.g S.zero) ≫ (hS.extClass.comp (Abelian.Ext.mk₀ φ) (add_zero 1)).hom = (ofDoubleNegOne S.f).conormalExtClass Z φ := by
  let S' := S.map (HomologicalComplex.single C upC 0)
  have hm : doubleToMappingCone S.f upRel ≫ mappingCone.descShortComplex S' = mkHomToSingle S.g S.zero := by
    apply from_double_hom_ext
    · rw [comp_f, doubleToMappingCone, mkHomFromDouble_f₀, mkHomToSingle, mkHomFromDouble_f₀, Category.assoc, Category.assoc]
      change _ ≫ _ ≫ (mappingCone.inl S'.f).v 0 (-1) (by decide) ≫ (mappingCone.descShortComplex S').f (-1) = _
      rw [mappingCone.inl_v_descShortComplex_f S' 0 (-1) (by decide)]; simp only [Limits.comp_zero]
    · rw [comp_f, doubleToMappingCone, mkHomFromDouble_f₁, mkHomToSingle, mkHomFromDouble_f₁, Category.assoc, Category.assoc]
      change _ ≫ _ ≫ (mappingCone.inr S'.f).f 0 ≫ (mappingCone.descShortComplex S').f 0 = _
      rw [mappingCone.inr_f_descShortComplex_f S' 0]; dsimp only [S', ShortComplex.map_g]; rw [HomologicalComplex.single_map_f_self _ 0 S.g, Iso.inv_hom_id_assoc]
  rw [Abelian.Ext.comp_hom, hS.extClass_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀, ← Category.assoc, ← hm, Q.map_comp, Category.assoc, ShortComplex.ShortExact.singleδ, Category.assoc, descShortComplex_triangleOfSESδ_assoc]
  dsimp only [S', ShortComplex.map_f, ShortComplex.map_X₁, conormalExtClass, ofDoubleNegOne, AlgebraicGeometry.RingedSpaceThickening.NaiveCotangentTwoTerm.ofDouble, CochainComplex.doubleProjQ]
  rw [show (Q.mapIso (CochainComplex.doubleIsoMappingCone S.f upRel)).hom = Q.map (doubleToMappingCone S.f upRel) from rfl,
    show (Q.mapTriangle.obj (mappingCone.triangle ((HomologicalComplex.single C upC 0).map S.f))).mor₃ = Q.map (mappingCone.triangle S'.f).mor₃ ≫ (Q.commShiftIso (1 : ℤ)).hom.app _ from rfl]
  simp only [Category.assoc]; rfl
lemma conormalExtClass_precomp_double [HasDerivedCategory C] {X₀ X₁ Y₀ Y₁ H : C} {d : X₀ ⟶ X₁} {e : Y₀ ⟶ Y₁} (φ : double d upRel ⟶ double e upRel) (a₀ : X₀ ⟶ Y₀) (a₁ : X₁ ⟶ Y₁)
    (hf0 : φ.f (-1) = (doubleXIso₀ d _).hom ≫ a₀ ≫ (doubleXIso₀ e _).inv) (hf1 : φ.f 0 = (doubleXIso₁ d _ (by decide)).hom ≫ a₁ ≫ (doubleXIso₁ e _ (by decide)).inv) (δ : Y₀ ⟶ H) :
    Q.map φ ≫ (ofDoubleNegOne e).conormalExtClass H δ = (ofDoubleNegOne d).conormalExtClass H (a₀ ≫ δ) := by
  have hp := doubleProjQ_naturality d e upRel (by decide) a₀ a₁ φ hf0 hf1; dsimp only [conormalExtClass, ofDoubleNegOne, AlgebraicGeometry.RingedSpaceThickening.NaiveCotangentTwoTerm.ofDouble]; rw [← Category.assoc, hp, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
end
section AbstractSite
section
variable {𝒜 𝒟 : Type*} [Category* 𝒜] [Category* 𝒟] [Preadditive 𝒜] [Preadditive 𝒟] [HasZeroObject 𝒟] (F : 𝒜 ⥤ 𝒟) [F.Additive]
  {X₀ X₁ : 𝒜} (d : X₀ ⟶ X₁) (K : CochainComplex 𝒜 ℤ) (hX₀ : K.X (-1) = X₀) (hX₁ : K.X 0 = X₁) (hd : K.d (-1) 0 = eqToHom hX₀ ≫ d ≫ eqToHom hX₁.symm) (hZ : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (K.X i))
/-- An additive functor `F : 𝒜 ⥤ 𝒟` identifies `double (F.map d)` with `(F.mapHomologicalComplex upC).obj K` for any two-term complex `K` supported in degrees `-1, 0`. -/
def mapTwoTermIso : double (F.map d) upRel ≅ (F.mapHomologicalComplex upC).obj K :=
  let hi : upC.Rel (-1) 0 := upRel; let h : (-1 : ℤ) ≠ 0 := by decide
  let φ : double (F.map d) hi ⟶ (F.mapHomologicalComplex upC).obj K := mkHomFromDouble hi h (F.map (eqToHom hX₀.symm)) (F.map (eqToHom hX₁.symm))
    (by dsimp only [Functor.mapHomologicalComplex_obj_d]; rw [hd, ← F.map_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, F.map_comp])
    (fun k hk => by dsimp only [Functor.mapHomologicalComplex_obj_d]; rw [(hZ k (fun h' => by cases h'; exact absurd hk (by decide)) (fun h' => by cases h'; exact absurd hk (by decide))).eq_of_tgt (K.d 0 k) 0, F.map_zero, Limits.comp_zero])
  have hZF : ∀ (i : ℤ), i ≠ -1 → i ≠ 0 → IsZero (F.obj (K.X i)) := fun i hi0 hi1 =>
    (Limits.IsZero.iff_id_eq_zero _).mpr (by rw [← F.map_id (K.X i), (hZ i hi0 hi1).eq_of_src (𝟙 (K.X i)) 0, F.map_zero])
  have _ : ∀ n, IsIso (φ.f n) := fun n => by
    by_cases h0 : n = (-1 : ℤ)
    · subst h0; rw [mkHomFromDouble_f₀]; infer_instance
    · by_cases h1 : n = 0
      · subst h1; rw [mkHomFromDouble_f₁]; infer_instance
      · have hz₁ := isZero_double_X (F.map d) hi n h0 h1; rw [hz₁.eq_of_src (φ.f n) (hz₁.iso (hZF n h0 h1)).hom]; infer_instance
  have _ : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ; asIso φ
@[simp] lemma mapTwoTermIso_hom_f₀ : (mapTwoTermIso F d K hX₀ hX₁ hd hZ).hom.f (-1) = (doubleXIso₀ (F.map d) upRel).hom ≫ F.map (eqToHom hX₀.symm) := by dsimp only [mapTwoTermIso, asIso_hom]; exact mkHomFromDouble_f₀ _ _ _ _ _ _
@[simp] lemma mapTwoTermIso_hom_f₁ : (mapTwoTermIso F d K hX₀ hX₁ hd hZ).hom.f 0 = (doubleXIso₁ (F.map d) upRel (by decide)).hom ≫ F.map (eqToHom hX₁.symm) := by dsimp only [mapTwoTermIso, asIso_hom]; exact mkHomFromDouble_f₁ _ _ _ _ _ _
lemma mapTwoTermIso_inv_f₀ : (mapTwoTermIso F d K hX₀ hX₁ hd hZ).inv.f (-1) = F.map (eqToHom hX₀) ≫ (doubleXIso₀ (F.map d) upRel).inv := by
  let L := F.map (eqToHom hX₀) ≫ (doubleXIso₀ (F.map d) upRel).inv
  have hL : L ≫ (mapTwoTermIso F d K hX₀ hX₁ hd hZ).hom.f (-1) = 𝟙 _ := by simp only [L, mapTwoTermIso_hom_f₀, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id]
  have hid := congrArg (·.f (-1)) (mapTwoTermIso F d K hX₀ hX₁ hd hZ).hom_inv_id; simp only [comp_f, HomologicalComplex.id_f] at hid
  rw [← Category.id_comp ((mapTwoTermIso F d K hX₀ hX₁ hd hZ).inv.f (-1))]; change 𝟙 (F.obj (K.X (-1))) ≫ _ = _; rw [← hL, Category.assoc, hid, Category.comp_id]
lemma mapTwoTermIso_inv_f₁ : (mapTwoTermIso F d K hX₀ hX₁ hd hZ).inv.f 0 = F.map (eqToHom hX₁) ≫ (doubleXIso₁ (F.map d) upRel (by decide)).inv := by
  let L := F.map (eqToHom hX₁) ≫ (doubleXIso₁ (F.map d) upRel (by decide)).inv
  have hL : L ≫ (mapTwoTermIso F d K hX₀ hX₁ hd hZ).hom.f 0 = 𝟙 _ := by simp only [L, mapTwoTermIso_hom_f₁, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id]
  have hid := congrArg (·.f 0) (mapTwoTermIso F d K hX₀ hX₁ hd hZ).hom_inv_id; simp only [comp_f, HomologicalComplex.id_f] at hid
  rw [← Category.id_comp ((mapTwoTermIso F d K hX₀ hX₁ hd hZ).inv.f 0)]; change 𝟙 (F.obj (K.X 0)) ≫ _ = _; rw [← hL, Category.assoc, hid, Category.comp_id]
end
lemma mapTwoTermIso_comp_hom {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Preadditive 𝒜] [Abelian ℬ] [Abelian 𝒞] (F : 𝒜 ⥤ ℬ) (G : ℬ ⥤ 𝒞) [F.Additive] [G.Additive]
    {X₀ X₁ : 𝒜} (d : X₀ ⟶ X₁) (K : CochainComplex 𝒜 ℤ) (hX₀ : K.X (-1) = X₀) (hX₁ : K.X 0 = X₁) (hd : K.d (-1) 0 = eqToHom hX₀ ≫ d ≫ eqToHom hX₁.symm) (hZ : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (K.X i)) :
    (mapTwoTermIso (F ⋙ G) d K hX₀ hX₁ hd hZ).hom = (mapDoubleIso G (F.map d)).hom ≫ (G.mapHomologicalComplex upC).map (mapTwoTermIso F d K hX₀ hX₁ hd hZ).hom := by
  apply from_double_hom_ext <;> simp [comp_f, mapTwoTermIso_hom_f₀, mapTwoTermIso_hom_f₁, mapDoubleIso_hom_f₀, mapDoubleIso_hom_f₁, Category.assoc]
lemma shortComplex_f_eq_of_eq {𝒜 : Type*} [Category* 𝒜] [HasZeroMorphisms 𝒜] {S₁ S₂ : ShortComplex 𝒜} (h : S₁ = S₂) :
    S₂.f = eqToHom (congrArg ShortComplex.X₁ h).symm ≫ S₁.f ≫ eqToHom (congrArg ShortComplex.X₂ h) := by
  subst h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) [HasWeakSheafify J CommRingCat.{u}]
/-- Abstract-site identification of `double (F.map (presentationConormalSequence ...).f)` with `F.map (presentationNaiveCotangentComplex ...)`. -/
def mapPresDoubleIso (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B) [Presheaf.IsLocallySurjective J (Stacks.SheafOfModules.presentation J R B a E α).hom]
    {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ 𝒟) [F.Additive] :
    double (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a E α).f) upRel ≅ (F.mapHomologicalComplex upC).obj (Stacks.SheafOfModules.presentationNaiveCotangentComplex.{u, u, u, u} J R B a E α) :=
  mapTwoTermIso F _ _ (Stacks.SheafOfModules.presentationNaiveCotangentComplex_X_negOne.{u, u, u, u} J R B a E α) (Stacks.SheafOfModules.presentationNaiveCotangentComplex_X_zero.{u, u, u, u} J R B a E α)
    (Stacks.SheafOfModules.presentationNaiveCotangentComplex_d_negOne_zero.{u, u, u, u} J R B a E α) (Stacks.SheafOfModules.presentationNaiveCotangentComplex_isZero_X.{u, u, u, u} J R B a E α)
lemma mapPresDoubleIso_comp_hom (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B) [Presheaf.IsLocallySurjective J (Stacks.SheafOfModules.presentation J R B a E α).hom]
    {ℬ 𝒞 : Type*} [Category* ℬ] [Category* 𝒞] [Abelian ℬ] [Abelian 𝒞] (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ ℬ) (G : ℬ ⥤ 𝒞) [F.Additive] [G.Additive] :
    (mapPresDoubleIso J R B a E α (F ⋙ G)).hom = (mapDoubleIso G (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a E α).f)).hom ≫ (G.mapHomologicalComplex upC).map (mapPresDoubleIso J R B a E α F).hom :=
  mapTwoTermIso_comp_hom F G _ _ _ _ _ _
/-- Abstract-site identification of `double (F.map (canonicalConormalSequence ...).f)` with `F.map (naiveCotangentComplex ...)`. -/
def mapCanonDoubleIso (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ 𝒟) [F.Additive] :
    double (F.map (canonicalConormalSequence.{u, u, u, u} J R B a).f) upRel ≅ (F.mapHomologicalComplex upC).obj (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R B a) :=
  mapTwoTermIso F _ _ (Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{u, u, u, u} J R B a) (Stacks.SheafOfModules.naiveCotangentComplex_X_zero.{u, u, u, u} J R B a)
    (Stacks.SheafOfModules.naiveCotangentComplex_d_negOne_zero.{u, u, u, u} J R B a) (Stacks.SheafOfModules.naiveCotangentComplex_isZero_X.{u, u, u, u} J R B a)
lemma mapCanonDoubleIso_comp_hom (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) {ℬ 𝒞 : Type*} [Category* ℬ] [Category* 𝒞] [Abelian ℬ] [Abelian 𝒞]
    (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ ℬ) (G : ℬ ⥤ 𝒞) [F.Additive] [G.Additive] :
    (mapCanonDoubleIso J R B a (F ⋙ G)).hom = (mapDoubleIso G (F.map (canonicalConormalSequence.{u, u, u, u} J R B a).f)).hom ≫ (G.mapHomologicalComplex upC).map (mapCanonDoubleIso J R B a F).hom :=
  mapTwoTermIso_comp_hom F G _ _ _ _ _ _
/-- Abstract-site identification of `double (F.map (presentationConormalSequence ... (𝟙 _)).f)` with `F.map (naiveCotangentComplex ...)`. -/
def mapCanonPresDoubleIso (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ 𝒟) [F.Additive] :
    double (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a (underlyingPresheaf J B) (𝟙 _)).f) upRel ≅ (F.mapHomologicalComplex upC).obj (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R B a) :=
  have hid := Stacks.SheafOfModules.presentationConormalSequence_id.{u, u, u, u} J R B a
  mapTwoTermIso F _ _ ((Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{u, u, u, u} J R B a).trans (congrArg ShortComplex.X₁ hid).symm) ((Stacks.SheafOfModules.naiveCotangentComplex_X_zero.{u, u, u, u} J R B a).trans (congrArg ShortComplex.X₂ hid).symm)
    (by rw [Stacks.SheafOfModules.naiveCotangentComplex_d_negOne_zero.{u, u, u, u} J R B a, shortComplex_f_eq_of_eq hid]; simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]) (Stacks.SheafOfModules.naiveCotangentComplex_isZero_X.{u, u, u, u} J R B a)
lemma mapCanonPresDoubleIso_comp_hom (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) {ℬ 𝒞 : Type*} [Category* ℬ] [Category* 𝒞] [Abelian ℬ] [Abelian 𝒞]
    (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ ℬ) (G : ℬ ⥤ 𝒞) [F.Additive] [G.Additive] :
    (mapCanonPresDoubleIso J R B a (F ⋙ G)).hom = (mapDoubleIso G (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a (underlyingPresheaf J B) (𝟙 _)).f)).hom ≫ (G.mapHomologicalComplex upC).map (mapCanonPresDoubleIso J R B a F).hom := by
  dsimp only [mapCanonPresDoubleIso]; exact mapTwoTermIso_comp_hom F G _ _ _ _ _ _
/-- Abstract-site comparison chain map between two-term `double` complexes. -/
def cmp_st_abs (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B) [Presheaf.IsLocallySurjective J (Stacks.SheafOfModules.presentation J R B a E α).hom]
    {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ 𝒟) [F.Additive] :
    double (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a E α).f) upRel ⟶ double (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a (underlyingPresheaf J B) (𝟙 _)).f) upRel :=
  (mapPresDoubleIso J R B a E α F).hom ≫ (F.mapHomologicalComplex upC).map (naiveCotangentComplexComparison.{u, u, u, u} J R B a E α) ≫ (mapCanonPresDoubleIso J R B a F).inv
lemma cmp_st_abs_f_negOne (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B) [Presheaf.IsLocallySurjective J (Stacks.SheafOfModules.presentation J R B a E α).hom]
    {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ 𝒟) [F.Additive] :
    (cmp_st_abs J R B a E α F).f (-1) = (doubleXIso₀ (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a E α).f) upRel).hom ≫
      F.map (presentationConormalMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α)) ≫ (doubleXIso₀ (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a (underlyingPresheaf J B) (𝟙 _)).f) upRel).inv := by
  have hid := Stacks.SheafOfModules.presentationConormalSequence_id.{u, u, u, u} J R B a
  have h1 : (naiveCotangentComplexComparison.{u, u, u, u} J R B a E α).f (-1) = eqToHom (Stacks.SheafOfModules.presentationNaiveCotangentComplex_X_negOne.{u, u, u, u} J R B a E α) ≫
      presentationConormalMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α) ≫ eqToHom ((Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{u, u, u, u} J R B a).trans (congrArg ShortComplex.X₁ hid).symm).symm := by
    dsimp only [Stacks.SheafOfModules.naiveCotangentComplexComparison]; rw [Stacks.SheafOfModules.presentationNaiveCotangentComplexMap_f_negOne.{u, u, u, u}]; rfl
  have hcm : eqToHom (Stacks.SheafOfModules.presentationNaiveCotangentComplex_X_negOne.{u, u, u, u} J R B a E α).symm ≫ (naiveCotangentComplexComparison.{u, u, u, u} J R B a E α).f (-1) ≫
      eqToHom ((Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{u, u, u, u} J R B a).trans (congrArg ShortComplex.X₁ hid).symm) = presentationConormalMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α) := by
    rw [h1]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  dsimp only [cmp_st_abs, mapPresDoubleIso, mapCanonPresDoubleIso]; rw [comp_f, comp_f, Functor.mapHomologicalComplex_map_f, mapTwoTermIso_hom_f₀, mapTwoTermIso_inv_f₀]; simp only [Category.assoc]
  rw [← F.map_comp_assoc, ← F.map_comp_assoc]; exact congrArg ((doubleXIso₀ _ upRel).hom ≫ · ≫ (doubleXIso₀ _ upRel).inv) (congrArg F.map (by rw [Category.assoc]; exact hcm))
lemma cmp_st_abs_f_zero (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B) [Presheaf.IsLocallySurjective J (Stacks.SheafOfModules.presentation J R B a E α).hom]
    {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ 𝒟) [F.Additive] :
    (cmp_st_abs J R B a E α F).f 0 = (doubleXIso₁ (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a E α).f) upRel (by decide)).hom ≫
      F.map (presentationTensorMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α)) ≫ (doubleXIso₁ (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a (underlyingPresheaf J B) (𝟙 _)).f) upRel (by decide)).inv := by
  have hid := Stacks.SheafOfModules.presentationConormalSequence_id.{u, u, u, u} J R B a
  have h1 : (naiveCotangentComplexComparison.{u, u, u, u} J R B a E α).f 0 = eqToHom (Stacks.SheafOfModules.presentationNaiveCotangentComplex_X_zero.{u, u, u, u} J R B a E α) ≫
      presentationTensorMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α) ≫ eqToHom ((Stacks.SheafOfModules.naiveCotangentComplex_X_zero.{u, u, u, u} J R B a).trans (congrArg ShortComplex.X₂ hid).symm).symm := by
    dsimp only [Stacks.SheafOfModules.naiveCotangentComplexComparison]; rw [Stacks.SheafOfModules.presentationNaiveCotangentComplexMap_f_zero.{u, u, u, u}]; rfl
  have hcm : eqToHom (Stacks.SheafOfModules.presentationNaiveCotangentComplex_X_zero.{u, u, u, u} J R B a E α).symm ≫ (naiveCotangentComplexComparison.{u, u, u, u} J R B a E α).f 0 ≫
      eqToHom ((Stacks.SheafOfModules.naiveCotangentComplex_X_zero.{u, u, u, u} J R B a).trans (congrArg ShortComplex.X₂ hid).symm) = presentationTensorMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α) := by
    rw [h1]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  dsimp only [cmp_st_abs, mapPresDoubleIso, mapCanonPresDoubleIso]; rw [comp_f, comp_f, Functor.mapHomologicalComplex_map_f, mapTwoTermIso_hom_f₁, mapTwoTermIso_inv_f₁]; simp only [Category.assoc]
  rw [← F.map_comp_assoc, ← F.map_comp_assoc]; exact congrArg ((doubleXIso₁ _ upRel (by decide)).hom ≫ · ≫ (doubleXIso₁ _ upRel (by decide)).inv) (congrArg F.map (by rw [Category.assoc]; exact hcm))
end AbstractSite
section
variable {X : TopCat.{u}}
set_option backward.isDefEq.respectTransparency false in
lemma stalk_commRing_lift (A B : Sheaf (siteTop X) CommRingCat.{u}) (φ : A ⟶ B) [Presheaf.IsLocallySurjective (siteTop X) φ.hom] (x : X) (s : stalkR B x) :
    ∃ r : ToType (TopCat.Presheaf.stalk A.obj x), ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ.hom).hom r = commStalkRingEquiv B.obj x s ∧
      (commStalkRingEquiv B.obj x).symm (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ.hom).hom r) = s := by
  obtain ⟨r, hr⟩ := stalkMap_surjective φ.hom x (commStalkRingEquiv B.obj x s); exact ⟨r, hr, by rw [hr, (commStalkRingEquiv B.obj x).symm_apply_apply]⟩
set_option backward.isDefEq.respectTransparency false in
lemma conormal_stalk_smul_comm (R A B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ A) (φ : A ⟶ B) (c : R ⟶ B) (hc : a ≫ φ = c) [Presheaf.IsLocallySurjective (siteTop X) φ.hom] (x : X)
    (s : stalkR B x) (ξ : ((stalkF B x).obj (conormalSheaf (siteTop X) A B φ))) :
    let _ := stalkAlgebraBase R B c x; let P := stalkExtension R A B a φ c x hc; let e := conormalSheafStalkLinearEquiv A B φ x
    (Cotangent.of (P := P) (e (s • ξ)) : P.Cotangent) = (commStalkRingEquiv B.obj x s) • (Cotangent.of (P := P) (e ξ)) := by
  let _ := stalkAlgebraBase R B c x; let P := stalkExtension R A B a φ c x hc; obtain ⟨r, hr, hs⟩ := stalk_commRing_lift A B φ x s
  have hsmul := conormalSheafStalk_ringCat_smul_eq A B φ x r ξ; dsimp only at hsmul; rw [hs] at hsmul
  change Cotangent.of (P := P) (conormalSheafStalkLinearEquiv A B φ x (s • ξ)) = _
  rw [← hsmul, (conormalSheafStalkLinearEquiv A B φ x).map_smul]; apply Cotangent.ext
  rw [Cotangent.val_of, Cotangent.val_smul, Cotangent.val_of, ← hr]
  let _ := algebraStalk φ.hom x
  exact (Cotangent.val_smul' (P := P) r (Cotangent.of (P := P) (conormalSheafStalkLinearEquiv A B φ x ξ))).symm.trans
    (Cotangent.val_smul''' (P := P) r (Cotangent.of (P := P) (conormalSheafStalkLinearEquiv A B φ x ξ)))
set_option backward.isDefEq.respectTransparency false in
lemma tensor_stalk_smul_comm (R A B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ A) (φ : A ⟶ B) [Presheaf.IsLocallySurjective (siteTop X) φ.hom] (x : X) [DecidableEq (OrderDual (OpenNhds x))]
    (s : stalkR B x) (ξ : ((stalkF B x).obj (tensorDifferentialsSheaf (siteTop X) R A B a φ))) :
    let _ := algebraStalk a.hom x; let _ := algebraStalk φ.hom x; cotangentSpaceStalkLinearEquiv R A B a φ x (s • ξ) = (commStalkRingEquiv B.obj x s) • cotangentSpaceStalkLinearEquiv R A B a φ x ξ := by
  let _ := algebraStalk a.hom x; let _ := algebraStalk φ.hom x; obtain ⟨r, hr, hs⟩ := stalk_commRing_lift A B φ x s
  have hsmul := tensorDifferentialsSheafStalk_ringCat_smul_eq R A B a φ x r ξ; dsimp only at hsmul; rw [hs] at hsmul
  rw [← hsmul, (cotangentSpaceStalkLinearEquiv R A B a φ x).map_smul, ← IsScalarTower.algebraMap_smul (ToType (TopCat.Presheaf.stalk B.obj x)) r _, ← hr]; rfl
set_option backward.isDefEq.respectTransparency false in
/-- Package a `Bₓ`-linear map between extension cotangent/space modules into a `ModuleCat` stalk hom. -/
def mkStalkModHom (B : Sheaf (siteTop X) CommRingCat.{u}) (x : X) {M₁ M₂ : SheafOfModules.{u} (tenRing B)} {N₁ N₂ : Type u} [AddCommGroup N₁] [AddCommGroup N₂]
    [Module (ToType (TopCat.Presheaf.stalk B.obj x)) N₁] [Module (ToType (TopCat.Presheaf.stalk B.obj x)) N₂] (f₁ : ((stalkF B x).obj M₁) →+ N₁) (e₂ : ((stalkF B x).obj M₂) ≃+ N₂) (g : N₁ →ₗ[ToType (TopCat.Presheaf.stalk B.obj x)] N₂)
    (h₁ : ∀ (s : stalkR B x) ξ, f₁ (s • ξ) = (commStalkRingEquiv B.obj x s) • f₁ ξ) (h₂ : ∀ (s : stalkR B x) η, e₂ (s • η) = (commStalkRingEquiv B.obj x s) • e₂ η) : (stalkF B x).obj M₁ ⟶ (stalkF B x).obj M₂ :=
  ModuleCat.ofHom
    { toFun := fun ξ => e₂.symm (g (f₁ ξ))
      map_add' := fun _ _ => (by simp [map_add])
      map_smul' := fun s ξ => by dsimp only [RingHom.id_apply]; apply e₂.injective; rw [e₂.apply_symm_apply, h₂, e₂.apply_symm_apply, h₁, g.map_smul] }
set_option backward.isDefEq.respectTransparency false in
lemma mkStalkModHom_apply (B : Sheaf (siteTop X) CommRingCat.{u}) (x : X) {M₁ M₂ : SheafOfModules.{u} (tenRing B)} {N₁ N₂ : Type u} [AddCommGroup N₁] [AddCommGroup N₂]
    [Module (ToType (TopCat.Presheaf.stalk B.obj x)) N₁] [Module (ToType (TopCat.Presheaf.stalk B.obj x)) N₂] (f₁ : ((stalkF B x).obj M₁) →+ N₁) (e₂ : ((stalkF B x).obj M₂) ≃+ N₂) (g : N₁ →ₗ[ToType (TopCat.Presheaf.stalk B.obj x)] N₂)
    (h₁ : ∀ (s : stalkR B x) ξ, f₁ (s • ξ) = (commStalkRingEquiv B.obj x s) • f₁ ξ) (h₂ : ∀ (s : stalkR B x) η, e₂ (s • η) = (commStalkRingEquiv B.obj x s) • e₂ η) (ξ : (stalkF B x).obj M₁) :
    e₂ ((mkStalkModHom B x f₁ e₂ g h₁ h₂).hom ξ) = g (f₁ ξ) := e₂.apply_symm_apply (g (f₁ ξ))
set_option backward.isDefEq.respectTransparency false in
lemma mkStalkModHom_apply_cotangent (B : Sheaf (siteTop X) CommRingCat.{u}) (x : X) {M₁ M₂ : SheafOfModules.{u} (tenRing B)}
    {R_st : Type u} [CommRing R_st] [Algebra R_st (ToType (TopCat.Presheaf.stalk B.obj x))] {N₁ : Type u} [AddCommGroup N₁] [Module (ToType (TopCat.Presheaf.stalk B.obj x)) N₁]
    (P₂ : Algebra.Extension R_st (ToType (TopCat.Presheaf.stalk B.obj x))) (f₁ : ((stalkF B x).obj M₁) →+ N₁) (e₂ : ((stalkF B x).obj M₂) ≃+ P₂.ker.Cotangent)
    (g : N₁ →ₗ[ToType (TopCat.Presheaf.stalk B.obj x)] P₂.Cotangent) (h₁ : ∀ (s : stalkR B x) ξ, f₁ (s • ξ) = (commStalkRingEquiv B.obj x s) • f₁ ξ)
    (h₂ : ∀ (s : stalkR B x) η, (Cotangent.of (P := P₂) (e₂ (s • η)) : P₂.Cotangent) = (commStalkRingEquiv B.obj x s) • Cotangent.of (P := P₂) (e₂ η)) (ξ : (stalkF B x).obj M₁) :
    (e₂ ((mkStalkModHom B x f₁ (e₂.trans { toFun := (Cotangent.of (P := P₂) : _ → P₂.Cotangent), invFun := Cotangent.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }) g h₁ h₂).hom ξ) : P₂.Cotangent) = g (f₁ ξ) :=
  congrArg Cotangent.val (mkStalkModHom_apply B x f₁ (e₂.trans { toFun := (Cotangent.of (P := P₂) : _ → P₂.Cotangent), invFun := Cotangent.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }) g h₁ h₂ ξ)
set_option backward.isDefEq.respectTransparency false in
/-- Backward morphism on the stalk of the conormal sheaf from `stalkExtensionHomBack`. -/
def stalkBackConormalHom (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B) [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) :
    (stalkF B x).obj (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).X₁ ⟶ (stalkF B x).obj (presSeq R B a E α).X₁ :=
  let J := siteTop X; let _ := stalkAlgebraBase R B a x; let A_c := presFree R (underlyingPresheaf J B); let A_E := presFree R E
  let a_c := presCoeff R (underlyingPresheaf J B); let a_E := presCoeff R E; let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _); let φ_E := presMap R B a E α
  let hc_c := freeAlgebraSheafCoefficientMap_comp_desc J R B (underlyingPresheaf J B) a (𝟙 _); let hc_E := freeAlgebraSheafCoefficientMap_comp_desc J R B E a α
  let P_c := stalkExtension R A_c B a_c φ_c a x hc_c; let P_E := stalkExtension R A_E B a_E φ_E a x hc_E
  let e_c := conormalSheafStalkLinearEquiv A_c B φ_c x; let e_E := conormalSheafStalkLinearEquiv A_E B φ_E x
  mkStalkModHom B x (M₁ := conormalSheaf J A_c B φ_c) (M₂ := conormalSheaf J A_E B φ_E) (N₁ := P_c.Cotangent) (N₂ := P_E.Cotangent)
    (AddMonoidHom.mk' (fun ξ => Cotangent.of (P := P_c) (e_c ξ)) fun _ _ => by rw [map_add]; rfl)
    (e_E.toAddEquiv.trans { toFun := (Cotangent.of (P := P_E) : _ → P_E.Cotangent), invFun := Cotangent.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl })
    (Cotangent.map (stalkExtensionHomBack R B a E α x)) (fun s ξ => conormal_stalk_smul_comm R A_c B a_c φ_c a hc_c x s ξ) (fun s η => conormal_stalk_smul_comm R A_E B a_E φ_E a hc_E x s η)
set_option backward.isDefEq.respectTransparency false in
lemma stalkBackConormalHom_apply (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) (ξ : (stalkF B x).obj (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).X₁) :
    let J := siteTop X; let _ := stalkAlgebraBase R B a x; let A_c := presFree R (underlyingPresheaf J B); let A_E := presFree R E
    let a_E := presCoeff R E; let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _); let φ_E := presMap R B a E α; let hc_E := freeAlgebraSheafCoefficientMap_comp_desc J R B E a α
    (conormalSheafStalkLinearEquiv A_E B φ_E x ((stalkBackConormalHom R B a E α x).hom ξ) : (stalkExtension R A_E B a_E φ_E a x hc_E).Cotangent) =
      Cotangent.map (stalkExtensionHomBack R B a E α x) (conormalSheafStalkLinearEquiv A_c B φ_c x ξ) := by
  intro J alg A_c A_E a_E φ_c φ_E hc_E; let P_E := stalkExtension R A_E B a_E φ_E a x hc_E
  dsimp only [stalkBackConormalHom]; exact mkStalkModHom_apply_cotangent B x P_E _ (conormalSheafStalkLinearEquiv A_E B φ_E x).toAddEquiv _ _ _ ξ
set_option backward.isDefEq.respectTransparency false in
/-- Backward morphism on the stalk of the tensor-differentials sheaf from `stalkExtensionHomBack`. -/
def stalkBackTensorHom (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B) [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom]
    (x : X) [DecidableEq (OrderDual (OpenNhds x))] : (stalkF B x).obj (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).X₂ ⟶ (stalkF B x).obj (presSeq R B a E α).X₂ :=
  let J := siteTop X; let _ := stalkAlgebraBase R B a x; let A_c := presFree R (underlyingPresheaf J B); let A_E := presFree R E
  let a_c := presCoeff R (underlyingPresheaf J B); let a_E := presCoeff R E; let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _); let φ_E := presMap R B a E α
  let hc_c := freeAlgebraSheafCoefficientMap_comp_desc J R B (underlyingPresheaf J B) a (𝟙 _); let hc_E := freeAlgebraSheafCoefficientMap_comp_desc J R B E a α
  let P_c := stalkExtension R A_c B a_c φ_c a x hc_c; let P_E := stalkExtension R A_E B a_E φ_E a x hc_E
  let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let _ := algebraStalk a_E.hom x; let _ := algebraStalk φ_E.hom x
  mkStalkModHom B x (M₁ := tensorDifferentialsSheaf J R A_c B a_c φ_c) (M₂ := tensorDifferentialsSheaf J R A_E B a_E φ_E) (N₁ := P_c.CotangentSpace) (N₂ := P_E.CotangentSpace)
    (cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x).toAddMonoidHom (cotangentSpaceStalkLinearEquiv R A_E B a_E φ_E x).toAddEquiv (CotangentSpace.map (stalkExtensionHomBack R B a E α x))
    (fun s ξ => tensor_stalk_smul_comm R A_c B a_c φ_c x s ξ) (fun s η => tensor_stalk_smul_comm R A_E B a_E φ_E x s η)
set_option backward.isDefEq.respectTransparency false in
lemma stalkBackTensorHom_apply (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) [DecidableEq (OrderDual (OpenNhds x))]
    (η : (stalkF B x).obj (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).X₂) :
    let J := siteTop X; let A_c := presFree R (underlyingPresheaf J B); let A_E := presFree R E
    let a_c := presCoeff R (underlyingPresheaf J B); let a_E := presCoeff R E; let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _); let φ_E := presMap R B a E α
    let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let _ := algebraStalk a_E.hom x; let _ := algebraStalk φ_E.hom x; let _ := stalkAlgebraBase R B a x
    cotangentSpaceStalkLinearEquiv R A_E B a_E φ_E x ((stalkBackTensorHom R B a E α x).hom η) =
      CotangentSpace.map (stalkExtensionHomBack R B a E α x) (cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x η) := by
  exact (cotangentSpaceStalkLinearEquiv R _ B _ _ x).toAddEquiv.apply_symm_apply _
set_option backward.isDefEq.respectTransparency false in
lemma stalkBackChain_comm_abstract (R A_E A_c B : Sheaf (siteTop X) CommRingCat.{u}) (a_E : R ⟶ A_E) (a_c : R ⟶ A_c) (φ_E : A_E ⟶ B) (φ_c : A_c ⟶ B) (a : R ⟶ B)
    [Presheaf.IsLocallySurjective (siteTop X) φ_E.hom] [Presheaf.IsLocallySurjective (siteTop X) φ_c.hom] (hc₁ : a_E ≫ φ_E = a) (hc₂ : a_c ≫ φ_c = a) (x : X) [DecidableEq (OrderDual (OpenNhds x))]
    (b_ext : let _ := stalkAlgebraBase R B a x; (stalkExtension R A_c B a_c φ_c a x hc₂).Hom (stalkExtension R A_E B a_E φ_E a x hc₁))
    (back_con : (stalkF B x).obj (conormalSequence (siteTop X) R A_c B a_c φ_c).X₁ ⟶ (stalkF B x).obj (conormalSequence (siteTop X) R A_E B a_E φ_E).X₁)
    (back_ten : (stalkF B x).obj (conormalSequence (siteTop X) R A_c B a_c φ_c).X₂ ⟶ (stalkF B x).obj (conormalSequence (siteTop X) R A_E B a_E φ_E).X₂)
    (hback_con : ∀ ξ, let _ := stalkAlgebraBase R B a x; (conormalSheafStalkLinearEquiv A_E B φ_E x (back_con.hom ξ) : (stalkExtension R A_E B a_E φ_E a x hc₁).Cotangent) =
      Cotangent.map b_ext (conormalSheafStalkLinearEquiv A_c B φ_c x ξ))
    (hback_ten : ∀ η, let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let _ := algebraStalk a_E.hom x; let _ := algebraStalk φ_E.hom x; let _ := stalkAlgebraBase R B a x
      cotangentSpaceStalkLinearEquiv R A_E B a_E φ_E x (back_ten.hom η) = CotangentSpace.map b_ext (cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x η)) :
    (stalkF B x).map (conormalSequence (siteTop X) R A_c B a_c φ_c).f ≫ back_ten = back_con ≫ (stalkF B x).map (conormalSequence (siteTop X) R A_E B a_E φ_E).f := by
  let _ := stalkAlgebraBase R B a x; let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let _ := algebraStalk a_E.hom x; let _ := algebraStalk φ_E.hom x
  let e_E := cotangentSpaceStalkLinearEquiv R A_E B a_E φ_E x; let e_c := cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x; let P_E := stalkExtension R A_E B a_E φ_E a x hc₁
  apply ModuleCat.hom_ext; ext ξ; simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]; apply e_E.injective
  have h1 : e_E (back_ten.hom (((stalkF B x).map (conormalSequence (siteTop X) R A_c B a_c φ_c).f).hom ξ)) = CotangentSpace.map b_ext (e_c (conormalSequenceStalkMapF R A_c B a_c φ_c x ξ)) := hback_ten _
  have h2 := congrArg (CotangentSpace.map b_ext) (conormalSequenceStalkMapF_eq_cotangentComplex' R A_c B a_c φ_c x a hc₂ ξ)
  have h3 := CotangentSpace.map_cotangentComplex b_ext (conormalSheafStalkLinearEquiv A_c B φ_c x ξ)
  have h4 := congrArg P_E.cotangentComplex (hback_con ξ).symm
  have h5 := (conormalSequenceStalkMapF_eq_cotangentComplex' R A_E B a_E φ_E x a hc₁ (back_con.hom ξ)).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
set_option backward.isDefEq.respectTransparency false in
lemma stalk_homotopy_negOne_abstract (R A_E A_c B : Sheaf (siteTop X) CommRingCat.{u}) (a_E : R ⟶ A_E) (a_c : R ⟶ A_c) (φ_E : A_E ⟶ B) (φ_c : A_c ⟶ B) (a : R ⟶ B)
    [Presheaf.IsLocallySurjective (siteTop X) φ_E.hom] [Presheaf.IsLocallySurjective (siteTop X) φ_c.hom] (hc₁ : a_E ≫ φ_E = a) (hc₂ : a_c ≫ φ_c = a) (x : X) [DecidableEq (OrderDual (OpenNhds x))]
    (h_alg : A_E ⟶ A_c) (hφ : h_alg ≫ φ_c = φ_E) (ha : a_E ≫ h_alg = a_c)
    (b_ext : let _ := stalkAlgebraBase R B a x; (stalkExtension R A_c B a_c φ_c a x hc₂).Hom (stalkExtension R A_E B a_E φ_E a x hc₁))
    (back_con : (stalkF B x).obj (conormalSequence (siteTop X) R A_c B a_c φ_c).X₁ ⟶ (stalkF B x).obj (conormalSequence (siteTop X) R A_E B a_E φ_E).X₁)
    (hback_con : ∀ ξ, let _ := stalkAlgebraBase R B a x; (conormalSheafStalkLinearEquiv A_E B φ_E x (back_con.hom ξ) : (stalkExtension R A_E B a_E φ_E a x hc₁).Cotangent) =
      Cotangent.map b_ext (conormalSheafStalkLinearEquiv A_c B φ_c x ξ))
    (h : (stalkF B x).obj (conormalSequence (siteTop X) R A_c B a_c φ_c).X₂ ⟶ (stalkF B x).obj (conormalSequence (siteTop X) R A_c B a_c φ_c).X₁)
    (hh : ∀ η, let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let _ := stalkAlgebraBase R B a x
      let f_ext := stalkExtensionHom R A_E A_c B a_E a_c φ_E φ_c a h_alg x hc₁ hc₂ ha hφ
      (conormalSheafStalkLinearEquiv A_c B φ_c x (h.hom η) : (stalkExtension R A_c B a_c φ_c a x hc₂).Cotangent) =
        ((f_ext.comp b_ext).sub (Algebra.Extension.Hom.id _)) (cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x η)) :
    let F_x := stalkF B x; let S_c := conormalSequence (siteTop X) R A_c B a_c φ_c
    back_con ≫ F_x.map (conormalSheafMapOfFac (siteTop X) B A_E A_c φ_E φ_c h_alg hφ) - 𝟙 _ = F_x.map S_c.f ≫ h := by
  let _ := stalkAlgebraBase R B a x; let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x
  let F_x := stalkF B x; let S_c := conormalSequence (siteTop X) R A_c B a_c φ_c; let P_c := stalkExtension R A_c B a_c φ_c a x hc₂; let P_E := stalkExtension R A_E B a_E φ_E a x hc₁
  let f_ext : P_E.Hom P_c := stalkExtensionHom R A_E A_c B a_E a_c φ_E φ_c a h_alg x hc₁ hc₂ ha hφ; let b' : P_c.Hom P_E := b_ext; let e₁ := conormalSheafStalkLinearEquiv A_c B φ_c x
  apply ModuleCat.hom_ext; rw [ModuleCat.hom_sub]; ext ξ
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply]; apply e₁.injective; rw [map_sub]
  have hpc := conormalSheafMapOfFacStalk_eq_cotangentMap R A_E A_c B a_E a_c φ_E φ_c h_alg x hφ ha a hc₁ hc₂ (back_con.hom ξ)
  have hcm := LinearMap.congr_fun (Cotangent.map_comp P_c b' f_ext) (e₁ ξ); simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply] at hcm
  have hpc' : (e₁ ((F_x.map (conormalSheafMapOfFac (siteTop X) B A_E A_c φ_E φ_c h_alg hφ)).hom (back_con.hom ξ)) : P_c.Cotangent) = Cotangent.map (f_ext.comp b') (e₁ ξ) :=
    hpc.trans ((congrArg (Cotangent.map f_ext) (hback_con ξ)).trans hcm.symm)
  have h_rhs : (e₁ (h.hom ((F_x.map S_c.f).hom ξ)) : P_c.Cotangent) = ((f_ext.comp b').sub (Algebra.Extension.Hom.id _)) (P_c.cotangentComplex (e₁ ξ)) :=
    (hh _).trans (congrArg ((f_ext.comp b').sub (Algebra.Extension.Hom.id _)) (conormalSequenceStalkMapF_eq_cotangentComplex' R A_c B a_c φ_c x a hc₂ ξ))
  have hval := LinearMap.congr_fun (Cotangent.map_sub_map (f_ext.comp b') (Algebra.Extension.Hom.id _)) (e₁ ξ)
  rw [LinearMap.sub_apply, LinearMap.comp_apply, Cotangent.map_id, LinearMap.id_apply] at hval; exact (congrArg (· - e₁ ξ) hpc').trans (hval.trans h_rhs.symm)
set_option backward.isDefEq.respectTransparency false in
lemma stalk_homotopy_zero_abstract (R A_E A_c B : Sheaf (siteTop X) CommRingCat.{u}) (a_E : R ⟶ A_E) (a_c : R ⟶ A_c) (φ_E : A_E ⟶ B) (φ_c : A_c ⟶ B) (a : R ⟶ B)
    [Presheaf.IsLocallySurjective (siteTop X) φ_E.hom] [Presheaf.IsLocallySurjective (siteTop X) φ_c.hom] (hc₁ : a_E ≫ φ_E = a) (hc₂ : a_c ≫ φ_c = a) (x : X) [DecidableEq (OrderDual (OpenNhds x))]
    (h_alg : A_E ⟶ A_c) (hφ : h_alg ≫ φ_c = φ_E) (ha : a_E ≫ h_alg = a_c)
    (b_ext : let _ := stalkAlgebraBase R B a x; (stalkExtension R A_c B a_c φ_c a x hc₂).Hom (stalkExtension R A_E B a_E φ_E a x hc₁))
    (back_ten : (stalkF B x).obj (conormalSequence (siteTop X) R A_c B a_c φ_c).X₂ ⟶ (stalkF B x).obj (conormalSequence (siteTop X) R A_E B a_E φ_E).X₂)
    (hback_ten : ∀ η, let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let _ := algebraStalk a_E.hom x; let _ := algebraStalk φ_E.hom x; let _ := stalkAlgebraBase R B a x
      cotangentSpaceStalkLinearEquiv R A_E B a_E φ_E x (back_ten.hom η) = CotangentSpace.map b_ext (cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x η))
    (h : (stalkF B x).obj (conormalSequence (siteTop X) R A_c B a_c φ_c).X₂ ⟶ (stalkF B x).obj (conormalSequence (siteTop X) R A_c B a_c φ_c).X₁)
    (hh : ∀ η, let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let _ := stalkAlgebraBase R B a x
      let f_ext := stalkExtensionHom R A_E A_c B a_E a_c φ_E φ_c a h_alg x hc₁ hc₂ ha hφ
      (conormalSheafStalkLinearEquiv A_c B φ_c x (h.hom η) : (stalkExtension R A_c B a_c φ_c a x hc₂).Cotangent) =
        ((f_ext.comp b_ext).sub (Algebra.Extension.Hom.id _)) (cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x η)) :
    let F_x := stalkF B x; let S_c := conormalSequence (siteTop X) R A_c B a_c φ_c
    back_ten ≫ F_x.map (tensorSheafMapOfFac (siteTop X) R B A_E A_c a_E a_c φ_E φ_c h_alg hφ ha) - 𝟙 _ = h ≫ F_x.map S_c.f := by
  let _ := stalkAlgebraBase R B a x; let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let _ := algebraStalk a_E.hom x; let _ := algebraStalk φ_E.hom x
  let F_x := stalkF B x; let S_c := conormalSequence (siteTop X) R A_c B a_c φ_c; let P_c := stalkExtension R A_c B a_c φ_c a x hc₂; let P_E := stalkExtension R A_E B a_E φ_E a x hc₁
  let f_ext : P_E.Hom P_c := stalkExtensionHom R A_E A_c B a_E a_c φ_E φ_c a h_alg x hc₁ hc₂ ha hφ; let b' : P_c.Hom P_E := b_ext; let e₀ := cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x
  apply ModuleCat.hom_ext; rw [ModuleCat.hom_sub]; ext ξ
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply]; apply e₀.injective; rw [map_sub]
  have hpt := tensorSheafMapOfFacStalk_eq_cotangentSpaceMap R A_E A_c B a_E a_c φ_E φ_c h_alg x hφ ha a hc₁ hc₂ (back_ten.hom ξ)
  have hpt' : e₀ ((F_x.map (tensorSheafMapOfFac (siteTop X) R B A_E A_c a_E a_c φ_E φ_c h_alg hφ ha)).hom (back_ten.hom ξ)) = CotangentSpace.map (f_ext.comp b') (e₀ ξ) :=
    hpt.trans ((congrArg (CotangentSpace.map f_ext) (hback_ten ξ)).trans (CotangentSpace.map_comp_apply b' f_ext (e₀ ξ)).symm)
  have h_rhs : e₀ ((F_x.map S_c.f).hom (h.hom ξ)) = P_c.cotangentComplex (((f_ext.comp b').sub (Algebra.Extension.Hom.id _)) (e₀ ξ)) :=
    (conormalSequenceStalkMapF_eq_cotangentComplex' R A_c B a_c φ_c x a hc₂ (h.hom ξ)).trans (congrArg P_c.cotangentComplex (hh ξ))
  have hmsub := LinearMap.congr_fun (CotangentSpace.map_sub_map (f_ext.comp b') (Algebra.Extension.Hom.id _)) (e₀ ξ)
  rw [LinearMap.sub_apply, CotangentSpace.map_id, LinearMap.id_apply, LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply] at hmsub; exact (congrArg (· - e₀ ξ) hpt').trans (hmsub.trans h_rhs.symm)
set_option backward.isDefEq.respectTransparency false in
/-- Chain map on two-term stalk complexes inverse (in `D`) to `naiveCotangentComplexComparison`. -/
def stalkBackChainMap (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B) [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom]
    (x : X) [DecidableEq (OrderDual (OpenNhds x))] : double ((stalkF B x).map (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).f) upRel ⟶ double ((stalkF B x).map (presSeq R B a E α).f) upRel :=
  let J := siteTop X; let A_c := presFree R (underlyingPresheaf J B); let A_E := presFree R E
  let a_c := presCoeff R (underlyingPresheaf J B); let a_E := presCoeff R E; let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _); let φ_E := presMap R B a E α
  let hc_c := freeAlgebraSheafCoefficientMap_comp_desc J R B (underlyingPresheaf J B) a (𝟙 _); let hc_E := freeAlgebraSheafCoefficientMap_comp_desc J R B E a α; let _ := stalkAlgebraBase R B a x
  mkDoubleHom (stalkBackConormalHom R B a E α x) (stalkBackTensorHom R B a E α x) <|
    stalkBackChain_comm_abstract R A_E A_c B a_E a_c φ_E φ_c a hc_E hc_c x (stalkExtensionHomBack R B a E α x) (stalkBackConormalHom R B a E α x) (stalkBackTensorHom R B a E α x)
      (fun ξ => stalkBackConormalHom_apply R B a E α x ξ) (fun η => stalkBackTensorHom_apply R B a E α x η)
set_option backward.isDefEq.respectTransparency false in
/-- Chain homotopy between `stalkBackChainMap ≫ cmp_st_abs` and `𝟙`. -/
def stalkBackHomotopy (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) [DecidableEq (OrderDual (OpenNhds x))] :
    (stalkF B x).obj (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).X₂ ⟶ (stalkF B x).obj (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).X₁ :=
  let J := siteTop X; let _ := stalkAlgebraBase R B a x; have hc₁ := freeAlgebraSheafCoefficientMap_comp_desc J R B E a α; have hc₂ := freeAlgebraSheafCoefficientMap_comp_desc J R B (underlyingPresheaf J B) a (𝟙 _)
  have ha := freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap J R E (underlyingPresheaf J B) α; have hφ := freeAlgebraMap_comp_presentation J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α)
  let A_E := presFree R E; let A_c := presFree R (underlyingPresheaf J B); let a_E := presCoeff R E; let a_c := presCoeff R (underlyingPresheaf J B); let φ_E := presMap R B a E α; let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _)
  let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let P_c := stalkExtension R A_c B a_c φ_c a x hc₂; let b_ext := stalkExtensionHomBack R B a E α x
  let f_ext := stalkExtensionHom R A_E A_c B a_E a_c φ_E φ_c a (freeAlgebraMap J R E (underlyingPresheaf J B) α) x hc₁ hc₂ ha hφ; let e₁ := conormalSheafStalkLinearEquiv A_c B φ_c x; let e₀ := cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x
  mkStalkModHom B x (M₁ := tensorDifferentialsSheaf J R A_c B a_c φ_c) (M₂ := conormalSheaf J A_c B φ_c) (N₁ := P_c.CotangentSpace) (N₂ := P_c.Cotangent)
    e₀.toAddMonoidHom (e₁.toAddEquiv.trans { toFun := (Cotangent.of (P := P_c) : _ → P_c.Cotangent), invFun := Cotangent.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl })
    ((f_ext.comp b_ext).sub (Algebra.Extension.Hom.id _)) (fun s ξ => tensor_stalk_smul_comm R A_c B a_c φ_c x s ξ) (fun s η => conormal_stalk_smul_comm R A_c B a_c φ_c a hc₂ x s η)
set_option backward.isDefEq.respectTransparency false in
lemma stalkBackHomotopy_apply (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) [DecidableEq (OrderDual (OpenNhds x))]
    (η : (stalkF B x).obj (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).X₂) :
    let J := siteTop X; let A_c := presFree R (underlyingPresheaf J B); let A_E := presFree R E; let a_c := presCoeff R (underlyingPresheaf J B); let a_E := presCoeff R E
    let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _); let φ_E := presMap R B a E α; let hc₁ := freeAlgebraSheafCoefficientMap_comp_desc J R B E a α; let hc₂ := freeAlgebraSheafCoefficientMap_comp_desc J R B (underlyingPresheaf J B) a (𝟙 _)
    let ha := freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap J R E (underlyingPresheaf J B) α; let hφ := freeAlgebraMap_comp_presentation J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α)
    let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let _ := stalkAlgebraBase R B a x
    let f_ext := stalkExtensionHom R A_E A_c B a_E a_c φ_E φ_c a (freeAlgebraMap J R E (underlyingPresheaf J B) α) x hc₁ hc₂ ha hφ; let b_ext := stalkExtensionHomBack R B a E α x
    (conormalSheafStalkLinearEquiv A_c B φ_c x ((stalkBackHomotopy R B a E α x).hom η) : (stalkExtension R A_c B a_c φ_c a x hc₂).Cotangent) =
      ((f_ext.comp b_ext).sub (Algebra.Extension.Hom.id _)) (cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x η) := by
  let J := siteTop X; let A_E := presFree R E; let A_c := presFree R (underlyingPresheaf J B); let a_E := presCoeff R E; let a_c := presCoeff R (underlyingPresheaf J B); let φ_E := presMap R B a E α; let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _); let _ := stalkAlgebraBase R B a x
  have hc₁ := freeAlgebraSheafCoefficientMap_comp_desc J R B E a α; have hc₂ := freeAlgebraSheafCoefficientMap_comp_desc J R B (underlyingPresheaf J B) a (𝟙 _); have ha := freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap J R E (underlyingPresheaf J B) α; have hφ := freeAlgebraMap_comp_presentation J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α)
  let _ := algebraStalk a_c.hom x; let _ := algebraStalk φ_c.hom x; let P_c := stalkExtension R A_c B a_c φ_c a x hc₂; let b_ext := stalkExtensionHomBack R B a E α x; let f_ext := stalkExtensionHom R A_E A_c B a_E a_c φ_E φ_c a (freeAlgebraMap J R E (underlyingPresheaf J B) α) x hc₁ hc₂ ha hφ
  let e₁ := conormalSheafStalkLinearEquiv A_c B φ_c x; let e₀ := cotangentSpaceStalkLinearEquiv R A_c B a_c φ_c x; dsimp only [stalkBackHomotopy]
  exact mkStalkModHom_apply_cotangent B x P_c e₀.toAddMonoidHom e₁.toAddEquiv ((f_ext.comp b_ext).sub (Algebra.Extension.Hom.id _)) (fun s ξ => tensor_stalk_smul_comm R A_c B a_c φ_c x s ξ) (fun s η' => conormal_stalk_smul_comm R A_c B a_c φ_c a hc₂ x s η') η
theorem double_Q_map_comp_eq_id {R : Type u} [CommRing R] {X₀ X₁ Y₀ Y₁ : ModuleCat.{u} R} {d₁ : X₀ ⟶ X₁} {d₂ : Y₀ ⟶ Y₁}
    (f : double d₁ upRel ⟶ double d₂ upRel) (g : double d₂ upRel ⟶ double d₁ upRel) (p₀ : X₀ ⟶ Y₀) (p₁ : X₁ ⟶ Y₁) (q₀ : Y₀ ⟶ X₀) (q₁ : Y₁ ⟶ X₁) (h : X₁ ⟶ X₀)
    (hf₀ : f.f (-1) = (doubleXIso₀ d₁ upRel).hom ≫ p₀ ≫ (doubleXIso₀ d₂ upRel).inv)
    (hf₁ : f.f 0 = (doubleXIso₁ d₁ upRel (by decide)).hom ≫ p₁ ≫ (doubleXIso₁ d₂ upRel (by decide)).inv)
    (hg₀ : g.f (-1) = (doubleXIso₀ d₂ upRel).hom ≫ q₀ ≫ (doubleXIso₀ d₁ upRel).inv)
    (hg₁ : g.f 0 = (doubleXIso₁ d₂ upRel (by decide)).hom ≫ q₁ ≫ (doubleXIso₁ d₁ upRel (by decide)).inv)
    (hpq₀ : p₀ ≫ q₀ - 𝟙 X₀ = d₁ ≫ h) (hpq₁ : p₁ ≫ q₁ - 𝟙 X₁ = h ≫ d₁) : Q.map f ≫ Q.map g = 𝟙 _ := by
  rw [← Functor.map_comp]
  refine (doubleHomotopy_of_twoTerm (f ≫ g) (𝟙 _) h ?_ ?_).trans (Q.map_id _)
  · rw [comp_f, HomologicalComplex.id_f, hf₀, hg₀]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [show 𝟙 ((double d₁ upRel).X (-1)) = (doubleXIso₀ d₁ upRel).hom ≫ 𝟙 X₀ ≫ (doubleXIso₀ d₁ upRel).inv by simp,
      ← Preadditive.comp_sub, ← Category.assoc p₀, ← Preadditive.sub_comp, hpq₀]; simp only [Category.assoc]
  · rw [comp_f, HomologicalComplex.id_f, hf₁, hg₁]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [show 𝟙 ((double d₁ upRel).X 0) = (doubleXIso₁ d₁ upRel (by decide)).hom ≫ 𝟙 X₁ ≫ (doubleXIso₁ d₁ upRel (by decide)).inv by simp,
      ← Preadditive.comp_sub, ← Category.assoc p₁, ← Preadditive.sub_comp, hpq₁]; simp only [Category.assoc]
lemma stalkBackChainMap_f_negOne (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) [DecidableEq (OrderDual (OpenNhds x))] :
    (stalkBackChainMap R B a E α x).f (-1) = (doubleXIso₀ ((stalkF B x).map (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).f) upRel).hom ≫
      stalkBackConormalHom R B a E α x ≫ (doubleXIso₀ ((stalkF B x).map (presSeq R B a E α).f) upRel).inv := by
  dsimp only [stalkBackChainMap]; exact mkDoubleHom_f_negOne _ _ _
lemma stalkBackChainMap_f_zero (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) [DecidableEq (OrderDual (OpenNhds x))] :
    (stalkBackChainMap R B a E α x).f 0 = (doubleXIso₁ ((stalkF B x).map (presSeq R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)).f) upRel (by decide)).hom ≫
      stalkBackTensorHom R B a E α x ≫ (doubleXIso₁ ((stalkF B x).map (presSeq R B a E α).f) upRel (by decide)).inv := by
  dsimp only [stalkBackChainMap]; exact mkDoubleHom_f_zero _ _ _
lemma stalk_homotopy_negOne_pres (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) [DecidableEq (OrderDual (OpenNhds x))] :
    let J := siteTop X; let F_x := stalkF B x; let S_c := presSeq R B a (underlyingPresheaf J B) (𝟙 _)
    stalkBackConormalHom R B a E α x ≫ F_x.map (presentationConormalMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α)) - 𝟙 _ =
      F_x.map S_c.f ≫ stalkBackHomotopy R B a E α x := by
  let J := siteTop X; let A_E := presFree R E; let A_c := presFree R (underlyingPresheaf J B)
  let a_E := presCoeff R E; let a_c := presCoeff R (underlyingPresheaf J B); let φ_E := presMap R B a E α; let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _)
  have hc₁ := freeAlgebraSheafCoefficientMap_comp_desc J R B E a α; have hc₂ := freeAlgebraSheafCoefficientMap_comp_desc J R B (underlyingPresheaf J B) a (𝟙 _)
  have ha := freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap J R E (underlyingPresheaf J B) α; have hφ := freeAlgebraMap_comp_presentation J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α)
  exact stalk_homotopy_negOne_abstract R A_E A_c B a_E a_c φ_E φ_c a hc₁ hc₂ x (freeAlgebraMap J R E (underlyingPresheaf J B) α) hφ ha (stalkExtensionHomBack R B a E α x)
    (stalkBackConormalHom R B a E α x) (fun ξ => stalkBackConormalHom_apply R B a E α x ξ) (stalkBackHomotopy R B a E α x) (fun η => stalkBackHomotopy_apply R B a E α x η)
lemma stalk_homotopy_zero_pres (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) [DecidableEq (OrderDual (OpenNhds x))] :
    let J := siteTop X; let F_x := stalkF B x; let S_c := presSeq R B a (underlyingPresheaf J B) (𝟙 _)
    stalkBackTensorHom R B a E α x ≫ F_x.map (presentationTensorMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α)) - 𝟙 _ =
      stalkBackHomotopy R B a E α x ≫ F_x.map S_c.f := by
  let J := siteTop X; let A_E := presFree R E; let A_c := presFree R (underlyingPresheaf J B)
  let a_E := presCoeff R E; let a_c := presCoeff R (underlyingPresheaf J B); let φ_E := presMap R B a E α; let φ_c := presMap R B a (underlyingPresheaf J B) (𝟙 _)
  have hc₁ := freeAlgebraSheafCoefficientMap_comp_desc J R B E a α; have hc₂ := freeAlgebraSheafCoefficientMap_comp_desc J R B (underlyingPresheaf J B) a (𝟙 _)
  have ha := freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap J R E (underlyingPresheaf J B) α; have hφ := freeAlgebraMap_comp_presentation J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α)
  exact stalk_homotopy_zero_abstract R A_E A_c B a_E a_c φ_E φ_c a hc₁ hc₂ x (freeAlgebraMap J R E (underlyingPresheaf J B) α) hφ ha (stalkExtensionHomBack R B a E α x)
    (stalkBackTensorHom R B a E α x) (fun η => stalkBackTensorHom_apply R B a E α x η) (stalkBackHomotopy R B a E α x) (fun η => stalkBackHomotopy_apply R B a E α x η)
/-- Direct homotopy inverse: `Q.map (stalkBackChainMap ...) ≫ Q.map (cmp_st_abs ...) = 𝟙 _`. -/
theorem stalk_Q_map_back_comp_cmp_eq_id (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] (x : X) [DecidableEq (OrderDual (OpenNhds x))] :
    Q.map (stalkBackChainMap R B a E α x) ≫ Q.map (cmp_st_abs (siteTop X) R B a E α (stalkF B x)) = 𝟙 _ := by
  let J := siteTop X; let F_x := stalkF B x
  let d₁ := F_x.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a (underlyingPresheaf J B) (𝟙 _)).f
  let d₂ := F_x.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R B a E α).f
  let f : double d₁ upRel ⟶ double d₂ upRel := stalkBackChainMap R B a E α x
  let g : double d₂ upRel ⟶ double d₁ upRel := cmp_st_abs J R B a E α F_x
  let p₀ := stalkBackConormalHom R B a E α x
  let p₁ := stalkBackTensorHom R B a E α x
  let q₀ := F_x.map (presentationConormalMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α))
  let q₁ := F_x.map (presentationTensorMap.{u, u, u, u} J R E (underlyingPresheaf J B) α B a α (𝟙 _) (Category.comp_id α))
  let h := stalkBackHomotopy R B a E α x
  refine double_Q_map_comp_eq_id (d₁ := d₁) (d₂ := d₂) f g p₀ p₁ q₀ q₁ h ?_ ?_ ?_ ?_ ?_ ?_
  · exact stalkBackChainMap_f_negOne R B a E α x
  · exact stalkBackChainMap_f_zero R B a E α x
  · rw [cmp_st_abs_f_negOne]; rfl
  · rw [cmp_st_abs_f_zero]; rfl
  · exact stalk_homotopy_negOne_pres R B a E α x
  · exact stalk_homotopy_zero_pres R B a E α x
end
set_option backward.isDefEq.respectTransparency false in
lemma conormalToIdeal_stalk_eq {X_rs S' : RingedSpace.{u, u}} (f : X_rs ⟶ S') {G : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf (J := siteTop X_rs.carrier) X_rs.sheaf)} (P : AlgebraSquareZeroExtension f G) (x : X_rs.carrier) [DecidableEq (OrderDual (OpenNhds x))]
    {q : ToType (TopCat.Presheaf.stalk (presFree (inverseImageBaseRing f) (underlyingPresheaf (siteTop X_rs.carrier) X_rs.sheaf)).obj x)} (hq : q ∈ stalkKernelIdeal (presMap (inverseImageBaseRing f) X_rs.sheaf (structureRingMap f) (underlyingPresheaf (siteTop X_rs.carrier) X_rs.sheaf) (𝟙 _)).hom x)
    (U : Opens X_rs.carrier) (hx : x ∈ U) (s_P : kernelIdeal P.presentation.hom (op U)) (hgs : (TopCat.Presheaf.germ (C := CommRingCat.{u}) _ U x hx).hom s_P.1 = freeAlgebraStalkBackHom _ X_rs.sheaf (structureRingMap f) P.generators P.generatorsMap x q) :
    let J := siteTop X_rs.carrier; let F_x := stalkF X_rs.sheaf x; let e_c := conormalSheafStalkLinearEquiv (presFree _ (underlyingPresheaf J X_rs.sheaf)) X_rs.sheaf (presMap _ X_rs.sheaf (structureRingMap f) (underlyingPresheaf J X_rs.sheaf) (𝟙 _)) x
    (F_x.map P.toPresented.conormalToIdeal).hom ((stalkBackConormalHom _ X_rs.sheaf (structureRingMap f) P.generators P.generatorsMap x).hom (e_c.symm ((stalkKernelIdeal _ x).toCotangent ⟨q, hq⟩))) =
      (modGerm G U x hx).hom (P.ideal.app (op U) ⟨(P.lift.hom.app (op U)).hom s_P.1, by change ((P.lift ≫ P.reduction).hom.app (op U)).hom s_P.1 = 0; rw [P.lift_comp_reduction]; exact s_P.2⟩) := by
  intro J F_x e_c; let _ := stalkAlgebraBase (inverseImageBaseRing f) X_rs.sheaf (structureRingMap f) x; let e_E := conormalSheafStalkLinearEquiv (presFree _ P.generators) X_rs.sheaf P.presentation x
  let P_E := stalkExtension (inverseImageBaseRing f) (presFree _ P.generators) X_rs.sheaf (presCoeff _ P.generators) P.presentation (structureRingMap f) x (freeAlgebraSheafCoefficientMap_comp_desc J (inverseImageBaseRing f) X_rs.sheaf P.generators (structureRingMap f) P.generatorsMap)
  have hback : (stalkBackConormalHom _ X_rs.sheaf (structureRingMap f) P.generators P.generatorsMap x).hom (e_c.symm ((stalkKernelIdeal _ x).toCotangent ⟨q, hq⟩)) =
      (modGerm (conormalSheaf J _ X_rs.sheaf P.presentation) U x hx).hom (conormalClass J (inverseImageBaseRing f) (presFree (inverseImageBaseRing f) P.generators) X_rs.sheaf (presCoeff (inverseImageBaseRing f) P.generators) P.presentation (op U) s_P) := by
    apply e_E.injective; dsimp only [stalkBackConormalHom, mkStalkModHom, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
    let eq_E : _ ≃+ P_E.Cotangent := e_E.toAddEquiv.trans { toFun := (Cotangent.of (P := P_E) : _ → P_E.Cotangent), invFun := Cotangent.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    let y : P_E.Cotangent := Cotangent.map (stalkExtensionHomBack (inverseImageBaseRing f) X_rs.sheaf (structureRingMap f) P.generators P.generatorsMap x) (Cotangent.of (e_c (e_c.symm ((stalkKernelIdeal _ x).toCotangent ⟨q, hq⟩))))
    change e_E (eq_E.symm y) = _
    rw [show ∀ z : P_E.Cotangent, e_E (eq_E.symm z) = z.val from fun z => e_E.toAddEquiv.apply_symm_apply z.val]
    dsimp only [y]; rw [e_c.apply_symm_apply, conormalSheafStalkLinearEquiv_germ_conormalClass]
    change (stalkKernelIdeal P.presentation.hom x).toCotangent ⟨freeAlgebraStalkBackHom _ X_rs.sheaf _ P.generators P.generatorsMap x q, _⟩ = (stalkKernelIdeal P.presentation.hom x).toCotangent ⟨_, _⟩
    exact congrArg (stalkKernelIdeal P.presentation.hom x).toCotangent (Subtype.ext hgs.symm)
  refine (congrArg (F_x.map P.toPresented.conormalToIdeal).hom hback).trans ?_
  refine (stalkMap_germ (tenRing X_rs.sheaf) x P.toPresented.conormalToIdeal U hx _).trans ?_
  exact congrArg (modGerm G U x hx).hom ((conormalDesc_conormalClass _ _ _ _ _ (op U) s_P).trans (P.idealRestriction_app (op U) s_P))
end StalkDerivedComparison

/-! ### Section 4: Power-series coefficient extraction and base-change helpers -/
section DVRPowerSeriesReduction
section
variable {L : Type u} [Field L]
/-- The nilpotent uniformizer `t₁ = mk X` in `TruncPoly L 1`. -/
def truncPolyOneT : TruncPoly L 1 := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial L) ^ (1 + 1)}) Polynomial.X
lemma truncPolyOneT_sq : (truncPolyOneT (L := L)) ^ 2 = 0 := by dsimp only [truncPolyOneT]; rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
lemma aug_truncPolyOneT : TruncPoly.aug (k := L) 1 truncPolyOneT = 0 := by simp [truncPolyOneT, TruncPoly.aug]
set_option backward.isDefEq.respectTransparency false in
lemma truncPolyCoeffAt_one_truncPolyOneT : truncPolyCoeffAt L 1 1 le_rfl truncPolyOneT = 1 := by
  change ((Ideal.span {(Polynomial.X : Polynomial L) ^ (1 + 1)}).restrictScalars L).liftQ (Polynomial.lcoeff L 1) _ (Submodule.Quotient.mk Polynomial.X) = 1
  rw [Submodule.liftQ_apply, Polynomial.lcoeff_apply, Polynomial.coeff_X_one]
lemma truncPolyCoeffAt_zero_eq_aug (a : TruncPoly L 1) : truncPolyCoeffAt L 1 0 zero_le_one a = TruncPoly.aug (k := L) 1 a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a; change Polynomial.lcoeff L 0 p = Polynomial.aeval (0 : L) p; simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
set_option backward.isDefEq.respectTransparency false in
lemma truncPolyCoeffAt_algebraMap {j : ℕ} (hj : j ≤ 1) (c : L) : truncPolyCoeffAt L 1 j hj (algebraMap L (TruncPoly L 1) c) = if j = 0 then c else 0 := by
  change ((Ideal.span {(Polynomial.X : Polynomial L) ^ (1 + 1)}).restrictScalars L).liftQ (Polynomial.lcoeff L j) _ (Submodule.Quotient.mk (Polynomial.C c)) = _
  rw [Submodule.liftQ_apply, Polynomial.lcoeff_apply, Polynomial.coeff_C]
set_option backward.isDefEq.respectTransparency false in
lemma truncPolyCoeffAt_t1_mul_algebraMap {j : ℕ} (hj : j ≤ 1) (c : L) : truncPolyCoeffAt L 1 j hj (truncPolyOneT * algebraMap L (TruncPoly L 1) c) = if j = 1 then c else 0 := by
  change ((Ideal.span {(Polynomial.X : Polynomial L) ^ (1 + 1)}).restrictScalars L).liftQ (Polynomial.lcoeff L j) _ (Submodule.Quotient.mk (Polynomial.X * Polynomial.C c)) = _
  rw [Submodule.liftQ_apply, Polynomial.lcoeff_apply, mul_comm, Polynomial.coeff_C_mul_X]
lemma truncPolyOne_eq_add_X_mul (a : TruncPoly L 1) : a = algebraMap L (TruncPoly L 1) (TruncPoly.aug (k := L) 1 a) + truncPolyOneT * algebraMap L (TruncPoly L 1) (truncPolyCoeffAt L 1 1 le_rfl a) := by
  apply truncPoly_ext L; intro j hj; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simp [truncPolyCoeffAt_zero_eq_aug, truncPolyCoeffAt_algebraMap, truncPolyCoeffAt_t1_mul_algebraMap, aug_truncPolyOneT]
end
/-- Termwise extraction of the `t₁`-coefficient of a power series over `L[t]/(t²)`. -/
def psCoeffT₁ (L : Type u) [Field L] : PowerSeries (TruncPoly L 1) →ₗ[L] PowerSeries L :=
  { toFun := fun F => PowerSeries.mk fun n => truncPolyCoeffAt L 1 1 le_rfl (PowerSeries.coeff n F)
    map_add' := fun _ _ => by ext n; simp [map_add]
    map_smul' := fun _ _ => by ext n; simp }
section
variable {L : Type u} [Field L]
@[simp] lemma coeff_psCoeffT₁ (F : PowerSeries (TruncPoly L 1)) (n : ℕ) : PowerSeries.coeff n (psCoeffT₁ L F) = truncPolyCoeffAt L 1 1 le_rfl (PowerSeries.coeff n F) := by simp [psCoeffT₁]
lemma psCoeffT₁_map_algebraMap (F : PowerSeries L) : psCoeffT₁ L (F.map (algebraMap L (TruncPoly L 1))) = 0 := by ext n; rw [coeff_psCoeffT₁, PowerSeries.coeff_map, truncPolyCoeffAt_algebraMap]; simp
lemma psCoeffT₁_t1_mul (F : PowerSeries (TruncPoly L 1)) : psCoeffT₁ L (PowerSeries.C truncPolyOneT * F) = F.map (TruncPoly.aug (k := L) 1).toRingHom := by
  ext n; rw [coeff_psCoeffT₁, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]; conv_lhs => rw [truncPolyOne_eq_add_X_mul (PowerSeries.coeff n F)]
  rw [mul_add, ← mul_assoc, ← sq, truncPolyOneT_sq, zero_mul, add_zero, truncPolyCoeffAt_t1_mul_algebraMap]; simp
lemma psCoeffT₁_mul (F G : PowerSeries (TruncPoly L 1)) : psCoeffT₁ L (F * G) = (F.map (TruncPoly.aug (k := L) 1).toRingHom) * psCoeffT₁ L G + (G.map (TruncPoly.aug (k := L) 1).toRingHom) * psCoeffT₁ L F := by
  ext n; rw [coeff_psCoeffT₁, PowerSeries.coeff_mul, map_sum, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, truncPolyCoeffAt L 1 1 le_rfl (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (TruncPoly.aug (k := L) 1 (PowerSeries.coeff p.1 F) * truncPolyCoeffAt L 1 1 le_rfl (PowerSeries.coeff p.2 G) + TruncPoly.aug (k := L) 1 (PowerSeries.coeff p.2 G) * truncPolyCoeffAt L 1 1 le_rfl (PowerSeries.coeff p.1 F)) := by
    refine Finset.sum_congr rfl fun p _ => ?_; conv_lhs => rw [truncPolyOne_eq_add_X_mul (PowerSeries.coeff p.1 F), truncPolyOne_eq_add_X_mul (PowerSeries.coeff p.2 G)]
    set a₀ := TruncPoly.aug (k := L) 1 (PowerSeries.coeff p.1 F); set a₁ := truncPolyCoeffAt L 1 1 le_rfl (PowerSeries.coeff p.1 F); set b₀ := TruncPoly.aug (k := L) 1 (PowerSeries.coeff p.2 G); set b₁ := truncPolyCoeffAt L 1 1 le_rfl (PowerSeries.coeff p.2 G)
    have hring : (algebraMap L (TruncPoly L 1) a₀ + truncPolyOneT * algebraMap L _ a₁) * (algebraMap L _ b₀ + truncPolyOneT * algebraMap L _ b₁) =
        algebraMap L _ a₀ * algebraMap L _ b₀ + truncPolyOneT * (algebraMap L _ a₀ * algebraMap L _ b₁ + algebraMap L _ b₀ * algebraMap L _ a₁) + (truncPolyOneT ^ 2) * (algebraMap L _ a₁ * algebraMap L _ b₁) := by ring
    rw [hring, truncPolyOneT_sq, zero_mul, add_zero, ← map_mul (algebraMap L (TruncPoly L 1)), ← map_mul (algebraMap L (TruncPoly L 1)), ← map_mul (algebraMap L (TruncPoly L 1)), ← map_add (algebraMap L (TruncPoly L 1)), map_add, truncPolyCoeffAt_algebraMap, truncPolyCoeffAt_t1_mul_algebraMap]; simp
  rw [hsum, Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun p _ => by rw [PowerSeries.coeff_map, coeff_psCoeffT₁]; rfl
  exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun _ => by simp [add_comm]) fun p _ => by rw [PowerSeries.coeff_map, coeff_psCoeffT₁]; rfl
end
lemma psCoeffT₁_truncToTruncPoly_deformationSeries {Ω : Type u} [Field Ω] (e : ℕ) (lam mu : Ω) (g₂ : PowerSeries Ω) (H : PowerSeries (PowerSeries Ω)) :
    psCoeffT₁ Ω ((deformationSeries e lam mu g₂ H).map (truncToTruncPoly Ω 1).toRingHom) = PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X + PowerSeries.X ^ 2 * g₂ := by
  have hx1 : (truncToTruncPoly Ω 1).toRingHom PowerSeries.X = truncPolyOneT := by
    apply truncPoly_ext Ω; intro j hj; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, truncPolyCoeffAt_truncToTruncPoly]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simp [truncPolyCoeffAt_zero_eq_aug, aug_truncPolyOneT, truncPolyCoeffAt_one_truncPolyOneT]
  have hdef : (deformationSeries e lam mu g₂ H).map (truncToTruncPoly Ω 1).toRingHom = PowerSeries.X ^ e + PowerSeries.C truncPolyOneT * ((PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X + PowerSeries.X ^ 2 * g₂).map (algebraMap Ω (TruncPoly Ω 1))) := by
    dsimp only [deformationSeries]; rw [map_add, map_add, map_pow, PowerSeries.map_X, map_mul, PowerSeries.map_C, hx1, map_mul, PowerSeries.map_C, map_pow, hx1, truncPolyOneT_sq, map_zero, zero_mul, add_zero]
    congr 2; ext n; simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; exact AlgHom.commutes (truncToTruncPoly Ω 1) _
  rw [hdef, map_add, show PowerSeries.X ^ e = (PowerSeries.X ^ e : PowerSeries Ω).map (algebraMap Ω _) from by simp, psCoeffT₁_map_algebraMap, zero_add, psCoeffT₁_t1_mul]; ext n; rw [PowerSeries.coeff_map]; change (TruncPoly.aug (k := Ω) 1) (algebraMap Ω _ _) = _; simp
lemma coeff_one_mul_eq_zero {Ω : Type u} [Field Ω] {p q : PowerSeries Ω} (hp₀ : PowerSeries.constantCoeff p = 0) (hp₁ : PowerSeries.coeff 1 p = 0) : PowerSeries.coeff 1 (p * q) = 0 := by
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff, hp₀, hp₁, zero_mul, add_zero]
lemma coeff_pow_of_constantCoeff_eq_zero {Ω : Type u} [Field Ω] {p : PowerSeries Ω} (hp : PowerSeries.constantCoeff p = 0) : (∀ k : ℕ, 1 ≤ k → PowerSeries.constantCoeff (p ^ k) = 0) ∧ (∀ k : ℕ, 2 ≤ k → PowerSeries.coeff 1 (p ^ k) = 0) := by
  have h1 : ∀ k : ℕ, 1 ≤ k → PowerSeries.constantCoeff (p ^ k) = 0 := fun k hk => by cases k with | zero => omega | succ m => rw [pow_succ, map_mul, hp, mul_zero]
  refine ⟨h1, fun k hk => ?_⟩
  rcases k with _ | _ | m'; · omega
  · omega
  · rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]; simp [PowerSeries.coeff_zero_eq_constantCoeff, h1 (m' + 1) (by omega), hp]
section
variable {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra Ω R] (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R))) {ϖ : R} (hϖ : Irreducible ϖ)
lemma dvr_powerSeries_coeffs (Φ₀ : R →+* PowerSeries Ω) (hΦ_alg : ∀ c : Ω, Φ₀ (algebraMap Ω R c) = PowerSeries.C c) (hϖ₀ : PowerSeries.constantCoeff (Φ₀ ϖ) = 0) (hϖ₁ : PowerSeries.coeff 1 (Φ₀ ϖ) = 1) (r : R) :
    PowerSeries.constantCoeff (Φ₀ r) = dvrCoeff hres hϖ 0 r ∧ PowerSeries.coeff 1 (Φ₀ r) = dvrCoeff hres hϖ 1 r := by
  have hdec := dvr_taylor_decomp hres hϖ 2 r; rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one] at hdec; have hpow := coeff_pow_of_constantCoeff_eq_zero hϖ₀; have happ := congrArg Φ₀ hdec; rw [map_add, map_add, hΦ_alg, map_mul, hΦ_alg, map_mul, map_pow] at happ; refine ⟨?_, ?_⟩
  · have hcc := congrArg PowerSeries.constantCoeff happ; simp only [map_add, map_mul, PowerSeries.constantCoeff_C, hϖ₀, mul_zero, add_zero] at hcc; rw [hpow.1 2 (by omega), zero_mul, add_zero] at hcc; exact hcc
  · have hc1 := congrArg (PowerSeries.coeff 1) happ; simp only [map_add, PowerSeries.coeff_C_mul, hϖ₁, mul_one, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte, zero_add] at hc1; rw [coeff_one_mul_eq_zero (hpow.1 2 (by omega)) (hpow.2 2 (by omega)), add_zero] at hc1; exact hc1
lemma dvr_powerSeries_coeffs_of_mem_span_pow (Φ₀ : R →+* PowerSeries Ω) (hΦ_alg : ∀ c : Ω, Φ₀ (algebraMap Ω R c) = PowerSeries.C c) (hϖ₀ : PowerSeries.constantCoeff (Φ₀ ϖ) = 0) (hϖ₁ : PowerSeries.coeff 1 (Φ₀ ϖ) = 1)
    {r : R} {e : ℕ} (hr : r ∈ Ideal.span {ϖ ^ (e - 1)}) : (2 ≤ e → dvrCoeff hres hϖ 0 r = 0) ∧ (3 ≤ e → dvrCoeff hres hϖ 1 r = 0) := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr; have hpow := coeff_pow_of_constantCoeff_eq_zero hϖ₀; have hcf := dvr_powerSeries_coeffs hres hϖ Φ₀ hΦ_alg hϖ₀ hϖ₁ (ϖ ^ (e - 1) * q)
  exact ⟨fun he2 => by rw [← hcf.1, map_mul, map_pow, map_mul, hpow.1 (e - 1) (by omega), zero_mul], fun he3 => by rw [← hcf.2, map_mul, map_pow, coeff_one_mul_eq_zero (hpow.1 (e - 1) (by omega)) (hpow.2 (e - 1) (by omega))]⟩
lemma dvrQuot_powerSeries_coeff_zero_and_one (e : ℕ) (r : R) :
    (∀ he : 0 < e - 1, powerSeriesQuotCoeff Ω he (dvrQuotEquivPowerSeriesQuot ϖ hϖ hres (e - 1) (Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) r)) = dvrCoeff hres hϖ 0 r) ∧
    (∀ he : 1 < e - 1, powerSeriesQuotCoeff Ω he (dvrQuotEquivPowerSeriesQuot ϖ hϖ hres (e - 1) (Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) r)) = dvrCoeff hres hϖ 1 r) := by
  have hq : ∀ {n : ℕ} (hn : n < e - 1), powerSeriesQuotCoeff Ω hn (dvrQuotEquivPowerSeriesQuot ϖ hϖ hres (e - 1) (Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) r)) = dvrCoeff hres hϖ n r := fun {n} hn => by
    have hmk : Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) r = ∑ k ∈ Finset.range (e - 1), dvrCoeff hres hϖ k r • Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) (ϖ ^ k) := by
      have hrem : Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) (ϖ ^ (e - 1) * (dvrRem hres hϖ)^[e - 1] r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
      conv_lhs => rw [dvr_taylor_decomp hres hϖ (e - 1) r]
      rw [map_add, hrem, add_zero, map_sum]; exact Finset.sum_congr rfl fun k _ => by symm; rw [Algebra.smul_def, Ideal.Quotient.alg_map_eq, RingHom.comp_apply, Ideal.Quotient.algebraMap_eq, map_mul]
    rw [hmk, map_sum, map_sum]; have hterm : ∀ k ∈ Finset.range (e - 1), powerSeriesQuotCoeff Ω hn (dvrQuotEquivPowerSeriesQuot ϖ hϖ hres (e - 1) (dvrCoeff hres hϖ k r • Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) (ϖ ^ k))) = if k = n then dvrCoeff hres hϖ n r else 0 := fun k _ => by
      rw [map_smul, map_pow, map_pow, dvrQuotEquivPowerSeriesQuot_mk_uniformizer, LinearMap.map_smul, ← map_pow, powerSeriesQuotCoeff_mk, PowerSeries.coeff_X_pow]; by_cases hkn : k = n <;> simp [hkn, Ne.symm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hn]
  exact ⟨fun he => hq he, fun he => hq he⟩
end
def truncPolyMap {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] : TruncPoly K 1 →+* TruncPoly Ω 1 :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial K) ^ (1 + 1)}) ((Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial Ω) ^ (1 + 1)})).comp (Polynomial.mapRingHom (algebraMap K Ω))) fun _ hf => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf; rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
set_option backward.isDefEq.respectTransparency false in
lemma truncPolyMap_t1 {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] : truncPolyMap (Ω := Ω) (truncVar K 1) = truncPolyOneT := by
  rw [truncPolyMap, truncVar, Ideal.Quotient.lift_mk]; simp [truncPolyOneT]
set_option backward.isDefEq.respectTransparency false in
lemma aug_truncPolyMap {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] (a : TruncPoly K 1) : TruncPoly.aug (k := Ω) 1 (truncPolyMap a) = algebraMap K Ω (TruncPoly.aug (k := K) 1 a) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a; dsimp only [truncPolyMap]; rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom]
  change Polynomial.eval₂ (algebraMap Ω Ω) 0 (p.map (algebraMap K Ω)) = algebraMap K Ω (Polynomial.eval₂ (algebraMap K K) 0 p)
  rw [Algebra.algebraMap_self, Algebra.algebraMap_self, Polynomial.eval₂_at_zero, Polynomial.eval₂_at_zero, RingHom.id_apply, RingHom.id_apply, Polynomial.coeff_map]
set_option backward.isDefEq.respectTransparency false in
lemma truncPolyMap_truncToTruncPoly {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] (f : PowerSeries K) : truncPolyMap (truncToTruncPoly K 1 f) = truncToTruncPoly Ω 1 (f.map (algebraMap K Ω)) := by
  dsimp only [truncPolyMap, truncToTruncPoly]
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (PowerSeries.trunc (1 + 1) f)) = Ideal.Quotient.mk _ (PowerSeries.trunc (1 + 1) (f.map (algebraMap K Ω)))
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom]
  congr 1; ext n; simp only [Polynomial.coeff_map, PowerSeries.coeff_trunc]; split_ifs <;> simp
set_option backward.isDefEq.respectTransparency false in
lemma kaehler_baseChange_bijective_at {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω] (X : SmoothCurve K) (x' : (X.baseChange Ω).toScheme) :
    let p := baseChangeProj X Ω; let x := p.base x'; let _ : Algebra K (X.toScheme.presheaf.stalk x) := smoothCurveStalkAlgebra X x
    let _ : Algebra Ω ((X.baseChange Ω).toScheme.presheaf.stalk x') := smoothCurveStalkAlgebra (X.baseChange Ω) x'; let _ : Algebra (X.toScheme.presheaf.stalk x) ((X.baseChange Ω).toScheme.presheaf.stalk x') := (p.stalkMap x').hom.toAlgebra
    let _ : Algebra K ((X.baseChange Ω).toScheme.presheaf.stalk x') := ((algebraMap Ω _).comp (algebraMap K Ω)).toAlgebra; let _ : IsScalarTower K Ω ((X.baseChange Ω).toScheme.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let _ : IsScalarTower K (X.toScheme.presheaf.stalk x) ((X.baseChange Ω).toScheme.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq fun c => by
      change ((algebraMap Ω _).comp (algebraMap K Ω)) c = (p.stalkMap x').hom ((smoothCurveStalkAlgebra X x).algebraMap c)
      dsimp only [smoothCurveStalkAlgebra, RingHom.algebraMap_toAlgebra]
      rw [RingHom.comp_apply, smoothCurve_appLE_top_germ (X.baseChange Ω) (W := ⊤) (Set.mem_univ x'), smoothCurve_appLE_top_germ X (W := ⊤) (Set.mem_univ x), ← schemeSectionScalarHom_eq_appLE, ← schemeSectionScalarHom_eq_appLE]
      exact (congrArg ((X.baseChange Ω).toScheme.presheaf.germ ⊤ x' (Set.mem_univ x')).hom (schemeSectionScalarHom_baseChangeProj X Ω ⊤ c).symm).trans (Scheme.Hom.germ_stalkMap_apply p ⊤ x' (Set.mem_univ x') ((schemeSectionScalarHom X.str (op ⊤)) c)).symm
    Function.Bijective (LinearMap.liftBaseChange ((X.baseChange Ω).toScheme.presheaf.stalk x') (KaehlerDifferential.map K Ω (X.toScheme.presheaf.stalk x) ((X.baseChange Ω).toScheme.presheaf.stalk x'))) := by
  intro p x _ _ _ _ _ _; obtain ⟨W, hW, hxW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.toScheme.isBasis_affineOpens (U := ⊤) (Set.mem_univ x); let WΩ := p ⁻¹ᵁ W; have hWΩ : IsAffineOpen WΩ := hW.preimage p; have hx'WΩ : x' ∈ WΩ := hxW
  let XΩ := (X.baseChange Ω).toScheme; let xs := X.toScheme.presheaf.stalk x; let xs' := XΩ.presheaf.stalk x'; let _algkW : Algebra K Γ(X.toScheme, W) := (schemeSectionScalarHom X.str (op W)).toAlgebra
  let _algΩW : Algebra Ω Γ(XΩ, WΩ) := (schemeSectionScalarHom (X.baseChange Ω).str (op WΩ)).toAlgebra; let _algWW : Algebra Γ(X.toScheme, W) Γ(XΩ, WΩ) := (p.app W).hom.toAlgebra; let _algkW' : Algebra K Γ(XΩ, WΩ) := (_algWW.algebraMap.comp _algkW.algebraMap).toAlgebra
  let _ : Algebra Γ(X.toScheme, W) xs := (X.toScheme.presheaf.germ W x hxW).hom.toAlgebra; let _ : Algebra Γ(XΩ, WΩ) xs' := (XΩ.presheaf.germ WΩ x' hx'WΩ).hom.toAlgebra; let _ : Algebra Γ(X.toScheme, W) xs' := ((p.stalkMap x').hom.comp (X.toScheme.presheaf.germ W x hxW).hom).toAlgebra
  let _ : IsScalarTower K K xs := IsScalarTower.left K; let _ : IsScalarTower Ω Ω xs' := IsScalarTower.left Ω; let _ : IsScalarTower K Γ(X.toScheme, W) xs := IsScalarTower.of_algebraMap_eq fun c => by
    change (smoothCurveStalkAlgebra X x).algebraMap c = (X.toScheme.presheaf.germ W x hxW).hom ((schemeSectionScalarHom X.str (op W)) c); rw [schemeSectionScalarHom_eq_appLE]; exact smoothCurve_appLE_top_germ X hxW c
  let _ : IsScalarTower Γ(X.toScheme, W) xs xs' := IsScalarTower.of_algebraMap_eq fun _ => rfl; let _ : IsScalarTower Ω Γ(XΩ, WΩ) xs' := IsScalarTower.of_algebraMap_eq fun c => by
    change (smoothCurveStalkAlgebra (X.baseChange Ω) x').algebraMap c = (XΩ.presheaf.germ WΩ x' hx'WΩ).hom ((schemeSectionScalarHom (X.baseChange Ω).str (op WΩ)) c); rw [schemeSectionScalarHom_eq_appLE]; exact smoothCurve_appLE_top_germ (X.baseChange Ω) hx'WΩ c
  let _ : IsScalarTower K Ω Γ(XΩ, WΩ) := IsScalarTower.of_algebraMap_eq fun c => schemeSectionScalarHom_baseChangeProj X Ω W c; let _ : IsScalarTower K Γ(X.toScheme, W) Γ(XΩ, WΩ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower Γ(X.toScheme, W) Γ(XΩ, WΩ) xs' := IsScalarTower.of_algebraMap_eq fun s => (Scheme.Hom.germ_stalkMap_apply p W x' hxW s); let _ : Algebra.IsPushout K Ω Γ(X.toScheme, W) Γ(XΩ, WΩ) := isPushout_preimage_baseChangeProj X Ω hW
  let _ : IsLocalization (⊥ : Submonoid K) K := IsLocalization.of_le_isUnit (R := K) (S := (⊥ : Submonoid K)) (fun _ h => (Submonoid.mem_bot.mp h).symm ▸ isUnit_one); let _ : IsLocalization (⊥ : Submonoid Ω) Ω := IsLocalization.of_le_isUnit (R := Ω) (S := (⊥ : Submonoid Ω)) (fun _ h => (Submonoid.mem_bot.mp h).symm ▸ isUnit_one)
  let _ := hW.isLocalization_stalk ⟨x, hxW⟩; let _ := hWΩ.isLocalization_stalk ⟨x', hx'WΩ⟩; exact bijective_kaehlerBaseChange_of_isPushout_isLocalization (⊥ : Submonoid K) (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl (⊥ : Submonoid Ω) (hWΩ.primeIdealOf ⟨x', hx'WΩ⟩).asIdeal.primeCompl
set_option backward.isDefEq.respectTransparency false in
lemma stalkClosedPointTo_specMap_comp {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] (σ : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens)
    (hU : (Spec.map (CommRingCat.ofHom φ) ≫ σ).base (IsLocalRing.closedPoint (CommRingCat.of S)) ∈ U) (hU' : σ.base (IsLocalRing.closedPoint (CommRingCat.of R)) ∈ U) (s : Γ(X, U)) :
    (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ σ)).hom ((X.presheaf.germ U _ hU).hom s) = φ ((Scheme.stalkClosedPointTo σ).hom ((X.presheaf.germ U _ hU').hom s)) := by
  let _ : IsLocalHom (Scheme.stalkClosedPointTo σ ≫ CommRingCat.ofHom φ).hom := by rw [CommRingCat.hom_comp]; exact RingHom.isLocalHom_comp φ (Scheme.stalkClosedPointTo σ).hom
  have hL : Spec.map (CommRingCat.ofHom φ) ≫ σ = Spec.map (Scheme.stalkClosedPointTo σ ≫ CommRingCat.ofHom φ) ≫ X.fromSpecStalk (σ.base (IsLocalRing.closedPoint (CommRingCat.of R))) := by rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  rw [stalkClosedPointTo_congr hL, stalkCongr_hom]; erw [germ_stalkSpecializes_apply]; rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk, CommRingCat.hom_comp, RingHom.comp_apply]; rfl
end DVRPowerSeriesReduction

/-! ### Section 5: First-order stalk transport setup and pullback cancellation -/
section FirstOrderStalkSetupBase
section
variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
abbrev ringedSpaceCanSeq {X S : RingedSpace.{u, u}} (f : X ⟶ S) := canonicalConormalSequence.{u, u, u, u} (siteTop X.carrier) (inverseImageSheaf f) X.sheaf (inverseImageStructureMap f)
abbrev trivSeqTot (π : CurveCover K C D) := ringedSpaceCanSeq (trivH₀ π)
set_option backward.isDefEq.respectTransparency false in
abbrev trivSeqComp (π : CurveCover K C D) := presSeq (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf) (𝟙 _)
abbrev ptZ_K (C : SmoothCurve K) {D : SmoothCurve K} (π : CurveCover K C D) (z : ramSupport π) : C.toScheme := (bcProj C).base z.1
abbrev ptX_K {C D : SmoothCurve K} (π : CurveCover K C D) (z : ramSupport π) : (triv𝒟₀ π).C_A.toScheme := (trivIso π).hom.base (ptZ_K C π z)
abbrev ramShortComplex (π : CurveCover K C D) (z : ramSupport π) := localConormalShortComplex (CurveCover.baseChange (algCl K) π) (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange (algCl K) π) z.2) (ramChartGerm π z)
set_option backward.isDefEq.respectTransparency false in
/-- Base-point stalk functor `F_X` on `𝒟₀.C_A` at `x_K`. -/
def stalkFunctorX₀ (π : CurveCover K C D) (z : ramSupport π) := stalkF (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z)
set_option backward.isDefEq.respectTransparency false in
/-- Exact scalar transport `G_XΩ` from the `RingCat` stalk at `x_K` on `𝒟₀.C_A` to `ModuleCat R_z`. -/
def scalarTransXΩ (π : CurveCover K C D) (z : ramSupport π) :
    ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z)) ⥤
      ModuleCat.{u} ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1) :=
  ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom ⋙ extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom ⋙ extSc ((bcProj C).stalkMap z.1).hom
set_option backward.isDefEq.respectTransparency false in
abbrev stalkTotXΩ (π : CurveCover K C D) (z : ramSupport π) := stalkFunctorX₀ π z ⋙ scalarTransXΩ π z
end
lemma trivJ₀_s_t1_eq_zero (K : Type u) [Field K] (D : SmoothCurve K) : ((trivJ₀ K D).hom.c.app (op ⊤)).hom (truncGlobalSection D 1 (truncVar K 1)) = 0 := hs_t1_zero D
set_option backward.isDefEq.respectTransparency false in
lemma ringStalkRingEquiv_eq_commStalkRingEquiv (X : Scheme.{u}) (x : X) (r : ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing X.toRingedSpace).obj x)) :
    ringStalkRingEquiv X x r = commStalkRingEquiv X.sheaf.obj x r := by
  obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq (structureSheafRing X.toRingedSpace).obj r
  exact (ringStalkRingEquiv_germ X x U hx s).trans (SemilinearStalk.commStalkRingEquiv_germ X.sheaf.obj x U hx s).symm
section
variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D) (z : ramSupport π)
set_option backward.isDefEq.respectTransparency false in
lemma scalarTransXΩ_preserves : (scalarTransXΩ π z).Additive ∧ PreservesFiniteLimits (scalarTransXΩ π z) ∧ PreservesFiniteColimits (scalarTransXΩ π z) := by
  dsimp only [scalarTransXΩ]; let eq_X := (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom
  let r_X : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z)) ⥤ ModuleCat.{u} ((triv𝒟₀ π).C_A.toScheme.presheaf.stalk (ptX_K π z)) := ModuleCat.restrictScalars eq_X
  let E_1 : ModuleCat.{u} ((triv𝒟₀ π).C_A.toScheme.presheaf.stalk (ptX_K π z)) ⥤ ModuleCat.{u} (C.toScheme.presheaf.stalk (ptZ_K C π z)) := extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let E_2 : ModuleCat.{u} (C.toScheme.presheaf.stalk (ptZ_K C π z)) ⥤ ModuleCat.{u} ((C.baseChange (algCl K)).toScheme.presheaf.stalk z.1) := extSc ((bcProj C).stalkMap z.1).hom
  have _ : r_X.Additive := inferInstanceAs ((ModuleCat.restrictScalars.{u, u, u} eq_X).Additive); have h_r_fl : PreservesFiniteLimits r_X := inferInstanceAs (PreservesFiniteLimits (ModuleCat.restrictScalars.{u, u, u} eq_X)); have h_r_fc : PreservesFiniteColimits r_X := inferInstanceAs (PreservesFiniteColimits (ModuleCat.restrictScalars.{u, u, u} eq_X))
  have _ : E_1.Additive := inferInstanceAs ((ModuleCat.extendScalars.{u, u, u} ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).Additive); have _ : E_2.Additive := inferInstanceAs ((ModuleCat.extendScalars.{u, u, u} ((bcProj C).stalkMap z.1).hom).Additive)
  have h_1_fl : PreservesFiniteLimits E_1 := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (Flat.stalkMap (trivIso π).hom (ptZ_K C π z)); have h_2_fl : PreservesFiniteLimits E_2 := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (Flat.stalkMap (bcProj C) z.1)
  have h_1_fc : PreservesFiniteColimits E_1 := @PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _ _ _ _ E_1 (ModuleCat.extendRestrictScalarsAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).leftAdjoint_preservesColimits
  have h_2_fc : PreservesFiniteColimits E_2 := @PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _ _ _ _ E_2 (ModuleCat.extendRestrictScalarsAdj ((bcProj C).stalkMap z.1).hom).leftAdjoint_preservesColimits
  have _ : (E_1 ⋙ E_2).Additive := inferInstance; have h_12_fl : PreservesFiniteLimits (E_1 ⋙ E_2) := @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ E_1 E_2 h_1_fl h_2_fl; have h_12_fc : PreservesFiniteColimits (E_1 ⋙ E_2) := @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ E_1 E_2 h_1_fc h_2_fc
  have h_all_add : (r_X ⋙ (E_1 ⋙ E_2)).Additive := inferInstance; exact ⟨h_all_add, @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ r_X (E_1 ⋙ E_2) h_r_fl h_12_fl, @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ r_X (E_1 ⋙ E_2) h_r_fc h_12_fc⟩
set_option backward.isDefEq.respectTransparency false in
lemma stalkFunctorX₀_preserves : (stalkFunctorX₀ π z).Additive ∧ PreservesFiniteLimits (stalkFunctorX₀ π z) ∧ PreservesFiniteColimits (stalkFunctorX₀ π z) := by
  dsimp only [stalkFunctorX₀]; exact ⟨stalkFunctor_additive _ _, AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits _ _, AlgebraicGeometry.SheafOfModules.instPreservesFiniteColimitsStalkFunctor _ _⟩
set_option backward.isDefEq.respectTransparency false in
lemma stalkTotXΩ_preserves : (stalkTotXΩ π z).Additive ∧ PreservesFiniteLimits (stalkTotXΩ π z) ∧ PreservesFiniteColimits (stalkTotXΩ π z) := by
  have _ := (stalkFunctorX₀_preserves π z).1; have _ := (scalarTransXΩ_preserves π z).1
  exact ⟨inferInstance, @Limits.comp_preservesFiniteLimits _ _ _ _ _ _ (stalkFunctorX₀ π z) (scalarTransXΩ π z) (stalkFunctorX₀_preserves π z).2.1 (scalarTransXΩ_preserves π z).2.1, @Limits.comp_preservesFiniteColimits _ _ _ _ _ _ (stalkFunctorX₀ π z) (scalarTransXΩ π z) (stalkFunctorX₀_preserves π z).2.2 (scalarTransXΩ_preserves π z).2.2⟩
set_option backward.isDefEq.respectTransparency false in
/-- Canonical unit map from `M` into `(scalarTransXΩ π z).obj M`. -/
def unitXΩ (M : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))) (m : M) : (scalarTransXΩ π z).obj M :=
  ((extAdj ((bcProj C).stalkMap z.1).hom).unit.app _).hom (((extAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).unit.app ((ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom).obj M)).hom m)
set_option backward.isDefEq.respectTransparency false in
lemma extXΩ_of_unit {M : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))} {N : ModuleCat.{u} ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)} {φ ψ : (scalarTransXΩ π z).obj M ⟶ N} (h : ∀ m : M, φ.hom (unitXΩ π z M m) = ψ.hom (unitXΩ π z M m)) : φ = ψ := by
  dsimp only [scalarTransXΩ, Functor.comp_obj] at φ ψ ⊢
  let adj₁ := extAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom; let adj₂ := extAdj ((bcProj C).stalkMap z.1).hom
  apply (adj₂.homEquiv _ N).injective; rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]; apply (adj₁.homEquiv _ _).injective; rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]; exact ModuleCat.hom_ext (LinearMap.ext fun m => h m)
set_option backward.isDefEq.respectTransparency false in
lemma trivialZero_hring (r : TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing (triv𝒟₀ π).C_A.toScheme.toSheafedSpace).obj ((toSh (trivIso π).hom).hom.base (ptZ_K C π z))) :
    ringStalkRingEquiv C.toScheme (ptZ_K C π z) ((stalkRingMap (toSh (trivIso π).hom) (ptZ_K C π z)).hom r) = ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z) r) := by
  let p := (trivIso π).hom; let psh := toSh p; let z_pt := ptZ_K C π z; let x_pt := ptX_K π z
  obtain ⟨U, hxU, s0, rfl⟩ := exists_germ_eq (structureSheafRing (triv𝒟₀ π).C_A.toScheme.toSheafedSpace).obj r; let sX : Γ((triv𝒟₀ π).C_A.toScheme, U) := s0
  have h1 := Stacks.RingedSpace.stalkRingMap_germ psh z_pt U hxU sX
  have h2 : (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing C.toScheme.toRingedSpace).obj (p ⁻¹ᵁ U) z_pt hxU).hom ((p.app U).hom sX) = (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing C.toScheme.toSheafedSpace).obj ((RingedSpaceModuleAdjunction.opensMap psh).obj U) z_pt hxU).hom ((RingedSpaceModuleAdjunction.structureSheafHom psh).hom.app (op U) sX) := rfl
  have h3 : (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing (triv𝒟₀ π).C_A.toScheme.toRingedSpace).obj U x_pt hxU).hom sX = (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing (triv𝒟₀ π).C_A.toScheme.toSheafedSpace).obj U x_pt hxU).hom sX := rfl
  have hL := (congrArg (ringStalkRingEquiv C.toScheme z_pt) (h1.trans h2.symm)).trans (ringStalkRingEquiv_germ C.toScheme z_pt (p ⁻¹ᵁ U) hxU ((p.app U).hom sX))
  have hR := (congrArg (p.stalkMap z_pt).hom ((congrArg (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme x_pt) h3.symm).trans (ringStalkRingEquiv_germ (triv𝒟₀ π).C_A.toScheme x_pt U hxU sX))).trans (Scheme.Hom.germ_stalkMap_apply p U z_pt hxU sX); exact hL.trans hR.symm
set_option backward.isDefEq.respectTransparency false in
/-- Canonical `modulePullback iC ⋙ F_C` to `F_X ⋙ res_X ⋙ E_triv` natural isomorphism. -/
def trivialZeroStalkPullbackNatIso : RingedSpaceModuleAdjunction.modulePullback (toSh (trivIso π).hom) ⋙ stalkExtDecompFunctor C (ptZ_K C π z) ≅
    stalkFunctorX₀ π z ⋙ ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom ⋙ extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom := by
  let iC := toSh (trivIso π).hom; let eq_C := ringStalkRingEquiv C.toScheme (ptZ_K C π z)
  let eER := @extendRestrictNatIso _ _ _ _ (Stacks.RingedSpace.structureStalkCommRing (triv𝒟₀ π).C_A.toScheme.toSheafedSpace (ptX_K π z)) _ (Stacks.RingedSpace.structureStalkCommRing C.toScheme.toSheafedSpace (ptZ_K C π z)) _ (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)) eq_C (stalkRingMap iC (ptZ_K C π z)).hom ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom (trivialZero_hring π z)
  let iso1 := fun M => (ModuleCat.restrictScalars eq_C.symm.toRingHom).mapIso ((stalkModulePullbackFunctorIso iC (ptZ_K C π z)).app M); refine NatIso.ofComponents (fun M => iso1 M ≪≫ eER.app ((stalkFunctorX₀ π z).obj M)) fun {M N} φ => ?_
  have h1 : (ModuleCat.restrictScalars eq_C.symm.toRingHom).map ((RingedSpaceModuleAdjunction.modulePullback iC ⋙ AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf (ptZ_K C π z)).map φ) ≫ (iso1 N).hom = (iso1 M).hom ≫ (ModuleCat.restrictScalars eq_C.symm.toRingHom).map ((stalkBaseChange iC (ptZ_K C π z)).map ((stalkFunctorX₀ π z).map φ)) := by
    dsimp only [iso1, Functor.mapIso_hom]; rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg (ModuleCat.restrictScalars eq_C.symm.toRingHom).map ((stalkModulePullbackFunctorIso iC (ptZ_K C π z)).hom.naturality φ)
  have h2 := eER.hom.naturality ((stalkFunctorX₀ π z).map φ)
  calc
    _ = (_ ≫ (iso1 N).hom) ≫ eER.hom.app _ := (Category.assoc _ _ _).symm
    _ = ((iso1 M).hom ≫ _) ≫ eER.hom.app _ := congrArg (· ≫ _) h1
    _ = (iso1 M).hom ≫ (_ ≫ eER.hom.app _) := Category.assoc _ _ _
    _ = (iso1 M).hom ≫ (eER.hom.app _ ≫ (extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).map ((ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom).map ((stalkFunctorX₀ π z).map φ))) := congrArg ((iso1 M).hom ≫ ·) h2
    _ = _ := (Category.assoc _ _ _).symm
set_option backward.isDefEq.respectTransparency false in
lemma extSc_unit_naturality_comp {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] (g : R₁ →+* R₂) {A B C D : ModuleCat.{u} R₁} {V : ModuleCat.{u} R₂} (f₁ : A ⟶ B) (f₂ : B ⟶ C) (f₃ : C ⟶ D) (e : (extSc g).obj D ⟶ V) (a : A) :
    e.hom (((extSc g).map f₃).hom (((extSc g).map f₂).hom (((extSc g).map f₁).hom (((extAdj g).unit.app A).hom a)))) = e.hom (((extAdj g).unit.app D).hom (f₃.hom (f₂.hom (f₁.hom a)))) := by
  have h := congrArg (fun ψ => ψ.hom a) ((extAdj g).unit.naturality (f₁ ≫ f₂ ≫ f₃)); change (((extSc g).map (f₁ ≫ f₂ ≫ f₃)).hom (((extAdj g).unit.app A).hom a)) = ((extAdj g).unit.app D).hom (f₃.hom (f₂.hom (f₁.hom a))) at h
  rw [Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h; exact congrArg e.hom h
set_option backward.isDefEq.respectTransparency false in
lemma trivialZero_unit_transport {M : SheafOfModules.{u} (tenRing (triv𝒟₀ π).C_A.toScheme.sheaf)} {N : SheafOfModules.{u} C.toScheme.ringCatSheaf} {K₀ : ModuleCat.{u} (C.toScheme.presheaf.stalk (ptZ_K C π z))} {V : ModuleCat.{u} ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)}
    (e_pb : (RingedSpaceModuleAdjunction.modulePullback (toSh (trivIso π).hom)).obj M ⟶ N) (e_st : (stalkExtDecompFunctor C (ptZ_K C π z)).obj N ⟶ K₀) (e_Ω : (extSc ((bcProj C).stalkMap z.1).hom).obj K₀ ⟶ V) (U : (triv𝒟₀ π).C_A.toScheme.Opens) (hx : ptX_K π z ∈ U) (m : M.val.obj (op U)) :
    let iC := toSh (trivIso π).hom; let E_2 := extSc ((bcProj C).stalkMap z.1).hom
    e_Ω.hom ((E_2.map e_st).hom ((E_2.map ((stalkExtDecompFunctor C (ptZ_K C π z)).map e_pb)).hom ((E_2.map ((trivialZeroStalkPullbackNatIso π z).inv.app M)).hom (unitXΩ π z _ ((modGerm M U (ptX_K π z) hx).hom m))))) =
      e_Ω.hom (((extAdj ((bcProj C).stalkMap z.1).hom).unit.app K₀).hom (e_st.hom (((AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf (ptZ_K C π z)).map e_pb).hom ((modGerm ((RingedSpaceModuleAdjunction.modulePullback iC).obj M) ((trivIso π).hom ⁻¹ᵁ U) (ptZ_K C π z) hx).hom (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).unit.app M).val.app (op U) m))))) := by
  intro iC E_2; let adj_triv := extAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom; let gm := (modGerm M U (ptX_K π z) hx).hom m
  have htau : ((trivialZeroStalkPullbackNatIso π z).inv.app M).hom ((adj_triv.unit.app _).hom gm) = (modGerm ((RingedSpaceModuleAdjunction.modulePullback iC).obj M) ((trivIso π).hom ⁻¹ᵁ U) (ptZ_K C π z) hx).hom (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).unit.app M).val.app (op U) m) :=
    have htau1 := @extendRestrictNatIso_inv_app_unit _ _ _ _ (Stacks.RingedSpace.structureStalkCommRing (triv𝒟₀ π).C_A.toScheme.toSheafedSpace (ptX_K π z)) _ (Stacks.RingedSpace.structureStalkCommRing C.toScheme.toSheafedSpace (ptZ_K C π z)) _ (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)) (ringStalkRingEquiv C.toScheme (ptZ_K C π z)) (stalkRingMap iC (ptZ_K C π z)).hom _ (trivialZero_hring π z) ((stalkFunctorX₀ π z).obj M) gm
    (congrArg ((stalkModulePullbackFunctorIso iC (ptZ_K C π z)).inv.app M).hom htau1).trans (stalkModulePullbackFunctorIso_inv_app_unit iC (ptZ_K C π z) M U hx m)
  dsimp only [unitXΩ]; exact (extSc_unit_naturality_comp ((bcProj C).stalkMap z.1).hom ((trivialZeroStalkPullbackNatIso π z).inv.app M) ((stalkExtDecompFunctor C (ptZ_K C π z)).map e_pb) e_st e_Ω ((adj_triv.unit.app _).hom gm)).trans
    (congrArg (fun y => e_Ω.hom (((extAdj ((bcProj C).stalkMap z.1).hom).unit.app K₀).hom (e_st.hom (((stalkExtDecompFunctor C (ptZ_K C π z)).map e_pb).hom y)))) htau)
set_option backward.isDefEq.respectTransparency false in
/-- Canonical identification `(scalarTransXΩ ∘ stalkFunctorX₀) (pulledIdeal E₀ 𝒟₀) ≅ R_z`. -/
def isoG_XΩ :=
  let E₀ := TruncPoly.smallExtension (k := K) 0; let iC := toSh (trivIso π).hom; let E_2 := extSc ((bcProj C).stalkMap z.1).hom; let eG := (RingedSpaceModuleAdjunction.modulePullback iC).mapIso (pulledIdeal_trivialZero_iso_unit π) ≪≫ RingedSpaceModuleAdjunction.modulePullbackUnitIso iC
  (E_2.mapIso ((trivialZeroStalkPullbackNatIso π z).app (pulledIdeal E₀ (triv𝒟₀ π))).symm) ≪≫ E_2.mapIso ((stalkExtDecompFunctor C (ptZ_K C π z)).mapIso eG) ≪≫ E_2.mapIso (stalkUnitIso C.toScheme (ptZ_K C π z)) ≪≫ stalkExtPullbackIsoUnit C z.1
set_option backward.isDefEq.respectTransparency false in
lemma isoG_XΩ_t1 :
    let E₀ := TruncPoly.smallExtension (k := K) 0; let U₀ := (Opens.map (trivH₀ π ≫ trivJ₀ K D).hom.base).obj ⊤; let hx : ptX_K π z ∈ U₀ := Set.mem_univ _; let s_t1 := truncGlobalSection D 1 (truncVar K 1)
    (isoG_XΩ π z).hom.hom (unitXΩ π z _ ((modGerm (pulledIdeal E₀ (triv𝒟₀ π)) U₀ _ hx).hom (prescribedIdealSection (f := trivH₀ π) (t := trivJ₀ K D) (𝟙 (pulledIdeal E₀ (triv𝒟₀ π))) (op ⊤) s_t1 (trivJ₀_s_t1_eq_zero K D)))) = 1 := by
  intro E₀ U₀ hx s_t1; let iC := toSh (trivIso π).hom; let eG := (RingedSpaceModuleAdjunction.modulePullback iC).mapIso (pulledIdeal_trivialZero_iso_unit π) ≪≫ RingedSpaceModuleAdjunction.modulePullbackUnitIso iC; let sec := prescribedIdealSection (f := trivH₀ π) (t := trivJ₀ K D) (𝟙 (pulledIdeal E₀ (triv𝒟₀ π))) (op ⊤) s_t1 (trivJ₀_s_t1_eq_zero K D)
  have htr := trivialZero_unit_transport π z eG.hom (stalkUnitIso C.toScheme (ptZ_K C π z)).hom (stalkExtPullbackIsoUnit C z.1).hom U₀ hx sec; have hpb_nat := congrArg (fun φ => (φ.val.app (op U₀)).hom sec) ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).unit.naturality (pulledIdeal_trivialZero_iso_unit π).hom)
  have hpbU := congrArg (fun φ => (φ.val.app (op U₀)).hom (1 : Γ((triv𝒟₀ π).C_A.toScheme, U₀))) (RingedSpaceModuleAdjunction.unit_app_unit_comp_modulePushforward_map iC); dsimp only [isoG_XΩ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply]; refine htr.trans ?_
  let F_z := AlgebraicGeometry.SheafOfModules.stalkFunctor C.toScheme.ringCatSheaf (ptZ_K C π z); let f₁ := (RingedSpaceModuleAdjunction.modulePullback iC).map (pulledIdeal_trivialZero_iso_unit π).hom; let f₂ := (RingedSpaceModuleAdjunction.modulePullbackUnitIso iC).hom
  let outFn : F_z.obj (SheafOfModules.unit C.toScheme.ringCatSheaf) → (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 := fun t => (stalkExtPullbackIsoUnit C z.1).hom.hom (((extAdj ((bcProj C).stalkMap z.1).hom).unit.app _).hom ((stalkUnitIso C.toScheme (ptZ_K C π z)).hom.hom t))
  have s1 := congrArg (fun φ : F_z.obj ((RingedSpaceModuleAdjunction.modulePullback iC).obj (pulledIdeal E₀ (triv𝒟₀ π))) ⟶ F_z.obj (SheafOfModules.unit C.toScheme.ringCatSheaf) => outFn (φ.hom ((modGerm ((RingedSpaceModuleAdjunction.modulePullback iC).obj (pulledIdeal E₀ (triv𝒟₀ π))) ((trivIso π).hom ⁻¹ᵁ U₀) (ptZ_K C π z) hx).hom (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).unit.app (pulledIdeal E₀ (triv𝒟₀ π))).val.app (op U₀) sec)))) (F_z.map_comp f₁ f₂)
  have s2 := congrArg (fun y => outFn ((F_z.map f₂).hom y)) (stalkMap_germ C.toScheme.ringCatSheaf (ptZ_K C π z) f₁ ((trivIso π).hom ⁻¹ᵁ U₀) hx (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).unit.app (pulledIdeal E₀ (triv𝒟₀ π))).val.app (op U₀) sec)); have hpbt1 : ((pulledIdeal_trivialZero_iso_unit π).hom.val.app (op U₀)).hom sec = (1 : Γ((triv𝒟₀ π).C_A.toScheme, U₀)) := pulledIdeal_trivialZero_iso_unit_t1 π
  have s3 := congrArg (fun r => outFn ((F_z.map f₂).hom ((modGerm _ ((trivIso π).hom ⁻¹ᵁ U₀) (ptZ_K C π z) hx).hom r))) (hpb_nat.symm.trans (congrArg (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).unit.app (SheafOfModules.unit (structureSheafRing (triv𝒟₀ π).C_A.toScheme.toRingedSpace))).val.app (op U₀)).hom hpbt1))
  have s4 := congrArg outFn (stalkMap_germ C.toScheme.ringCatSheaf (ptZ_K C π z) f₂ ((trivIso π).hom ⁻¹ᵁ U₀) hx ((((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).unit.app (SheafOfModules.unit (structureSheafRing (triv𝒟₀ π).C_A.toScheme.toRingedSpace))).val.app (op U₀)).hom (1 : Γ((triv𝒟₀ π).C_A.toScheme, U₀)))); have s5 := congrArg (fun r => outFn ((modGerm (SheafOfModules.unit C.toScheme.ringCatSheaf) ((trivIso π).hom ⁻¹ᵁ U₀) (ptZ_K C π z) hx).hom r)) (hpbU.trans (map_one (iC.hom.c.app (op U₀)).hom))
  have s6 := congrArg (fun r => (stalkExtPullbackIsoUnit C z.1).hom.hom (((extAdj ((bcProj C).stalkMap z.1).hom).unit.app _).hom r)) ((stalkUnitIso_hom_germ C.toScheme (ptZ_K C π z) ((trivIso π).hom ⁻¹ᵁ U₀) hx 1).trans (map_one (C.toScheme.presheaf.germ ((trivIso π).hom ⁻¹ᵁ U₀) (ptZ_K C π z) hx).hom)); have s7 := (stalkExtPullbackIsoUnit_hom_unit C z.1 1).trans (map_one ((bcProj C).stalkMap z.1).hom); exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
set_option backward.isDefEq.respectTransparency false in
/-- Canonical identification `(scalarTransXΩ ∘ stalkFunctorX₀) (moduleOfDifferentials h₀) ≅ Ω[R_z / B_b]`. -/
def isoCot_XΩ :=
  let E_2 := extSc ((bcProj C).stalkMap z.1).hom; let e_cot_C : (stalkExtDecompFunctor C (ptZ_K C π z)).obj (curveCoverCotangentSheaf π) ≅ StalkCotMod π (ptZ_K C π z) := LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom (ptZ_K C π z))
  (E_2.mapIso ((trivialZeroStalkPullbackNatIso π z).app (moduleOfDifferentials (trivH₀ π))).symm) ≪≫ E_2.mapIso ((stalkExtDecompFunctor C (ptZ_K C π z)).mapIso (trivialZeroPullbackCotangentIso π)) ≪≫ E_2.mapIso e_cot_C ≪≫ stalkExtPullbackIsoCotangent π (algCl K) z.1
set_option backward.isDefEq.respectTransparency false in
lemma isoCot_XΩ_germ_d (U : (triv𝒟₀ π).C_A.toScheme.Opens) (hx : ptX_K π z ∈ U) (s : Γ((triv𝒟₀ π).C_A.toScheme, U)) :
    let _ := schemeStalkAlgebra (CurveCover.baseChange (AlgebraicClosure K) π).toHom z.1
    (isoCot_XΩ π z).hom.hom (unitXΩ π z _ ((modGerm (moduleOfDifferentials (trivH₀ π)) U (ptX_K π z) hx).hom ((universalDerivation (trivH₀ π)).d s))) = KaehlerDifferential.D _ ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1) (((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom (((triv𝒟₀ π).C_A.toScheme.presheaf.germ U (ptX_K π z) hx).hom s))) := by
  intro _; let iC := toSh (trivIso π).hom; have htr := trivialZero_unit_transport π z (trivialZeroPullbackCotangentIso π).hom (LinearEquiv.toModuleIso (moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom (ptZ_K C π z))).hom (stalkExtPullbackIsoCotangent π (algCl K) z.1).hom U hx ((universalDerivation (trivH₀ π)).d s)
  have hdiff := differentialMap_isDifferentialMap iC (trivH₀ π) (toSh π.toHom) (toSh (truncZeroSchemeIso D).hom) (congrArg LocallyRingedSpace.Hom.toShHom (congrArg Scheme.Hom.toLRSHom (trivialZeroSchemeIso_hom_cover π))) U s; dsimp only [isoCot_XΩ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply]; refine htr.trans ?_
  let outCot : StalkCotMod π (ptZ_K C π z) → StalkCotMod (CurveCover.baseChange (algCl K) π) z.1 := fun t => (stalkExtPullbackIsoCotangent π (algCl K) z.1).hom.hom (((extAdj ((bcProj C).stalkMap z.1).hom).unit.app _).hom t)
  have s1 := congrArg (fun v => outCot ((moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom (ptZ_K C π z)) v)) (stalkMap_germ C.toScheme.ringCatSheaf (ptZ_K C π z) (trivialZeroPullbackCotangentIso π).hom ((trivIso π).hom ⁻¹ᵁ U) hx (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).unit.app (moduleOfDifferentials (trivH₀ π))).val.app (op U) ((universalDerivation (trivH₀ π)).d s)))
  have hdiff' : (((trivialZeroPullbackCotangentIso π).hom.val.app (op ((trivIso π).hom ⁻¹ᵁ U))).hom (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).unit.app (moduleOfDifferentials (trivH₀ π))).val.app (op U) ((universalDerivation (trivH₀ π)).d s))) = (universalDerivation (toSh π.toHom)).d (((trivIso π).hom.app U).hom s) := hdiff
  have s2 := congrArg (fun v => outCot ((moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom (ptZ_K C π z)) ((modGerm (curveCoverCotangentSheaf π) ((trivIso π).hom ⁻¹ᵁ U) (ptZ_K C π z) hx).hom v))) hdiff'; have s3 := congrArg outCot (moduleOfDifferentials_stalkLinearEquiv_kaehler_germ π.toHom (ptZ_K C π z) ((trivIso π).hom ⁻¹ᵁ U) hx (((trivIso π).hom.app U).hom s))
  have s4 := stalkExtPullbackIsoCotangent_hom_D π (algCl K) z.1 ((C.toScheme.presheaf.germ ((trivIso π).hom ⁻¹ᵁ U) (ptZ_K C π z) hx).hom (((trivIso π).hom.app U).hom s)); have s5 := congrArg (fun r => KaehlerDifferential.D ((D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom z.1)) ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1) (((bcProj C).stalkMap z.1).hom r)) (Scheme.Hom.germ_stalkMap_apply (trivIso π).hom U (ptZ_K C π z) hx s).symm; exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
set_option backward.isDefEq.respectTransparency false in
/-- Descend a semilinear additive map out of a stalk module over `𝒪_{X,x_K}` to `(scalarTransXΩ π z).obj M`. -/
def descSelfXΩAux (M : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))) {N : ModuleCat.{u} ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)} (f : M →+ N)
    (hf : ∀ r m, f (r • m) = (((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z) r))) • f m) :
    (ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom).obj M ⟶ (ModuleCat.restrictScalars ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).obj ((ModuleCat.restrictScalars ((bcProj C).stalkMap z.1).hom).obj N) :=
  let M' := (ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom).obj M; let _ := M'.isModule
  ModuleCat.ofHom (X := M') (Y := (ModuleCat.restrictScalars ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).obj ((ModuleCat.restrictScalars ((bcProj C).stalkMap z.1).hom).obj N)) { toFun := f, map_add' := f.map_add, map_smul' := fun s m => by change f ((ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm s • m) = _; rw [hf, RingEquiv.apply_symm_apply]; rfl }
set_option backward.isDefEq.respectTransparency false in
def descSelfXΩ (M : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))) {N : ModuleCat.{u} ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)} (f : M →+ N)
    (hf : ∀ r m, f (r • m) = (((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z) r))) • f m) : (scalarTransXΩ π z).obj M ⟶ N :=
  let M' := (ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom).obj M; ((extAdj ((bcProj C).stalkMap z.1).hom).homEquiv _ N).symm (((extAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).homEquiv M' _).symm (descSelfXΩAux π z M f hf))
set_option backward.isDefEq.respectTransparency false in
lemma descTwoExt_unit {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] (g₁ : R₁ →+* R₂) (g₂ : R₂ →+* R₃) {M : ModuleCat.{u} R₁} {N : ModuleCat.{u} R₃} (φ₁ : M ⟶ (ModuleCat.restrictScalars g₁).obj ((ModuleCat.restrictScalars g₂).obj N)) (m : M) :
    (((extAdj g₂).homEquiv _ N).symm (((extAdj g₁).homEquiv M _).symm φ₁)).hom (((extAdj g₂).unit.app _).hom (((extAdj g₁).unit.app M).hom m)) = φ₁.hom m := by
  let adj₁ := extAdj g₁; let adj₂ := extAdj g₂; let φ₂ := (adj₁.homEquiv M _).symm φ₁; have h2 := congrArg (fun φ => φ.hom ((adj₁.unit.app M).hom m)) (adj₂.homEquiv_unit (f := (adj₂.homEquiv _ N).symm φ₂)); rw [Equiv.apply_symm_apply] at h2
  have h1 := congrArg (fun φ => φ.hom m) (adj₁.homEquiv_unit (f := φ₂)); dsimp only [φ₂] at h1; rw [Equiv.apply_symm_apply] at h1; exact h2.symm.trans h1.symm
set_option backward.isDefEq.respectTransparency false in
lemma descSelfXΩ_unit (M : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))) {N : ModuleCat.{u} ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)} (f : M →+ N) (hf) (m : M) : (descSelfXΩ π z M f hf).hom (unitXΩ π z M m) = f m :=
  descTwoExt_unit ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom ((bcProj C).stalkMap z.1).hom (descSelfXΩAux π z M f hf) m
set_option backward.isDefEq.respectTransparency false in
lemma unitXΩ_naturality {M N : SheafOfModules.{u} (tenRing (triv𝒟₀ π).C_A.toScheme.sheaf)} (φ : M ⟶ N) (m : (stalkFunctorX₀ π z).obj M) : ((scalarTransXΩ π z).map ((stalkFunctorX₀ π z).map φ)).hom (unitXΩ π z _ m) = unitXΩ π z _ (((stalkFunctorX₀ π z).map φ).hom m) := by
  let r_X := ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom; let M' := r_X.obj ((stalkFunctorX₀ π z).obj M); let N' := r_X.obj ((stalkFunctorX₀ π z).obj N); let φ' : M' ⟶ N' := r_X.map ((stalkFunctorX₀ π z).map φ)
  let adj₁ := extAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom; let adj₂ := extAdj ((bcProj C).stalkMap z.1).hom; dsimp only [unitXΩ, scalarTransXΩ, Functor.comp_map]
  exact (congrArg (fun ψ => ψ.hom ((adj₁.unit.app M').hom m)) (adj₂.unit.naturality ((extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).map φ'))).symm.trans (congrArg (adj₂.unit.app _).hom (congrArg (fun ψ => ψ.hom m) (adj₁.unit.naturality φ')).symm)
set_option backward.isDefEq.respectTransparency false in
lemma unitXΩ_smul_comm (M : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.sheaf (ptX_K π z))) (b : (triv𝒟₀ π).C_A.toScheme.presheaf.stalk (ptX_K π z)) (m : M) :
    unitXΩ π z M ((ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm b • m) = (((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom b)) • unitXΩ π z M m := by
  let M' := (ModuleCat.restrictScalars (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm.toRingHom).obj M; let _ := M'.isModule; let adj₁ := extAdj ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom; let adj₂ := extAdj ((bcProj C).stalkMap z.1).hom; dsimp only [unitXΩ]
  let m' : M' := m; change (adj₂.unit.app _).hom ((adj₁.unit.app M').hom (b • m')) = _; rw [(adj₁.unit.app M').hom.map_smul b m']; let u₁ : (extSc ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom).obj M' := (adj₁.unit.app M').hom m'; change (adj₂.unit.app _).hom ((((trivIso π).hom.stalkMap (ptZ_K C π z)).hom b) • u₁) = _; exact (adj₂.unit.app _).hom.map_smul _ u₁
section TrivialZeroPB
open RingedSpaceModuleAdjunction
lemma conjugateEquiv_eqToHom_mp {X Y : RingedSpace.{u, u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) :
    conjugateEquiv (modulePullbackPushforwardAdjunction f₂) (modulePullbackPushforwardAdjunction f₁) (eqToIso (congrArg modulePullback h)).hom = (eqToIso (congrArg modulePushforward h.symm)).hom := by subst h; simp [conjugateEquiv_id]
lemma conjugateEquiv_modulePullbackComp_inv {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (modulePullbackPushforwardAdjunction (f ≫ g)) ((modulePullbackPushforwardAdjunction g).comp (modulePullbackPushforwardAdjunction f)) (modulePullbackComp f g).inv = (modulePushforwardComp f g).inv := by
  apply (Iso.cancel_iso_hom_left (modulePushforwardComp f g) _ _).mp; rw [Iso.hom_inv_id, ← conjugateEquiv_modulePullbackComp_hom, conjugateEquiv_comp, Iso.inv_hom_id, conjugateEquiv_id]
lemma conjugateEquiv_modulePullbackId_hom (X : RingedSpace.{u, u}) :
    conjugateEquiv Adjunction.id (modulePullbackPushforwardAdjunction (𝟙 X)) (modulePullbackId X).hom = (modulePushforwardId X).inv :=
  SheafOfModules.conjugateEquiv_pullbackId_hom (structureSheafRing X)
lemma eqToIso_modulePushforward_app {X Y : RingedSpace.{u, u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (N : SheafOfModules.{u} (structureSheafRing X)) : (eqToIso (congrArg modulePushforward h)).hom.app N = eqToHom (by rw [h]) := by subst h; rfl
lemma ringedSpace_pb_triangle {X Y : RingedSpace.{u, u}} (iC : X ⟶ Y) (jC : Y ⟶ X) (hij : iC ≫ jC = 𝟙 X) (hji : jC ≫ iC = 𝟙 Y) (M : SheafOfModules.{u} (structureSheafRing Y)) :
    let pb := modulePullback iC; let pbInv := modulePullback jC
    let η₁ : pb ⋙ pbInv ≅ 𝟭 _ := (modulePullbackComp jC iC).symm ≪≫ eqToIso (congrArg modulePullback hji) ≪≫ modulePullbackId _
    let η₂ : pbInv ⋙ pb ≅ 𝟭 _ := (modulePullbackComp iC jC).symm ≪≫ eqToIso (congrArg modulePullback hij) ≪≫ modulePullbackId _
    pb.map (η₁.app M).inv ≫ η₂.hom.app (pb.obj M) = 𝟙 (pb.obj M) := by
  intro pb pbInv η₁ η₂; let adj_i := modulePullbackPushforwardAdjunction iC; let adj_j := modulePullbackPushforwardAdjunction jC
  have hc1 : conjugateEquiv .id (adj_i.comp adj_j) η₁.hom = (modulePushforwardId _).inv ≫ (eqToIso (congrArg modulePushforward hji.symm)).hom ≫ (modulePushforwardComp jC iC).inv := by dsimp only [η₁, Iso.trans_hom, Iso.symm_hom]; rw [← conjugateEquiv_comp _ (modulePullbackPushforwardAdjunction (jC ≫ iC)), ← conjugateEquiv_comp _ (modulePullbackPushforwardAdjunction (𝟙 _)), conjugateEquiv_modulePullbackComp_inv, conjugateEquiv_eqToHom_mp hji, conjugateEquiv_modulePullbackId_hom]; rfl
  have hc2 : conjugateEquiv .id (adj_j.comp adj_i) η₂.hom = (modulePushforwardId _).inv ≫ (eqToIso (congrArg modulePushforward hij.symm)).hom ≫ (modulePushforwardComp iC jC).inv := by dsimp only [η₂, Iso.trans_hom, Iso.symm_hom]; rw [← conjugateEquiv_comp _ (modulePullbackPushforwardAdjunction (iC ≫ jC)), ← conjugateEquiv_comp _ (modulePullbackPushforwardAdjunction (𝟙 _)), conjugateEquiv_modulePullbackComp_inv, conjugateEquiv_eqToHom_mp hij, conjugateEquiv_modulePullbackId_hom]; rfl
  have hnat : Functor.whiskerRight η₁.hom pb ≫ pb.leftUnitor.hom = (Functor.associator pb pbInv pb).hom ≫ Functor.whiskerLeft pb η₂.hom ≫ pb.rightUnitor.hom := by
    apply (conjugateEquiv adj_i ((adj_i.comp adj_j).comp adj_i)).injective; rw [← conjugateEquiv_comp _ (Adjunction.id.comp adj_i), conjugateEquiv_leftUnitor_hom, conjugateEquiv_whiskerRight, hc1, ← conjugateEquiv_comp _ (adj_i.comp (adj_j.comp adj_i)), ← conjugateEquiv_comp _ (adj_i.comp Adjunction.id), conjugateEquiv_rightUnitor_hom, conjugateEquiv_whiskerLeft, conjugateEquiv_associator_hom, hc2]
    refine NatTrans.ext (funext fun N => ?_)
    have hid : ∀ {A : RingedSpace.{u, u}} (M : SheafOfModules.{u} (structureSheafRing A)), (𝟭 _).obj M = (modulePushforward (𝟙 A)).obj M := fun _ => rfl; have hId : ∀ {A : RingedSpace.{u, u}} (M : SheafOfModules.{u} (structureSheafRing A)), (modulePushforwardId A).inv.app M = eqToHom (hid M) := fun _ => rfl
    have hcmp : ∀ {A B C : RingedSpace.{u, u}} (f : A ⟶ B) (g : B ⟶ C) (M : SheafOfModules.{u} (structureSheafRing A)), (modulePushforward (f ≫ g)).obj M = (modulePushforward f ⋙ modulePushforward g).obj M := fun _ _ _ => rfl; have hCmp : ∀ {A B C : RingedSpace.{u, u}} (f : A ⟶ B) (g : B ⟶ C) (M : SheafOfModules.{u} (structureSheafRing A)), (modulePushforwardComp f g).inv.app M = eqToHom (hcmp f g M) := fun _ _ _ => rfl
    have hEq : ∀ {A B : RingedSpace.{u, u}} {f₁ f₂ : A ⟶ B} (h : f₁ = f₂) (M : SheafOfModules.{u} (structureSheafRing A)), (eqToIso (congrArg modulePushforward h)).hom.app M = eqToHom (congrArg (fun F : _ ⥤ _ => F.obj M) (congrArg modulePushforward h)) := by intro A B f₁ f₂ h M; subst h; rfl
    simp only [NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_inv_app, Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id]; rw [hId, hId, hEq hji.symm, hEq hij.symm, hCmp, hCmp, eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_map]
  have hev : pb.map (η₁.hom.app M) = η₂.hom.app (pb.obj M) := by simpa using congrArg (fun τ : (pb ⋙ pbInv) ⋙ pb ⟶ pb => τ.app M) hnat
  rw [← hev, ← pb.map_comp, show (η₁.app M).inv ≫ η₁.hom.app M = 𝟙 M from η₁.inv_hom_id_app M]; exact pb.map_id M
omit [CharZero K] in
/-- Coherence triangle canceling `η₁` and `η₂` in `extOneToBaseΩ` on `pb.obj M`. -/
lemma trivialZero_pb_triangle (M : SheafOfModules.{u} (structureSheafRing (triv𝒟₀ π).C_A.toScheme.toRingedSpace)) :
    let iC := toSh (trivIso π).hom; let jC := toSh (trivIso π).inv; let hij : iC ≫ jC = 𝟙 _ := congrArg (fun φ : C.toScheme ⟶ C.toScheme => toSh φ) (Iso.hom_inv_id (trivIso π))
    let hji : jC ≫ iC = 𝟙 _ := congrArg (fun φ : _ ⟶ _ => toSh φ) (Iso.inv_hom_id (trivIso π)); let pb := modulePullback iC; let pbInv := modulePullback jC
    let η₁ : pb ⋙ pbInv ≅ 𝟭 _ := (modulePullbackComp jC iC).symm ≪≫ eqToIso (congrArg modulePullback hji) ≪≫ modulePullbackId _; let η₂ : pbInv ⋙ pb ≅ 𝟭 _ := (modulePullbackComp iC jC).symm ≪≫ eqToIso (congrArg modulePullback hij) ≪≫ modulePullbackId _
    pb.map (η₁.app M).inv ≫ η₂.hom.app (pb.obj M) = 𝟙 (pb.obj M) := by intro iC jC hij hji pb pbInv η₁ η₂; exact ringedSpace_pb_triangle iC jC hij hji M
lemma extEquivOfPullbackEquiv_fwd_cancel {𝒜 ℬ : Type*} [Category.{u} 𝒜] [Category.{u} ℬ] [Abelian 𝒜] [Abelian ℬ] [HasExt.{u} 𝒜] [HasExt.{u} ℬ]
    (pb : 𝒜 ⥤ ℬ) (pbInv : ℬ ⥤ 𝒜) [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb] [pbInv.Additive] [PreservesFiniteLimits pbInv] [PreservesFiniteColimits pbInv]
    (η₁ : pb ⋙ pbInv ≅ 𝟭 𝒜) (η₂ : pbInv ⋙ pb ≅ 𝟭 ℬ) (htri : ∀ M : 𝒜, pb.map (η₁.app M).inv ≫ η₂.hom.app (pb.obj M) = 𝟙 (pb.obj M))
    {Ω₀ G₀ : 𝒜} {Ω₁ G₁ : ℬ} (eΩ : pb.obj Ω₀ ≅ Ω₁) (eG : pb.obj G₀ ≅ G₁) (ξ : Abelian.Ext.{u} Ω₁ G₁ 1) :
    ((Abelian.Ext.mk₀ eΩ.inv).comp (Abelian.Ext.mapExactFunctor pb (extEquivOfPullbackEquiv pb pbInv η₁ η₂ eΩ eG ξ)) (zero_add 1)).comp (Abelian.Ext.mk₀ eG.hom) (add_zero 1) = ξ := by
  let _ : (pb ⋙ pbInv).Additive := inferInstance; let _ := Limits.comp_preservesFiniteLimits pb pbInv; let _ := Limits.comp_preservesFiniteColimits pb pbInv; let _ : (pbInv ⋙ pb).Additive := inferInstance; let _ := Limits.comp_preservesFiniteLimits pbInv pb; let _ := Limits.comp_preservesFiniteColimits pbInv pb
  let eΩ' : pbInv.obj Ω₁ ≅ Ω₀ := pbInv.mapIso eΩ.symm ≪≫ η₁.app Ω₀; let eG' : pbInv.obj G₁ ≅ G₀ := pbInv.mapIso eG.symm ≪≫ η₁.app G₀; let eΩ₂ : pb.obj Ω₀ ≅ Ω₁ := (pb.mapIso eΩ').symm ≪≫ η₂.app Ω₁; let eG₂ : pb.obj G₀ ≅ G₁ := (pb.mapIso eG').symm ≪≫ η₂.app G₁
  have heΩ : eΩ₂.inv = eΩ.inv := congrArg Iso.inv (Iso.ext (by dsimp only [eΩ₂, eΩ', Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv]; rw [pb.map_comp, Category.assoc, ← Functor.comp_map pbInv pb, Iso.app_hom, η₂.hom.naturality, ← Category.assoc, htri, Category.id_comp]; rfl))
  have heG : eG₂.hom = eG.hom := by dsimp only [eG₂, eG', Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv]; rw [pb.map_comp, Category.assoc, ← Functor.comp_map pbInv pb, Iso.app_hom, η₂.hom.naturality, ← Category.assoc, htri, Category.id_comp]; rfl
  rw [← heΩ, ← heG]; have hnat2 := Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp ξ η₂.hom; dsimp only [extEquivOfPullbackEquiv]; change ((Abelian.Ext.mk₀ eΩ₂.inv).comp (Abelian.Ext.mapExactFunctor pb (((Abelian.Ext.mk₀ eΩ'.inv).comp (Abelian.Ext.mapExactFunctor pbInv ξ) (zero_add 1)).comp (Abelian.Ext.mk₀ eG'.hom) (add_zero 1))) (zero_add 1)).comp (Abelian.Ext.mk₀ eG₂.hom) (add_zero 1) = ξ
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀, ← Abelian.Ext.comp_mapExactFunctor ξ pbInv pb, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero, ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), Abelian.Ext.mk₀_comp_mk₀]
  have hL : eΩ₂.inv ≫ pb.map eΩ'.inv = (η₂.app Ω₁).inv := by dsimp only [eΩ₂, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom]; rw [Category.assoc, ← pb.map_comp, eΩ'.hom_inv_id, pb.map_id, Category.comp_id]
  have hR : pb.map eG'.hom ≫ eG₂.hom = η₂.hom.app G₁ := by dsimp only [eG₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]; rw [← Category.assoc, ← pb.map_comp, eG'.hom_inv_id, pb.map_id, Category.id_comp]; rfl
  rw [hL, hR, hnat2, ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), Abelian.Ext.mk₀_comp_mk₀, show (η₂.app Ω₁).inv ≫ η₂.hom.app Ω₁ = 𝟙 _ from η₂.inv_hom_id_app Ω₁]; exact (Abelian.Ext.mk₀_id_comp _).trans (Abelian.Ext.id_mapExactFunctor ξ)
omit [CharZero K] in
set_option backward.isDefEq.respectTransparency false in
lemma extOneToBaseΩ_pb_cancel (ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    let E₀ := TruncPoly.smallExtension (k := K) 0; let iC := toSh (trivIso π).hom; let pb := modulePullback iC; let _ : AlgebraicGeometry.IsFlat iC := fun x => Flat.stalkMap (trivIso π).hom x
    let _ := modulePullback_additive iC; let _ := preservesFiniteLimits_modulePullback_of_isFlat iC ‹_›; let _ := @PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _ _ _ _ _ (modulePullbackPushforwardAdjunction iC).leftAdjoint_preservesColimits
    let eG : pb.obj (pulledIdeal E₀ (triv𝒟₀ π)) ≅ SheafOfModules.unit C.toScheme.ringCatSheaf := pb.mapIso (pulledIdeal_trivialZero_iso_unit π) ≪≫ modulePullbackUnitIso iC
    ((Abelian.Ext.mk₀ (trivialZeroPullbackCotangentIso π).inv).comp (Abelian.Ext.mapExactFunctor pb (extOneToBaseΩ π ξ₀)) (zero_add 1)).comp (Abelian.Ext.mk₀ eG.hom) (add_zero 1) = ξ₀ := by
  intro E₀ iC pb _ _ _ _ eG; let jC := toSh (trivIso π).inv; let hij : iC ≫ jC = 𝟙 _ := congrArg (fun φ : C.toScheme ⟶ C.toScheme => toSh φ) (Iso.hom_inv_id (trivIso π)); let hji : jC ≫ iC = 𝟙 _ := congrArg (fun φ : _ ⟶ _ => toSh φ) (Iso.inv_hom_id (trivIso π))
  let _ : AlgebraicGeometry.IsFlat jC := fun x => Flat.stalkMap (trivIso π).inv x; let pbInv := modulePullback jC; let _ := modulePullback_additive jC; let _ := preservesFiniteLimits_modulePullback_of_isFlat jC ‹_›; let _ := @PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _ _ _ _ _ (modulePullbackPushforwardAdjunction jC).leftAdjoint_preservesColimits
  dsimp only [extOneToBaseΩ]; exact extEquivOfPullbackEquiv_fwd_cancel pb pbInv ((modulePullbackComp jC iC).symm ≪≫ eqToIso (congrArg modulePullback hji) ≪≫ modulePullbackId _) ((modulePullbackComp iC jC).symm ≪≫ eqToIso (congrArg modulePullback hij) ≪≫ modulePullbackId _) (trivialZero_pb_triangle π) (trivialZeroPullbackCotangentIso π) eG ξ₀
end TrivialZeroPB
end
end FirstOrderStalkSetupBase
end SimplyBranched.Deformation
