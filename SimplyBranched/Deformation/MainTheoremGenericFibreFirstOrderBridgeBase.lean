/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.ExtBaseChange
public import SimplyBranched.Deformation.GoodLocusBridge
public import SimplyBranched.Deformation.GoodLocusConormal
public import SimplyBranched.Deformation.MainTheoremGenericFibreCharts
public import SimplyBranched.Deformation.MainTheoremGenericFibreCluster
public import SimplyBranched.Deformation.MainTheoremGenericFibreLocal
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.MvPolynomial.Derivation
public import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeHom
public import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree
public import StacksFrontier.Algebra.Homology.DoubleMappingCone
public import StacksFrontier.Algebra.Homology.DoubleMappingConeNaturality
public import StacksFrontier.CategoryTheory.Sites.Modules.CorepresentingConormalSequence
public import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.NaiveCotangentSquare
public import StacksFrontier.CategoryTheory.Sites.Modules.NaiveCotangentTowerConeMap
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonCanonical
public import StacksFrontier.Cotangent.SheavesOfRings.RingedSpaceCanonicalNaiveComparison
public import StacksFrontier.Cotangent.SheavesOfRings.RingedSpaceHomologyZeroUnique
public import StacksFrontier.Deformation.RingedSpaceThickening.ExtensionBaseRestriction
public import StacksFrontier.Deformation.RingedSpaceThickening.ExtensionClassIdealMap
public import StacksFrontier.Deformation.RingedSpaceThickening.NaiveCotangentLiftingObstruction
public import StacksFrontier.Deformation.RingedSpaceThickening.NaiveCotangentTriangleObstruction
public import StacksFrontier.Deformation.RingedSpaceThickening.NaiveCotangentTwoTermOfDouble
public import StacksFrontier.Deformation.RingedSpaceThickening.PulledIdealNaiveClass
public import StacksFrontier.Deformation.RingedSpaceThickening.SolutionAlgebraExtensionBridge
public import StacksFrontier.Deformation.RingedSpaceThickening.SolutionClasses
public import StacksFrontier.RingTheory.NaiveCotangent.ExtCokernelLinear
public import StacksFrontier.RingTheory.NaiveCotangent.ExtensionQuasiIso
public import StacksFrontier.Topology.Sheaves.Modules.ConormalSequenceStalkTargetAction
public import StacksFrontier.Topology.Sheaves.Modules.NaiveCotangentExactSequence
public import StacksFrontier.Topology.Sheaves.Modules.NaiveCotangentPresentationQuasiIso
public import StacksFrontier.Topology.Sheaves.Modules.NaiveCotangentStalkLinear
public import StacksFrontier.Topology.Sheaves.RingedSpace.ModulePullbackStalk
public import StacksFrontier.Topology.Sheaves.RingedSpace.StalkModulePullback

/-!
# Derived comparison and base restriction bridge (Part 1)

Defines shared abbreviations and Sections 1–2 of the first-order bridge:
`liftFromCompat₁`, `differenceClass_liftFromCompat₁`, `pulledIdeal_trivialZero_iso_unit_t1`,
`canonicalConormalX3ToDifferentials`, `nlToSingleZero`, `presentationBaseMap`,
`restrictBaseExtClass_eq_comp_relativeNaive`, `canonicalCotangentComplexIso_eq_canonicalNaive_nlToSingleZero`,
`extOneToBaseΩ`, `differenceClass_liftFromCompat₁_derived`, and `firstOrderDiff_restrictBase_eq`.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SimplyBranched.Deformation SimplyBranched.CurveCover
open scoped TensorProduct SimplexCategory
universe u
namespace SimplyBranched.Deformation
attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] CategoryTheory.sheafCompose
open DerivedCategory (Q singleFunctor homologyFunctor homologyFunctorFactors Q_map_eq_of_homotopy isIso_Q_map_iff_quasiIso
  singleFunctorCompHomologyFunctorIso singleFunctorsPostcompQIso eq_of_isLE_of_isGE_of_homologyFunctor_map_eq
  isZero_of_isLE isZero_of_isGE homologyFunctorFactors_hom_naturality descShortComplex_triangleOfSESδ_assoc)
open HomologicalComplex (double doubleXIso₀ doubleXIso₁ mkHomFromDouble mkHomFromDouble_f₀ mkHomFromDouble_f₁
  isZero_double_X from_double_hom_ext double_d double_d_eq_zero₀ double_d_eq_zero₁ singleObjXSelf
  singleObjHomologySelfIso singleObjOpcyclesSelfIso homologyι_singleObjOpcyclesSelfIso_inv
  pOpcycles_singleObjOpcyclesSelfIso_inv homologyMap comp_f doubleMap doubleMap_f₀ doubleMap_f₁
  homologyι_naturality p_opcyclesMap_assoc homologyFunctorSingleIso_hom_app)
open CochainComplex (mappingCone doubleProjQ doubleProjQ_naturality doubleToMappingCone)
open Algebra.Extension (Cotangent CotangentSpace)
open RingedSpaceModuleAdjunction (modulePullbackPushforwardAdjunction modulePullback modulePushforward modulePullbackUnitToUnit
  structureSheafModuleHom modulePushforwardCompSymm modulePushforwardComp modulePullbackCompUniq modulePullbackComp
  homEquiv_modulePullbackUnitToUnit unit_app_unit_comp_modulePushforward_map modulePullbackUnitIso
  modulePushforwardComp_hom_app modulePushforwardComp_inv_app structureSheafModuleHom_comp
  conjugateEquiv_modulePullbackComp_hom modulePullbackId modulePushforwardId modulePushforwardId_inv_app
  modulePullback_additive preservesFiniteLimits_modulePullback_of_isFlat)
open AlgebraicGeometry.RingedSpaceThickening (prescribedIdealSection prescribedIdealMap homEquiv_leftAdjointUniq_inv_app_comp
  baseIdealSection idealSheafι_baseIdealSection relativeNaiveCotangentObj relativeNaiveCotangentObjMap
  restrictBaseExtClass restrictBaseExtClassHom_apply naiveCotangentCompComplexMap naiveCotangentComplex_comp_eq
  baseInverseImageRingMap baseInverseImageRingMap_comp structureRingMap inverseImageBaseRing generatorsPresentation
  exists_ideal_bijective_extClass_eq NaiveCotangentTwoTerm AlgebraSquareZeroExtension)
open AlgebraicGeometry.RingedSpaceThickening.NaiveCotangentTwoTerm (ofDoubleNegOne conormalExtClass)
open AlgebraicGeometry.RingedSpaceThickening.PresentedSquareZeroExtension (presentationComplex freeAlgebraBaseMap
  freeAlgebraBaseMap_comp_generatorsPresentation relativeObj shiftedSingleObj naiveCotangentIso twoTerm
  presentedExtClass idealRestriction_restrictBase_app extClass)
open AlgebraicGeometry.SheafOfModules (stalkMap_germ idealSheaf quasiIso_iff_forall_stalk_quasiIso stalkFunctor_additive)
open Stacks.SheafOfModules (canonicalConormalSequence presentationConormalSequence naiveCotangentComplexComparison
  presentationNaiveCotangentComplexMap spaceRelativeNaiveCotangentComplexMap relativeNaiveCotangentComplexMap
  naiveCotangentComplexMapOfSquare_f_negOne naiveCotangentComplexMapOfSquare_f_zero naiveCotangentConormalMapOfSquare
  naiveCotangentTensorMapOfSquare presentationConormalMap presentationTensorMap presentationNaiveCotangentComplex
  freeAlgebraMap freeAlgebraMapOfSquare canonicalFreeAlgebraMapOfSquare underlyingPresheafMap
  presentationNaiveCotangentComplexMap_f_negOne presentationNaiveCotangentComplexMap_f_zero
  freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare freeAlgebraSheafVariable_comp_freeAlgebraMapOfSquare
  freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap freeAlgebraMap_comp_presentation
  freeAlgebraSheafVariable_comp_freeAlgebraMap presentation naiveCotangentStalkCotangentLinearEquiv
  naiveCotangentStalkCotangentSpaceLinearEquiv naiveCotangentStalkDifferential
  naiveCotangentStalk_eq_naiveCotangentComplexStalk_linear stalkExtensionHomBack
  stalkMap_presentation_freeAlgebraStalkBackHom freeAlgebraStalkBackHom presentationStalkSection
  presentationStalkVariable quasiIso_naiveCotangentComplexComparison)
open Stacks.Sites.Conormal (quotientDifferential exists_iso_moduleOfDifferentialsOfSite conormalSheafMapOfSquare
  tensorSheafMapOfSquare conormalSequence_f_naturality_square conormalSheafMapOfSquare_conormalClass
  tensorSheafMapOfSquare_tensorDifferential conormalSheafMapOfFac_conormalClass
  tensorSheafMapOfFac_tensorDifferential conormalClass tensorDifferential conormalSequence_g_differential
  conormal_hom_ext tensorSheaf_hom_ext conormalDesc_toAssociatedModule tensorSheafMapOfFac conormalSheafMapOfFac
  conormalSheafStalkLinearEquiv cotangentSpaceStalkLinearEquiv conormalSequenceStalkMapF
  conormalSequenceStalkMapF_eq_cotangentComplex' conormalSheafMapOfFacStalk_eq_cotangentMap
  tensorSheafMapOfFacStalk_eq_cotangentSpaceMap conormalSheafStalk_ringCat_smul_eq
  tensorDifferentialsSheafStalk_ringCat_smul_eq stalkExtension stalkExtensionHom stalkAlgebraBase kernelIdeal
  stalkKernelIdeal conormalSheaf tensorDifferentialsSheaf conormalDesc_conormalClass
  conormalSheafStalkLinearEquiv_germ_conormalClass cotangentSpaceStalkLinearEquiv_germ_tmul_d stalkMap_surjective)
open Stacks.Sites.FreeAlgebra (freeAlgebraSheaf underlyingPresheaf freeAlgebraSheafCoefficientMap canonicalPresentation
  canonicalPresentation_comp_coefficientMap freeAlgebraSheaf_hom_ext freeAlgebraSheafVariable
  freeAlgebraSheafCoefficientMap_comp_desc)
open Stacks.Sheaves.RingedSpaceDifferentials (inverseImageSheaf inverseImageStructureMap moduleOfDifferentials
  universalDerivation differentialMap_isDifferentialMap)
open Stacks.Sheaves.RingedSpaceCotangent (moduleOfDifferentials_corepresentableBy canonicalNaiveComparison
  cotangentComplex_homologyZeroIso cotangentComplex_homologyZeroIso_hom_unique)
open SemilinearStalk (commStalkRingEquiv)
open Stacks.RelativeDifferentialStalk (algebraStalk)
open Stacks.RingedSpace (stalkRingMap stalkModulePullbackFunctorIso stalkBaseChange)
open SimplyBranched (stalkModulePullbackFunctorIso_inv_app_unit)
open CategoryTheory.Sheaf (derivation_ext_of_aug homologyZeroProj postcomp_homologyZeroDerivation_aug naiveComparisonZero
  naiveTensorIso homologyZeroIsoOpcycles cotangentComplex_degreeIso naiveComparison naiveComparison_f_zero
  naiveCotangentComplexIsoCanonical cotangentSimplicialModule derivationEquiv_naiveComparisonZero
  resolutionBase resolutionAugmentation resolutionZeroIsoFreeAlgebra
  resolutionZeroIsoFreeAlgebra_hom_comp_canonicalPresentation resolutionBase_comp_resolutionZeroIsoFreeAlgebra_hom
  augSections)
open TopCat.Presheaf (exists_germ_eq germ_res_apply stalkCongr_hom germ_stalkSpecializes germ_stalkSpecializes_apply
  stalkPushforward_germ stalkFunctor_map_germ_apply germ_eq germ_ext)
abbrev siteTop (X : TopCat.{u}) := Opens.grothendieckTopology X
abbrev toSh {X Y : Scheme.{u}} (f : X ⟶ Y) : X.toRingedSpace ⟶ Y.toRingedSpace := f.toLRSHom.toShHom
abbrev upC := ComplexShape.up ℤ
abbrev upRel : upC.Rel (-1) 0 := ComplexShape.upIntRelNegOneZero
abbrev extSc {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) := ModuleCat.extendScalars.{u, u, u} φ
abbrev resSc {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) := ModuleCat.restrictScalars φ
abbrev extAdj {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ
abbrev algCl (K : Type u) [Field K] := AlgebraicClosure K
abbrev bcProj {K : Type u} [Field K] (X : SmoothCurve K) := baseChangeProj X (algCl K)
abbrev trivIso {K : Type u} [Field K] {C D : SmoothCurve K} (π : CurveCover K C D) := trivialZeroSchemeIso π
abbrev tenRing {X : TopCat.{u}} (B : Sheaf (siteTop X) CommRingCat.{u}) := Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B
abbrev stalkF {X : TopCat.{u}} (B : Sheaf (siteTop X) CommRingCat.{u}) (x : X) := AlgebraicGeometry.SheafOfModules.stalkFunctor (tenRing B) x
abbrev modGerm {X : TopCat.{u}} {R : Sheaf (siteTop X) RingCat.{u}} (M : SheafOfModules.{u} R) (U : Opens X) (x : X) (hx : x ∈ U) :=
  TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.val.presheaf U x hx
abbrev stalkMod {X : TopCat.{u}} {R : Sheaf (siteTop X) RingCat.{u}} (M : SheafOfModules.{u} R) (x : X) :=
  ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.val.presheaf x)
abbrev stalkR {X : TopCat.{u}} (B : Sheaf (siteTop X) CommRingCat.{u}) (x : X) := ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (tenRing B).obj x)
abbrev triv𝒟₀ {K : Type u} [Field K] {C D : SmoothCurve K} (π : CurveCover K C D) :=
  (DeformationOver.trivial π (TruncPoly.aug 1)).baseChange (TruncPoly.proj (Nat.zero_le 1)) (TruncPoly.comp_aug (Nat.zero_le 1))
abbrev trivH₀ {K : Type u} [Field K] {C D : SmoothCurve K} (π : CurveCover K C D) := toSh (triv𝒟₀ π).cover.toHom
abbrev trivJ₀ (K : Type u) [Field K] (D : SmoothCurve K) := toSh (baseThickening (TruncPoly.smallExtension (k := K) 0) D)
abbrev presFree {X : TopCat.{u}} (R : Sheaf (siteTop X) CommRingCat.{u}) (E : X.Presheaf (Type u)) := freeAlgebraSheaf (siteTop X) R E
abbrev presCoeff {X : TopCat.{u}} (R : Sheaf (siteTop X) CommRingCat.{u}) (E : X.Presheaf (Type u)) := freeAlgebraSheafCoefficientMap (siteTop X) R E
abbrev presMap {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B) :=
  presentation (siteTop X) R B a E α
abbrev presSeq {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (E : X.Presheaf (Type u))
    (α : E ⟶ underlyingPresheaf (siteTop X) B) [Presheaf.IsLocallySurjective (siteTop X) (presMap R B a E α).hom] :=
  presentationConormalSequence.{u, u, u, u} (siteTop X) R B a E α

set_option backward.isDefEq.respectTransparency false in
/-- Helper: isomorphic lifts of a deformation have the same `differenceClass` relative to any third lift. -/
theorem differenceClass_of_isomorphic_lifts {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} {A' A : Type u} [CommRing A'] [CommRing A]
    [Algebra k A'] [Algebra k A] [IsLocalRing A'] [IsLocalRing A] [IsArtinianRing A'] [IsArtinianRing A]
    (E : SmallExtension k A' A) (𝒟 : DeformationOver π E.aug)
    (L₁ L₂ L₀ : LiftOfDeformation π E 𝒟) (hiso : LiftOfDeformation.Isomorphic L₁ L₂) :
    AlgebraicGeometry.RingedSpaceThickening.differenceClass L₁.toSolution L₀.toSolution =
      AlgebraicGeometry.RingedSpaceThickening.differenceClass L₂.toSolution L₀.toSolution := by
  have hs := (prop_2_2_liftIsomorphic_iff_solutionIsomorphic E 𝒟 L₁ L₂).mp hiso
  rw [← AlgebraicGeometry.RingedSpaceThickening.differenceClass_add L₁.toSolution L₂.toSolution L₀.toSolution,
    (AlgebraicGeometry.RingedSpaceThickening.differenceClass_eq_zero_iff L₁.toSolution L₂.toSolution).mpr hs, zero_add]

/-! ### Section 1: Compat₁ lift and difference class -/
section CompatLift
variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}

set_option backward.isDefEq.respectTransparency false in
/-- A `LiftOfDeformation` with `𝒟' = 𝒟_1` constructed from `hcompat1`. -/
def liftFromCompat₁ (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀)) :
    LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π) :=
  let E₀ := TruncPoly.smallExtension (k := K) 0; let L_ext := firstOrderLiftOfExtClass π ξ₀; let 𝒟_1 := 𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)
  let e := Classical.choose hcompat1.exists_iso; let he := Classical.choose_spec hcompat1.exists_iso
  let e₀ := Classical.choose he.2; let he₀ := Classical.choose_spec he.2; let e_L₀ := Classical.choose L_ext.red_compat
  have he1 : e.hom ≫ L_ext.𝒟'.cover.toHom = 𝒟_1.cover.toHom := he.1
  have he_str : e.hom ≫ L_ext.𝒟'.C_A.str = 𝒟_1.C_A.str := by rw [← L_ext.𝒟'.cover.over, ← Category.assoc, he1]; exact 𝒟_1.cover.over
  { 𝒟' := 𝒟_1, i := L_ext.i ≫ e.inv, i_cover := by rw [Category.assoc, (Iso.inv_comp_eq e).mpr he1.symm, L_ext.i_cover]
    isPullback_str := IsPullback.of_iso L_ext.isPullback_str (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans ((Iso.eq_inv_comp e).mpr he_str)) ((Category.comp_id _).trans (Category.id_comp _).symm)
    red_compat := ⟨e_L₀ ≪≫ e₀.symm, by
      have he0_1 : e₀.hom ≫ pullback.snd (reductionPoint E₀.aug') L_ext.𝒟'.C_A.str = pullback.snd (reductionPoint E₀.aug') 𝒟_1.C_A.str ≫ e.hom := he₀.1
      have hsnd0 : e₀.inv ≫ pullback.snd (reductionPoint E₀.aug') 𝒟_1.C_A.str = pullback.snd (reductionPoint E₀.aug') L_ext.𝒟'.C_A.str ≫ e.inv := by
        rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← he0_1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      dsimp only [Iso.trans_hom, Iso.symm_hom]; rw [Category.assoc, hsnd0, ← Category.assoc]; exact (congrArg (· ≫ e.inv) (Classical.choose_spec L_ext.red_compat).1).trans (Category.assoc _ _ _),
      by
      have he0_2 : e₀.hom ≫ L_ext.𝒟'.redIso.hom = 𝒟_1.redIso.hom := he₀.2
      dsimp only [Iso.trans_hom, Iso.symm_hom]; rw [Category.assoc, (Iso.inv_comp_eq e₀).mpr he0_2.symm]; exact (Classical.choose_spec L_ext.red_compat).2⟩ }

set_option backward.isDefEq.respectTransparency false in
/-- Helper: `liftFromCompat₁` is isomorphic as a lift to `firstOrderLiftOfExtClass π ξ₀`. -/
theorem liftFromCompat₁_isomorphic (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀)) :
    LiftOfDeformation.Isomorphic (liftFromCompat₁ π 𝒟_inf hcompat1) (firstOrderLiftOfExtClass π ξ₀) := by
  refine ⟨⟨Classical.choose hcompat1.exists_iso, (Classical.choose_spec hcompat1.exists_iso).1, ?_⟩⟩; dsimp only [liftFromCompat₁]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
lemma differenceClass_liftFromCompat₁ (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀)) :
    let E₀ := TruncPoly.smallExtension (k := K) 0; let 𝒟₀ := triv𝒟₀ π; let L₀ := zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))
    Stacks.Sheaves.RingedSpaceCotangent.naiveExtCotangentAddEquiv (trivH₀ π) (pulledIdeal E₀ 𝒟₀) le_rfl (AlgebraicGeometry.RingedSpaceThickening.differenceClass (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution L₀.toSolution) = extOneToCotangentExt π ξ₀ := by
  intro E₀ 𝒟₀ L₀
  have hd := differenceClass_of_isomorphic_lifts E₀ 𝒟₀ (liftFromCompat₁ π 𝒟_inf hcompat1) (firstOrderLiftOfExtClass π ξ₀) L₀ (liftFromCompat₁_isomorphic π 𝒟_inf hcompat1)
  exact (congrArg (Stacks.Sheaves.RingedSpaceCotangent.naiveExtCotangentAddEquiv (trivH₀ π) (pulledIdeal E₀ 𝒟₀) le_rfl) hd).trans (firstOrderLiftOfExtClass_differenceClass π ξ₀)

section RingedSpaceIdealHelpers
set_option backward.isDefEq.respectTransparency false in
/-- Generic evaluation of `prescribedIdealSection` through an isomorphism `f^* t^* ℐ ≅ 𝒪_X` factoring
through `ψ : ℐ ⟶ t_* 𝒪_Y` over abstract ringed spaces. -/
theorem prescribedIdealSection_comp_unit_eq {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (t : Y ⟶ Z)
    (ψ : idealSheaf t ⟶ (modulePushforward t).obj (SheafOfModules.unit (structureSheafRing Y)))
    (e : (modulePullback f).obj ((modulePullback t).obj (idealSheaf t)) ≅ SheafOfModules.unit (structureSheafRing X))
    (he : e.hom = (modulePullback f).map ((modulePullback t).map ψ ≫ (modulePullbackPushforwardAdjunction t).counit.app (SheafOfModules.unit (structureSheafRing Y))) ≫
      modulePullbackUnitToUnit f) (s : Z.sheaf.obj.obj (op ⊤)) (hs : (t.hom.c.app (op ⊤)).hom s = 0) :
    (e.hom.val.app (op ((Opens.map (f ≫ t).hom.base).obj ⊤)))
        (prescribedIdealSection (f := f) (t := t) (𝟙 ((modulePullback f).obj ((modulePullback t).obj (idealSheaf t)))) (op ⊤) s hs) =
      (((modulePushforward t).map (structureSheafModuleHom f)).val.app (op ⊤)) ((ψ.val.app (op ⊤)) (baseIdealSection t (op ⊤) s hs)) := by
  let unitY := SheafOfModules.unit (structureSheafRing Y); let unitX := SheafOfModules.unit (structureSheafRing X)
  let adjt := modulePullbackPushforwardAdjunction t; let adjf := modulePullbackPushforwardAdjunction f; let adjft := modulePullbackPushforwardAdjunction (f ≫ t)
  let epf := modulePushforwardCompSymm f t; let tail := (modulePullback f).map (adjt.counit.app unitY) ≫ modulePullbackUnitToUnit f
  have htail_adj : adjft.homEquiv ((modulePushforward t).obj unitY) unitX ((modulePullbackCompUniq f t).hom.app ((modulePushforward t).obj unitY) ≫ tail) =
      (modulePushforward t).map (structureSheafModuleHom f) ≫ epf.inv.app unitX := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]; dsimp only [modulePullbackCompUniq]
    rw [Adjunction.unit_leftAdjointUniq_hom_app adjft ((adjt.comp adjf).ofNatIsoRight epf.symm),
      ← Adjunction.homEquiv_unit ((adjt.comp adjf).ofNatIsoRight epf.symm), Adjunction.homEquiv_ofNatIsoRight_apply, Iso.symm_hom, Adjunction.comp_homEquiv]
    change (adjt.homEquiv _ _ (adjf.homEquiv _ _ ((modulePullback f).map (adjt.counit.app unitY) ≫ modulePullbackUnitToUnit f))) ≫ epf.inv.app unitX = _
    rw [adjf.homEquiv_naturality_left]
    dsimp only [Functor.id_obj]
    rw [homEquiv_modulePullbackUnitToUnit, adjt.homEquiv_naturality_right]
    have hc : adjt.homEquiv ((modulePushforward t).obj unitY) unitY (adjt.counit.app unitY) = 𝟙 _ := by
      rw [Adjunction.homEquiv_unit]; exact adjt.right_triangle_components unitY
    rw [hc, Category.id_comp]
  have h_presc : prescribedIdealMap (f := f) (t := t) (𝟙 ((modulePullback f).obj ((modulePullback t).obj (idealSheaf t)))) ≫
      (modulePushforward (f ≫ t)).map e.hom = ψ ≫ (modulePushforward t).map (structureSheafModuleHom f) ≫ epf.inv.app unitX := by
    dsimp only [prescribedIdealMap, Functor.comp_obj]
    have hnat : (modulePullbackCompUniq f t).hom.app (idealSheaf t) ≫ (modulePullback f).map ((modulePullback t).map ψ) =
        (modulePullback (f ≫ t)).map ψ ≫ (modulePullbackCompUniq f t).hom.app ((modulePushforward t).obj unitY) :=
      ((modulePullbackCompUniq f t).hom.naturality ψ).symm
    rw [Category.comp_id, ← adjft.homEquiv_naturality_right, he, Functor.map_comp,
      Category.assoc ((modulePullback f).map ((modulePullback t).map ψ)),
      ← Category.assoc ((modulePullbackCompUniq f t).hom.app (idealSheaf t)), hnat,
      Category.assoc, adjft.homEquiv_naturality_left]
    exact congrArg (ψ ≫ ·) htail_adj
  have hL : (e.hom.val.app (op ((Opens.map (f ≫ t).hom.base).obj ⊤))) (prescribedIdealSection (f := f) (t := t) (𝟙 _) (op ⊤) s hs) =
      ((prescribedIdealMap (f := f) (t := t) (𝟙 _) ≫ (modulePushforward (f ≫ t)).map e.hom).val.app (op ⊤)) (baseIdealSection t (op ⊤) s hs) := by
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]; rfl
  rw [hL, h_presc, SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
    SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
  change ((modulePushforwardComp f t).hom.app unitX).val.app (op ⊤) _ = _
  rw [modulePushforwardComp_hom_app]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Generic pullback-unit identity for composite ringed-space morphisms. -/
theorem ringedSpace_pullbackComp_unit_formula {X Y Z : RingedSpace.{u, u}} (eB' : X ⟶ Y) (i₀'' : Y ⟶ Z) :
    let unit₁ := SheafOfModules.unit (structureSheafRing Z); let pbIso := modulePullbackComp eB' i₀''
    ((modulePullbackPushforwardAdjunction i₀'').unit.app unit₁ ≫
        (modulePushforward i₀'').map ((modulePullbackPushforwardAdjunction eB').unit.app ((modulePullback i₀'').obj unit₁)) ≫
        (modulePushforwardComp eB' i₀'').hom.app ((modulePullback eB').obj ((modulePullback i₀'').obj unit₁))) ≫
      (modulePushforward (eB' ≫ i₀'')).map (pbIso.inv.app unit₁ ≫ (modulePullbackUnitIso (eB' ≫ i₀'')).hom) =
    structureSheafModuleHom (eB' ≫ i₀'') := by
  intro unit₁ pbIso
  have h_conj : ((modulePullbackPushforwardAdjunction i₀'').comp (modulePullbackPushforwardAdjunction eB')).unit.app unit₁ ≫
      (modulePushforwardComp eB' i₀'').hom.app ((modulePullback eB').obj ((modulePullback i₀'').obj unit₁)) =
    (modulePullbackPushforwardAdjunction (eB' ≫ i₀'')).unit.app unit₁ ≫ (modulePushforward (eB' ≫ i₀'')).map (pbIso.hom.app unit₁) := by
    rw [← conjugateEquiv_modulePullbackComp_hom eB' i₀'']; exact CategoryTheory.unit_conjugateEquiv _ _ pbIso.hom unit₁
  change (((modulePullbackPushforwardAdjunction i₀'').comp (modulePullbackPushforwardAdjunction eB')).unit.app unit₁ ≫
      (modulePushforwardComp eB' i₀'').hom.app ((modulePullback eB').obj ((modulePullback i₀'').obj unit₁))) ≫
    (modulePushforward (eB' ≫ i₀'')).map (pbIso.inv.app unit₁ ≫ (modulePullbackUnitIso (eB' ≫ i₀'')).hom) = _
  rw [h_conj, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]; exact unit_app_unit_comp_modulePushforward_map (eB' ≫ i₀'')

set_option backward.isDefEq.respectTransparency false in
/-- Generic compatibility of `structureSheafModuleHom` with `modulePushforwardComp`. -/
theorem structureSheafModuleHom_comp_pushforwardComp_inv {X Y Z : RingedSpace.{u, u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hh : h = f ≫ g)
    (hp : (modulePushforward h).obj (SheafOfModules.unit (structureSheafRing X)) =
      (modulePushforward (f ≫ g)).obj (SheafOfModules.unit (structureSheafRing X))) :
    structureSheafModuleHom h ≫ (eqToIso hp ≪≫
        (modulePushforwardComp f g).symm.app (SheafOfModules.unit (structureSheafRing X))).hom =
    structureSheafModuleHom g ≫ (modulePushforward g).map (structureSheafModuleHom f) := by
  subst hh; dsimp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom]; rw [eqToIso_refl, Iso.refl_hom, Category.id_comp, modulePushforwardComp_inv_app, Category.comp_id]
  exact structureSheafModuleHom_comp f g

set_option backward.isDefEq.respectTransparency false in
/-- Generic `Scheme`-level pullback-unit identity for composite morphisms. -/
theorem scheme_pullbackComp_unit_formula {X Y Z : Scheme.{u}} (eB : X ⟶ Y) (i₀ : Y ⟶ Z) :
    let unit₁ := SheafOfModules.unit Z.ringCatSheaf; let adj_i0 := Scheme.Modules.pullbackPushforwardAdjunction i₀
    let adj_eB := Scheme.Modules.pullbackPushforwardAdjunction eB; let e_aug_pb := modulePullbackUnitIso (toSh (eB ≫ i₀))
    (adj_i0.unit.app unit₁ ≫ (Scheme.Modules.pushforward i₀).map
        (adj_eB.unit.app ((Scheme.Modules.pullback i₀).obj unit₁) ≫ (Scheme.Modules.pushforward eB).map ((Scheme.Modules.pullbackComp eB i₀).hom.app unit₁)) ≫
        (Scheme.Modules.pushforwardComp eB i₀).hom.app ((Scheme.Modules.pullback (eB ≫ i₀)).obj unit₁)) ≫
      (Scheme.Modules.pushforward (eB ≫ i₀)).map e_aug_pb.hom = structureSheafModuleHom (toSh (eB ≫ i₀)) := by
  intro unit₁ adj_i0 adj_eB e_aug_pb
  have h_push_nat : (Scheme.Modules.pushforward i₀).map ((Scheme.Modules.pushforward eB).map ((Scheme.Modules.pullbackComp eB i₀).hom.app unit₁)) ≫
      (Scheme.Modules.pushforwardComp eB i₀).hom.app _ ≫ (Scheme.Modules.pushforward (eB ≫ i₀)).map e_aug_pb.hom =
      (Scheme.Modules.pushforwardComp eB i₀).hom.app _ ≫ (Scheme.Modules.pushforward (eB ≫ i₀)).map ((Scheme.Modules.pullbackComp eB i₀).hom.app unit₁ ≫ e_aug_pb.hom) :=
    (congrArg (· ≫ (Scheme.Modules.pushforward (eB ≫ i₀)).map e_aug_pb.hom)
      ((Scheme.Modules.pushforwardComp eB i₀).hom.naturality ((Scheme.Modules.pullbackComp eB i₀).hom.app unit₁))).trans (by rw [Category.assoc, ← Functor.map_comp])
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  change adj_i0.unit.app unit₁ ≫ (Scheme.Modules.pushforward i₀).map (adj_eB.unit.app _) ≫
      ((Scheme.Modules.pushforward i₀).map ((Scheme.Modules.pushforward eB).map ((Scheme.Modules.pullbackComp eB i₀).hom.app unit₁)) ≫
        (Scheme.Modules.pushforwardComp eB i₀).hom.app _ ≫ (Scheme.Modules.pushforward (eB ≫ i₀)).map e_aug_pb.hom) = _
  rw [h_push_nat, ← Category.assoc ((Scheme.Modules.pushforward i₀).map _), ← Category.assoc (adj_i0.unit.app unit₁)]
  exact ringedSpace_pullbackComp_unit_formula (toSh eB) (toSh i₀)

set_option backward.isDefEq.respectTransparency false in
/-- Generic `Scheme`-level composition for `idealSheaf_truncZero_iso_pushforward`. -/
theorem scheme_idealPushforward_comp {D D₀ D₁ : Scheme.{u}} (i_aug : D ⟶ D₁) (j₀_sch : D₀ ⟶ D₁) (isoD : D ≅ D₀) (hcomp : i_aug = isoD.hom ≫ j₀_sch)
    {X₀ : D₁.Modules} (c : SheafOfModules.unit D₁.ringCatSheaf ⟶ X₀) (e₀ : X₀ ≅ (Scheme.Modules.pushforward i_aug).obj ((Scheme.Modules.pullback i_aug).obj (SheafOfModules.unit D₁.ringCatSheaf)))
    (he₀ : c ≫ e₀.hom ≫ (modulePushforward (toSh i_aug)).map (modulePullbackUnitIso (toSh i_aug)).hom = structureSheafModuleHom (toSh i_aug)) :
    let j₀ := toSh j₀_sch; let unitD := SheafOfModules.unit D.ringCatSheaf
    let e_aug_pb : (Scheme.Modules.pullback i_aug).obj (SheafOfModules.unit D₁.ringCatSheaf) ≅ unitD := modulePullbackUnitIso (toSh i_aug)
    let e_unitD : (modulePushforward (toSh isoD.hom)).obj unitD ≅ SheafOfModules.unit D₀.ringCatSheaf := (asIso' (isIso_unitToPushforwardObjUnit_of_isIso isoD.hom)).symm
    let e_pf_comp : (modulePushforward (toSh i_aug)).obj unitD ≅ (modulePushforward j₀).obj ((modulePushforward (toSh isoD.hom)).obj unitD) :=
      eqToIso (by rw [congrArg (fun φ : D ⟶ D₁ => toSh φ) hcomp]; rfl) ≪≫ (modulePushforwardComp (toSh isoD.hom) j₀).symm.app unitD
    let e_rest : (Scheme.Modules.pushforward i_aug).obj ((Scheme.Modules.pullback i_aug).obj (SheafOfModules.unit D₁.ringCatSheaf)) ≅ (modulePushforward j₀).obj (SheafOfModules.unit D₀.ringCatSheaf) :=
      (modulePushforward (toSh i_aug)).mapIso e_aug_pb ≪≫ e_pf_comp ≪≫ (modulePushforward j₀).mapIso e_unitD
    (c ≫ e₀.hom) ≫ e_rest.hom = structureSheafModuleHom j₀ := by
  intro j₀ unitD e_aug_pb e_unitD e_pf_comp e_rest
  have hcomp_sh : toSh i_aug = toSh isoD.hom ≫ j₀ := congrArg (fun φ : D ⟶ D₁ => toSh φ) hcomp
  have h_sh_eq : structureSheafModuleHom (toSh i_aug) ≫ e_pf_comp.hom = structureSheafModuleHom j₀ ≫ (modulePushforward j₀).map (structureSheafModuleHom (toSh isoD.hom)) :=
    structureSheafModuleHom_comp_pushforwardComp_inv hcomp_sh (by rw [hcomp_sh])
  have hl : (c ≫ e₀.hom) ≫ e_rest.hom =
      (c ≫ e₀.hom ≫ (modulePushforward (toSh i_aug)).map (modulePullbackUnitIso (toSh i_aug)).hom) ≫ e_pf_comp.hom ≫ (modulePushforward j₀).map e_unitD.hom := by
    dsimp only [e_rest, e_aug_pb, Iso.trans_hom, Functor.mapIso_hom]; simp only [Category.assoc]
  rw [hl, he₀, ← Category.assoc, h_sh_eq, Category.assoc, ← Functor.map_comp, show structureSheafModuleHom (toSh isoD.hom) ≫ e_unitD.hom = 𝟙 _ from e_unitD.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Generic `Scheme`-level kernel comparison iso on a section lifting `s` in `𝒪`. -/
theorem scheme_kernelIso_baseIdealSection {D₀ D₁ : Scheme.{u}} (j₀ : D₀ ⟶ D₁) {X₁ : D₁.Modules} (f : X₁ ⟶ SheafOfModules.unit D₁.ringCatSheaf)
    (hf : f ≫ SheafOfModules.unitToPushforwardObjUnit (RingedSpaceModuleAdjunction.structureSheafHom (toSh j₀)) = 0)
    (hS : (ShortComplex.mk f (SheafOfModules.unitToPushforwardObjUnit (RingedSpaceModuleAdjunction.structureSheafHom (toSh j₀))) hf).ShortExact)
    (x : X₁.val.obj (op ⊤)) (s : Γ(D₁, ⊤)) (hs : ((toSh j₀).hom.c.app (op ⊤)).hom s = 0) (hx : f.val.app (op ⊤) x = s) :
    (hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit (parallelPair (SheafOfModules.unitToPushforwardObjUnit (RingedSpaceModuleAdjunction.structureSheafHom (toSh j₀))) 0))).hom.val.app (op ⊤) x =
      baseIdealSection (toSh j₀) (op ⊤) s hs := by
  let g_id := SheafOfModules.unitToPushforwardObjUnit (RingedSpaceModuleAdjunction.structureSheafHom (toSh j₀))
  have _ : Mono ((SheafOfModules.evaluation D₁.ringCatSheaf (op ⊤)).map (Stacks.ClosedImmersion.idealSheafι (toSh j₀))) := inferInstance
  apply (ModuleCat.mono_iff_injective ((SheafOfModules.evaluation D₁.ringCatSheaf (op ⊤)).map (Stacks.ClosedImmersion.idealSheafι (toSh j₀)))).mp inferInstance
  change ((hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit (parallelPair g_id 0))).hom ≫ (limit.cone (parallelPair g_id 0)).π.app WalkingParallelPair.zero).val.app (op ⊤) x =
    (Stacks.ClosedImmersion.idealSheafι (toSh j₀)).val.app (op ⊤) (baseIdealSection (toSh j₀) (op ⊤) s hs)
  rw [hS.fIsKernel.conePointUniqueUpToIso_hom_comp (limit.isLimit (parallelPair g_id 0)) WalkingParallelPair.zero]
  change f.val.app (op ⊤) x = _; rw [hx, idealSheafι_baseIdealSection (toSh j₀) (op ⊤) s hs]

set_option backward.isDefEq.respectTransparency false in
/-- Generic `Scheme`-level evaluation of `(he_ker.symm ≪≫ e_rest).hom` on `baseIdealSection`. -/
theorem scheme_idealSheaf_iso_pushforward_eval {D₀ D₁ : Scheme.{u}} (j₀ : D₀ ⟶ D₁) {X₁ : D₁.Modules} (he_ker : X₁ ≅ idealSheaf (toSh j₀))
    (e_rest : X₁ ≅ (modulePushforward (toSh j₀)).obj (SheafOfModules.unit D₀.ringCatSheaf)) (c : SheafOfModules.unit D₁.ringCatSheaf ⟶ X₁)
    (s_t1 : Γ(D₁, ⊤)) (hs_t1 : ((toSh j₀).hom.c.app (op ⊤)).hom s_t1 = 0)
    (hc_ker : he_ker.hom.val.app (op ⊤) (c.val.app (op ⊤) (1 : Γ(D₁, ⊤))) = baseIdealSection (toSh j₀) (op ⊤) s_t1 hs_t1) (hc_rest : c ≫ e_rest.hom = structureSheafModuleHom (toSh j₀)) :
    (he_ker.symm ≪≫ e_rest).hom.val.app (op ⊤) (baseIdealSection (toSh j₀) (op ⊤) s_t1 hs_t1) = (1 : Γ(D₀, ⊤)) := by
  have hcomp : c ≫ he_ker.hom ≫ (he_ker.symm ≪≫ e_rest).hom = c ≫ e_rest.hom := by rw [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have h0 : (he_ker.symm ≪≫ e_rest).hom.val.app (op ⊤) (he_ker.hom.val.app (op ⊤) (c.val.app (op ⊤) (1 : Γ(D₁, ⊤)))) = (c ≫ e_rest.hom).val.app (op ⊤) (1 : Γ(D₁, ⊤)) := by rw [← hcomp]; rfl
  rw [← hc_ker, h0, hc_rest]; exact map_one ((toSh j₀).hom.c.app (op ⊤)).hom

set_option backward.isDefEq.respectTransparency false in
/-- Generic `Scheme`-level evaluation of `prescribedIdealSection` under pulled-back ideal-to-unit iso. -/
theorem scheme_pulledIdeal_iso_unit_t1 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (t : Y ⟶ Z)
    (ψ : idealSheaf (toSh t) ≅ (modulePushforward (toSh t)).obj (SheafOfModules.unit (structureSheafRing Y.toRingedSpace)))
    (s : Γ(Z, ⊤)) (hs : ((toSh t).hom.c.app (op ⊤)).hom s = 0) (hψ1 : ψ.hom.val.app (op ⊤) (baseIdealSection (toSh t) (op ⊤) s hs) = (1 : Γ(Y, ⊤)))
    (e : (modulePullback (toSh f)).obj ((modulePullback (toSh t)).obj (idealSheaf (toSh t))) ≅ SheafOfModules.unit X.ringCatSheaf)
    (he : e.hom = (modulePullback (toSh f)).map ((modulePullback (toSh t)).map ψ.hom ≫
      (modulePullbackPushforwardAdjunction (toSh t)).counit.app (SheafOfModules.unit (structureSheafRing Y.toRingedSpace))) ≫ modulePullbackUnitToUnit (toSh f)) :
    e.hom.val.app (op ((Opens.map (toSh f ≫ toSh t).hom.base).obj ⊤))
        (prescribedIdealSection (f := toSh f) (t := toSh t) (𝟙 ((modulePullback (toSh f)).obj ((modulePullback (toSh t)).obj (idealSheaf (toSh t))))) (op ⊤) s hs) =
      (1 : X.presheaf.obj (op ((Opens.map (toSh f ≫ toSh t).hom.base).obj ⊤))) := by
  refine (prescribedIdealSection_comp_unit_eq (toSh f) (toSh t) ψ.hom e he s hs).trans ?_
  exact (congrArg (((modulePushforward (toSh t)).map (structureSheafModuleHom (toSh f))).val.app (op ⊤)) hψ1).trans
    (map_one ((toSh f).hom.c.app (op ((Opens.map (toSh t).hom.base).obj ⊤))).hom)
end RingedSpaceIdealHelpers

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
/-- Helper: compatibility of `augPushforwardPullbackIsoCokernel D 0 unit₁` with `modulePullbackUnitIso`. -/
theorem augPushforwardPullbackIsoCokernel_comp_pullbackUnit (D : SmoothCurve K) :
    let D₁ := (constCurve D (TruncPoly K 1)).toScheme; let unit₁ := SheafOfModules.unit D₁.ringCatSheaf
    let a₁ := truncGlobalSection D 1 (truncVar K 1); let e₀ := augPushforwardPullbackIsoCokernel D 0 unit₁; let e_aug_pb := modulePullbackUnitIso (toSh (truncAugImm D 1))
    cokernel.π (scalarEndModule unit₁ a₁) ≫ e₀.hom ≫ (modulePushforward (toSh (truncAugImm D 1))).map e_aug_pb.hom = structureSheafModuleHom (toSh (truncAugImm D 1)) := by
  intro D₁ unit₁ a₁ e₀ e_aug_pb
  let i₀' := CompatibleFormalSystem.constCurveProj D (TruncPoly.aug (k := K) 1); let eB := curveIsoConstCurveBase D
  have _ : IsClosedImmersion i₀' := isClosedImmersion_constCurveProj D _ (TruncPoly.aug_surjective 1)
  let adj_i0 := Scheme.Modules.pullbackPushforwardAdjunction i₀'; let adj_eB := Scheme.Modules.pullbackPushforwardAdjunction eB.hom
  have h_e1 := cokernel_pi_comp_cokernelScalarEndIsoPushforwardPullback i₀' unit₁ a₁
    (appTop_truncGlobalSection_eq_zero D (TruncPoly.aug (k := K) 1) _ (by
      change (TruncPoly.aug (k := K) 1).toRingHom (truncVar K 1) = 0; rw [← RingHom.mem_ker, ker_truncPoly_aug]; exact Ideal.mem_span_singleton_self (truncVar K 1)))
    (fun W a ha => by rw [truncGlobalSection_restrict_eq]; exact (mem_ker_constCurveProj_app_iff_mem_span D (TruncPoly.aug (k := K) 1) (TruncPoly.aug_surjective _) (truncVar K 1) (ker_truncPoly_aug K 1) W a).mp ha)
  have he₀_fac : cokernel.π (scalarEndModule unit₁ a₁) ≫ e₀.hom = adj_i0.unit.app unit₁ ≫ (Scheme.Modules.pushforward i₀').map
      (adj_eB.unit.app ((Scheme.Modules.pullback i₀').obj unit₁) ≫ (Scheme.Modules.pushforward eB.hom).map ((Scheme.Modules.pullbackComp eB.hom i₀').hom.app unit₁)) ≫
      (Scheme.Modules.pushforwardComp eB.hom i₀').hom.app ((Scheme.Modules.pullback (truncAugImm D 1)).obj unit₁) := by
    dsimp only [e₀, augPushforwardPullbackIsoCokernel, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.trans_inv, Iso.symm_inv, Iso.app_inv, asIso_hom]; rw [← Category.assoc, h_e1]
  rw [← Category.assoc, he₀_fac]; dsimp only [truncAugImm]; exact scheme_pullbackComp_unit_formula eB.hom i₀'

set_option backward.isDefEq.respectTransparency false in
/-- Generic `Scheme`-level isomorphism `idealSheaf j₀ ≅ j₀_* 𝒪_{D₀}` from a thickened short exact sequence. -/
def schemeIdealSheafIsoPushforward {D D₀ D₁ : Scheme.{u}} (i_aug : D ⟶ D₁) (j₀ : D₀ ⟶ D₁) (isoD : D ≅ D₀) (hcomp : i_aug = isoD.hom ≫ j₀)
    (f : (Scheme.Modules.pushforward i_aug).obj ((Scheme.Modules.pullback i_aug).obj (SheafOfModules.unit D₁.ringCatSheaf)) ⟶ SheafOfModules.unit D₁.ringCatSheaf)
    (g : SheafOfModules.unit D₁.ringCatSheaf ⟶ (Scheme.Modules.pushforward j₀).obj ((Scheme.Modules.pullback j₀).obj (SheafOfModules.unit D₁.ringCatSheaf)))
    (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hg_comm : g ≫ (modulePushforward j₀.toLRSHom.toShHom).map (modulePullbackUnitIso j₀.toLRSHom.toShHom).hom = SheafOfModules.unitToPushforwardObjUnit (RingedSpaceModuleAdjunction.structureSheafHom j₀.toLRSHom.toShHom)) :
    idealSheaf j₀.toLRSHom.toShHom ≅ (modulePushforward j₀.toLRSHom.toShHom).obj (SheafOfModules.unit (structureSheafRing D₀.toRingedSpace)) := by
  let unit₁ := SheafOfModules.unit D₁.ringCatSheaf; let unit₀ := SheafOfModules.unit D₀.ringCatSheaf; let unitD := SheafOfModules.unit D.ringCatSheaf
  let S := ShortComplex.mk f g hfg; let u_pb := modulePullbackUnitIso j₀.toLRSHom.toShHom
  let g_id : S.X₂ ⟶ (modulePushforward j₀.toLRSHom.toShHom).obj unit₀ := SheafOfModules.unitToPushforwardObjUnit (RingedSpaceModuleAdjunction.structureSheafHom j₀.toLRSHom.toShHom)
  let e_X₃ : S.X₃ ≅ (modulePushforward j₀.toLRSHom.toShHom).obj unit₀ := (modulePushforward j₀.toLRSHom.toShHom).mapIso u_pb
  let S' : ShortComplex D₁.Modules := ShortComplex.mk S.f g_id (by dsimp only [g_id, S]; rw [← hg_comm, ← Category.assoc, hfg, zero_comp])
  have hS' : S'.ShortExact := ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := S) (S₂ := S') (Iso.refl _) (Iso.refl _) e_X₃
    (by dsimp only [Iso.refl_hom]; rw [Category.id_comp, Category.comp_id]) (by dsimp only [Iso.refl_hom]; rw [Category.id_comp]; exact hg_comm.symm)) hS
  let he_ker : S'.X₁ ≅ idealSheaf j₀.toLRSHom.toShHom := hS'.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)
  let e_aug_pb : (Scheme.Modules.pullback i_aug).obj unit₁ ≅ unitD := modulePullbackUnitIso i_aug.toLRSHom.toShHom
  let e_unitD : (modulePushforward isoD.hom.toLRSHom.toShHom).obj unitD ≅ unit₀ := (asIso' (isIso_unitToPushforwardObjUnit_of_isIso isoD.hom)).symm
  have hcomp_iso : i_aug.toLRSHom.toShHom = isoD.hom.toLRSHom.toShHom ≫ j₀.toLRSHom.toShHom := congrArg (fun φ : D ⟶ D₁ => φ.toLRSHom.toShHom) hcomp
  let e_pf_comp : (modulePushforward i_aug.toLRSHom.toShHom).obj unitD ≅ (modulePushforward j₀.toLRSHom.toShHom).obj ((modulePushforward isoD.hom.toLRSHom.toShHom).obj unitD) :=
    eqToIso (by rw [hcomp_iso]) ≪≫ (modulePushforwardComp isoD.hom.toLRSHom.toShHom j₀.toLRSHom.toShHom).symm.app unitD
  exact he_ker.symm ≪≫ (modulePushforward i_aug.toLRSHom.toShHom).mapIso e_aug_pb ≪≫ e_pf_comp ≪≫ (modulePushforward j₀.toLRSHom.toShHom).mapIso e_unitD

set_option backward.isDefEq.respectTransparency false in
/-- Generic `Scheme`-level evaluation of `schemeIdealSheafIsoPushforward` on a lifted section `s_t1`. -/
theorem schemeIdealSheafIsoPushforward_eval {D D₀ D₁ : Scheme.{u}} (i_aug : D ⟶ D₁) (j₀ : D₀ ⟶ D₁) (isoD : D ≅ D₀) (hcomp : i_aug = isoD.hom ≫ j₀)
    (f : (Scheme.Modules.pushforward i_aug).obj ((Scheme.Modules.pullback i_aug).obj (SheafOfModules.unit D₁.ringCatSheaf)) ⟶ SheafOfModules.unit D₁.ringCatSheaf)
    (g : SheafOfModules.unit D₁.ringCatSheaf ⟶ (Scheme.Modules.pushforward j₀).obj ((Scheme.Modules.pullback j₀).obj (SheafOfModules.unit D₁.ringCatSheaf)))
    (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hg_comm : g ≫ (modulePushforward j₀.toLRSHom.toShHom).map (modulePullbackUnitIso j₀.toLRSHom.toShHom).hom = SheafOfModules.unitToPushforwardObjUnit (RingedSpaceModuleAdjunction.structureSheafHom j₀.toLRSHom.toShHom))
    {X₀ : D₁.Modules} (c : SheafOfModules.unit D₁.ringCatSheaf ⟶ X₀) (e₀ : X₀ ≅ (Scheme.Modules.pushforward i_aug).obj ((Scheme.Modules.pullback i_aug).obj (SheafOfModules.unit D₁.ringCatSheaf)))
    (he₀ : c ≫ e₀.hom ≫ (modulePushforward (toSh i_aug)).map (modulePullbackUnitIso (toSh i_aug)).hom = structureSheafModuleHom (toSh i_aug))
    (s_t1 : Γ(D₁, ⊤)) (hs_t1 : ((toSh j₀).hom.c.app (op ⊤)).hom s_t1 = 0) (hs'_x1 : f.val.app (op ⊤) ((c ≫ e₀.hom).val.app (op ⊤) (1 : Γ(D₁, ⊤))) = s_t1)
    (ψ : idealSheaf j₀.toLRSHom.toShHom ≅ (modulePushforward j₀.toLRSHom.toShHom).obj (SheafOfModules.unit (structureSheafRing D₀.toRingedSpace)))
    (hψ : ψ = schemeIdealSheafIsoPushforward i_aug j₀ isoD hcomp f g hfg hS hg_comm) :
    ψ.hom.val.app (op ⊤) (baseIdealSection (toSh j₀) (op ⊤) s_t1 hs_t1) = (1 : Γ(D₀, ⊤)) := by
  subst hψ; let unit₁ := SheafOfModules.unit D₁.ringCatSheaf; let unit₀ := SheafOfModules.unit D₀.ringCatSheaf; let unitD := SheafOfModules.unit D.ringCatSheaf
  let S := ShortComplex.mk f g hfg; let u_pb := modulePullbackUnitIso j₀.toLRSHom.toShHom; let g_id : S.X₂ ⟶ (modulePushforward j₀.toLRSHom.toShHom).obj unit₀ := SheafOfModules.unitToPushforwardObjUnit (RingedSpaceModuleAdjunction.structureSheafHom j₀.toLRSHom.toShHom)
  let e_X₃ : S.X₃ ≅ (modulePushforward j₀.toLRSHom.toShHom).obj unit₀ := (modulePushforward j₀.toLRSHom.toShHom).mapIso u_pb; let S' : ShortComplex D₁.Modules := ShortComplex.mk S.f g_id (by dsimp only [g_id, S]; rw [← hg_comm, ← Category.assoc, hfg, zero_comp])
  have hS' : S'.ShortExact := ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := S) (S₂ := S') (Iso.refl _) (Iso.refl _) e_X₃ (by dsimp only [Iso.refl_hom]; rw [Category.id_comp, Category.comp_id]) (by dsimp only [Iso.refl_hom]; rw [Category.id_comp]; exact hg_comm.symm)) hS
  let he_ker : S'.X₁ ≅ idealSheaf j₀.toLRSHom.toShHom := hS'.fIsKernel.conePointUniqueUpToIso (limit.isLimit _); let e_aug_pb : (Scheme.Modules.pullback i_aug).obj unit₁ ≅ unitD := modulePullbackUnitIso i_aug.toLRSHom.toShHom
  let e_unitD : (modulePushforward isoD.hom.toLRSHom.toShHom).obj unitD ≅ unit₀ := (asIso' (isIso_unitToPushforwardObjUnit_of_isIso isoD.hom)).symm
  have hcomp_iso : i_aug.toLRSHom.toShHom = isoD.hom.toLRSHom.toShHom ≫ j₀.toLRSHom.toShHom := congrArg (fun φ : D ⟶ D₁ => φ.toLRSHom.toShHom) hcomp
  let e_pf_comp : (modulePushforward i_aug.toLRSHom.toShHom).obj unitD ≅ (modulePushforward j₀.toLRSHom.toShHom).obj ((modulePushforward isoD.hom.toLRSHom.toShHom).obj unitD) := eqToIso (by rw [hcomp_iso]) ≪≫ (modulePushforwardComp isoD.hom.toLRSHom.toShHom j₀.toLRSHom.toShHom).symm.app unitD
  let e_rest : S'.X₁ ≅ (modulePushforward j₀.toLRSHom.toShHom).obj unit₀ := (modulePushforward i_aug.toLRSHom.toShHom).mapIso e_aug_pb ≪≫ e_pf_comp ≪≫ (modulePushforward j₀.toLRSHom.toShHom).mapIso e_unitD
  exact scheme_idealSheaf_iso_pushforward_eval j₀ he_ker e_rest (c ≫ e₀.hom) s_t1 hs_t1 (scheme_kernelIso_baseIdealSection j₀ f _ hS' ((c ≫ e₀.hom).val.app (op ⊤) (1 : Γ(D₁, ⊤))) s_t1 hs_t1 hs'_x1) (scheme_idealPushforward_comp i_aug j₀ isoD hcomp c e₀ he₀)

omit [CharZero K] in
lemma hs_t1_zero (D : SmoothCurve K) : ((trivJ₀ K D).hom.c.app (op ⊤)).hom (truncGlobalSection D 1 (truncVar K 1)) = 0 :=
  appTop_truncGlobalSection_eq_zero D (TruncPoly.smallExtension (k := K) 0).proj (truncVar K 1) (by
    change (TruncPoly.proj (k := K) (Nat.zero_le 1)).toRingHom (truncVar K 1) = 0; rw [← RingHom.mem_ker, ker_truncPoly_proj_succ, pow_one]; exact Ideal.mem_span_singleton_self (truncVar K 1))

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
/-- Definitional equality between `idealSheaf_truncZero_iso_pushforward D` and `schemeIdealSheafIsoPushforward`. -/
theorem idealSheaf_truncZero_iso_pushforward_eq_scheme (D : SmoothCurve K) :
    let E₀ := TruncPoly.smallExtension (k := K) 0; let j₀ := baseThickening E₀ D; let unit₁ := SheafOfModules.unit (constCurve D (TruncPoly K 1)).toScheme.ringCatSheaf; let S := thickeningShortComplex D 0 unit₁
    idealSheaf_truncZero_iso_pushforward D = schemeIdealSheafIsoPushforward (truncAugImm D 1) j₀ (truncZeroSchemeIso D) (truncZeroSchemeIso_hom_comp_truncProjImm D).symm S.f S.g S.zero
      (shortExact_thickeningShortComplex D 0 unit₁ isLocallyFree_unit) (unit_app_unit_comp_modulePushforward_map (toSh j₀)) := rfl

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
/-- Evaluating any `ψ` equal to `schemeIdealSheafIsoPushforward ...` on `baseIdealSection` at `t₁`. -/
theorem idealSheaf_truncZero_eval_of_eq (D : SmoothCurve K)
    (ψ : idealSheaf (trivJ₀ K D) ≅ (modulePushforward (trivJ₀ K D)).obj (SheafOfModules.unit (structureSheafRing (constCurve D (TruncPoly K 0)).toScheme.toRingedSpace)))
    (hψ : ψ = schemeIdealSheafIsoPushforward (truncAugImm D 1) (baseThickening (TruncPoly.smallExtension (k := K) 0) D) (truncZeroSchemeIso D)
      (truncZeroSchemeIso_hom_comp_truncProjImm D).symm (thickeningShortComplex D 0 (SheafOfModules.unit (constCurve D (TruncPoly K 1)).toScheme.ringCatSheaf)).f
      (thickeningShortComplex D 0 (SheafOfModules.unit (constCurve D (TruncPoly K 1)).toScheme.ringCatSheaf)).g (thickeningShortComplex D 0 (SheafOfModules.unit (constCurve D (TruncPoly K 1)).toScheme.ringCatSheaf)).zero
      (shortExact_thickeningShortComplex D 0 _ isLocallyFree_unit) (unit_app_unit_comp_modulePushforward_map (trivJ₀ K D)))
    (hs_t1 : ((trivJ₀ K D).hom.c.app (op ⊤)).hom (truncGlobalSection D 1 (truncVar K 1)) = 0) :
    ψ.hom.val.app (op ⊤) (baseIdealSection (trivJ₀ K D) (op ⊤) (truncGlobalSection D 1 (truncVar K 1)) hs_t1) = (1 : Γ((constCurve D (TruncPoly K 0)).toScheme, ⊤)) := by
  let D₁ := (constCurve D (TruncPoly K 1)).toScheme; let unit₁ := SheafOfModules.unit D₁.ringCatSheaf; let S := thickeningShortComplex D 0 unit₁
  let a₁ := truncGlobalSection D 1 (truncVar K 1); let a₀ := truncGlobalSection D 1 ((truncVar K 1) ^ 1); let e₀ := augPushforwardPullbackIsoCokernel D 0 unit₁
  have hs'_x1 : S.f.val.app (op ⊤) ((cokernel.π (scalarEndModule unit₁ a₁) ≫ e₀.hom).val.app (op ⊤) (1 : Γ(D₁, ⊤))) = truncGlobalSection D 1 (truncVar K 1) := by
    change (cokernel.π (scalarEndModule unit₁ a₁) ≫ e₀.hom ≫ e₀.inv ≫ cokernel.desc (scalarEndModule unit₁ a₁) (scalarEndModule unit₁ a₀) (scalarEndModule_truncVar_comp_pow_eq_zero D 0 unit₁)).val.app (op ⊤) (1 : Γ(D₁, ⊤)) = _
    rw [Iso.hom_inv_id_assoc, cokernel.π_desc]; change (scalarEndModule unit₁ a₀).app ⊤ (1 : Γ(D₁, ⊤)) = _; rw [scalarEndModule_app, smul_eq_mul, mul_one]
    change (D₁.presheaf.map (𝟙 (op ⊤))).hom a₀ = _; rw [D₁.presheaf.map_id, CommRingCat.hom_id, RingHom.id_apply]; dsimp only [a₀]; rw [pow_one]
  exact schemeIdealSheafIsoPushforward_eval (truncAugImm D 1) (baseThickening (TruncPoly.smallExtension (k := K) 0) D) (truncZeroSchemeIso D) (truncZeroSchemeIso_hom_comp_truncProjImm D).symm S.f S.g S.zero
    (shortExact_thickeningShortComplex D 0 unit₁ isLocallyFree_unit) (unit_app_unit_comp_modulePushforward_map (trivJ₀ K D)) (cokernel.π (scalarEndModule unit₁ a₁)) e₀ (augPushforwardPullbackIsoCokernel_comp_pullbackUnit D)
    (truncGlobalSection D 1 (truncVar K 1)) hs_t1 hs'_x1 ψ hψ

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
/-- Evaluating `pulledIdeal_trivialZero_iso_unit` at `t₁` via `ψ`-parameterized `idealSheaf_truncZero_eval_of_eq`. -/
lemma pulledIdeal_trivialZero_iso_unit_t1_of_eq (π : CurveCover K C D)
    (ψ : idealSheaf (trivJ₀ K D) ≅ (modulePushforward (trivJ₀ K D)).obj (SheafOfModules.unit (structureSheafRing (constCurve D (TruncPoly K 0)).toScheme.toRingedSpace)))
    (hψ : ψ = schemeIdealSheafIsoPushforward (truncAugImm D 1) (baseThickening (TruncPoly.smallExtension (k := K) 0) D) (truncZeroSchemeIso D)
      (truncZeroSchemeIso_hom_comp_truncProjImm D).symm (thickeningShortComplex D 0 (SheafOfModules.unit (constCurve D (TruncPoly K 1)).toScheme.ringCatSheaf)).f
      (thickeningShortComplex D 0 (SheafOfModules.unit (constCurve D (TruncPoly K 1)).toScheme.ringCatSheaf)).g (thickeningShortComplex D 0 (SheafOfModules.unit (constCurve D (TruncPoly K 1)).toScheme.ringCatSheaf)).zero
      (shortExact_thickeningShortComplex D 0 _ isLocallyFree_unit) (unit_app_unit_comp_modulePushforward_map (trivJ₀ K D)))
    (he : (pulledIdeal_trivialZero_iso_unit π).hom = (modulePullback (trivH₀ π)).map ((modulePullback (trivJ₀ K D)).map ψ.hom ≫ (modulePullbackPushforwardAdjunction (trivJ₀ K D)).counit.app (SheafOfModules.unit (structureSheafRing (constCurve D (TruncPoly K 0)).toScheme.toRingedSpace))) ≫ modulePullbackUnitToUnit (trivH₀ π)) :
    let E₀ := TruncPoly.smallExtension (k := K) 0; let 𝒟₀ := triv𝒟₀ π; let j₀ := trivJ₀ K D; let f₀ := trivH₀ π; let s_t1 := truncGlobalSection D 1 (truncVar K 1); let hs_t1 : (j₀.hom.c.app (op ⊤)).hom s_t1 = 0 := hs_t1_zero D
    (pulledIdeal_trivialZero_iso_unit π).hom.val.app (op ((Opens.map (f₀ ≫ j₀).hom.base).obj ⊤)) (prescribedIdealSection (f := f₀) (t := j₀) (𝟙 (pulledIdeal E₀ 𝒟₀)) (op ⊤) s_t1 hs_t1) =
      (1 : 𝒟₀.C_A.toScheme.presheaf.obj (op ((Opens.map (f₀ ≫ j₀).hom.base).obj ⊤))) := by
  intro E₀ 𝒟₀ j₀ f₀ s_t1 hs_t1
  exact scheme_pulledIdeal_iso_unit_t1 𝒟₀.cover.toHom (baseThickening E₀ D) ψ s_t1 hs_t1 (idealSheaf_truncZero_eval_of_eq D ψ hψ hs_t1) (pulledIdeal_trivialZero_iso_unit π) he

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
/-- `baseIdealSection` at `t₁` of `𝒪_{D₁}` maps under `pulledIdeal_trivialZero_iso_unit` to `1`. -/
lemma pulledIdeal_trivialZero_iso_unit_t1 (π : CurveCover K C D) :
    let E₀ := TruncPoly.smallExtension (k := K) 0; let 𝒟₀ := triv𝒟₀ π; let j₀ := trivJ₀ K D; let f₀ := trivH₀ π; let s_t1 := truncGlobalSection D 1 (truncVar K 1); let hs_t1 : (j₀.hom.c.app (op ⊤)).hom s_t1 = 0 := hs_t1_zero D
    (pulledIdeal_trivialZero_iso_unit π).hom.val.app (op ((Opens.map (f₀ ≫ j₀).hom.base).obj ⊤)) (prescribedIdealSection (f := f₀) (t := j₀) (𝟙 (pulledIdeal E₀ 𝒟₀)) (op ⊤) s_t1 hs_t1) =
      (1 : 𝒟₀.C_A.toScheme.presheaf.obj (op ((Opens.map (f₀ ≫ j₀).hom.base).obj ⊤))) :=
  pulledIdeal_trivialZero_iso_unit_t1_of_eq π (idealSheaf_truncZero_iso_pushforward D) (idealSheaf_truncZero_iso_pushforward_eq_scheme D) (pulledIdeal_trivialZero_iso_unit_hom π)
end CompatLift

/-! ### Section 2: Derived comparison from `L` to `NL` to `Ω[0]` and base restriction -/
section DerivedComparisonToSingleZero
lemma comp_sandwich_eq {𝒞 : Type*} [Category 𝒞] {A A' B B' C C' D D' : 𝒞}
    (eA : A ≅ A') (eB : B ≅ B') (eC : C ≅ C') (eD : D ≅ D') (f₁ : A' ⟶ B') (g₁ : B' ⟶ D') (f₂ : A' ⟶ C') (g₂ : C' ⟶ D') (h : f₁ ≫ g₁ = f₂ ≫ g₂) :
    (eA.hom ≫ f₁ ≫ eB.inv) ≫ (eB.hom ≫ g₁ ≫ eD.inv) = (eA.hom ≫ f₂ ≫ eC.inv) ≫ (eC.hom ≫ g₂ ≫ eD.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]; rw [← Category.assoc f₁, h, Category.assoc]

lemma iso_inv_comp_middle_comp_iso_hom {𝒞 : Type*} [Category 𝒞] {A A' B₁ B₂ B₂' C₁ C₂ C₂' : 𝒞}
    (eA : A ≅ A') (eB : B₂ ≅ B₂') (eC : C₂ ≅ C₂') (f₁ : A' ⟶ B₁) (f₂ : B₁ ⟶ B₂') (g₁ : B₂' ⟶ C₁) (g₂ : C₁ ⟶ C₂') :
    eA.inv ≫ ((eA.hom ≫ f₁ ≫ f₂ ≫ eB.inv) ≫ (eB.hom ≫ g₁ ≫ g₂ ≫ eC.inv)) ≫ eC.hom = f₁ ≫ f₂ ≫ g₁ ≫ g₂ := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

lemma comp_assoc_iso_cancel {𝒞 : Type*} [Category 𝒞] {A B C D E F : 𝒞} (e : D ≅ C) (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ E) (d : E ⟶ F) :
    ((a ≫ b) ≫ e.inv) ≫ (e.hom ≫ c ≫ d) = a ≫ b ≫ c ≫ d := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

lemma iso_inv_comp_eq_of_hom_comp {𝒞 : Type*} [Category 𝒞] {A B C D : 𝒞}
    (e₁ : A ≅ B) (e₂ : C ≅ D) (f : A ⟶ C) (g : B ⟶ D) (h : f ≫ e₂.hom = e₁.hom ≫ g) :
    e₁.inv ≫ f = g ≫ e₂.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

section
variable {X S S' : RingedSpace.{u, u}}
set_option backward.isDefEq.respectTransparency false in
/-- Canonical identification `(canonicalConormalSequence J R B a).X₃ ⟶ moduleOfDifferentials f` sending `quotientDifferential` to `universalDerivation f`. -/
def canonicalConormalX3ToDifferentials (f : X ⟶ S) :
    (canonicalConormalSequence.{u, u, u, u} (siteTop X.carrier) (inverseImageSheaf f) X.sheaf (inverseImageStructureMap f)).X₃ ⟶ moduleOfDifferentials f :=
  let J := siteTop X.carrier; let R := inverseImageSheaf f; let B := X.sheaf; let a := inverseImageStructureMap f
  (Classical.choose (exists_iso_moduleOfDifferentialsOfSite.{u, u, u, u} J R (presFree R (underlyingPresheaf J B)) B (presCoeff R (underlyingPresheaf J B))
    (canonicalPresentation J R B a) a (canonicalPresentation_comp_coefficientMap J R B a))).hom ≫
    (AlgebraicGeometry.SheafOfModules.corepresentableByIso (AlgebraicGeometry.SheafOfModules.derivationsFunctor.{u, u, u, u} R B a).corepresentableBy (moduleOfDifferentials_corepresentableBy f)).hom

set_option backward.isDefEq.respectTransparency false in
lemma canonicalConormalX3ToDifferentials_quotientDifferential (f : X ⟶ S) (U : (Opens X.carrier)ᵒᵖ)
    (x : (presFree (inverseImageSheaf f) (underlyingPresheaf (siteTop X.carrier) X.sheaf)).obj.obj U) :
    ((canonicalConormalX3ToDifferentials f).val.app U) (quotientDifferential.{u, u, u, u} (siteTop X.carrier) (inverseImageSheaf f)
        (presFree (inverseImageSheaf f) (underlyingPresheaf (siteTop X.carrier) X.sheaf)) X.sheaf
        (presCoeff (inverseImageSheaf f) (underlyingPresheaf (siteTop X.carrier) X.sheaf))
        (canonicalPresentation (siteTop X.carrier) (inverseImageSheaf f) X.sheaf (inverseImageStructureMap f)) U (Ideal.Quotient.mk _ x)) =
      (universalDerivation f).d (((canonicalPresentation (siteTop X.carrier) (inverseImageSheaf f) X.sheaf (inverseImageStructureMap f)).hom.app U).hom x) := by
  let J := siteTop X.carrier; let R := inverseImageSheaf f; let B := X.sheaf; let a := inverseImageStructureMap f
  let h_ex := exists_iso_moduleOfDifferentialsOfSite.{u, u, u, u} J R (presFree R (underlyingPresheaf J B)) B (presCoeff R (underlyingPresheaf J B)) (canonicalPresentation J R B a) a (canonicalPresentation_comp_coefficientMap J R B a)
  let e_site := (AlgebraicGeometry.SheafOfModules.derivationsFunctor.{u, u, u, u} R B a).corepresentableBy; let e_mod := moduleOfDifferentials_corepresentableBy f; let e_diff := AlgebraicGeometry.SheafOfModules.corepresentableByIso e_site e_mod
  have h1 : (AlgebraicGeometry.SheafOfModules.universalDerivationOfSite.{u, u, u, u} R B a).postcomp e_diff.hom.val = (universalDerivation f).postcomp (SheafOfModules.Hom.val (𝟙 (moduleOfDifferentials f))) := by
    have h1' : e_site.homEquiv e_diff.hom = e_mod.homEquiv (𝟙 _) := e_site.homEquiv.apply_symm_apply _; rw [e_site.homEquiv_eq] at h1'; exact h1'
  have hpost : (AlgebraicGeometry.SheafOfModules.universalDerivationOfSite.{u, u, u, u} R B a).postcomp e_diff.hom.val = universalDerivation f := h1.trans (by ext V b; rfl)
  dsimp only [canonicalConormalX3ToDifferentials]; change (e_diff.hom.val.app U) ((Classical.choose h_ex).hom.val.app U _) = _
  rw [Classical.choose_spec h_ex U x]; exact congrArg (fun D : PresheafOfModulesOfCommRing.Derivation' _ a.hom => D.d (((canonicalPresentation J R B a).hom.app U).hom x)) hpost

set_option backward.isDefEq.respectTransparency false in
/-- Chain map `NL_{X/S} ⟶ Ω_{X/S}[0]` induced by `(canonicalConormalSequence).g` followed by `canonicalConormalX3ToDifferentials`. -/
def nlChainToSingleZero (f : X ⟶ S) : AlgebraicGeometry.RingedSpace.naiveCotangentComplex f ⟶ (HomologicalComplex.single _ upC 0).obj (moduleOfDifferentials f) :=
  let S_seq := canonicalConormalSequence.{u, u, u, u} (siteTop X.carrier) (inverseImageSheaf f) X.sheaf (inverseImageStructureMap f)
  HomologicalComplex.mkHomToSingle (eqToHom (AlgebraicGeometry.RingedSpace.naiveCotangentComplex_X_zero f) ≫ S_seq.g ≫ canonicalConormalX3ToDifferentials f) fun i hi => by
    simp only [ComplexShape.up_Rel] at hi; have hi_neg : i = -1 := by omega
    subst hi_neg; rw [AlgebraicGeometry.RingedSpace.naiveCotangentComplex_d_negOne_zero f]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rw [← Category.assoc S_seq.f S_seq.g, S_seq.zero, zero_comp, comp_zero]

/-- Derived-category map `NL_{X/S} ⟶ Ω_{X/S}[0]`. -/
def nlToSingleZero (f : X ⟶ S) : relativeNaiveCotangentObj f ⟶ (singleFunctor _ 0).obj (moduleOfDifferentials f) := Q.map (nlChainToSingleZero f)

set_option backward.isDefEq.respectTransparency false in
/-- Degree `0` component formula for `nlChainToSingleZero`. -/
lemma nlChainToSingleZero_f_zero (f : X ⟶ S) :
    (nlChainToSingleZero f).f 0 =
      (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} (siteTop X.carrier) (inverseImageSheaf f) X.sheaf (inverseImageStructureMap f)).f ComplexShape.upIntRelNegOneZero (by decide)).hom ≫
        (canonicalConormalSequence.{u, u, u, u} (siteTop X.carrier) (inverseImageSheaf f) X.sheaf (inverseImageStructureMap f)).g ≫ canonicalConormalX3ToDifferentials f ≫ (singleObjXSelf upC 0 (moduleOfDifferentials f)).inv := by
  dsimp only [nlChainToSingleZero]; refine (HomologicalComplex.mkHomToSingle_f _ _).trans ?_
  have hi : eqToHom (AlgebraicGeometry.RingedSpace.naiveCotangentComplex_X_zero f) =
      (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} (siteTop X.carrier) (inverseImageSheaf f) X.sheaf (inverseImageStructureMap f)).f ComplexShape.upIntRelNegOneZero (by decide)).hom := by simp only [doubleXIso₁]; congr 1
  rw [hi, Category.assoc, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Abstract site-polymorphic chain map `NL(α)|_c ⟶ NL(α)|_{a₁}` induced by `freeAlgebraMapOfSquare`. -/
def sitePresentationBaseMap {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R₁ R₂ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) (c : R₂ ⟶ B)
    (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J R₁ B a₁ E α).hom] [Presheaf.IsLocallySurjective J (presentation J R₂ B c E α).hom]
    (hsq : freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ presentation J R₁ B a₁ E α = presentation J R₂ B c E α ≫ 𝟙 B) :
    presentationNaiveCotangentComplex.{u, u, u, u} J R₂ B c E α ⟶ presentationNaiveCotangentComplex.{u, u, u, u} J R₁ B a₁ E α :=
  let a₁' := freeAlgebraSheafCoefficientMap J R₁ E; let a₂ := freeAlgebraSheafCoefficientMap J R₂ E
  let φ₁ := presentation J R₁ B a₁ E α; let φ₂ := presentation J R₂ B c E α; let ψ := freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)
  have ha : ρ ≫ a₁' = a₂ ≫ ψ := (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)).symm
  have : HasZeroObject (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hasZeroObject_of_hasTerminal_object
  doubleMap upRel (by decide) _ _ (conormalSheafMapOfSquare.{u, u, u, u} J (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B φ₂ φ₁ ψ (𝟙 B) hsq)
    (tensorSheafMapOfSquare.{u, u, u, u} J R₂ R₁ _ _ B B a₂ a₁' φ₂ φ₁ ψ (𝟙 B) ρ hsq ha) (conormalSequence_f_naturality_square.{u, u, u, u} J R₂ R₁ _ _ B B a₂ a₁' φ₂ φ₁ ψ (𝟙 B) ρ hsq ha)

set_option backward.isDefEq.respectTransparency false in
/-- Chain map `NL(α)|_{S'} ⟶ NL(α)|_S` between presented naive cotangent complexes induced by `freeAlgebraBaseMap f t E`. -/
def presentationBaseMap (f : X ⟶ S) (t : S ⟶ S') (E : Functor (Opens X.carrier)ᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X.carrier) X.sheaf)
    [Presheaf.IsLocallySurjective (siteTop X.carrier) (generatorsPresentation f E α).hom] [Presheaf.IsLocallySurjective (siteTop X.carrier) (generatorsPresentation (f ≫ t) E α).hom] : presentationComplex (f ≫ t) E α ⟶ presentationComplex f E α :=
  sitePresentationBaseMap (siteTop X.carrier) (inverseImageBaseRing f) (inverseImageBaseRing (f ≫ t)) X.sheaf (structureRingMap f) (baseInverseImageRingMap f t) (structureRingMap (f ≫ t)) E α
    ((freeAlgebraBaseMap_comp_generatorsPresentation t).trans (Category.comp_id _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Abstract `freeAlgebraMapOfSquare` commutativity with `freeAlgebraMap` and `canonicalFreeAlgebraMapOfSquare`. -/
theorem freeAlgebraMapOfSquare_comp_freeAlgebraMap {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R₁ R₂ B : Sheaf J CommRingCat.{u}) (ρ : R₂ ⟶ R₁)
    (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B) :
    freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ freeAlgebraMap J R₁ E (underlyingPresheaf J B) α =
      freeAlgebraMap J R₂ E (underlyingPresheaf J B) α ≫ canonicalFreeAlgebraMapOfSquare J R₂ R₁ B B ρ (𝟙 B) := by
  refine freeAlgebraSheaf_hom_ext J R₂ _ _ ?_ ?_
  · dsimp only [canonicalFreeAlgebraMapOfSquare]
    rw [← Category.assoc, freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare, Category.assoc, freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap,
      ← Category.assoc, freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap, freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare]
  · dsimp only [canonicalFreeAlgebraMapOfSquare, underlyingPresheafMap]
    rw [Functor.map_comp, Functor.whiskerRight_comp, ← Category.assoc, freeAlgebraSheafVariable_comp_freeAlgebraMapOfSquare, Category.id_comp, freeAlgebraSheafVariable_comp_freeAlgebraMap,
      Functor.map_comp, Functor.whiskerRight_comp, ← Category.assoc, freeAlgebraSheafVariable_comp_freeAlgebraMap, Category.assoc, freeAlgebraSheafVariable_comp_freeAlgebraMapOfSquare]
    have hid : Functor.whiskerRight ((sheafToPresheaf J CommRingCat.{u}).map (𝟙 B)) (forget CommRingCat.{u}) = 𝟙 (underlyingPresheaf J B) := by
      refine NatTrans.ext (funext fun U => ?_)
      rw [Functor.whiskerRight_app, CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id]; all_goals rfl
    rw [hid, Category.id_comp]

/-- Degree `-1` component of `naiveCotangentComplexMapOfBase` via `doubleXIso₀`. -/
lemma naiveCotangentComplexMapOfBase_f_negOne_double {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R₁ R₂ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) [HasZeroObject (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))] :
    (Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl).f (-1) =
      (doubleXIso₀ (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f upRel).hom ≫
        Stacks.SheafOfModules.naiveCotangentConormalMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl ≫
        (doubleXIso₀ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f upRel).inv := by
  have h₁ : eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{u, u, u, u} J R₂ B (ρ ≫ a₁)) =
      (doubleXIso₀ (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f upRel).hom := by dsimp only [upC]; simp only [doubleXIso₀]; congr 1
  have h₂ : eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{u, u, u, u} J R₁ B a₁).symm =
      (doubleXIso₀ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f upRel).inv := by dsimp only [upC]; simp only [doubleXIso₀]; congr 1
  exact (Stacks.SheafOfModules.naiveCotangentComplexMapOfBase_f_negOne.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl).trans (by rw [h₁, h₂]; rfl)

/-- Degree `0` component of `naiveCotangentComplexMapOfBase` via `doubleXIso₁`. -/
lemma naiveCotangentComplexMapOfBase_f_zero_double {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R₁ R₂ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) [HasZeroObject (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))] :
    (Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl).f 0 =
      (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f upRel (by decide)).hom ≫
        Stacks.SheafOfModules.naiveCotangentTensorMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl ≫
        (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f upRel (by decide)).inv := by
  have h₁ : eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_zero.{u, u, u, u} J R₂ B (ρ ≫ a₁)) =
      (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f upRel (by decide)).hom := by dsimp only [upC]; simp only [doubleXIso₁]; congr 1
  have h₂ : eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_zero.{u, u, u, u} J R₁ B a₁).symm =
      (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f upRel (by decide)).inv := by dsimp only [upC]; simp only [doubleXIso₁]; congr 1
  exact (Stacks.SheafOfModules.naiveCotangentComplexMapOfBase_f_zero.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl).trans (by rw [h₁, h₂]; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Degree `-1` compatibility for `presentationBaseMap_comp_comparison_aux`. -/
lemma presentationBaseMap_comp_comparison_negOne {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R₁ R₂ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) [HasZeroObject (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))]
    (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J R₁ B a₁ E α).hom] [Presheaf.IsLocallySurjective J (presentation J R₂ B (ρ ≫ a₁) E α).hom]
    [Presheaf.IsLocallySurjective J (canonicalPresentation J R₁ B a₁).hom] [Presheaf.IsLocallySurjective J (canonicalPresentation J R₂ B (ρ ≫ a₁)).hom]
    (hsq_c : freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ presentation J R₁ B a₁ E α = presentation J R₂ B (ρ ≫ a₁) E α ≫ 𝟙 B)
    (m_r : presentationNaiveCotangentComplex.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α ⟶ presentationNaiveCotangentComplex.{u, u, u, u} J R₁ B a₁ E α)
    (hm_r0 : m_r.f (-1) = (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f upRel).hom ≫ conormalSheafMapOfSquare.{u, u, u, u} J (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (presentation J R₂ B (ρ ≫ a₁) E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) hsq_c ≫ (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel).inv) :
    (m_r ≫ naiveCotangentComplexComparison.{u, u, u, u} J R₁ B a₁ E α).f (-1) = (naiveCotangentComplexComparison.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α ≫ Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl).f (-1) := by
  have hc₁ : (naiveCotangentComplexComparison.{u, u, u, u} J R₁ B a₁ E α).f (-1) = (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel).hom ≫ presentationConormalMap.{u, u, u, u} J R₁ E (underlyingPresheaf J B) α B a₁ α (𝟙 _) (Category.comp_id α) ≫ (doubleXIso₀ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f upRel).inv := by dsimp only [naiveCotangentComplexComparison]; rw [presentationNaiveCotangentComplexMap_f_negOne]; rfl
  have hc₂ : (naiveCotangentComplexComparison.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f (-1) = (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f upRel).hom ≫ presentationConormalMap.{u, u, u, u} J R₂ E (underlyingPresheaf J B) α B (ρ ≫ a₁) α (𝟙 _) (Category.comp_id α) ≫ (doubleXIso₀ (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f upRel).inv := by dsimp only [naiveCotangentComplexComparison]; rw [presentationNaiveCotangentComplexMap_f_negOne]; rfl
  rw [comp_f, comp_f, hm_r0, hc₁, hc₂, naiveCotangentComplexMapOfBase_f_negOne_double]
  refine comp_sandwich_eq (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f upRel) (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel) (doubleXIso₀ (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f upRel) (doubleXIso₀ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f upRel) _ _ _ _ ?_
  refine conormal_hom_ext.{u, u, u, u} (presentation J R₂ B (ρ ≫ a₁) E α) (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).X₁ fun U g => ?_
  have h_fa := freeAlgebraMapOfSquare_comp_freeAlgebraMap J R₁ R₂ B ρ E α
  have e₁ := conormalSheafMapOfSquare_conormalClass.{u, u, u, u} J R₂ R₁ (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (freeAlgebraSheafCoefficientMap J R₂ E) (freeAlgebraSheafCoefficientMap J R₁ E) (presentation J R₂ B (ρ ≫ a₁) E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) hsq_c U g
  have e₂ := conormalSheafMapOfFac_conormalClass.{u, u, u, u} J R₁ B (freeAlgebraSheaf J R₁ E) (freeAlgebraSheaf J R₁ (underlyingPresheaf J B)) (freeAlgebraSheafCoefficientMap J R₁ E) (freeAlgebraSheafCoefficientMap J R₁ (underlyingPresheaf J B)) (presentation J R₁ B a₁ E α) (canonicalPresentation J R₁ B a₁) (freeAlgebraMap J R₁ E (underlyingPresheaf J B) α) (freeAlgebraMap_comp_presentation J R₁ E (underlyingPresheaf J B) α B a₁ α (𝟙 _) (Category.comp_id α)) U ⟨(freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)).hom.app U g, Stacks.Sites.Conormal.kernelIdeal_le_comap_square (presentation J R₂ B (ρ ≫ a₁) E α).hom (presentation J R₁ B a₁ E α).hom (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)).hom (𝟙 B.obj) (Stacks.Sites.Conormal.hom_of_square hsq_c) U g.2⟩
  have e₃ := conormalSheafMapOfFac_conormalClass.{u, u, u, u} J R₂ B (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₂ (underlyingPresheaf J B)) (freeAlgebraSheafCoefficientMap J R₂ E) (freeAlgebraSheafCoefficientMap J R₂ (underlyingPresheaf J B)) (presentation J R₂ B (ρ ≫ a₁) E α) (canonicalPresentation J R₂ B (ρ ≫ a₁)) (freeAlgebraMap J R₂ E (underlyingPresheaf J B) α) (freeAlgebraMap_comp_presentation J R₂ E (underlyingPresheaf J B) α B (ρ ≫ a₁) α (𝟙 _) (Category.comp_id α)) U g
  have e₄ := conormalSheafMapOfSquare_conormalClass.{u, u, u, u} J R₂ R₁ (freeAlgebraSheaf J R₂ (underlyingPresheaf J B)) (freeAlgebraSheaf J R₁ (underlyingPresheaf J B)) B B (freeAlgebraSheafCoefficientMap J R₂ (underlyingPresheaf J B)) (freeAlgebraSheafCoefficientMap J R₁ (underlyingPresheaf J B)) (canonicalPresentation J R₂ B (ρ ≫ a₁)) (canonicalPresentation J R₁ B a₁) (canonicalFreeAlgebraMapOfSquare J R₂ R₁ B B ρ (𝟙 B)) (𝟙 B) (Stacks.SheafOfModules.freeAlgebraMapOfSquare_comp_canonicalPresentation J R₂ R₁ B B (ρ ≫ a₁) a₁ ρ (𝟙 B) (Stacks.SheafOfModules.comp_id_eq_comp_of_fac J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl)) U ⟨(freeAlgebraMap J R₂ E (underlyingPresheaf J B) α).hom.app U g, Stacks.Sites.Conormal.kernelIdeal_le_comap (presentation J R₂ B (ρ ≫ a₁) E α).hom (canonicalPresentation J R₂ B (ρ ≫ a₁)).hom (freeAlgebraMap J R₂ E (underlyingPresheaf J B) α).hom (Stacks.Sites.Conormal.hom_of_comp_eq (freeAlgebraMap_comp_presentation J R₂ E (underlyingPresheaf J B) α B (ρ ≫ a₁) α (𝟙 _) (Category.comp_id α))) U g.2⟩
  exact ((congrArg ((presentationConormalMap.{u, u, u, u} J R₁ E (underlyingPresheaf J B) α B a₁ α (𝟙 _) (Category.comp_id α)).val.app U) e₁).trans e₂).trans (Eq.trans (congrArg (conormalClass.{u, u, u, u} J R₁ (freeAlgebraSheaf J R₁ (underlyingPresheaf J B)) B (freeAlgebraSheafCoefficientMap J R₁ (underlyingPresheaf J B)) (canonicalPresentation J R₁ B a₁) U) (Subtype.ext (by
    change ((freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ freeAlgebraMap J R₁ E (underlyingPresheaf J B) α).hom.app U).hom g.1 = ((freeAlgebraMap J R₂ E (underlyingPresheaf J B) α ≫ canonicalFreeAlgebraMapOfSquare J R₂ R₁ B B ρ (𝟙 B)).hom.app U).hom g.1
    exact congrArg (fun φ : freeAlgebraSheaf J R₂ E ⟶ freeAlgebraSheaf J R₁ (underlyingPresheaf J B) => (φ.hom.app U).hom g.1) h_fa))) ((congrArg ((Stacks.SheafOfModules.naiveCotangentConormalMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl).val.app U) e₃).trans e₄).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Degree `0` compatibility for `presentationBaseMap_comp_comparison_aux`. -/
lemma presentationBaseMap_comp_comparison_zero {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R₁ R₂ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) [HasZeroObject (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))]
    (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J R₁ B a₁ E α).hom] [Presheaf.IsLocallySurjective J (presentation J R₂ B (ρ ≫ a₁) E α).hom]
    [Presheaf.IsLocallySurjective J (canonicalPresentation J R₁ B a₁).hom] [Presheaf.IsLocallySurjective J (canonicalPresentation J R₂ B (ρ ≫ a₁)).hom]
    (hsq_c : freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ presentation J R₁ B a₁ E α = presentation J R₂ B (ρ ≫ a₁) E α ≫ 𝟙 B)
    (ha_c : ρ ≫ freeAlgebraSheafCoefficientMap J R₁ E = freeAlgebraSheafCoefficientMap J R₂ E ≫ freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E))
    (m_r : presentationNaiveCotangentComplex.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α ⟶ presentationNaiveCotangentComplex.{u, u, u, u} J R₁ B a₁ E α)
    (hm_r1 : m_r.f 0 = (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f upRel (by decide)).hom ≫ tensorSheafMapOfSquare.{u, u, u, u} J R₂ R₁ (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (freeAlgebraSheafCoefficientMap J R₂ E) (freeAlgebraSheafCoefficientMap J R₁ E) (presentation J R₂ B (ρ ≫ a₁) E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) ρ hsq_c ha_c ≫ (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel (by decide)).inv) :
    (m_r ≫ naiveCotangentComplexComparison.{u, u, u, u} J R₁ B a₁ E α).f 0 = (naiveCotangentComplexComparison.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α ≫ Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl).f 0 := by
  have hc₁ : (naiveCotangentComplexComparison.{u, u, u, u} J R₁ B a₁ E α).f 0 = (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel (by decide)).hom ≫ presentationTensorMap.{u, u, u, u} J R₁ E (underlyingPresheaf J B) α B a₁ α (𝟙 _) (Category.comp_id α) ≫ (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f upRel (by decide)).inv := by dsimp only [naiveCotangentComplexComparison]; rw [presentationNaiveCotangentComplexMap_f_zero]; rfl
  have hc₂ : (naiveCotangentComplexComparison.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f 0 = (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f upRel (by decide)).hom ≫ presentationTensorMap.{u, u, u, u} J R₂ E (underlyingPresheaf J B) α B (ρ ≫ a₁) α (𝟙 _) (Category.comp_id α) ≫ (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f upRel (by decide)).inv := by dsimp only [naiveCotangentComplexComparison]; rw [presentationNaiveCotangentComplexMap_f_zero]; rfl
  rw [comp_f, comp_f, hm_r1, hc₁, hc₂, naiveCotangentComplexMapOfBase_f_zero_double]
  refine comp_sandwich_eq (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f upRel (by decide)) (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel (by decide)) (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f upRel (by decide)) (doubleXIso₁ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f upRel (by decide)) _ _ _ _ ?_
  refine tensorSheaf_hom_ext.{u, u, u, u} J R₂ (freeAlgebraSheaf J R₂ E) B (freeAlgebraSheafCoefficientMap J R₂ E) (presentation J R₂ B (ρ ≫ a₁) E α) (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).X₂ fun U x => ?_
  have h_fa := freeAlgebraMapOfSquare_comp_freeAlgebraMap J R₁ R₂ B ρ E α
  have e₁ := tensorSheafMapOfSquare_tensorDifferential.{u, u, u, u} J R₂ R₁ (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (freeAlgebraSheafCoefficientMap J R₂ E) (freeAlgebraSheafCoefficientMap J R₁ E) (presentation J R₂ B (ρ ≫ a₁) E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) ρ hsq_c ha_c U x
  have e₂ := tensorSheafMapOfFac_tensorDifferential.{u, u, u, u} J R₁ B (freeAlgebraSheaf J R₁ E) (freeAlgebraSheaf J R₁ (underlyingPresheaf J B)) (freeAlgebraSheafCoefficientMap J R₁ E) (freeAlgebraSheafCoefficientMap J R₁ (underlyingPresheaf J B)) (presentation J R₁ B a₁ E α) (canonicalPresentation J R₁ B a₁) (freeAlgebraMap J R₁ E (underlyingPresheaf J B) α) (freeAlgebraMap_comp_presentation J R₁ E (underlyingPresheaf J B) α B a₁ α (𝟙 _) (Category.comp_id α)) (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap J R₁ E (underlyingPresheaf J B) α) U ((freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)).hom.app U x)
  have e₃ := tensorSheafMapOfFac_tensorDifferential.{u, u, u, u} J R₂ B (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₂ (underlyingPresheaf J B)) (freeAlgebraSheafCoefficientMap J R₂ E) (freeAlgebraSheafCoefficientMap J R₂ (underlyingPresheaf J B)) (presentation J R₂ B (ρ ≫ a₁) E α) (canonicalPresentation J R₂ B (ρ ≫ a₁)) (freeAlgebraMap J R₂ E (underlyingPresheaf J B) α) (freeAlgebraMap_comp_presentation J R₂ E (underlyingPresheaf J B) α B (ρ ≫ a₁) α (𝟙 _) (Category.comp_id α)) (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMap J R₂ E (underlyingPresheaf J B) α) U x
  have e₄ := tensorSheafMapOfSquare_tensorDifferential.{u, u, u, u} J R₂ R₁ (freeAlgebraSheaf J R₂ (underlyingPresheaf J B)) (freeAlgebraSheaf J R₁ (underlyingPresheaf J B)) B B (freeAlgebraSheafCoefficientMap J R₂ (underlyingPresheaf J B)) (freeAlgebraSheafCoefficientMap J R₁ (underlyingPresheaf J B)) (canonicalPresentation J R₂ B (ρ ≫ a₁)) (canonicalPresentation J R₁ B a₁) (canonicalFreeAlgebraMapOfSquare J R₂ R₁ B B ρ (𝟙 B)) (𝟙 B) ρ (Stacks.SheafOfModules.freeAlgebraMapOfSquare_comp_canonicalPresentation J R₂ R₁ B B (ρ ≫ a₁) a₁ ρ (𝟙 B) (Stacks.SheafOfModules.comp_id_eq_comp_of_fac J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl)) (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare J R₂ R₁ (underlyingPresheaf J B) (underlyingPresheaf J B) ρ (underlyingPresheafMap J B B (𝟙 B))).symm U ((freeAlgebraMap J R₂ E (underlyingPresheaf J B) α).hom.app U x)
  exact ((congrArg ((presentationTensorMap.{u, u, u, u} J R₁ E (underlyingPresheaf J B) α B a₁ α (𝟙 _) (Category.comp_id α)).val.app U) e₁).trans e₂).trans (Eq.trans (congrArg (tensorDifferential.{u, u, u, u} J R₁ (freeAlgebraSheaf J R₁ (underlyingPresheaf J B)) B (freeAlgebraSheafCoefficientMap J R₁ (underlyingPresheaf J B)) (canonicalPresentation J R₁ B a₁) U) (by
    change ((freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ freeAlgebraMap J R₁ E (underlyingPresheaf J B) α).hom.app U).hom x = ((freeAlgebraMap J R₂ E (underlyingPresheaf J B) α ≫ canonicalFreeAlgebraMapOfSquare J R₂ R₁ B B ρ (𝟙 B)).hom.app U).hom x
    exact congrArg (fun φ : freeAlgebraSheaf J R₂ E ⟶ freeAlgebraSheaf J R₁ (underlyingPresheaf J B) => (φ.hom.app U).hom x) h_fa)) ((congrArg ((Stacks.SheafOfModules.naiveCotangentTensorMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl).val.app U) e₃).trans e₄).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Helper: comparing a map of presented naive cotangent complexes through `naiveCotangentComplexComparison` and `naiveCotangentComplexMapOfBase` over an abstract site. -/
theorem presentationBaseMap_comp_comparison_aux {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) [HasWeakSheafify J CommRingCat.{u}]
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] (R₁ R₂ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁)
    [HasZeroObject (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))] (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J R₁ B a₁ E α).hom] [Presheaf.IsLocallySurjective J (presentation J R₂ B (ρ ≫ a₁) E α).hom]
    [Presheaf.IsLocallySurjective J (canonicalPresentation J R₁ B a₁).hom] [Presheaf.IsLocallySurjective J (canonicalPresentation J R₂ B (ρ ≫ a₁)).hom]
    (hsq_c : freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ presentation J R₁ B a₁ E α = presentation J R₂ B (ρ ≫ a₁) E α ≫ 𝟙 B) (ha_c : ρ ≫ freeAlgebraSheafCoefficientMap J R₁ E = freeAlgebraSheafCoefficientMap J R₂ E ≫ freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E))
    (m_r : presentationNaiveCotangentComplex.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α ⟶ presentationNaiveCotangentComplex.{u, u, u, u} J R₁ B a₁ E α)
    (hm_r0 : m_r.f (-1) = (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f upRel).hom ≫ conormalSheafMapOfSquare.{u, u, u, u} J (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (presentation J R₂ B (ρ ≫ a₁) E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) hsq_c ≫ (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel).inv)
    (hm_r1 : m_r.f 0 = (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α).f upRel (by decide)).hom ≫ tensorSheafMapOfSquare.{u, u, u, u} J R₂ R₁ (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (freeAlgebraSheafCoefficientMap J R₂ E) (freeAlgebraSheafCoefficientMap J R₁ E) (presentation J R₂ B (ρ ≫ a₁) E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) ρ hsq_c ha_c ≫ (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel (by decide)).inv) :
    m_r ≫ naiveCotangentComplexComparison.{u, u, u, u} J R₁ B a₁ E α = naiveCotangentComplexComparison.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α ≫ Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl := by
  apply HomologicalComplex.hom_ext; intro i; by_cases hi1 : i = -1
  · subst hi1; exact presentationBaseMap_comp_comparison_negOne J R₁ R₂ B a₁ ρ E α hsq_c m_r hm_r0
  · by_cases hi0 : i = 0
    · subst hi0; exact presentationBaseMap_comp_comparison_zero J R₁ R₂ B a₁ ρ E α hsq_c ha_c m_r hm_r1
    · exact (Stacks.SheafOfModules.presentationNaiveCotangentComplex_isZero_X.{u, u, u, u} J R₂ B (ρ ≫ a₁) E α i hi1 hi0).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- Version of `presentationBaseMap_comp_comparison_aux` with an arbitrary composite ring map `c` equal to `ρ ≫ a₁`. -/
theorem presentationBaseMap_comp_comparison_of_eq {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) [HasWeakSheafify J CommRingCat.{u}]
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] (R₁ R₂ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) (c : R₂ ⟶ B) (hc : ρ ≫ a₁ = c)
    [HasZeroObject (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))] (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J R₁ B a₁ E α).hom] [Presheaf.IsLocallySurjective J (presentation J R₂ B c E α).hom]
    [Presheaf.IsLocallySurjective J (canonicalPresentation J R₁ B a₁).hom] [Presheaf.IsLocallySurjective J (canonicalPresentation J R₂ B c).hom]
    (hsq_c : freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ presentation J R₁ B a₁ E α = presentation J R₂ B c E α ≫ 𝟙 B) (ha_c : ρ ≫ freeAlgebraSheafCoefficientMap J R₁ E = freeAlgebraSheafCoefficientMap J R₂ E ≫ freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E))
    (m_r : presentationNaiveCotangentComplex.{u, u, u, u} J R₂ B c E α ⟶ presentationNaiveCotangentComplex.{u, u, u, u} J R₁ B a₁ E α)
    (hm_r0 : m_r.f (-1) = (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₂ B c E α).f upRel).hom ≫ conormalSheafMapOfSquare.{u, u, u, u} J (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (presentation J R₂ B c E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) hsq_c ≫ (doubleXIso₀ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel).inv)
    (hm_r1 : m_r.f 0 = (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₂ B c E α).f upRel (by decide)).hom ≫ tensorSheafMapOfSquare.{u, u, u, u} J R₂ R₁ (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (freeAlgebraSheafCoefficientMap J R₂ E) (freeAlgebraSheafCoefficientMap J R₁ E) (presentation J R₂ B c E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) ρ hsq_c ha_c ≫ (doubleXIso₁ (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f upRel (by decide)).inv) :
    m_r ≫ naiveCotangentComplexComparison.{u, u, u, u} J R₁ B a₁ E α = naiveCotangentComplexComparison.{u, u, u, u} J R₂ B c E α ≫ eqToHom (congrArg (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R₂ B) hc.symm) ≫ Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl := by
  subst hc; rw [eqToHom_refl, Category.id_comp]; exact presentationBaseMap_comp_comparison_aux J R₁ R₂ B a₁ ρ E α hsq_c ha_c m_r hm_r0 hm_r1

set_option backward.isDefEq.respectTransparency false in
/-- Comparison compatibility for `sitePresentationBaseMap` over an abstract site. -/
theorem sitePresentationBaseMap_comp_comparison {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R₁ R₂ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) (c : R₂ ⟶ B) (hc : ρ ≫ a₁ = c) [HasZeroObject (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))]
    (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J R₁ B a₁ E α).hom] [Presheaf.IsLocallySurjective J (presentation J R₂ B c E α).hom]
    [Presheaf.IsLocallySurjective J (canonicalPresentation J R₁ B a₁).hom] [Presheaf.IsLocallySurjective J (canonicalPresentation J R₂ B c).hom]
    (hsq_c : freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ presentation J R₁ B a₁ E α = presentation J R₂ B c E α ≫ 𝟙 B) :
    sitePresentationBaseMap J R₁ R₂ B a₁ ρ c E α hsq_c ≫ naiveCotangentComplexComparison.{u, u, u, u} J R₁ B a₁ E α =
      naiveCotangentComplexComparison.{u, u, u, u} J R₂ B c E α ≫ eqToHom (congrArg (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R₂ B) hc.symm) ≫ Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ a₁ ρ rfl := by
  let hcomm := conormalSequence_f_naturality_square.{u, u, u, u} J R₂ R₁ (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (freeAlgebraSheafCoefficientMap J R₂ E) (freeAlgebraSheafCoefficientMap J R₁ E) (presentation J R₂ B c E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) ρ hsq_c (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)).symm
  exact presentationBaseMap_comp_comparison_of_eq J R₁ R₂ B a₁ ρ c hc E α hsq_c (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)).symm
    (sitePresentationBaseMap J R₁ R₂ B a₁ ρ c E α hsq_c) (doubleMap_f₀ upRel (by decide) _ _ _ _ hcomm) (doubleMap_f₁ upRel (by decide) _ _ _ _ hcomm)

set_option backward.isDefEq.respectTransparency false in
/-- Projection naturality of `sitePresentationBaseMap` onto the shifted conormal sheaf over an abstract site. -/
theorem sitePresentationBaseMap_proj {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (R₁ R₂ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) (c : R₂ ⟶ B)
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))]
    (E : Functor Cᵒᵖ (Type u)) (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (presentation J R₁ B a₁ E α).hom] [Presheaf.IsLocallySurjective J (presentation J R₂ B c E α).hom]
    (hsq_c : freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E) ≫ presentation J R₁ B a₁ E α = presentation J R₂ B c E α ≫ 𝟙 B) :
    Q.map (sitePresentationBaseMap J R₁ R₂ B a₁ ρ c E α hsq_c) ≫ (NaiveCotangentTwoTerm.ofDoubleNegOne (presentationConormalSequence.{u, u, u, u} J R₁ B a₁ E α).f).proj =
      (NaiveCotangentTwoTerm.ofDoubleNegOne (presentationConormalSequence.{u, u, u, u} J R₂ B c E α).f).proj ≫
        ((singleFunctor _ 0).map (conormalSheafMapOfSquare.{u, u, u, u} J (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (presentation J R₂ B c E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) hsq_c))⟦(1 : ℤ)⟧' := by
  let hcomm := conormalSequence_f_naturality_square.{u, u, u, u} J R₂ R₁ (freeAlgebraSheaf J R₂ E) (freeAlgebraSheaf J R₁ E) B B (freeAlgebraSheafCoefficientMap J R₂ E) (freeAlgebraSheafCoefficientMap J R₁ E) (presentation J R₂ B c E α) (presentation J R₁ B a₁ E α) (freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)) (𝟙 B) ρ hsq_c (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare J R₂ R₁ E E ρ (𝟙 E)).symm
  exact doubleProjQ_naturality _ _ upRel (by decide) _ _ (sitePresentationBaseMap J R₁ R₂ B a₁ ρ c E α hsq_c) (doubleMap_f₀ upRel (by decide) _ _ _ _ hcomm) (doubleMap_f₁ upRel (by decide) _ _ _ _ hcomm)

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `P.conormalToIdeal` under base-restriction map `conormalSheafMapOfSquare`. -/
lemma presentedSquareZero_conormalMap_comp_conormalToIdeal (f : X ⟶ S) (t : S ⟶ S') {G : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf (J := siteTop X.carrier) X.sheaf)}
    {E : Functor (Opens X.carrier)ᵒᵖ (Type u)} {α : E ⟶ underlyingPresheaf (siteTop X.carrier) X.sheaf}
    [Presheaf.IsLocallySurjective (siteTop X.carrier) (generatorsPresentation f E α).hom] [Presheaf.IsLocallySurjective (siteTop X.carrier) (generatorsPresentation (f ≫ t) E α).hom]
    (P : AlgebraicGeometry.RingedSpaceThickening.PresentedSquareZeroExtension f G E α) (hsq : freeAlgebraBaseMap f t E ≫ generatorsPresentation f E α = generatorsPresentation (f ≫ t) E α ≫ 𝟙 X.sheaf) :
    conormalSheafMapOfSquare.{u, u, u, u} (siteTop X.carrier) (presFree (inverseImageBaseRing (f ≫ t)) E) (presFree (inverseImageBaseRing f) E)
        X.sheaf X.sheaf (generatorsPresentation (f ≫ t) E α) (generatorsPresentation f E α) (freeAlgebraBaseMap f t E) (𝟙 X.sheaf) hsq ≫ P.conormalToIdeal = (P.restrictBase t).conormalToIdeal := by
  let J := siteTop X.carrier; let R₁ := inverseImageBaseRing f; let R₂ := inverseImageBaseRing (f ≫ t); refine conormal_hom_ext.{u, u, u, u} (generatorsPresentation (f ≫ t) E α) G fun U g => ?_
  have e₁ := conormalSheafMapOfSquare_conormalClass.{u, u, u, u} J R₂ R₁ (presFree R₂ E) (presFree R₁ E) X.sheaf X.sheaf
    (presCoeff R₂ E) (presCoeff R₁ E) (generatorsPresentation (f ≫ t) E α) (generatorsPresentation f E α) (freeAlgebraBaseMap f t E) (𝟙 X.sheaf) hsq U g
  let g' : ↥(kernelIdeal (generatorsPresentation f E α).hom U) := ⟨(freeAlgebraBaseMap f t E).hom.app U g.1,
    Stacks.Sites.Conormal.kernelIdeal_le_comap_square (generatorsPresentation (f ≫ t) E α).hom (generatorsPresentation f E α).hom (freeAlgebraBaseMap f t E).hom (𝟙 X.sheaf.obj)
      (Stacks.Sites.Conormal.hom_of_square hsq) U g.2⟩
  exact (congrArg (P.conormalToIdeal.val.app U) e₁).trans ((conormalDesc_toAssociatedModule.{u, u, u, u} (generatorsPresentation f E α) G P.idealRestriction U g').trans
    ((idealRestriction_restrictBase_app t P U g).symm.trans (conormalDesc_toAssociatedModule.{u, u, u, u} (generatorsPresentation (f ≫ t) E α) G (P.restrictBase t).idealRestriction U g).symm))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of `Ext¹` classes along `t : S ⟶ S'` equals precomposition with `relativeNaiveCotangentObjMap f t`. -/
theorem restrictBaseExtClass_eq_comp_relativeNaive (f : X ⟶ S) (t : S ⟶ S')
    {G : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf (J := siteTop X.carrier) X.sheaf)} (ζ : relativeObj f ⟶ shiftedSingleObj G) :
    restrictBaseExtClass t ζ = relativeNaiveCotangentObjMap f t ≫ ζ := by
  let P := (exists_ideal_bijective_extClass_eq (f := f) (G := G) ζ).choose; have hP_ext : P.toPresented.extClass = ζ := (exists_ideal_bijective_extClass_eq (f := f) (G := G) ζ).choose_spec.2
  have hres_def : restrictBaseExtClass t ζ = (P.restrictBase t).toPresented.extClass := rfl
  let J := siteTop X.carrier; let E := P.generators; let α := P.generatorsMap; let m_res := presentationBaseMap f t E α
  let R₁ := inverseImageBaseRing f; let R₂ := inverseImageBaseRing (f ≫ t); let a₁ := structureRingMap f; let ρ := baseInverseImageRingMap f t
  let cmp_f := naiveCotangentComplexComparison.{u, u, u, u} J R₁ X.sheaf a₁ E α; let cmp_ft := naiveCotangentComplexComparison.{u, u, u, u} J R₂ X.sheaf (structureRingMap (f ≫ t)) E α; let cmp_mid := naiveCotangentCompComplexMap f t
  have hsq_chain : freeAlgebraBaseMap f t E ≫ generatorsPresentation f E α = generatorsPresentation (f ≫ t) E α ≫ 𝟙 X.sheaf := (freeAlgebraBaseMap_comp_generatorsPresentation t).trans (Category.comp_id _).symm
  have h_mid : cmp_mid = eqToHom (congrArg (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R₂ X.sheaf) (baseInverseImageRingMap_comp f t).symm) ≫
      Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} J R₂ X.sheaf (ρ ≫ a₁) R₁ a₁ ρ rfl := by
    dsimp only [cmp_mid, naiveCotangentCompComplexMap, spaceRelativeNaiveCotangentComplexMap, relativeNaiveCotangentComplexMap]; rfl
  have h_chain : m_res ≫ cmp_f = cmp_ft ≫ cmp_mid := by
    rw [h_mid]; exact sitePresentationBaseMap_comp_comparison J R₁ R₂ X.sheaf a₁ ρ (structureRingMap (f ≫ t)) (baseInverseImageRingMap_comp f t) E α hsq_chain
  let conMap := conormalSheafMapOfSquare.{u, u, u, u} J (presFree R₂ E) (presFree R₁ E) X.sheaf X.sheaf (generatorsPresentation (f ≫ t) E α) (generatorsPresentation f E α) (freeAlgebraBaseMap f t E) (𝟙 X.sheaf) hsq_chain
  have h_conormal : conMap ≫ P.toPresented.conormalToIdeal = (P.toPresented.restrictBase t).conormalToIdeal := presentedSquareZero_conormalMap_comp_conormalToIdeal f t P.toPresented hsq_chain
  have h_proj : Q.map m_res ≫ (twoTerm f E α).proj = (twoTerm (f ≫ t) E α).proj ≫ ((singleFunctor _ 0).map conMap)⟦(1 : ℤ)⟧' :=
    sitePresentationBaseMap_proj J R₁ R₂ X.sheaf a₁ ρ (structureRingMap (f ≫ t)) E α hsq_chain
  have h_pres : Q.map m_res ≫ P.toPresented.presentedExtClass = (P.restrictBase t).toPresented.presentedExtClass := by
    dsimp only [presentedExtClass, NaiveCotangentTwoTerm.conormalExtClass]; rw [← Category.assoc, h_proj, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h_conormal]; rfl
  have h_cmp_iso : (naiveCotangentIso (f ≫ t) E α).inv ≫ Q.map m_res = relativeNaiveCotangentObjMap f t ≫ (naiveCotangentIso f E α).inv := by
    apply iso_inv_comp_eq_of_hom_comp; change Q.map m_res ≫ Q.map cmp_f = Q.map cmp_ft ≫ Q.map cmp_mid; rw [← Functor.map_comp, ← Functor.map_comp, h_chain]
  rw [hres_def, ← hP_ext, extClass, extClass, ← h_pres, ← Category.assoc]
  exact (congrArg (· ≫ P.toPresented.presentedExtClass) h_cmp_iso).trans (Category.assoc _ _ _)
end

section
set_option backward.isDefEq.respectTransparency false in
/-- Generic homology computation at degree `0` for `Q.map g` into a single complex. -/
theorem homologyFunctor_zero_Q_map_toSingle {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [Abelian 𝒜]
    [HasDerivedCategory.{u + 1} 𝒜] {K : CochainComplex 𝒜 ℤ} {Ω : 𝒜}
    (g : K ⟶ (HomologicalComplex.single 𝒜 upC 0).obj Ω) :
    (homologyFunctor 𝒜 0).map (Q.map g) =
      (homologyFunctorFactors 𝒜 0).hom.app K ≫
        (homologyMap g 0 ≫ (singleObjHomologySelfIso upC 0 Ω).hom) ≫
        (singleFunctorCompHomologyFunctorIso 𝒜 0).inv.app Ω := by
  let ε := singleFunctorCompHomologyFunctorIso 𝒜 0
  have hev : ((SingleFunctors.evaluation 𝒜 (DerivedCategory 𝒜) 0).mapIso (singleFunctorsPostcompQIso 𝒜)).hom = 𝟙 _ := by rw [singleFunctorsPostcompQIso, Functor.mapIso_refl, Iso.refl_hom]
  have hsingle : ε.hom.app Ω = (homologyFunctorFactors 𝒜 0).hom.app ((HomologicalComplex.single 𝒜 upC 0).obj Ω) ≫ (HomologicalComplex.homologyFunctorSingleIso 𝒜 (ComplexShape.up ℤ) 0).hom.app Ω := by
    dsimp only [upC, ε, singleFunctorCompHomologyFunctorIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
    rw [hev, NatTrans.id_app, CategoryTheory.Functor.map_id]; exact (Category.id_comp _).trans (by rw [Functor.associator_hom_app]; exact Category.id_comp _)
  have hsingle' : ε.hom.app Ω = (homologyFunctorFactors 𝒜 0).hom.app ((HomologicalComplex.single 𝒜 upC 0).obj Ω) ≫ (singleObjHomologySelfIso upC 0 Ω).hom := by rw [hsingle, homologyFunctorSingleIso_hom_app]
  have h_inv_hf : (singleObjHomologySelfIso upC 0 Ω).hom ≫ ε.inv.app Ω ≫ (homologyFunctorFactors 𝒜 0).hom.app ((HomologicalComplex.single 𝒜 upC 0).obj Ω) = 𝟙 _ := by
    rw [← cancel_mono (singleObjHomologySelfIso upC 0 Ω).hom, Category.id_comp, Category.assoc, Category.assoc, ← hsingle', Iso.inv_hom_id_app]; dsimp only [Functor.id_obj]; rw [Category.comp_id]
  rw [← cancel_mono ((homologyFunctorFactors 𝒜 0).hom.app ((HomologicalComplex.single 𝒜 upC 0).obj Ω)), homologyFunctorFactors_hom_naturality]
  have hr : ((homologyFunctorFactors 𝒜 0).hom.app K ≫ (homologyMap g 0 ≫ (singleObjHomologySelfIso upC 0 Ω).hom) ≫ (singleFunctorCompHomologyFunctorIso 𝒜 0).inv.app Ω) ≫
      (homologyFunctorFactors 𝒜 0).hom.app ((HomologicalComplex.single 𝒜 upC 0).obj Ω) = (homologyFunctorFactors 𝒜 0).hom.app K ≫ homologyMap g 0 ≫ ((singleObjHomologySelfIso upC 0 Ω).hom ≫
        (singleFunctorCompHomologyFunctorIso 𝒜 0).inv.app Ω ≫ (homologyFunctorFactors 𝒜 0).hom.app ((HomologicalComplex.single 𝒜 upC 0).obj Ω)) := by rw [Category.assoc, Category.assoc, Category.assoc]
  dsimp only [ε] at h_inv_hf; rw [hr, h_inv_hf, Category.comp_id]

/-- Evaluating `ψ ∘ g ∘ naiveTensorIso.hom` on `tensorDifferentialSections` reduces to `d (augSections)` given `ψ ∘ quotientDifferential = d ∘ canonicalPresentation`. -/
theorem site_eval_naiveTensorIso {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) [HasSheafify J CommRingCat.{u}] [HasWeakSheafify J CommRingCat.{u}]
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) [Presheaf.IsLocallySurjective J (canonicalPresentation J R B a).hom]
    {Ω₀ : CategoryTheory.Sheaf.targetModules J B} (ψ : (canonicalConormalSequence.{u, u, u, u} J R B a).X₃ ⟶ Ω₀) (U : Cᵒᵖ) (d : B.obj.obj U → Ω₀.val.obj U)
    (hψ : ∀ x : (freeAlgebraSheaf J R (underlyingPresheaf J B)).obj.obj U, (ψ.val.app U).hom (quotientDifferential.{u, u, u, u} J R (freeAlgebraSheaf J R (underlyingPresheaf J B)) B (freeAlgebraSheafCoefficientMap J R (underlyingPresheaf J B)) (canonicalPresentation J R B a) U (Ideal.Quotient.mk _ x)) = d (((canonicalPresentation J R B a).hom.app U).hom x))
    (p : (CategoryTheory.Sheaf.resolutionTerm.{u, u, u} J a (op (SimplexCategory.mk 0))).obj.obj U) :
    (ψ.val.app U).hom (((canonicalConormalSequence.{u, u, u, u} J R B a).g.val.app U).hom (((naiveTensorIso.{u, u, u} J a).hom.val.app U).hom (CategoryTheory.Sheaf.tensorDifferentialSections.{u, u, u} J a U p))) =
      d (CategoryTheory.Sheaf.augSections.{u, u, u} J a U p) := by
  have ht := congrArg (fun x => (ψ.val.app U).hom (((canonicalConormalSequence.{u, u, u, u} J R B a).g.val.app U).hom x)) (tensorSheafMapOfFac_tensorDifferential.{u, u, u, u} J R B _ _ _ _ _ _ (resolutionZeroIsoFreeAlgebra.{u, u, u} J a).hom (resolutionZeroIsoFreeAlgebra_hom_comp_canonicalPresentation.{u, u, u} J a) (resolutionBase_comp_resolutionZeroIsoFreeAlgebra_hom.{u, u, u} J a) U p)
  have hg := congrArg (ψ.val.app U).hom (conormalSequence_g_differential.{u, u, u, u} J R _ B (freeAlgebraSheafCoefficientMap J R (underlyingPresheaf J B)) (canonicalPresentation J R B a) U ((resolutionZeroIsoFreeAlgebra.{u, u, u} J a).hom.hom.app U p))
  have hφ := congrArg d (congrArg (fun t : CategoryTheory.Sheaf.resolutionTerm.{u, u, u} J a (op (SimplexCategory.mk 0)) ⟶ B => (t.hom.app U).hom p) (resolutionZeroIsoFreeAlgebra_hom_comp_canonicalPresentation.{u, u, u} J a))
  exact ht.trans (hg.trans ((hψ _).trans hφ))

/-- Universal derivation compatibility for maps factoring through `canonicalNaiveComparison ≫ m` over an abstract site. -/
theorem site_cotangentComplex_homologyZero_derivation {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) [HasSheafify J CommRingCat.{u}] [HasWeakSheafify J CommRingCat.{u}]
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] (R B : Sheaf J CommRingCat.{u}) (a : R ⟶ B) [Presheaf.IsLocallySurjective J (canonicalPresentation J R B a).hom]
    {Ω₀ : CategoryTheory.Sheaf.targetModules J B} (ψ : (canonicalConormalSequence.{u, u, u, u} J R B a).X₃ ⟶ Ω₀)
    (m : Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R B a ⟶ (HomologicalComplex.single (CategoryTheory.Sheaf.targetModules J B) upC 0).obj Ω₀)
    (hm0 : m.f 0 = (doubleXIso₁ (C := CategoryTheory.Sheaf.targetModules J B) (canonicalConormalSequence.{u, u, u, u} J R B a).f upRel (by decide)).hom ≫ (canonicalConormalSequence.{u, u, u, u} J R B a).g ≫ ψ ≫ (singleObjXSelf upC 0 Ω₀).inv)
    (D : PresheafOfModulesOfCommRing.Derivation' Ω₀.val a.hom)
    (hψ : ∀ (U : Cᵒᵖ) (x : (freeAlgebraSheaf J R (underlyingPresheaf J B)).obj.obj U), (ψ.val.app U).hom (quotientDifferential.{u, u, u, u} J R (freeAlgebraSheaf J R (underlyingPresheaf J B)) B (freeAlgebraSheafCoefficientMap J R (underlyingPresheaf J B)) (canonicalPresentation J R B a) U (Ideal.Quotient.mk _ x)) = D.d (((canonicalPresentation J R B a).hom.app U).hom x)) :
    let φ_comp : (CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J a).homology 0 ⟶ Ω₀ := homologyMap (CategoryTheory.Sheaf.canonicalNaiveComparison.{u, u, u} J a ≫ m) 0 ≫ (singleObjHomologySelfIso upC 0 Ω₀).hom
    (CategoryTheory.Sheaf.homologyZeroDerivation.{u, u, u} J a).postcomp φ_comp.val = D := by
  intro φ_comp
  have hc0 : (CategoryTheory.Sheaf.canonicalNaiveComparison.{u, u, u} J a).f 0 = (cotangentComplex_degreeIso.{u, u, u} J a 0).hom ≫ naiveComparisonZero.{u, u, u} J a ≫ (naiveTensorIso.{u, u, u} J a).hom ≫ (doubleXIso₁ (C := CategoryTheory.Sheaf.targetModules J B) (canonicalConormalSequence.{u, u, u, u} J R B a).f upRel (by decide)).inv := by
    have h1 : CategoryTheory.Sheaf.canonicalNaiveComparison.{u, u, u} J a = naiveComparison.{u, u, u} J a ≫ (naiveCotangentComplexIsoCanonical.{u, u, u} J a).hom := rfl
    have hxi : (CategoryTheory.Sheaf.naiveCotangentComplexXZeroIso.{u, u, u} J a).inv = (doubleXIso₁ (C := CategoryTheory.Sheaf.targetModules J B) (CategoryTheory.Sheaf.naiveSequence.{u, u, u} J a).f upRel (by decide)).inv := rfl
    have h2 : (naiveCotangentComplexIsoCanonical.{u, u, u} J a).hom.f 0 = (doubleXIso₁ (C := CategoryTheory.Sheaf.targetModules J B) (CategoryTheory.Sheaf.naiveSequence.{u, u, u} J a).f upRel (by decide)).hom ≫ (naiveTensorIso.{u, u, u} J a).hom ≫ (doubleXIso₁ (C := CategoryTheory.Sheaf.targetModules J B) (canonicalConormalSequence.{u, u, u, u} J R B a).f upRel (by decide)).inv :=
      doubleMap_f₁ (C := CategoryTheory.Sheaf.targetModules J B) upRel (by decide) _ _ _ _ (CategoryTheory.Sheaf.naiveSequence_f_comp_naiveTensorIso_hom.{u, u, u} J a)
    rw [h1, comp_f, naiveComparison_f_zero.{u, u, u}, hxi, h2]; exact comp_assoc_iso_cancel _ _ _ _ _
  have hnat_ι : homologyMap (CategoryTheory.Sheaf.canonicalNaiveComparison.{u, u, u} J a ≫ m) 0 ≫ ((HomologicalComplex.single _ upC 0).obj Ω₀).homologyι 0 = (CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J a).homologyι 0 ≫ HomologicalComplex.opcyclesMap (CategoryTheory.Sheaf.canonicalNaiveComparison.{u, u, u} J a ≫ m) 0 := HomologicalComplex.homologyι_naturality _ 0
  have h_op : (homologyZeroIsoOpcycles.{u, u, u} J a).inv ≫ homologyMap (CategoryTheory.Sheaf.canonicalNaiveComparison.{u, u, u} J a ≫ m) 0 ≫ (singleObjHomologySelfIso upC 0 Ω₀).hom = HomologicalComplex.opcyclesMap (CategoryTheory.Sheaf.canonicalNaiveComparison.{u, u, u} J a ≫ m) 0 ≫ (singleObjOpcyclesSelfIso upC 0 Ω₀).inv := by
    rw [← homologyι_singleObjOpcyclesSelfIso_inv upC 0 Ω₀, ← Category.assoc _ _ (singleObjOpcyclesSelfIso upC 0 Ω₀).inv, hnat_ι, ← Category.assoc (homologyZeroIsoOpcycles.{u, u, u} J a).inv, ← Category.assoc (homologyZeroIsoOpcycles.{u, u, u} J a).inv ((CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J a).homologyι 0), show (CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J a).homologyι 0 = (homologyZeroIsoOpcycles.{u, u, u} J a).hom from rfl, (homologyZeroIsoOpcycles.{u, u, u} J a).inv_hom_id, Category.id_comp]
  have hproj_comp : homologyZeroProj.{u, u, u} J a ≫ φ_comp = naiveComparisonZero.{u, u, u} J a ≫ (naiveTensorIso.{u, u, u} J a).hom ≫ (canonicalConormalSequence.{u, u, u, u} J R B a).g ≫ ψ := by
    dsimp only [φ_comp, homologyZeroProj]; rw [Category.assoc, Category.assoc, h_op, p_opcyclesMap_assoc, pOpcycles_singleObjOpcyclesSelfIso_inv, comp_f, hc0, hm0]
    exact iso_inv_comp_middle_comp_iso_hom (cotangentComplex_degreeIso.{u, u, u} J a 0) (doubleXIso₁ _ upRel (by decide)) (singleObjXSelf upC 0 Ω₀) (naiveComparisonZero.{u, u, u} J a) (naiveTensorIso.{u, u, u} J a).hom (canonicalConormalSequence.{u, u, u, u} J R B a).g ψ
  apply derivation_ext_of_aug J a; intro U p
  have h0 : ((CategoryTheory.Sheaf.homologyZeroDerivation.{u, u, u} J a).postcomp φ_comp.val).d (CategoryTheory.Sheaf.augSections.{u, u, u} J a U p) = ((cotangentSimplicialModule.{u, u, u} J a).derivationEquiv (op (SimplexCategory.mk 0)) Ω₀ (((naiveComparisonZero.{u, u, u} J a ≫ (naiveTensorIso.{u, u, u} J a).hom) ≫ (canonicalConormalSequence.{u, u, u, u} J R B a).g) ≫ ψ)).d p :=
    (postcomp_homologyZeroDerivation_aug.{u, u, u} J a φ_comp U p).trans (congrArg (fun k => ((cotangentSimplicialModule.{u, u, u} J a).derivationEquiv (op (SimplexCategory.mk 0)) Ω₀ k).d p) (hproj_comp.trans (by rw [Category.assoc, Category.assoc])))
  have h1 := congrArg (fun d0 => d0.d p) ((cotangentSimplicialModule.{u, u, u} J a).naturality (op (SimplexCategory.mk 0)) ((naiveComparisonZero.{u, u, u} J a ≫ (naiveTensorIso.{u, u, u} J a).hom) ≫ (canonicalConormalSequence.{u, u, u, u} J R B a).g) ψ)
  have h2 := congrArg (ψ.val.app U) (congrArg (fun d0 => d0.d p) ((cotangentSimplicialModule.{u, u, u} J a).naturality (op (SimplexCategory.mk 0)) (naiveComparisonZero.{u, u, u} J a ≫ (naiveTensorIso.{u, u, u} J a).hom) (canonicalConormalSequence.{u, u, u, u} J R B a).g))
  have h3 := congrArg (fun x => ψ.val.app U ((canonicalConormalSequence.{u, u, u, u} J R B a).g.val.app U x)) (congrArg (fun d0 => d0.d p) ((cotangentSimplicialModule.{u, u, u} J a).naturality (op (SimplexCategory.mk 0)) (naiveComparisonZero.{u, u, u} J a) (naiveTensorIso.{u, u, u} J a).hom))
  have h4 := congrArg (fun x => ψ.val.app U ((canonicalConormalSequence.{u, u, u, u} J R B a).g.val.app U ((naiveTensorIso.{u, u, u} J a).hom.val.app U x))) (derivationEquiv_naiveComparisonZero.{u, u, u} J a U p)
  exact (h0.trans (h1.trans (h2.trans (h3.trans h4)))).trans (site_eval_naiveTensorIso J R B a ψ U D.d (hψ U) p)

set_option backward.isDefEq.respectTransparency false in
/-- Generic `RingedSpace` factoring of a normalized derived-category isomorphism `L_{X/S} ≅ Ω_{X/S}[0]` through `canonicalNaiveComparison f` and `nlToSingleZero f`. -/
theorem cotangentComplexIso_eq_canonicalNaive_nlToSingleZero_of_iso {X S : RingedSpace.{u, u}} (f : X ⟶ S)
    (e₀ : Stacks.Sheaves.RingedSpaceCotangent.cotangentComplexDerived.{u, u + 1} f ≅ (singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj (moduleOfDifferentials f)) :
    let Ω₀ := moduleOfDifferentials f; let ε := singleFunctorCompHomologyFunctorIso (SheafOfModules.{u} (structureSheafRing X)) 0
    let u₀ : Ω₀ ≅ Ω₀ := (ε.app Ω₀).symm ≪≫ (homologyFunctor _ 0).mapIso e₀.symm ≪≫ (homologyFunctorFactors _ 0).app _ ≪≫ cotangentComplex_homologyZeroIso f
    e₀.hom ≫ (singleFunctor _ 0).map u₀.hom = Q.map (canonicalNaiveComparison f) ≫ nlToSingleZero f := by
  intro Ω₀ ε u₀; have _ := DerivedCategory.TStructure.t.isLE_of_iso e₀.symm 0; have _ := DerivedCategory.TStructure.t.isGE_of_iso e₀.symm 0; refine eq_of_isLE_of_isGE_of_homologyFunctor_map_eq 0 _ _ ?_
  have hL : (homologyFunctor _ 0).map (e₀.hom ≫ (singleFunctor _ 0).map u₀.hom) = (homologyFunctorFactors _ 0).hom.app _ ≫ (cotangentComplex_homologyZeroIso f).hom ≫ ε.inv.app Ω₀ := by
    have hnat : (homologyFunctor _ 0).map ((singleFunctor _ 0).map u₀.hom) = ε.hom.app Ω₀ ≫ u₀.hom ≫ ε.inv.app Ω₀ := by
      change (singleFunctor _ 0 ⋙ homologyFunctor _ 0).map u₀.hom = (ε.hom.app Ω₀ ≫ u₀.hom) ≫ (ε.app Ω₀).inv; rw [Iso.eq_comp_inv]; exact ε.hom.naturality u₀.hom
    rw [Functor.map_comp, hnat]; dsimp only [u₀, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]; simp only [Category.assoc]
    rw [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hR_comp : (homologyFunctor _ 0).map (Q.map (canonicalNaiveComparison f) ≫ nlToSingleZero f) =
      (homologyFunctorFactors _ 0).hom.app _ ≫ (homologyMap (canonicalNaiveComparison f ≫ nlChainToSingleZero f) 0 ≫ (singleObjHomologySelfIso upC 0 Ω₀).hom) ≫ ε.inv.app Ω₀ := by
    let φ_map : Stacks.Sheaves.RingedSpaceCotangent.cotangentComplex f ⟶ (HomologicalComplex.single _ upC 0).obj Ω₀ := canonicalNaiveComparison f ≫ nlChainToSingleZero f
    have hq : Q.map (canonicalNaiveComparison f) ≫ nlToSingleZero f = Q.map φ_map := (Functor.map_comp Q (canonicalNaiveComparison f) (nlChainToSingleZero f)).symm
    rw [hq]; exact homologyFunctor_zero_Q_map_toSingle φ_map
  rw [hL, hR_comp]; refine congrArg ((homologyFunctorFactors _ 0).hom.app _ ≫ · ≫ ε.inv.app Ω₀) ?_; symm; apply cotangentComplex_homologyZeroIso_hom_unique f
  exact site_cotangentComplex_homologyZero_derivation (siteTop X.carrier) (inverseImageSheaf f) X.sheaf (inverseImageStructureMap f)
    (canonicalConormalX3ToDifferentials f) (nlChainToSingleZero f) (nlChainToSingleZero_f_zero f) (universalDerivation f) (canonicalConormalX3ToDifferentials_quotientDifferential f)

set_option backward.isDefEq.respectTransparency false in
/-- Proof-irrelevance congruence for `extEquivOfPullbackEquiv` after composing with a morphism `m`. -/
lemma extEquivOfPullbackEquiv_congr {𝒜 ℬ : Type (u + 1)} [Category.{u} 𝒜] [Category.{u} ℬ] [Abelian 𝒜] [Abelian ℬ] [HasExt.{u} 𝒜] [HasExt.{u} ℬ] [HasDerivedCategory.{u + 1} 𝒜]
    (pb : 𝒜 ⥤ ℬ) (pbInv : ℬ ⥤ 𝒜) {h1 : pb.Additive} {h2 : PreservesFiniteLimits pb} {h3 : PreservesFiniteColimits pb} {h4 : pbInv.Additive} {h5 : PreservesFiniteLimits pbInv} {h6 : PreservesFiniteColimits pbInv}
    {h1' : pb.Additive} {h2' : PreservesFiniteLimits pb} {h3' : PreservesFiniteColimits pb} {h4' : pbInv.Additive} {h5' : PreservesFiniteLimits pbInv} {h6' : PreservesFiniteColimits pbInv}
    (η₁ η₁' : pb ⋙ pbInv ≅ 𝟭 𝒜) (hη₁ : η₁ = η₁') (η₂ η₂' : pbInv ⋙ pb ≅ 𝟭 ℬ) (hη₂ : η₂ = η₂') {Ω₀ G₀ : 𝒜} {Ω₁ G₁ : ℬ} (eΩ : pb.obj Ω₀ ≅ Ω₁) (eG : pb.obj G₀ ≅ G₁) (ξ : Abelian.Ext.{u} Ω₁ G₁ 1) {Z : DerivedCategory 𝒜} (m : Z ⟶ (singleFunctor 𝒜 0).obj Ω₀) :
    m ≫ (@extEquivOfPullbackEquiv 𝒜 ℬ _ _ _ _ _ _ pb pbInv h1 h2 h3 h4 h5 h6 η₁ η₂ Ω₀ G₀ Ω₁ G₁ eΩ eG ξ).hom =
      m ≫ (@extEquivOfPullbackEquiv 𝒜 ℬ _ _ _ _ _ _ pb pbInv h1' h2' h3' h4' h5' h6' η₁' η₂' Ω₀ G₀ Ω₁ G₁ eΩ eG ξ).hom := by subst hη₁; subst hη₂; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding `e₁.trans (homAddEquiv.trans e₃)` when `e₃` is left-composition by `e_L.hom`. -/
lemma addEquiv_trans_homShift_apply {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [Abelian 𝒜] [HasExt.{u} 𝒜] [HasDerivedCategory.{u + 1} 𝒜] {X : Type*} [Add X] {Ω₀ G₀ : 𝒜} {Z : DerivedCategory 𝒜}
    (e₁ : X ≃+ Abelian.Ext.{u} Ω₀ G₀ 1) (e_L : Z ≅ (singleFunctor 𝒜 0).obj Ω₀)
    (e₃ : ((singleFunctor 𝒜 0).obj Ω₀ ⟶ ((singleFunctor 𝒜 0).obj G₀)⟦((1 : ℕ) : ℤ)⟧) ≃+ (Z ⟶ ((singleFunctor 𝒜 0).obj G₀)⟦((1 : ℕ) : ℤ)⟧)) (he₃ : ∀ f, e₃ f = e_L.hom ≫ f) (x : X) :
    (e₁.trans ((Abelian.Ext.homAddEquiv (X := Ω₀) (Y := G₀)).trans e₃)) x = e_L.hom ≫ (e₁ x).hom := by rw [AddEquiv.trans_apply, AddEquiv.trans_apply, Abelian.Ext.homAddEquiv_apply, he₃]

set_option backward.isDefEq.respectTransparency false in
/-- Generic `RingedSpace` helper factoring `differenceClass Q₁ Q₂` through `nlToSingleZero h₀ ≫ ξ_Ω.hom`. -/
theorem differenceClass_eq_nlToSingleZero_of_eq {X S S' : RingedSpace.{u, u}} {j₀ : S ⟶ S'} {hj₀ : AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening j₀} {h₀ : X ⟶ S} {G : SheafOfModules.{u} (structureSheafRing X)}
    {c : (modulePullback h₀).obj ((modulePullback j₀).obj (AlgebraicGeometry.SheafOfModules.idealSheaf j₀)) ⟶ G} (Q₁ Q₂ : AlgebraicGeometry.RingedSpaceThickening.DeformationSolution j₀ hj₀ h₀ G c)
    (e_L : Stacks.Sheaves.RingedSpaceCotangent.cotangentComplexDerived.{u, u + 1} h₀ ≅ (singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj (moduleOfDifferentials h₀))
    (ξ_Ω : Abelian.Ext.{u} (moduleOfDifferentials h₀) G 1) (ξ_cot : Stacks.Sheaves.RingedSpaceCotangent.cotangentExt h₀ G 1)
    (hdiff : Stacks.Sheaves.RingedSpaceCotangent.naiveExtCotangentAddEquiv h₀ G le_rfl (AlgebraicGeometry.RingedSpaceThickening.differenceClass Q₁ Q₂) = ξ_cot)
    (hext : ξ_cot = e_L.hom ≫ ξ_Ω.hom) (hiso : e_L.hom = Q.map (canonicalNaiveComparison h₀) ≫ nlToSingleZero h₀) :
    AlgebraicGeometry.RingedSpaceThickening.differenceClass Q₁ Q₂ = nlToSingleZero h₀ ≫ ξ_Ω.hom := by
  apply (Stacks.Sheaves.RingedSpaceCotangent.naiveExtCotangentAddEquiv h₀ G le_rfl).injective; rw [hdiff, hext, hiso, Category.assoc, Stacks.Sheaves.RingedSpaceCotangent.naiveExtCotangentAddEquiv_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Generic `RingedSpace` helper expressing `Q₁.extClass - Q₂.extClass` via `relativeNaiveCotangentObjMap`. -/
theorem extClass_sub_eq_restrictBase_of_differenceClass_eq {X S S' : RingedSpace.{u, u}} {j₀ : S ⟶ S'} {hj₀ : AlgebraicGeometry.RingedSpaceThickening.IsFirstOrderThickening j₀}
    {h₀ : X ⟶ S} {G : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf (J := siteTop X.carrier) X.sheaf)} {c : (modulePullback h₀).obj ((modulePullback j₀).obj (AlgebraicGeometry.SheafOfModules.idealSheaf j₀)) ⟶ G}
    (Q₁ Q₂ : AlgebraicGeometry.RingedSpaceThickening.DeformationSolution j₀ hj₀ h₀ G c) (ζ : relativeNaiveCotangentObj h₀ ⟶ shiftedSingleObj G) (hd : AlgebraicGeometry.RingedSpaceThickening.differenceClass Q₁ Q₂ = ζ) :
    Q₁.extClass - Q₂.extClass = relativeNaiveCotangentObjMap h₀ j₀ ≫ ζ := by
  have h1 := AlgebraicGeometry.RingedSpaceThickening.restrictBaseExtClass_differenceClass Q₁ Q₂; rw [← h1, restrictBaseExtClassHom_apply, hd, restrictBaseExtClass_eq_comp_relativeNaive]
end

section
variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}

set_option backward.isDefEq.respectTransparency false in
/-- The canonical derived-category isomorphism `L_{𝒟₀.C_A/D₀} ≅ Ω[0]` factors as `L ⟶ NL` followed by `nlToSingleZero`. -/
theorem canonicalCotangentComplexIso_eq_canonicalNaive_nlToSingleZero (π : CurveCover K C D) :
    let h₀ := trivH₀ π; (canonicalCotangentComplexIso π).hom = Q.map (canonicalNaiveComparison h₀) ≫ nlToSingleZero h₀ := by
  intro h₀; dsimp only [canonicalCotangentComplexIso, Iso.trans_hom, Functor.mapIso_hom, trivH₀, triv𝒟₀, toSh]
  exact cotangentComplexIso_eq_canonicalNaive_nlToSingleZero_of_iso _ (curveCover_cotangentComplexDerived_iso_single π (TruncPoly.smallExtension (k := K) 0).aug _).some

set_option backward.isDefEq.respectTransparency false in
/-- Image in `Abelian.Ext¹(Ω_{𝒟₀.C_A/D₀}, pulledIdeal E₀ 𝒟₀)` of `ξ₀` along `trivialZeroSchemeIso π`. -/
def extOneToBaseΩ (π : CurveCover K C D) (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    Abelian.Ext.{u} (moduleOfDifferentials (trivH₀ π)) (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)) 1 :=
  let iC := toSh (trivIso π).hom; let jC := toSh (trivIso π).inv
  let hij : iC ≫ jC = 𝟙 _ := congrArg (fun φ : C.toScheme ⟶ C.toScheme => toSh φ) (Iso.hom_inv_id (trivIso π))
  let hji : jC ≫ iC = 𝟙 _ := congrArg (fun φ : (triv𝒟₀ π).C_A.toScheme ⟶ _ => toSh φ) (Iso.inv_hom_id (trivIso π))
  let _ : AlgebraicGeometry.IsFlat iC := fun x => Flat.stalkMap (trivIso π).hom x; let _ : AlgebraicGeometry.IsFlat jC := fun x => Flat.stalkMap (trivIso π).inv x
  let pb := modulePullback iC; let pbInv := modulePullback jC
  let _ := modulePullback_additive iC; let _ := preservesFiniteLimits_modulePullback_of_isFlat iC ‹_›; let _ := @PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _ _ _ _ _ (modulePullbackPushforwardAdjunction iC).leftAdjoint_preservesColimits
  let _ := modulePullback_additive jC; let _ := preservesFiniteLimits_modulePullback_of_isFlat jC ‹_›; let _ := @PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _ _ _ _ _ (modulePullbackPushforwardAdjunction jC).leftAdjoint_preservesColimits
  (extEquivOfPullbackEquiv pb pbInv ((modulePullbackComp jC iC).symm ≪≫ eqToIso (congrArg modulePullback hji) ≪≫ modulePullbackId _)
    ((modulePullbackComp iC jC).symm ≪≫ eqToIso (congrArg modulePullback hij) ≪≫ modulePullbackId _) (trivialZeroPullbackCotangentIso π) (pb.mapIso (pulledIdeal_trivialZero_iso_unit π) ≪≫ modulePullbackUnitIso iC)) ξ

set_option backward.isDefEq.respectTransparency false in
/-- Helper: relating `extOneToCotangentExt` and `(canonicalCotangentComplexIso π).hom ≫ (extOneToBaseΩ π ξ₀).hom`. -/
lemma extOneToCotangentExt_eq (π : CurveCover K C D) (ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    extOneToCotangentExt π ξ₀ = (canonicalCotangentComplexIso π).hom ≫ (extOneToBaseΩ π ξ₀).hom := by
  dsimp only [extOneToCotangentExt, extOneToCotangentExt_of, trivH₀, triv𝒟₀, toSh]
  refine (addEquiv_trans_homShift_apply _ (canonicalCotangentComplexIso π) _ (fun _ => rfl) ξ₀).trans ?_
  dsimp only [extOneToBaseΩ, trivIso, triv𝒟₀, trivH₀, toSh]; exact extEquivOfPullbackEquiv_congr _ _ _ _ rfl _ _ rfl _ _ ξ₀ (canonicalCotangentComplexIso π).hom

set_option backward.isDefEq.respectTransparency false in
/-- `differenceClass (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution L₀.toSolution` factors cleanly through `nlToSingleZero` and `(extOneToBaseΩ π ξ₀).hom`. -/
theorem differenceClass_liftFromCompat₁_derived (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀)) :
    let L₀ := zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))
    AlgebraicGeometry.RingedSpaceThickening.differenceClass (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution L₀.toSolution = nlToSingleZero (trivH₀ π) ≫ (extOneToBaseΩ π ξ₀).hom := by
  intro L₀; exact differenceClass_eq_nlToSingleZero_of_eq (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution L₀.toSolution
    (canonicalCotangentComplexIso π) (extOneToBaseΩ π ξ₀) (extOneToCotangentExt π ξ₀) (differenceClass_liftFromCompat₁ π 𝒟_inf hcompat1) (extOneToCotangentExt_eq π ξ₀) (canonicalCotangentComplexIso_eq_canonicalNaive_nlToSingleZero π)

set_option backward.isDefEq.respectTransparency false in
/-- Combining `restrictBaseExtClass_differenceClass`, `restrictBaseExtClass_eq_comp_relativeNaive`, and `differenceClass_liftFromCompat₁_derived`. -/
theorem firstOrderDiff_restrictBase_eq (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀)) :
    let L₀ := zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))
    (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution.extClass - L₀.toSolution.extClass = relativeNaiveCotangentObjMap (trivH₀ π) (trivJ₀ K D) ≫ nlToSingleZero (trivH₀ π) ≫ (extOneToBaseΩ π ξ₀).hom := by
  intro L₀; exact extClass_sub_eq_restrictBase_of_differenceClass_eq (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution L₀.toSolution
    (nlToSingleZero (trivH₀ π) ≫ (extOneToBaseΩ π ξ₀).hom) (differenceClass_liftFromCompat₁_derived π 𝒟_inf hcompat1)
end
end DerivedComparisonToSingleZero
end SimplyBranched.Deformation
