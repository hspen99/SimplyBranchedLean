/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderBridge

/-! # Abstract-site and stalk-level first-order naive cotangent helpers

Abstract-site base-restriction maps (`conormalBaseMapAbs`, `trivTensorBaseMapAbs`),
two-term complex comparisons (`mapTwoTermIso_comp_eq_mkDoubleHom`, `exact_Q_map_nlChainToSingle`),
stalk Kähler identifications (`stalkModSmul`, `stalkRingEquiv`, `canStalkGermTd`,
`canStalkToCotSpaceEquiv`, `canStalkToKaehler`, `canStalk_ext`), and abstract
derived-category comparisons (`algebraSquareZero_stalk_extClass_abs`,
`extOneToBaseΩ_stalk_derived_abs`, `ext_stalk_decomp_abs`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  SimplyBranched.Deformation SimplyBranched.CurveCover
open scoped TensorProduct
open DerivedCategory (singleFunctor)
open HomologicalComplex (double doubleXIso₀ doubleXIso₁ from_double_hom_ext comp_f)
open Algebra.Extension (CotangentSpace)
open AlgebraicGeometry.RingedSpaceThickening.NaiveCotangentTwoTerm (ofDoubleNegOne)
open Stacks.SheafOfModules (naiveCotangentComplexComparison naiveCotangentComplex
  canonicalConormalSequence naiveCotangentTensorMapOfSquare naiveCotangentConormalMapOfSquare
  canonicalFreeAlgebraMapOfSquare underlyingPresheafMap
  freeAlgebraMapOfSquare_comp_canonicalPresentation
  freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare
  freeAlgebraSheafVariable_comp_freeAlgebraMapOfSquare moduleRingStalkCotangentSpace
  naiveCotangentStalkCotangentSpaceEquiv naiveCotangentStalkCotangentSpaceEquiv_apply
  naiveCotangentStalkCotangentSpaceEquiv_linear presentationStalkVariable_germ
  spaceRelativeNaiveCotangentComplexMap relativeNaiveCotangentComplexMap
  naiveCotangentComplexMapOfSquare_f_negOne naiveCotangentComplexMapOfSquare_f_zero
  canonicalStalkExtensionHom)
open Stacks.Sites.Conormal (tensorDifferentialsSheaf cotangentSpaceStalkLinearEquiv_germ_tmul_d
  tensorDifferential tensorSheafMapOfSquare_tensorDifferential conormalSequence_f_naturality_square)
open Stacks.Sites.FreeAlgebra (freeAlgebraSheaf freeAlgebraSheafCoefficientMap underlyingPresheaf
  freeAlgebraSheafStalkRingEquiv_variable freeAlgebraSheafVariable canonicalPresentation)
open SemilinearStalk (commStalkRingEquiv)
open Stacks.RelativeDifferentialStalk (algebraStalk)
open TopCat.Presheaf (exists_germ_eq)

universe u

namespace SimplyBranched.Deformation

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] CategoryTheory.sheafCompose

/-! ### Functoriality and derived naturality helpers -/

/-- Functoriality conjugation along `eA` and `eB` in two-term complex components. -/
lemma map_double_conj_eq {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (G : 𝒜 ⥤ ℬ)
    {A₀ A₁ B₀ B₁ : 𝒜} {X₀ X₁ : ℬ} (eA : A₀ ≅ A₁) (eB : B₀ ≅ B₁) (m : A₁ ⟶ B₁) (k : A₀ ⟶ B₀)
    (d₁ : X₀ ⟶ G.obj A₁) (d₂ : G.obj B₁ ⟶ X₁) (hk : k = eA.hom ≫ m ≫ eB.inv) :
    (d₁ ≫ G.map eA.inv) ≫ (G.map k ≫ (G.map eB.hom ≫ d₂)) = d₁ ≫ G.map m ≫ d₂ := by
  subst hk; rw [G.map_comp, G.map_comp]
  have hl : G.map eA.inv ≫ G.map eA.hom = 𝟙 _ := by rw [← G.map_comp, Iso.inv_hom_id, G.map_id]
  have hr : G.map eB.inv ≫ G.map eB.hom = 𝟙 _ := by rw [← G.map_comp, Iso.inv_hom_id, G.map_id]
  rw [Category.assoc, ← Category.assoc (G.map eA.inv), ← Category.assoc (G.map eA.inv), hl, Category.id_comp,
    Category.assoc, ← Category.assoc (G.map eB.inv), hr, Category.id_comp]

/-- Abstract derived-category naturality helper converting `F.mapDerivedCategory.map (Q.map f_nl)`
into `DerivedCategory.Q.map L` via an isomorphism `e` and a chain-level equality `hchain`. -/
lemma exact_Q_map_nlChainToSingle {𝒜 𝒟 : Type*} [Category* 𝒜] [Category* 𝒟]
    [Abelian 𝒜] [Abelian 𝒟] (F : 𝒜 ⥤ 𝒟) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {K : CochainComplex 𝒜 ℤ} {K_F : CochainComplex 𝒟 ℤ}
    (e : K_F ≅ (F.mapHomologicalComplex upC).obj K)
    {X₃ : 𝒜} (f_nl : K ⟶ (HomologicalComplex.single 𝒜 upC 0).obj X₃)
    {Y₃ : 𝒟} (isoCot : F.obj X₃ ⟶ Y₃) {L : K_F ⟶ (HomologicalComplex.single 𝒟 upC 0).obj Y₃}
    (hchain : e.hom ≫ (F.mapHomologicalComplex upC).map f_nl ≫
        (F.mapCochainComplexSingleFunctor 0).hom.app X₃ ≫ (HomologicalComplex.single 𝒟 upC 0).map isoCot = L) :
    DerivedCategory.Q.map e.hom ≫ F.mapDerivedCategoryFactors.inv.app K ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map f_nl) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app X₃ ≫ (singleFunctor 𝒟 0).map isoCot =
      DerivedCategory.Q.map L := by
  have hnat_nl := F.mapDerivedCategoryFactors.inv.naturality f_nl
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_nl ⊢
  have hfac := F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app X₃
  rw [← Category.assoc (F.mapDerivedCategoryFactors.inv.app K), ← hnat_nl, Category.assoc,
    ← Category.assoc (F.mapDerivedCategoryFactors.inv.app _), hfac]
  change DerivedCategory.Q.map e.hom ≫ DerivedCategory.Q.map ((F.mapHomologicalComplex upC).map f_nl) ≫
      DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app X₃) ≫
      DerivedCategory.Q.map ((HomologicalComplex.single 𝒟 upC 0).map isoCot) = _
  rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, hchain]

/-! ### Abstract-site base-restriction maps and derived naturality helpers -/

section AbstractSite

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
  [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]

/-- Abstract-site conormal base-restriction map at `ρ ≫ a₁`. -/
def conormalBaseMapAbs0 (R₂ R₁ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) :
    (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)
        (underlyingPresheaf J B) (𝟙 _)).X₁ ⟶
      (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).X₁ :=
  eqToHom (congrArg ShortComplex.X₁
      (Stacks.SheafOfModules.presentationConormalSequence_id.{u, u, u, u} J R₂ B (ρ ≫ a₁))) ≫
    naiveCotangentConormalMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl

/-- Abstract-site tensor-differential base-restriction map at `ρ ≫ a₁`. -/
def trivTensorBaseMapAbs0 (R₂ R₁ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) :
    (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)
        (underlyingPresheaf J B) (𝟙 _)).X₂ ⟶
      (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).X₂ :=
  eqToHom (congrArg ShortComplex.X₂
      (Stacks.SheafOfModules.presentationConormalSequence_id.{u, u, u, u} J R₂ B (ρ ≫ a₁))) ≫
    naiveCotangentTensorMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl

/-- Abstract-site conormal base-restriction map along `a₂ = ρ ≫ a₁`. -/
def conormalBaseMapAbs (R₂ R₁ B : Sheaf J CommRingCat.{u}) (a₂ : R₂ ⟶ B) (a₁ : R₁ ⟶ B)
    (ρ : R₂ ⟶ R₁) (h : a₂ = ρ ≫ a₁) :
    (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ (underlyingPresheaf J B) (𝟙 _)).X₁ ⟶
      (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).X₁ :=
  match a₂, h with
  | _, rfl => conormalBaseMapAbs0 J R₂ R₁ B a₁ ρ

/-- Abstract-site tensor-differential base-restriction map along `a₂ = ρ ≫ a₁`. -/
def trivTensorBaseMapAbs (R₂ R₁ B : Sheaf J CommRingCat.{u}) (a₂ : R₂ ⟶ B) (a₁ : R₁ ⟶ B)
    (ρ : R₂ ⟶ R₁) (h : a₂ = ρ ≫ a₁) :
    (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ (underlyingPresheaf J B) (𝟙 _)).X₂ ⟶
      (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).X₂ :=
  match a₂, h with
  | _, rfl => trivTensorBaseMapAbs0 J R₂ R₁ B a₁ ρ

private lemma shortComplex_f_eqToHom {𝒜 : Type*} [Category* 𝒜] [HasZeroMorphisms 𝒜]
    {S₁ S₂ : ShortComplex 𝒜} (e : S₁ = S₂) :
    S₁.f ≫ eqToHom (congrArg ShortComplex.X₂ e) =
      eqToHom (congrArg ShortComplex.X₁ e) ≫ S₂.f := by
  subst e; rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private lemma conormalBaseMapAbs0_comp_f (R₂ R₁ B : Sheaf J CommRingCat.{u})
    (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) :
    conormalBaseMapAbs0 J R₂ R₁ B a₁ ρ ≫ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f =
      (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)
          (underlyingPresheaf J B) (𝟙 _)).f ≫
        trivTensorBaseMapAbs0 J R₂ R₁ B a₁ ρ := by
  have hid := Stacks.SheafOfModules.presentationConormalSequence_id.{u, u, u, u} J R₂ B (ρ ≫ a₁)
  have hf := shortComplex_f_eqToHom hid
  have hsq : naiveCotangentConormalMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl ≫
        (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f =
      (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f ≫
        naiveCotangentTensorMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl :=
    (conormalSequence_f_naturality_square.{u, u, u, u} J R₂ R₁ _ _ B B _ _
      (canonicalPresentation J R₂ B (ρ ≫ a₁)) (canonicalPresentation J R₁ B a₁) (canonicalFreeAlgebraMapOfSquare J R₂ R₁ B B ρ (𝟙 B)) (𝟙 B) ρ
      (freeAlgebraMapOfSquare_comp_canonicalPresentation J R₂ R₁ B B (ρ ≫ a₁) a₁ ρ (𝟙 B) rfl)
      (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare J R₂ R₁ _ _ ρ (underlyingPresheafMap J B B (𝟙 B))).symm).symm
  dsimp only [conormalBaseMapAbs0, trivTensorBaseMapAbs0]
  calc (eqToHom (congrArg ShortComplex.X₁ hid) ≫
          naiveCotangentConormalMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl) ≫
          (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f
      = eqToHom (congrArg ShortComplex.X₁ hid) ≫
          (naiveCotangentConormalMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl ≫
            (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f) := Category.assoc _ _ _
    _ = eqToHom (congrArg ShortComplex.X₁ hid) ≫
          ((canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f ≫
            naiveCotangentTensorMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl) :=
        congrArg (eqToHom (congrArg ShortComplex.X₁ hid) ≫ ·) hsq
    _ = (eqToHom (congrArg ShortComplex.X₁ hid) ≫ (canonicalConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)).f) ≫
          naiveCotangentTensorMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl :=
        (Category.assoc _ _ _).symm
    _ = ((Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)
            (underlyingPresheaf J B) (𝟙 _)).f ≫ eqToHom (congrArg ShortComplex.X₂ hid)) ≫
          naiveCotangentTensorMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl :=
        congrArg (· ≫ naiveCotangentTensorMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl) hf.symm
    _ = _ := Category.assoc _ _ _

/-- Abstract-site commutativity of `conormalBaseMapAbs` and `trivTensorBaseMapAbs` with the
conormal sequence differentials. -/
lemma conormalBaseMapAbs_comp_f (R₂ R₁ B : Sheaf J CommRingCat.{u}) (a₂ : R₂ ⟶ B) (a₁ : R₁ ⟶ B)
    (ρ : R₂ ⟶ R₁) (h : a₂ = ρ ≫ a₁) :
    conormalBaseMapAbs J R₂ R₁ B a₂ a₁ ρ h ≫ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f =
      (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ (underlyingPresheaf J B) (𝟙 _)).f ≫
        trivTensorBaseMapAbs J R₂ R₁ B a₂ a₁ ρ h := by
  subst h; exact conormalBaseMapAbs0_comp_f J R₂ R₁ B a₁ ρ

omit [HasWeakSheafify J CommRingCat.{u}] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
private lemma tensorDifferential_heq_of_eq
    (R A B : Sheaf J CommRingCat.{u}) (a : R ⟶ A) {φ₁ φ₂ : A ⟶ B}
    [Presheaf.IsLocallySurjective J φ₁.hom] [Presheaf.IsLocallySurjective J φ₂.hom]
    (h : φ₁ = φ₂) (U : Cᵒᵖ) (x : A.obj.obj U) :
    HEq (tensorDifferential.{u, u, u, u} J R A B a φ₁ U x)
      (tensorDifferential.{u, u, u, u} J R A B a φ₂ U x) := by
  subst h; exact HEq.rfl

/-- Abstract-site action of `trivTensorBaseMapAbs` on variable tensor differentials `1 ⊗ d([s])`. -/
lemma trivTensorBaseMapAbs_td_var (R₂ R₁ B : Sheaf J CommRingCat.{u}) (a₂ : R₂ ⟶ B) (a₁ : R₁ ⟶ B)
    (ρ : R₂ ⟶ R₁) (h : a₂ = ρ ≫ a₁) (U : Cᵒᵖ) (s : B.obj.obj U) :
    ((trivTensorBaseMapAbs J R₂ R₁ B a₂ a₁ ρ h).val.app U)
      (tensorDifferential.{u, u, u, u} J R₂ (freeAlgebraSheaf J R₂ (underlyingPresheaf J B)) B
        (freeAlgebraSheafCoefficientMap J R₂ (underlyingPresheaf J B))
        (Stacks.SheafOfModules.presentation J R₂ B a₂ (underlyingPresheaf J B) (𝟙 _)) U
        ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B)).app U s)) =
      tensorDifferential.{u, u, u, u} J R₁ (freeAlgebraSheaf J R₁ (underlyingPresheaf J B)) B
        (freeAlgebraSheafCoefficientMap J R₁ (underlyingPresheaf J B)) (canonicalPresentation J R₁ B a₁) U
        ((freeAlgebraSheafVariable J R₁ (underlyingPresheaf J B)).app U s) := by
  subst h; have hid := Stacks.SheafOfModules.presentationConormalSequence_id.{u, u, u, u} J R₂ B (ρ ≫ a₁)
  have heq_app : ∀ {M₁ M₂ : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B)} (hM : M₁ = M₂)
      (g : M₂ ⟶ (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).X₂) (x : M₁.val.obj U) (y : M₂.val.obj U),
      HEq x y → ((eqToHom hM ≫ g).val.app U) x = (g.val.app U) y := by
    intro M₁ M₂ hM g x y hxy; subst hM; cases hxy; rw [eqToHom_refl, Category.id_comp]
  have hx_heq : HEq
      (tensorDifferential.{u, u, u, u} J R₂ (freeAlgebraSheaf J R₂ (underlyingPresheaf J B)) B
        (freeAlgebraSheafCoefficientMap J R₂ (underlyingPresheaf J B))
        (Stacks.SheafOfModules.presentation J R₂ B (ρ ≫ a₁) (underlyingPresheaf J B) (𝟙 _)) U
        ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B)).app U s))
      (tensorDifferential.{u, u, u, u} J R₂ (freeAlgebraSheaf J R₂ (underlyingPresheaf J B)) B
        (freeAlgebraSheafCoefficientMap J R₂ (underlyingPresheaf J B)) (canonicalPresentation J R₂ B (ρ ≫ a₁)) U
        ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B)).app U s)) :=
    tensorDifferential_heq_of_eq J R₂ (freeAlgebraSheaf J R₂ (underlyingPresheaf J B)) B
      (freeAlgebraSheafCoefficientMap J R₂ (underlyingPresheaf J B))
      (Stacks.SheafOfModules.presentation_id J R₂ B (ρ ≫ a₁)) U _
  dsimp only [trivTensorBaseMapAbs]
  change ((eqToHom (congrArg ShortComplex.X₂ hid) ≫
      naiveCotangentTensorMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl).val.app U) _ = _
  refine (heq_app (congrArg ShortComplex.X₂ hid)
    (naiveCotangentTensorMapOfSquare.{u, u, u, u} J R₂ B (ρ ≫ a₁) R₁ B a₁ ρ (𝟙 B) rfl) _ _ hx_heq).trans ?_
  refine (tensorSheafMapOfSquare_tensorDifferential.{u, u, u, u} J R₂ R₁
    (freeAlgebraSheaf J R₂ (underlyingPresheaf J B)) (freeAlgebraSheaf J R₁ (underlyingPresheaf J B)) B B
    (freeAlgebraSheafCoefficientMap J R₂ (underlyingPresheaf J B)) (freeAlgebraSheafCoefficientMap J R₁ (underlyingPresheaf J B))
    (canonicalPresentation J R₂ B (ρ ≫ a₁)) (canonicalPresentation J R₁ B a₁) (canonicalFreeAlgebraMapOfSquare J R₂ R₁ B B ρ (𝟙 B)) (𝟙 B) ρ
    (freeAlgebraMapOfSquare_comp_canonicalPresentation J R₂ R₁ B B (ρ ≫ a₁) a₁ ρ (𝟙 B) rfl)
    (freeAlgebraSheafCoefficientMap_comp_freeAlgebraMapOfSquare J R₂ R₁ _ _ ρ (underlyingPresheafMap J B B (𝟙 B))).symm U _).trans ?_
  exact congrArg _ (congrArg (fun t => t.app U s)
    (freeAlgebraSheafVariable_comp_freeAlgebraMapOfSquare J R₂ R₁ _ _ ρ (underlyingPresheafMap J B B (𝟙 B))))

set_option backward.isDefEq.respectTransparency false in
private lemma relativeNaiveCotangentComplexMap_f_negOne_eq (R₂ R₁ B : Sheaf J CommRingCat.{u})
    (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) :
    let hid := Stacks.SheafOfModules.presentationConormalSequence_id.{u, u, u, u} J R₂ B (ρ ≫ a₁)
    eqToHom ((Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{u, u, u, u} J R₂ B (ρ ≫ a₁)).trans
        (congrArg ShortComplex.X₁ hid).symm).symm ≫
      (relativeNaiveCotangentComplexMap.{u, u, u} J R₂ R₁ B ρ a₁).f (-1) ≫
      eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{u, u, u, u} J R₁ B a₁) =
      conormalBaseMapAbs0 J R₂ R₁ B a₁ ρ := by
  intro hid; dsimp only [relativeNaiveCotangentComplexMap, conormalBaseMapAbs0, hid]
  rw [naiveCotangentComplexMapOfSquare_f_negOne]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private lemma relativeNaiveCotangentComplexMap_f_zero_eq (R₂ R₁ B : Sheaf J CommRingCat.{u})
    (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) :
    let hid := Stacks.SheafOfModules.presentationConormalSequence_id.{u, u, u, u} J R₂ B (ρ ≫ a₁)
    eqToHom ((Stacks.SheafOfModules.naiveCotangentComplex_X_zero.{u, u, u, u} J R₂ B (ρ ≫ a₁)).trans
        (congrArg ShortComplex.X₂ hid).symm).symm ≫
      (relativeNaiveCotangentComplexMap.{u, u, u} J R₂ R₁ B ρ a₁).f 0 ≫
      eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_zero.{u, u, u, u} J R₁ B a₁) =
      trivTensorBaseMapAbs0 J R₂ R₁ B a₁ ρ := by
  intro hid; dsimp only [relativeNaiveCotangentComplexMap, trivTensorBaseMapAbs0, hid]
  rw [naiveCotangentComplexMapOfSquare_f_zero]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Abstract identification of `mapTwoTermIso ... ≫ F.map g ≫ mapTwoTermIso ...` with `mkDoubleHom`. -/
lemma mapTwoTermIso_comp_eq_mkDoubleHom {𝒜 𝒟 : Type*} [Category* 𝒜] [Category* 𝒟]
    [Preadditive 𝒜] [Abelian 𝒟] (F : 𝒜 ⥤ 𝒟) [F.Additive]
    {X₀ X₁ Y₀ Y₁ : 𝒜} {d₁ : X₀ ⟶ X₁} {d₂ : Y₀ ⟶ Y₁}
    (K₁ K₂ : CochainComplex 𝒜 ℤ)
    (hX₀ : K₁.X (-1) = X₀) (hX₁ : K₁.X 0 = X₁)
    (hd₁ : K₁.d (-1) 0 = eqToHom hX₀ ≫ d₁ ≫ eqToHom hX₁.symm)
    (hZ₁ : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (K₁.X i))
    (hY₀ : K₂.X (-1) = Y₀) (hY₁ : K₂.X 0 = Y₁)
    (hd₂ : K₂.d (-1) 0 = eqToHom hY₀ ≫ d₂ ≫ eqToHom hY₁.symm)
    (hZ₂ : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (K₂.X i))
    (g : K₁ ⟶ K₂) (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁) (hsq : d₁ ≫ q = p ≫ d₂)
    (hg₀ : eqToHom hX₀.symm ≫ g.f (-1) ≫ eqToHom hY₀ = p)
    (hg₁ : eqToHom hX₁.symm ≫ g.f 0 ≫ eqToHom hY₁ = q) :
    (mapTwoTermIso F d₁ K₁ hX₀ hX₁ hd₁ hZ₁).hom ≫ (F.mapHomologicalComplex upC).map g ≫
        (mapTwoTermIso F d₂ K₂ hY₀ hY₁ hd₂ hZ₂).inv =
      mkDoubleHom (F.map p) (F.map q) (by rw [← F.map_comp, ← F.map_comp, hsq]) := by
  apply from_double_hom_ext
  · rw [comp_f, comp_f, Functor.mapHomologicalComplex_map_f, mapTwoTermIso_hom_f₀,
      mapTwoTermIso_inv_f₀, mkDoubleHom_f_negOne, Category.assoc, ← F.map_comp_assoc,
      ← F.map_comp_assoc]
    exact congrArg (fun m => (doubleXIso₀ (F.map d₁) upRel).hom ≫ F.map m ≫
      (doubleXIso₀ (F.map d₂) upRel).inv) (by rw [Category.assoc]; exact hg₀)
  · rw [comp_f, comp_f, Functor.mapHomologicalComplex_map_f, mapTwoTermIso_hom_f₁,
      mapTwoTermIso_inv_f₁, mkDoubleHom_f_zero, Category.assoc, ← F.map_comp_assoc,
      ← F.map_comp_assoc]
    exact congrArg (fun m => (doubleXIso₁ (F.map d₁) upRel (by decide)).hom ≫ F.map m ≫
      (doubleXIso₁ (F.map d₂) upRel (by decide)).inv) (by rw [Category.assoc]; exact hg₁)

private lemma rel0_eq_mkDoubleHom
    (R₂ R₁ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁)
    [HasZeroObject (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B))]
    {𝒟 : Type*} [Category* 𝒟] [Abelian 𝒟]
    (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B) ⥤ 𝒟) [F.Additive] :
    (mapCanonPresDoubleIso J R₂ B (ρ ≫ a₁) F).hom ≫ (F.mapHomologicalComplex upC).map
        (relativeNaiveCotangentComplexMap.{u, u, u} J R₂ R₁ B ρ a₁) ≫
      (mapCanonDoubleIso J R₁ B a₁ F).inv =
    mkDoubleHom (F.map (conormalBaseMapAbs0 J R₂ R₁ B a₁ ρ))
      (F.map (trivTensorBaseMapAbs0 J R₂ R₁ B a₁ ρ))
      (by rw [← F.map_comp, ← F.map_comp, conormalBaseMapAbs0_comp_f]) := by
  dsimp only [mapCanonPresDoubleIso, mapCanonDoubleIso]
  exact mapTwoTermIso_comp_eq_mkDoubleHom F _ _ _ _ _ _ _ _ _ _
    (relativeNaiveCotangentComplexMap.{u, u, u} J R₂ R₁ B ρ a₁) _ _
    (conormalBaseMapAbs0_comp_f J R₂ R₁ B a₁ ρ).symm
    (relativeNaiveCotangentComplexMap_f_negOne_eq J R₂ R₁ B a₁ ρ)
    (relativeNaiveCotangentComplexMap_f_zero_eq J R₂ R₁ B a₁ ρ)

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
private lemma algebraSquareZero_stalk_extClass_site
    (R₂ B : Sheaf J CommRingCat.{u}) (a₂ : R₂ ⟶ B)
    (E : Cᵒᵖ ⥤ Type u) (α : E ⟶ underlyingPresheaf J B)
    [Presheaf.IsLocallySurjective J (Stacks.SheafOfModules.presentation J R₂ B a₂ E α).hom]
    {ℬ 𝒞 : Type*} [Category* ℬ] [Category* 𝒞] [Abelian ℬ] [Abelian 𝒞] [HasDerivedCategory 𝒞]
    (G_sh : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B)) (H : 𝒞)
    (F_X : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B) ⥤ ℬ) [F_X.Additive]
    (G_Ω : ℬ ⥤ 𝒞) [G_Ω.Additive] [Limits.PreservesFiniteLimits G_Ω] [Limits.PreservesFiniteColimits G_Ω]
    [(F_X ⋙ G_Ω).Additive] [Limits.PreservesFiniteLimits (F_X ⋙ G_Ω)] [Limits.PreservesFiniteColimits (F_X ⋙ G_Ω)]
    (c_id : (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ E α).X₁ ⟶ G_sh)
    (isoG : G_Ω.obj (F_X.obj G_sh) ⟶ H)
    (cmpIso : DerivedCategory.Q.obj
        (Stacks.SheafOfModules.presentationNaiveCotangentComplex.{u, u, u, u} J R₂ B a₂ E α) ≅
      DerivedCategory.Q.obj (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R₂ B a₂))
    (hcmp : cmpIso.hom = DerivedCategory.Q.map
      (Stacks.SheafOfModules.naiveCotangentComplexComparison.{u, u, u, u} J R₂ B a₂ E α))
    (back_x : double (F_X.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ (underlyingPresheaf J B) (𝟙 _)).f) upRel ⟶
      double (F_X.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ E α).f) upRel)
    (b₀ : F_X.obj (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ (underlyingPresheaf J B) (𝟙 _)).X₁ ⟶
      F_X.obj (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ E α).X₁)
    (b₁ : F_X.obj (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ (underlyingPresheaf J B) (𝟙 _)).X₂ ⟶
      F_X.obj (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ E α).X₂)
    (hb₀ : back_x.f (-1) = (doubleXIso₀ _ upRel).hom ≫ b₀ ≫ (doubleXIso₀ _ upRel).inv)
    (hb₁ : back_x.f 0 = (doubleXIso₁ _ upRel (by decide)).hom ≫ b₁ ≫ (doubleXIso₁ _ upRel (by decide)).inv)
    (h_back_cmp : DerivedCategory.Q.map ((G_Ω.mapHomologicalComplex upC).map back_x) ≫
        DerivedCategory.Q.map ((G_Ω.mapHomologicalComplex upC).map (cmp_st_abs J R₂ B a₂ E α F_X)) = 𝟙 _) :
    let F_tot := F_X ⋙ G_Ω
    DerivedCategory.Q.map (mapCanonPresDoubleIso J R₂ B a₂ F_tot).hom ≫
        F_tot.mapDerivedCategoryFactors.inv.app _ ≫ F_tot.mapDerivedCategory.map (cmpIso.inv ≫
          (ofDoubleNegOne (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ E α).f).conormalExtClass G_sh c_id) ≫
        (F_tot.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F_tot.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫
        ((singleFunctor 𝒞 0).map isoG)⟦(1 : ℤ)⟧' =
      (ofDoubleNegOne (F_tot.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ (underlyingPresheaf J B) (𝟙 _)).f)).conormalExtClass H
        (G_Ω.map (b₀ ≫ F_X.map c_id) ≫ isoG) := by
  let F_tot := F_X ⋙ G_Ω
  let S_E := Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ E α
  let S_c := Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B a₂ (underlyingPresheaf J B) (𝟙 _)
  let cmp := naiveCotangentComplexComparison.{u, u, u, u} J R₂ B a₂ E α
  let cmp_st_x := cmp_st_abs J R₂ B a₂ E α F_X
  let back_tot := (mapDoubleIso G_Ω (F_X.map S_c.f)).hom ≫
    (G_Ω.mapHomologicalComplex upC).map back_x ≫ (mapDoubleIso G_Ω (F_X.map S_E.f)).inv
  have hch : back_tot ≫ (mapPresDoubleIso J R₂ B a₂ E α F_tot).hom ≫ (F_tot.mapHomologicalComplex upC).map cmp =
      (mapDoubleIso G_Ω (F_X.map S_c.f)).hom ≫ ((G_Ω.mapHomologicalComplex upC).map back_x ≫
        (G_Ω.mapHomologicalComplex upC).map cmp_st_x) ≫
        (G_Ω.mapHomologicalComplex upC).map (mapCanonPresDoubleIso J R₂ B a₂ F_X).hom := by
    dsimp only [back_tot, cmp_st_x, cmp_st_abs, S_E]
    have h_mhc : (F_tot.mapHomologicalComplex upC).map cmp =
        (G_Ω.mapHomologicalComplex upC).map ((F_X.mapHomologicalComplex upC).map cmp) := rfl
    rw [mapPresDoubleIso_comp_hom J R₂ B a₂ E α F_X G_Ω, Category.assoc, Category.assoc,
      ← Category.assoc (mapDoubleIso G_Ω _).inv, Iso.inv_hom_id_assoc, h_mhc,
      ← (G_Ω.mapHomologicalComplex _).map_comp, ← (G_Ω.mapHomologicalComplex _).map_comp,
      ← (G_Ω.mapHomologicalComplex _).map_comp, ← (G_Ω.mapHomologicalComplex _).map_comp,
      Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hnat_cmp := F_tot.mapDerivedCategoryFactors.inv.naturality cmp
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_cmp
  have hmid : DerivedCategory.Q.map ((G_Ω.mapHomologicalComplex upC).map back_x ≫
      (G_Ω.mapHomologicalComplex upC).map cmp_st_x) = 𝟙 _ := (DerivedCategory.Q.map_comp _ _).trans h_back_cmp
  have h_inv_tot : DerivedCategory.Q.map back_tot ≫ DerivedCategory.Q.map (mapPresDoubleIso J R₂ B a₂ E α F_tot).hom ≫
      F_tot.mapDerivedCategoryFactors.inv.app _ ≫ F_tot.mapDerivedCategory.map cmpIso.hom =
      DerivedCategory.Q.map (mapCanonPresDoubleIso J R₂ B a₂ F_tot).hom ≫ F_tot.mapDerivedCategoryFactors.inv.app _ := by
    rw [hcmp, ← hnat_cmp]
    change DerivedCategory.Q.map back_tot ≫ DerivedCategory.Q.map (mapPresDoubleIso J R₂ B a₂ E α F_tot).hom ≫
        DerivedCategory.Q.map ((F_tot.mapHomologicalComplex upC).map cmp) ≫ F_tot.mapDerivedCategoryFactors.inv.app _ = _
    rw [← Category.assoc (DerivedCategory.Q.map (mapPresDoubleIso J R₂ B a₂ E α F_tot).hom), ← DerivedCategory.Q.map_comp,
      ← Category.assoc (DerivedCategory.Q.map back_tot), ← DerivedCategory.Q.map_comp, hch,
      DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp, hmid, Category.id_comp,
      ← DerivedCategory.Q.map_comp, ← mapCanonPresDoubleIso_comp_hom J R₂ B a₂ F_X G_Ω]
  have hcmp_iso : DerivedCategory.Q.map (mapCanonPresDoubleIso J R₂ B a₂ F_tot).hom ≫
      F_tot.mapDerivedCategoryFactors.inv.app _ ≫ F_tot.mapDerivedCategory.map cmpIso.inv =
      DerivedCategory.Q.map back_tot ≫ DerivedCategory.Q.map (mapPresDoubleIso J R₂ B a₂ E α F_tot).hom ≫
        F_tot.mapDerivedCategoryFactors.inv.app _ := by
    calc _ = (DerivedCategory.Q.map (mapCanonPresDoubleIso J R₂ B a₂ F_tot).hom ≫ F_tot.mapDerivedCategoryFactors.inv.app _) ≫
            F_tot.mapDerivedCategory.map cmpIso.inv := (Category.assoc _ _ _).symm
      _ = (DerivedCategory.Q.map back_tot ≫ DerivedCategory.Q.map (mapPresDoubleIso J R₂ B a₂ E α F_tot).hom ≫
            F_tot.mapDerivedCategoryFactors.inv.app _ ≫ F_tot.mapDerivedCategory.map cmpIso.hom) ≫
            F_tot.mapDerivedCategory.map cmpIso.inv := by rw [← h_inv_tot]
      _ = DerivedCategory.Q.map back_tot ≫ DerivedCategory.Q.map (mapPresDoubleIso J R₂ B a₂ E α F_tot).hom ≫
            F_tot.mapDerivedCategoryFactors.inv.app _ ≫
              (F_tot.mapDerivedCategory.map cmpIso.hom ≫ F_tot.mapDerivedCategory.map cmpIso.inv) := by simp only [Category.assoc]
      _ = _ := by
          rw [← F_tot.mapDerivedCategory.map_comp, Iso.hom_inv_id, F_tot.mapDerivedCategory.map_id]
          dsimp only [Functor.comp_obj]; rw [Category.comp_id]
  have hreass : DerivedCategory.Q.map (mapCanonPresDoubleIso J R₂ B a₂ F_tot).hom ≫ F_tot.mapDerivedCategoryFactors.inv.app _ ≫
        F_tot.mapDerivedCategory.map (cmpIso.inv ≫ (ofDoubleNegOne S_E.f).conormalExtClass G_sh c_id) ≫
        (F_tot.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F_tot.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫ ((singleFunctor 𝒞 0).map isoG)⟦(1 : ℤ)⟧' =
      DerivedCategory.Q.map back_tot ≫ (DerivedCategory.Q.map (mapPresDoubleIso J R₂ B a₂ E α F_tot).hom ≫
          F_tot.mapDerivedCategoryFactors.inv.app _ ≫ F_tot.mapDerivedCategory.map ((ofDoubleNegOne S_E.f).conormalExtClass G_sh c_id) ≫
          (F_tot.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
          ((F_tot.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧') ≫ ((singleFunctor 𝒞 0).map isoG)⟦(1 : ℤ)⟧' := by
    have hmc : F_tot.mapDerivedCategory.map (cmpIso.inv ≫ (ofDoubleNegOne S_E.f).conormalExtClass G_sh c_id) =
        F_tot.mapDerivedCategory.map cmpIso.inv ≫ F_tot.mapDerivedCategory.map ((ofDoubleNegOne S_E.f).conormalExtClass G_sh c_id) :=
      F_tot.mapDerivedCategory.map_comp _ _
    rw [hmc]; simp only [← Category.assoc] at hcmp_iso ⊢; rw [hcmp_iso]
  have hpres_hom : (mapPresDoubleIso J R₂ B a₂ E α F_tot).hom = (mapDoubleIso F_tot S_E.f).hom := by
    apply from_double_hom_ext
    · rw [mapPresDoubleIso, mapTwoTermIso_hom_f₀, mapDoubleIso_hom_f₀]; rfl
    · rw [mapPresDoubleIso, mapTwoTermIso_hom_f₁, mapDoubleIso_hom_f₁]; rfl
  have hmap_ext := mapDerivedCategory_conormalExtClass F_tot S_E.f c_id
  have hpre := conormalExtClass_precomp_double back_tot (G_Ω.map b₀) (G_Ω.map b₁)
    (by dsimp only [back_tot]; rw [comp_f, comp_f, mapDoubleIso_hom_f₀, mapDoubleIso_inv_f₀, Functor.mapHomologicalComplex_map_f]
        exact map_double_conj_eq G_Ω (doubleXIso₀ (F_X.map S_c.f) upRel) (doubleXIso₀ (F_X.map S_E.f) upRel) b₀ (back_x.f (-1)) _ _ hb₀)
    (by dsimp only [back_tot]; rw [comp_f, comp_f, mapDoubleIso_hom_f₁, mapDoubleIso_inv_f₁, Functor.mapHomologicalComplex_map_f]
        exact map_double_conj_eq G_Ω (doubleXIso₁ (F_X.map S_c.f) upRel (by decide)) (doubleXIso₁ (F_X.map S_E.f) upRel (by decide)) b₁ (back_x.f 0) _ _ hb₁)
    (F_tot.map c_id)
  have hstep1 : DerivedCategory.Q.map back_tot ≫ (ofDoubleNegOne (F_tot.map S_E.f)).conormalExtClass (F_tot.obj G_sh) (F_tot.map c_id) ≫
        ((singleFunctor 𝒞 0).map isoG)⟦(1 : ℤ)⟧' =
      (ofDoubleNegOne (F_tot.map S_c.f)).conormalExtClass H (G_Ω.map (b₀ ≫ F_X.map c_id) ≫ isoG) := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hpre)).trans ?_
    dsimp only [AlgebraicGeometry.RingedSpaceThickening.NaiveCotangentTwoTerm.conormalExtClass]
    refine (Category.assoc _ _ _).trans ?_
    rw [← (shiftFunctor (DerivedCategory 𝒞) (1 : ℤ)).map_comp, ← (singleFunctor 𝒞 0).map_comp]
    have hmc : G_Ω.map b₀ ≫ F_tot.map c_id = G_Ω.map (b₀ ≫ F_X.map c_id) := (G_Ω.map_comp b₀ (F_X.map c_id)).symm
    exact congrArg (fun m => (ofDoubleNegOne (F_tot.map S_c.f)).proj ≫
      (shiftFunctor (DerivedCategory 𝒞) (1 : ℤ)).map ((singleFunctor 𝒞 0).map (m ≫ isoG))) hmc
  exact hreass.trans ((congrArg (fun x => DerivedCategory.Q.map back_tot ≫ x ≫ ((singleFunctor 𝒞 0).map isoG)⟦(1 : ℤ)⟧')
    ((congrArg (fun h => DerivedCategory.Q.map h ≫ _) hpres_hom).trans hmap_ext)).trans hstep1)

private lemma extOneToBaseΩ_stalk_derived_site
    (R₂ R₁ B : Sheaf J CommRingCat.{u}) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁)
    {𝒟 : Type*} [Category* 𝒟] [Abelian 𝒟] [HasExt.{u} 𝒟]
    (F : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B) ⥤ 𝒟) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {Cot_sh G_sh : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf B)}
    (S_u : ShortComplex 𝒟) (hS_u : S_u.ShortExact) (G_tgt : 𝒟)
    (f_nl : Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R₁ B a₁ ⟶
      (HomologicalComplex.single _ upC 0).obj Cot_sh)
    (ext_sh : (singleFunctor _ 0).obj Cot_sh ⟶ ((singleFunctor _ 0).obj G_sh)⟦(1 : ℤ)⟧)
    (isoCot : F.obj Cot_sh ≅ S_u.X₃) (isoG : F.obj G_sh ⟶ G_tgt)
    (L_neg : F.obj (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).X₁ ⟶ S_u.X₁)
    (L₀ : F.obj (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).X₂ ⟶ S_u.X₂)
    (hL_sq : F.map (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f ≫ L₀ = L_neg ≫ S_u.f)
    (hchain : (mapCanonDoubleIso J R₁ B a₁ F).hom ≫ (F.mapHomologicalComplex upC).map f_nl ≫
        (F.mapCochainComplexSingleFunctor 0).hom.app Cot_sh ≫ (HomologicalComplex.single 𝒟 upC 0).map isoCot.hom =
      mkDoubleHom L_neg L₀ hL_sq ≫ mkHomToSingle S_u.g S_u.zero)
    (φ_ext : S_u.X₁ ⟶ G_tgt)
    (hExt_hom : ((singleFunctor 𝒟 0).map isoCot.inv ≫ (F.mapDerivedCategorySingleFunctor 0).inv.app Cot_sh ≫
        F.mapDerivedCategory.map ext_sh ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫ ((singleFunctor 𝒟 0).map isoG)⟦(1 : ℤ)⟧') =
      (hS_u.extClass.comp (Abelian.Ext.mk₀ φ_ext) (add_zero 1)).hom)
    (rel : Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R₂ B (ρ ≫ a₁) ⟶
      Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} J R₁ B a₁)
    (hrel : rel = relativeNaiveCotangentComplexMap.{u, u, u} J R₂ R₁ B ρ a₁) :
    DerivedCategory.Q.map (mapCanonPresDoubleIso J R₂ B (ρ ≫ a₁) F).hom ≫ F.mapDerivedCategoryFactors.inv.app _ ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map rel ≫ DerivedCategory.Q.map f_nl ≫ ext_sh) ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫ ((singleFunctor 𝒟 0).map isoG)⟦(1 : ℤ)⟧' =
      (ofDoubleNegOne (F.map (Stacks.SheafOfModules.presentationConormalSequence.{u, u, u, u} J R₂ B (ρ ≫ a₁)
        (underlyingPresheaf J B) (𝟙 _)).f)).conormalExtClass
        G_tgt (F.map (conormalBaseMapAbs0 J R₂ R₁ B a₁ ρ) ≫ L_neg ≫ φ_ext) := by
  let L_u := mkDoubleHom L_neg L₀ hL_sq
  have hQ_nl : DerivedCategory.Q.map (mapCanonDoubleIso J R₁ B a₁ F).hom ≫ F.mapDerivedCategoryFactors.inv.app _ ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map f_nl) ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app Cot_sh ≫
        (singleFunctor 𝒟 0).map isoCot.hom =
      DerivedCategory.Q.map L_u ≫ DerivedCategory.Q.map (mkHomToSingle S_u.g S_u.zero) :=
    (exact_Q_map_nlChainToSingle F (mapCanonDoubleIso J R₁ B a₁ F) f_nl isoCot.hom hchain).trans
      (DerivedCategory.Q.map_comp _ _)
  have h_cancel : ((F.mapDerivedCategorySingleFunctor 0).hom.app Cot_sh ≫ (singleFunctor 𝒟 0).map isoCot.hom) ≫
      ((singleFunctor 𝒟 0).map isoCot.inv ≫ (F.mapDerivedCategorySingleFunctor 0).inv.app Cot_sh) =
      𝟙 (F.mapDerivedCategory.obj ((singleFunctor _ 0).obj Cot_sh)) := by
    rw [Category.assoc, ← Category.assoc ((singleFunctor 𝒟 0).map isoCot.hom), ← (singleFunctor 𝒟 0).map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (F.mapDerivedCategorySingleFunctor 0).hom_inv_id_app Cot_sh
  have h_tot_s : DerivedCategory.Q.map (mapCanonDoubleIso J R₁ B a₁ F).hom ≫ F.mapDerivedCategoryFactors.inv.app _ ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map f_nl ≫ ext_sh) ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫ ((singleFunctor 𝒟 0).map isoG)⟦(1 : ℤ)⟧' =
      (ofDoubleNegOne (F.map (canonicalConormalSequence.{u, u, u, u} J R₁ B a₁).f)).conormalExtClass G_tgt (L_neg ≫ φ_ext) := by
    have hsplit : DerivedCategory.Q.map (mapCanonDoubleIso J R₁ B a₁ F).hom ≫ F.mapDerivedCategoryFactors.inv.app _ ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map f_nl ≫ ext_sh) ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫ ((singleFunctor 𝒟 0).map isoG)⟦(1 : ℤ)⟧' =
        (DerivedCategory.Q.map (mapCanonDoubleIso J R₁ B a₁ F).hom ≫ F.mapDerivedCategoryFactors.inv.app _ ≫
          F.mapDerivedCategory.map (DerivedCategory.Q.map f_nl) ≫
          (F.mapDerivedCategorySingleFunctor 0).hom.app Cot_sh ≫ (singleFunctor 𝒟 0).map isoCot.hom) ≫
        ((singleFunctor 𝒟 0).map isoCot.inv ≫ (F.mapDerivedCategorySingleFunctor 0).inv.app Cot_sh ≫
          F.mapDerivedCategory.map ext_sh ≫
          (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
          ((F.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫ ((singleFunctor 𝒟 0).map isoG)⟦(1 : ℤ)⟧') := by
      conv_lhs => rw [F.mapDerivedCategory.map_comp, ← Category.id_comp (F.mapDerivedCategory.map ext_sh), ← h_cancel]
      simp only [Category.assoc]
    refine hsplit.trans ?_
    rw [hQ_nl, hExt_hom, Category.assoc, Q_map_mkHomToSingle_comp_extClass S_u hS_u G_tgt φ_ext]
    exact conormalExtClass_precomp_double L_u L_neg L₀ (mkDoubleHom_f_negOne L_neg L₀ hL_sq)
      (mkDoubleHom_f_zero L_neg L₀ hL_sq) φ_ext
  have hm := rel0_eq_mkDoubleHom J R₂ R₁ B a₁ ρ F
  have hnat_rel := F.mapDerivedCategoryFactors.inv.naturality rel; dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_rel
  have hcomp_eq : (mapCanonPresDoubleIso J R₂ B (ρ ≫ a₁) F).hom ≫ (F.mapHomologicalComplex upC).map rel =
      ((mapCanonPresDoubleIso J R₂ B (ρ ≫ a₁) F).hom ≫ (F.mapHomologicalComplex upC).map
        (relativeNaiveCotangentComplexMap.{u, u, u} J R₂ R₁ B ρ a₁) ≫ (mapCanonDoubleIso J R₁ B a₁ F).inv) ≫
      (mapCanonDoubleIso J R₁ B a₁ F).hom := by
    rw [hrel, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hrel_step : (DerivedCategory.Q.map (mapCanonPresDoubleIso J R₂ B (ρ ≫ a₁) F).hom ≫
        F.mapDerivedCategoryFactors.inv.app _) ≫ F.mapDerivedCategory.map (DerivedCategory.Q.map rel) =
      (DerivedCategory.Q.map (mkDoubleHom (F.map (conormalBaseMapAbs0 J R₂ R₁ B a₁ ρ))
          (F.map (trivTensorBaseMapAbs0 J R₂ R₁ B a₁ ρ)) (by rw [← F.map_comp, ← F.map_comp, conormalBaseMapAbs0_comp_f])) ≫
        DerivedCategory.Q.map (mapCanonDoubleIso J R₁ B a₁ F).hom) ≫ F.mapDerivedCategoryFactors.inv.app _ := by
    rw [Category.assoc, ← hnat_rel, ← Category.assoc, ← DerivedCategory.Q.map_comp, hcomp_eq, hm, DerivedCategory.Q.map_comp]
  rw [F.mapDerivedCategory.map_comp]
  simp only [← Category.assoc]
  rw [hrel_step]
  simp only [Category.assoc]
  rw [h_tot_s]
  exact conormalExtClass_precomp_double _ (F.map (conormalBaseMapAbs0 J R₂ R₁ B a₁ ρ))
    (F.map (trivTensorBaseMapAbs0 J R₂ R₁ B a₁ ρ)) (mkDoubleHom_f_negOne _ _ _) (mkDoubleHom_f_zero _ _ _) _

end AbstractSite

/-! ### Stalk Kähler interface for the canonical conormal sequence -/

section CanonicalStalkKaehler

set_option backward.isDefEq.respectTransparency false in
/-- Scalar multiplication of `stalkR B x` on a `stalkR B x`-module `M`. -/
def stalkModSmul {X : TopCat.{u}} (B : Sheaf (siteTop X) CommRingCat.{u}) (x : X)
    {M : ModuleCat.{u} (stalkR B x)} (r : stalkR B x) (ξ : M) : M :=
  r • ξ

set_option backward.isDefEq.respectTransparency false in
/-- Ring equivalence from `stalkR B x` to the underlying ring stalk `ToType (TopCat.Presheaf.stalk B.obj x)`. -/
def stalkRingEquiv {X : TopCat.{u}} (B : Sheaf (siteTop X) CommRingCat.{u}) (x : X) :
    stalkR B x ≃+* ToType (TopCat.Presheaf.stalk B.obj x) :=
  commStalkRingEquiv B.obj x

/-- Germ at `x` of the canonical variable tensor differential `1 ⊗ d([s])`. -/
def canStalkGermTd {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B)
    (x : X) (U : Opens X) (hx : x ∈ U) (s : B.obj.obj (op U)) :
    (stalkF B x).obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂ :=
  (modGerm (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂ U x hx).hom
    (tensorDifferential.{u, u, u, u} (siteTop X) R (presFree R (underlyingPresheaf (siteTop X) B)) B
      (presCoeff R (underlyingPresheaf (siteTop X) B)) (canonicalPresentation (siteTop X) R B a) (op U)
      ((freeAlgebraSheafVariable (siteTop X) R (underlyingPresheaf (siteTop X) B)).app (op U) s))

/-- Additive equivalence from the stalk of the canonical tensor-differentials sheaf to the
cotangent space of `Rₓ → Bₓ`. -/
def canStalkToCotSpaceEquiv {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u})
    (a : R ⟶ B) (x : X) :
    ((stalkF B x).obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂) ≃+
      @Algebra.Extension.CotangentSpace (ToType (TopCat.Presheaf.stalk R.obj x))
        (ToType (TopCat.Presheaf.stalk B.obj x)) _ _ (algebraStalk a.hom x)
        (@Algebra.Generators.toExtension (ToType (TopCat.Presheaf.stalk R.obj x))
          (ToType (TopCat.Presheaf.stalk B.obj x)) (ToType (TopCat.Presheaf.stalk B.obj x)) _ _
          (algebraStalk a.hom x)
          (@Algebra.Generators.self (ToType (TopCat.Presheaf.stalk R.obj x))
            (ToType (TopCat.Presheaf.stalk B.obj x)) _ _ (algebraStalk a.hom x))) := by
  let _ := algebraStalk a.hom x
  exact naiveCotangentStalkCotangentSpaceEquiv R B a x

set_option backward.isDefEq.respectTransparency false in
/-- Scalar compatibility of `canStalkToCotSpaceEquiv`. -/
lemma canStalkToCotSpaceEquiv_smul {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u})
    (a : R ⟶ B) (x : X) (r : stalkR B x)
    (ξ : (stalkF B x).obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂) :
    let _ := algebraStalk a.hom x
    canStalkToCotSpaceEquiv R B a x (stalkModSmul B x r ξ) =
      stalkRingEquiv B x r • canStalkToCotSpaceEquiv R B a x ξ := by
  intro _; let _ := moduleRingStalkCotangentSpace R B a x
  exact naiveCotangentStalkCotangentSpaceEquiv_linear R B a x r ξ

/-- Scalar compatibility of `(canStalkToCotSpaceEquiv R B a x).symm`. -/
lemma canStalkToCotSpaceEquiv_symm_smul {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u})
    (a : R ⟶ B) (x : X) (b : ToType (TopCat.Presheaf.stalk B.obj x))
    (t : @Algebra.Extension.CotangentSpace (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk B.obj x)) _ _ (algebraStalk a.hom x)
      (@Algebra.Generators.toExtension (ToType (TopCat.Presheaf.stalk R.obj x))
        (ToType (TopCat.Presheaf.stalk B.obj x)) (ToType (TopCat.Presheaf.stalk B.obj x)) _ _
        (algebraStalk a.hom x)
        (@Algebra.Generators.self (ToType (TopCat.Presheaf.stalk R.obj x))
          (ToType (TopCat.Presheaf.stalk B.obj x)) _ _ (algebraStalk a.hom x)))) :
    let _ := algebraStalk a.hom x
    (canStalkToCotSpaceEquiv R B a x).symm (b • t) =
      stalkModSmul B x ((stalkRingEquiv B x).symm b) ((canStalkToCotSpaceEquiv R B a x).symm t) := by
  intro _; apply (canStalkToCotSpaceEquiv R B a x).injective
  rw [(canStalkToCotSpaceEquiv R B a x).apply_symm_apply, canStalkToCotSpaceEquiv_smul,
    (canStalkToCotSpaceEquiv R B a x).apply_symm_apply, (stalkRingEquiv B x).apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private lemma canStalkToCotSpaceEquiv_eq_naive {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B) (x : X)
    (ξ₁ : (stalkF B x).obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂)
    (ξ₂ : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (tensorDifferentialsSheaf (siteTop X) R
      (presFree R (underlyingPresheaf (siteTop X) B)) B (presCoeff R (underlyingPresheaf (siteTop X) B))
      (presMap R B a (underlyingPresheaf (siteTop X) B) (𝟙 _))).val.presheaf x)) (hξ : HEq ξ₁ ξ₂) :
    let _ := algebraStalk a.hom x
    canStalkToCotSpaceEquiv R B a x ξ₁ = naiveCotangentStalkCotangentSpaceEquiv R B a x ξ₂ := by cases hξ; rfl

private lemma heq_modGerm_td_of_eq {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u})
    (x : X) (U : Opens X) (hx : x ∈ U) (s : B.obj.obj (op U))
    {φ₁ φ₂ : presFree R (underlyingPresheaf (siteTop X) B) ⟶ B}
    [Presheaf.IsLocallySurjective (siteTop X) φ₁.hom]
    [Presheaf.IsLocallySurjective (siteTop X) φ₂.hom] (hφ : φ₁ = φ₂) :
    HEq ((modGerm (tensorDifferentialsSheaf (siteTop X) R (presFree R (underlyingPresheaf (siteTop X) B)) B
          (presCoeff R (underlyingPresheaf (siteTop X) B)) φ₁) U x hx).hom
        (tensorDifferential.{u, u, u, u} (siteTop X) R (presFree R (underlyingPresheaf (siteTop X) B)) B
          (presCoeff R (underlyingPresheaf (siteTop X) B)) φ₁ (op U)
          ((freeAlgebraSheafVariable (siteTop X) R (underlyingPresheaf (siteTop X) B)).app (op U) s)))
      ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (tensorDifferentialsSheaf (siteTop X) R
          (presFree R (underlyingPresheaf (siteTop X) B)) B (presCoeff R (underlyingPresheaf (siteTop X) B)) φ₂).val.presheaf U x hx).hom
        (tensorDifferential.{u, u, u, u} (siteTop X) R (presFree R (underlyingPresheaf (siteTop X) B)) B
          (presCoeff R (underlyingPresheaf (siteTop X) B)) φ₂ (op U)
          ((freeAlgebraSheafVariable (siteTop X) R (underlyingPresheaf (siteTop X) B)).app (op U) s))) := by
  subst hφ; rfl

/-- Image of the germ of `1 ⊗ d([s])` under `canStalkToCotSpaceEquiv`. -/
lemma canStalkToCotSpaceEquiv_germ_td {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u})
    (a : R ⟶ B) (x : X) (U : Opens X) (hx : x ∈ U) (s : B.obj.obj (op U)) :
    let _ := algebraStalk a.hom x
    let R_st := ToType (TopCat.Presheaf.stalk R.obj x); let B_X := ToType (TopCat.Presheaf.stalk B.obj x)
    let _ : Algebra (MvPolynomial B_X R_st) B_X := (Algebra.Generators.self R_st B_X).toExtension.algebra₂
    canStalkToCotSpaceEquiv R B a x (canStalkGermTd R B a x U hx s) =
      ((KaehlerDifferential.mvPolynomialBasis R_st B_X).baseChange B_X) ((TopCat.Presheaf.germ B.obj U x hx).hom s) := by
  intro _ R_st B_X _
  let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds x)) := Classical.decEq _
  let φ_pres := presMap R B a (underlyingPresheaf (siteTop X) B) (𝟙 _)
  have h_heq : HEq (canStalkGermTd R B a x U hx s)
      ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (tensorDifferentialsSheaf (siteTop X) R
          (presFree R (underlyingPresheaf (siteTop X) B)) B (presCoeff R (underlyingPresheaf (siteTop X) B)) φ_pres).val.presheaf U x hx).hom
        (tensorDifferential.{u, u, u, u} (siteTop X) R (presFree R (underlyingPresheaf (siteTop X) B)) B
          (presCoeff R (underlyingPresheaf (siteTop X) B)) φ_pres (op U)
          ((freeAlgebraSheafVariable (siteTop X) R (underlyingPresheaf (siteTop X) B)).app (op U) s))) := by
    dsimp only [canStalkGermTd, canonicalConormalSequence, Stacks.Sites.Conormal.conormalSequence]
    exact heq_modGerm_td_of_eq R B x U hx s (Stacks.SheafOfModules.presentation_id (siteTop X) R B a).symm
  rw [canStalkToCotSpaceEquiv_eq_naive R B a x _ _ h_heq, naiveCotangentStalkCotangentSpaceEquiv_apply]
  dsimp only [tensorDifferential]
  rw [cotangentSpaceStalkLinearEquiv_germ_tmul_d]
  refine (CotangentSpace.map_tmul (canonicalStalkExtensionHom R B a x) _ _).trans ?_
  have h_left : (algebraMap B_X B_X) (Stacks.Sites.Conormal.stalkQuotientLinearEquiv φ_pres.hom x
      (Stacks.Sites.Conormal.germQuotientₛₗ φ_pres.hom x U hx 1)) = 1 := by
    have hg1 : Stacks.Sites.Conormal.germQuotientₛₗ φ_pres.hom x U hx 1 = 1 := by
      change Ideal.Quotient.mk _ ((TopCat.Presheaf.germ (presFree R (underlyingPresheaf (siteTop X) B)).obj U x hx).hom 1) = 1
      rw [map_one]; rfl
    change (algebraMap B_X B_X) ((Stacks.Sites.Conormal.stalkQuotientAlgEquiv φ_pres.hom x)
      (Stacks.Sites.Conormal.germQuotientₛₗ φ_pres.hom x U hx 1)) = 1
    rw [hg1, map_one, map_one]
  have h_var : (canonicalStalkExtensionHom R B a x).toAlgHom ((TopCat.Presheaf.germ
      (presFree R (underlyingPresheaf (siteTop X) B)).obj U x hx).hom
      ((freeAlgebraSheafVariable (siteTop X) R (underlyingPresheaf (siteTop X) B)).app (op U) s)) =
      MvPolynomial.X ((TopCat.Presheaf.germ B.obj U x hx).hom s) := by
    change (MvPolynomial.rename (Equiv.ofBijective _ (Stacks.SheafOfModules.bijective_presentationStalkVariable_id B x)))
      (Stacks.Sites.FreeAlgebra.freeAlgebraSheafStalkRingEquiv R (underlyingPresheaf (siteTop X) B) x
        ((TopCat.Presheaf.germ (presFree R (underlyingPresheaf (siteTop X) B)).obj U x hx).hom _)) = _
    rw [freeAlgebraSheafStalkRingEquiv_variable, MvPolynomial.rename_X, Equiv.ofBijective_apply, presentationStalkVariable_germ]; rfl
  exact (congrArg₂ (fun (b : B_X) (y : MvPolynomial B_X R_st) =>
      b ⊗ₜ[MvPolynomial B_X R_st] KaehlerDifferential.D R_st (MvPolynomial B_X R_st) y) h_left h_var).trans
    (by rw [Module.Basis.baseChange_apply, KaehlerDifferential.mvPolynomialBasis_apply])

/-- Linear map from the cotangent space of `R_st → B_X` to `RestrictScalars B_X R_z Ω[R_z / k]`. -/
def cotSpaceToKaehler {R_st B_X k R_z : Type u} [CommRing R_st] [CommRing B_X]
    [CommRing k] [CommRing R_z] [Algebra R_st B_X] [Algebra k R_z] [Algebra B_X R_z] :
    (Algebra.Generators.self R_st B_X).toExtension.CotangentSpace →ₗ[B_X]
      RestrictScalars B_X R_z Ω[R_z ⁄ k] :=
  let _ : Algebra (MvPolynomial B_X R_st) B_X := (Algebra.Generators.self R_st B_X).toExtension.algebra₂
  ((KaehlerDifferential.mvPolynomialBasis R_st B_X).baseChange B_X).constr ℕ fun y =>
    (RestrictScalars.addEquiv B_X R_z Ω[R_z ⁄ k]).symm (KaehlerDifferential.D k R_z (algebraMap B_X R_z y))

/-- Value of `cotSpaceToKaehler` on a basis vector `b` of `Ω[R_st[B_X]/R_st] ⊗ B_X`. -/
lemma cotSpaceToKaehler_basis {R_st B_X k R_z : Type u} [CommRing R_st] [CommRing B_X]
    [CommRing k] [CommRing R_z] [Algebra R_st B_X] [Algebra k R_z] [Algebra B_X R_z] (b : B_X) :
    let _ : Algebra (MvPolynomial B_X R_st) B_X := (Algebra.Generators.self R_st B_X).toExtension.algebra₂
    (RestrictScalars.addEquiv B_X R_z Ω[R_z ⁄ k])
      (cotSpaceToKaehler (R_st := R_st) (k := k) (R_z := R_z)
        (((KaehlerDifferential.mvPolynomialBasis R_st B_X).baseChange B_X) b)) =
      KaehlerDifferential.D k R_z (algebraMap B_X R_z b) := by
  intro _
  exact (congrArg (RestrictScalars.addEquiv B_X R_z Ω[R_z ⁄ k])
    (Module.Basis.constr_basis ((KaehlerDifferential.mvPolynomialBasis R_st B_X).baseChange B_X) ℕ
      (fun y => (RestrictScalars.addEquiv B_X R_z Ω[R_z ⁄ k]).symm
        (KaehlerDifferential.D k R_z (algebraMap B_X R_z y))) b)).trans
    ((RestrictScalars.addEquiv B_X R_z Ω[R_z ⁄ k]).apply_symm_apply _)

/-- Canonical additive map from the stalk of `(canonicalConormalSequence ...).X₂` to `Ω[R_z / k]`
sending `1 ⊗ d([s])` to `D(f_XtoRz(s))`. -/
def canStalkToKaehler {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u})
    (a : R ⟶ B) (x : X) (k R_z : Type u) [CommRing k] [CommRing R_z] [Algebra k R_z]
    (f_XtoRz : ToType (TopCat.Presheaf.stalk B.obj x) →+* R_z) :
    ((stalkF B x).obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂) →+ Ω[R_z ⁄ k] :=
  let _ := algebraStalk a.hom x
  let B_X := ToType (TopCat.Presheaf.stalk B.obj x)
  let _ : Algebra B_X R_z := f_XtoRz.toAlgebra
  AddMonoidHom.mk'
    (fun ξ => (RestrictScalars.addEquiv B_X R_z Ω[R_z ⁄ k])
      (cotSpaceToKaehler (canStalkToCotSpaceEquiv R B a x ξ)))
    fun _ _ => by rw [map_add, map_add, map_add]

/-- Scalar compatibility of `canStalkToKaehler`. -/
lemma canStalkToKaehler_smul {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u})
    (a : R ⟶ B) (x : X) (k R_z : Type u) [CommRing k] [CommRing R_z] [Algebra k R_z]
    (f_XtoRz : ToType (TopCat.Presheaf.stalk B.obj x) →+* R_z) (r : stalkR B x)
    (ξ : (stalkF B x).obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂) :
    canStalkToKaehler R B a x k R_z f_XtoRz (stalkModSmul B x r ξ) =
      f_XtoRz (stalkRingEquiv B x r) • canStalkToKaehler R B a x k R_z f_XtoRz ξ := by
  dsimp only [canStalkToKaehler, AddMonoidHom.mk', AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  let _ := algebraStalk a.hom x; let B_X := ToType (TopCat.Presheaf.stalk B.obj x)
  let _ : Algebra B_X R_z := f_XtoRz.toAlgebra
  rw [canStalkToCotSpaceEquiv_smul, cotSpaceToKaehler.map_smul, RestrictScalars.addEquiv_map_smul]
  rfl

/-- Evaluation of `canStalkToKaehler` on variable tensor differentials `1 ⊗ d([s])`. -/
lemma canStalkToKaehler_germ_td {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u})
    (a : R ⟶ B) (x : X) (k R_z : Type u) [CommRing k] [CommRing R_z] [Algebra k R_z]
    (f_XtoRz : ToType (TopCat.Presheaf.stalk B.obj x) →+* R_z) (U : Opens X) (hx : x ∈ U) (s : B.obj.obj (op U)) :
    canStalkToKaehler R B a x k R_z f_XtoRz (canStalkGermTd R B a x U hx s) =
      KaehlerDifferential.D k R_z (f_XtoRz ((TopCat.Presheaf.germ B.obj U x hx).hom s)) := by
  dsimp only [canStalkToKaehler, AddMonoidHom.mk', AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  let _ := algebraStalk a.hom x; let B_X := ToType (TopCat.Presheaf.stalk B.obj x)
  let _ : Algebra B_X R_z := f_XtoRz.toAlgebra
  rw [canStalkToCotSpaceEquiv_germ_td]
  exact cotSpaceToKaehler_basis (R_st := ToType (TopCat.Presheaf.stalk R.obj x)) (k := k) (R_z := R_z) _

/-- Extensionality for `Bₓ`-semilinear additive maps out of the stalk of
`(canonicalConormalSequence ...).X₂` on germs of `1 ⊗ d([s])`. -/
lemma canStalk_ext {X : TopCat.{u}} (R B : Sheaf (siteTop X) CommRingCat.{u})
    (a : R ⟶ B) (x : X) {N : Type*} [AddCommMonoid N] [Module (ToType (TopCat.Presheaf.stalk B.obj x)) N]
    (φ ψ : ((stalkF B x).obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂) →+ N)
    (hφ : ∀ (r : stalkR B x)
      (ξ : (stalkF B x).obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂),
      φ (stalkModSmul B x r ξ) = stalkRingEquiv B x r • φ ξ)
    (hψ : ∀ (r : stalkR B x)
      (ξ : (stalkF B x).obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R B a).X₂),
      ψ (stalkModSmul B x r ξ) = stalkRingEquiv B x r • ψ ξ)
    (htd : ∀ (U : Opens X) (hx : x ∈ U) (s : B.obj.obj (op U)),
      φ (canStalkGermTd R B a x U hx s) = ψ (canStalkGermTd R B a x U hx s)) :
    φ = ψ := by
  let _ := algebraStalk a.hom x
  let R_st := ToType (TopCat.Presheaf.stalk R.obj x); let B_X := ToType (TopCat.Presheaf.stalk B.obj x)
  let _ : Algebra (MvPolynomial B_X R_st) B_X := (Algebra.Generators.self R_st B_X).toExtension.algebra₂
  let e_sp := canStalkToCotSpaceEquiv R B a x
  let Lφ : (Algebra.Generators.self R_st B_X).toExtension.CotangentSpace →ₗ[B_X] N :=
    { toFun := fun t => φ (e_sp.symm t)
      map_add' := fun _ _ => by rw [map_add, map_add]
      map_smul' := fun b t => by
        change φ (e_sp.symm (b • t)) = b • φ (e_sp.symm t)
        rw [canStalkToCotSpaceEquiv_symm_smul R B a x b t, hφ, RingEquiv.apply_symm_apply] }
  let Lψ : (Algebra.Generators.self R_st B_X).toExtension.CotangentSpace →ₗ[B_X] N :=
    { toFun := fun t => ψ (e_sp.symm t)
      map_add' := fun _ _ => by rw [map_add, map_add]
      map_smul' := fun b t => by
        change ψ (e_sp.symm (b • t)) = b • ψ (e_sp.symm t)
        rw [canStalkToCotSpaceEquiv_symm_smul R B a x b t, hψ, RingEquiv.apply_symm_apply] }
  have hlin : Lφ = Lψ := ((KaehlerDifferential.mvPolynomialBasis R_st B_X).baseChange B_X).ext fun y => by
    obtain ⟨U, hx, s_y, rfl⟩ := exists_germ_eq B.obj y
    change φ (e_sp.symm _) = ψ (e_sp.symm _)
    rw [← canStalkToCotSpaceEquiv_germ_td R B a x U hx s_y]
    change φ (e_sp.symm (e_sp _)) = ψ (e_sp.symm (e_sp _))
    rw [e_sp.symm_apply_apply]; exact htd U hx s_y
  ext ξ; have hres := LinearMap.congr_fun hlin (e_sp ξ)
  dsimp only [Lφ, Lψ, LinearMap.coe_mk, AddHom.coe_mk] at hres
  rw [e_sp.symm_apply_apply] at hres; exact hres

end CanonicalStalkKaehler

/-! ### Abstract derived-category comparison helpers -/

/-- Abstract-site comparison relating the derived-category extension class of a presented
square-zero extension to the stalk `conormalExtClass` of `stalkBackConormalHom ≫ stalkF.map c_id`. -/
lemma algebraSquareZero_stalk_extClass_abs
    {X : TopCat.{u}} (R₂ B : Sheaf (siteTop X) CommRingCat.{u}) (a₂ : R₂ ⟶ B)
    (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    [Presheaf.IsLocallySurjective (siteTop X) (Stacks.SheafOfModules.presentation (siteTop X) R₂ B a₂ E α).hom]
    (x : X) [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]
    (G_sh : SheafOfModules.{u} (tenRing B)) {R_Ω : Type u} [CommRing R_Ω] (H : ModuleCat.{u} R_Ω)
    (G_Ω : ModuleCat.{u} (stalkR B x) ⥤ ModuleCat.{u} R_Ω)
    [G_Ω.Additive] [Limits.PreservesFiniteLimits G_Ω] [Limits.PreservesFiniteColimits G_Ω]
    [(stalkF B x ⋙ G_Ω).Additive] [Limits.PreservesFiniteLimits (stalkF B x ⋙ G_Ω)]
    [Limits.PreservesFiniteColimits (stalkF B x ⋙ G_Ω)]
    (c_id : (presSeq R₂ B a₂ E α).X₁ ⟶ G_sh) (isoG : G_Ω.obj ((stalkF B x).obj G_sh) ⟶ H)
    (cmpIso : DerivedCategory.Q.obj
        (Stacks.SheafOfModules.presentationNaiveCotangentComplex.{u, u, u, u} (siteTop X) R₂ B a₂ E α) ≅
      DerivedCategory.Q.obj (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} (siteTop X) R₂ B a₂))
    (hcmp : cmpIso.hom = DerivedCategory.Q.map
      (Stacks.SheafOfModules.naiveCotangentComplexComparison.{u, u, u, u} (siteTop X) R₂ B a₂ E α)) :
    let F_tot := stalkF B x ⋙ G_Ω
    DerivedCategory.Q.map (mapCanonPresDoubleIso (siteTop X) R₂ B a₂ F_tot).hom ≫
        F_tot.mapDerivedCategoryFactors.inv.app _ ≫ F_tot.mapDerivedCategory.map (cmpIso.inv ≫
          (ofDoubleNegOne (presSeq R₂ B a₂ E α).f).conormalExtClass G_sh c_id) ≫
        (F_tot.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F_tot.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫
        ((singleFunctor (ModuleCat.{u} R_Ω) 0).map isoG)⟦(1 : ℤ)⟧' =
      (ofDoubleNegOne (F_tot.map (presSeq R₂ B a₂ (underlyingPresheaf (siteTop X) B) (𝟙 _)).f)).conormalExtClass H
        (G_Ω.map (stalkBackConormalHom R₂ B a₂ E α x ≫ (stalkF B x).map c_id) ≫ isoG) := by
  let _ : (stalkF B x).Additive := AlgebraicGeometry.SheafOfModules.stalkFunctor_additive _ _
  exact algebraSquareZero_stalk_extClass_site (siteTop X) R₂ B a₂ E α G_sh H (stalkF B x) G_Ω
    c_id isoG cmpIso hcmp (stalkBackChainMap R₂ B a₂ E α x)
    (stalkBackConormalHom R₂ B a₂ E α x) (stalkBackTensorHom R₂ B a₂ E α x)
    (stalkBackChainMap_f_negOne R₂ B a₂ E α x) (stalkBackChainMap_f_zero R₂ B a₂ E α x)
    (exact_Q_comp_eq_id G_Ω _ _ (stalk_Q_map_back_comp_cmp_eq_id R₂ B a₂ E α x))

/-- Abstract derived-category comparison along `rel` and `Q.map f_nl ≫ ext_sh` into `conormalExtClass`. -/
lemma extOneToBaseΩ_stalk_derived_abs
    {X : TopCat.{u}} (R₂ R₁ B : Sheaf (siteTop X) CommRingCat.{u})
    (a₂ : R₂ ⟶ B) (a₁ : R₁ ⟶ B) (ρ : R₂ ⟶ R₁) (hρ : a₂ = ρ ≫ a₁)
    {𝒟 : Type*} [Category* 𝒟] [Abelian 𝒟] [HasExt.{u} 𝒟]
    (F : SheafOfModules.{u} (tenRing B) ⥤ 𝒟) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F]
    {Cot_sh G_sh : SheafOfModules.{u} (tenRing B)} (S_u : ShortComplex 𝒟) (hS_u : S_u.ShortExact) (G_tgt : 𝒟)
    (rel : Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} (siteTop X) R₂ B a₂ ⟶
      Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} (siteTop X) R₁ B a₁)
    (hrel : rel = eqToHom (congrArg (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} (siteTop X) R₂ B) hρ) ≫
      spaceRelativeNaiveCotangentComplexMap R₂ R₁ B ρ a₁)
    (f_nl : Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} (siteTop X) R₁ B a₁ ⟶
      (HomologicalComplex.single _ upC 0).obj Cot_sh)
    (ext_sh : (singleFunctor _ 0).obj Cot_sh ⟶ ((singleFunctor _ 0).obj G_sh)⟦(1 : ℤ)⟧)
    (isoCot : F.obj Cot_sh ≅ S_u.X₃) (isoG : F.obj G_sh ⟶ G_tgt)
    (L_neg : F.obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R₁ B a₁).X₁ ⟶ S_u.X₁)
    (L₀ : F.obj (canonicalConormalSequence.{u, u, u, u} (siteTop X) R₁ B a₁).X₂ ⟶ S_u.X₂)
    (hL_sq : F.map (canonicalConormalSequence.{u, u, u, u} (siteTop X) R₁ B a₁).f ≫ L₀ = L_neg ≫ S_u.f)
    (hchain : (mapCanonDoubleIso (siteTop X) R₁ B a₁ F).hom ≫ (F.mapHomologicalComplex upC).map f_nl ≫
        (F.mapCochainComplexSingleFunctor 0).hom.app Cot_sh ≫ (HomologicalComplex.single 𝒟 upC 0).map isoCot.hom =
      mkDoubleHom L_neg L₀ hL_sq ≫ mkHomToSingle S_u.g S_u.zero)
    (φ_ext : S_u.X₁ ⟶ G_tgt)
    (hExt_hom : ((singleFunctor 𝒟 0).map isoCot.inv ≫ (F.mapDerivedCategorySingleFunctor 0).inv.app Cot_sh ≫
        F.mapDerivedCategory.map ext_sh ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫ ((singleFunctor 𝒟 0).map isoG)⟦(1 : ℤ)⟧') =
      (hS_u.extClass.comp (Abelian.Ext.mk₀ φ_ext) (add_zero 1)).hom) :
    DerivedCategory.Q.map (mapCanonPresDoubleIso (siteTop X) R₂ B a₂ F).hom ≫ F.mapDerivedCategoryFactors.inv.app _ ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map rel ≫ DerivedCategory.Q.map f_nl ≫ ext_sh) ≫
        (F.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app ((singleFunctor _ 0).obj G_sh) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app G_sh)⟦(1 : ℤ)⟧' ≫ ((singleFunctor 𝒟 0).map isoG)⟦(1 : ℤ)⟧' =
      (ofDoubleNegOne (F.map (presSeq R₂ B a₂ (underlyingPresheaf (siteTop X) B) (𝟙 _)).f)).conormalExtClass
        G_tgt (F.map (conormalBaseMapAbs (siteTop X) R₂ R₁ B a₂ a₁ ρ hρ) ≫ L_neg ≫ φ_ext) := by
  subst hρ; rw [eqToHom_refl, Category.id_comp] at hrel
  exact extOneToBaseΩ_stalk_derived_site (siteTop X) R₂ R₁ B a₁ ρ F S_u hS_u G_tgt
    f_nl ext_sh isoCot isoG L_neg L₀ hL_sq hchain φ_ext hExt_hom rel hrel

/-- Abstract factorization of `Ext¹` transport across `F_tot ≅ (pb ⋙ F_C) ⋙ E_2`. -/
lemma ext_stalk_decomp_abs {𝒜 ℬ 𝒞 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
    [Category* 𝒟] [Abelian 𝒜] [Abelian ℬ] [Abelian 𝒞] [Abelian 𝒟]
    [HasExt.{u} 𝒜] [HasExt.{u} ℬ] [HasExt.{u} 𝒞] [HasExt.{u} 𝒟]
    (F_tot : 𝒜 ⥤ 𝒟) (pb : 𝒜 ⥤ ℬ) (F_C : ℬ ⥤ 𝒞) (E_2 : 𝒞 ⥤ 𝒟)
    [F_tot.Additive] [Limits.PreservesFiniteLimits F_tot] [Limits.PreservesFiniteColimits F_tot]
    [pb.Additive] [Limits.PreservesFiniteLimits pb] [Limits.PreservesFiniteColimits pb]
    [F_C.Additive] [Limits.PreservesFiniteLimits F_C] [Limits.PreservesFiniteColimits F_C]
    [E_2.Additive] [Limits.PreservesFiniteLimits E_2] [Limits.PreservesFiniteColimits E_2]
    [(pb ⋙ F_C).Additive] [Limits.PreservesFiniteLimits (pb ⋙ F_C)]
    [Limits.PreservesFiniteColimits (pb ⋙ F_C)]
    [((pb ⋙ F_C) ⋙ E_2).Additive] [Limits.PreservesFiniteLimits ((pb ⋙ F_C) ⋙ E_2)]
    [Limits.PreservesFiniteColimits ((pb ⋙ F_C) ⋙ E_2)]
    {Cot_sh G_sh : 𝒜} {Cot_C G_C : ℬ} {Cot_Z G_Z : 𝒞} {Cot_Ω G_Ω : 𝒟}
    (τ_tot : F_tot ≅ (pb ⋙ F_C) ⋙ E_2)
    (ξ₀ : Abelian.Ext.{u} Cot_C G_C 1) (ext₁ : Abelian.Ext.{u} Cot_sh G_sh 1)
    (e_pb_cot : pb.obj Cot_sh ≅ Cot_C) (eG : pb.obj G_sh ≅ G_C)
    (e_cot_C : F_C.obj Cot_C ≅ Cot_Z) (e_G_C : F_C.obj G_C ≅ G_Z)
    (e_cot_Ω : E_2.obj Cot_Z ≅ Cot_Ω) (e_G_Ω : E_2.obj G_Z ≅ G_Ω)
    (isoCot : F_tot.obj Cot_sh ≅ Cot_Ω) (isoG : F_tot.obj G_sh ≅ G_Ω)
    (hcot_inv : isoCot.inv = (e_cot_Ω.inv ≫ E_2.map e_cot_C.inv ≫ E_2.map (F_C.map e_pb_cot.inv)) ≫
      τ_tot.inv.app Cot_sh)
    (hG_hom : isoG.hom = τ_tot.hom.app G_sh ≫
      (E_2.map (F_C.map eG.hom) ≫ E_2.map e_G_C.hom ≫ e_G_Ω.hom))
    (h_pb_cancel : ((Abelian.Ext.mk₀ e_pb_cot.inv).comp (Abelian.Ext.mapExactFunctor pb ext₁)
      (zero_add 1)).comp (Abelian.Ext.mk₀ eG.hom) (add_zero 1) = ξ₀) :
    ((Abelian.Ext.mk₀ isoCot.inv).comp (Abelian.Ext.mapExactFunctor F_tot ext₁) (zero_add 1)).comp
        (Abelian.Ext.mk₀ isoG.hom) (add_zero 1) =
      ((Abelian.Ext.mk₀ e_cot_Ω.inv).comp
        (Abelian.Ext.mapExactFunctor E_2
          (((Abelian.Ext.mk₀ e_cot_C.inv).comp (Abelian.Ext.mapExactFunctor F_C ξ₀)
            (zero_add 1)).comp (Abelian.Ext.mk₀ e_G_C.hom) (add_zero 1)))
        (zero_add 1)).comp (Abelian.Ext.mk₀ e_G_Ω.hom) (add_zero 1) := by
  have hτ : ((Abelian.Ext.mk₀ (τ_tot.inv.app Cot_sh)).comp
      (Abelian.Ext.mapExactFunctor F_tot ext₁) (zero_add 1)).comp
      (Abelian.Ext.mk₀ (τ_tot.hom.app G_sh)) (add_zero 1) =
      Abelian.Ext.mapExactFunctor ((pb ⋙ F_C) ⋙ E_2) ext₁ := by
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero,
      Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp ext₁ τ_tot.hom,
      ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Abelian.Ext.mk₀_comp_mk₀, τ_tot.inv_hom_id_app, Abelian.Ext.mk₀_id_comp]
  have h_pb_F_C : (((Abelian.Ext.mk₀ e_pb_cot.inv).mapExactFunctor F_C).comp
      ((Abelian.Ext.mapExactFunctor pb ext₁).mapExactFunctor F_C) (zero_add 1)).comp
      ((Abelian.Ext.mk₀ eG.hom).mapExactFunctor F_C) (add_zero 1) =
      Abelian.Ext.mapExactFunctor F_C ξ₀ := by
    rw [← Abelian.Ext.mapExactFunctor_comp, ← Abelian.Ext.mapExactFunctor_comp, h_pb_cancel]
  have h_E2 : ((Abelian.Ext.mk₀ (E_2.map e_cot_C.inv)).comp
      (((Abelian.Ext.mk₀ (E_2.map (F_C.map e_pb_cot.inv))).comp
        (Abelian.Ext.mapExactFunctor ((pb ⋙ F_C) ⋙ E_2) ext₁) (zero_add 1)).comp
        (Abelian.Ext.mk₀ (E_2.map (F_C.map eG.hom))) (add_zero 1)) (zero_add 1)).comp
      (Abelian.Ext.mk₀ (E_2.map e_G_C.hom)) (add_zero 1) =
      Abelian.Ext.mapExactFunctor E_2 (((Abelian.Ext.mk₀ e_cot_C.inv).comp
        (Abelian.Ext.mapExactFunctor F_C ξ₀) (zero_add 1)).comp
        (Abelian.Ext.mk₀ e_G_C.hom) (add_zero 1)) := by
    rw [Abelian.Ext.comp_mapExactFunctor, Abelian.Ext.comp_mapExactFunctor,
      ← Abelian.Ext.mapExactFunctor_mk₀ (F := E_2), ← Abelian.Ext.mapExactFunctor_mk₀ (F := E_2),
      ← Abelian.Ext.mapExactFunctor_mk₀ (F := E_2), ← Abelian.Ext.mapExactFunctor_mk₀ (F := E_2),
      ← Abelian.Ext.mapExactFunctor_comp, ← Abelian.Ext.mapExactFunctor_comp,
      ← Abelian.Ext.mapExactFunctor_comp, ← Abelian.Ext.mapExactFunctor_comp,
      ← Abelian.Ext.mapExactFunctor_mk₀ (F := F_C), ← Abelian.Ext.mapExactFunctor_mk₀ (F := F_C),
      h_pb_F_C]
  rw [hcot_inv, hG_hom, ← Abelian.Ext.mk₀_comp_mk₀ _ (τ_tot.inv.app Cot_sh),
    ← Abelian.Ext.mk₀_comp_mk₀ (τ_tot.hom.app G_sh) _,
    Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
    Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (add_zero 1),
    ← Abelian.Ext.comp_assoc _ (Abelian.Ext.mk₀ (τ_tot.hom.app G_sh)) _ (add_zero 1) (zero_add 0) (add_zero 1),
    hτ]
  refine Eq.trans ?_ (congrArg (fun x => ((Abelian.Ext.mk₀ e_cot_Ω.inv).comp x (zero_add 1)).comp
    (Abelian.Ext.mk₀ e_G_Ω.hom) (add_zero 1)) h_E2)
  apply Abelian.Ext.ext
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp,
    Functor.map_comp, Category.assoc]

end SimplyBranched.Deformation
