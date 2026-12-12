/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.Kisin.RGammaRestrictionCoherence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperGeometricFibreStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveConstantCoefficientTrace

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

attribute [-instance] Stacks.InverseSystem.AbelianGroupDerivedLift.instHasDerivedCategoryAb
attribute [local instance] HasDerivedCategory.standard

universe u

section AbstractNaturality

/-- Naturality of `Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso` along a cochain map
`φ : K ⟶ K'` in `CochainComplex A ℕ`. -/
private lemma mapHomologicalComplexExtendNatIso_naturality
    {A : Type (u + 2)} [Category.{u + 1} A] [Abelian A]
    {B : Type (u + 2)} [Category.{u + 1} B] [Abelian B]
    (F : A ⥤ B) [F.Additive] {K K' : CochainComplex A ℕ} (φ : K ⟶ K') :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat) ≫
      (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso F K').hom =
    (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso F K).hom ≫
      HomologicalComplex.extendMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) ComplexShape.embeddingUpNat := by
  let e := ComplexShape.embeddingUpNat
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  by_cases hi : 0 ≤ i
  · have h : e.f i.toNat = i := by simpa [e] using Int.toNat_of_nonneg hi
    dsimp only [Functor.mapHomologicalComplex_map_f,
      Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso,
      HomologicalComplex.Hom.isoOfComponents_hom_f]
    simp only [hi, ↓reduceDIte]
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [HomologicalComplex.extendMap_f φ ComplexShape.embeddingUpNat h,
      HomologicalComplex.extendMap_f ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
        ComplexShape.embeddingUpNat h]
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc]
    rw [← F.map_comp_assoc (HomologicalComplex.extendXIso K' ComplexShape.embeddingUpNat h).inv,
      Iso.inv_hom_id, F.map_id, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  · exact (F.map_isZero (K.isZero_extend_X e i (by intro n; simp [e]; omega))).eq_of_src _ _

/-- Abstract naturality of `Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso` along a
morphism `u : M ⟶ M'` in `A`. -/
private lemma abstract_homologyTotalRightDerivedSingleIso_naturality
    {A : Type (u + 2)} [Category.{u + 1} A] [Abelian A] [EnoughInjectives A]
    {B : Type (u + 2)} [Category.{u + 1} B] [Abelian B]
    (F : A ⥤ B) [F.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    {M M' : A} (u : M ⟶ M') (n : ℕ) :
    (DerivedCategory.homologyFunctor B (n : ℤ)).map
        (RF.map ((DerivedCategory.singleFunctor A 0).map u)) ≫
      (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso F RF α hres M' n).hom =
    (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso F RF α hres M n).hom ≫
      (F.rightDerived n).map u := by
  let I := injectiveResolution M
  let I' := injectiveResolution M'
  let φ : I.cocomplex ⟶ I'.cocomplex := InjectiveResolution.desc u I' I
  have hφ0 : I.ι.f 0 ≫ φ.f 0 = u ≫ I'.ι.f 0 := InjectiveResolution.desc_commutes_zero u I' I
  let φHom : InjectiveResolution.Hom I I' u :=
    { hom := φ
      ι_f_zero_comp_hom_f_zero := by simpa using hφ0 }
  let φ' : I.cochainComplex ⟶ I'.cochainComplex := φHom.hom'
  have hι' : I.ι' ≫ φ' = (CochainComplex.singleFunctor A 0).map u ≫ I'.ι' :=
    φHom.ι'_comp_hom'
  let K := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I.cochainComplex
  let K' := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I'.cochainComplex
  have hI : I.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective I.cochainComplex 0
  have hI' : I'.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective I'.cochainComplex 0
  have _ : IsIso (α.app K) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hres).2
        DerivedCategory.Qh RF α I.cochainComplex hI
  have _ : IsIso (α.app K') :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hres).2
        DerivedCategory.Qh RF α I'.cochainComplex hI'
  let qφ' : K ⟶ K' := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ'
  have he :
      (DerivedCategory.singleFunctor A 0).map u ≫
        ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app M' ≫
          DerivedCategory.Q.map I'.ι' ≫
          (DerivedCategory.quotientCompQhIso A).inv.app I'.cochainComplex) =
      ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app M ≫
          DerivedCategory.Q.map I.ι' ≫
          (DerivedCategory.quotientCompQhIso A).inv.app I.cochainComplex) ≫
        DerivedCategory.Qh.map qφ' := by
    have hnat1 := (DerivedCategory.singleFunctorIsoCompQ A 0).hom.naturality u
    dsimp only [Functor.comp_map] at hnat1
    have hnat2 := (DerivedCategory.quotientCompQhIso A).inv.naturality φ'
    dsimp only [Functor.comp_map] at hnat2
    simp only [Category.assoc]
    rw [reassoc_of% hnat1, ← DerivedCategory.Q.map_comp_assoc, ← hι',
      DerivedCategory.Q.map_comp_assoc, hnat2]
  have hα_inv :
      RF.map (DerivedCategory.Qh.map qφ') ≫ inv (α.app K') =
      inv (α.app K) ≫ DerivedCategory.Qh.map ((F.mapHomotopyCategory (ComplexShape.up ℤ)).map qφ') := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    have hnat := α.naturality qφ'
    dsimp only [Functor.comp_map] at hnat
    exact hnat.symm
  have hFfac := (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.naturality φ'
  dsimp only [Functor.comp_map] at hFfac
  have hQfac := (DerivedCategory.quotientCompQhIso B).hom.naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ')
  dsimp only [Functor.comp_map] at hQfac
  have he' :
      RF.map ((DerivedCategory.singleFunctor A 0).map u) ≫
        (RF.map ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app M' ≫
            DerivedCategory.Q.map I'.ι' ≫
            (DerivedCategory.quotientCompQhIso A).inv.app I'.cochainComplex) ≫
          inv (α.app K') ≫
          DerivedCategory.Qh.map
            ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I'.cochainComplex) ≫
          (DerivedCategory.quotientCompQhIso B).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I'.cochainComplex)) =
      (RF.map ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app M ≫
            DerivedCategory.Q.map I.ι' ≫
            (DerivedCategory.quotientCompQhIso A).inv.app I.cochainComplex) ≫
          inv (α.app K) ≫
          DerivedCategory.Qh.map
            ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I.cochainComplex) ≫
          (DerivedCategory.quotientCompQhIso B).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex)) ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ') := by
    simp only [Category.assoc]
    rw [← RF.map_comp_assoc, he, RF.map_comp_assoc, reassoc_of% hα_inv,
      ← DerivedCategory.Qh.map_comp_assoc, hFfac, DerivedCategory.Qh.map_comp_assoc, hQfac]
  have hH_e' :
      (DerivedCategory.homologyFunctor B (n : ℤ)).map
          (RF.map ((DerivedCategory.singleFunctor A 0).map u)) ≫
        (DerivedCategory.homologyFunctor B (n : ℤ)).map
          (RF.map ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app M' ≫
              DerivedCategory.Q.map I'.ι' ≫
              (DerivedCategory.quotientCompQhIso A).inv.app I'.cochainComplex) ≫
            inv (α.app K') ≫
            DerivedCategory.Qh.map
              ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I'.cochainComplex) ≫
            (DerivedCategory.quotientCompQhIso B).hom.app
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I'.cochainComplex)) =
      (DerivedCategory.homologyFunctor B (n : ℤ)).map
          (RF.map ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app M ≫
              DerivedCategory.Q.map I.ι' ≫
              (DerivedCategory.quotientCompQhIso A).inv.app I.cochainComplex) ≫
            inv (α.app K) ≫
            DerivedCategory.Qh.map
              ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app I.cochainComplex) ≫
            (DerivedCategory.quotientCompQhIso B).hom.app
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex)) ≫
        (DerivedCategory.homologyFunctor B (n : ℤ)).map
          (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ')) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (DerivedCategory.homologyFunctor B (n : ℤ)).map he'
  have hHfac := (DerivedCategory.homologyFunctorFactors B (n : ℤ)).hom.naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ')
  dsimp only [Functor.comp_map] at hHfac
  have hHext := congrArg (HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ)).map
    (mapHomologicalComplexExtendNatIso_naturality F φ)
  simp only [Functor.map_comp] at hHext
  have h_emb : ComplexShape.embeddingUpNat.f n = (n : ℤ) := rfl
  have hext_hom := HomologicalComplex.extendHomologyIso_hom_naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) ComplexShape.embeddingUpNat h_emb
  have hRD := (InjectiveResolution.isoRightDerivedObj_inv_naturality u I I' φ hφ0 F n).symm
  dsimp only [Functor.comp_map] at hRD
  have h_assemble :
      ∀ {X₀ X₁ X₂ X₃ X₄ X₅ Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B}
        (f₀ : X₀ ⟶ Y₀) (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (f₄ : X₄ ⟶ Y₄) (f₅ : X₅ ⟶ Y₅)
        (a₁ : X₀ ⟶ X₁) (b₁ : Y₀ ⟶ Y₁) (a₂ : X₁ ⟶ X₂) (b₂ : Y₁ ⟶ Y₂)
        (a₃ : X₂ ⟶ X₃) (b₃ : Y₂ ⟶ Y₃) (a₄ : X₃ ⟶ X₄) (b₄ : Y₃ ⟶ Y₄)
        (a₅ : X₄ ⟶ X₅) (b₅ : Y₄ ⟶ Y₅),
        f₀ ≫ b₁ = a₁ ≫ f₁ → f₁ ≫ b₂ = a₂ ≫ f₂ → f₂ ≫ b₃ = a₃ ≫ f₃ →
        f₃ ≫ b₄ = a₄ ≫ f₄ → f₄ ≫ b₅ = a₅ ≫ f₅ →
        f₀ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄ ≫ b₅) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅) ≫ f₅ := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ f₀ f₁ f₂ f₃ f₄ f₅ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅
      h₁ h₂ h₃ h₄ h₅
    simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃,
      reassoc_of% h₄, h₅]
  have h_expand : ∀ (X : A),
      (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso F RF α hres X n).hom =
      (DerivedCategory.homologyFunctor B (n : ℤ)).map
          (RF.map ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app X ≫
              DerivedCategory.Q.map (injectiveResolution X).ι' ≫
              (DerivedCategory.quotientCompQhIso A).inv.app (injectiveResolution X).cochainComplex) ≫
            (@inv _ _ _ _ (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
              (injectiveResolution X).cochainComplex))
              ((Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
                (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hres).2
                  DerivedCategory.Qh RF α (injectiveResolution X).cochainComplex
                  (CochainComplex.isKInjective_of_injective (injectiveResolution X).cochainComplex 0))) ≫
            DerivedCategory.Qh.map
              ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app
                (injectiveResolution X).cochainComplex) ≫
            (DerivedCategory.quotientCompQhIso B).hom.app
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
                (injectiveResolution X).cochainComplex)) ≫
        (DerivedCategory.homologyFunctorFactors B (n : ℤ)).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (injectiveResolution X).cochainComplex) ≫
        (HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) (n : ℤ)).map
          (Stacks.DerivedFunctor.mapHomologicalComplexExtendNatIso F
            (injectiveResolution X).cocomplex).hom ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (injectiveResolution X).cocomplex).extendHomologyIso
          ComplexShape.embeddingUpNat h_emb).hom ≫
        ((injectiveResolution X).isoRightDerivedObj F n).inv := fun _ => rfl
  rw [h_expand M', h_expand M]
  exact h_assemble _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hH_e' hHfac hHext hext_hom hRD

end AbstractNaturality

section DerivedEquivariance

attribute [-instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale

attribute [local instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

local instance (priority := high) hasSheafify_smallEtale_eqv (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  Stacks.ModuleSheaf.hasSheafify_addCommGrpCat.{u + 1} X.smallEtaleTopology

local instance preservesFiniteColimits_constantSheaf_smallEtale_eqv (Z : Scheme.{u}) :
    PreservesFiniteColimits (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  have _ : PreservesColimitsOfSize.{0, 0} (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    (constantSheafΓAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1}).leftAdjoint_preservesColimits
  infer_instance

/-- The combined Stacks 0DDF stalk-to-constant-cohomology isomorphism:
`(Rⁿ f_* R)_y ≅ Hⁿ_ét(X_y, R)` for a proper morphism `f : X ⟶ Y` and torsion constant sheaf `R`. -/
def stalkToConstantCohomology {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (R : Type) [CommRing R]
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology (etaleConstAbSheaf X R))
    (n : ℕ) :
    let _ := hasExt_sheaf_smallEtale_succ (pullback f y)
    (((Scheme.pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
      (((etaleAbelianDirectImage.{u, 0} f).rightDerived n).obj (etaleConstAbSheaf X R)) ≅
    AddCommGrpCat.of (Sheaf.H.{u + 1} (etaleConstAbSheaf (pullback f y) R) n) :=
  let _ := hasExt_sheaf_smallEtale_succ (pullback f y)
  etaleAbelianSheafFiberRightDerivedDirectImageIsoOfIsProper f y (etaleConstAbSheaf X R) hF n ≪≫
    (Sheaf.functorH (pullback f y).smallEtaleTopology n).mapIso
      ((etaleAbelianInverseImageConstantIso.{u, 0} (pullback.fst f y)).app
        (AddCommGrpCat.of (ULift.{u + 1} R)))

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

local instance additive_Γ_smallEtale_eqv (Z : Scheme.{u}) :
    (Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance preservesFiniteLimits_sheafFiber_ulift_eqv {Z : Scheme.{u}}
    (Φ : GrothendieckTopology.Point.{u + 1} Z.smallEtaleTopology) :
    PreservesFiniteLimits (Φ.sheafFiber (A := AddCommGrpCat.{u + 1})) := inferInstance

local instance additive_sheafFiber_ulift_eqv {Z : Scheme.{u}}
    (Φ : GrothendieckTopology.Point.{u + 1} Z.smallEtaleTopology) :
    (Φ.sheafFiber (A := AddCommGrpCat.{u + 1})).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance preservesFiniteColimits_sheafFiber_ulift_eqv {Z : Scheme.{u}}
    (Φ : GrothendieckTopology.Point.{u + 1} Z.smallEtaleTopology) :
    PreservesFiniteColimits (Φ.sheafFiber (A := AddCommGrpCat.{u + 1})) := inferInstance

/-- Parametric `[HasExt]` naturality of `totalDerivedΓIsoH` along a sheaf morphism `u : M ⟶ M'`. -/
private lemma totalDerivedΓIsoH_naturality_aux {Z : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1})]
    {M M' : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}} (u : M ⟶ M') (n : ℕ) :
    let Γ := Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (n : ℤ)).map
        (RΓ.map ((DerivedCategory.singleFunctor _ 0).map u)) ≫
      (totalDerivedΓIsoH M' n).hom =
    (totalDerivedΓIsoH M n).hom ≫
      (Sheaf.functorH Z.smallEtaleTopology n).map u := by
  intro Γ RΓ
  have h1 := abstract_homologyTotalRightDerivedSingleIso_naturality Γ RΓ
    ((Stacks.DerivedFunctor.homotopyMap Γ).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    Stacks.DerivedFunctor.exists_quasiIso_isKInjective u n
  have h2 := (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0}
    Z.smallEtaleTopology n).hom.naturality u
  dsimp only [totalDerivedΓIsoH, Iso.trans_hom, Iso.app_hom]
  rw [← Category.assoc, h1, Category.assoc]
  exact congrArg (_ ≫ ·) h2

/-- Step 1 of `stalkToConstantCohomology_hom_eq_aux`: unfolding `etaleAbelianSheafFiberRightDerivedDirectImageIso`
into its four top-level factors. -/
private lemma stalkToConstantCohomology_step1
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : CohomologyCommutesWithBaseChange.{u, 0} f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F)
    [HasExt.{u + 1} (Sheaf (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1})]
    (n : ℕ) :
    let g' := pullback.fst f y
    let f' := pullback.snd f y
    let S_y := ((Scheme.pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})
    let Γ := Sheaf.Γ (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    ((etaleAbelianSheafFiberRightDerivedDirectImageIso.{u, 0} f y hf F hF (n + 1)).hom :
        _ ⟶ (Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).obj
          ((etaleAbelianInverseImage.{u, 0} g').obj F)) =
      S_y.map (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso
          (etaleAbelianDirectImage.{u, 0} f) (etaleAbelianDerivedDirectImage.{u, 0} f)
          (etaleAbelianDerivedDirectImageUnit.{u, 0} f)
          Stacks.DerivedFunctor.exists_quasiIso_isKInjective F (n + 1)).inv ≫
      (etaleAbelianSheafFiberHomologyDerivedDirectImageIsoOfIsIso.{u, 0} f y _
        (hf y g' f' (IsPullback.of_hasPullback f y) F hF) ((n + 1 : ℕ) : ℤ)).hom ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
        (RΓ.map (((etaleAbelianInverseImage.{u, 0} g').mapDerivedCategorySingleFunctor 0).hom.app F)) ≫
      (totalDerivedΓIsoH ((etaleAbelianInverseImage.{u, 0} g').obj F) (n + 1)).hom := by
  intro g' f' S_y Γ RΓ
  dsimp only [etaleAbelianSheafFiberRightDerivedDirectImageIso, totalDerivedΓIsoH, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom]
  rfl

/-- Step 2 of `stalkToConstantCohomology_hom_eq_aux`: unfolding
`etaleAbelianSheafFiberHomologyDerivedDirectImageIsoOfIsIso` into its five factors, erasing
`asIso` around `etaleAbelianDerivedBaseChange`. -/
private lemma stalkToConstantCohomology_step2
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : CohomologyCommutesWithBaseChange.{u, 0} f)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F)
    (n : ℕ) :
    let E := (DerivedCategory.singleFunctor _ 0).obj F
    let g' := pullback.fst f y
    let f' := pullback.snd f y
    let S_id := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
      (A := AddCommGrpCat.{u + 1})
    let β₁ := (etaleAbelianDerivedBaseChange.{u, 0} f y g' f' pullback.condition).app E
    (etaleAbelianSheafFiberHomologyDerivedDirectImageIsoOfIsIso.{u, 0} f y _
        (hf y g' f' (IsPullback.of_hasPullback f y) F hF) ((n + 1 : ℕ) : ℤ)).hom =
      (etaleAbelianSheafFiberIsoInverseImageSheafFiber.{u, 0} y).hom.app _ ≫
      (S_id.map (((etaleAbelianInverseImage.{u, 0} y).mapDerivedCategoryHomologyIso
          ((n + 1 : ℕ) : ℤ)).inv.app ((etaleAbelianDerivedDirectImage.{u, 0} f).obj E)) ≫
        S_id.map ((DerivedCategory.homologyFunctor _ ((n + 1 : ℕ) : ℤ)).map β₁) ≫
        (S_id.mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.app _ ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
          ((etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.app
            ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E))) := rfl

/-- Parametric `[HasExt]` expansion of `(stalkToConstantCohomology f y R hF (n + 1)).hom` into its
explicit factors, erasing the `asIso` wrapper around `etaleAbelianDerivedBaseChange`. -/
private lemma stalkToConstantCohomology_hom_eq_aux
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (R : Type) [CommRing R]
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology (etaleConstAbSheaf X R))
    [HasExt.{u + 1} (Sheaf (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1})]
    (n : ℕ) :
    let F := etaleConstAbSheaf X R
    let E := (DerivedCategory.singleFunctor _ 0).obj F
    let g' := pullback.fst f y
    let f' := pullback.snd f y
    let S_y := ((Scheme.pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})
    let S_id := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
      (A := AddCommGrpCat.{u + 1})
    let Γ := Sheaf.Γ (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    let β₁ := (etaleAbelianDerivedBaseChange.{u, 0} f y g' f' pullback.condition).app E
    (etaleAbelianSheafFiberRightDerivedDirectImageIso.{u, 0} f y
        (cohomologyCommutesWithBaseChange_of_isProper f) F hF (n + 1) ≪≫
      (Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).mapIso
        ((etaleAbelianInverseImageConstantIso.{u, 0} g').app
          (AddCommGrpCat.of (ULift.{u + 1} R)))).hom =
      S_y.map (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso
          (etaleAbelianDirectImage.{u, 0} f) (etaleAbelianDerivedDirectImage.{u, 0} f)
          (etaleAbelianDerivedDirectImageUnit.{u, 0} f)
          Stacks.DerivedFunctor.exists_quasiIso_isKInjective F (n + 1)).inv ≫
      (etaleAbelianSheafFiberIsoInverseImageSheafFiber.{u, 0} y).hom.app _ ≫
      (S_id.map (((etaleAbelianInverseImage.{u, 0} y).mapDerivedCategoryHomologyIso
          ((n + 1 : ℕ) : ℤ)).inv.app ((etaleAbelianDerivedDirectImage.{u, 0} f).obj E)) ≫
        S_id.map ((DerivedCategory.homologyFunctor _ ((n + 1 : ℕ) : ℤ)).map β₁) ≫
        (S_id.mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.app _ ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
          ((etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.app
            ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E))) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
        (RΓ.map (((etaleAbelianInverseImage.{u, 0} g').mapDerivedCategorySingleFunctor 0).hom.app F)) ≫
      (totalDerivedΓIsoH ((etaleAbelianInverseImage.{u, 0} g').obj F) (n + 1)).hom ≫
      (Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).map
        ((etaleAbelianInverseImageConstantIso.{u, 0} g').hom.app
          (AddCommGrpCat.of (ULift.{u + 1} R))) := by
  intro F E g' f' S_y S_id Γ RΓ β₁
  have h1 := stalkToConstantCohomology_step1 f
    (cohomologyCommutesWithBaseChange_of_isProper f) y F hF n
  have h2 := stalkToConstantCohomology_step2 f
    (cohomologyCommutesWithBaseChange_of_isProper f) y F hF n
  have htrans :
      (etaleAbelianSheafFiberRightDerivedDirectImageIso.{u, 0} f y
          (cohomologyCommutesWithBaseChange_of_isProper f) F hF (n + 1) ≪≫
        (Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).mapIso
          ((etaleAbelianInverseImageConstantIso.{u, 0} g').app
            (AddCommGrpCat.of (ULift.{u + 1} R)))).hom =
      @CategoryStruct.comp _ _ _
        ((Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).obj
          ((etaleAbelianInverseImage.{u, 0} g').obj F)) _
        (etaleAbelianSheafFiberRightDerivedDirectImageIso.{u, 0} f y
          (cohomologyCommutesWithBaseChange_of_isProper f) F hF (n + 1)).hom
        ((Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).map
          ((etaleAbelianInverseImageConstantIso.{u, 0} g').hom.app
            (AddCommGrpCat.of (ULift.{u + 1} R)))) := rfl
  rw [htrans, h1, h2]
  dsimp only [F, E, g', f', S_y, S_id, Γ, RΓ, β₁]
  simp only [Category.assoc]

/-- Step 4: Derived-category identity intertwining `canADerived a.hom` and base change `β₁` with
the derived adjunction unit along the fibre automorphism `ã`. -/
private lemma stalkDerived_baseChange_unit_eq
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (a : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ y = y)
    (R : Type) [CommRing R] :
    let F := etaleConstAbSheaf X R
    let E := (DerivedCategory.singleFunctor _ 0).obj F
    let g' := pullback.fst f y
    let f' := pullback.snd f y
    let ã := fibreAutoOfBaseAuto f y a ha
    let S_id := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
      (A := AddCommGrpCat.{u + 1})
    let Γ := Sheaf.Γ (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    let β₁ := (etaleAbelianDerivedBaseChange.{u, 0} f y g' f' pullback.condition).app E
    let K := (etaleAbelianDerivedDirectImage.{u, 0} f).obj E
    (canADerived a.hom).app ((etaleAbelianDerivedInverseImage.{u, 0} y).obj K) ≫
      S_id.mapDerivedCategory.map
        ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} a.hom y y ha.symm).inv.app K) ≫
      S_id.mapDerivedCategory.map β₁ ≫
      (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.app
        ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E) =
    S_id.mapDerivedCategory.map β₁ ≫
      (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.app
        ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E) ≫
      RΓ.map ((etaleAbelianDerivedAdjunction.{u, 0} ã.hom).unit.app
        ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)) ≫
      (rGammaCompDerivedDirectImageIso ã.hom).hom.app
        ((etaleAbelianDerivedInverseImage.{u, 0} ã.hom).obj
          ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)) ≫
      RΓ.map ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} ã.hom g' g'
        (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app E) := by
  intro F E g' f' ã S_id Γ RΓ β₁ K
  let β₂ := (etaleAbelianDerivedBaseChange.{u, 0} f' a.hom ã.hom f'
    (fibreAutoOfBaseAuto_hom_snd f y a ha)).app ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)
  have htower :
      (etaleAbelianDerivedInverseImageCompIso'.{u, 0} a.hom y y ha.symm).inv.app K ≫ β₁ =
        (etaleAbelianDerivedInverseImage.{u, 0} a.hom).map β₁ ≫ β₂ ≫
          (etaleAbelianDerivedDirectImage.{u, 0} f').map
            ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} ã.hom g' g'
              (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app E) := by
    have hcomp := etaleAbelianDerivedBaseChange_comp_app.{u, 0} y f f' g' a.hom f' ã.hom
      pullback.condition (fibreAutoOfBaseAuto_hom_snd f y a ha)
      y ha.symm g' (fibreAutoOfBaseAuto_hom_fst f y a ha).symm pullback.condition E
    rw [← Iso.app_inv, Iso.inv_comp_eq]
    exact hcomp
  have hmate := etaleAbelianDerivedAdjunction_unit_app_comp_map_etaleAbelianDerivedBaseChange.{u, 0}
    f' a.hom ã.hom f' (fibreAutoOfBaseAuto_hom_snd f y a ha) (f' ≫ a.hom)
    (fibreAutoOfBaseAuto_hom_snd f y a ha).symm rfl
    ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)
  have hcan_nat := (canADerived a.hom).naturality β₁
  dsimp only [Functor.comp_map] at hcan_nat
  rw [← S_id.mapDerivedCategory.map_comp_assoc, htower,
    S_id.mapDerivedCategory.map_comp, S_id.mapDerivedCategory.map_comp,
    Category.assoc, Category.assoc]
  rw [← reassoc_of% hcan_nat]
  congr 1
  let X₀ := (etaleAbelianDerivedDirectImage.{u, 0} f').obj
    ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)
  have hcan := congrArg (fun τ => τ.app X₀) (canADerived_comp_rGammaSpecIso a.hom)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp] at hcan
  have hcan' : (canADerived a.hom).app X₀ =
      S_id.mapDerivedCategory.map ((etaleAbelianDerivedAdjunction.{u, 0} a.hom).unit.app X₀) ≫
      (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} a.hom).hom.app
        ((etaleAbelianDerivedInverseImage.{u, 0} a.hom).obj X₀) ≫
      (rGammaSpecIsoStalkDerived Ω).inv.app
        ((etaleAbelianDerivedInverseImage.{u, 0} a.hom).obj X₀) := by
    dsimp only [S_id]
    rw [← Category.assoc, ← hcan, Category.assoc, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [Category.comp_id]
  have hnat_rG := (rGammaSpecIsoStalkDerived Ω).inv.naturality β₂
  have hnat_a := (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} a.hom).hom.naturality β₂
  dsimp only [Functor.comp_map] at hnat_a
  have hnat_f'1 := (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.naturality
    ((etaleAbelianDerivedAdjunction.{u, 0} ã.hom).unit.app
      ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E))
  dsimp only [Functor.comp_map] at hnat_f'1
  have hnat_f'2 := (etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.naturality
    ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} ã.hom g' g'
      (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app E)
  dsimp only [Functor.comp_map] at hnat_f'2
  have hcoh := stalkDerivedDirectImageIso_comp_coherence f' a.hom ã.hom (f' ≫ a.hom)
    (fibreAutoOfBaseAuto_hom_snd f y a ha).symm rfl
    ((etaleAbelianDerivedInverseImage.{u, 0} ã.hom).obj
      ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E))
  rw [Functor.map_comp_assoc] at hcoh
  dsimp only [S_id, RΓ, Γ]
  rw [show (canADerived a.hom).app _ = _ from hcan', Category.assoc, Category.assoc,
    ← reassoc_of% hnat_rG, ← reassoc_of% hnat_a,
    ← (S_id.mapDerivedCategory).map_comp_assoc, hmate,
    (S_id.mapDerivedCategory).map_comp_assoc, (S_id.mapDerivedCategory).map_comp_assoc]
  dsimp only [S_id]
  rw [hnat_f'2]
  dsimp only [Functor.comp_obj]
  rw [reassoc_of% hcoh, reassoc_of% hnat_f'1]

/-- Step 5: Push `RΓ.map ((g'⁻¹).mapDerivedCategorySingleFunctor 0).hom.app F` across the derived
adjunction unit for `ã`. -/
private lemma rGamma_unit_singleFunctor_comm
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (a : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ y = y)
    (R : Type) [CommRing R] :
    let F := etaleConstAbSheaf X R
    let E := (DerivedCategory.singleFunctor _ 0).obj F
    let g' := pullback.fst f y
    let ã := fibreAutoOfBaseAuto f y a ha
    let Γ := Sheaf.Γ (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    let s := ((etaleAbelianInverseImage.{u, 0} g').mapDerivedCategorySingleFunctor 0).hom.app F
    let M := (etaleAbelianInverseImage.{u, 0} g').obj F
    let u_comp := (etaleAbelianInverseImageCompIso'.{u, 0} ã.hom g' g'
      (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app F
    (RΓ.map ((etaleAbelianDerivedAdjunction.{u, 0} ã.hom).unit.app
        ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)) ≫
      (rGammaCompDerivedDirectImageIso ã.hom).hom.app
        ((etaleAbelianDerivedInverseImage.{u, 0} ã.hom).obj
          ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)) ≫
      RΓ.map ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} ã.hom g' g'
        (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app E)) ≫
      RΓ.map s =
    RΓ.map s ≫
      (RΓ.map ((etaleAbelianDerivedAdjunction.{u, 0} ã.hom).unit.app
          ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
        (rGammaCompDerivedDirectImageIso ã.hom).hom.app
          ((etaleAbelianDerivedInverseImage.{u, 0} ã.hom).obj
            ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
        RΓ.map (((etaleAbelianInverseImage.{u, 0} ã.hom).mapDerivedCategorySingleFunctor 0).hom.app M)) ≫
      RΓ.map ((DerivedCategory.singleFunctor _ 0).map u_comp) := by
  intro F E g' ã Γ RΓ s M u_comp
  have hsingle := compIso_mapDerivedCategorySingleFunctor ã.hom g' g'
    (fibreAutoOfBaseAuto_hom_fst f y a ha).symm F
  have hnat_rΓ := (rGammaCompDerivedDirectImageIso ã.hom).hom.naturality
    ((etaleAbelianDerivedInverseImage.{u, 0} ã.hom).map s)
  dsimp only [Functor.comp_map] at hnat_rΓ
  have hnat_η :
      (etaleAbelianDerivedAdjunction.{u, 0} ã.hom).unit.app
          ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E) ≫
        (etaleAbelianDerivedDirectImage.{u, 0} ã.hom).map
          ((etaleAbelianDerivedInverseImage.{u, 0} ã.hom).map s) =
      s ≫ (etaleAbelianDerivedAdjunction.{u, 0} ã.hom).unit.app
          ((DerivedCategory.singleFunctor _ 0).obj M) :=
    ((etaleAbelianDerivedAdjunction.{u, 0} ã.hom).unit.naturality s).symm
  simp only [Category.assoc]
  rw [← RΓ.map_comp, ← hsingle, RΓ.map_comp, RΓ.map_comp,
    ← reassoc_of% hnat_rΓ, ← RΓ.map_comp_assoc, hnat_η, RΓ.map_comp_assoc]

/-- Steps 3 & 4 at the level of degree `n + 1` homology: pushing `canA a.hom` and `compIso_ay.inv`
through `mapDerivedCategoryHomologyIso` and the base-change/stalk comparison. -/
private lemma stalkHomology_baseChange_unit_eq
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (a : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ y = y)
    (R : Type) [CommRing R] (n : ℕ) :
    let F := etaleConstAbSheaf X R
    let E := (DerivedCategory.singleFunctor _ 0).obj F
    let g' := pullback.fst f y
    let f' := pullback.snd f y
    let ã := fibreAutoOfBaseAuto f y a ha
    let S_id := ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
      (A := AddCommGrpCat.{u + 1})
    let Γ := Sheaf.Γ (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    let β₁ := (etaleAbelianDerivedBaseChange.{u, 0} f y g' f' pullback.condition).app E
    let K := (etaleAbelianDerivedDirectImage.{u, 0} f).obj E
    ((canA a.hom).app ((etaleAbelianInverseImage.{u, 0} y).obj
        ((DerivedCategory.homologyFunctor _ ((n + 1 : ℕ) : ℤ)).obj K)) ≫
      S_id.map ((etaleAbelianInverseImageCompIso'.{u, 0} a.hom y y ha.symm).inv.app
        ((DerivedCategory.homologyFunctor _ ((n + 1 : ℕ) : ℤ)).obj K))) ≫
    (S_id.map (((etaleAbelianInverseImage.{u, 0} y).mapDerivedCategoryHomologyIso
        ((n + 1 : ℕ) : ℤ)).inv.app K) ≫
      S_id.map ((DerivedCategory.homologyFunctor _ ((n + 1 : ℕ) : ℤ)).map β₁) ≫
      (S_id.mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.app _ ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
        ((etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.app
          ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E))) =
    (S_id.map (((etaleAbelianInverseImage.{u, 0} y).mapDerivedCategoryHomologyIso
        ((n + 1 : ℕ) : ℤ)).inv.app K) ≫
      S_id.map ((DerivedCategory.homologyFunctor _ ((n + 1 : ℕ) : ℤ)).map β₁) ≫
      (S_id.mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.app _ ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
        ((etaleAbelianSheafFiberMapDerivedCategoryDerivedDirectImageIso.{u, 0} f').hom.app
          ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E))) ≫
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
      (RΓ.map ((etaleAbelianDerivedAdjunction.{u, 0} ã.hom).unit.app
          ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)) ≫
        (rGammaCompDerivedDirectImageIso ã.hom).hom.app
          ((etaleAbelianDerivedInverseImage.{u, 0} ã.hom).obj
            ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)) ≫
        RΓ.map ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} ã.hom g' g'
          (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app E)) := by
  intro F E g' f' ã S_id Γ RΓ β₁ K
  have hcomp_hom_raw := compIso_mapDerivedCategoryHomologyIso a.hom y y ha.symm ((n + 1 : ℕ) : ℤ) K
  have hcomp_hom :
      (etaleAbelianInverseImageCompIso'.{u, 0} a.hom y y ha.symm).inv.app
          ((DerivedCategory.homologyFunctor _ ((n + 1 : ℕ) : ℤ)).obj K) ≫
        ((etaleAbelianInverseImage.{u, 0} y).mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.app K =
      (etaleAbelianInverseImage.{u, 0} a.hom).map
          (((etaleAbelianInverseImage.{u, 0} y).mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.app K) ≫
        ((etaleAbelianInverseImage.{u, 0} a.hom).mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.app
          ((etaleAbelianDerivedInverseImage.{u, 0} y).obj K) ≫
        (DerivedCategory.homologyFunctor _ ((n + 1 : ℕ) : ℤ)).map
          ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} a.hom y y ha.symm).inv.app K) := by
    have hconj : ∀ {C : Type (u + 2)} [Category.{u + 1} C] {X₁ Y₁ X₂ Y₂ : C}
        (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (u : Y₁ ⟶ Y₂) (v : X₁ ⟶ X₂),
        v ≫ e₂.hom = e₁.hom ≫ u → u ≫ e₂.inv = e₁.inv ≫ v := by
      intro C _ X₁ Y₁ X₂ Y₂ e₁ e₂ u v h
      rw [← Category.id_comp (u ≫ e₂.inv), ← e₁.inv_hom_id, Category.assoc,
        ← reassoc_of% h, e₂.hom_inv_id, Category.comp_id]
    rw [← Category.assoc] at hcomp_hom_raw
    exact hconj
      ((etaleAbelianInverseImage.{u, 0} a.hom).mapIso
        (((etaleAbelianInverseImage.{u, 0} y).mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).app K))
      (((etaleAbelianInverseImage.{u, 0} y).mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).app K)
      _ _ hcomp_hom_raw
  have hcan_nat := (canA a.hom).naturality
    (((etaleAbelianInverseImage.{u, 0} y).mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.app K)
  dsimp only [Functor.comp_map] at hcan_nat
  have hcan_hom := canA_mapDerivedCategoryHomologyIso a.hom ((n + 1 : ℕ) : ℤ)
    ((etaleAbelianDerivedInverseImage.{u, 0} y).obj K)
  have hS_nat1 := (S_id.mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.naturality
    ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} a.hom y y ha.symm).inv.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hS_nat1
  have hS_nat2 := (S_id.mapDerivedCategoryHomologyIso ((n + 1 : ℕ) : ℤ)).inv.naturality β₁
  dsimp only [Functor.comp_map, Functor.comp_obj] at hS_nat2
  have hstep4 := congrArg (fun φ => (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1}
    ((n + 1 : ℕ) : ℤ)).map φ) (stalkDerived_baseChange_unit_eq f y a ha R)
  simp only [Functor.map_comp] at hstep4
  dsimp only [Functor.comp_obj]
  simp only [Category.assoc]
  rw [← S_id.map_comp_assoc, hcomp_hom, S_id.map_comp_assoc, S_id.map_comp_assoc,
    ← reassoc_of% hcan_nat, reassoc_of% hS_nat2, reassoc_of% hS_nat1,
    reassoc_of% hcan_hom]
  dsimp only [F, E, g', f', ã, S_id, Γ, RΓ, β₁, K] at hS_nat2 ⊢
  rw [hstep4, ← reassoc_of% hS_nat2]
  simp only [Functor.map_comp]

/-- `etaleConstantCohomologyPullback` as an `AddCommGrpCat` morphism with explicit `Sheaf.functorH`
domain and codomain so rewrites stay type-correct at `implicit` transparency. -/
private def etaleConstantCohomologyPullbackHom {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (ã : X' ⟶ X') (R : Type) [CommRing R] (n : ℕ) :
    (Sheaf.functorH X'.smallEtaleTopology n).obj (etaleConstAbSheaf X' R) ⟶
      (Sheaf.functorH X'.smallEtaleTopology n).obj (etaleConstAbSheaf X' R) :=
  AddCommGrpCat.ofHom (etaleConstantCohomologyPullback ã R n)

/-- Parametric `[HasExt]` Step 6: `etaleCohomologyRestrictionHom ã.hom M` followed by `u_comp` and
the constant-sheaf identification equals `etaleConstantCohomologyPullbackHom ã.hom R`. -/
private lemma restriction_comp_constIso_eq_pullback_aux
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (a : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ y = y)
    (R : Type) [CommRing R]
    [HasExt.{u + 1} (Sheaf (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1})]
    (n : ℕ) :
    let F := etaleConstAbSheaf X R
    let g' := pullback.fst f y
    let ã := fibreAutoOfBaseAuto f y a ha
    let M := (etaleAbelianInverseImage.{u, 0} g').obj F
    let u_comp := (etaleAbelianInverseImageCompIso'.{u, 0} ã.hom g' g'
      (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app F
    etaleCohomologyRestrictionHom ã.hom M (n + 1) ≫
    (Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).map u_comp ≫
    (Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).map
      ((etaleAbelianInverseImageConstantIso.{u, 0} g').hom.app (AddCommGrpCat.of (ULift.{u + 1} R))) =
    (Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).map
      ((etaleAbelianInverseImageConstantIso.{u, 0} g').hom.app (AddCommGrpCat.of (ULift.{u + 1} R))) ≫
    etaleConstantCohomologyPullbackHom ã.hom R (n + 1) := by
  intro F g' ã M u_comp
  have hconst_comp := etaleAbelianInverseImageConstantIso_comp.{u, 0} g' ã.hom g'
    (fibreAutoOfBaseAuto_hom_fst f y a ha).symm (AddCommGrpCat.of (ULift.{u + 1} R))
  ext z
  change Sheaf.H.{u + 1} M (n + 1) at z
  change (((etaleCohomologyRestrictionMap.{u, 0, u + 1} ã.hom M (n + 1) z).comp
      (Ext.mk₀ u_comp) (add_zero (n + 1))).comp
        (Ext.mk₀ ((etaleAbelianInverseImageConstantIso.{u, 0} g').hom.app
          (AddCommGrpCat.of (ULift.{u + 1} R)))) (add_zero (n + 1))) =
    etaleConstantCohomologyPullback ã.hom R (n + 1)
      (z.comp (Ext.mk₀ ((etaleAbelianInverseImageConstantIso.{u, 0} g').hom.app
        (AddCommGrpCat.of (ULift.{u + 1} R)))) (add_zero (n + 1)))
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← hconst_comp]
  simp only [etaleConstantCohomologyPullback, etaleCohomologyMapTo_apply,
    etaleCohomologyRestrictionMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

/-- Step 5 at the level of degree `n + 1` homology. -/
private lemma stalkHomology_rGamma_unit_singleFunctor_comm
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (a : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ y = y)
    (R : Type) [CommRing R] (n : ℕ) :
    let F := etaleConstAbSheaf X R
    let E := (DerivedCategory.singleFunctor _ 0).obj F
    let g' := pullback.fst f y
    let ã := fibreAutoOfBaseAuto f y a ha
    let Γ := Sheaf.Γ (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1}
    let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
    let s := ((etaleAbelianInverseImage.{u, 0} g').mapDerivedCategorySingleFunctor 0).hom.app F
    let M := (etaleAbelianInverseImage.{u, 0} g').obj F
    let u_comp := (etaleAbelianInverseImageCompIso'.{u, 0} ã.hom g' g'
      (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app F
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
        (RΓ.map ((etaleAbelianDerivedAdjunction.{u, 0} ã.hom).unit.app
            ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)) ≫
          (rGammaCompDerivedDirectImageIso ã.hom).hom.app
            ((etaleAbelianDerivedInverseImage.{u, 0} ã.hom).obj
              ((etaleAbelianDerivedInverseImage.{u, 0} g').obj E)) ≫
          RΓ.map ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} ã.hom g' g'
            (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app E)) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map (RΓ.map s) =
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map (RΓ.map s) ≫
      rGammaUnitHomologyMap ã.hom M n ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
        (RΓ.map ((DerivedCategory.singleFunctor _ 0).map u_comp)) := by
  intro F E g' ã Γ RΓ s M u_comp
  dsimp only [rGammaUnitHomologyMap]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (rGamma_unit_singleFunctor_comm f y a ha R)

/-- **Main Theorem of `StalkCohomologyEquivariance`**:
For a proper morphism `f : X ⟶ Y`, a geometric point `y : Spec Ω ⟶ Y` (`Ω` separably closed),
an automorphism `a : Spec Ω ≅ Spec Ω` over `Y` (`ha : a.hom ≫ y = y`), a torsion constant sheaf
`R` on `X_étale`, and any degree `n + 1 ≥ 1`, the Stacks 0DDF isomorphism
`stalkToConstantCohomology` intertwines `(pointSmallEtaleHomUlift y y a.hom ha).sheafFiber` with
`etaleConstantCohomologyPullback (fibreAutoOfBaseAuto f y a ha).hom R (n + 1)`. -/
theorem stalkToConstantCohomology_equivariant
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (a : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ y = y)
    (R : Type) [CommRing R]
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology (etaleConstAbSheaf X R))
    (n : ℕ)
    (x : (((Scheme.pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
      (((etaleAbelianDirectImage.{u, 0} f).rightDerived (n + 1)).obj (etaleConstAbSheaf X R))) :
    (stalkToConstantCohomology f y R hF (n + 1)).hom
      (((pointSmallEtaleHomUlift y y a.hom ha).sheafFiber (A := AddCommGrpCat.{u + 1})).app _ x) =
    etaleConstantCohomologyPullback (fibreAutoOfBaseAuto f y a ha).hom R (n + 1)
      ((stalkToConstantCohomology f y R hF (n + 1)).hom x) := by
  let _ := hasExt_sheaf_smallEtale_succ (pullback f y)
  let F := etaleConstAbSheaf X R
  let g' := pullback.fst f y
  let ã := fibreAutoOfBaseAuto f y a ha
  let h_y := (pointSmallEtaleHomUlift y y a.hom ha).sheafFiber (A := AddCommGrpCat.{u + 1})
  let M := (etaleAbelianInverseImage.{u, 0} g').obj F
  let u_comp := (etaleAbelianInverseImageCompIso'.{u, 0} ã.hom g' g'
    (fibreAutoOfBaseAuto_hom_fst f y a ha).symm).inv.app F
  let st : (((Scheme.pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
      (((etaleAbelianDirectImage.{u, 0} f).rightDerived (n + 1)).obj F) ⟶
      (Sheaf.functorH (pullback f y).smallEtaleTopology (n + 1)).obj
        (etaleConstAbSheaf (pullback f y) R) :=
    (stalkToConstantCohomology f y R hF (n + 1)).hom
  suffices hmor :
      h_y.app _ ≫ st = st ≫ etaleConstantCohomologyPullbackHom ã.hom R (n + 1) by
    exact ConcreteCategory.congr_hom hmor x
  have hst : st = _ :=
    @stalkToConstantCohomology_hom_eq_aux X Y f _ Ω _ _ y R _ hF
      (hasExt_sheaf_smallEtale_succ (pullback f y)) n
  have hnat1 := (h_y.naturality (Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso
    (etaleAbelianDirectImage.{u, 0} f) (etaleAbelianDerivedDirectImage.{u, 0} f)
    (etaleAbelianDerivedDirectImageUnit.{u, 0} f)
    Stacks.DerivedFunctor.exists_quasiIso_isKInjective F (n + 1)).inv).symm
  have hnat2 := pointSmallEtaleHomUlift_inverseImage_comm y a.hom ha
    ((DerivedCategory.homologyFunctor _ ((n + 1 : ℕ) : ℤ)).obj
      ((etaleAbelianDerivedDirectImage.{u, 0} f).obj ((DerivedCategory.singleFunctor _ 0).obj F)))
  have h34 := stalkHomology_baseChange_unit_eq f y a ha R n
  have h5 := stalkHomology_rGamma_unit_singleFunctor_comm f y a ha R n
  have h6a := @totalDerivedΓIsoH_naturality_aux (pullback f y)
    (hasExt_sheaf_smallEtale_succ (pullback f y)) _ _ u_comp (n + 1)
  have h6b := @rGamma_unit_eq_etaleCohomologyRestrictionMap (pullback f y)
    (hasExt_sheaf_smallEtale_succ (pullback f y)) ã M n
  have h7 := @restriction_comp_constIso_eq_pullback_aux X Y f Ω _ _ y a ha R _
    (hasExt_sheaf_smallEtale_succ (pullback f y)) n
  dsimp only [F, g', ã, M, u_comp] at hnat1 hnat2 h34 h5 h6a h6b h7 ⊢
  rw [hst]
  dsimp only [Functor.comp_obj]
  simp only [Category.assoc]
  rw [reassoc_of% hnat1, reassoc_of% hnat2, reassoc_of% h34, reassoc_of% h5,
    reassoc_of% h6a, reassoc_of% h6b, h7]

end DerivedEquivariance

end SimplyBranched.Conductors.Kisin
