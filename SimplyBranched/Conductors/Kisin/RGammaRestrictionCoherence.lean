/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.Kisin.RGammaResolutionMap

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

section RGammaRestriction

attribute [-instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale

attribute [local instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

local instance (priority := high) hasSheafify_smallEtale_rgr (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  Stacks.ModuleSheaf.hasSheafify_addCommGrpCat.{u + 1} X.smallEtaleTopology

attribute [local instance 10] CategoryTheory.Preadditive.fullSubcategory
attribute [local instance 10] CategoryTheory.ObjectProperty.instHasZeroMorphismsFullSubcategory

local instance preservesFiniteLimits_constantSheaf_smallEtale_rgr (Z : Scheme.{u}) :
    PreservesFiniteLimits (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  change PreservesFiniteLimits ((Functor.const _) ⋙ presheafToSheaf Z.smallEtaleTopology _)
  infer_instance

local instance preservesFiniteColimits_constantSheaf_smallEtale_rgr (Z : Scheme.{u}) :
    PreservesFiniteColimits (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  have _ : PreservesColimitsOfSize.{0, 0} (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    (constantSheafΓAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1}).leftAdjoint_preservesColimits
  infer_instance

local instance additive_Γ_smallEtale_rgr (Z : Scheme.{u}) :
    (Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Abstract single-object resolution formula: `isoRightDerivedObj.inv ≫ (rightDerivedIso c ≪≫ rightDerivedCoyonedaSuccIso Z).hom`
equals `H^{n+1}(c.hom) ≫ homologyFunctorIso' ≫ extLeftHomologyData.homologyIso`. -/
private lemma abstract_isoRightDerivedObj_inv_comp_ext
    {A : Type (u + 2)} [Category.{u + 1} A] [Abelian A] [HasExt.{u + 1} A] [EnoughInjectives A]
    (Γ : A ⥤ Ab.{u + 1}) [Γ.Additive] (Z F : A) (c : Γ ≅ preadditiveCoyoneda.obj (op Z))
    (n : ℕ) (hi : (ComplexShape.up ℕ).prev (n + 1) = n)
    (hk : (ComplexShape.up ℕ).next (n + 1) = n + 2)
    (eF : (Γ.rightDerived (n + 1)).obj F ≅ (Abelian.extFunctorObj Z (n + 1)).obj F)
    (heF : eF = (ModuleSheafCohomology.rightDerivedIso c (n + 1) ≪≫
      ModuleSheafCohomology.rightDerivedCoyonedaSuccIso Z n).app F) :
    ((injectiveResolution F).isoRightDerivedObj Γ (n + 1)).inv ≫ eF.hom =
      (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        ((NatTrans.mapHomologicalComplex c.hom (ComplexShape.up ℕ)).app
          (injectiveResolution F).cocomplex) ≫
      (HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        hi hk).hom.app
          (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            (injectiveResolution F).cocomplex) ≫
      (ModuleSheafCohomology.extLeftHomologyData (injectiveResolution F) Z n).homologyIso.hom := by
  subst heF
  dsimp only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, ModuleSheafCohomology.rightDerivedIso]
  rw [InjectiveResolution.rightDerived_app_eq c.hom (injectiveResolution F) (n + 1),
    ModuleSheafCohomology.rightDerivedCoyonedaSuccIso_hom_app Z F n hi hk]
  have hassoc : ∀ {X₀ X₁ X₂ X₃ X₄ : Ab.{u + 1}}
      (p : X₀ ≅ X₁) (cM : X₁ ⟶ X₂) (q : X₃ ≅ X₂) (uv : X₂ ⟶ X₄),
      p.inv ≫ (p.hom ≫ cM ≫ q.inv) ≫ q.hom ≫ uv = cM ≫ uv := fun p cM q uv => by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact hassoc _ _ _ _

/-- Abstract Step C2b: naturality of `homologyFunctorIso' ≫ extLeftHomologyData.homologyIso`
along any chain map `fH` on `Hom(Z, I^•)` whose induced map on short-complex homology equals `r`. -/
private lemma abstract_homChainMap_homology_comp_ext
    {A : Type (u + 2)} [Category.{u + 1} A] [Abelian A] [HasExt.{u + 1} A]
    (Z M M' : A) (I : InjectiveResolution M) (I' : InjectiveResolution M') (n : ℕ)
    (hi : (ComplexShape.up ℕ).prev (n + 1) = n)
    (hk : (ComplexShape.up ℕ).next (n + 1) = n + 2)
    (fH : ((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex ⟶
      ((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I'.cocomplex)
    (r : AddCommGrpCat.of (Ext Z M (n + 1)) ⟶ AddCommGrpCat.of (Ext Z M' (n + 1)))
    (hcomm : ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' Ab.{u + 1} (ComplexShape.up ℕ)
          n (n + 1) (n + 2)).map fH) ≫
        (ModuleSheafCohomology.extLeftHomologyData I' Z n).homologyIso.hom =
      (ModuleSheafCohomology.extLeftHomologyData I Z n).homologyIso.hom ≫ r) :
    (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map fH ≫
      (HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        hi hk).hom.app
          (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            I'.cocomplex) ≫
      (ModuleSheafCohomology.extLeftHomologyData I' Z n).homologyIso.hom =
    ((HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        hi hk).hom.app
          (((preadditiveCoyoneda.obj (op Z)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            I.cocomplex) ≫
      (ModuleSheafCohomology.extLeftHomologyData I Z n).homologyIso.hom) ≫ r := by
  have hnat_hfi := (HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ)
    n (n + 1) (n + 2) hi hk).hom.naturality fH
  have hstep : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ab.{u + 1}}
      (f : X₁ ⟶ Y₁) (u : X₁ ⟶ X₂) (u' : Y₁ ⟶ Y₂) (g : X₂ ⟶ Y₂)
      (v : X₂ ⟶ X₃) (v' : Y₂ ⟶ Y₃) (w : X₃ ⟶ Y₃),
      f ≫ u' = u ≫ g → g ≫ v' = v ≫ w → f ≫ u' ≫ v' = (u ≫ v) ≫ w := by
    intro _ _ _ _ _ _ f u u' g v v' w h₁ h₂
    simp only [Category.assoc, reassoc_of% h₁, h₂]
  exact hstep _ _ _ _ _ _ _ hnat_hfi hcomm

/-- `globalSectionsCorepresentation` typed with `Abelian.toPreadditive` so downstream lemmas
never re-check `Sheaf.preadditive =?= sheafIsAbelian.toPreadditive`. -/
private def corepAb (X' : Scheme.{u}) :
    Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1} ≅
      (@preadditiveCoyoneda (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) _
        CategoryTheory.Abelian.toPreadditive).obj
        (op ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) :=
  Stacks.Cohomology.GlobalSections.globalSectionsCorepresentation.{0} X'.smallEtaleTopology

/-- The degree-`k` additive map `Hom(ℤ, I^k) →+ Hom(ℤ, I'^k)` induced by `ã` and `φ`. -/
private def rGammaHomMap {X' : Scheme.{u}} (ã : X' ⟶ X')
    {M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M))
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex) (k : ℕ) :
    ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ I.cocomplex.X k) →+
      ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ I'.cocomplex.X k) where
  toFun g := (etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≫ (etaleAbelianInverseImage.{u, 0} ã).map g ≫ φ.f k
  map_zero' := by rw [(etaleAbelianInverseImage.{u, 0} ã).map_zero, zero_comp, comp_zero]
  map_add' g₁ g₂ := by
    rw [(etaleAbelianInverseImage.{u, 0} ã).map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The `ℕ`-chain map on `Hom(ℤ, I^•)` corresponding to `rGammaChainMapNat` under `corepAb`. -/
private def rGammaHomChainMap {X' : Scheme.{u}} (ã : X' ⟶ X')
    {M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M))
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex) :
    (((@preadditiveCoyoneda (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) _
        CategoryTheory.Abelian.toPreadditive).obj
      (op ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))))).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex ⟶
      (((@preadditiveCoyoneda (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) _
          CategoryTheory.Abelian.toPreadditive).obj
        (op ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))))).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I'.cocomplex where
  f k := AddCommGrpCat.ofHom (rGammaHomMap ã I I' φ k)
  comm' i j _ := by
    let Z := (constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    let L := etaleAbelianInverseImage.{u, 0} ã
    ext (g : Z ⟶ I.cocomplex.X i)
    change ((etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app _ ≫
        L.map g ≫ φ.f i) ≫ I'.cocomplex.d i j =
      (etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app _ ≫
        L.map (g ≫ I.cocomplex.d i j) ≫ φ.f j
    have hφc : φ.f i ≫ I'.cocomplex.d i j = L.map (I.cocomplex.d i j) ≫ φ.f j := φ.comm i j
    rw [Category.assoc, Category.assoc, hφc, L.map_comp, Category.assoc]

/-- Compatibility of `rGammaChainMapNat` with `rGammaHomChainMap` across `corepAb`. -/
private lemma rGammaChainMapNat_comp_corepresentation {X' : Scheme.{u}} (ã : X' ⟶ X')
    {M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M))
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex) :
    rGammaChainMapNat ã I I' φ ≫
        (NatTrans.mapHomologicalComplex (corepAb X').hom (ComplexShape.up ℕ)).app I'.cocomplex =
      (NatTrans.mapHomologicalComplex (corepAb X').hom (ComplexShape.up ℕ)).app I.cocomplex ≫
        rGammaHomChainMap ã I I' φ := by
  let c := Stacks.Cohomology.GlobalSections.globalSectionsCorepresentation.{0} X'.smallEtaleTopology
  let Γ := Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}
  let L := etaleAbelianInverseImage.{u, 0} ã
  let adj := etaleAbelianInverseImageDirectImageAdj.{u, 0} ã
  apply HomologicalComplex.hom_ext
  intro k
  ext s
  obtain ⟨g, rfl⟩ := (ConcreteCategory.bijective_of_isIso (c.inv.app (I.cocomplex.X k))).2 s
  have hcancel := ConcreteCategory.congr_hom (c.inv_hom_id_app (I.cocomplex.X k)) g
  change c.hom.app (I'.cocomplex.X k) (Γ.map (φ.f k)
      ((etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app (L.obj (I.cocomplex.X k))
        (Γ.map (adj.unit.app (I.cocomplex.X k)) (c.inv.app (I.cocomplex.X k) g)))) =
    (etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app _ ≫
      L.map (c.hom.app (I.cocomplex.X k) (c.inv.app (I.cocomplex.X k) g)) ≫ φ.f k
  have hnat_c := ConcreteCategory.congr_hom (c.hom.naturality (φ.f k))
    ((etaleAbelianDirectImageCompΓIso.{u, 0} ã).hom.app (L.obj (I.cocomplex.X k))
      (Γ.map (adj.unit.app (I.cocomplex.X k)) (c.inv.app (I.cocomplex.X k) g)))
  change c.hom.app (I'.cocomplex.X k) (Γ.map (φ.f k) _) =
    (c.hom.app (L.obj (I.cocomplex.X k)) _) ≫ φ.f k at hnat_c
  rw [hnat_c, globalSectionsCorepresentation_unit_comp_directImageCompΓIso ã
    (I.cocomplex.X k) g, show c.hom.app (I.cocomplex.X k) (c.inv.app (I.cocomplex.X k) g) = g
      from hcancel, Category.assoc]

/-- On `extLeftHomologyData`, `ShortComplex.homologyMap` of `rGammaHomChainMap` equals
`etaleCohomologyRestrictionMap`. -/
private lemma rGammaHomChainMap_homologyMap_eq_restriction {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})] (ã : X' ⟶ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)) (n : ℕ)
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex)
    (hφ : (etaleAbelianInverseImage.{u, 0} ã).map (I.ι.f 0) ≫ φ.f 0 = I'.ι.f 0) :
    let Z := (constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    let θ_sc : ModuleSheafCohomology.homShortComplex I Z n ⟶
        ModuleSheafCohomology.homShortComplex I' Z n :=
      (HomologicalComplex.shortComplexFunctor' Ab.{u + 1} (ComplexShape.up ℕ)
        n (n + 1) (n + 2)).map (rGammaHomChainMap ã I I' φ)
    ShortComplex.homologyMap θ_sc ≫
      (ModuleSheafCohomology.extLeftHomologyData I' Z n).homologyIso.hom =
    (ModuleSheafCohomology.extLeftHomologyData I Z n).homologyIso.hom ≫
      AddCommGrpCat.ofHom (etaleCohomologyRestrictionMap.{u, 0, u + 1} ã M (n + 1)) := by
  intro Z θ_sc
  let L := etaleAbelianInverseImage.{u, 0} ã
  have hres_eq : ∀ (g : Z ⟶ I.cocomplex.X (n + 1))
      (hg : g ≫ I.cocomplex.d (n + 1) (n + 2) = 0),
      etaleCohomologyRestrictionMap.{u, 0, u + 1} ã M (n + 1) (I.extMk g (n + 2) rfl hg) =
        I'.extMk (rGammaHomMap ã I I' φ (n + 1) g) (n + 2) rfl
          (by
            have hφc : φ.f (n + 1) ≫ I'.cocomplex.d (n + 1) (n + 2) =
                L.map (I.cocomplex.d (n + 1) (n + 2)) ≫ φ.f (n + 2) := φ.comm (n + 1) (n + 2)
            change ((etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app _ ≫
              L.map g ≫ φ.f (n + 1)) ≫ I'.cocomplex.d (n + 1) (n + 2) = 0
            rw [Category.assoc, Category.assoc, hφc,
              ← L.map_comp_assoc, hg, L.map_zero, zero_comp, comp_zero]) := by
    intro g hg
    rw [etaleCohomologyRestrictionMap_apply,
      Stacks.Cohomology.ModuleComparison.mapExactFunctor_extMk L I I' φ hφ g rfl hg,
      InjectiveResolution.mk₀_comp_extMk]
    rfl
  let hdata : ShortComplex.LeftHomologyMapData θ_sc
      (ModuleSheafCohomology.extLeftHomologyData I Z n)
      (ModuleSheafCohomology.extLeftHomologyData I' Z n) :=
    { φK := AddCommGrpCat.ofHom
        { toFun := fun t => ⟨rGammaHomMap ã I I' φ (n + 1) t.val, by
            let g : Z ⟶ I.cocomplex.X (n + 1) := t.val
            have hg : g ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := t.property
            have hφc : φ.f (n + 1) ≫ I'.cocomplex.d (n + 1) (n + 2) =
                L.map (I.cocomplex.d (n + 1) (n + 2)) ≫ φ.f (n + 2) := φ.comm (n + 1) (n + 2)
            change ((etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app _ ≫
              L.map g ≫ φ.f (n + 1)) ≫ I'.cocomplex.d (n + 1) (n + 2) = 0
            rw [Category.assoc, Category.assoc, hφc,
              ← L.map_comp_assoc, hg, L.map_zero, zero_comp, comp_zero]⟩
          map_zero' := by apply Subtype.ext; exact (rGammaHomMap ã I I' φ (n + 1)).map_zero
          map_add' := fun t₁ t₂ => by
            apply Subtype.ext; exact (rGammaHomMap ã I I' φ (n + 1)).map_add t₁.val t₂.val }
      φH := AddCommGrpCat.ofHom (etaleCohomologyRestrictionMap.{u, 0, u + 1} ã M (n + 1))
      commi := by ext t; rfl
      commf' := by
        ext (t : Z ⟶ I.cocomplex.X n)
        apply Subtype.ext
        change (etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app _ ≫
            L.map (t ≫ I.cocomplex.d n (n + 1)) ≫ φ.f (n + 1) =
          ((etaleAbelianInverseImageConstantIso.{u, 0} ã).inv.app _ ≫
            L.map t ≫ φ.f n) ≫ I'.cocomplex.d n (n + 1)
        have hφc : φ.f n ≫ I'.cocomplex.d n (n + 1) =
            L.map (I.cocomplex.d n (n + 1)) ≫ φ.f (n + 1) := φ.comm n (n + 1)
        rw [Category.assoc, Category.assoc, hφc, L.map_comp, Category.assoc]
      commπ := by
        ext t
        exact hres_eq t.val t.property }
  exact hdata.homologyMap_comm

/-- Componentwise positive-degree formula for `rightDerivedΓIsoExtFunctorObj` on `X'.smallEtaleTopology`. -/
private lemma rightDerivedΓIsoExtFunctorObj_app_succ {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoExtFunctorObj.{0}
        X'.smallEtaleTopology (n + 1)).app M =
      (ModuleSheafCohomology.rightDerivedIso (corepAb X') (n + 1) ≪≫
        ModuleSheafCohomology.rightDerivedCoyonedaSuccIso
          ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))) n).app M :=
  congrArg (fun e => e.app M)
    (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoExtFunctorObj_succ.{0}
      X'.smallEtaleTopology n)

/-- Composite isomorphism `H^{n+1}(Γ(I_F^•)) ≅ Ext^{n+1}(ℤ, F)` for a single sheaf `F`,
cancelling `Γ.rightDerived` once per sheaf. -/
private def resHomologyIsoExt {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (F : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).obj
        (((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (injectiveResolution F).cocomplex) ≅
      (Abelian.extFunctorObj ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))) (n + 1)).obj F :=
  ((injectiveResolution F).isoRightDerivedObj
      (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n + 1)).symm ≪≫
    (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoExtFunctorObj.{0}
      X'.smallEtaleTopology (n + 1)).app F

/-- Composite isomorphism `H^{n+1}(Γ(I_F^•)) ≅ (Sheaf.functorH ... (n+1)).obj F` for a single
sheaf `F`, cancelling `Γ.rightDerived` and avoiding `Abelian.extFunctorObj` downstream. -/
private def resHomologyIsoH {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (F : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).obj
        (((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (injectiveResolution F).cocomplex) ≅
      (Sheaf.functorH X'.smallEtaleTopology (n + 1)).obj F :=
  ((injectiveResolution F).isoRightDerivedObj
      (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n + 1)).symm ≪≫
    (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0}
      X'.smallEtaleTopology (n + 1)).app F

/-- Single-sheaf resolution-to-`Ext` formula on `X'.smallEtaleTopology`. -/
private lemma resHomologyIsoExt_hom {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (F : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ)
    (hi : (ComplexShape.up ℕ).prev (n + 1) = n)
    (hk : (ComplexShape.up ℕ).next (n + 1) = n + 2) :
    let Z := (constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    (resHomologyIsoExt F n).hom =
      (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        ((NatTrans.mapHomologicalComplex (corepAb X').hom (ComplexShape.up ℕ)).app
          (injectiveResolution F).cocomplex) ≫
      (HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        hi hk).hom.app
          ((((@preadditiveCoyoneda (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) _
              CategoryTheory.Abelian.toPreadditive).obj (op Z)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj (injectiveResolution F).cocomplex) ≫
      (ModuleSheafCohomology.extLeftHomologyData (injectiveResolution F) Z n).homologyIso.hom :=
  abstract_isoRightDerivedObj_inv_comp_ext
    (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
    F (corepAb X') n hi hk
    ((Stacks.Cohomology.GlobalSections.rightDerivedΓIsoExtFunctorObj.{0}
      X'.smallEtaleTopology (n + 1)).app F)
    (rightDerivedΓIsoExtFunctorObj_app_succ F n)

/-- Single-sheaf resolution-to-`Sheaf.functorH` formula on `X'.smallEtaleTopology`. -/
private lemma resHomologyIsoH_hom {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (F : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ)
    (hi : (ComplexShape.up ℕ).prev (n + 1) = n)
    (hk : (ComplexShape.up ℕ).next (n + 1) = n + 2) :
    let Z := (constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    (resHomologyIsoH F n).hom =
      (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        ((NatTrans.mapHomologicalComplex (corepAb X').hom (ComplexShape.up ℕ)).app
          (injectiveResolution F).cocomplex) ≫
      (HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        hi hk).hom.app
          ((((@preadditiveCoyoneda (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) _
              CategoryTheory.Abelian.toPreadditive).obj (op Z)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj (injectiveResolution F).cocomplex) ≫
      (ModuleSheafCohomology.extLeftHomologyData (injectiveResolution F) Z n).homologyIso.hom := by
  intro Z
  have heH := Stacks.Cohomology.GlobalSections.functorH_eq_extFunctorObj.{0}
    X'.smallEtaleTopology (n + 1)
  have hstep : (resHomologyIsoH F n).hom =
      (resHomologyIsoExt F n).hom ≫ eqToHom (congrArg (fun G => G.obj F) heH.symm) := by
    change _ ≫ _ ≫ (eqToHom heH.symm).app F = _
    rw [eqToHom_app, ← Category.assoc]; rfl
  have hcast : ∀ {F₁ F₂ : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1}}
      (h : F₁ = F₂) {X₀ : Ab.{u + 1}} (f : X₀ ⟶ F₂.obj F) (g : X₀ ⟶ F₁.obj F) (_ : HEq f g),
      f ≫ eqToHom (congrArg (fun G => G.obj F) h.symm) = g := by
    rintro F₁ _ rfl _ f g hfg; cases hfg; simp
  exact hstep.trans
    ((congrArg (· ≫ _) (resHomologyIsoExt_hom F n hi hk)).trans (hcast heH _ _ HEq.rfl))

/-- Step C2a: Compatibility of `H^{n+1}(rGammaChainMapNat)` with `H^{n+1}(rGammaHomChainMap)`
across `corepAb` (for arbitrary injective resolutions `I`, `I'`). -/
private lemma rGammaChainMapNat_homology_comp_corep {X' : Scheme.{u}} (ã : X' ⟶ X')
    {M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)) (n : ℕ)
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex) :
    (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        (rGammaChainMapNat ã I I' φ) ≫
      (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        ((NatTrans.mapHomologicalComplex (corepAb X').hom (ComplexShape.up ℕ)).app
          I'.cocomplex) =
    (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        ((NatTrans.mapHomologicalComplex (corepAb X').hom (ComplexShape.up ℕ)).app
          I.cocomplex) ≫
      (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        (rGammaHomChainMap ã I I' φ) := by
  rw [← Functor.map_comp, rGammaChainMapNat_comp_corepresentation, Functor.map_comp]

/-- Step C2b: Compatibility of `H^{n+1}(rGammaHomChainMap)` with `etaleCohomologyRestrictionMap`
across `homologyFunctorIso'` and `extLeftHomologyData` (for arbitrary `I`, `I'`). -/
private lemma rGammaHomChainMap_homology_comp_ext {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})] (ã : X' ⟶ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)) (n : ℕ)
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex)
    (hφ : (etaleAbelianInverseImage.{u, 0} ã).map (I.ι.f 0) ≫ φ.f 0 = I'.ι.f 0)
    (hi : (ComplexShape.up ℕ).prev (n + 1) = n)
    (hk : (ComplexShape.up ℕ).next (n + 1) = n + 2) :
    let Z := (constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        (rGammaHomChainMap ã I I' φ) ≫
      (HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        hi hk).hom.app
          ((((@preadditiveCoyoneda (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) _
              CategoryTheory.Abelian.toPreadditive).obj (op Z)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I'.cocomplex) ≫
      (ModuleSheafCohomology.extLeftHomologyData I' Z n).homologyIso.hom =
    ((HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        hi hk).hom.app
          ((((@preadditiveCoyoneda (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) _
              CategoryTheory.Abelian.toPreadditive).obj (op Z)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I.cocomplex) ≫
      (ModuleSheafCohomology.extLeftHomologyData I Z n).homologyIso.hom) ≫
      AddCommGrpCat.ofHom (etaleCohomologyRestrictionMap.{u, 0, u + 1} ã M (n + 1)) :=
  abstract_homChainMap_homology_comp_ext
    ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
    M ((etaleAbelianInverseImage.{u, 0} ã).obj M) I I' n hi hk
    (rGammaHomChainMap ã I I' φ)
    (AddCommGrpCat.ofHom (etaleCohomologyRestrictionMap.{u, 0, u + 1} ã M (n + 1)))
    (rGammaHomChainMap_homologyMap_eq_restriction ã M I I' n φ hφ)

/-- Step C2: Transporting `H^{n+1}(rGammaChainMapNat)` along any resolution-to-`functorH`
isomorphisms satisfying the `resHomologyIsoH_hom` formula yields `etaleCohomologyRestrictionMap`. -/
private lemma resHomologyIsoH_naturality_of_hom {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})] (ã : X' ⟶ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})
    (I : InjectiveResolution M)
    (I' : InjectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)) (n : ℕ)
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex ⟶ I'.cocomplex)
    (hφ : (etaleAbelianInverseImage.{u, 0} ã).map (I.ι.f 0) ≫ φ.f 0 = I'.ι.f 0)
    (hi : (ComplexShape.up ℕ).prev (n + 1) = n)
    (hk : (ComplexShape.up ℕ).next (n + 1) = n + 2)
    (eM : (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).obj
        (((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj I.cocomplex) ≅
      (Sheaf.functorH X'.smallEtaleTopology (n + 1)).obj M)
    (eLM : (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).obj
        (((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj I'.cocomplex) ≅
      (Sheaf.functorH X'.smallEtaleTopology (n + 1)).obj ((etaleAbelianInverseImage.{u, 0} ã).obj M))
    (heM : eM.hom =
      (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        ((NatTrans.mapHomologicalComplex (corepAb X').hom (ComplexShape.up ℕ)).app I.cocomplex) ≫
      (HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        hi hk).hom.app
          ((((@preadditiveCoyoneda (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) _
              CategoryTheory.Abelian.toPreadditive).obj
            (op ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
              (AddCommGrpCat.of (ULift.{u + 1} ℤ))))).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I.cocomplex) ≫
      (ModuleSheafCohomology.extLeftHomologyData I
        ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) n).homologyIso.hom)
    (heLM : eLM.hom =
      (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        ((NatTrans.mapHomologicalComplex (corepAb X').hom (ComplexShape.up ℕ)).app I'.cocomplex) ≫
      (HomologicalComplex.homologyFunctorIso' Ab.{u + 1} (ComplexShape.up ℕ) n (n + 1) (n + 2)
        hi hk).hom.app
          ((((@preadditiveCoyoneda (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) _
              CategoryTheory.Abelian.toPreadditive).obj
            (op ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
              (AddCommGrpCat.of (ULift.{u + 1} ℤ))))).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I'.cocomplex) ≫
      (ModuleSheafCohomology.extLeftHomologyData I'
        ((constantSheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) n).homologyIso.hom) :
    eM.inv ≫
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        (rGammaChainMapNat ã I I' φ) ≫
      eLM.hom =
    AddCommGrpCat.ofHom (etaleCohomologyRestrictionMap.{u, 0, u + 1} ã M (n + 1)) := by
  have hθ_nat := rGammaChainMapNat_homology_comp_corep ã I I' n φ
  have hext := rGammaHomChainMap_homology_comp_ext ã M I I' n φ hφ hi hk
  have hdiag : ∀ {X₁ X₂ X₃ X₄ Y₂ Y₃ : Ab.{u + 1}}
      (fΓ : X₁ ⟶ X₂) (cM : X₁ ⟶ X₃) (cLM : X₂ ⟶ Y₂) (fH : X₃ ⟶ Y₂)
      (uv : X₃ ⟶ X₄) (uv' : Y₂ ⟶ Y₃) (e' : X₄ ⟶ Y₃),
      fΓ ≫ cLM = cM ≫ fH → fH ≫ uv' = uv ≫ e' →
      fΓ ≫ cLM ≫ uv' = (cM ≫ uv) ≫ e' := by
    intro _ _ _ _ _ _ fΓ cM cLM fH uv uv' e' h₁ h₂
    simp only [Category.assoc, reassoc_of% h₁, h₂]
  have hsq :
      (HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
          (rGammaChainMapNat ã I I' φ) ≫ eLM.hom =
      eM.hom ≫ AddCommGrpCat.ofHom (etaleCohomologyRestrictionMap.{u, 0, u + 1} ã M (n + 1)) :=
    (congrArg (_ ≫ ·) heLM).trans
      ((hdiag _ _ _ _ _ _ _ hθ_nat hext).trans (congrArg (· ≫ _) heM.symm))
  exact (Iso.inv_comp_eq eM).mpr hsq

/-- Step C2 instantiated at the chosen injective resolutions. -/
private lemma resHomologyIsoH_naturality {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})] (ã : X' ⟶ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ)
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution M).cocomplex ⟶
      (injectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)).cocomplex)
    (hφ : (etaleAbelianInverseImage.{u, 0} ã).map ((injectiveResolution M).ι.f 0) ≫ φ.f 0 =
      (injectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)).ι.f 0) :
    let L := etaleAbelianInverseImage.{u, 0} ã
    (resHomologyIsoH M n).inv ≫
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
        (rGammaChainMapNat ã (injectiveResolution M) (injectiveResolution (L.obj M)) φ) ≫
      (resHomologyIsoH (L.obj M) n).hom =
    AddCommGrpCat.ofHom (etaleCohomologyRestrictionMap.{u, 0, u + 1} ã M (n + 1)) := by
  intro L
  have hi : (ComplexShape.up ℕ).prev (n + 1) = n := by simp
  have hk : (ComplexShape.up ℕ).next (n + 1) = n + 2 := by simp
  exact resHomologyIsoH_naturality_of_hom ã M
    (injectiveResolution M) (injectiveResolution (L.obj M)) n φ hφ hi hk
    (resHomologyIsoH M n) (resHomologyIsoH (L.obj M) n)
    (resHomologyIsoH_hom M n hi hk) (resHomologyIsoH_hom (L.obj M) n hi hk)

end RGammaRestriction

section PublicExport

attribute [-instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale

attribute [local instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

local instance (priority := high) hasSheafify_smallEtale_rgr_pub (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  Stacks.ModuleSheaf.hasSheafify_addCommGrpCat.{u + 1} X.smallEtaleTopology

local instance additive_Γ_smallEtale_rgr_pub (Z : Scheme.{u}) :
    (Sheaf.Γ Z.smallEtaleTopology AddCommGrpCat.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Canonical isomorphism `H^n(RΓ(X', F[0])) ≅ H^n(X', F)` combining
`homologyTotalRightDerivedSingleIso` and `rightDerivedΓIsoFunctorH`. -/
def totalDerivedΓIsoH {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (F : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} (n : ℤ)).obj
      ((Stacks.DerivedFunctor.totalRightDerived
        (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1})).obj
        ((DerivedCategory.singleFunctor _ 0).obj F)) ≅
      (Sheaf.functorH X'.smallEtaleTopology n).obj F :=
  Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso
      (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1})
      (Stacks.DerivedFunctor.totalRightDerived
        (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}))
      ((Stacks.DerivedFunctor.homotopyMap
        (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1})).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
      Stacks.DerivedFunctor.exists_quasiIso_isKInjective F n ≪≫
    (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0}
      X'.smallEtaleTopology n).app F

/-- The map on degree-`(n + 1)` hypercohomology `H^{n+1}(RΓ(M[0])) ⟶ H^{n+1}(RΓ((ã⁻¹ M)[0]))`
induced by the derived adjunction unit along `ã`. -/
def rGammaUnitHomologyMap {X' : Scheme.{u}} (ã : X' ⟶ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).obj
      ((Stacks.DerivedFunctor.totalRightDerived
        (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1})).obj
        ((DerivedCategory.singleFunctor _ 0).obj M)) ⟶
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).obj
      ((Stacks.DerivedFunctor.totalRightDerived
        (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1})).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((etaleAbelianInverseImage.{u, 0} ã).obj M))) :=
  let Γ := Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}
  let RΓ := Stacks.DerivedFunctor.totalRightDerived Γ
  let L := etaleAbelianInverseImage.{u, 0} ã
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).map
    (RΓ.map ((etaleAbelianDerivedAdjunction.{u, 0} ã).unit.app
        ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
      (rGammaCompDerivedDirectImageIso ã).hom.app
        ((etaleAbelianDerivedInverseImage.{u, 0} ã).obj
          ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
      RΓ.map ((L.mapDerivedCategorySingleFunctor 0).hom.app M))

/-- Composite isomorphism `H^{n+1}(RΓ(F[0])) ≅ H^{n+1}(Γ(I_F^•))` using default `Preadditive`
instances and `Stacks.DerivedFunctor.homotopyMap`. -/
private def totalDerivedIsoRes {X' : Scheme.{u}}
    (F : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} ((n + 1 : ℕ) : ℤ)).obj
        ((Stacks.DerivedFunctor.totalRightDerived
          (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1})).obj
          ((DerivedCategory.singleFunctor _ 0).obj F)) ≅
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).obj
        (((Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (injectiveResolution F).cocomplex) :=
  Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso
      (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1})
      (Stacks.DerivedFunctor.totalRightDerived
        (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}))
      ((Stacks.DerivedFunctor.homotopyMap
        (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1})).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
      Stacks.DerivedFunctor.exists_quasiIso_isKInjective F (n + 1) ≪≫
    (injectiveResolution F).isoRightDerivedObj
      (Sheaf.Γ X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n + 1)

/-- The morphism `(Sheaf.functorH X'.smallEtaleTopology n).obj M ⟶ (Sheaf.functorH ...).obj (ã⁻¹ M)`
realizing `etaleCohomologyRestrictionMap` with explicit `Sheaf.functorH` domain/codomain. -/
def etaleCohomologyRestrictionHom {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (ã : X' ⟶ X') (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (Sheaf.functorH X'.smallEtaleTopology n).obj M ⟶
      (Sheaf.functorH X'.smallEtaleTopology n).obj ((etaleAbelianInverseImage.{u, 0} ã).obj M) :=
  AddCommGrpCat.ofHom (etaleCohomologyRestrictionMap.{u, 0, u + 1} ã M n)

/-- Single-sheaf factoring of `(totalDerivedΓIsoH F (n + 1)).hom` through `totalDerivedIsoRes` and
`resHomologyIsoH`. -/
private lemma totalDerivedIsoH_hom_eq {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (F : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (totalDerivedΓIsoH F (n + 1)).hom =
      (totalDerivedIsoRes F n).hom ≫ (resHomologyIsoH F n).hom := by
  dsimp only [totalDerivedΓIsoH, Iso.trans_hom, totalDerivedIsoRes, resHomologyIsoH, Iso.symm_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Single-sheaf factoring of `(totalDerivedΓIsoH F (n + 1)).inv` through `resHomologyIsoH` and
`totalDerivedIsoRes`. -/
private lemma totalDerivedIsoH_inv_eq {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (F : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (totalDerivedΓIsoH F (n + 1)).inv =
      (resHomologyIsoH F n).inv ≫ (totalDerivedIsoRes F n).inv := by
  dsimp only [totalDerivedΓIsoH, Iso.trans_inv, totalDerivedIsoRes, resHomologyIsoH, Iso.symm_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Step C1: Conjugating the derived unit map by `totalDerivedIsoRes` recovers `H^{n+1}(rGammaChainMapNat)`. -/
private lemma rGamma_unit_totalDerivedIsoRes {X' : Scheme.{u}} (ã : X' ⟶ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ)
    (φ : ((etaleAbelianInverseImage.{u, 0} ã).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution M).cocomplex ⟶
      (injectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)).cocomplex)
    (hφ : (etaleAbelianInverseImage.{u, 0} ã).map ((injectiveResolution M).ι.f 0) ≫ φ.f 0 =
      (injectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)).ι.f 0) :
    (totalDerivedIsoRes M n).inv ≫
      rGammaUnitHomologyMap ã M n ≫
      (totalDerivedIsoRes ((etaleAbelianInverseImage.{u, 0} ã).obj M) n).hom =
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) (n + 1)).map
      (rGammaChainMapNat ã (injectiveResolution M)
        (injectiveResolution ((etaleAbelianInverseImage.{u, 0} ã).obj M)) φ) := by
  have h1 := rGamma_unit_homology_eq_θΓ ã M n φ hφ
  dsimp only [rGammaUnitHomologyMap, totalDerivedIsoRes, Iso.trans_inv, Iso.trans_hom]
  rw [Category.assoc, reassoc_of% h1, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Step C3: Assembling Steps C1 and C2 through `totalDerivedIsoRes` and `resHomologyIsoH`
(parametric in `[HasExt]`). -/
private lemma rGamma_unit_via_resHomologyIsoH
    {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})] (ã : X' ≅ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    ((resHomologyIsoH M n).inv ≫ (totalDerivedIsoRes M n).inv) ≫
      rGammaUnitHomologyMap ã.hom M n ≫
      ((totalDerivedIsoRes ((etaleAbelianInverseImage.{u, 0} ã.hom).obj M) n).hom ≫
        (resHomologyIsoH ((etaleAbelianInverseImage.{u, 0} ã.hom).obj M) n).hom) =
    AddCommGrpCat.ofHom (etaleCohomologyRestrictionMap.{u, 0, u + 1} ã.hom M (n + 1)) := by
  let L := etaleAbelianInverseImage.{u, 0} ã.hom
  obtain ⟨φ, hφ⟩ := Stacks.Cohomology.ModuleComparison.exists_mapResolutionComparison L
    (injectiveResolution M) (injectiveResolution (L.obj M))
  have h1 := rGamma_unit_totalDerivedIsoRes ã.hom M n φ hφ
  have h2 := resHomologyIsoH_naturality ã.hom M n φ hφ
  have hassoc : ∀ {A₀ A₁ A₂ B₀ B₁ B₂ : AddCommGrpCat.{u + 1}}
      (eA : A₂ ⟶ A₁) (eB : B₁ ⟶ B₂) (tA : A₁ ⟶ A₀) (tB : B₀ ⟶ B₁)
      (u : A₀ ⟶ B₀) (v : A₁ ⟶ B₁) (w : A₂ ⟶ B₂),
      tA ≫ u ≫ tB = v → eA ≫ v ≫ eB = w →
      (eA ≫ tA) ≫ u ≫ (tB ≫ eB) = w := fun _ _ _ _ _ _ _ ht he => by
    simp only [Category.assoc, reassoc_of% ht, he]
  exact hassoc _ _ _ _ _ _ _ h1 h2

/-- **Lemma 4 (Derived unit on `RΓ(X')` equals `etaleCohomologyRestrictionMap` in positive degree)**:
For an isomorphism `ã : X' ≅ X'`, a sheaf `M`, and `n : ℕ`, the map on `H^{n+1}(X', M)` induced by
`RΓ(η_ã^L) ≫ (RΓ ∘ Rã_* ≅ RΓ) ≫ RΓ(singleFunctor)` across `totalDerivedΓIsoH` equals
`etaleCohomologyRestrictionMap ã.hom M (n + 1)`. -/
lemma rGamma_unit_eq_etaleCohomologyRestrictionMap
    {X' : Scheme.{u}}
    [HasExt.{u + 1} (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (ã : X' ≅ X')
    (M : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    rGammaUnitHomologyMap ã.hom M n ≫
      (totalDerivedΓIsoH ((etaleAbelianInverseImage.{u, 0} ã.hom).obj M) (n + 1)).hom =
    (totalDerivedΓIsoH M (n + 1)).hom ≫
      etaleCohomologyRestrictionHom ã.hom M (n + 1) := by
  rw [← Iso.inv_comp_eq, totalDerivedIsoH_inv_eq, totalDerivedIsoH_hom_eq]
  exact rGamma_unit_via_resHomologyIsoH ã M n

end PublicExport

end SimplyBranched.Conductors.Kisin
