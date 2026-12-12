/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
public import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.DerivedAdjunction

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

/-! ## Section 3a: Abstract Derived-Category and Adjunction Coherence Lemmas

Stated over abstract abelian categories and functors so that Lean never unfolds
concrete small-étale derived-category definitions during diagram chases. -/

section AbstractDerived

/-- Naturality of `ShortComplex.mapHomologyIso` in a natural transformation of exact functors. -/
lemma shortComplex_mapHomologyIso_natTrans
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {E E' : A ⥤ B} [E.Additive] [E'.Additive] [E.PreservesHomology] [E'.PreservesHomology]
    [PreservesFiniteLimits E']
    (α : E ⟶ E') (S : ShortComplex A) :
    ShortComplex.homologyMap (S.mapNatTrans α) ≫ (S.mapHomologyIso E').hom =
      (S.mapHomologyIso E).hom ≫ α.app S.homology := by
  have hcyc : ShortComplex.cyclesMap (S.mapNatTrans α) ≫ (S.mapCyclesIso E').hom =
      (S.mapCyclesIso E).hom ≫ α.app S.cycles := by
    apply (cancel_mono (E'.map S.iCycles)).1
    rw [Category.assoc, Category.assoc, ← α.naturality S.iCycles]
    simp only [ShortComplex.mapCyclesIso_hom_iCycles, ShortComplex.mapCyclesIso_hom_iCycles_assoc]
    exact ShortComplex.cyclesMap_i (S.mapNatTrans α)
  apply (cancel_epi (S.map E).homologyπ).1
  rw [ShortComplex.homologyπ_naturality_assoc,
    Stacks.Homology.mapHomologyIso_homologyπ S E',
    reassoc_of% (Stacks.Homology.mapHomologyIso_homologyπ S E),
    α.naturality S.homologyπ, reassoc_of% hcyc]

/-- Composition compatibility of `ShortComplex.mapHomologyIso` for exact functors. -/
lemma shortComplex_mapHomologyIso_comp
    {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (S : ShortComplex A) :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  have hcyc : (S.mapCyclesIso (F ⋙ G)).hom =
      ((S.map F).mapCyclesIso G).hom ≫ G.map (S.mapCyclesIso F).hom := by
    apply (cancel_mono ((F ⋙ G).map S.iCycles)).1
    change (S.mapCyclesIso (F ⋙ G)).hom ≫ G.map (F.map S.iCycles) =
      (((S.map F).mapCyclesIso G).hom ≫ G.map (S.mapCyclesIso F).hom) ≫ G.map (F.map S.iCycles)
    rw [Category.assoc, ← G.map_comp, ShortComplex.mapCyclesIso_hom_iCycles,
      ShortComplex.mapCyclesIso_hom_iCycles]
    exact ShortComplex.mapCyclesIso_hom_iCycles S (F ⋙ G)
  apply (cancel_epi (S.map (F ⋙ G)).homologyπ).1
  rw [Stacks.Homology.mapHomologyIso_homologyπ S (F ⋙ G)]
  symm
  change ((S.map F).map G).homologyπ ≫ ((S.map F).mapHomologyIso G).hom ≫
      G.map (S.mapHomologyIso F).hom = _
  rw [reassoc_of% (Stacks.Homology.mapHomologyIso_homologyπ (S.map F) G),
    ← G.map_comp, Stacks.Homology.mapHomologyIso_homologyπ S F, G.map_comp,
    ← Category.assoc, ← hcyc]
  rfl

/-- Passage from a `Qh`-evaluation equation to the corresponding `Q`-evaluation equation for
a natural transformation `τD : H.mapDerivedCategory ⟶ F.mapDerivedCategory ⋙ G.mapDerivedCategory`. -/
lemma abstract_liftNatTrans_Qh_app_Q
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Abelian C₁] [Abelian C₂] [Abelian C₃]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : C₂ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (H : C₁ ⥤ C₃) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (τ : H ⟶ F ⋙ G)
    (τD : H.mapDerivedCategory ⟶ F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (hQh : ∀ K : HomotopyCategory C₁ (ComplexShape.up ℤ),
      τD.app (DerivedCategory.Qh.obj K) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactorsh.hom.app K) ≫
          G.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) =
        H.mapDerivedCategoryFactorsh.hom.app K ≫
          DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)).app K ≫
            (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app K))
    (C : CochainComplex C₁ ℤ) :
    τD.app (DerivedCategory.Q.obj C) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) =
      H.mapDerivedCategoryFactors.hom.app C ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app C ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app C) := by
  let q₁ := (DerivedCategory.quotientCompQhIso C₁).app C
  let q₂ := (DerivedCategory.quotientCompQhIso C₂).app ((F.mapHomologicalComplex _).obj C)
  let q₃ := (DerivedCategory.quotientCompQhIso C₃).app
    ((G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj C))
  let q₃H := (DerivedCategory.quotientCompQhIso C₃).app ((H.mapHomologicalComplex _).obj C)
  let K := (HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).obj C
  have hGnat : G.mapDerivedCategory.map
        (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app C)) ≫
      G.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory _).obj K) =
      G.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C₂ _).obj ((F.mapHomologicalComplex _).obj C)) ≫
      DerivedCategory.Qh.map
        ((G.mapHomotopyCategory _).map ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app C)) :=
    G.mapDerivedCategoryFactorsh.hom.naturality _
  have hGq := G.mapDerivedCategoryFactorsh_hom_app ((F.mapHomologicalComplex _).obj C)
  have hnat_τ := τD.naturality q₁.hom
  dsimp only [Functor.comp_map] at hnat_τ
  apply (cancel_epi (H.mapDerivedCategory.map q₁.hom)).1
  rw [reassoc_of% hnat_τ]
  apply (cancel_mono q₃.inv).1
  apply (cancel_mono (DerivedCategory.Qh.map ((G.mapHomotopyCategoryFactors _).inv.app
    ((F.mapHomologicalComplex _).obj C)))).1
  apply (cancel_mono (DerivedCategory.Qh.map ((G.mapHomotopyCategory _).map
    ((F.mapHomotopyCategoryFactors _).inv.app C)))).1
  simp only [Functor.map_comp, Category.assoc]
  have hlhs_eq :
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C) ≫
        G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C₂).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)) ≫
        G.mapDerivedCategory.map (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors _).inv.app C)) ≫
        G.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory _).obj K) =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj C) ≫
        (DerivedCategory.quotientCompQhIso C₃).inv.app
          ((G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj C)) ≫
        DerivedCategory.Qh.map ((G.mapHomotopyCategoryFactors _).inv.app ((F.mapHomologicalComplex _).obj C)) ≫
        DerivedCategory.Qh.map ((G.mapHomotopyCategory _).map ((F.mapHomotopyCategoryFactors _).inv.app C)) := by
    rw [hGnat, hGq]
    simp only [Category.assoc]
    congr 1
    rw [← G.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    rw [G.mapDerivedCategory.map_id, Category.id_comp]
  have h1' :
      τD.app (DerivedCategory.Qh.obj K) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategory.map q₁.hom) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj C) ≫
        q₃.inv ≫
        DerivedCategory.Qh.map ((G.mapHomotopyCategoryFactors _).inv.app ((F.mapHomologicalComplex _).obj C)) ≫
        DerivedCategory.Qh.map ((G.mapHomotopyCategory _).map ((F.mapHomotopyCategoryFactors _).inv.app C)) =
      H.mapDerivedCategory.map q₁.hom ≫
        H.mapDerivedCategoryFactors.hom.app C ≫
        q₃H.inv ≫
        DerivedCategory.Qh.map ((H.mapHomotopyCategoryFactors _).inv.app C) ≫
        DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)).app K ≫
          (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app K) := by
    have := hQh K
    rw [H.mapDerivedCategoryFactorsh_hom_app C, F.mapDerivedCategoryFactorsh_hom_app C] at this
    simp only [Functor.map_comp, Category.assoc] at this
    rw [hlhs_eq] at this
    simpa only [q₁, q₃, q₃H, Iso.app_hom, Iso.app_inv, DerivedCategory.Qh.map_comp,
      Category.assoc] using this
  rw [h1']
  -- Now compare the RHS: naturality of `quotientCompQhIso.inv` and `mapHomotopyCategoryFactors`.
  have hq3_nat := (DerivedCategory.quotientCompQhIso C₃).inv.naturality
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app C ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app C)
  dsimp only [Functor.comp_map] at hq3_nat
  rw [← DerivedCategory.Q.map_comp_assoc]
  dsimp only [q₃, q₃H, Iso.app_inv]
  rw [reassoc_of% hq3_nat]
  congr 3
  simp only [← DerivedCategory.Qh.map_comp]
  refine congrArg DerivedCategory.Qh.map ?_
  -- Pure homotopy-category identity on `K = quotient.obj C`.
  have hH : (H.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app C = 𝟙 _ := rfl
  have hG : (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) = 𝟙 _ := rfl
  have hGm : (G.mapHomotopyCategory (ComplexShape.up ℤ)).map
      ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app C) = 𝟙 _ :=
    (G.mapHomotopyCategory (ComplexShape.up ℤ)).map_id _
  have hτc : (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)).app K ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app K =
      (HomotopyCategory.quotient C₃ (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app C ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app C) := by
    rw [Functor.map_comp]
    rfl
  rw [hH, hG, hGm, hτc, Category.id_comp]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

private lemma mapDerivedCategoryHomologyIso_hom_app_Q
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (E : A ⥤ B) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (n : ℤ) (X : CochainComplex A ℤ) :
    (E.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj X) =
      (DerivedCategory.homologyFunctor B n).map (E.mapDerivedCategoryFactors.hom.app X) ≫
      (DerivedCategory.homologyFunctorFactors B n).hom.app ((E.mapHomologicalComplex _).obj X) ≫
      (E.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app X ≫
      E.map ((DerivedCategory.homologyFunctorFactors A n).inv.app X) := by
  simp [Functor.mapDerivedCategoryHomologyIso, Localization.liftNatIso,
    Functor.mapDerivedCategoryHomologyIsoAux, Localization.Lifting.iso, Category.assoc]

/-- Abstract homology commutation for a derived transformation `τD : H.mapDerivedCategory ⟶
F.mapDerivedCategory ⋙ G.mapDerivedCategory` lifting `τ : H ⟶ F ⋙ G`. -/
lemma abstract_mapDerivedCategoryHomologyIso_comm
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Abelian C₁] [Abelian C₂] [Abelian C₃]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : C₂ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (H : C₁ ⥤ C₃) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (τ : H ⟶ F ⋙ G)
    (τD : H.mapDerivedCategory ⟶ F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (hQ : ∀ C : CochainComplex C₁ ℤ,
      τD.app (DerivedCategory.Q.obj C) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C) ≫
          G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) =
        H.mapDerivedCategoryFactors.hom.app C ≫
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app C ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app C))
    (n : ℤ) (K : DerivedCategory C₁) :
    τ.app ((DerivedCategory.homologyFunctor C₁ n).obj K) ≫
        G.map ((F.mapDerivedCategoryHomologyIso n).inv.app K) ≫
        (G.mapDerivedCategoryHomologyIso n).inv.app (F.mapDerivedCategory.obj K) =
      (H.mapDerivedCategoryHomologyIso n).inv.app K ≫
        (DerivedCategory.homologyFunctor C₃ n).map (τD.app K) := by
  let lhs : DerivedCategory.homologyFunctor C₁ n ⋙ H ⟶
      F.mapDerivedCategory ⋙ G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₃ n :=
    Functor.whiskerLeft (DerivedCategory.homologyFunctor C₁ n) τ ≫
      Functor.whiskerRight (F.mapDerivedCategoryHomologyIso n).inv G ≫
      Functor.whiskerLeft F.mapDerivedCategory (G.mapDerivedCategoryHomologyIso n).inv
  let rhs : DerivedCategory.homologyFunctor C₁ n ⋙ H ⟶
      F.mapDerivedCategory ⋙ G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₃ n :=
    (H.mapDerivedCategoryHomologyIso n).inv ≫
      Functor.whiskerRight τD (DerivedCategory.homologyFunctor C₃ n)
  suffices h : lhs = rhs by exact congrArg (fun σ => σ.app K) h
  refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C₁ _) fun C => ?_
  dsimp only [lhs, rhs, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj]
  -- Cancel the isomorphisms on left and right using `Iso.app` directly (instant `IsIso`).
  apply (cancel_epi ((H.mapDerivedCategoryHomologyIso n).app (DerivedCategory.Q.obj C)).hom).1
  apply (cancel_mono ((G.mapDerivedCategoryHomologyIso n).app
    (F.mapDerivedCategory.obj (DerivedCategory.Q.obj C))).hom).1
  apply (cancel_mono (G.mapIso ((F.mapDerivedCategoryHomologyIso n).app
    (DerivedCategory.Q.obj C))).hom).1
  simp only [Iso.app_hom, Functor.mapIso_hom, Functor.comp_obj, Category.assoc]
  rw [Iso.inv_hom_id_app_assoc, ← G.map_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [G.map_id, Category.comp_id, Iso.hom_inv_id_app_assoc]
  -- Rewrite the `mapDerivedCategoryHomologyIso.hom` on `F.mapDerivedCategory.obj (Q.obj C)` using naturality.
  have hGnat := (G.mapDerivedCategoryHomologyIso n).hom.naturality (F.mapDerivedCategoryFactors.hom.app C)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hGnat
  have hGstep :
      (G.mapDerivedCategoryHomologyIso n).hom.app (F.mapDerivedCategory.obj (DerivedCategory.Q.obj C)) =
        (DerivedCategory.homologyFunctor C₃ n).map
          (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C)) ≫
        (G.mapDerivedCategoryHomologyIso n).hom.app
          (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj C)) ≫
        G.map ((DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.inv.app C)) := by
    rw [← Category.assoc, hGnat, Category.assoc, ← G.map_comp,
      ← (DerivedCategory.homologyFunctor C₂ n).map_comp, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [(DerivedCategory.homologyFunctor C₂ n).map_id, G.map_id, Category.comp_id]
  rw [mapDerivedCategoryHomologyIso_hom_app_Q H n C, hGstep,
    mapDerivedCategoryHomologyIso_hom_app_Q G n ((F.mapHomologicalComplex _).obj C),
    mapDerivedCategoryHomologyIso_hom_app_Q F n C]
  -- Use `hQ C` on the RHS!
  have hRHS_Q :
      (DerivedCategory.homologyFunctor C₃ n).map (τD.app (DerivedCategory.Q.obj C)) ≫
        (DerivedCategory.homologyFunctor C₃ n).map
          (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C)) ≫
        (DerivedCategory.homologyFunctor C₃ n).map
          (G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj C)) =
      (DerivedCategory.homologyFunctor C₃ n).map (H.mapDerivedCategoryFactors.hom.app C) ≫
        (DerivedCategory.homologyFunctor C₃ n).map
          (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app C ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app C)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hQ C]
  have hGcancel :
      G.map ((DerivedCategory.homologyFunctorFactors C₂ n).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)) ≫
        G.map ((DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.inv.app C)) ≫
        G.map ((DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app C) ≫
          (DerivedCategory.homologyFunctorFactors C₂ n).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) ≫
          (F.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app C ≫
          F.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app C)) =
      G.map ((F.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app C) ≫
        (F ⋙ G).map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app C) := by
    simp only [← G.map_comp]
    rw [← (DerivedCategory.homologyFunctor C₂ n).map_comp_assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]
    rw [(DerivedCategory.homologyFunctor C₂ n).map_id, Category.id_comp,
      Iso.inv_hom_id_app_assoc, G.map_comp]
    rfl
  simp only [Category.assoc]
  rw [hGcancel, reassoc_of% hRHS_Q]
  -- Cancel `homologyFunctor.map (H.mapDerivedCategoryFactors.hom.app C)` and use `homologyFunctorFactors.hom.naturality`.
  have hnat_hf := (DerivedCategory.homologyFunctorFactors C₃ n).hom.naturality
    ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app C ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app C)
  dsimp only [Functor.comp_map] at hnat_hf
  rw [reassoc_of% hnat_hf]
  -- Move `τ.app` past `H.map (homologyFunctorFactors.inv)` on LHS.
  have hnat_τ := τ.naturality ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app C)
  dsimp only [Functor.comp_obj] at hnat_τ
  rw [hnat_τ]
  congr 2
  -- Finally, reduce to `ShortComplex.mapHomologyIso` via our two 6-line lemmas!
  have h1 := shortComplex_mapHomologyIso_natTrans τ (C.sc n)
  have h2 := shortComplex_mapHomologyIso_comp F G (C.sc n)
  have hcomp_eq :
      (HomologicalComplex.homologyFunctor C₃ (ComplexShape.up ℤ) n).map
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app C ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app C) ≫
          (G.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) ≫
          G.map ((F.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app C) =
        (H.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app C ≫
          τ.app ((HomologicalComplex.homologyFunctor C₁ (ComplexShape.up ℤ) n).obj C) := by
    have hcomp_inv_id :
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app C =
          𝟙 _ := by
      ext i; rfl
    rw [hcomp_inv_id, Category.comp_id]
    change ShortComplex.homologyMap ((C.sc n).mapNatTrans τ) ≫
        (((C.sc n).map F).mapHomologyIso G).hom ≫ G.map ((C.sc n).mapHomologyIso F).hom =
      ((C.sc n).mapHomologyIso H).hom ≫ τ.app ((C.sc n).homology)
    rw [← h2]
    exact h1
  exact (reassoc_of% hcomp_eq.symm) _

/-- Abstract single-object compatibility for a derived composition isomorphism `eD`. -/
lemma abstract_compIso_singleFunctor
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Abelian C₁] [Abelian C₂] [Abelian C₃]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : C₂ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (H : C₁ ⥤ C₃) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (e : H ≅ F ⋙ G)
    (eD : H.mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (hQ : ∀ C : CochainComplex C₁ ℤ,
      eD.hom.app (DerivedCategory.Q.obj C) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app C) ≫
          G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) =
        H.mapDerivedCategoryFactors.hom.app C ≫
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app C ≫
            (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).inv.app C))
    (X : C₁) :
    G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) ≫
        (DerivedCategory.singleFunctor C₃ 0).map (e.inv.app X) =
      eD.inv.app ((DerivedCategory.singleFunctor C₁ 0).obj X) ≫
        (H.mapDerivedCategorySingleFunctor 0).hom.app X := by
  apply (cancel_epi (eD.hom.app ((DerivedCategory.singleFunctor C₁ 0).obj X))).1
  rw [← Category.assoc, Iso.hom_inv_id_app_assoc]
  let S := (HomologicalComplex.single C₁ (ComplexShape.up ℤ) 0).obj X
  have h1 := hQ S
  have hnat := eD.hom.naturality ((DerivedCategory.singleFunctorIsoCompQ C₁ 0).hom.app X)
  dsimp only [Functor.comp_map] at hnat
  -- Rewrite via `singleFunctorIsoCompQ` and `mapDerivedCategorySingleFunctor_hom_app`.
  simp only [Functor.mapDerivedCategorySingleFunctor_hom_app, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hnat]
  have hGnat := G.mapDerivedCategoryFactors.hom.naturality
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app X)
  dsimp only [Functor.comp_map] at hGnat
  have hGinv_q : G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C₂ 0).inv.app (F.obj X)) ≫
      G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ C₂ 0).hom.app (F.obj X)) = 𝟙 _ := by
    rw [← G.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, G.mapDerivedCategory.map_id]
  rw [reassoc_of% hGinv_q]
  have hGnat' :
      G.mapDerivedCategory.map (DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app X)) ≫
        G.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single C₂ (ComplexShape.up ℤ) 0).obj (F.obj X)) =
      G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S) ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app X)) :=
    hGnat
  rw [reassoc_of% hGnat', reassoc_of% h1]
  -- Now compare morphisms out of `Q.obj (H.mapHomologicalComplex.obj S)`!
  have hnat_q3 := (DerivedCategory.singleFunctorIsoCompQ C₃ 0).inv.naturality (e.inv.app X)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_q3
  rw [← hnat_q3]
  simp only [← DerivedCategory.Q.map_comp_assoc, Category.assoc]
  congr 2
  refine congrArg (· ≫ _) (congrArg DerivedCategory.Q.map ?_)
  ext
  simp [S, CochainComplex.singleFunctor, HomologicalComplex.singleMapHomologicalComplex,
    Functor.mapHomologicalComplexCompIso, NatTrans.mapHomologicalComplex,
    HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, eqToHom_map, eqToHom_trans_assoc]

/-- Abstract composition coherence for conjugates of adjunction-comparison isomorphisms. -/
lemma abstract_conjugateIso_comp
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} (adj₁ : L₁ ⊣ R₁)
    {L₂ : A ⥤ C} {R₂ : C ⥤ A} (adj₂ : L₂ ⊣ R₂)
    {L₃ : A ⥤ D} {R₃ : D ⥤ A} (adj₃ : L₃ ⊣ R₃)
    {La : B ⥤ C} {Ra : C ⥤ B} (adj_a : La ⊣ Ra)
    {Lb : C ⥤ D} {Rb : D ⥤ C} (adj_b : Lb ⊣ Rb)
    {Lba : B ⥤ D} {Rba : D ⥤ B} (adj_ba : Lba ⊣ Rba)
    (eL_a : L₁ ⋙ La ≅ L₂) (eL_b : L₂ ⋙ Lb ≅ L₃)
    (eL_ba : L₁ ⋙ Lba ≅ L₃) (eL_comp : Lba ≅ La ⋙ Lb)
    (hcoh : (Functor.associator L₁ La Lb).symm ≪≫
        Functor.isoWhiskerRight eL_a Lb ≪≫ eL_b =
      Functor.isoWhiskerLeft L₁ eL_comp.symm ≪≫ eL_ba) :
    Functor.isoWhiskerRight
        (conjugateIsoEquiv adj_ba (adj_a.comp adj_b) eL_comp.symm).symm R₁ ≪≫
      (conjugateIsoEquiv adj₃ (adj₁.comp adj_ba) eL_ba).symm =
    Functor.associator Rb Ra R₁ ≪≫
      Functor.isoWhiskerLeft Rb (conjugateIsoEquiv adj₂ (adj₁.comp adj_a) eL_a).symm ≪≫
      (conjugateIsoEquiv adj₃ (adj₂.comp adj_b) eL_b).symm := by
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  apply (adj₃.homEquiv _ X).symm.injective
  simp only [Adjunction.homEquiv_counit, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Category.id_comp, Functor.map_comp,
    Category.assoc]
  -- Simplify LHS via `conjugateEquiv_counit` for `eL_ba` and `eL_comp`.
  have hba_c := conjugateEquiv_counit (adj₁.comp adj_ba) adj₃ eL_ba.inv X
  have hcomp_c := conjugateEquiv_counit (adj_a.comp adj_b) adj_ba eL_comp.hom X
  have ha_c := conjugateEquiv_counit (adj₁.comp adj_a) adj₂ eL_a.inv (Rb.obj X)
  have hb_c := conjugateEquiv_counit (adj₂.comp adj_b) adj₃ eL_b.inv X
  change L₃.map (R₁.map ((conjugateEquiv (adj_a.comp adj_b) adj_ba eL_comp.hom).app X)) ≫
      L₃.map ((conjugateEquiv (adj₁.comp adj_ba) adj₃ eL_ba.inv).app X) ≫ adj₃.counit.app X =
    L₃.map ((conjugateEquiv (adj₁.comp adj_a) adj₂ eL_a.inv).app (Rb.obj X)) ≫
      L₃.map ((conjugateEquiv (adj₂.comp adj_b) adj₃ eL_b.inv).app X) ≫ adj₃.counit.app X
  rw [hba_c, hb_c]
  dsimp only [Functor.comp_obj]
  rw [eL_ba.inv.naturality_assoc, eL_b.inv.naturality_assoc]
  simp only [Adjunction.comp_counit_app, Functor.comp_map]
  rw [← Lb.map_comp_assoc, ha_c]
  simp only [Adjunction.comp_counit_app, Lb.map_comp, Category.assoc]
  have hLba_nat := (adj₁.counit).naturality ((conjugateEquiv (adj_a.comp adj_b) adj_ba eL_comp.hom).app X)
  dsimp only [Functor.comp_map, Functor.id_map] at hLba_nat
  rw [← Lba.map_comp_assoc, hLba_nat, Lba.map_comp, Category.assoc, hcomp_c]
  simp only [Adjunction.comp_counit_app, Functor.comp_obj]
  have hcomp_nat := eL_comp.hom.naturality (adj₁.counit.app (Ra.obj (Rb.obj X)))
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hcomp_nat
  rw [reassoc_of% hcomp_nat]
  -- Compare the two prefixes `eL_ba.inv ≫ eL_comp.hom` vs `eL_b.inv ≫ Lb.map eL_a.inv` via `hcoh`!
  have hinv := congrArg (fun e => e.inv.app (R₁.obj (Ra.obj (Rb.obj X)))) hcoh
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id, Category.assoc] at hinv
  exact (reassoc_of% hinv.symm) _

/-- Abstract compatibility of derived conjugate isomorphism with `totalRightDerivedUnit`:
if `eR : R₂ ⋙ R₁ ≅ R₃` is the underived conjugate of `eL : L₁ ⋙ L₂ ≅ L₃`, then the derived
conjugate `eRD : RR₂ ⋙ RR₁ ≅ RR₃` of the derived lift `eLD` intertwines the derived-functor units. -/
lemma abstract_derivedConjugate_unit
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} [L₁.Additive] [R₁.Additive]
    [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁] (adj₁ : L₁ ⊣ R₁)
    {L₂ : B ⥤ C} {R₂ : C ⥤ B} [L₂.Additive] [R₂.Additive]
    [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂] (adj₂ : L₂ ⊣ R₂)
    {L₃ : A ⥤ C} {R₃ : C ⥤ A} [L₃.Additive] [R₃.Additive]
    [PreservesFiniteLimits L₃] [PreservesFiniteColimits L₃] (adj₃ : L₃ ⊣ R₃)
    (RR₁ : DerivedCategory B ⥤ DerivedCategory A)
    (β₁ : R₁.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RR₁)
    [RR₁.IsRightDerivedFunctor β₁ (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))]
    (hB : ∀ K : CochainComplex B ℤ, ∃ (I : CochainComplex B ℤ) (q : K ⟶ I),
      I.IsKInjective ∧ QuasiIso q)
    (RR₂ : DerivedCategory C ⥤ DerivedCategory B)
    (β₂ : R₂.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RR₂)
    [RR₂.IsRightDerivedFunctor β₂ (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (RR₃ : DerivedCategory C ⥤ DerivedCategory A)
    (β₃ : R₃.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RR₃)
    [RR₃.IsRightDerivedFunctor β₃ (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (hC : ∀ K : CochainComplex C ℤ, ∃ (I : CochainComplex C ℤ) (q : K ⟶ I),
      I.IsKInjective ∧ QuasiIso q)
    (eL : L₁ ⋙ L₂ ≅ L₃) (eR : R₂ ⋙ R₁ ≅ R₃)
    (hconj : conjugateIsoEquiv adj₃ (adj₁.comp adj₂) eL = eR.symm)
    (eLD : L₁.mapDerivedCategory ⋙ L₂.mapDerivedCategory ≅ L₃.mapDerivedCategory)
    (heLD : ∀ M : HomotopyCategory A (ComplexShape.up ℤ),
      eLD.inv.app (DerivedCategory.Qh.obj M) ≫
          L₂.mapDerivedCategory.map (L₁.mapDerivedCategoryFactorsh.hom.app M) ≫
          L₂.mapDerivedCategoryFactorsh.hom.app ((L₁.mapHomotopyCategory _).obj M) =
        L₃.mapDerivedCategoryFactorsh.hom.app M ≫
          DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory eL.inv (ComplexShape.up ℤ)).app M ≫
            (Functor.mapHomotopyCategoryCompIso (Iso.refl (L₁ ⋙ L₂)) (ComplexShape.up ℤ)).inv.app M))
    (K : HomotopyCategory C (ComplexShape.up ℤ)) :
    let dadj₁ := Stacks.DerivedFunctor.derivedAdjunction adj₁ RR₁ β₁ hB
    let dadj₂ := Stacks.DerivedFunctor.derivedAdjunction adj₂ RR₂ β₂ hC
    let dadj₃ := Stacks.DerivedFunctor.derivedAdjunction adj₃ RR₃ β₃ hC
    β₁.app ((R₂.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        RR₁.map (β₂.app K) ≫
        (conjugateIsoEquiv dadj₃ (dadj₁.comp dadj₂) eLD).inv.app (DerivedCategory.Qh.obj K) =
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso eR (ComplexShape.up ℤ)).hom.app K) ≫
        β₃.app K := by
  intro dadj₁ dadj₂ dadj₃
  apply (dadj₃.homEquiv _ (DerivedCategory.Qh.obj K)).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  -- Evaluate RHS via `derivedAdjunction_counit_app` for `dadj₃`.
  rw [Stacks.DerivedFunctor.derivedAdjunction_counit_app adj₃ RR₃ β₃ hC K]
  have hnat3 := L₃.mapDerivedCategoryFactorsh.hom.naturality
    ((Functor.mapHomotopyCategoryCompIso eR (ComplexShape.up ℤ)).hom.app K)
  dsimp only [Functor.comp_map] at hnat3
  rw [reassoc_of% hnat3]
  -- Evaluate LHS via `conjugateEquiv_counit`, naturality of `eLD.inv`, and `derivedAdjunction_counit_app`.
  have hc3 := conjugateEquiv_counit (dadj₁.comp dadj₂) dadj₃ eLD.inv (DerivedCategory.Qh.obj K)
  change L₃.mapDerivedCategory.map (β₁.app ((R₂.mapHomotopyCategory _).obj K)) ≫
      L₃.mapDerivedCategory.map (RR₁.map (β₂.app K)) ≫
      L₃.mapDerivedCategory.map ((conjugateEquiv (dadj₁.comp dadj₂) dadj₃ eLD.inv).app
        (DerivedCategory.Qh.obj K)) ≫
      dadj₃.counit.app (DerivedCategory.Qh.obj K) = _
  rw [hc3]
  dsimp only [Functor.comp_obj]
  rw [eLD.inv.naturality_assoc, eLD.inv.naturality_assoc]
  simp only [Adjunction.comp_counit_app, Functor.comp_map]
  have hc1_nat := dadj₁.counit.naturality (β₂.app K)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hc1_nat
  rw [← L₂.mapDerivedCategory.map_comp_assoc,
    ← L₂.mapDerivedCategory.map_comp_assoc,
    Category.assoc, hc1_nat,
    L₂.mapDerivedCategory.map_comp, L₂.mapDerivedCategory.map_comp, Category.assoc, Category.assoc,
    Stacks.DerivedFunctor.derivedAdjunction_counit_app adj₂ RR₂ β₂ hC K,
    ← L₂.mapDerivedCategory.map_comp_assoc,
    Stacks.DerivedFunctor.derivedAdjunction_counit_app adj₁ RR₁ β₁ hB
      ((R₂.mapHomotopyCategory _).obj K),
    L₂.mapDerivedCategory.map_comp, Category.assoc]
  have hnat2 := L₂.mapDerivedCategoryFactorsh.hom.naturality
    ((Adjunction.mapHomotopyCategoryAdjunction adj₁ (ComplexShape.up ℤ)).counit.app
      ((R₂.mapHomotopyCategory (ComplexShape.up ℤ)).obj K))
  dsimp only [Functor.comp_map] at hnat2
  rw [reassoc_of% hnat2]
  -- Rewrite the leading `eLD.inv ≫ L₂.map (L₁.factorsh) ≫ L₂.factorsh` using `heLD`!
  have hlead := heLD ((R₁.mapHomotopyCategory _).obj ((R₂.mapHomotopyCategory _).obj K))
  rw [reassoc_of% hlead]
  congr 1
  simp only [← DerivedCategory.Qh.map_comp]
  congr 1
  -- Pure homotopy-category identity: check degreewise via `conjugateEquiv_counit` for `hconj`!
  rcases K with ⟨C'⟩
  have hdeg : ∀ m : ℤ,
      eL.inv.app (R₁.obj (R₂.obj (C'.X m))) ≫
        L₂.map (adj₁.counit.app (R₂.obj (C'.X m))) ≫ adj₂.counit.app (C'.X m) =
      L₃.map (eR.hom.app (C'.X m)) ≫ adj₃.counit.app (C'.X m) := fun m => by
    have hc := conjugateEquiv_counit (adj₁.comp adj₂) adj₃ eL.inv (C'.X m)
    have heR_eq : conjugateEquiv (adj₁.comp adj₂) adj₃ eL.inv = eR.hom :=
      congrArg Iso.inv hconj
    rw [heR_eq] at hc
    simpa only [Adjunction.comp_counit_app, Functor.comp_obj, Category.assoc] using hc.symm
  change (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map _ =
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map _
  congr 1
  ext m
  simp only [HomologicalComplex.comp_f, Category.assoc]
  change eL.inv.app (R₁.obj (R₂.obj (C'.X m))) ≫ 𝟙 _ ≫
      L₂.map (adj₁.counit.app (R₂.obj (C'.X m))) ≫ adj₂.counit.app (C'.X m) =
    L₃.map (eR.hom.app (C'.X m)) ≫ adj₃.counit.app (C'.X m)
  rw [Category.id_comp]
  exact hdeg m

end AbstractDerived

end SimplyBranched.Conductors.Kisin
