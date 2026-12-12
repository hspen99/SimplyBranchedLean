/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.GeometricPointStalkCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BoundaryStalkFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.DerivedBaseChangeHorizontalMate
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage

/-!
# Automorphism Equivariance of the Proper Base Change Stalk Isomorphism

Let `f : X ⟶ Y` be a proper morphism of schemes, `y : Spec Ω ⟶ Y` a geometric point (`Ω`
separably closed), and `a : Spec Ω ≅ Spec Ω` an automorphism over `Y` (`a.hom ≫ y = y`), inducing
the fibre automorphism `ã : pullback f y ≅ pullback f y`.

We prove that the Stacks 0DDF stalk isomorphism
`etaleAbelianSheafFiberRightDerivedDirectImageIsoOfIsProper` (composed with the constant-sheaf
inverse-image isomorphism along `pullback.fst f y`) intertwines the stalk automorphism
`(pointSmallEtaleHom y y a.hom ha)` with `etaleConstantCohomologyPullback ã.hom R (n + 1)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

/-! ## Section 1: Universe-Lifted Point Morphisms and Fibre Automorphisms -/

section BasicDefs

/-- Universe lift of `AlgebraicGeometry.pointSmallEtaleHom` to `Point.{u + 1}`. -/
def pointSmallEtaleHomUlift {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s s' : Spec (.of Ω) ⟶ S) (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (ha : a ≫ s' = s) :
    (Scheme.pointSmallEtale s).ulift.{u + 1} ⟶ (Scheme.pointSmallEtale s').ulift.{u + 1} :=
  ⟨Functor.whiskerRight (pointSmallEtaleHom s s' a ha).hom uliftFunctor.{u + 1}⟩

/-- Action of `pointSmallEtaleHomUlift` on germs. -/
theorem toPresheafFiber_pointSmallEtaleHomUlift {S : Scheme.{u}} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] {A : Type*} [Category* A] [HasColimitsOfSize.{u + 1, u + 1} A]
    (s s' : Spec (.of Ω) ⟶ S) (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (ha : a ≫ s' = s)
    (P : S.Etaleᵒᵖ ⥤ A) (X : S.Etale)
    (x : ((Scheme.pointSmallEtale s').ulift.{u + 1}).fiber.obj X) :
    ((Scheme.pointSmallEtale s').ulift.{u + 1}).toPresheafFiber X x P ≫
        (pointSmallEtaleHomUlift s s' a ha).presheafFiber.app P =
      ((Scheme.pointSmallEtale s).ulift.{u + 1}).toPresheafFiber X
        (ULift.up ((Over.homMk a ha : Over.mk s ⟶ Over.mk s') ≫ x.down)) P := by
  exact GrothendieckTopology.Point.Hom.toPresheafFiber_presheafFiber_app
    (pointSmallEtaleHomUlift s s' a ha) P X x

/-- Fibre automorphism `pullback f y ≅ pullback f y` induced by an automorphism `a : Spec Ω ≅ Spec Ω`
satisfying `a.hom ≫ y = y`. -/
def fibreAutoOfBaseAuto {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    (y : Spec (.of Ω) ⟶ Y) (a : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ y = y) :
    pullback f y ≅ pullback f y :=
  have ha_inv : a.inv ≫ y = y := by
    calc a.inv ≫ y = a.inv ≫ (a.hom ≫ y) := by rw [ha]
      _ = y := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  { hom := pullback.map f y f y (𝟙 X) a.hom (𝟙 Y) (by simp) (by simp [ha])
    inv := pullback.map f y f y (𝟙 X) a.inv (𝟙 Y) (by simp) (by simp [ha_inv])
    hom_inv_id := by
      rw [pullback.map_comp]
      apply pullback.hom_ext <;> simp
    inv_hom_id := by
      rw [pullback.map_comp]
      apply pullback.hom_ext <;> simp }

@[reassoc (attr := simp)]
lemma fibreAutoOfBaseAuto_hom_fst {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    (y : Spec (.of Ω) ⟶ Y) (a : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ y = y) :
    (fibreAutoOfBaseAuto f y a ha).hom ≫ pullback.fst f y = pullback.fst f y := by
  simp [fibreAutoOfBaseAuto]

@[reassoc (attr := simp)]
lemma fibreAutoOfBaseAuto_hom_snd {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    (y : Spec (.of Ω) ⟶ Y) (a : Spec (.of Ω) ≅ Spec (.of Ω)) (ha : a.hom ≫ y = y) :
    (fibreAutoOfBaseAuto f y a ha).hom ≫ pullback.snd f y = pullback.snd f y ≫ a.hom := by
  simp [fibreAutoOfBaseAuto]

/-- The abelian constant sheaf on `X.smallEtaleTopology` with values in `ULift.{u + 1} R`. -/
abbrev etaleConstAbSheaf (X : Scheme.{u}) (R : Type) [CommRing R] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} R))

end BasicDefs

/-! ## Section 2: Stalk Action Compatibility with Inverse Image (Lemma 1) -/

section StalkInverseImage

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- Germ formula for Mathlib's `Point.sheafFiberComapIso`. -/
private lemma toPresheafFiber_sheafFiberComapIso_hom
    {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (Φ : GrothendieckTopology.Point.{u + 1} K) (F : C ⥤ D) [CategoryTheory.RepresentablyFlat F]
    (hF : CoverPreserving J K F) [InitiallySmall.{u + 1} (F ⋙ Φ.fiber).Elements]
    [Functor.IsContinuous F J K]
    [(F.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K).IsRightAdjoint]
    (P : Sheaf J AddCommGrpCat.{u + 1}) (X : C) (x : Φ.fiber.obj (F.obj X)) :
    (Φ.comap F hF).toPresheafFiber X x P.obj ≫
        (Φ.sheafFiberComapIso F hF AddCommGrpCat.{u + 1}).hom.app P =
      ((F.sheafAdjunctionContinuous AddCommGrpCat.{u + 1} J K).unit.app P).hom.app (op X) ≫
        Φ.toPresheafFiber (F.obj X) x ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P).obj := by
  let adj₁ := (F.sheafAdjunctionContinuous AddCommGrpCat.{u + 1} J K).comp
    (Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u + 1}))
  let adj₂ := (Φ.comap F hF).skyscraperSheafAdjunction (A := AddCommGrpCat.{u + 1})
  let e : (Φ.comap F hF).sheafFiber (A := AddCommGrpCat.{u + 1}) ≅
      F.sheafPullback AddCommGrpCat.{u + 1} J K ⋙ Φ.sheafFiber :=
    Φ.sheafFiberComapIso F hF AddCommGrpCat.{u + 1}
  have hconj : conjugateEquiv adj₁ adj₂ e.hom =
      (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous F hF AddCommGrpCat.{u + 1}).hom := by
    change conjugateEquiv adj₁ adj₂
      ((conjugateIsoEquiv adj₁ adj₂).symm
        (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous F hF AddCommGrpCat.{u + 1})).hom = _
    exact Equiv.apply_symm_apply (conjugateEquiv adj₁ adj₂) _
  have hunit := unit_conjugateEquiv adj₁ adj₂ e.hom P
  rw [hconj] at hunit
  have happ := congrArg (fun φ : P ⟶ (Φ.comap F hF).skyscraperSheafFunctor.obj _ =>
    φ.hom.app (op X) ≫ Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x) hunit
  have hL : (adj₂.unit.app P ≫
      (Φ.comap F hF).skyscraperSheafFunctor.map (e.hom.app P)).hom.app (op X) ≫
      Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x =
      (Φ.comap F hF).toPresheafFiber X x P.obj ≫ e.hom.app P := by
    have h_eq : adj₂.unit.app P ≫ (Φ.comap F hF).skyscraperSheafFunctor.map (e.hom.app P) =
        adj₂.homEquiv P _ (e.hom.app P) := (adj₂.homEquiv_unit P _ (e.hom.app P)).symm
    have h_hom : (adj₂.homEquiv P ((F.sheafPullback AddCommGrpCat.{u + 1} J K ⋙ Φ.sheafFiber).obj P)
          (e.hom.app P)).hom = (Φ.comap F hF).skyscraperPresheafHomEquiv (e.hom.app P) := by
      simp only [adj₂, GrothendieckTopology.Point.skyscraperSheafAdjunction,
        Adjunction.mkOfHomEquiv_homEquiv]
      exact (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{u + 1}).map_preimage
        (X := P) (Y := (Φ.comap F hF).skyscraperSheaf _)
        ((Φ.comap F hF).skyscraperPresheafHomEquiv (e.hom.app P))
    have h1 : (adj₂.homEquiv P ((F.sheafPullback AddCommGrpCat.{u + 1} J K ⋙ Φ.sheafFiber).obj P)
          (e.hom.app P)).hom.app (op X) ≫
        Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x =
        (Φ.comap F hF).toPresheafFiber X x P.obj ≫ e.hom.app P := by
      rw [h_hom]
      exact (Φ.comap F hF).skyscraperPresheafHomEquiv_app_π (e.hom.app P) X x
    exact (congrArg (fun ψ : P ⟶ (Φ.comap F hF).skyscraperSheafFunctor.obj _ =>
        ψ.hom.app (op X) ≫ Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x)
      h_eq).trans h1
  have hR : (adj₁.unit.app P ≫
      (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous F hF AddCommGrpCat.{u + 1}).hom.app
        (Φ.sheafFiber.obj ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P))).hom.app (op X) ≫
      Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x =
      ((F.sheafAdjunctionContinuous AddCommGrpCat.{u + 1} J K).unit.app P).hom.app (op X) ≫
        Φ.toPresheafFiber (F.obj X) x ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P).obj := by
    have h2 : (Φ.skyscraperPresheafHomEquiv
          (𝟙 (Φ.sheafFiber.obj ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P)))).app
          (op (F.obj X)) ≫
        Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x =
        Φ.toPresheafFiber (F.obj X) x ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P).obj :=
      (Φ.skyscraperPresheafHomEquiv_app_π
        (𝟙 (Φ.sheafFiber.obj ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P))) (F.obj X) x).trans
        (Category.comp_id _)
    have h3 : (Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u + 1})).unit.app
          ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P) =
        (Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u + 1})).homEquiv _ _
          (𝟙 (Φ.sheafFiber.obj ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P))) := by
      rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    have h4 : (adj₁.unit.app P ≫
        (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous F hF AddCommGrpCat.{u + 1}).hom.app
          (Φ.sheafFiber.obj ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P))).hom.app (op X) =
        ((F.sheafAdjunctionContinuous AddCommGrpCat.{u + 1} J K).unit.app P).hom.app (op X) ≫
        ((Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u + 1})).unit.app
          ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P)).hom.app (op (F.obj X)) := by
      simp only [adj₁, Adjunction.comp_unit_app,
        GrothendieckTopology.Point.skyscraperSheafFunctorCompSheafPushforwardContinuous,
        Iso.refl_hom, NatTrans.id_app]
      rfl
    have h5 : ((Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u + 1})).unit.app
          ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P)).hom.app (op (F.obj X)) ≫
        Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x =
        Φ.toPresheafFiber (F.obj X) x ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P).obj := by
      have h_hom2 : ((Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u + 1})).homEquiv _ _
            (𝟙 (Φ.sheafFiber.obj ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P)))).hom =
          Φ.skyscraperPresheafHomEquiv
            (𝟙 (Φ.sheafFiber.obj ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P))) := by
        simp only [GrothendieckTopology.Point.skyscraperSheafAdjunction,
          Adjunction.mkOfHomEquiv_homEquiv]
        exact (fullyFaithfulSheafToPresheaf K AddCommGrpCat.{u + 1}).map_preimage
          (X := (F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P)
          (Y := Φ.skyscraperSheaf _)
          (Φ.skyscraperPresheafHomEquiv
            (𝟙 (Φ.sheafFiber.obj ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P))))
      have h2' : ((Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{u + 1})).homEquiv _ _
            (𝟙 (Φ.sheafFiber.obj ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P)))).hom.app
            (op (F.obj X)) ≫
          Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x =
          Φ.toPresheafFiber (F.obj X) x ((F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P).obj := by
        rw [h_hom2]
        exact h2
      exact (congrArg (fun ψ : (F.sheafPullback AddCommGrpCat.{u + 1} J K).obj P ⟶
          Φ.skyscraperSheafFunctor.obj _ =>
          ψ.hom.app (op (F.obj X)) ≫
            Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x) h3).trans h2'
    exact (congrArg (· ≫ Pi.π (fun _ => Φ.sheafFiber.obj ((F.sheafPullback _ J K).obj P)) x) h4).trans
      ((Category.assoc _ _ _).trans (congrArg
        (((F.sheafAdjunctionContinuous AddCommGrpCat.{u + 1} J K).unit.app P).hom.app (op X) ≫ ·) h5))
  exact hL.symm.trans (happ.symm.trans hR)

/-- Germ formula for `(etaleAbelianInverseImageSheafFiberIso f s).inv`. -/
private lemma toPresheafFiber_etaleAbelianInverseImageSheafFiberIso_inv
    {Z X : Scheme.{u}} (f : Z ⟶ X) (s : Spec (.of Ω) ⟶ Z)
    (P : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (U : X.Etale) (x : ((Scheme.pointSmallEtale (s ≫ f)).ulift.{u + 1}).fiber.obj U) :
    ((Scheme.pointSmallEtale (s ≫ f)).ulift.{u + 1}).toPresheafFiber U x P.obj ≫
        (etaleAbelianInverseImageSheafFiberIso.{u, 0} f s).inv.app P =
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} f).unit.app P).hom.app (op U) ≫
        ((Scheme.pointSmallEtale s).ulift.{u + 1}).toPresheafFiber
          ((smallEtaleBaseChange f).obj U)
          (ULift.up ((pointSmallEtaleBaseChangeFiberIso f s).hom.app U x.down))
          ((etaleAbelianInverseImage.{u, 0} f).obj P).obj := by
  let G := smallEtaleBaseChange f
  let Φ := (Scheme.pointSmallEtale s).ulift.{u + 1}
  have hG : CoverPreserving X.smallEtaleTopology Z.smallEtaleTopology G :=
    CoverPreserving.of_isContinuous _ _ _
  let _ : InitiallySmall.{u + 1} (G ⋙ Φ.fiber).Elements :=
    initiallySmall_of_essentiallySmall _
  let e : ((Scheme.pointSmallEtale (s ≫ f)).ulift.{u + 1}).fiber ≅ (Φ.comap G hG).fiber :=
    Functor.isoWhiskerRight (pointSmallEtaleBaseChangeFiberIso f s) uliftFunctor.{u + 1, u} ≪≫
      Functor.associator _ _ _
  have hdef : (etaleAbelianInverseImageSheafFiberIso.{u, 0} f s).inv.app P =
      (GrothendieckTopology.Point.sheafFiberIso (GrothendieckTopology.Point.isoOfFiberIso e)
        AddCommGrpCat.{u + 1}).hom.app P ≫
      (Φ.sheafFiberComapIso G hG AddCommGrpCat.{u + 1}).hom.app P ≫
      Φ.sheafFiber.map
        ((Functor.sheafPullbackConstruction.sheafPullbackIso G AddCommGrpCat.{u + 1}
          X.smallEtaleTopology Z.smallEtaleTopology).hom.app P) := rfl
  let y' : Φ.fiber.obj (G.obj U) :=
    ULift.up ((pointSmallEtaleBaseChangeFiberIso f s).hom.app U x.down)
  have h1 : ((Scheme.pointSmallEtale (s ≫ f)).ulift.{u + 1}).toPresheafFiber U x P.obj ≫
      (GrothendieckTopology.Point.sheafFiberIso (GrothendieckTopology.Point.isoOfFiberIso e)
        AddCommGrpCat.{u + 1}).hom.app P =
      (Φ.comap G hG).toPresheafFiber U y' P.obj := by
    exact GrothendieckTopology.Point.Hom.toPresheafFiber_presheafFiber_app
      (GrothendieckTopology.Point.isoOfFiberIso e).hom P.obj U x
  have hstep12 : ((Scheme.pointSmallEtale (s ≫ f)).ulift.{u + 1}).toPresheafFiber U x P.obj ≫
      (etaleAbelianInverseImageSheafFiberIso.{u, 0} f s).inv.app P =
      ((G.sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
        X.smallEtaleTopology Z.smallEtaleTopology).unit.app P).hom.app (op U) ≫
      Φ.toPresheafFiber (G.obj U) y'
        ((G.sheafPullback AddCommGrpCat.{u + 1} X.smallEtaleTopology Z.smallEtaleTopology).obj P).obj ≫
      Φ.sheafFiber.map
        ((Functor.sheafPullbackConstruction.sheafPullbackIso G AddCommGrpCat.{u + 1}
          X.smallEtaleTopology Z.smallEtaleTopology).hom.app P) := by
    rw [hdef]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [h1]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (toPresheafFiber_sheafFiberComapIso_hom Φ G hG P U y')).trans
      (Category.assoc _ _ _)
  have hnat : Φ.toPresheafFiber (G.obj U) y'
        ((G.sheafPullback AddCommGrpCat.{u + 1} X.smallEtaleTopology Z.smallEtaleTopology).obj P).obj ≫
      Φ.sheafFiber.map
        ((Functor.sheafPullbackConstruction.sheafPullbackIso G AddCommGrpCat.{u + 1}
          X.smallEtaleTopology Z.smallEtaleTopology).hom.app P) =
      ((Functor.sheafPullbackConstruction.sheafPullbackIso G AddCommGrpCat.{u + 1}
          X.smallEtaleTopology Z.smallEtaleTopology).hom.app P).hom.app (op (G.obj U)) ≫
      Φ.toPresheafFiber (G.obj U) y' ((etaleAbelianInverseImage.{u, 0} f).obj P).obj :=
    Φ.toPresheafFiber_naturality
      ((Functor.sheafPullbackConstruction.sheafPullbackIso G AddCommGrpCat.{u + 1}
        X.smallEtaleTopology Z.smallEtaleTopology).hom.app P).hom (G.obj U) y'
  refine hstep12.trans ((congrArg (_ ≫ ·) hnat).trans ((Category.assoc _ _ _).symm.trans ?_))
  congr 1
  -- The unit of `etaleAbelianInverseImageDirectImageAdj f` is the unit of `sheafAdjunctionContinuous`
  -- postcomposed with `sheafPullbackIso`.
  have hunit : (G.sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
        X.smallEtaleTopology Z.smallEtaleTopology).unit.app P ≫
      (etaleAbelianDirectImage.{u, 0} f).map
        ((Functor.sheafPullbackConstruction.sheafPullbackIso G AddCommGrpCat.{u + 1}
          X.smallEtaleTopology Z.smallEtaleTopology).hom.app P) =
      (etaleAbelianInverseImageDirectImageAdj.{u, 0} f).unit.app P := by
    exact Adjunction.unit_leftAdjointUniq_hom_app
      (G.sheafAdjunctionContinuous AddCommGrpCat.{u + 1} X.smallEtaleTopology Z.smallEtaleTopology)
      (etaleAbelianInverseImageDirectImageAdj.{u, 0} f) P
  exact congrArg (fun φ : P ⟶ (etaleAbelianDirectImage.{u, 0} f).obj
      ((etaleAbelianInverseImage.{u, 0} f).obj P) => φ.hom.app (op U)) hunit

/-- Canonical endomorphism `S_id ⟶ a⁻¹ ⋙ S_id` induced by `a : Spec Ω ⟶ Spec Ω` through global
sections over the separably closed point `Spec Ω`. -/
def canA (a : Spec (.of Ω) ⟶ Spec (.of Ω)) :
    ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
        (A := AddCommGrpCat.{u + 1}) ⟶
      etaleAbelianInverseImage.{u, 0} a ⋙
        ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber
          (A := AddCommGrpCat.{u + 1}) :=
  (sheafFiberUliftIdIsoGamma.{u, 0} Ω).hom ≫
    Functor.whiskerRight (etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit
      (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}) ≫
    Functor.whiskerLeft (etaleAbelianInverseImage.{u, 0} a)
      (etaleAbelianDirectImageCompΓIso.{u, 0} a).hom ≫
    Functor.whiskerLeft (etaleAbelianInverseImage.{u, 0} a)
      (sheafFiberUliftIdIsoGamma.{u, 0} Ω).inv

/-- Compatibility of `Sheaf.ΓNatIsoSheafSections` with restriction between two terminal objects. -/
private lemma gammaNatIsoSheafSections_hom_app_map
    {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {A : Type*} [Category* A] [HasWeakSheafify J A] [HasTerminal C]
    {T T' : C} (hT : IsTerminal T) (hT' : IsTerminal T') (f : T' ⟶ T) (F : Sheaf J A) :
    (Sheaf.ΓNatIsoSheafSections J A hT).hom.app F ≫ F.obj.map f.op =
      (Sheaf.ΓNatIsoSheafSections J A hT').hom.app F := by
  have heval : ∀ {U : C} (hU : IsTerminal U),
      (Sheaf.ΓNatIsoSheafSections J A hU).hom.app F =
        ((sheafificationAdjunction J A).homEquiv _ F
          ((constantSheafΓAdj J A).counit.app F)).app (op U) := by
    intro U hU
    let adj1 := constantSheafΓAdj J A
    let adj2 := constantSheafAdj J A hU
    have htr : adj1.homEquiv ((Sheaf.Γ J A).obj F) F (adj1.counit.app F) ≫
        (adj1.rightAdjointUniq adj2).hom.app F =
        adj2.homEquiv ((Sheaf.Γ J A).obj F) F (adj1.counit.app F) := by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
        (adj1.rightAdjointUniq adj2).hom.naturality, ← Category.assoc,
        Adjunction.unit_rightAdjointUniq_hom_app]
    rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components, Category.id_comp] at htr
    rw [show (Sheaf.ΓNatIsoSheafSections J A hU).hom.app F =
      (adj1.rightAdjointUniq adj2).hom.app F from rfl, htr]
    change ((constantPresheafAdj A hU).comp (sheafificationAdjunction J A)).homEquiv _ F _ = _
    rw [Adjunction.comp_homEquiv]
    change (constantPresheafAdj A hU).homEquiv _ _ _ = _
    rw [Adjunction.homEquiv_unit]
    exact Category.id_comp _
  rw [heval hT, heval hT']
  have hnat := ((sheafificationAdjunction J A).homEquiv _ F
    ((constantSheafΓAdj J A).counit.app F)).naturality f.op
  change _ ≫ ((sheafToPresheaf J A).obj F).map f.op = _
  rw [← hnat]
  exact Category.id_comp
    (((sheafificationAdjunction J A).homEquiv _ F
      ((constantSheafΓAdj J A).counit.app F)).app (op T'))

/-- Germ evaluation of the point morphism `pointSmallEtaleHomUlift a 𝟙 a` composed with
`(etaleAbelianInverseImageSheafFiberIso a 𝟙).inv` at any étale neighborhood `(V, v)`. -/
private lemma toPresheafFiber_pointHom_id
    (a : Spec (.of Ω) ⟶ Spec (.of Ω))
    (G : Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (V : (Spec (.of Ω)).Etale)
    (v : ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).fiber.obj V)
    (hv_w : (a ≫ v.down.left) ≫ ((Scheme.Etale.forget _).obj V).hom =
      ((Over.map a).obj (Over.mk (𝟙 (Spec (.of Ω))))).hom) :
    ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).toPresheafFiber V v G.obj ≫
      (pointSmallEtaleHomUlift a (𝟙 (Spec (.of Ω))) a (Category.comp_id a)).sheafFiber.app G ≫
      (eqToIso (congrArg (fun z : Spec (.of Ω) ⟶ Spec (.of Ω) =>
        ((Scheme.pointSmallEtale z).ulift.{u + 1}).sheafFiber
          (A := AddCommGrpCat.{u + 1})) (Category.id_comp a).symm)).hom.app G ≫
      (etaleAbelianInverseImageSheafFiberIso.{u, 0} a (𝟙 (Spec (.of Ω)))).inv.app G =
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G).hom.app (op V) ≫
      ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).toPresheafFiber
        ((smallEtaleBaseChange a).obj V)
        (ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
          ((Scheme.Etale.forget _).obj V)
          (Over.homMk (a ≫ v.down.left) hv_w)))
        ((etaleAbelianInverseImage.{u, 0} a).obj G).obj := by
  have hpt := toPresheafFiber_pointSmallEtaleHomUlift a (𝟙 (Spec (.of Ω))) a
    (Category.comp_id a) G.obj V v
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hpt).trans ?_)
  have htr : ∀ (z : Spec (.of Ω) ⟶ Spec (.of Ω)) (hz : z = a)
      (w : ((Scheme.pointSmallEtale z).ulift.{u + 1}).fiber.obj V),
      ((Scheme.pointSmallEtale a).ulift.{u + 1}).toPresheafFiber V
          (hz ▸ w : ((Scheme.pointSmallEtale a).ulift.{u + 1}).fiber.obj V) G.obj ≫
        (eqToIso (congrArg (fun p : Spec (.of Ω) ⟶ Spec (.of Ω) =>
          ((Scheme.pointSmallEtale p).ulift.{u + 1}).sheafFiber
            (A := AddCommGrpCat.{u + 1})) hz.symm)).hom.app G =
        ((Scheme.pointSmallEtale z).ulift.{u + 1}).toPresheafFiber V w G.obj := by
    rintro _ rfl w
    exact Category.comp_id _
  let w' : ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ a)).ulift.{u + 1}).fiber.obj V :=
    ULift.up (Over.homMk (a ≫ v.down.left) (by
      dsimp only [Over.mk_hom]
      rw [Category.assoc, Over.w v.down]
      dsimp only [unop_op, Over.mk_hom]
      rw [Category.comp_id]
      exact (Category.id_comp a).symm))
  have hw_eq : (Category.id_comp a ▸ w' : ((Scheme.pointSmallEtale a).ulift.{u + 1}).fiber.obj V) =
      ULift.up ((Over.homMk a (Category.comp_id a) : Over.mk a ⟶ Over.mk (𝟙 (Spec (.of Ω)))) ≫ v.down) := by
    apply ULift.ext
    change (Category.id_comp a ▸ w' :
      ((Scheme.pointSmallEtale a).ulift.{u + 1}).fiber.obj V).down = _
    apply CommaMorphism.ext
    · have : ∀ (z : Spec (.of Ω) ⟶ Spec (.of Ω)) (hz : z = a)
          (u : Over.mk z ⟶ (Scheme.Etale.forget _).obj V),
          ((hz ▸ (ULift.up u : ((Scheme.pointSmallEtale z).ulift.{u + 1}).fiber.obj V) :
            ((Scheme.pointSmallEtale a).ulift.{u + 1}).fiber.obj V).down).left = u.left := by
        rintro _ rfl u; rfl
      exact this (𝟙 (Spec (.of Ω)) ≫ a) (Category.id_comp a) w'.down
    · exact Subsingleton.elim _ _
  have hstep_tr : ((Scheme.pointSmallEtale a).ulift.{u + 1}).toPresheafFiber V
        (ULift.up ((Over.homMk a (Category.comp_id a) : Over.mk a ⟶ Over.mk (𝟙 (Spec (.of Ω)))) ≫
          v.down)) G.obj ≫
      (eqToIso (congrArg (fun z : Spec (.of Ω) ⟶ Spec (.of Ω) =>
        ((Scheme.pointSmallEtale z).ulift.{u + 1}).sheafFiber
          (A := AddCommGrpCat.{u + 1})) (Category.id_comp a).symm)).hom.app G =
      ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ a)).ulift.{u + 1}).toPresheafFiber V w' G.obj :=
    (congrArg (fun x =>
        ((Scheme.pointSmallEtale a).ulift.{u + 1}).toPresheafFiber V x G.obj ≫ _) hw_eq.symm).trans
      (htr (𝟙 (Spec (.of Ω)) ≫ a) (Category.id_comp a) w')
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) hstep_tr).trans
    (toPresheafFiber_etaleAbelianInverseImageSheafFiberIso_inv a (𝟙 (Spec (.of Ω))) G V w')

/-- `canA a` agrees with the point morphism `pointSmallEtaleHomUlift a 𝟙 a` followed by
`(etaleAbelianInverseImageSheafFiberIso a 𝟙).inv`. -/
private lemma canA_eq_pointHom (a : Spec (.of Ω) ⟶ Spec (.of Ω))
    (G : Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (canA a).app G =
      (pointSmallEtaleHomUlift a (𝟙 (Spec (.of Ω))) a (Category.comp_id a)).sheafFiber.app G ≫
        (eqToIso (congrArg (fun z : Spec (.of Ω) ⟶ Spec (.of Ω) =>
          ((Scheme.pointSmallEtale z).ulift.{u + 1}).sheafFiber
            (A := AddCommGrpCat.{u + 1})) (Category.id_comp a).symm)).hom.app G ≫
        (etaleAbelianInverseImageSheafFiberIso.{u, 0} a (𝟙 (Spec (.of Ω)))).inv.app G := by
  let Φ_id := (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}
  let TΩ : (Spec (.of Ω)).Etale := Scheme.Etale.mk (𝟙 (Spec (.of Ω)))
  have hTΩ : IsTerminal TΩ := isTerminalEtaleMkId (Spec (.of Ω))
  let x₀ : Φ_id.fiber.obj TΩ := pointSmallEtaleUliftIdElement.{u, 0} Ω
  -- Precompose with `((sheafFiberUliftIdIsoGamma Ω).app G).inv`, which is an isomorphism!
  apply (cancel_epi ((sheafFiberUliftIdIsoGamma.{u, 0} Ω).app G).inv).mp
  change (sheafFiberUliftIdIsoGamma.{u, 0} Ω).inv.app G ≫ (canA a).app G =
    (sheafFiberUliftIdIsoGamma.{u, 0} Ω).inv.app G ≫ _
  have hLHS : (sheafFiberUliftIdIsoGamma.{u, 0} Ω).inv.app G ≫ (canA a).app G =
      (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}).map
        ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G) ≫
      (etaleAbelianDirectImageCompΓIso.{u, 0} a).hom.app
        ((etaleAbelianInverseImage.{u, 0} a).obj G) ≫
      (sheafFiberUliftIdIsoGamma.{u, 0} Ω).inv.app ((etaleAbelianInverseImage.{u, 0} a).obj G) := by
    simp only [canA, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Iso.inv_hom_id_app_assoc]
  rw [hLHS]
  -- Evaluate both sides via `Sheaf.ΓNatIsoSheafSections` at `TΩ`.
  have hγinv : ∀ H : Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1},
      (sheafFiberUliftIdIsoGamma.{u, 0} Ω).inv.app H =
        (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
          hTΩ).hom.app H ≫ Φ_id.toPresheafFiber TΩ x₀ H.obj := fun H => by
    simp only [sheafFiberUliftIdIsoGamma, presheafFiberUliftIdIsoSections]
    rfl
  rw [hγinv G, hγinv ((etaleAbelianInverseImage.{u, 0} a).obj G)]
  have hΓ_nat := (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
    hTΩ).hom.naturality ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G)
  have hΓ_comp : ∀ H : Sheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1},
      (etaleAbelianDirectImageCompΓIso.{u, 0} a).hom.app H ≫
        (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
          hTΩ).hom.app H =
      (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
        hTΩ).hom.app ((etaleAbelianDirectImage.{u, 0} a).obj H) ≫
        H.obj.map ((isTerminalSmallEtaleBaseChangeObj a hTΩ).from TΩ).op := fun H => by
    let hT0 := terminalIsTerminal (C := (Spec (.of Ω)).Etale)
    have hu1 : (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
        hT0).hom.app ((etaleAbelianDirectImage.{u, 0} a).obj H) =
      (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
        hTΩ).hom.app ((etaleAbelianDirectImage.{u, 0} a).obj H) ≫
        H.obj.map ((smallEtaleBaseChange a).map (hTΩ.from (⊤_ (Spec (.of Ω)).Etale))).op :=
      (gammaNatIsoSheafSections_hom_app_map (Spec (.of Ω)).smallEtaleTopology hTΩ hT0
        (hTΩ.from _) ((etaleAbelianDirectImage.{u, 0} a).obj H)).symm
    have hu2 : (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
        (isTerminalSmallEtaleBaseChangeObj a hT0)).inv.app H ≫
      (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
        hTΩ).hom.app H =
      H.obj.map ((isTerminalSmallEtaleBaseChangeObj a hT0).from TΩ).op := by
      apply (cancel_epi ((Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology
        AddCommGrpCat.{u + 1} (isTerminalSmallEtaleBaseChangeObj a hT0)).app H).hom).mp
      change (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
          (isTerminalSmallEtaleBaseChangeObj a hT0)).hom.app H ≫ _ = _
      rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
      exact (gammaNatIsoSheafSections_hom_app_map (Spec (.of Ω)).smallEtaleTopology
        (isTerminalSmallEtaleBaseChangeObj a hT0) hTΩ
        ((isTerminalSmallEtaleBaseChangeObj a hT0).from TΩ) H).symm
    have hdef : (etaleAbelianDirectImageCompΓIso.{u, 0} a).hom.app H =
        (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
          hT0).hom.app ((etaleAbelianDirectImage.{u, 0} a).obj H) ≫
        (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
          (isTerminalSmallEtaleBaseChangeObj a hT0)).inv.app H := rfl
    rw [hdef]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) hu2).trans ?_
    refine (congrArg (· ≫ _) hu1).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    congr 1
    exact (H.obj.map_comp _ _).symm.trans
      (congrArg H.obj.map (op_comp.symm.trans
        (congrArg Quiver.Hom.op ((isTerminalSmallEtaleBaseChangeObj a hTΩ).hom_ext _ _))))
  have hΓ_comp_a := hΓ_comp ((etaleAbelianInverseImage.{u, 0} a).obj G)
  have hΓ_nat' : (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}).map
        ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G) ≫
      (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
        hTΩ).hom.app ((etaleAbelianDirectImage.{u, 0} a).obj ((etaleAbelianInverseImage.{u, 0} a).obj G)) =
      (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
        hTΩ).hom.app G ≫
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G).hom.app (op TΩ) := hΓ_nat
  have hLHS2 : (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}).map
        ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G) ≫
      (etaleAbelianDirectImageCompΓIso.{u, 0} a).hom.app
        ((etaleAbelianInverseImage.{u, 0} a).obj G) ≫
      (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
        hTΩ).hom.app ((etaleAbelianInverseImage.{u, 0} a).obj G) ≫
      Φ_id.toPresheafFiber TΩ x₀ ((etaleAbelianInverseImage.{u, 0} a).obj G).obj =
    (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
        hTΩ).hom.app G ≫
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G).hom.app (op TΩ) ≫
      ((etaleAbelianInverseImage.{u, 0} a).obj G).obj.map
        ((isTerminalSmallEtaleBaseChangeObj a hTΩ).from TΩ).op ≫
      Φ_id.toPresheafFiber TΩ x₀ ((etaleAbelianInverseImage.{u, 0} a).obj G).obj := by
    calc (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}).map
            ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G) ≫
          (etaleAbelianDirectImageCompΓIso.{u, 0} a).hom.app
            ((etaleAbelianInverseImage.{u, 0} a).obj G) ≫
          (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
            hTΩ).hom.app ((etaleAbelianInverseImage.{u, 0} a).obj G) ≫
          Φ_id.toPresheafFiber TΩ x₀ ((etaleAbelianInverseImage.{u, 0} a).obj G).obj
        = (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}).map
            ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G) ≫
          ((Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
            hTΩ).hom.app ((etaleAbelianDirectImage.{u, 0} a).obj ((etaleAbelianInverseImage.{u, 0} a).obj G)) ≫
          ((etaleAbelianInverseImage.{u, 0} a).obj G).obj.map
            ((isTerminalSmallEtaleBaseChangeObj a hTΩ).from TΩ).op) ≫
          Φ_id.toPresheafFiber TΩ x₀ ((etaleAbelianInverseImage.{u, 0} a).obj G).obj :=
            congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hΓ_comp_a))
      _ = ((Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}).map
            ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G) ≫
          (Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
            hTΩ).hom.app ((etaleAbelianDirectImage.{u, 0} a).obj ((etaleAbelianInverseImage.{u, 0} a).obj G))) ≫
          ((etaleAbelianInverseImage.{u, 0} a).obj G).obj.map
            ((isTerminalSmallEtaleBaseChangeObj a hTΩ).from TΩ).op ≫
          Φ_id.toPresheafFiber TΩ x₀ ((etaleAbelianInverseImage.{u, 0} a).obj G).obj := by
            refine (Category.assoc _ _ _).symm.trans ?_
            refine (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ?_
            exact Category.assoc _ _ _
      _ = ((Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}
            hTΩ).hom.app G ≫
          ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app G).hom.app (op TΩ)) ≫
          ((etaleAbelianInverseImage.{u, 0} a).obj G).obj.map
            ((isTerminalSmallEtaleBaseChangeObj a hTΩ).from TΩ).op ≫
          Φ_id.toPresheafFiber TΩ x₀ ((etaleAbelianInverseImage.{u, 0} a).obj G).obj :=
            congrArg (· ≫ _) hΓ_nat'
      _ = _ := Category.assoc _ _ _
  refine hLHS2.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  -- Now compare the two germs of `(a⁻¹ G)` starting from `G.obj.obj (op TΩ)`.
  congr 1
  have hx₀_w : (a ≫ x₀.down.left) ≫ ((Scheme.Etale.forget _).obj TΩ).hom =
      ((Over.map a).obj (Over.mk (𝟙 (Spec (.of Ω))))).hom := by
    dsimp only [Over.map_obj_hom, Over.mk_hom]
    rw [Category.assoc, Over.w x₀.down]
    dsimp only [unop_op, Over.mk_hom]
    rw [Category.comp_id]
    exact (Category.id_comp a).symm
  have hRHS_pt := toPresheafFiber_pointHom_id a G TΩ x₀ hx₀_w
  refine Eq.trans ?_ hRHS_pt.symm
  congr 1
  -- Finally, use `Φ_id.toPresheafFiber_w` along the unique map `TΩ ⟶ a^* TΩ`!
  let u : TΩ ⟶ (smallEtaleBaseChange a).obj TΩ := (isTerminalSmallEtaleBaseChangeObj a hTΩ).from TΩ
  have hu_fib : Φ_id.fiber.map u x₀ =
      ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
        ((Scheme.Etale.forget _).obj TΩ)
        (Over.homMk (a ≫ x₀.down.left) hx₀_w)) := by
    apply ULift.ext
    apply CommaMorphism.ext
    · apply pullback.hom_ext
      · have hlhs : (Φ_id.fiber.map u x₀).down.left ≫ pullback.fst TΩ.hom a = a := by
          have hu_snd : u.left ≫ pullback.snd (𝟙 (Spec (.of Ω))) a = 𝟙 (Spec (.of Ω)) :=
            MorphismProperty.Over.w u
          have h2 : pullback.fst (𝟙 (Spec (.of Ω))) a = pullback.snd (𝟙 (Spec (.of Ω))) a ≫ a := by
            have hc := pullback.condition (f := 𝟙 (Spec (.of Ω))) (g := a)
            rwa [Category.comp_id] at hc
          change (𝟙 (Spec (.of Ω)) ≫ u.left) ≫ pullback.fst (𝟙 (Spec (.of Ω))) a = a
          exact (congrArg (· ≫ pullback.fst (𝟙 (Spec (.of Ω))) a)
              (Category.id_comp (f := u.left))).trans
            ((congrArg (u.left ≫ ·) h2).trans
              ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) hu_snd).trans (Category.id_comp a))))
        have hrhs : (((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
              ((Scheme.Etale.forget _).obj TΩ)
              (Over.homMk (a ≫ x₀.down.left) hx₀_w)).left) ≫ pullback.fst TΩ.hom a = a := by
          have h_adj_fst : ∀ {S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₂) (X : Over S₁) (Y : Over S₂)
              (g : (Over.map f).obj X ⟶ Y),
              (((Over.mapPullbackAdj f).homEquiv X Y) g).left ≫ pullback.fst Y.hom f = g.left := by
            intro S₁ S₂ f X Y g
            simp [Over.mapPullbackAdj]
          exact (h_adj_fst a _ _ _).trans (Category.comp_id a)
        exact hlhs.trans hrhs.symm
      · exact (Over.w (Φ_id.fiber.map u x₀).down).trans (Over.w _).symm
    · exact Subsingleton.elim _ _
  exact (Φ_id.toPresheafFiber_w u x₀ ((etaleAbelianInverseImage.{u, 0} a).obj G).obj).trans
    (congrArg (fun x => Φ_id.toPresheafFiber ((smallEtaleBaseChange a).obj TΩ) x
      ((etaleAbelianInverseImage.{u, 0} a).obj G).obj) hu_fib)

/-- **Lemma 1 (Stalk action passes through `etaleAbelianSheafFiberIsoInverseImageSheafFiber`)**:
For `y : Spec Ω ⟶ Y` and `a : Spec Ω ⟶ Spec Ω` with `a ≫ y = y`, the stalk endomorphism
`(pointSmallEtaleHomUlift y y a ha).sheafFiber` corresponds under
`etaleAbelianSheafFiberIsoInverseImageSheafFiber y : S_y ≅ y⁻¹ ⋙ S_id` to `canA a` followed by
`(etaleAbelianInverseImageCompIso' a y y ha.symm).inv`. -/
theorem pointSmallEtaleHomUlift_inverseImage_comm {Y : Scheme.{u}}
    (y : Spec (.of Ω) ⟶ Y) (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (ha : a ≫ y = y)
    (H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (pointSmallEtaleHomUlift y y a ha).sheafFiber.app H ≫
        (etaleAbelianSheafFiberIsoInverseImageSheafFiber.{u, 0} y).hom.app H =
      (etaleAbelianSheafFiberIsoInverseImageSheafFiber.{u, 0} y).hom.app H ≫
        (canA a).app ((etaleAbelianInverseImage.{u, 0} y).obj H) ≫
        ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}).sheafFiber.map
          ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H) := by
  let Φ_y := (Scheme.pointSmallEtale y).ulift.{u + 1}
  let Φ_id := (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).ulift.{u + 1}
  let θ_y := etaleAbelianSheafFiberIsoInverseImageSheafFiber.{u, 0} y
  -- Check equality on every germ `Φ_y.toPresheafFiber V v H.obj`.
  apply Φ_y.presheafFiber_hom_ext
  intro V v
  have hθ_germ : ∀ (u : Φ_y.fiber.obj V),
      Φ_y.toPresheafFiber V u H.obj ≫ θ_y.hom.app H =
        ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
          Φ_id.toPresheafFiber ((smallEtaleBaseChange y).obj V)
            (ULift.up ((Over.mapPullbackAdj y).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
              ((Scheme.Etale.forget Y).obj V)
              (Over.homMk u.down.left (by simpa using Over.w u.down))))
            ((etaleAbelianInverseImage.{u, 0} y).obj H).obj := by
    intro u
    dsimp only [θ_y, etaleAbelianSheafFiberIsoInverseImageSheafFiber, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app]
    refine Eq.trans
      (Category.assoc (Φ_y.toPresheafFiber V u H.obj)
        ((eqToIso (congrArg (fun w : Spec (.of Ω) ⟶ Y =>
          ((Scheme.pointSmallEtale w).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1}))
            (Category.id_comp y).symm)).hom.app H)
        ((etaleAbelianInverseImageSheafFiberIso.{u, 0} y (𝟙 (Spec (.of Ω)))).inv.app H)).symm ?_
    have htr : ∀ (z : Spec (.of Ω) ⟶ Y) (hz : z = y)
        (u' : ((Scheme.pointSmallEtale z).ulift.{u + 1}).fiber.obj V),
        ((Scheme.pointSmallEtale y).ulift.{u + 1}).toPresheafFiber V
            (hz ▸ u' : ((Scheme.pointSmallEtale y).ulift.{u + 1}).fiber.obj V) H.obj ≫
          (eqToIso (congrArg (fun w : Spec (.of Ω) ⟶ Y =>
            ((Scheme.pointSmallEtale w).ulift.{u + 1}).sheafFiber
              (A := AddCommGrpCat.{u + 1})) hz.symm)).hom.app H =
          ((Scheme.pointSmallEtale z).ulift.{u + 1}).toPresheafFiber V u' H.obj := by
      rintro _ rfl u'
      exact Category.comp_id _
    let u' : ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ y)).ulift.{u + 1}).fiber.obj V :=
      ULift.up (Over.homMk u.down.left (by simpa using Over.w u.down))
    have hu_eq : (Category.id_comp y ▸ u' :
        ((Scheme.pointSmallEtale y).ulift.{u + 1}).fiber.obj V) = u := by
      apply ULift.ext
      change (Category.id_comp y ▸ u' :
        ((Scheme.pointSmallEtale y).ulift.{u + 1}).fiber.obj V).down = u.down
      apply CommaMorphism.ext
      · have : ∀ (z : Spec (.of Ω) ⟶ Y) (hz : z = y)
            (w : Over.mk z ⟶ (Scheme.Etale.forget Y).obj V),
            ((hz ▸ (ULift.up w : ((Scheme.pointSmallEtale z).ulift.{u + 1}).fiber.obj V) :
              ((Scheme.pointSmallEtale y).ulift.{u + 1}).fiber.obj V).down).left = w.left := by
          rintro _ rfl w; rfl
        exact this (𝟙 (Spec (.of Ω)) ≫ y) (Category.id_comp y)
          (Over.homMk u.down.left (by simpa using Over.w u.down))
      · exact Subsingleton.elim _ _
    rw [← hu_eq, htr (𝟙 (Spec (.of Ω)) ≫ y) (Category.id_comp y) u']
    exact toPresheafFiber_etaleAbelianInverseImageSheafFiberIso_inv y (𝟙 (Spec (.of Ω))) H V u'
  -- Compute LHS on `(V, v)`.
  have hLHS : Φ_y.toPresheafFiber V v H.obj ≫
      (pointSmallEtaleHomUlift y y a ha).sheafFiber.app H ≫ θ_y.hom.app H =
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
        Φ_id.toPresheafFiber ((smallEtaleBaseChange y).obj V)
          (ULift.up ((Over.mapPullbackAdj y).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
            ((Scheme.Etale.forget Y).obj V)
            (Over.homMk (a ≫ v.down.left) (by
              dsimp only [Functor.id_obj, Over.map_obj_left, Over.mk_left, Over.map_obj_hom,
                Over.mk_hom]
              rw [Category.assoc, Over.w v.down]
              dsimp only [unop_op, Over.mk_hom]
              rw [ha, Category.id_comp]))))
          ((etaleAbelianInverseImage.{u, 0} y).obj H).obj := by
    have hpt := toPresheafFiber_pointSmallEtaleHomUlift y y a ha H.obj V v
    refine (Category.assoc (Φ_y.toPresheafFiber V v H.obj)
      ((pointSmallEtaleHomUlift y y a ha).presheafFiber.app H.obj) (θ_y.hom.app H)).symm.trans ?_
    rw [hpt]
    exact hθ_germ (ULift.up ((Over.homMk a ha : Over.mk y ⟶ Over.mk y) ≫ v.down))
  change Φ_y.toPresheafFiber V v H.obj ≫
      (pointSmallEtaleHomUlift y y a ha).sheafFiber.app H ≫ θ_y.hom.app H =
    Φ_y.toPresheafFiber V v H.obj ≫ θ_y.hom.app H ≫
      (canA a).app ((etaleAbelianInverseImage.{u, 0} y).obj H) ≫
      Φ_id.sheafFiber.map
        ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H)
  rw [hLHS]
  -- Compute RHS on `(V, v)` using `canA_eq_pointHom`.
  have hRHS1 : Φ_y.toPresheafFiber V v H.obj ≫ θ_y.hom.app H ≫
      (canA a).app ((etaleAbelianInverseImage.{u, 0} y).obj H) ≫
      Φ_id.sheafFiber.map
        ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H) =
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
        (Φ_id.toPresheafFiber ((smallEtaleBaseChange y).obj V)
          (ULift.up ((Over.mapPullbackAdj y).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
            ((Scheme.Etale.forget Y).obj V)
            (Over.homMk v.down.left (by simpa using Over.w v.down))))
          ((etaleAbelianInverseImage.{u, 0} y).obj H).obj ≫
        (canA a).app ((etaleAbelianInverseImage.{u, 0} y).obj H)) ≫
      Φ_id.sheafFiber.map
        ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H) := by
    refine (Category.assoc (Φ_y.toPresheafFiber V v H.obj) (θ_y.hom.app H) _).symm.trans ?_
    rw [hθ_germ v]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
  rw [hRHS1, canA_eq_pointHom a _]
  let V_y := (smallEtaleBaseChange y).obj V
  let v_y : Φ_id.fiber.obj V_y :=
    ULift.up ((Over.mapPullbackAdj y).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
      ((Scheme.Etale.forget Y).obj V)
      (Over.homMk v.down.left (by simpa using Over.w v.down)))
  have hvy_w : (a ≫ v_y.down.left) ≫ ((Scheme.Etale.forget _).obj V_y).hom =
      ((Over.map a).obj (Over.mk (𝟙 (Spec (.of Ω))))).hom := by
    dsimp only [Over.map_obj_hom, Over.mk_hom]
    rw [Category.assoc, Over.w v_y.down]
    dsimp only [unop_op, Over.mk_hom]
    rw [Category.comp_id]
    exact (Category.id_comp a).symm
  have hstep2 := toPresheafFiber_pointHom_id a ((etaleAbelianInverseImage.{u, 0} y).obj H) V_y v_y hvy_w
  have hRHS2 : ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
      (Φ_id.toPresheafFiber V_y v_y ((etaleAbelianInverseImage.{u, 0} y).obj H).obj ≫
        (pointSmallEtaleHomUlift a (𝟙 (Spec (.of Ω))) a (Category.comp_id a)).sheafFiber.app
          ((etaleAbelianInverseImage.{u, 0} y).obj H) ≫
        (eqToIso (congrArg (fun z : Spec (.of Ω) ⟶ Spec (.of Ω) =>
          ((Scheme.pointSmallEtale z).ulift.{u + 1}).sheafFiber
            (A := AddCommGrpCat.{u + 1})) (Category.id_comp a).symm)).hom.app
          ((etaleAbelianInverseImage.{u, 0} y).obj H) ≫
        (etaleAbelianInverseImageSheafFiberIso.{u, 0} a (𝟙 (Spec (.of Ω)))).inv.app
          ((etaleAbelianInverseImage.{u, 0} y).obj H)) ≫
      Φ_id.sheafFiber.map
        ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H) =
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app
        ((etaleAbelianInverseImage.{u, 0} y).obj H)).hom.app (op V_y) ≫
      Φ_id.toPresheafFiber ((smallEtaleBaseChange a).obj V_y)
        (ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
          ((Scheme.Etale.forget _).obj V_y)
          (Over.homMk (a ≫ v_y.down.left) hvy_w)))
        ((etaleAbelianInverseImage.{u, 0} a).obj ((etaleAbelianInverseImage.{u, 0} y).obj H)).obj ≫
      Φ_id.sheafFiber.map
        ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H) :=
    congrArg (((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫ ·)
      ((congrArg (· ≫ Φ_id.sheafFiber.map
        ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H)) hstep2).trans
        (Category.assoc _ _ _))
  refine Eq.trans ?_ hRHS2.symm
  have hnat : Φ_id.toPresheafFiber ((smallEtaleBaseChange a).obj V_y)
        (ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
          ((Scheme.Etale.forget _).obj V_y)
          (Over.homMk (a ≫ v_y.down.left) hvy_w)))
        ((etaleAbelianInverseImage.{u, 0} a).obj ((etaleAbelianInverseImage.{u, 0} y).obj H)).obj ≫
      Φ_id.sheafFiber.map
        ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H) =
      ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H).hom.app
        (op ((smallEtaleBaseChange a).obj V_y)) ≫
      Φ_id.toPresheafFiber ((smallEtaleBaseChange a).obj V_y)
        (ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
          ((Scheme.Etale.forget _).obj V_y)
          (Over.homMk (a ≫ v_y.down.left) hvy_w)))
        ((etaleAbelianInverseImage.{u, 0} y).obj H).obj :=
    Φ_id.toPresheafFiber_naturality
      ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H).hom
      ((smallEtaleBaseChange a).obj V_y)
      (ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
        ((Scheme.Etale.forget _).obj V_y)
        (Over.homMk (a ≫ v_y.down.left) hvy_w)))
  have hRHS2b : ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app
        ((etaleAbelianInverseImage.{u, 0} y).obj H)).hom.app (op V_y) ≫
      Φ_id.toPresheafFiber ((smallEtaleBaseChange a).obj V_y)
        (ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
          ((Scheme.Etale.forget _).obj V_y)
          (Over.homMk (a ≫ v_y.down.left) hvy_w)))
        ((etaleAbelianInverseImage.{u, 0} a).obj ((etaleAbelianInverseImage.{u, 0} y).obj H)).obj ≫
      Φ_id.sheafFiber.map
        ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H) =
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app
        ((etaleAbelianInverseImage.{u, 0} y).obj H)).hom.app (op V_y) ≫
      ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H).hom.app
        (op ((smallEtaleBaseChange a).obj V_y)) ≫
      Φ_id.toPresheafFiber ((smallEtaleBaseChange a).obj V_y)
        (ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
          ((Scheme.Etale.forget _).obj V_y)
          (Over.homMk (a ≫ v_y.down.left) hvy_w)))
        ((etaleAbelianInverseImage.{u, 0} y).obj H).obj :=
    congrArg (((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫ ·)
      (congrArg (((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app
        ((etaleAbelianInverseImage.{u, 0} y).obj H)).hom.app (op V_y) ≫ ·) hnat)
  refine Eq.trans ?_ hRHS2b.symm
  -- Now use the adjunction-unit compatibility of `etaleAbelianInverseImageCompIso'`.
  have hconj := unit_conjugateEquiv (etaleAbelianInverseImageDirectImageAdj.{u, 0} y)
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).comp
      (etaleAbelianInverseImageDirectImageAdj.{u, 0} a))
    (etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv H
  rw [conjugateEquiv_etaleAbelianInverseImageCompIso'_inv.{u, 0} a y y ha.symm] at hconj
  have hconjV := congrArg (fun φ : H ⟶ _ => φ.hom.app (op V)) hconj
  simp only [Adjunction.comp_unit_app] at hconjV
  have hRHS3 : ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app
        ((etaleAbelianInverseImage.{u, 0} y).obj H)).hom.app (op V_y) ≫
      ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H).hom.app
        (op ((smallEtaleBaseChange a).obj V_y)) ≫
      Φ_id.toPresheafFiber ((smallEtaleBaseChange a).obj V_y)
        (ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
          ((Scheme.Etale.forget _).obj V_y)
          (Over.homMk (a ≫ v_y.down.left) hvy_w)))
        ((etaleAbelianInverseImage.{u, 0} y).obj H).obj =
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
      ((etaleAbelianInverseImage.{u, 0} y).obj H).obj.map
        ((smallEtaleBaseChangeComp' a y y ha.symm).inv.app V).op ≫
      Φ_id.toPresheafFiber ((smallEtaleBaseChange a).obj V_y)
        (ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
          ((Scheme.Etale.forget _).obj V_y)
          (Over.homMk (a ≫ v_y.down.left) hvy_w)))
        ((etaleAbelianInverseImage.{u, 0} y).obj H).obj := by
    have hconjV' : ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
        ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app
          ((etaleAbelianInverseImage.{u, 0} y).obj H)).hom.app (op V_y) ≫
        ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H).hom.app
          (op ((smallEtaleBaseChange a).obj V_y)) =
        ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
        ((etaleAbelianInverseImage.{u, 0} y).obj H).obj.map
          ((smallEtaleBaseChangeComp' a y y ha.symm).inv.app V).op := by
      have hl : (((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H ≫
            (etaleAbelianDirectImage.{u, 0} y).map
              ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app
                ((etaleAbelianInverseImage.{u, 0} y).obj H)) ≫
            (etaleAbelianDirectImage.{u, 0} a ⋙ etaleAbelianDirectImage.{u, 0} y).map
              ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H)).hom.app (op V)) =
          ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
          ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app
            ((etaleAbelianInverseImage.{u, 0} y).obj H)).hom.app (op V_y) ≫
          ((etaleAbelianInverseImageCompIso'.{u, 0} a y y ha.symm).inv.app H).hom.app
            (op ((smallEtaleBaseChange a).obj V_y)) := rfl
      have hr : (((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H ≫
            (etaleAbelianDirectImageCompIso'.{u, 0} a y y ha.symm).inv.app
              ((etaleAbelianInverseImage.{u, 0} y).obj H)).hom.app (op V)) =
          ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
          ((etaleAbelianInverseImage.{u, 0} y).obj H).obj.map
            ((smallEtaleBaseChangeComp' a y y ha.symm).inv.app V).op := by
        change ((etaleAbelianInverseImageDirectImageAdj.{u, 0} y).unit.app H).hom.app (op V) ≫
          ((etaleAbelianDirectImageCompIso'.{u, 0} a y y ha.symm).inv.app
            ((etaleAbelianInverseImage.{u, 0} y).obj H)).hom.app (op V) = _
        rw [etaleAbelianDirectImageCompIso'_inv_app_hom_app]
        rfl
      exact hl.symm.trans (hconjV.symm.trans hr)
    exact (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hconjV').trans (Category.assoc _ _ _)))
  rw [hRHS3]
  congr 1
  -- Finally apply `Φ_id.toPresheafFiber_w` along `(smallEtaleBaseChangeComp' a y y ha.symm).inv.app V`!
  let m : (smallEtaleBaseChange a).obj V_y ⟶ V_y :=
    (smallEtaleBaseChangeComp' a y y ha.symm).inv.app V
  let x_ay : Φ_id.fiber.obj ((smallEtaleBaseChange a).obj V_y) :=
    ULift.up ((Over.mapPullbackAdj a).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
      ((Scheme.Etale.forget _).obj V_y)
      (Over.homMk (a ≫ v_y.down.left) hvy_w))
  have hv_aw : (a ≫ v.down.left) ≫ ((Scheme.Etale.forget Y).obj V).hom =
      ((Over.map y).obj (Over.mk (𝟙 (Spec (.of Ω))))).hom := by
    dsimp only [Functor.id_obj, Over.map_obj_left, Over.mk_left, Over.map_obj_hom,
      Over.mk_hom]
    rw [Category.assoc, Over.w v.down]
    dsimp only [unop_op, Over.mk_hom]
    rw [ha, Category.id_comp]
  have hm_fib : Φ_id.fiber.map m x_ay =
      ULift.up ((Over.mapPullbackAdj y).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
        ((Scheme.Etale.forget Y).obj V)
        (Over.homMk (a ≫ v.down.left) hv_aw)) := by
    apply ULift.ext
    apply CommaMorphism.ext
    · have hinv_hom : m.left ≫ ((smallEtaleBaseChangeComp' a y y ha.symm).hom.app V).left = 𝟙 _ :=
        congrArg (fun f : (smallEtaleBaseChange a).obj V_y ⟶ (smallEtaleBaseChange a).obj V_y =>
          f.left) ((smallEtaleBaseChangeComp' a y y ha.symm).inv_hom_id_app V)
      have hm_fst : m.left ≫ pullback.fst V.hom y =
          pullback.fst V_y.hom a ≫ pullback.fst V.hom y := by
        have hff := smallEtaleBaseChangeComp'_fst_fst a y y ha.symm V
        refine (congrArg (m.left ≫ ·) hff.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
        exact (congrArg (· ≫ _) hinv_hom).trans (Category.id_comp _)
      have h_adj_fst : ∀ {S₁ S₂ : Scheme.{u}} (f : S₁ ⟶ S₂) (X : Over S₁) (Y : Over S₂)
          (g : (Over.map f).obj X ⟶ Y),
          (((Over.mapPullbackAdj f).homEquiv X Y) g).left ≫ pullback.fst Y.hom f = g.left := by
        intro S₁ S₂ f X Y g
        simp [Over.mapPullbackAdj]
      have hx_fst : x_ay.down.left ≫ pullback.fst V_y.hom a = a ≫ v_y.down.left :=
        h_adj_fst a _ _ _
      have hvy_fst : v_y.down.left ≫ pullback.fst V.hom y = v.down.left :=
        h_adj_fst y _ _ _
      have hrhs_fst : (((Over.mapPullbackAdj y).homEquiv (Over.mk (𝟙 (Spec (.of Ω))))
            ((Scheme.Etale.forget Y).obj V)
            (Over.homMk (a ≫ v.down.left) hv_aw)).left) ≫ pullback.fst V.hom y = a ≫ v.down.left :=
        h_adj_fst y _ _ _
      apply pullback.hom_ext
      · change (x_ay.down.left ≫ m.left) ≫ pullback.fst V.hom y = _
        exact (Category.assoc _ _ _).trans
          ((congrArg (x_ay.down.left ≫ ·) hm_fst).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ pullback.fst V.hom y) hx_fst).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (a ≫ ·) hvy_fst).trans hrhs_fst.symm)))))
      · exact (Over.w (Φ_id.fiber.map m x_ay).down).trans (Over.w _).symm
    · exact Subsingleton.elim _ _
  exact (congrArg (fun x => Φ_id.toPresheafFiber V_y x
      ((etaleAbelianInverseImage.{u, 0} y).obj H).obj) hm_fib.symm).trans
    (Φ_id.toPresheafFiber_w m x_ay ((etaleAbelianInverseImage.{u, 0} y).obj H).obj).symm

end StalkInverseImage


end SimplyBranched.Conductors.Kisin
