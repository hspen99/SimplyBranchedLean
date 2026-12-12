/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.Kisin.FiniteEtaleRepresentingScheme
public import SimplyBranched.Conductors.Kisin.PadicTopologyHelpers
public import SimplyBranched.Conductors.Kisin.StalkCohomologyEquivariance
public import SimplyBranched.Conductors.DDMM.ComponentTrace

/-!
# Fibre–Stalk Comparison and Galois-Equivariant Identification with Étale `H¹`

Combines:
1. Yoneda stalk identification (`geomFibreEquivStalk`):
   `GeomFibrePoint data.Y.hom t ≃ ToType ((Φ_t̄.sheafFiber).obj (r1ModLSheaf qU ℓ))`,
   preserving `geomFibreAdd ↦ +` and `geomFibreGalAct σ ↦ (pointSmallEtaleHomUlift _ _ (Spec σ) _).sheafFiber`.
2. Proper base change stalk isomorphism (`StalkCohomologyEquivariance.lean`, Stacks 0DDF):
   `stalkToConstantCohomology` and its equivariance `stalkToConstantCohomology_equivariant`.
3. Pullback transport (`geomFibreEquivEtaleH1`): canonical pullback isomorphism
   `geomBaseChange (qT.fibre t.1) ≅ pullback qU.str t̄`, functoriality of
   `etaleConstantCohomologyPullback`, and `DDMM.etaleH1AutOfIso_eq_etaleConstantCohomologyPullback`
   to obtain the `Gal(K̄/K)`-equivariant additive equivalence
   `GeomFibrePoint data.Y.hom tU ≃ etaleH1 (geomBaseChange (qT.fibre t.1)) (ZMod ℓ)`.
4. Local constancy of `Nat.card (GeomFibrePoint data.Y.hom t)` near `t₀`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.Abelian Opposite
open SimplyBranched SimplyBranched.Padic SimplyBranched.WildConductor SimplyBranched.Conductors.DDMM
open Stacks.EtaleCohomology

universe u

/-! ## Section 1: Geometric Fibre to Stalk of `R¹ (q_U)_* (ZMod ℓ)` -/

section FibreToStalk

/-- The geometric point `Spec K̄ ⟶ U` over `t ∈ U(K)`. -/
abbrev geomPointOfKPoint {K : Type u} [Field K] {U : Scheme.{u}} {strU : U ⟶ Spec (.of K)}
    (t : KPointOver strU) : Spec (.of (AlgebraicClosure K)) ⟶ U :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ t.1

/-- Scheme automorphism `Spec K̄ ≅ Spec K̄` induced by `σ : Gal(K̄/K)`. -/
def specAbsGalIso {K : Type u} [Field K] (σ : Field.absoluteGaloisGroup K) :
    Spec (.of (AlgebraicClosure K)) ≅ Spec (.of (AlgebraicClosure K)) where
  hom := Spec.map (CommRingCat.ofHom (absGalHom σ))
  inv := Spec.map (CommRingCat.ofHom (absGalHom σ⁻¹))
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← Spec.map_id (CommRingCat.of (AlgebraicClosure K)), ← CommRingCat.ofHom_id]
    congr 2
    ext x
    exact (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).apply_symm_apply x
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← Spec.map_id (CommRingCat.of (AlgebraicClosure K)), ← CommRingCat.ofHom_id]
    congr 2
    ext x
    exact (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).symm_apply_apply x

@[reassoc (attr := simp)]
lemma specAbsGalIso_hom_comp_geomPoint {K : Type u} [Field K] {U : Scheme.{u}}
    {strU : U ⟶ Spec (.of K)} (t : KPointOver strU) (σ : Field.absoluteGaloisGroup K) :
    (specAbsGalIso σ).hom ≫ geomPointOfKPoint t = geomPointOfKPoint t := by
  dsimp only [specAbsGalIso, geomPointOfKPoint]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  exact (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).commutes x

/-- Bijection between `GeomFibrePoint data.Y.hom t` and the fibre of
`((pointSmallEtale (geomPointOfKPoint t)).ulift.{u + 1})` at `data.Y`. -/
def geomFibreEquivPointFiber {K : Type u} [Field K] {U : Scheme.{u}} {strU : U ⟶ Spec (.of K)}
    (Y : U.Etale) (t : KPointOver strU) :
    GeomFibrePoint Y.hom t ≃
      ((Scheme.pointSmallEtale (geomPointOfKPoint t)).ulift.{u + 1}).fiber.obj Y where
  toFun y := ULift.up (Over.homMk y.1 y.2)
  invFun x := ⟨x.down.left, Over.w x.down⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijection from `GeomFibrePoint data.Y.hom t` to the stalk of `r1ModLSheaf qU ℓ` at
`geomPointOfKPoint t`. -/
def geomFibreEquivStalk {K : Type u} [Field K] {U : Scheme.{u}} {strU : U ⟶ Spec (.of K)}
    (qU : RelativeSmoothCurve U) (ℓ : ℕ) [Fact ℓ.Prime]
    (data : RepresentingFiniteEtaleData qU ℓ) (t : KPointOver strU) :
    GeomFibrePoint data.Y.hom t ≃
      ToType ((((Scheme.pointSmallEtale (geomPointOfKPoint t)).ulift.{u + 1}).sheafFiber
        (A := AddCommGrpCat.{u + 1})).obj (r1ModLSheaf qU ℓ)) :=
  let Φ := (Scheme.pointSmallEtale (geomPointOfKPoint t)).ulift.{u + 1}
  let e1 : Φ.fiber.obj data.Y ≅
      Φ.sheafFiber.obj (U.smallEtaleTopology.uliftYoneda.{u + 1}.obj data.Y) :=
    (Φ.shrinkYonedaCompPresheafFiberIso.app data.Y).symm ≪≫
      Φ.presheafFiber.mapIso (uliftYonedaIsoShrinkYoneda.{u + 1}.app data.Y).symm
  let e2 : Φ.sheafFiber.obj (U.smallEtaleTopology.uliftYoneda.{u + 1}.obj data.Y) ≅
      Φ.sheafFiber.obj (r1ModLSetSheaf qU ℓ) :=
    Φ.sheafFiber.mapIso data.iso.symm
  let e3 : Φ.sheafFiber.obj (r1ModLSetSheaf qU ℓ) ≅
      (forget AddCommGrpCat.{u + 1}).obj
        ((Φ.sheafFiber (A := AddCommGrpCat.{u + 1})).obj (r1ModLSheaf qU ℓ)) :=
    (Φ.presheafFiberCompIso (forget AddCommGrpCat.{u + 1})).app (r1ModLSheaf qU ℓ).obj
  (geomFibreEquivPointFiber data.Y t).trans (e1 ≪≫ e2 ≪≫ e3).toEquiv

/-- Explicit germ formula for `geomFibreEquivStalk`: it sends `y` to the germ at `(data.Y, y)` of
the universal section `data.iso.inv (𝟙 data.Y)`. -/
lemma geomFibreEquivStalk_apply {K : Type u} [Field K] {U : Scheme.{u}} {strU : U ⟶ Spec (.of K)}
    (qU : RelativeSmoothCurve U) (ℓ : ℕ) [Fact ℓ.Prime]
    (data : RepresentingFiniteEtaleData qU ℓ) (t : KPointOver strU)
    (y : GeomFibrePoint data.Y.hom t) :
    geomFibreEquivStalk qU ℓ data t y =
      ((Scheme.pointSmallEtale (geomPointOfKPoint t)).ulift.{u + 1}).toPresheafFiber
        data.Y (geomFibreEquivPointFiber data.Y t y) (r1ModLSheaf qU ℓ).obj
        (data.iso.inv.hom.app (op data.Y) (ULift.up (𝟙 data.Y))) := by
  let Φ := (Scheme.pointSmallEtale (geomPointOfKPoint t)).ulift.{u + 1}
  let x := geomFibreEquivPointFiber data.Y t y
  let ψ : shrinkYoneda.{u + 1}.obj data.Y ⟶ uliftYoneda.{u + 1}.obj data.Y :=
    (uliftYonedaIsoShrinkYoneda.{u + 1}.app data.Y).inv
  change (Φ.presheafFiberCompIso (forget AddCommGrpCat.{u + 1})).hom.app (r1ModLSheaf qU ℓ).obj
    (Φ.presheafFiber.map data.iso.inv.hom
      (Φ.presheafFiber.map ψ (Φ.shrinkYonedaCompPresheafFiberIso.inv.app data.Y x))) = _
  rw [Φ.shrinkYonedaCompPresheafFiberIso_inv_app_toPresheafFiber,
    Φ.toPresheafFiber_naturality_apply ψ data.Y x]
  have hψ : ψ.app (op data.Y) (shrinkYonedaObjObjEquiv.symm (𝟙 data.Y)) = ULift.up (𝟙 data.Y) := by
    simp only [ψ, Iso.app_inv, uliftYonedaIsoShrinkYoneda, NatIso.ofComponents_inv_app,
      Equiv.toIso_inv_hom_apply, Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    exact ULift.ext (Equiv.ulift_symm_down.{u + 1, u} (𝟙 data.Y))
  rw [hψ]
  have hnat := congrArg (fun f => f (ULift.up (𝟙 data.Y)))
    (Φ.toPresheafFiber_naturality data.iso.inv.hom data.Y x)
  change Φ.presheafFiber.map data.iso.inv.hom
      (Φ.toPresheafFiber data.Y x (uliftYoneda.{u + 1}.obj data.Y) (ULift.up (𝟙 data.Y))) =
    Φ.toPresheafFiber data.Y x (r1ModLSetSheaf qU ℓ).obj
      (data.iso.inv.hom.app (op data.Y) (ULift.up (𝟙 data.Y))) at hnat
  have hcomp := congrArg (fun f => f (data.iso.inv.hom.app (op data.Y) (ULift.up (𝟙 data.Y))))
    (Φ.toPresheafFiber_presheafFiberCompIso_hom_app (forget AddCommGrpCat.{u + 1})
      data.Y x (r1ModLSheaf qU ℓ).obj)
  exact (congrArg ((Φ.presheafFiberCompIso (forget AddCommGrpCat.{u + 1})).hom.app
    (r1ModLSheaf qU ℓ).obj) hnat).trans hcomp

/-- `geomFibreEquivStalk` sends `geomFibreAdd` to addition in the abelian-group stalk. -/
theorem geomFibreEquivStalk_add {K : Type u} [Field K] {U : Scheme.{u}} {strU : U ⟶ Spec (.of K)}
    (qU : RelativeSmoothCurve U) (ℓ : ℕ) [Fact ℓ.Prime]
    (data : RepresentingFiniteEtaleData qU ℓ) (t : KPointOver strU)
    (y₁ y₂ : GeomFibrePoint data.Y.hom t) :
    geomFibreEquivStalk qU ℓ data t (geomFibreAdd data.Y.hom data.addY data.addY_comp y₁ y₂) =
      geomFibreEquivStalk qU ℓ data t y₁ + geomFibreEquivStalk qU ℓ data t y₂ := by
  let Φ := (Scheme.pointSmallEtale (geomPointOfKPoint t)).ulift.{u + 1}
  let F := r1ModLSheaf qU ℓ
  let Y2 : U.Etale := Scheme.Etale.mk (pullback.fst data.Y.hom data.Y.hom ≫ data.Y.hom)
  let p₁ : Y2 ⟶ data.Y := MorphismProperty.Over.homMk (pullback.fst data.Y.hom data.Y.hom) rfl (by trivial)
  let p₂ : Y2 ⟶ data.Y :=
    MorphismProperty.Over.homMk (pullback.snd data.Y.hom data.Y.hom) pullback.condition.symm (by trivial)
  let addMor : Y2 ⟶ data.Y := MorphismProperty.Over.homMk data.addY data.addY_comp (by trivial)
  let pairPt : Φ.fiber.obj Y2 :=
    ULift.up (Over.homMk (pullback.lift y₁.1 y₂.1 (y₁.2.trans y₂.2.symm)) (by
      change pullback.lift y₁.1 y₂.1 _ ≫ pullback.fst data.Y.hom data.Y.hom ≫ data.Y.hom =
        geomPointOfKPoint t
      rw [← Category.assoc, pullback.lift_fst, y₁.2]))
  have hp₁_pt : Φ.fiber.map p₁ pairPt = geomFibreEquivPointFiber data.Y t y₁ :=
    ULift.ext (CommaMorphism.ext (pullback.lift_fst y₁.1 y₂.1 _) (Subsingleton.elim _ _))
  have hp₂_pt : Φ.fiber.map p₂ pairPt = geomFibreEquivPointFiber data.Y t y₂ :=
    ULift.ext (CommaMorphism.ext (pullback.lift_snd y₁.1 y₂.1 _) (Subsingleton.elim _ _))
  have hadd_pt : Φ.fiber.map addMor pairPt =
      geomFibreEquivPointFiber data.Y t (geomFibreAdd data.Y.hom data.addY data.addY_comp y₁ y₂) :=
    ULift.ext (CommaMorphism.ext rfl (Subsingleton.elim _ _))
  let uY : ToType (F.obj.obj (op data.Y)) := data.iso.inv.hom.app (op data.Y) (ULift.up (𝟙 data.Y))
  have hnat_sec : ∀ (W : U.Etale) (a : W ⟶ data.Y),
      F.obj.map a.op uY = data.iso.inv.hom.app (op W) (ULift.up a) := fun W a => by
    have hn := congrArg (fun f => f (ULift.up (𝟙 data.Y))) (data.iso.inv.hom.naturality a.op).symm
    change F.obj.map a.op uY = data.iso.inv.hom.app (op W) (ULift.up (a ≫ 𝟙 data.Y)) at hn
    rwa [Category.comp_id] at hn
  -- On `Y2`, `addY_spec` says `uY|_addMor = uY|_p₁ + uY|_p₂`!
  have hsum_Y2 : F.obj.map addMor.op uY = F.obj.map p₁.op uY + F.obj.map p₂.op uY := by
    rw [hnat_sec Y2 addMor, hnat_sec Y2 p₁, hnat_sec Y2 p₂]
    have hsp := data.addY_spec Y2 p₁ p₂
    have hadd_eq :
        MorphismProperty.Over.homMk
          (pullback.lift p₁.left p₂.left
            (by rw [MorphismProperty.Over.w p₁, MorphismProperty.Over.w p₂]) ≫ data.addY)
          (by
            rw [Category.assoc, data.addY_comp, ← Category.assoc, pullback.lift_fst,
              MorphismProperty.Over.w p₁])
          (by trivial) = addMor := by
      apply MorphismProperty.Over.Hom.ext
      change pullback.lift (pullback.fst data.Y.hom data.Y.hom)
        (pullback.snd data.Y.hom data.Y.hom) _ ≫ data.addY = data.addY
      rw [pullback.lift_fst_snd, Category.id_comp]
    rw [hadd_eq] at hsp
    let x1 : ToType (F.obj.obj (op Y2)) := data.iso.inv.hom.app (op Y2) (ULift.up p₁)
    let x2 : ToType (F.obj.obj (op Y2)) := data.iso.inv.hom.app (op Y2) (ULift.up p₂)
    have hinv := congrArg (fun f => f (x1 + x2))
      (congrArg (fun τ => τ.hom.app (op Y2)) data.iso.hom_inv_id)
    change data.iso.inv.hom.app (op Y2) (data.iso.hom.hom.app (op Y2) (x1 + x2)) = x1 + x2 at hinv
    rw [hsp] at hinv
    exact hinv
  rw [geomFibreEquivStalk_apply, geomFibreEquivStalk_apply, geomFibreEquivStalk_apply,
    ← hadd_pt, ← hp₁_pt, ← hp₂_pt]
  have hw_add := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w addMor pairPt F.obj) uY
  have hw_p₁ := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w p₁ pairPt F.obj) uY
  have hw_p₂ := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w p₂ pairPt F.obj) uY
  change Φ.toPresheafFiber Y2 pairPt F.obj (F.obj.map addMor.op uY) =
      Φ.toPresheafFiber data.Y (Φ.fiber.map addMor pairPt) F.obj uY at hw_add
  change Φ.toPresheafFiber Y2 pairPt F.obj (F.obj.map p₁.op uY) =
      Φ.toPresheafFiber data.Y (Φ.fiber.map p₁ pairPt) F.obj uY at hw_p₁
  change Φ.toPresheafFiber Y2 pairPt F.obj (F.obj.map p₂.op uY) =
      Φ.toPresheafFiber data.Y (Φ.fiber.map p₂ pairPt) F.obj uY at hw_p₂
  rw [← hw_add, ← hw_p₁, ← hw_p₂, hsum_Y2]
  exact map_add (Φ.toPresheafFiber Y2 pairPt F.obj).hom _ _

/-- `geomFibreEquivStalk` intertwines `geomFibreGalAct σ` with
`(pointSmallEtaleHomUlift _ _ (specAbsGalIso σ).hom _).sheafFiber`. -/
theorem geomFibreEquivStalk_galAct {K : Type u} [Field K] {U : Scheme.{u}} {strU : U ⟶ Spec (.of K)}
    (qU : RelativeSmoothCurve U) (ℓ : ℕ) [Fact ℓ.Prime]
    (data : RepresentingFiniteEtaleData qU ℓ) (t : KPointOver strU)
    (σ : Field.absoluteGaloisGroup K) (y : GeomFibrePoint data.Y.hom t) :
    geomFibreEquivStalk qU ℓ data t (geomFibreGalAct data.Y.hom σ y) =
      (pointSmallEtaleHomUlift (geomPointOfKPoint t) (geomPointOfKPoint t)
          (specAbsGalIso σ).hom (specAbsGalIso_hom_comp_geomPoint t σ)).sheafFiber.app
        (r1ModLSheaf qU ℓ) (geomFibreEquivStalk qU ℓ data t y) := by
  rw [geomFibreEquivStalk_apply, geomFibreEquivStalk_apply]
  have hpt := ConcreteCategory.congr_hom
    (toPresheafFiber_pointSmallEtaleHomUlift (geomPointOfKPoint t) (geomPointOfKPoint t)
      (specAbsGalIso σ).hom (specAbsGalIso_hom_comp_geomPoint t σ)
      (r1ModLSheaf qU ℓ).obj data.Y (geomFibreEquivPointFiber data.Y t y))
    (data.iso.inv.hom.app (op data.Y) (ULift.up (𝟙 data.Y)))
  exact hpt.symm

end FibreToStalk

/-! ## Section 2: Pullback Transport to `etaleH1 (geomBaseChange (qT.fibre t.1)) (ZMod ℓ)` -/

section PullbackTransport

attribute [-instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale
attribute [local instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

local instance (priority := high) hasSheafify_smallEtale_fsc (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  Stacks.ModuleSheaf.hasSheafify_addCommGrpCat.{u + 1} X.smallEtaleTopology

local instance (priority := high) wEqualsLocallyBijective_smallEtale_fsc (X : Scheme.{u}) :
    X.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1} X.smallEtaleTopology

/-- Functoriality of `etaleConstantCohomologyPullback`: pulling back along `g` then `f` equals
pulling back along `f ≫ g`. -/
lemma etaleConstantCohomologyPullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (R : Type) [CommRing R] (n : ℕ) (x : Sheaf.H.{u + 1} (etaleConstAbSheaf Z R) n) :
    let _ := hasExt_sheaf_smallEtale_succ X
    let _ := hasExt_sheaf_smallEtale_succ Y
    let _ := hasExt_sheaf_smallEtale_succ Z
    etaleConstantCohomologyPullback f R n (etaleConstantCohomologyPullback g R n x) =
      etaleConstantCohomologyPullback (f ≫ g) R n x := by
  let _ := hasExt_sheaf_smallEtale_succ X
  let _ := hasExt_sheaf_smallEtale_succ Y
  let _ := hasExt_sheaf_smallEtale_succ Z
  exact etaleCohomologyMapTo_comp f g (f ≫ g) rfl
    ((etaleAbelianInverseImageConstantIso.{u, u + 1} g).hom.app _)
    ((etaleAbelianInverseImageConstantIso.{u, u + 1} f).hom.app _)
    ((etaleAbelianInverseImageConstantIso.{u, u + 1} (f ≫ g)).hom.app _)
    (by
      rw [etaleAbelianInverseImageConstantIso_comp.{u, u + 1} g f (f ≫ g) rfl,
        Iso.hom_inv_id_app_assoc])
    n x

/-- `etaleConstantCohomologyPullback` along an identity morphism is the identity. -/
lemma etaleConstantCohomologyPullback_id {X : Scheme.{u}} (R : Type) [CommRing R] (n : ℕ)
    (x : Sheaf.H.{u + 1} (etaleConstAbSheaf X R) n) :
    let _ := hasExt_sheaf_smallEtale_succ X
    etaleConstantCohomologyPullback (𝟙 X) R n x = x := by
  let _ := hasExt_sheaf_smallEtale_succ X
  have _ : EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    CategoryTheory.IsGrothendieckAbelian.enoughInjectives
  let eId : etaleAbelianInverseImage.{u, 0} (𝟙 X) ≅ 𝟭 _ :=
    etaleSheafInverseImageComparison X (𝟙 X) (smallEtaleBaseChangeId X).symm AddCommGrpCat.{u + 1}
  have hconst_id : ∀ A : AddCommGrpCat.{u + 1},
      (etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).hom.app A =
        eId.hom.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) := fun A =>
    (etaleSheafInverseImageComparison_app_constantSheaf.{u, 0} (𝟙 X)
      (smallEtaleBaseChangeId X).symm A).symm
  have hnat := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor eId.hom
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))) n x
  have hinv_id : ((etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).app
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv =
      eId.inv.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))) := by
    let cZ := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    have h : ((etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).inv.app
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        (etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).hom.app
          (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≫ eId.inv.app cZ =
      ((etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).inv.app
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫ eId.hom.app cZ ≫ eId.inv.app cZ := by
      rw [hconst_id]
    rw [Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app] at h
    exact (Category.comp_id _).symm.trans h.symm
  change (etaleCohomologyRestrictionMap.{u, 0, u + 1} (𝟙 X) (etaleConstAbSheaf X R) n x).comp
    (Ext.mk₀ ((etaleAbelianInverseImageConstantIso.{u, 0} (𝟙 X)).hom.app _)) (add_zero n) = x
  rw [etaleCohomologyRestrictionMap_apply, hconst_id, hinv_id,
    Ext.comp_assoc_of_third_deg_zero, ← hnat, ← Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app]
  dsimp only [Functor.id_obj]
  rw [Ext.mk₀_id_comp]
  exact Stacks.ExtFunctorial.mapExactFunctor_id _ n x

/-- `AddEquiv` on étale cohomology induced by a scheme isomorphism `ψ : X ≅ Y`. -/
def etaleConstantCohomologyPullbackEquiv {X Y : Scheme.{u}} (ψ : X ≅ Y)
    (R : Type) [CommRing R] (n : ℕ) :
    let _ := hasExt_sheaf_smallEtale_succ X
    let _ := hasExt_sheaf_smallEtale_succ Y
    Sheaf.H.{u + 1} (etaleConstAbSheaf Y R) n ≃+ Sheaf.H.{u + 1} (etaleConstAbSheaf X R) n :=
  let _ := hasExt_sheaf_smallEtale_succ X
  let _ := hasExt_sheaf_smallEtale_succ Y
  { toFun := etaleConstantCohomologyPullback ψ.hom R n
    invFun := etaleConstantCohomologyPullback ψ.inv R n
    left_inv := fun x => by
      rw [etaleConstantCohomologyPullback_comp, ψ.inv_hom_id, etaleConstantCohomologyPullback_id]
    right_inv := fun x => by
      rw [etaleConstantCohomologyPullback_comp, ψ.hom_inv_id, etaleConstantCohomologyPullback_id]
    map_add' := map_add (etaleConstantCohomologyPullback ψ.hom R n) }

/-- General pullback-pasting isomorphism on raw pullbacks:
`pullback (pullback.fst t q) pKbar ≅ pullback (pullback.fst ι q) (pKbar ≫ tU)` when `tU ≫ ι = t`. -/
def rawPullbackPastingIso {T Q U K_s Kb_s : Scheme.{u}}
    (q : Q ⟶ T) (ι : U ⟶ T) (t : K_s ⟶ T) (tU : K_s ⟶ U) (htU : tU ≫ ι = t)
    (pKbar : Kb_s ⟶ K_s) :
    pullback (pullback.fst t q) pKbar ≅ pullback (pullback.fst ι q) (pKbar ≫ tU) :=
  let toQ : pullback (pullback.fst t q) pKbar ⟶ pullback ι q :=
    pullback.lift
      (pullback.snd (pullback.fst t q) pKbar ≫ pKbar ≫ tU)
      (pullback.fst (pullback.fst t q) pKbar ≫ pullback.snd t q)
      (by
        rw [Category.assoc, Category.assoc, htU, ← Category.assoc,
          ← pullback.condition (f := pullback.fst t q) (g := pKbar),
          Category.assoc, pullback.condition, Category.assoc])
  let hom : pullback (pullback.fst t q) pKbar ⟶ pullback (pullback.fst ι q) (pKbar ≫ tU) :=
    pullback.lift toQ (pullback.snd (pullback.fst t q) pKbar) (pullback.lift_fst _ _ _)
  let toFibre : pullback (pullback.fst ι q) (pKbar ≫ tU) ⟶ pullback t q :=
    pullback.lift
      (pullback.snd (pullback.fst ι q) (pKbar ≫ tU) ≫ pKbar)
      (pullback.fst (pullback.fst ι q) (pKbar ≫ tU) ≫ pullback.snd ι q)
      (by
        rw [Category.assoc, ← htU, ← Category.assoc pKbar tU ι, ← Category.assoc,
          ← pullback.condition (f := pullback.fst ι q) (g := pKbar ≫ tU),
          Category.assoc, pullback.condition, Category.assoc])
  let inv : pullback (pullback.fst ι q) (pKbar ≫ tU) ⟶ pullback (pullback.fst t q) pKbar :=
    pullback.lift toFibre (pullback.snd (pullback.fst ι q) (pKbar ≫ tU)) (pullback.lift_fst _ _ _)
  { hom := hom
    inv := inv
    hom_inv_id := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [hom, inv, toQ, toFibre, Category.assoc, pullback.lift_fst,
            pullback.lift_snd_assoc, Category.id_comp]
          exact (pullback.condition (f := pullback.fst t q) (g := pKbar)).symm
        · simp only [hom, inv, toQ, toFibre, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp]
      · simp only [hom, inv, Category.assoc, pullback.lift_snd, Category.id_comp]
    inv_hom_id := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp only [hom, inv, toQ, toFibre, Category.assoc, pullback.lift_fst,
            pullback.lift_snd_assoc, Category.id_comp]
          exact (pullback.condition (f := pullback.fst ι q) (g := pKbar ≫ tU)).symm
        · simp only [hom, inv, toQ, toFibre, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp]
      · simp only [hom, inv, Category.assoc, pullback.lift_snd, Category.id_comp] }

/-- Equivariance of `rawPullbackPastingIso` with respect to an endomorphism `a : Kb_s ⟶ Kb_s` over
`K_s` (`a ≫ pKbar = pKbar`). -/
lemma rawPullbackPastingIso_comm {T Q U K_s Kb_s : Scheme.{u}}
    (q : Q ⟶ T) (ι : U ⟶ T) (t : K_s ⟶ T) (tU : K_s ⟶ U) (htU : tU ≫ ι = t)
    (pKbar : Kb_s ⟶ K_s) (a : Kb_s ⟶ Kb_s) (ha : a ≫ pKbar = pKbar) :
    (rawPullbackPastingIso q ι t tU htU pKbar).hom ≫
        pullback.lift (pullback.fst (pullback.fst ι q) (pKbar ≫ tU))
          (pullback.snd (pullback.fst ι q) (pKbar ≫ tU) ≫ a)
          (by rw [Category.assoc, ← Category.assoc a pKbar tU, ha]; exact pullback.condition) =
      pullback.map (pullback.fst t q) pKbar (pullback.fst t q) pKbar (𝟙 _) a (𝟙 _)
          (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, ha]) ≫
        (rawPullbackPastingIso q ι t tU htU pKbar).hom := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [rawPullbackPastingIso, Category.assoc, pullback.lift_fst,
        pullback.map_snd_assoc]
      rw [← Category.assoc a pKbar tU, ha]
    · simp only [rawPullbackPastingIso, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, pullback.lift_snd, Category.id_comp]
  · simp only [rawPullbackPastingIso, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]

/-- Canonical isomorphism `geomBaseChange (qT.fibre t.1) ≅ pullback (qT.baseChange U.ι).str t̄`
for a `K`-point `t` landing in an open subscheme `U : T.Opens` with lift `tU : KPointOver (U.ι ≫ strT)`. -/
def geomBaseChangeFibreIsoPullbackOpen {K : Type u} [Field K] {T : Scheme.{u}}
    {strT : T ⟶ Spec (.of K)} (qT : RelativeSmoothCurve T) (U : T.Opens)
    (t : KPointOver strT) (tU : KPointOver (U.ι ≫ strT)) (htU : tU.1 ≫ U.ι = t.1) :
    geomBaseChange (qT.fibre t.1) ≅
      pullback (qT.baseChange U.ι).str (geomPointOfKPoint tU) :=
  rawPullbackPastingIso qT.str U.ι t.1 tU.1 htU
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

/-- `geomBaseChangeFibreIsoPullbackOpen` intertwines `baseGalIso (qT.fibre t.1) σ` with
`fibreAutoOfBaseAuto (qT.baseChange U.ι).str (geomPointOfKPoint tU) (specAbsGalIso σ) _`. -/
lemma geomBaseChangeFibreIsoPullbackOpen_gal_comm {K : Type u} [Field K] {T : Scheme.{u}}
    {strT : T ⟶ Spec (.of K)} (qT : RelativeSmoothCurve T) (U : T.Opens)
    (t : KPointOver strT) (tU : KPointOver (U.ι ≫ strT)) (htU : tU.1 ≫ U.ι = t.1)
    (σ : Field.absoluteGaloisGroup K) :
    (geomBaseChangeFibreIsoPullbackOpen qT U t tU htU).hom ≫
        (fibreAutoOfBaseAuto (qT.baseChange U.ι).str (geomPointOfKPoint tU)
          (specAbsGalIso σ) (specAbsGalIso_hom_comp_geomPoint tU σ)).hom =
      (baseGalIso (qT.fibre t.1) σ).hom ≫
        (geomBaseChangeFibreIsoPullbackOpen qT U t tU htU).hom :=
  rawPullbackPastingIso_comm qT.str U.ι t.1 tU.1 htU
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    (specAbsGalIso σ).hom
    (by
      dsimp only [specAbsGalIso]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext x
      exact (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).commutes x)

/-- Torsion property of the constant sheaf `ZMod ℓ` on `X.smallEtaleTopology`. -/
lemma torsion_etaleConstAbSheaf_zmod (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology (etaleConstAbSheaf X (ZMod ℓ)) :=
  let _ : Finite (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) :=
    inferInstanceAs (Finite (ULift.{u + 1} (ZMod ℓ)))
  @Stacks.Torsion.torsionSheafProperty_constantSheaf _ _ X.smallEtaleTopology _
    (wEqualsLocallyBijective_smallEtale_fsc X) _ _

private lemma equiv_trans_addEquiv_apply {α β γ δ : Type*} [AddCommGroup β] [AddCommGroup γ]
    [AddCommGroup δ] (e₁ : α ≃ β) (e₂ : β ≃+ γ) (e₃ : γ ≃+ δ) (y : α) :
    (e₁.trans (e₂.toEquiv.trans e₃.toEquiv)) y = e₃ (e₂ (e₁ y)) := rfl

/-- **Fibre–stalk comparison with `etaleH1`**:
For any `t ∈ U(K)` (represented by `t : KPointOver strT` and its lift `tU : KPointOver (U.ι ≫ strT)`
with `tU.1 ≫ U.ι = t.1`), there is a `Gal(K̄/K)`-equivariant additive equivalence between the
geometric fibre `GeomFibrePoint data.Y.hom tU` and `etaleH1 (geomBaseChange (qT.fibre t.1)) (ZMod ℓ)`. -/
def geomFibreEquivEtaleH1 {K : Type u} [Field K] {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)}
    (qT : RelativeSmoothCurve T) (U : T.Opens) (ℓ : ℕ) [Fact ℓ.Prime]
    (data : RepresentingFiniteEtaleData (qT.baseChange U.ι) ℓ)
    (t : KPointOver strT) (tU : KPointOver (U.ι ≫ strT)) (htU : tU.1 ≫ U.ι = t.1) :
    GeomFibrePoint data.Y.hom tU ≃ etaleH1 (geomBaseChange (qT.fibre t.1)) (ZMod ℓ) :=
  (geomFibreEquivStalk (qT.baseChange U.ι) ℓ data tU).trans
    (((stalkToConstantCohomology (qT.baseChange U.ι).str (geomPointOfKPoint tU) (ZMod ℓ)
      (torsion_etaleConstAbSheaf_zmod (qT.baseChange U.ι).toScheme ℓ) 1).addCommGroupIsoToAddEquiv).toEquiv.trans
    (etaleConstantCohomologyPullbackEquiv
      (geomBaseChangeFibreIsoPullbackOpen qT U t tU htU) (ZMod ℓ) 1).toEquiv)

private lemma geomFibreEquivEtaleH1_apply {K : Type u} [Field K] {T : Scheme.{u}}
    {strT : T ⟶ Spec (.of K)} (qT : RelativeSmoothCurve T) (U : T.Opens) (ℓ : ℕ) [Fact ℓ.Prime]
    (data : RepresentingFiniteEtaleData (qT.baseChange U.ι) ℓ)
    (t : KPointOver strT) (tU : KPointOver (U.ι ≫ strT)) (htU : tU.1 ≫ U.ι = t.1)
    (y : GeomFibrePoint data.Y.hom tU) :
    let _ := hasExt_sheaf_smallEtale_succ (geomBaseChange (qT.fibre t.1))
    let _ := hasExt_sheaf_smallEtale_succ (pullback (qT.baseChange U.ι).str (geomPointOfKPoint tU))
    geomFibreEquivEtaleH1 qT U ℓ data t tU htU y =
      etaleConstantCohomologyPullback (geomBaseChangeFibreIsoPullbackOpen qT U t tU htU).hom (ZMod ℓ) 1
        ((stalkToConstantCohomology (qT.baseChange U.ι).str (geomPointOfKPoint tU) (ZMod ℓ)
          (torsion_etaleConstAbSheaf_zmod (qT.baseChange U.ι).toScheme ℓ) 1).hom
          (geomFibreEquivStalk (qT.baseChange U.ι) ℓ data tU y)) :=
  equiv_trans_addEquiv_apply
    (geomFibreEquivStalk (qT.baseChange U.ι) ℓ data tU)
    (stalkToConstantCohomology (qT.baseChange U.ι).str (geomPointOfKPoint tU) (ZMod ℓ)
      (torsion_etaleConstAbSheaf_zmod (qT.baseChange U.ι).toScheme ℓ) 1).addCommGroupIsoToAddEquiv
    (etaleConstantCohomologyPullbackEquiv
      (geomBaseChangeFibreIsoPullbackOpen qT U t tU htU) (ZMod ℓ) 1) y

/-- `geomFibreEquivEtaleH1` preserves addition (`geomFibreAdd ↦ +`). -/
theorem geomFibreEquivEtaleH1_add {K : Type u} [Field K] {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)}
    (qT : RelativeSmoothCurve T) (U : T.Opens) (ℓ : ℕ) [Fact ℓ.Prime]
    (data : RepresentingFiniteEtaleData (qT.baseChange U.ι) ℓ)
    (t : KPointOver strT) (tU : KPointOver (U.ι ≫ strT)) (htU : tU.1 ≫ U.ι = t.1)
    (y₁ y₂ : GeomFibrePoint data.Y.hom tU) :
    geomFibreEquivEtaleH1 qT U ℓ data t tU htU
        (geomFibreAdd data.Y.hom data.addY data.addY_comp y₁ y₂) =
      geomFibreEquivEtaleH1 qT U ℓ data t tU htU y₁ +
        geomFibreEquivEtaleH1 qT U ℓ data t tU htU y₂ := by
  let _ := hasExt_sheaf_smallEtale_succ (geomBaseChange (qT.fibre t.1))
  let _ := hasExt_sheaf_smallEtale_succ (pullback (qT.baseChange U.ι).str (geomPointOfKPoint tU))
  rw [geomFibreEquivEtaleH1_apply, geomFibreEquivEtaleH1_apply, geomFibreEquivEtaleH1_apply,
    geomFibreEquivStalk_add]
  have hst_add :
      (stalkToConstantCohomology (qT.baseChange U.ι).str (geomPointOfKPoint tU) (ZMod ℓ)
          (torsion_etaleConstAbSheaf_zmod (qT.baseChange U.ι).toScheme ℓ) 1).hom
        (geomFibreEquivStalk (qT.baseChange U.ι) ℓ data tU y₁ +
          geomFibreEquivStalk (qT.baseChange U.ι) ℓ data tU y₂) =
      (stalkToConstantCohomology (qT.baseChange U.ι).str (geomPointOfKPoint tU) (ZMod ℓ)
          (torsion_etaleConstAbSheaf_zmod (qT.baseChange U.ι).toScheme ℓ) 1).hom
        (geomFibreEquivStalk (qT.baseChange U.ι) ℓ data tU y₁) +
      (stalkToConstantCohomology (qT.baseChange U.ι).str (geomPointOfKPoint tU) (ZMod ℓ)
          (torsion_etaleConstAbSheaf_zmod (qT.baseChange U.ι).toScheme ℓ) 1).hom
        (geomFibreEquivStalk (qT.baseChange U.ι) ℓ data tU y₂) :=
    map_add (stalkToConstantCohomology (qT.baseChange U.ι).str (geomPointOfKPoint tU) (ZMod ℓ)
      (torsion_etaleConstAbSheaf_zmod (qT.baseChange U.ι).toScheme ℓ) 1).hom.hom _ _
  rw [hst_add]
  exact map_add (etaleConstantCohomologyPullback
    (geomBaseChangeFibreIsoPullbackOpen qT U t tU htU).hom (ZMod ℓ) 1) _ _

/-- `geomFibreEquivEtaleH1` is `Gal(K̄/K)`-equivariant (`geomFibreGalAct σ ↦ etaleH1AutOfIso _ _ (baseGalIso _ σ)`). -/
theorem geomFibreEquivEtaleH1_galAct {K : Type u} [Field K] {T : Scheme.{u}}
    {strT : T ⟶ Spec (.of K)} (qT : RelativeSmoothCurve T) (U : T.Opens) (ℓ : ℕ) [Fact ℓ.Prime]
    (data : RepresentingFiniteEtaleData (qT.baseChange U.ι) ℓ)
    (t : KPointOver strT) (tU : KPointOver (U.ι ≫ strT)) (htU : tU.1 ≫ U.ι = t.1)
    (σ : Field.absoluteGaloisGroup K) (y : GeomFibrePoint data.Y.hom tU) :
    geomFibreEquivEtaleH1 qT U ℓ data t tU htU (geomFibreGalAct data.Y.hom σ y) =
      etaleH1AutOfIso (geomBaseChange (qT.fibre t.1)) (ZMod ℓ) (baseGalIso (qT.fibre t.1) σ)
        (geomFibreEquivEtaleH1 qT U ℓ data t tU htU y) := by
  let _ := hasExt_sheaf_smallEtale_succ (geomBaseChange (qT.fibre t.1))
  let _ := hasExt_sheaf_smallEtale_succ (pullback (qT.baseChange U.ι).str (geomPointOfKPoint tU))
  rw [geomFibreEquivEtaleH1_apply, geomFibreEquivEtaleH1_apply, geomFibreEquivStalk_galAct]
  have hst := stalkToConstantCohomology_equivariant (qT.baseChange U.ι).str (geomPointOfKPoint tU)
    (specAbsGalIso σ) (specAbsGalIso_hom_comp_geomPoint tU σ) (ZMod ℓ)
    (torsion_etaleConstAbSheaf_zmod (qT.baseChange U.ι).toScheme ℓ) 0
    (geomFibreEquivStalk (qT.baseChange U.ι) ℓ data tU y)
  change (stalkToConstantCohomology (qT.baseChange U.ι).str (geomPointOfKPoint tU) (ZMod ℓ)
      (torsion_etaleConstAbSheaf_zmod (qT.baseChange U.ι).toScheme ℓ) 1).hom
    ((pointSmallEtaleHomUlift (geomPointOfKPoint tU) (geomPointOfKPoint tU)
      (specAbsGalIso σ).hom (specAbsGalIso_hom_comp_geomPoint tU σ)).sheafFiber.app
      (r1ModLSheaf (qT.baseChange U.ι) ℓ)
      (geomFibreEquivStalk (qT.baseChange U.ι) ℓ data tU y)) = _ at hst
  rw [hst,
    etaleConstantCohomologyPullback_comp,
    geomBaseChangeFibreIsoPullbackOpen_gal_comm qT U t tU htU σ,
    ← etaleConstantCohomologyPullback_comp]
  exact (etaleH1AutOfIso_eq_etaleConstantCohomologyPullback (ZMod ℓ)
    (baseGalIso (qT.fibre t.1) σ) _).symm

/-- Local constancy of the geometric fibre cardinality `|Y_t(K̄)|` in a `p`-adic open neighborhood
of `t₀ ∈ U(K)`. -/
theorem geomFibre_natCard_locally_constant {K : Type u} [Field K] [TopologicalSpace K]
    {U : Scheme.{u}} {strU : U ⟶ Spec (.of K)} (qU : RelativeSmoothCurve U) (ℓ : ℕ) [Fact ℓ.Prime]
    (data : RepresentingFiniteEtaleData qU ℓ) (t₀ : KPointOver strU) :
    ∀ᶠ t in @nhds _ (padicTopology strU) t₀,
      Nat.card (GeomFibrePoint data.Y.hom t) = Nat.card (GeomFibrePoint data.Y.hom t₀) := by
  have _ : IsFinite data.Y.hom := data.isFinite
  have _ : Etale data.Y.hom := data.Y.prop
  have hloc := data.Y.hom.isLocallyConstant_finrank
  have hopen_zar : IsOpen { u : U | data.Y.hom.finrank u = data.Y.hom.finrank (t₀.1 (specFieldPoint K)) } :=
    hloc.isOpen_fiber (data.Y.hom.finrank (t₀.1 (specFieldPoint K)))
  let V : U.Opens := ⟨_, hopen_zar⟩
  have hV_open : @IsOpen _ (padicTopology strU)
      { t : KPointOver strU | t.1 (specFieldPoint K) ∈ V } :=
    isOpen_padic_of_opens strU V
  have ht₀_V : t₀ ∈ { t : KPointOver strU | t.1 (specFieldPoint K) ∈ V } := rfl
  let _ := padicTopology strU
  filter_upwards [hV_open.mem_nhds ht₀_V] with t ht
  rw [(finite_and_natCard_geomFibrePoint data.Y.hom t).2,
    (finite_and_natCard_geomFibrePoint data.Y.hom t₀).2]
  exact ht

end PullbackTransport

end SimplyBranched.Conductors.Kisin
