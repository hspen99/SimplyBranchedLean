/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.WildConductor
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.CategoryTheory.Sites.SmallSiteSheafification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackMap

/-!
# Étale and Pro-Étale Constant-Sheaf `H¹` and `ZModPowTower` Foundations

Defines:
- `etaleConstObj`, `etaleConstMap`, `etaleConstSheaf`, `etaleH1`, `instAddCommGroupEtaleH1`,
  `etaleSMulHom`, `etaleConstSheafSMul`, `instModuleEtaleH1`,
- `etaleMap`, `etaleEquiv`, `etaleSheafEquiv`, `etaleConstSheafPullbackHom`,
  `etaleConstSheafPullbackInv`, `etaleH1AutOfIso`, `isoPow`,
- `proEtConstObj`, `proEtConstMap`, `proEtConstSheaf`, `proEtConstSheafSMul`,
  `proEtConstSheafPullbackHom`, `proEtConstSheafPullbackInv`,
- `zmodPowCastHom`, `etaleConstCast`, `proEtConstCast`, `etaleH1Cast`,
- `ZModPowTower`, `ZModPowTower.lim`, `etaleH1Tower`, `proEtMilnorShortComplex`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor

universe u

/-! ## Section 1: Small Étale Constant Sheaves and `etaleH1` -/

/-- Abelian sheafification on `X.smallEtaleTopology` in universe `u + 1`. -/
instance (priority := 3000) instHasSheafifySmallEtaleU1 (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} := by
  have : EssentiallySmall.{u + 1} X.Etale := inferInstance
  exact GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u + 1, u, u + 1}
    X.smallEtaleTopology

/-- Abelian sheafification on `Scheme.ProEt.topology X` in universe `u + 1`. -/
instance (priority := 3000) instHasSheafifyProEtU1 (X : Scheme.{u}) :
    HasSheafify (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} := by
  have : EssentiallySmall.{u + 1} X.ProEt := inferInstance
  exact GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u + 1, u, u + 1}
    (Scheme.ProEt.topology X)

instance (priority := 3000) instWEqualsLocallyBijectiveSmallEtaleU1 (X : Scheme.{u}) :
    X.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1} := by
  have : EssentiallySmall.{u + 1} X.Etale := inferInstance
  have : ((equivSmallModel.{u + 1} X.Etale).inverse.inducedTopology
      X.smallEtaleTopology).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    CategoryTheory.smallSiteWEqualsLocallyBijective _
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, _, u + 1, _, u + 1}
    X.smallEtaleTopology

/-- Grothendieck abelian instance on `Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}`. -/
instance (priority := 3000) instIsGrothendieckAbelianSmallEtale (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}) := by
  have : EssentiallySmall.{u + 1} X.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall (Scheme.smallEtaleTopology X)
    AddCommGrpCat.{u + 1}

-- `HasExt.{u + 1}` on `Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}` is supplied directly
-- by `Stacks.EtaleCohomology.smallEtaleAbSheaf_hasExt` (imported from `CohomologyPullbackMap`).

/-- Direct `HasExt.{u + 1}` instance on `Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}`. -/
instance (priority := 3000) instHasExtProEtU1 (X : Scheme.{u}) :
    HasExt.{u + 1} (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :=
  CategoryTheory.IsGrothendieckAbelian.hasExt _

/-- Constant sheaf on the small étale site of `X` with values in `Ab`. -/
def etaleConstObj (X : Scheme.{u}) (A : AddCommGrpCat.{u + 1}) :
    Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1} :=
  (constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj A

/-- Functoriality of `etaleConstObj` in the coefficient group `A`. -/
def etaleConstMap (X : Scheme.{u}) {A B : AddCommGrpCat.{u + 1}} (g : A ⟶ B) :
    etaleConstObj X A ⟶ etaleConstObj X B :=
  (constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).map g

/-- Constant étale sheaf associated to a commutative ring `R`. -/
abbrev etaleConstSheaf (X : Scheme.{u}) (R : Type) [CommRing R] :
    Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1} :=
  etaleConstObj X (AddCommGrpCat.of (ULift.{u + 1, 0} R))

/-- First étale cohomology `H¹_ét(X, R)` with constant coefficients `R`. -/
def etaleH1 (X : Scheme.{u}) (R : Type) [CommRing R] : Type (u + 1) :=
  Sheaf.H.{u + 1} (etaleConstSheaf X R) 1

instance instAddCommGroupEtaleH1 (X : Scheme.{u}) (R : Type) [CommRing R] :
    AddCommGroup (etaleH1 X R) :=
  inferInstanceAs (AddCommGroup (Sheaf.H.{u + 1} (etaleConstSheaf X R) 1))

/-- Multiplication-by-`r` morphism on `ULift R` in `Ab`. -/
def etaleSMulHom (R : Type) [CommRing R] (r : R) :
    AddCommGrpCat.of (ULift.{u + 1, 0} R) ⟶ AddCommGrpCat.of (ULift.{u + 1, 0} R) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ⟨r * x.down⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [mul_add] }

/-- Multiplication-by-`r` endomorphism of the constant étale sheaf `R_X`. -/
def etaleConstSheafSMul (X : Scheme.{u}) (R : Type) [CommRing R] (r : R) :
    etaleConstSheaf X R ⟶ etaleConstSheaf X R :=
  etaleConstMap X (etaleSMulHom R r)

set_option backward.isDefEq.respectTransparency false in
instance instModuleEtaleH1 (X : Scheme.{u}) (R : Type) [CommRing R] :
    Module R (etaleH1 X R) :=
  { smul := fun r x => Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R r) 1 x
    one_smul := fun x => by
      have h1 : etaleConstSheafSMul X R 1 = 𝟙 _ := by
        dsimp [etaleConstSheafSMul, etaleConstMap, etaleConstObj]
        have hid : etaleSMulHom.{u} R 1 = 𝟙 _ :=
          AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => by ext; simp [etaleSMulHom])
        rw [hid]
        exact (constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).map_id _
      change Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R 1) 1 x = x
      rw [h1]; exact Sheaf.H.map_id_apply.{u + 1} x
    mul_smul := fun a b x => by
      have hm : etaleConstSheafSMul X R (a * b) =
          etaleConstSheafSMul X R b ≫ etaleConstSheafSMul X R a := by
        have hcomp : etaleSMulHom.{u} R (a * b) =
            etaleSMulHom.{u} R b ≫ etaleSMulHom.{u} R a :=
          AddCommGrpCat.hom_ext
            (AddMonoidHom.ext fun c => by ext; simp [etaleSMulHom, mul_assoc])
        exact (congrArg (etaleConstMap X) hcomp).trans
          ((constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).map_comp _ _)
      change Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R (a * b)) 1 x =
        Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R a) 1
          (Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R b) 1 x)
      rw [hm]; exact Sheaf.H.map_comp_apply.{u + 1} _ _ x
    smul_zero := fun r => (Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R r) 1).map_zero
    smul_add := fun r x y => (Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R r) 1).map_add x y
    add_smul := fun a b x => by
      have ha : etaleConstSheafSMul X R (a + b) =
          etaleConstSheafSMul X R a + etaleConstSheafSMul X R b := by
        dsimp [etaleConstSheafSMul, etaleConstMap, etaleConstObj]
        have hadd : etaleSMulHom.{u} R (a + b) =
            etaleSMulHom.{u} R a + etaleSMulHom.{u} R b :=
          AddCommGrpCat.hom_ext
            (AddMonoidHom.ext fun c => by ext; simp [etaleSMulHom, add_mul])
        rw [hadd]
        exact Functor.map_add (constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1})
      change Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R (a + b)) 1 x =
        Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R a) 1 x +
          Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R b) 1 x
      rw [ha]; exact Sheaf.H.map_add_apply.{u + 1} _ _ x
    zero_smul := fun x => by
      have hz : etaleConstSheafSMul X R 0 = 0 := by
        dsimp [etaleConstSheafSMul, etaleConstMap, etaleConstObj]
        have h0 : etaleSMulHom.{u} R 0 = 0 :=
          AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => by ext; simp [etaleSMulHom])
        rw [h0]
        exact (constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).map_zero _ _
      have hzz : etaleConstSheafSMul X R 0 + etaleConstSheafSMul X R 0 =
          etaleConstSheafSMul X R 0 := by
        rw [hz, zero_add]
      change Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R 0) 1 x = 0
      have h0 :=
        Sheaf.H.map_add_apply.{u + 1} (etaleConstSheafSMul X R 0) (etaleConstSheafSMul X R 0) x
      rw [hzz] at h0
      exact add_left_cancel (a := Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R 0) 1 x)
        (h0.symm.trans (add_zero _).symm) }

/-! ## Section 2: Functorial Action of Scheme Automorphisms on `etaleH1` -/

/-- Functor `X.Etale ⥤ Y.Etale` induced by an isomorphism `f : X ⟶ Y`. -/
def etaleMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : X.Etale ⥤ Y.Etale where
  obj U := @Scheme.Etale.mk Y U.left (U.hom ≫ f) inferInstance
  map {U V} g := MorphismProperty.Over.homMk g.left
    (by change g.left ≫ (V.hom ≫ f) = U.hom ≫ f; rw [← Category.assoc, MorphismProperty.Over.w g])
  map_id _ := MorphismProperty.Over.Hom.ext rfl
  map_comp _ _ := MorphismProperty.Over.Hom.ext rfl

/-- Equivalence `X.Etale ≌ Y.Etale` induced by `h : X ≅ Y`. -/
def etaleEquiv {X Y : Scheme.{u}} (h : X ≅ Y) : X.Etale ≌ Y.Etale where
  functor := etaleMap h.hom
  inverse := etaleMap h.inv
  unitIso := NatIso.ofComponents (fun U => MorphismProperty.Over.isoMk (Iso.refl _)
    (by change 𝟙 U.left ≫ ((U.hom ≫ h.hom) ≫ h.inv) = U.hom; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp; rfl))
  counitIso := NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk (Iso.refl _)
    (by change 𝟙 V.left ≫ V.hom = (V.hom ≫ h.inv) ≫ h.hom; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp; rfl))
  functor_unitIso_comp _ := MorphismProperty.Over.Hom.ext (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)

instance instFullEtaleMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (etaleMap f).Full :=
  (etaleEquiv (asIso f)).fullyFaithfulFunctor.full

instance instFaithfulEtaleMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (etaleMap f).Faithful :=
  (etaleEquiv (asIso f)).fullyFaithfulFunctor.faithful

instance instIsContinuousEtaleMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (etaleMap f).IsContinuous (Scheme.smallEtaleTopology X) (Scheme.smallEtaleTopology Y) := by
  let h := asIso f
  let unitInv (A : X.Etale) : (etaleMap h.inv).obj ((etaleMap f).obj A) ⟶ A :=
    MorphismProperty.Over.homMk (𝟙 A.left)
      (by change 𝟙 A.left ≫ A.hom = (A.hom ≫ f) ≫ h.inv; simp [h])
  let counitInv (B : Y.Etale) : B ⟶ (etaleMap f).obj ((etaleMap h.inv).obj B) :=
    MorphismProperty.Over.homMk (𝟙 B.left)
      (by change 𝟙 B.left ≫ (B.hom ≫ h.inv) ≫ f = B.hom; simp [h])
  have hcomp : CompatiblePreserving (Scheme.smallEtaleTopology Y) (etaleMap f) :=
    compatiblePreservingOfDownwardsClosed (Scheme.smallEtaleTopology Y) (etaleMap f)
      (fun {_ d} _ => ⟨(etaleMap h.inv).obj d, MorphismProperty.Over.isoMk (Iso.refl d.left)
        (by change 𝟙 d.left ≫ d.hom = (d.hom ≫ h.inv) ≫ f; simp [h])⟩)
  have hcov : CoverPreserving (Scheme.smallEtaleTopology X) (Scheme.smallEtaleTopology Y)
      (etaleMap f) := by
    refine ⟨fun {U S} hS => ?_⟩
    have hnat : ∀ {W A : X.Etale} (p : W ⟶ A),
        (etaleMap h.inv).map ((etaleMap f).map p) ≫ unitInv A = unitInv W ≫ p :=
      fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp; rfl)
    have hc : ∀ {B C : Y.Etale} (g : B ⟶ C),
        g ≫ counitInv C = counitInv B ≫ (etaleMap f).map ((etaleMap h.inv).map g) :=
      fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp; rfl)
    have htri : ∀ (A : X.Etale),
        counitInv ((etaleMap f).obj A) ≫ (etaleMap f).map (unitInv A) =
          𝟙 ((etaleMap f).obj A) :=
      fun _ => MorphismProperty.Over.Hom.ext (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)
    have hpush_id : ∀ {A : X.Etale} (T : Sieve A) {B : Y.Etale} (g : B ⟶ (etaleMap f).obj A),
        T.functorPushforward (etaleMap f) g ↔
          T ((etaleMap h.inv).map g ≫ unitInv A) := by
      intro A T B g
      constructor
      · rintro ⟨W, p, u, hp, rfl⟩
        rw [Functor.map_comp, Category.assoc, hnat p, ← Category.assoc]
        exact T.downward_closed hp _
      · intro hg
        refine ⟨(etaleMap h.inv).obj B, (etaleMap h.inv).map g ≫ unitInv A, counitInv B, hg, ?_⟩
        rw [Functor.map_comp, ← Category.assoc, ← hc g, Category.assoc, htri A, Category.comp_id]
    dsimp only [Scheme.smallEtaleTopology, Scheme.smallGrothendieckTopology,
      Functor.restrictedTopology] at hS ⊢
    induction hS with
    | of A R hR =>
      rw [← Sieve.generate_map_eq_functorPushforward]
      refine Precoverage.generate_mem_toGrothendieck ?_
      change (Sieve.generate (Presieve.map (Scheme.Etale.forget X) R)).functorPushforward
          (Over.forget X) ∈ Scheme.grothendieckTopology _ A.left at hR
      change (Sieve.generate (Presieve.map (Scheme.Etale.forget Y)
          (Presieve.map (etaleMap f) R))).functorPushforward (Over.forget Y) ∈
        Scheme.grothendieckTopology _ ((etaleMap f).obj A).left
      rw [← Sieve.generate_map_eq_functorPushforward] at hR ⊢
      have heq : Presieve.map (Over.forget Y)
            (Presieve.map (Scheme.Etale.forget Y) (Presieve.map (etaleMap f) R)) =
          Presieve.map (Over.forget X) (Presieve.map (Scheme.Etale.forget X) R) := by
        funext Z g; apply propext; constructor
        · intro h
          cases h with | of h1 => cases h1 with | of h2 => cases h2 with | of hq =>
            exact Presieve.map.of (Presieve.map.of hq)
        · intro h
          suffices ∀ (q : Z ⟶ (Over.forget X).obj ((Scheme.Etale.forget X).obj A)),
              Presieve.map (Over.forget X) (Presieve.map (Scheme.Etale.forget X) R) q →
              Presieve.map (Over.forget Y)
                (Presieve.map (Scheme.Etale.forget Y) (Presieve.map (etaleMap f) R)) q from
            this g h
          intro q hq0
          cases hq0 with | of h1 => cases h1 with | of hq =>
            exact Presieve.map.of (Presieve.map.of (Presieve.map.of hq))
      rw [heq]; exact hR
    | top => rw [Sieve.functorPushforward_top]; exact GrothendieckTopology.top_mem _ _
    | pullback A T hT B g ih =>
      have hpb : (T.pullback g).functorPushforward (etaleMap f) =
          (T.functorPushforward (etaleMap f)).pullback ((etaleMap f).map g) := by
        ext W q
        change (Sieve.functorPushforward (etaleMap f) (T.pullback g)) q ↔
          (Sieve.functorPushforward (etaleMap f) T) (q ≫ (etaleMap f).map g)
        rw [hpush_id (T.pullback g) q, hpush_id T (q ≫ (etaleMap f).map g),
          Functor.map_comp, Category.assoc, hnat g, ← Category.assoc]
        rfl
      rw [hpb]; exact GrothendieckTopology.pullback_stable _ _ ih
    | transitive A R T hR hT ihR ihT =>
      refine GrothendieckTopology.transitive _ ihR _ ?_
      intro B g hg; obtain ⟨W, p, u, hp, rfl⟩ := hg
      have hpb : (T.pullback p).functorPushforward (etaleMap f) =
          (T.functorPushforward (etaleMap f)).pullback ((etaleMap f).map p) := by
        ext Z q
        change (Sieve.functorPushforward (etaleMap f) (T.pullback p)) q ↔
          (Sieve.functorPushforward (etaleMap f) T) (q ≫ (etaleMap f).map p)
        rw [hpush_id (T.pullback p) q, hpush_id T (q ≫ (etaleMap f).map p),
          Functor.map_comp, Category.assoc, hnat p, ← Category.assoc]
        rfl
      have hstep : (T.functorPushforward (etaleMap f)).pullback ((etaleMap f).map p) ∈ _ :=
        hpb ▸ ihT hp
      change (T.functorPushforward (etaleMap f)).pullback (u ≫ (etaleMap f).map p) ∈ _
      rw [Sieve.pullback_comp]; exact GrothendieckTopology.pullback_stable _ u hstep
  exact Functor.isContinuous_of_coverPreserving hcomp hcov

instance instIsContinuousEtaleMapComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso f] [IsIso g] :
    (etaleMap f ⋙ etaleMap g).IsContinuous (Scheme.smallEtaleTopology X)
      (Scheme.smallEtaleTopology Z) :=
  Functor.isContinuous_comp (etaleMap f) (etaleMap g)
    (Scheme.smallEtaleTopology X) (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology Z)

/-- Natural isomorphism `etaleMap h.inv ⋙ etaleMap h.hom ≅ 𝟭 X.Etale`. -/
def etaleMapInvCompIso {X : Scheme.{u}} (h : X ≅ X) :
    etaleMap h.inv ⋙ etaleMap h.hom ≅ 𝟭 X.Etale :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (Iso.refl U.left)
      (by change 𝟙 U.left ≫ U.hom = (U.hom ≫ h.inv) ≫ h.hom; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp; rfl))

set_option backward.isDefEq.respectTransparency.types false in
/-- Auto-equivalence of étale abelian sheaves on `X` induced by `h : X ≅ X`. -/
def etaleSheafEquiv {X : Scheme.{u}} (h : X ≅ X) :
    Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1} ≌
      Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1} where
  functor := (etaleMap h.hom).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (Scheme.smallEtaleTopology X) (Scheme.smallEtaleTopology X)
  inverse := (etaleMap h.inv).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (Scheme.smallEtaleTopology X) (Scheme.smallEtaleTopology X)
  unitIso :=
    (Functor.sheafPushforwardContinuousId' (eF'' := etaleMapInvCompIso h)
      AddCommGrpCat.{u + 1} (Scheme.smallEtaleTopology X)).symm ≪≫
      (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm
  counitIso :=
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _) ≪≫
      Functor.sheafPushforwardContinuousId' (eF'' := etaleMapInvCompIso h.symm)
        AddCommGrpCat.{u + 1} (Scheme.smallEtaleTopology X)
  functor_unitIso_comp F := by
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U
    have hmor : (etaleMap h.hom).map ((etaleMapInvCompIso h.symm).inv.app U.unop) ≫
        (etaleMapInvCompIso h).hom.app ((etaleMap h.hom).obj U.unop) =
        𝟙 ((etaleMap h.hom).obj U.unop) :=
      MorphismProperty.Over.Hom.ext (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)
    change F.obj.map ((etaleMapInvCompIso h).hom.app ((etaleMap h.hom).obj U.unop)).op ≫
        F.obj.map ((etaleMap h.hom).map ((etaleMapInvCompIso h.symm).inv.app U.unop)).op =
      𝟙 (F.obj.obj (op ((etaleMap h.hom).obj U.unop)))
    rw [← Functor.map_comp, ← op_comp, hmor]; exact F.obj.map_id _

instance instAdditiveEtaleSheafEquiv {X : Scheme.{u}} (h : X ≅ X) :
    (etaleSheafEquiv h).functor.Additive where
  map_add := by intros; ext1; rfl

instance instIsEquivalenceEtaleSheafEquiv {X : Scheme.{u}} (h : X ≅ X) :
    (etaleSheafEquiv h).functor.IsEquivalence :=
  (etaleSheafEquiv h).isEquivalence_functor

/-- Terminal object `id : X → X` of `X.Etale`. -/
def etaleTerminal (X : Scheme.{u}) : X.Etale :=
  @Scheme.Etale.mk X X (𝟙 X) inferInstance

/-- Proof that `etaleTerminal X` is terminal in `X.Etale`. -/
def isTerminal_etaleTerminal (X : Scheme.{u}) : Limits.IsTerminal (etaleTerminal X) :=
  Limits.IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom (by change U.hom ≫ 𝟙 X = U.hom; simp))
    (fun U m => MorphismProperty.Over.Hom.ext (by
      have hw := MorphismProperty.Over.w m; erw [Category.comp_id] at hw; exact hw))

/-- Canonical pullback comparison `A_X ⟶ (etaleSheafEquiv k).functor.obj A_X`. -/
def etaleConstSheafPullbackHom {X : Scheme.{u}} (k : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    etaleConstObj X A ⟶ (etaleSheafEquiv k).functor.obj (etaleConstObj X A) :=
  let hT := isTerminal_etaleTerminal X
  let adj := constantSheafAdj (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1} hT
  let constA := etaleConstObj X A
  (adj.homEquiv A ((etaleSheafEquiv k).functor.obj constA)).symm
    (adj.unit.app A ≫ constA.obj.map (hT.from ((etaleMap k.hom).obj (etaleTerminal X))).op)

/-- Inverse comparison `(etaleSheafEquiv h).functor.obj A_X ⟶ A_X`. -/
def etaleConstSheafPullbackInv {X : Scheme.{u}} (h : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    (etaleSheafEquiv h).functor.obj (etaleConstObj X A) ⟶ etaleConstObj X A :=
  (etaleSheafEquiv h).functor.map (etaleConstSheafPullbackHom h.symm A) ≫
    (etaleSheafEquiv h).counitIso.hom.app (etaleConstObj X A)

set_option backward.isDefEq.respectTransparency false in
/-- `R`-linear endomorphism of `etaleH1 X R` induced by a scheme automorphism `h : X ≅ X`. -/
def etaleH1AutOfIso (X : Scheme.{u}) (R : Type) [CommRing R] (h : X ≅ X) :
    etaleH1 X R →ₗ[R] etaleH1 X R :=
  let Φ := (etaleSheafEquiv h).functor
  let constZ := (constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1, 0} ℤ))
  let F := etaleConstSheaf X R
  let homZ : constZ ⟶ Φ.obj constZ :=
    etaleConstSheafPullbackHom h (AddCommGrpCat.of (ULift.{u + 1, 0} ℤ))
  let invF : Φ.obj F ⟶ F :=
    etaleConstSheafPullbackInv h (AddCommGrpCat.of (ULift.{u + 1, 0} R))
  let f : etaleH1 X R →+ etaleH1 X R :=
    { toFun := fun e =>
        let e' : Abelian.Ext.{u + 1} constZ F 1 := e
        show etaleH1 X R from
          ((Abelian.Ext.mk₀.{u + 1} homZ).comp (Φ.mapExtAddHom.{u + 1} constZ F 1 e') (zero_add 1)).comp
            (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1)
      map_zero' := by
        change ((Abelian.Ext.mk₀.{u + 1} homZ).comp (Φ.mapExtAddHom.{u + 1} constZ F 1 0) (zero_add 1)).comp
          (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1) = (0 : Abelian.Ext.{u + 1} constZ F 1)
        simp only [map_zero, Abelian.Ext.comp_zero, Abelian.Ext.zero_comp]
      map_add' := fun x y => by
        let x' : Abelian.Ext.{u + 1} constZ F 1 := x
        let y' : Abelian.Ext.{u + 1} constZ F 1 := y
        change ((Abelian.Ext.mk₀.{u + 1} homZ).comp
            (Φ.mapExtAddHom.{u + 1} constZ F 1 (x' + y')) (zero_add 1)).comp
            (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1) =
          ((Abelian.Ext.mk₀.{u + 1} homZ).comp (Φ.mapExtAddHom.{u + 1} constZ F 1 x') (zero_add 1)).comp
            (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1) +
          ((Abelian.Ext.mk₀.{u + 1} homZ).comp (Φ.mapExtAddHom.{u + 1} constZ F 1 y') (zero_add 1)).comp
            (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1)
        simp only [map_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp] }
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun c (x0 : etaleH1 X R) => by
      let x : Abelian.Ext.{u + 1} constZ F 1 := x0
      change (((Abelian.Ext.mk₀.{u + 1} homZ).comp
          (Φ.mapExtAddHom.{u + 1} constZ F 1 (Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R c) 1 x))
            (zero_add 1)).comp
          (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1)) =
        Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R c) 1
          (((Abelian.Ext.mk₀.{u + 1} homZ).comp (Φ.mapExtAddHom.{u + 1} constZ F 1 x) (zero_add 1)).comp
            (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1))
      have hcomm : Φ.map (etaleConstSheafSMul X R c) ≫ invF =
          invF ≫ etaleConstSheafSMul X R c := by
        let hT := isTerminal_etaleTerminal X
        let adj := constantSheafAdj (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1} hT
        let gc := etaleSMulHom.{u} R c
        have hnat_hom : etaleConstSheafSMul X R c ≫ etaleConstSheafPullbackHom h.symm _ =
            etaleConstSheafPullbackHom h.symm _ ≫
              (etaleSheafEquiv h).inverse.map (etaleConstSheafSMul X R c) := by
          apply (adj.homEquiv _ _).injective
          erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
          let A_R := AddCommGrpCat.of (ULift.{u + 1, 0} R)
          have h1 : adj.unit.app A_R ≫
              (etaleConstSheafPullbackHom h.symm _).hom.app (op (etaleTerminal X)) =
            adj.unit.app A_R ≫
              F.obj.map (hT.from ((etaleMap h.inv).obj (etaleTerminal X))).op :=
            (adj.homEquiv _ _).right_inv _
          have hunit_nat := adj.unit.naturality gc
          have hnat_map := (etaleConstSheafSMul X R c).hom.naturality
            (hT.from ((etaleMap h.inv).obj (etaleTerminal X))).op
          change adj.unit.app A_R ≫
              (etaleConstSheafSMul X R c).hom.app (op (etaleTerminal X)) ≫
              (etaleConstSheafPullbackHom h.symm _).hom.app (op (etaleTerminal X)) =
            adj.unit.app A_R ≫
              (etaleConstSheafPullbackHom h.symm _).hom.app (op (etaleTerminal X)) ≫
              (etaleConstSheafSMul X R c).hom.app
                (op ((etaleMap h.inv).obj (etaleTerminal X)))
          have hs_l : adj.unit.app A_R ≫
                (etaleConstSheafSMul X R c).hom.app (op (etaleTerminal X)) =
              gc ≫ adj.unit.app A_R := hunit_nat.symm
          have hs_r : gc ≫ adj.unit.app A_R =
              adj.unit.app A_R ≫
                (etaleConstSheafSMul X R c).hom.app (op (etaleTerminal X)) :=
            hunit_nat
          erw [← Category.assoc, hs_l, Category.assoc, h1, ← Category.assoc, hs_r,
            Category.assoc, ← hnat_map, ← Category.assoc, ← h1, Category.assoc]
        let g_pull : F ⟶ (etaleSheafEquiv h).inverse.obj F :=
          etaleConstSheafPullbackHom h.symm _
        have hnat_hom' : etaleConstSheafSMul X R c ≫ g_pull =
            g_pull ≫ (etaleSheafEquiv h).inverse.map (etaleConstSheafSMul X R c) := hnat_hom
        have hinv_eq : invF = Φ.map g_pull ≫ (etaleSheafEquiv h).counitIso.hom.app F := rfl
        have hnat_counit :=
          (etaleSheafEquiv h).counitIso.hom.naturality (etaleConstSheafSMul X R c)
        dsimp only [Functor.comp_map, Functor.id_map] at hnat_counit
        rw [hinv_eq]
        calc Φ.map (etaleConstSheafSMul X R c) ≫
              (Φ.map g_pull ≫ (etaleSheafEquiv h).counitIso.hom.app F)
            = Φ.map (etaleConstSheafSMul X R c ≫ g_pull) ≫
                (etaleSheafEquiv h).counitIso.hom.app F := by
                rw [← Category.assoc, ← Functor.map_comp]
          _ = Φ.map (g_pull ≫ (etaleSheafEquiv h).inverse.map (etaleConstSheafSMul X R c)) ≫
                (etaleSheafEquiv h).counitIso.hom.app F := by rw [hnat_hom']
          _ = Φ.map g_pull ≫
                (Φ.map ((etaleSheafEquiv h).inverse.map (etaleConstSheafSMul X R c)) ≫
                  (etaleSheafEquiv h).counitIso.hom.app F) := by
                rw [Functor.map_comp, Category.assoc]
          _ = (Φ.map g_pull ≫ (etaleSheafEquiv h).counitIso.hom.app F) ≫
                etaleConstSheafSMul X R c := by rw [hnat_counit, Category.assoc]
      have h_map_apply : ∀ (y : Abelian.Ext.{u + 1} constZ F 1),
          Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R c) 1 y =
            y.comp (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafSMul X R c)) (add_zero 1) :=
        fun y => Sheaf.H.map_apply.{u + 1} (etaleConstSheafSMul X R c) y
      have hlhs1 : Φ.mapExtAddHom.{u + 1} constZ F 1
            (Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R c) 1 x) =
          (x.mapExactFunctor Φ).comp
            (Abelian.Ext.mk₀.{u + 1} (Φ.map (etaleConstSheafSMul X R c))) (add_zero 1) := by
        rw [h_map_apply x, Functor.mapExtAddHom_apply,
          Abelian.Ext.mapExactFunctor_comp _ _ _ (add_zero 1), Abelian.Ext.mapExactFunctor_mk₀]
      have hrhs1 : Sheaf.H.map.{u + 1} (etaleConstSheafSMul X R c) 1
            (((Abelian.Ext.mk₀.{u + 1} homZ).comp (Φ.mapExtAddHom.{u + 1} constZ F 1 x) (zero_add 1)).comp
              (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1)) =
          (((Abelian.Ext.mk₀.{u + 1} homZ).comp (x.mapExactFunctor Φ) (zero_add 1)).comp
            (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1)).comp
            (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafSMul X R c)) (add_zero 1) := by
        rw [h_map_apply _, Functor.mapExtAddHom_apply]
      rw [hlhs1, hrhs1]
      calc ((Abelian.Ext.mk₀.{u + 1} homZ).comp
              ((x.mapExactFunctor Φ).comp
                (Abelian.Ext.mk₀.{u + 1} (Φ.map (etaleConstSheafSMul X R c)))
                (add_zero 1)) (zero_add 1)).comp (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1)
        _ = (Abelian.Ext.mk₀.{u + 1} homZ).comp
              (((x.mapExactFunctor Φ).comp
                (Abelian.Ext.mk₀.{u + 1} (Φ.map (etaleConstSheafSMul X R c)))
                (add_zero 1)).comp (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1)) (zero_add 1) :=
              Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (by omega)
        _ = (Abelian.Ext.mk₀.{u + 1} homZ).comp
              ((x.mapExactFunctor Φ).comp
                ((Abelian.Ext.mk₀.{u + 1} (Φ.map (etaleConstSheafSMul X R c))).comp
                  (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 0)) (add_zero 1)) (zero_add 1) := by
              rw [Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (by omega)]
        _ = (Abelian.Ext.mk₀.{u + 1} homZ).comp
              ((x.mapExactFunctor Φ).comp
                ((Abelian.Ext.mk₀.{u + 1} invF).comp
                  (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafSMul X R c)) (add_zero 0)) (add_zero 1))
                (zero_add 1) := by
              rw [Abelian.Ext.mk₀_comp_mk₀, hcomm, ← Abelian.Ext.mk₀_comp_mk₀]
        _ = (Abelian.Ext.mk₀.{u + 1} homZ).comp
              (((x.mapExactFunctor Φ).comp (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1)).comp
                (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafSMul X R c)) (add_zero 1)) (zero_add 1) := by
              rw [← Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (by omega)]
        _ = (((Abelian.Ext.mk₀.{u + 1} homZ).comp (x.mapExactFunctor Φ) (zero_add 1)).comp
              (Abelian.Ext.mk₀.{u + 1} invF) (add_zero 1)).comp
              (Abelian.Ext.mk₀.{u + 1} (etaleConstSheafSMul X R c)) (add_zero 1) := by
              rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (by omega)]
              congr 1
              exact (Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (by omega)).symm }

/-- Iterate of an automorphism `φ : X ≅ X`. -/
def isoPow {C : Type*} [Category C] {X : C} (φ : X ≅ X) : ℕ → (X ≅ X)
  | 0 => Iso.refl X
  | n + 1 => φ ≪≫ isoPow φ n

/-! ## Section 3: Pro-Étale Constant Sheaves, Towers, and Milnor Short Complex -/

/-- Constant sheaf on the pro-étale site of `X`. -/
def proEtConstObj (X : Scheme.{u}) (A : AddCommGrpCat.{u + 1}) :
    Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
  (constantSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).obj A

/-- Functoriality of `proEtConstObj` in `A`. -/
def proEtConstMap (X : Scheme.{u}) {A B : AddCommGrpCat.{u + 1}} (g : A ⟶ B) :
    proEtConstObj X A ⟶ proEtConstObj X B :=
  (constantSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).map g

/-- Constant pro-étale sheaf associated to a commutative ring `R`. -/
abbrev proEtConstSheaf (X : Scheme.{u}) (R : Type) [CommRing R] :
    Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
  proEtConstObj X (AddCommGrpCat.of (ULift.{u + 1, 0} R))

/-- Multiplication-by-`r` endomorphism of `proEtConstSheaf X R`. -/
def proEtConstSheafSMul (X : Scheme.{u}) (R : Type) [CommRing R] (r : R) :
    proEtConstSheaf X R ⟶ proEtConstSheaf X R :=
  proEtConstMap X (etaleSMulHom R r)

/-- Pullback comparison morphism on pro-étale constant sheaves. -/
def proEtConstSheafPullbackHom {X : Scheme.{u}} (k : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    proEtConstObj X A ⟶ (proEtSheafEquiv k).functor.obj (proEtConstObj X A) :=
  let hT := isTerminal_proEtTerminal X
  let adj := constantSheafAdj (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} hT
  let constA := proEtConstObj X A
  (adj.homEquiv A ((proEtSheafEquiv k).functor.obj constA)).symm
    (adj.unit.app A ≫ constA.obj.map (hT.from ((proEtMap k.hom).obj (proEtTerminal X))).op)

/-- Inverse pullback comparison morphism on pro-étale constant sheaves. -/
def proEtConstSheafPullbackInv {X : Scheme.{u}} (h : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    (proEtSheafEquiv h).functor.obj (proEtConstObj X A) ⟶ proEtConstObj X A :=
  (proEtSheafEquiv h).functor.map (proEtConstSheafPullbackHom h.symm A) ≫
    (proEtSheafEquiv h).counitIso.hom.app (proEtConstObj X A)

/-- Canonical reduction morphism `ZMod (ℓ ^ (n + 1)) ⟶ ZMod (ℓ ^ n)` in `Ab`. -/
def zmodPowCastHom (ℓ n : ℕ) :
    AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ (n + 1)))) ⟶
      AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ n))) :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ⟨ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) x.down⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [map_add] }

/-- Reduction morphism on constant étale sheaves `ℤ/ℓ^{n+1} ⟶ ℤ/ℓ^n`. -/
def etaleConstCast (X : Scheme.{u}) (ℓ n : ℕ) :
    etaleConstSheaf X (ZMod (ℓ ^ (n + 1))) ⟶ etaleConstSheaf X (ZMod (ℓ ^ n)) :=
  etaleConstMap X (zmodPowCastHom.{u} ℓ n)

/-- Reduction morphism on constant pro-étale sheaves `ℤ/ℓ^{n+1} ⟶ ℤ/ℓ^n`. -/
def proEtConstCast (X : Scheme.{u}) (ℓ n : ℕ) :
    proEtConstSheaf X (ZMod (ℓ ^ (n + 1))) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n)) :=
  proEtConstMap X (zmodPowCastHom.{u} ℓ n)

/-- Reduction map `H¹_ét(X, ℤ/ℓ^{n+1}) →+ H¹_ét(X, ℤ/ℓ^n)`. -/
def etaleH1Cast (X : Scheme.{u}) (ℓ n : ℕ) :
    etaleH1 X (ZMod (ℓ ^ (n + 1))) →+ etaleH1 X (ZMod (ℓ ^ n)) :=
  Sheaf.H.map.{u + 1} (etaleConstCast X ℓ n) 1

/-- Inverse system of `ℤ/ℓ^n`-modules with compatible transition maps. -/
structure ZModPowTower (ℓ : ℕ) where
  M : ℕ → Type*
  addCommGroup : ∀ n, AddCommGroup (M n)
  module : ∀ n, Module (ZMod (ℓ ^ n)) (M n)
  π : ∀ n, M (n + 1) →+ M n
  π_smul : ∀ n (c : ZMod (ℓ ^ (n + 1))) (x : M (n + 1)),
    π n (c • x) =
      (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) c • π n x

instance instAddCommGroupZModPowTowerM {ℓ : ℕ} (S : ZModPowTower ℓ) (n : ℕ) :
    AddCommGroup (S.M n) :=
  S.addCommGroup n

instance instModuleZModPowTowerM {ℓ : ℕ} (S : ZModPowTower ℓ) (n : ℕ) :
    Module (ZMod (ℓ ^ n)) (S.M n) :=
  S.module n

/-- Inverse limit `lim_n S.M n` of a `ZModPowTower ℓ`. -/
abbrev ZModPowTower.lim {ℓ : ℕ} (S : ZModPowTower ℓ) : Type _ :=
  { x : ∀ n : ℕ, S.M n // ∀ n : ℕ, S.π n (x (n + 1)) = x n }

instance instAddCommGroupZModPowTowerLim {ℓ : ℕ} (S : ZModPowTower ℓ) :
    AddCommGroup S.lim where
  add x y := ⟨fun n => x.1 n + y.1 n, fun n => by rw [map_add, x.2 n, y.2 n]⟩
  zero := ⟨fun _ => 0, fun n => map_zero (S.π n)⟩
  neg x := ⟨fun n => -x.1 n, fun n => by rw [map_neg, x.2 n]⟩
  sub x y := ⟨fun n => x.1 n - y.1 n, fun n => by rw [map_sub, x.2 n, y.2 n]⟩
  add_assoc x y z := Subtype.ext (funext fun n => add_assoc _ _ _)
  zero_add x := Subtype.ext (funext fun n => zero_add _)
  add_zero x := Subtype.ext (funext fun n => add_zero _)
  neg_add_cancel x := Subtype.ext (funext fun n => neg_add_cancel _)
  add_comm x y := Subtype.ext (funext fun n => add_comm _ _)
  sub_eq_add_neg x y := Subtype.ext (funext fun n => sub_eq_add_neg _ _)
  nsmul k x := ⟨fun n => k • x.1 n, fun n => by rw [map_nsmul, x.2 n]⟩
  nsmul_zero x := Subtype.ext (funext fun n => zero_nsmul _)
  nsmul_succ k x := Subtype.ext (funext fun n => succ_nsmul _ _)
  zsmul k x := ⟨fun n => k • x.1 n, fun n => by rw [map_zsmul, x.2 n]⟩
  zsmul_zero' x := Subtype.ext (funext fun n => zero_zsmul _)
  zsmul_succ' k x := Subtype.ext (funext fun n => by
    change ((k : ℤ) + 1) • x.1 n = (k : ℤ) • x.1 n + x.1 n
    rw [add_zsmul, one_zsmul])
  zsmul_neg' k x := Subtype.ext (funext fun n => by
    change (Int.negSucc k) • x.1 n = -(((k + 1 : ℕ) : ℤ) • x.1 n)
    rw [Int.negSucc_eq, neg_zsmul]
    norm_cast)

instance instModuleZModPowTowerLim {ℓ : ℕ} [Fact ℓ.Prime] (S : ZModPowTower ℓ) :
    Module ℤ_[ℓ] S.lim where
  smul c x := ⟨fun n => (PadicInt.toZModPow n c) • x.1 n, fun n => by
    have h := congrArg (fun f : ℤ_[ℓ] →+* ZMod (ℓ ^ n) => f c)
      (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n))
    dsimp at h
    rw [S.π_smul, x.2 n]
    congr 1⟩
  one_smul x := Subtype.ext (funext fun n => by
    change (PadicInt.toZModPow n 1) • x.1 n = x.1 n
    simp [map_one, one_smul])
  mul_smul a b x := Subtype.ext (funext fun n => by
    change (PadicInt.toZModPow n (a * b)) • x.1 n =
      (PadicInt.toZModPow n a) • ((PadicInt.toZModPow n b) • x.1 n)
    simp [map_mul, mul_smul])
  smul_zero a := Subtype.ext (funext fun n => smul_zero _)
  smul_add a x y := Subtype.ext (funext fun n => smul_add _ _ _)
  add_smul a b x := Subtype.ext (funext fun n => by
    change (PadicInt.toZModPow n (a + b)) • x.1 n =
      (PadicInt.toZModPow n a) • x.1 n + (PadicInt.toZModPow n b) • x.1 n
    simp [map_add, add_smul])
  zero_smul x := Subtype.ext (funext fun n => by
    change (PadicInt.toZModPow n 0) • x.1 n = 0
    simp [map_zero, zero_smul])

set_option backward.isDefEq.respectTransparency false in
/-- The inverse system `n ↦ H¹_ét(X, ℤ/ℓ^n)`. -/
def etaleH1Tower (X : Scheme.{u}) (ℓ : ℕ) : ZModPowTower ℓ where
  M n := etaleH1 X (ZMod (ℓ ^ n))
  addCommGroup n := instAddCommGroupEtaleH1 X (ZMod (ℓ ^ n))
  module n := instModuleEtaleH1 X (ZMod (ℓ ^ n))
  π n := etaleH1Cast X ℓ n
  π_smul n c x := by
    let x' : (etaleConstSheaf X (ZMod (ℓ ^ (n + 1)))).H.{u + 1} 1 := x
    change Sheaf.H.map.{u + 1} (etaleConstCast X ℓ n) 1
        (Sheaf.H.map.{u + 1} (etaleConstSheafSMul X (ZMod (ℓ ^ (n + 1))) c) 1 x') =
      Sheaf.H.map.{u + 1} (etaleConstSheafSMul X (ZMod (ℓ ^ n))
          (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) c)) 1
        (Sheaf.H.map.{u + 1} (etaleConstCast X ℓ n) 1 x')
    rw [← Sheaf.H.map_comp_apply.{u + 1}, ← Sheaf.H.map_comp_apply.{u + 1}]
    refine congrArg (fun (f : etaleConstSheaf X (ZMod (ℓ ^ (n + 1))) ⟶
        etaleConstSheaf X (ZMod (ℓ ^ n))) => Sheaf.H.map.{u + 1} f 1 x') ?_
    let F := constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}
    have hmap : F.map (etaleSMulHom.{u} (ZMod (ℓ ^ (n + 1))) c ≫ zmodPowCastHom.{u} ℓ n) =
        F.map (zmodPowCastHom.{u} ℓ n ≫ etaleSMulHom.{u} (ZMod (ℓ ^ n))
          (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) c)) := by
      congr 1
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro a
      ext
      exact map_mul (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) c a.down
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    exact hmap

/-- The Milnor short complex `0 → ℤ_ℓ → ∏_n (ℤ/ℓ^n) → ∏_n (ℤ/ℓ^n) → 0` on `X.ProEt`. -/
def proEtMilnorShortComplex (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
    (red : ∀ n : ℕ,
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n)))
    (hcompat : ∀ n : ℕ, red (n + 1) ≫ proEtConstCast X ℓ n = red n) :
    ShortComplex (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :=
  ShortComplex.mk
    (Limits.Pi.lift red)
    (Limits.Pi.lift fun n : ℕ =>
      Limits.Pi.π (fun m => proEtConstSheaf X (ZMod (ℓ ^ m))) n -
        Limits.Pi.π (fun m => proEtConstSheaf X (ZMod (ℓ ^ m))) (n + 1) ≫
          proEtConstCast X ℓ n)
    (by
      apply Limits.Pi.hom_ext
      intro n
      simp [Preadditive.comp_sub, Category.assoc, hcompat n])

end SimplyBranched.Conductors.DDMM
