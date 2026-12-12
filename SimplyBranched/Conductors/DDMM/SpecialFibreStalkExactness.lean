/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormalization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSiteBaseChangeComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FinitePushforwardStalk.DirectSum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkExactnessCriterion
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.CategoryTheory.Sites.Point.ConstantSheafFiber

/-!
# Stalk Exactness of the Normalization Sequence

This file proves `normShortComplexObj_shortExact`: for every semistable model
`M : SemistableModel p L H` and abelian group `A : AddCommGrpCat.{u + 1}`, the normalization
short complex `0 → A_{X₀} → ⨁_{v : V} (ν_v)_* A_{C_v} → ⨁_{e : E} (i_e)_* A_{Spec k̄} → 0`
is short exact on `M.specialFibre.smallEtaleTopology` (verified on geometric stalks via
`exact_iff_etaleStalk_exact` and `stalkPushforwardIsoDirectSum`).
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-! ## Section 0: Bounded Small-Étale Sheafification, Additivity, and Comparison Helpers -/

/-- Abelian sheafification on the bounded small étale site `SmallEtale.topology B S hS` in
universe `u + 1`. -/
instance (priority := 3000) instHasSheafifyBoundedSmallEtaleU1
    (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasSheafify (SmallEtale.topology B S hS) AddCommGrpCat.{u + 1} := by
  have : EssentiallySmall.{u + 1} (SmallEtale B S hS) := inferInstance
  exact GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u + 1, u, u + 1}
    (SmallEtale.topology B S hS)

instance (priority := 3000) instWEqualsLocallyBijectiveBoundedSmallEtaleU1
    (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    (SmallEtale.topology B S hS).WEqualsLocallyBijective AddCommGrpCat.{u + 1} := by
  have : EssentiallySmall.{u + 1} (SmallEtale B S hS) := inferInstance
  have : ((equivSmallModel.{u + 1} (SmallEtale B S hS)).inverse.inducedTopology
      (SmallEtale.topology B S hS)).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    CategoryTheory.smallSiteWEqualsLocallyBijective _
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, _, u + 1, _, u + 1}
    (SmallEtale.topology B S hS)

private instance instAdditiveSmallEtaleSheafEquivInv (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    (SmallEtale.sheafEquiv B S hS AddCommGrpCat.{u + 1}).inverse.Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl

set_option backward.isDefEq.respectTransparency false in
private instance instAdditiveEtaleStalkFunctor (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (s : GeometricPoint S) :
    (sheafToPresheaf (SmallEtale.topology B S hS) AddCommGrpCat.{u + 1} ⋙
      etaleStalkPresheafFunctor B S hS s AddCommGrpCat.{u + 1}).Additive where
  map_add {F G α β} := by
    apply colimit.hom_ext; intro U
    change colimit.ι _ U ≫ colim.map _ = colimit.ι _ U ≫ (colim.map _ + colim.map _)
    rw [Preadditive.comp_add, colimit.ι_map, colimit.ι_map, colimit.ι_map, ← Preadditive.add_comp]
    rfl

private lemma etaleStalkMap_comp (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (s : GeometricPoint S) {F G H : Sheaf (SmallEtale.topology B S hS) AddCommGrpCat.{u + 1}}
    (α : F ⟶ G) (β : G ⟶ H) :
    etaleStalkMap B S hS s (α ≫ β) =
      etaleStalkMap B S hS s α ≫ etaleStalkMap B S hS s β := by
  change colim.map (Functor.whiskerLeft _ (α.hom ≫ β.hom)) =
    colim.map (Functor.whiskerLeft _ α.hom) ≫ colim.map (Functor.whiskerLeft _ β.hom)
  rw [Functor.whiskerLeft_comp, colim.map_comp]

private lemma etaleStalkMap_ι (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (s : GeometricPoint S) {F G : Sheaf (SmallEtale.topology B S hS) AddCommGrpCat.{u + 1}}
    (α : F ⟶ G) (U : (geometricPointFiber B S hS s).Elements) :
    colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙ F.obj) (op U) ≫
        etaleStalkMap B S hS s α =
      α.hom.app (op U.1) ≫
        colimit.ι ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙ G.obj) (op U) :=
  colimit.ι_map _ (op U)

private lemma constantSheafAdj_unit_app_u1 {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u + 1}] {T : C} (hT : IsTerminal T)
    (A : AddCommGrpCat.{u + 1}) :
    (constantSheafAdj J AddCommGrpCat.{u + 1} hT).unit.app A =
      (toSheafify J ((Functor.const _).obj A)).app (op T) := by
  change ((constantPresheafAdj AddCommGrpCat.{u + 1} hT).comp
    (sheafificationAdjunction J AddCommGrpCat.{u + 1})).unit.app A = _
  rw [Adjunction.comp_unit_app, constantPresheafAdj_unit_app, Category.id_comp]; rfl

private lemma etaleConstObj_map_toSheafify {X : Scheme.{u}} (A : AddCommGrpCat.{u + 1})
    {U V : X.Etale} (g : V ⟶ U) (a : A) :
    (etaleConstObj X A).obj.map g.op
        ((toSheafify X.smallEtaleTopology ((Functor.const _).obj A)).app (op U) a) =
      (toSheafify X.smallEtaleTopology ((Functor.const _).obj A)).app (op V) a := by
  have h := (toSheafify X.smallEtaleTopology ((Functor.const _).obj A)).naturality g.op
  simp only [Functor.const_obj_map] at h
  exact ((ConcreteCategory.congr_hom h a).trans (ConcreteCategory.comp_apply _ _ a)).symm

private lemma boundedConstSheaf_map_toSheafify (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (A : AddCommGrpCat.{u + 1})
    {U V : SmallEtale B S hS} (g : V ⟶ U) (a : A) :
    ((constantSheaf (SmallEtale.topology B S hS) AddCommGrpCat.{u + 1}).obj A).obj.map g.op
        ((toSheafify (SmallEtale.topology B S hS) ((Functor.const _).obj A)).app (op U) a) =
      (toSheafify (SmallEtale.topology B S hS) ((Functor.const _).obj A)).app (op V) a := by
  have h := (toSheafify (SmallEtale.topology B S hS) ((Functor.const _).obj A)).naturality g.op
  simp only [Functor.const_obj_map] at h
  exact ((ConcreteCategory.congr_hom h a).trans (ConcreteCategory.comp_apply _ _ a)).symm

private lemma toEtaleSitePushforwardBaseChangeIso_hom_app_app' (B : BigEtaleSite.{u})
    {S T : B.Scheme} (f : T ⟶ S) (M : Sheaf T.obj.smallEtaleTopology AddCommGrpCat.{u + 1})
    (V : SmallEtale B S.obj S.property) :
    ((SmallEtale.toEtaleSitePushforwardBaseChangeIso B f AddCommGrpCat.{u + 1}).hom.app M).hom.app
        (op V) =
      M.obj.map ((SmallEtale.toEtaleSiteBaseChangeIso B f).hom.app V).op := by
  let JS := SmallEtale.topology B S.obj S.property; let JT := SmallEtale.topology B T.obj T.property
  have _ : (Stacks.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)).IsContinuous
      S.obj.smallEtaleTopology T.obj.smallEtaleTopology :=
    Stacks.EtaleCohomology.smallEtaleBaseChange_isContinuous (B.inclusion.map f)
  have _ : (SmallEtale.toEtaleSite B S.obj S.property ⋙
      Stacks.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)).IsContinuous
      JS T.obj.smallEtaleTopology := Functor.isContinuous_comp _ _ _ S.obj.smallEtaleTopology _
  have _ : (AlgebraicGeometry.smallEtaleBaseChange B f ⋙
      SmallEtale.toEtaleSite B T.obj T.property).IsContinuous JS T.obj.smallEtaleTopology :=
    Functor.isContinuous_comp _ _ _ JT _
  unfold SmallEtale.toEtaleSitePushforwardBaseChangeIso
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app]
  have h1 : ((Functor.sheafPushforwardContinuousComp'
      (Iso.refl (SmallEtale.toEtaleSite B S.obj S.property ⋙
        Stacks.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)))
      AddCommGrpCat.{u + 1} JS S.obj.smallEtaleTopology T.obj.smallEtaleTopology).hom.app M).hom.app
        (op V) = 𝟙 _ := by
    rw [Functor.sheafPushforwardContinuousComp', Iso.trans_hom, NatTrans.comp_app,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      Functor.sheafPushforwardContinuousComp_hom_app_hom_app]
    exact (Category.id_comp _).trans (M.obj.map_id _)
  have h2 : ((Functor.sheafPushforwardContinuousComp'
      (Iso.refl (AlgebraicGeometry.smallEtaleBaseChange B f ⋙
        SmallEtale.toEtaleSite B T.obj T.property))
      AddCommGrpCat.{u + 1} JS JT T.obj.smallEtaleTopology).inv.app M).hom.app (op V) = 𝟙 _ := by
    rw [Functor.sheafPushforwardContinuousComp', Iso.trans_inv, NatTrans.comp_app,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      Functor.sheafPushforwardContinuousComp_inv_app_hom_app]
    exact (Category.comp_id _).trans (M.obj.map_id _)
  rw [h1, h2]; exact (Category.id_comp _).trans (Category.comp_id _)

/-! ## Section 1: Geometric Stalks of Constant Sheaves and Finite Pushforwards -/

section ConstantSheafStalks

private lemma ab_hom_sum_apply {ι : Type*} (s : Finset ι) {X Y : AddCommGrpCat.{u + 1}}
    (m : ι → (X ⟶ Y)) (x : X) : (∑ i ∈ s, m i) x = ∑ i ∈ s, m i x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (AddMonoidHom.add_apply (m a).hom (∑ i ∈ s, m i).hom x).trans (congrArg _ ih)

private lemma sigma_sum_π_ι {ι : Type u} [Fintype ι] [DecidableEq ι] (S : ι → AddCommGrpCat.{u + 1}) :
    ∑ i : ι, Limits.Sigma.π S i ≫ Limits.Sigma.ι S i = 𝟙 (∐ S) := by
  apply Limits.Sigma.hom_ext; intro j
  rw [Category.comp_id, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Category.assoc, Limits.Sigma.ι_π, dite_eq_left rfl, eqToHom_refl, Category.id_comp]
  · intro i _ hij; rw [← Category.assoc, Limits.Sigma.ι_π_of_ne S hij.symm, zero_comp]
  · intro hj; exact absurd (Finset.mem_univ j) hj

set_option backward.isDefEq.respectTransparency false in
/-- Identification of the bounded-site constant sheaf with the restriction of `etaleConstObj`. -/
def boundedConstSheafIso (B : BigEtaleSite.{u}) (Y : B.Scheme) (A : AddCommGrpCat.{u + 1}) :
    (constantSheaf (SmallEtale.topology B Y.1 Y.property) AddCommGrpCat.{u + 1}).obj A ≅
      (SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse.obj (etaleConstObj Y.1 A) :=
  let J := SmallEtale.topology B Y.1 Y.property; let K := Y.1.smallEtaleTopology
  let E := SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}
  let htermB := SmallEtale.finalIsTerminal B Y.1 Y.property
  have _ : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => inferInstance⟩
  let htermM : IsTerminal ((SmallEtale.toEtaleSite B Y.1 Y.property).obj
      (SmallEtale.final B Y.1 Y.property)) := MorphismProperty.Over.mkIdTerminal _ _
  let eF : constantSheaf J AddCommGrpCat.{u + 1} ⋙ E.functor ≅ constantSheaf K AddCommGrpCat.{u + 1} :=
    ((constantSheafAdj J AddCommGrpCat.{u + 1} htermB).comp E.toAdjunction).leftAdjointUniq
      (constantSheafAdj K AddCommGrpCat.{u + 1} htermM)
  E.unitIso.app _ ≪≫ E.inverse.mapIso (eF.app A)

set_option backward.isDefEq.respectTransparency false in
/-- Action of `(Sites.constantSheafFiberNatIso Φ).inv.app A` on elements. -/
lemma constantSheafFiberNatIso_inv_app_apply (B : BigEtaleSite.{u}) (Y : B.Scheme)
    (y : GeometricPoint Y.1) (A : AddCommGrpCat.{u + 1})
    (V : SmallEtale B Y.1 Y.property) (q : (geometricPointFiber B Y.1 Y.property y).obj V) (a : A) :
    let J := SmallEtale.topology B Y.1 Y.property
    let Φ := geometricPointSitePoint B Y.1 Y.property y
    (Sites.constantSheafFiberNatIso Φ).inv.app A a =
      Φ.toPresheafFiber V q ((constantSheaf J AddCommGrpCat.{u + 1}).obj A).obj
        ((toSheafify J ((Functor.const _).obj A)).app (op V) a) := by
  intro J Φ
  have hι := Sites.constantPresheafFiberIso_ι Φ A V q
  have hinv_eq : (Sites.constantPresheafFiberIso Φ A).inv =
      Φ.toPresheafFiber V q ((Functor.const _).obj A) := by
    rw [← Category.id_comp (Sites.constantPresheafFiberIso Φ A).inv, ← hι,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hinv_nat : (Sites.constantSheafFiberNatIso Φ).inv.app A =
      (Sites.constantPresheafFiberIso Φ A).inv ≫
        Φ.presheafFiber.map (toSheafify J ((Functor.const _).obj A)) := by
    change ((Sites.constantPresheafFiberIso Φ A).inv ≫
      Φ.presheafFiber.map (toSheafify J ((Functor.const _).obj A))) ≫ 𝟙 _ = _
    exact Category.comp_id _
  erw [hinv_nat, ConcreteCategory.comp_apply, hinv_eq]
  exact Φ.toPresheafFiber_naturality_apply (toSheafify J ((Functor.const _).obj A)) V q a

/-- Stalk at a geometric point of the restricted constant sheaf `etaleConstObj Y.1 A` is `A`. -/
def constStalkIso (B : BigEtaleSite.{u}) (Y : B.Scheme) (y : GeometricPoint Y.1)
    (A : AddCommGrpCat.{u + 1}) :
    etaleStalk B Y.1 Y.property y
      ((SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse.obj
        (etaleConstObj Y.1 A)).obj ≅ A :=
  let Φ := geometricPointSitePoint B Y.1 Y.property y
  ((Φ.sheafFiber (A := AddCommGrpCat.{u + 1})).mapIso (boundedConstSheafIso B Y A)).symm ≪≫
    (Sites.constantSheafFiberNatIso Φ).app A

set_option backward.isDefEq.respectTransparency false in
lemma constStalkIso_germ (B : BigEtaleSite.{u}) (Y : B.Scheme) (y : GeometricPoint Y.1)
    (A : AddCommGrpCat.{u + 1}) (U : (geometricPointFiber B Y.1 Y.property y).Elements) (a : A) :
    (constStalkIso B Y y A).hom
        (colimit.ι ((Functor.Elements.π (geometricPointFiber B Y.1 Y.property y)).op ⋙
          ((SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse.obj
            (etaleConstObj Y.1 A)).obj) (op U)
          ((toSheafify Y.1.smallEtaleTopology ((Functor.const _).obj A)).app
            (op ((SmallEtale.toEtaleSite B Y.1 Y.property).obj U.1)) a)) = a := by
  let J := SmallEtale.topology B Y.1 Y.property; let K := Y.1.smallEtaleTopology
  let E := SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}
  let Φ := geometricPointSitePoint B Y.1 Y.property y
  let toY := SmallEtale.toEtaleSite B Y.1 Y.property; let fY := SmallEtale.final B Y.1 Y.property
  have happ : (boundedConstSheafIso B Y A).hom.hom.app (op U.1)
      ((toSheafify J ((Functor.const _).obj A)).app (op U.1) a) =
      (toSheafify K ((Functor.const _).obj A)).app (op (toY.obj U.1)) a := by
    let htermB := SmallEtale.finalIsTerminal B Y.1 Y.property
    have _ : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
      ⟨fun _ => inferInstance⟩
    let htermM : IsTerminal (toY.obj fY) := MorphismProperty.Over.mkIdTerminal _ _
    have hnatIso := (boundedConstSheafIso B Y A).hom.hom.naturality (htermB.from U.1).op
    have hfinal : (boundedConstSheafIso B Y A).hom.hom.app (op fY)
        ((toSheafify J ((Functor.const _).obj A)).app (op fY) a) =
        (toSheafify K ((Functor.const _).obj A)).app (op (toY.obj fY)) a := by
      have hu := Adjunction.unit_leftAdjointUniq_hom_app
        ((constantSheafAdj J AddCommGrpCat.{u + 1} htermB).comp E.toAdjunction)
        (constantSheafAdj K AddCommGrpCat.{u + 1} htermM) A
      rw [Adjunction.comp_unit_app, Category.assoc, constantSheafAdj_unit_app_u1,
        constantSheafAdj_unit_app_u1] at hu
      have hu' : (toSheafify J ((Functor.const _).obj A)).app (op fY) ≫
          (boundedConstSheafIso B Y A).hom.hom.app (op fY) =
          (toSheafify K ((Functor.const _).obj A)).app (op (toY.obj fY)) := hu
      exact (ConcreteCategory.comp_apply _ _ a).symm.trans (ConcreteCategory.congr_hom hu' a)
    rw [← boundedConstSheaf_map_toSheafify B Y.1 Y.property A (htermB.from U.1) a]
    have hstep := ConcreteCategory.congr_hom hnatIso
      ((toSheafify J ((Functor.const _).obj A)).app (op fY) a)
    simp only [ConcreteCategory.comp_apply] at hstep; rw [hstep, hfinal]
    exact etaleConstObj_map_toSheafify A (toY.map (htermB.from U.1)) a
  rw [← happ]
  let P_J : (SmallEtale B Y.1 Y.property)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
    ((constantSheaf J AddCommGrpCat.{u + 1}).obj A).obj
  let P_K : (SmallEtale B Y.1 Y.property)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
    (E.inverse.obj (etaleConstObj Y.1 A)).obj
  change (Sites.constantSheafFiberNatIso Φ).hom.app A
      (((Φ.sheafFiber (A := AddCommGrpCat.{u + 1})).map (boundedConstSheafIso B Y A).inv)
        (Φ.toPresheafFiber U.1 U.2 P_K ((boundedConstSheafIso B Y A).hom.hom.app (op U.1)
          ((toSheafify J ((Functor.const _).obj A)).app (op U.1) a)))) = a
  rw [← Φ.toPresheafFiber_naturality_apply (boundedConstSheafIso B Y A).hom.hom U.1 U.2]
  change (Sites.constantSheafFiberNatIso Φ).hom.app A
      (((Φ.sheafFiber (A := AddCommGrpCat.{u + 1})).map (boundedConstSheafIso B Y A).hom ≫
        (Φ.sheafFiber (A := AddCommGrpCat.{u + 1})).map (boundedConstSheafIso B Y A).inv)
        (Φ.toPresheafFiber U.1 U.2 P_J ((toSheafify J ((Functor.const _).obj A)).app (op U.1) a))) = a
  rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
    ← constantSheafFiberNatIso_inv_app_apply B Y y A U.1 U.2 a,
    ← ConcreteCategory.comp_apply, Iso.inv_hom_id_app, ConcreteCategory.id_apply]

set_option backward.isDefEq.respectTransparency false in
/-- For a finite morphism `f : X ⟶ Y` in `B`, the stalk at `y` of `f_* A_X` is
`GeometricLifts B f y → A`. -/
private def finitePushforwardConstStalkEquiv (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y)
    [IsFinite (B.inclusion.map f)] (y : GeometricPoint Y.1) (A : AddCommGrpCat.{u + 1}) :
    ↥(etaleStalk (A := AddCommGrpCat.{u + 1}) B Y.1 Y.property y
        ((SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse.obj
          ((smallEtalePushforwardAb (B.inclusion.map f)).obj (etaleConstObj X.1 A))).obj) ≃+
      (GeometricLifts B f y → A) := by
  classical
  let _ : Finite (GeometricLifts B f y) := finite_geometricLifts B f y
  let _ : Fintype (GeometricLifts B f y) := Fintype.ofFinite _
  let F_X := (SmallEtale.sheafEquiv B X.1 X.property AddCommGrpCat.{u + 1}).inverse.obj (etaleConstObj X.1 A)
  let Φ := geometricPointSitePoint B Y.1 Y.property y
  let iso1 := (Φ.sheafFiber (A := AddCommGrpCat.{u + 1})).mapIso
    ((SmallEtale.toEtaleSitePushforwardBaseChangeIso B f AddCommGrpCat.{u + 1}).app (etaleConstObj X.1 A))
  let e12 := (iso1 ≪≫ stalkPushforwardIsoDirectSum B f y F_X).addCommGroupIsoToAddEquiv
  let S (x : GeometricLifts B f y) :=
    etaleStalk B X.1 X.property (geometricPointLift (B.inclusion.map f) y x) F_X.obj
  let eSum : (∐ S : AddCommGrpCat.{u + 1}) ≃+ (GeometricLifts B f y → A) :=
    { toFun := fun z x =>
        (constStalkIso B X (geometricPointLift (B.inclusion.map f) y x) A).hom ((Limits.Sigma.π S x) z)
      invFun := fun g => ∑ x : GeometricLifts B f y, (Limits.Sigma.ι S x)
        ((constStalkIso B X (geometricPointLift (B.inclusion.map f) y x) A).inv (g x))
      map_add' := fun _ _ => funext fun _ => by simp
      left_inv := fun z => by
        have htot := ConcreteCategory.congr_hom (sigma_sum_π_ι S) z
        rw [ConcreteCategory.id_apply, ab_hom_sum_apply] at htot
        refine (Finset.sum_congr rfl fun x _ => ?_).trans htot
        change (Limits.Sigma.ι S x) (((constStalkIso B X _ A).hom ≫ (constStalkIso B X _ A).inv)
          (Limits.Sigma.π S x z)) = (Limits.Sigma.ι S x) (Limits.Sigma.π S x z)
        rw [Iso.hom_inv_id, ConcreteCategory.id_apply]
      right_inv := fun g => by
        funext x
        change (constStalkIso B X (geometricPointLift (B.inclusion.map f) y x) A).hom.hom
          ((Limits.Sigma.π S x).hom (∑ x' : GeometricLifts B f y, _)) = g x
        rw [map_sum, map_sum, Finset.sum_eq_single x]
        · change (constStalkIso B X (geometricPointLift (B.inclusion.map f) y x) A).hom
            ((Limits.Sigma.ι S x ≫ Limits.Sigma.π S x)
              ((constStalkIso B X (geometricPointLift (B.inclusion.map f) y x) A).inv (g x))) = g x
          rw [Limits.Sigma.ι_π, dite_eq_left rfl, eqToHom_refl, ConcreteCategory.id_apply,
            ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
        · intro x' _ hne
          change (constStalkIso B X _ A).hom ((Limits.Sigma.ι S x' ≫ Limits.Sigma.π S x) _) = 0
          rw [Limits.Sigma.ι_π_of_ne S hne]; simp
        · intro hx; exact absurd (Finset.mem_univ x) hx }
  exact e12.trans eSum

set_option backward.isDefEq.respectTransparency false in
private lemma finitePushforwardConstStalkEquiv_unit (B : BigEtaleSite.{u}) {X Y : B.Scheme}
    (f : X ⟶ Y) [IsFinite (B.inclusion.map f)] (y : GeometricPoint Y.1) (A : AddCommGrpCat.{u + 1}) (a : A) :
    finitePushforwardConstStalkEquiv B f y A
        (etaleStalkMap B Y.1 Y.property y
          ((SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse.map
            (constSheafPushforwardUnit (B.inclusion.map f) A))
          ((constStalkIso B Y y A).inv a)) =
      fun _ : GeometricLifts B f y => a := by
  classical
  let _ := AlgebraicGeometry.hasPullbacks_bigEtaleSite B
  let _ := AlgebraicGeometry.preservesPullbacks_bigEtaleSiteInclusion B
  let _ : Finite (GeometricLifts B f y) := finite_geometricLifts B f y
  let _ : Fintype (GeometricLifts B f y) := Fintype.ofFinite _
  let toX := SmallEtale.toEtaleSite B X.1 X.property; let toY := SmallEtale.toEtaleSite B Y.1 Y.property
  let F_X := (SmallEtale.sheafEquiv B X.1 X.property AddCommGrpCat.{u + 1}).inverse.obj (etaleConstObj X.1 A)
  let F_Y := (SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse.obj (etaleConstObj Y.1 A)
  let F_Y' := ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
    AddCommGrpCat.{u + 1} (SmallEtale.topology B Y.1 Y.property)
    (SmallEtale.topology B X.1 X.property)).obj F_X
  let πY := (Functor.Elements.π (geometricPointFiber B Y.1 Y.property y)).op
  let S (x' : GeometricLifts B f y) :=
    etaleStalk B X.1 X.property (geometricPointLift (B.inclusion.map f) y x') F_X.obj
  let U0 : (geometricPointFiber B Y.1 Y.property y).Elements :=
    Functor.elementsMk _ (SmallEtale.final B Y.1 Y.property) ⟨y.hom, Category.comp_id _⟩
  let aY := (toSheafify Y.1.smallEtaleTopology ((Functor.const _).obj A)).app (op (toY.obj U0.1)) a
  let aX := (toSheafify X.1.smallEtaleTopology ((Functor.const _).obj A)).app
    (op (toX.obj ((AlgebraicGeometry.smallEtaleBaseChange B f).obj U0.1))) a
  have ha_germ : (constStalkIso B Y y A).inv a = colimit.ι (πY ⋙ F_Y.obj) (op U0) aY := by
    apply (constStalkIso B Y y A).addCommGroupIsoToAddEquiv.injective
    rw [Iso.addCommGroupIsoToAddEquiv_apply, Iso.addCommGroupIsoToAddEquiv_apply,
      ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply, constStalkIso_germ]
  rw [ha_germ]; funext x
  let y_x := geometricPointLift (B.inclusion.map f) y x
  let V0 : (geometricPointFiber B X.1 X.property y_x).Elements :=
    Functor.elementsMk _ (SmallEtale.final B X.1 X.property) ⟨x.1, Category.comp_id _⟩
  let t : V0.1 ⟶ (AlgebraicGeometry.smallEtaleBaseChange B f).obj U0.1 :=
    ObjectProperty.homMk (Over.homMk
      (pullback.lift f (𝟙 X) (by change f ≫ 𝟙 Y = 𝟙 X ≫ f; simp))
      (by change pullback.lift f (𝟙 X) _ ≫ pullback.snd (𝟙 Y) f = 𝟙 X; simp))
  have htU : V0.2.1 ≫ (SmallEtale.toScheme B X.1 X.property).map t ≫
      B.inclusion.map (pullback.fst U0.1.obj.hom f) = U0.2.1 := by
    change x.1 ≫ B.inclusion.map (pullback.lift f (𝟙 X) _) ≫ B.inclusion.map (pullback.fst (𝟙 Y) f) = y.hom
    rw [← B.inclusion.map_comp, pullback.lift_fst]; exact x.2
  have htX : V0.2.1 ≫ (SmallEtale.toScheme B X.1 X.property).map t ≫
      B.inclusion.map (pullback.snd U0.1.obj.hom f) = x.1 := by
    change x.1 ≫ B.inclusion.map (pullback.lift f (𝟙 X) _) ≫ B.inclusion.map (pullback.snd (𝟙 Y) f) = x.1
    rw [← B.inclusion.map_comp, pullback.lift_snd, B.inclusion.map_id]; erw [Category.comp_id]
  have hgerm := stalkPushforwardIsoDirectSum_germ B f y F_X x U0 V0 t htU htX
  let α₁ := (SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse.map
    (constSheafPushforwardUnit (B.inclusion.map f) A)
  let α₂ := (SmallEtale.toEtaleSitePushforwardBaseChangeIso B f AddCommGrpCat.{u + 1}).hom.app
    (etaleConstObj X.1 A)
  have hsec : α₂.hom.app (op U0.1) ((constSheafPushforwardUnit (B.inclusion.map f) A).hom.app
      (op (toY.obj U0.1)) aY) = aX := by
    rw [toEtaleSitePushforwardBaseChangeIso_hom_app_app']; erw [constSheafPushforwardUnit_toSheafify]
    exact etaleConstObj_map_toSheafify A ((SmallEtale.toEtaleSiteBaseChangeIso B f).hom.app U0.1) a
  have hrest : F_X.obj.map t.op aX =
      (toSheafify X.1.smallEtaleTopology ((Functor.const _).obj A)).app (op (toX.obj V0.1)) a :=
    etaleConstObj_map_toSheafify A (toX.map t) a
  have hι_nat : etaleStalkMap B Y.1 Y.property y (α₁ ≫ α₂) (colimit.ι (πY ⋙ F_Y.obj) (op U0) aY) =
      colimit.ι (πY ⋙ F_Y'.obj) (op U0) aX :=
    (ConcreteCategory.congr_hom (etaleStalkMap_ι B Y.1 Y.property y (α₁ ≫ α₂) U0) aY).trans
      (congrArg (colimit.ι (πY ⋙ F_Y'.obj) (op U0)) hsec)
  have hα : etaleStalkMap B Y.1 Y.property y α₂
      (etaleStalkMap B Y.1 Y.property y α₁ (colimit.ι (πY ⋙ F_Y.obj) (op U0) aY)) =
      colimit.ι (πY ⋙ F_Y'.obj) (op U0) aX :=
    ((ConcreteCategory.comp_apply _ _ _).symm.trans
      (ConcreteCategory.congr_hom (etaleStalkMap_comp B Y.1 Y.property y α₁ α₂).symm _)).trans hι_nat
  have hstep : (Limits.Sigma.π S x) ((stalkPushforwardIsoDirectSum B f y F_X).hom
      (colimit.ι (πY ⋙ F_Y'.obj) (op U0) aX)) =
      colimit.ι ((Functor.Elements.π (geometricPointFiber B X.1 X.property y_x)).op ⋙ F_X.obj)
        (op V0) (F_X.obj.map t.op aX) := ConcreteCategory.congr_hom hgerm aX
  exact (congrArg (constStalkIso B X y_x A).hom
    ((congrArg (fun w => (Limits.Sigma.π S x) ((stalkPushforwardIsoDirectSum B f y F_X).hom w))
      hα).trans (hstep.trans (congrArg _ hrest)))).trans (constStalkIso_germ B X y_x A V0 a)

private lemma finitePushforwardConstStalkEquiv_comp_unit (B : BigEtaleSite.{u})
    {Z X Y : B.Scheme} (p : Z ⟶ X) (q : X ⟶ Y) (pq : Z ⟶ Y) (hpq : pq = p ≫ q)
    [IsFinite (B.inclusion.map q)] [IsFinite (B.inclusion.map pq)]
    (y : GeometricPoint Y.1) (A : AddCommGrpCat.{u + 1})
    (z : etaleStalk (A := AddCommGrpCat.{u + 1}) B Y.1 Y.property y
      ((SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse.obj
        ((smallEtalePushforwardAb (B.inclusion.map q)).obj (etaleConstObj X.1 A))).obj) :
    let φ : (smallEtalePushforwardAb (B.inclusion.map q)).obj (etaleConstObj X.1 A) ⟶
        (smallEtalePushforwardAb (B.inclusion.map pq)).obj (etaleConstObj Z.1 A) :=
      (smallEtalePushforwardAb (B.inclusion.map q)).map
          (constSheafPushforwardUnit (B.inclusion.map p) A) ≫
        (smallEtalePushforwardAbComp' (B.inclusion.map p) (B.inclusion.map q)
          (B.inclusion.map pq) (by rw [hpq, B.inclusion.map_comp])).hom.app _
    finitePushforwardConstStalkEquiv B pq y A
        (etaleStalkMap B Y.1 Y.property y
          ((SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse.map φ) z) =
      fun x₀ : GeometricLifts B pq y => finitePushforwardConstStalkEquiv B q y A z
        ⟨x₀.1 ≫ B.inclusion.map p, by
          rw [Category.assoc, ← B.inclusion.map_comp, ← hpq, x₀.2]⟩ := by
  classical
  intro φ
  let _ := AlgebraicGeometry.hasPullbacks_bigEtaleSite B
  let _ := AlgebraicGeometry.preservesPullbacks_bigEtaleSiteInclusion B
  let _ : Finite (GeometricLifts B q y) := finite_geometricLifts B q y
  let _ : Fintype (GeometricLifts B q y) := Fintype.ofFinite _
  let _ : Finite (GeometricLifts B pq y) := finite_geometricLifts B pq y
  let _ : Fintype (GeometricLifts B pq y) := Fintype.ofFinite _
  funext x₀
  let x₁ : GeometricLifts B q y :=
    ⟨x₀.1 ≫ B.inclusion.map p, by rw [Category.assoc, ← B.inclusion.map_comp, ← hpq, x₀.2]⟩
  let toX := SmallEtale.toEtaleSite B X.1 X.property
  let toY := SmallEtale.toEtaleSite B Y.1 Y.property
  let toZ := SmallEtale.toEtaleSite B Z.1 Z.property
  let ρY := (SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse
  let eX := etaleConstObj X.1 A; let eZ := etaleConstObj Z.1 A
  let p' := B.inclusion.map p; let q' := B.inclusion.map q; let pq' := B.inclusion.map pq
  let F_X := (SmallEtale.sheafEquiv B X.1 X.property AddCommGrpCat.{u + 1}).inverse.obj eX
  let F_Z := (SmallEtale.sheafEquiv B Z.1 Z.property AddCommGrpCat.{u + 1}).inverse.obj eZ
  let y_q := geometricPointLift q' y x₁; let y_pq := geometricPointLift pq' y x₀
  let πY := (Functor.Elements.π (geometricPointFiber B Y.1 Y.property y)).op
  let πX := (Functor.Elements.π (geometricPointFiber B X.1 X.property y_q)).op
  let D_Y := πY ⋙ (ρY.obj ((smallEtalePushforwardAb q').obj eX)).obj
  let D_Yq := πY ⋙ (((AlgebraicGeometry.smallEtaleBaseChange B q).sheafPushforwardContinuous
    AddCommGrpCat.{u + 1} (SmallEtale.topology B Y.1 Y.property)
    (SmallEtale.topology B X.1 X.property)).obj F_X).obj
  let D_Ypq := πY ⋙ (((AlgebraicGeometry.smallEtaleBaseChange B pq).sheafPushforwardContinuous
    AddCommGrpCat.{u + 1} (SmallEtale.topology B Y.1 Y.property)
    (SmallEtale.topology B Z.1 Z.property)).obj F_Z).obj
  let S_q (x' : GeometricLifts B q y) :=
    etaleStalk B X.1 X.property (geometricPointLift q' y x') F_X.obj
  let S_pq (x' : GeometricLifts B pq y) :=
    etaleStalk B Z.1 Z.property (geometricPointLift pq' y x') F_Z.obj
  let β_q := (SmallEtale.toEtaleSitePushforwardBaseChangeIso B q AddCommGrpCat.{u + 1}).hom.app eX
  let β_pq := (SmallEtale.toEtaleSitePushforwardBaseChangeIso B pq AddCommGrpCat.{u + 1}).hom.app eZ
  let domObj : AddCommGrpCat.{u + 1} :=
    etaleStalk (A := AddCommGrpCat.{u + 1}) B Y.1 Y.property y
      (ρY.obj ((smallEtalePushforwardAb q').obj eX)).obj
  let lhsHom : domObj ⟶ A := etaleStalkMap B Y.1 Y.property y (ρY.map φ ≫ β_pq) ≫
    (stalkPushforwardIsoDirectSum B pq y F_Z).hom ≫ Limits.Sigma.π S_pq x₀ ≫
    (constStalkIso B Z y_pq A).hom
  let rhsHom : domObj ⟶ A := etaleStalkMap B Y.1 Y.property y β_q ≫
    (stalkPushforwardIsoDirectSum B q y F_X).hom ≫ Limits.Sigma.π S_q x₁ ≫
    (constStalkIso B X y_q A).hom
  suffices h : lhsHom = rhsHom by
    have hz := ConcreteCategory.congr_hom h z
    dsimp only [lhsHom, rhsHom] at hz; erw [etaleStalkMap_comp] at hz
    simp only [ConcreteCategory.comp_apply] at hz; exact hz
  refine colimit.hom_ext fun U => ?_
  apply AddCommGrpCat.hom_ext; ext s
  let a : A := rhsHom (colimit.ι D_Y U s)
  let hpb_q := (IsPullback.of_hasPullback U.unop.1.obj.hom q).map B.inclusion
  let Uq : (geometricPointFiber B X.1 X.property y_q).Elements :=
    Functor.elementsMk _ ((AlgebraicGeometry.smallEtaleBaseChange B q).obj U.unop.1)
      ⟨hpb_q.lift U.unop.2.1 x₁.1 (U.unop.2.2.trans x₁.2.symm), hpb_q.lift_snd _ _ _⟩
  have hgerm_q := stalkPushforwardIsoDirectSum_germ B q y F_X x₁ U.unop Uq (𝟙 _)
    (by erw [CategoryTheory.Functor.map_id, Category.id_comp]; exact hpb_q.lift_fst _ _ _)
    (by erw [CategoryTheory.Functor.map_id, Category.id_comp]; exact hpb_q.lift_snd _ _ _)
  let s_q := β_q.hom.app (op U.unop.1) s
  have ha_eq : (constStalkIso B X y_q A).hom (colimit.ι (πX ⋙ F_X.obj) (op Uq) s_q) = a := by
    have h1 : (Limits.Sigma.π S_q x₁) ((stalkPushforwardIsoDirectSum B q y F_X).hom
        (colimit.ι D_Yq U s_q)) = colimit.ι (πX ⋙ F_X.obj) (op Uq) (F_X.obj.map (𝟙 Uq.1).op s_q) :=
      ConcreteCategory.congr_hom hgerm_q s_q
    have h1_id : F_X.obj.map (𝟙 Uq.1).op s_q = s_q := by
      rw [op_id, CategoryTheory.Functor.map_id]; rfl
    have hι : etaleStalkMap B Y.1 Y.property y β_q (colimit.ι D_Y U s) = colimit.ι D_Yq U s_q :=
      ConcreteCategory.congr_hom (etaleStalkMap_ι B Y.1 Y.property y β_q U.unop) s
    have h2 : a = (constStalkIso B X y_q A).hom ((Limits.Sigma.π S_q x₁)
        ((stalkPushforwardIsoDirectSum B q y F_X).hom (colimit.ι D_Yq U s_q))) :=
      congrArg (fun w => (constStalkIso B X y_q A).hom
        ((Limits.Sigma.π S_q x₁) ((stalkPushforwardIsoDirectSum B q y F_X).hom w))) hι
    exact (congrArg (constStalkIso B X y_q A).hom
      ((congrArg (colimit.ι (πX ⋙ F_X.obj) (op Uq)) h1_id).symm.trans h1.symm)).trans h2.symm
  have hsame_germ : colimit.ι (πX ⋙ F_X.obj) (op Uq) s_q = colimit.ι (πX ⋙ F_X.obj) (op Uq)
      ((toSheafify X.1.smallEtaleTopology ((Functor.const _).obj A)).app (op (toX.obj Uq.1)) a) :=
    (constStalkIso B X y_q A).addCommGroupIsoToAddEquiv.injective
      (ha_eq.trans (constStalkIso_germ B X y_q A Uq a).symm)
  let Φx := geometricPointSitePoint B X.1 X.property y_q
  have _ : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} _
  obtain ⟨W, tW, qW, htW_fib, htW_sec⟩ :=
    (Φx.toPresheafFiber_eq_iff' Uq.1 Uq.2 _ _).mp hsame_germ
  -- Pull `W` back along `p : Z ⟶ X` to a pointed neighborhood `Wz` of `x₀` over `(pq)^* U`.
  let hpb_p := (IsPullback.of_hasPullback W.obj.hom p).map B.inclusion
  let Wz_obj := (AlgebraicGeometry.smallEtaleBaseChange B p).obj W
  let Wz_pt : (geometricPointFiber B Z.1 Z.property y_pq).obj Wz_obj :=
    ⟨hpb_p.lift qW.1 x₀.1 qW.2, hpb_p.lift_snd _ _ _⟩
  let Wz : (geometricPointFiber B Z.1 Z.property y_pq).Elements :=
    Functor.elementsMk _ Wz_obj Wz_pt
  let tZ : Wz.1 ⟶ (AlgebraicGeometry.smallEtaleBaseChange B pq).obj U.unop.1 :=
    ObjectProperty.homMk (Over.homMk (pullback.lift
      (pullback.fst W.obj.hom p ≫ tW.hom.left ≫ pullback.fst U.unop.1.obj.hom q)
      (pullback.snd W.obj.hom p) (by
        let f₁ : pullback W.obj.hom p ⟶ W.obj.left := pullback.fst W.obj.hom p
        let f₂ : W.obj.left ⟶ pullback U.unop.1.obj.hom q := tW.hom.left
        let f₃ : pullback U.unop.1.obj.hom q ⟶ U.unop.1.obj.left := pullback.fst U.unop.1.obj.hom q
        have hw : f₂ ≫ pullback.snd U.unop.1.obj.hom q = W.obj.hom := Over.w tW.hom
        exact ((Category.assoc f₁ (f₂ ≫ f₃) U.unop.1.obj.hom).trans
          (congrArg (f₁ ≫ ·) (Category.assoc f₂ f₃ U.unop.1.obj.hom))).trans
          ((congrArg (f₁ ≫ ·) ((congrArg (f₂ ≫ ·) pullback.condition).trans
            (Category.assoc f₂ (pullback.snd U.unop.1.obj.hom q) q).symm)).trans
          (((congrArg (fun m => f₁ ≫ m ≫ q) hw).trans (Category.assoc f₁ W.obj.hom q).symm).trans
          ((congrArg (· ≫ q) pullback.condition).trans
            ((Category.assoc (pullback.snd W.obj.hom p) p q).trans
              (congrArg (pullback.snd W.obj.hom p ≫ ·) hpq.symm)))))))
      (by
        change pullback.lift _ _ _ ≫ pullback.snd U.unop.1.obj.hom pq = pullback.snd W.obj.hom p
        exact pullback.lift_snd _ _ _))
  have htZ_fst : tZ.hom.left ≫ pullback.fst U.unop.1.obj.hom pq =
      pullback.fst W.obj.hom p ≫ tW.hom.left ≫ pullback.fst U.unop.1.obj.hom q :=
    pullback.lift_fst _ _ _
  have htZ_snd : tZ.hom.left ≫ pullback.snd U.unop.1.obj.hom pq =
      pullback.snd W.obj.hom p :=
    pullback.lift_snd _ _ _
  have htZ_U : Wz.2.1 ≫ (SmallEtale.toScheme B Z.1 Z.property).map tZ ≫
      B.inclusion.map (pullback.fst U.unop.1.obj.hom pq) = U.unop.2.1 := by
    change Wz_pt.1 ≫ B.inclusion.map tZ.hom.left ≫
      B.inclusion.map (pullback.fst U.unop.1.obj.hom pq) = U.unop.2.1
    have htW' : qW.1 ≫ B.inclusion.map tW.hom.left = Uq.2.1 := congrArg Subtype.val htW_fib
    have hm1 : B.inclusion.map tZ.hom.left ≫ B.inclusion.map (pullback.fst U.unop.1.obj.hom pq) =
        B.inclusion.map (pullback.fst W.obj.hom p) ≫ B.inclusion.map tW.hom.left ≫
          B.inclusion.map (pullback.fst U.unop.1.obj.hom q) :=
      (B.inclusion.map_comp _ _).symm.trans ((congrArg B.inclusion.map htZ_fst).trans
        ((B.inclusion.map_comp _ _).trans (congrArg _ (B.inclusion.map_comp _ _))))
    exact (congrArg (Wz_pt.1 ≫ ·) hm1).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hpb_p.lift_fst qW.1 x₀.1 qW.2)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) htW').trans
          (hpb_q.lift_fst U.unop.2.1 x₁.1 (U.unop.2.2.trans x₁.2.symm))))))
  have htZ_X : Wz.2.1 ≫ (SmallEtale.toScheme B Z.1 Z.property).map tZ ≫
      B.inclusion.map (pullback.snd U.unop.1.obj.hom pq) = x₀.1 := by
    change Wz_pt.1 ≫ B.inclusion.map tZ.hom.left ≫
      B.inclusion.map (pullback.snd U.unop.1.obj.hom pq) = x₀.1
    have hm2 : B.inclusion.map tZ.hom.left ≫ B.inclusion.map (pullback.snd U.unop.1.obj.hom pq) =
        B.inclusion.map (pullback.snd W.obj.hom p) :=
      (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map htZ_snd)
    rw [hm2]; exact Wz_pt.2
  have hgerm_pq := stalkPushforwardIsoDirectSum_germ B pq y F_Z x₀ U.unop Wz tZ htZ_U htZ_X
  let s_pq := β_pq.hom.app (op U.unop.1) (φ.hom.app (op (toY.obj U.unop.1)) s)
  have hres_pq : F_Z.obj.map tZ.op s_pq =
      (toSheafify Z.1.smallEtaleTopology ((Functor.const _).obj A)).app (op (toZ.obj Wz.1)) a := by
    let uP := constSheafPushforwardUnit p' A
    let isoP := (SmallEtale.toEtaleSiteBaseChangeIso B p).hom.app W
    let isoQ := (SmallEtale.toEtaleSiteBaseChangeIso B q).hom.app U.unop.1
    let isoPQ := (SmallEtale.toEtaleSiteBaseChangeIso B pq).hom.app U.unop.1
    let kW : toX.obj W ⟶ (smallEtaleBaseChange q').obj (toY.obj U.unop.1) := toX.map tW ≫ isoQ
    have hsW : eX.obj.map kW.op s =
        (toSheafify X.1.smallEtaleTopology ((Functor.const _).obj A)).app (op (toX.obj W)) a := by
      have hβ : s_q = eX.obj.map isoQ.op s :=
        ConcreteCategory.congr_hom (toEtaleSitePushforwardBaseChangeIso_hom_app_app' B q eX U.unop.1) s
      have hk : eX.obj.map kW.op = eX.obj.map isoQ.op ≫ eX.obj.map (toX.map tW).op :=
        eX.obj.map_comp _ _
      have h1 : eX.obj.map kW.op s = F_X.obj.map tW.op s_q :=
        (ConcreteCategory.congr_hom hk s).trans (congrArg (eX.obj.map (toX.map tW).op) hβ.symm)
      exact (h1.trans htW_sec).trans (etaleConstObj_map_toSheafify A (toX.map tW) a)
    have hpq' : pq' = p' ≫ q' := by dsimp only [pq', p', q']; rw [hpq, B.inclusion.map_comp]
    have htri : toZ.map tZ ≫ isoPQ ≫
        (smallEtaleBaseChangeComp' p' q' pq' hpq').hom.app _ =
        isoP ≫ (smallEtaleBaseChange p').map kW := by
      let m₁ := toZ.map tZ ≫ isoPQ ≫ (smallEtaleBaseChangeComp' p' q' pq' hpq').hom.app (toY.obj U.unop.1)
      let m₂ := isoP ≫ (smallEtaleBaseChange p').map kW
      refine smallEtaleBaseChange_hom_ext p' (pullback.hom_ext ?_
        ((smallEtaleBaseChange_fst_snd p' q' m₁).trans (smallEtaleBaseChange_fst_snd p' q' m₂).symm))
      have hL : m₁.left ≫ pullback.fst ((smallEtaleBaseChange q').obj (toY.obj U.unop.1)).hom p' ≫
            pullback.fst (toY.obj U.unop.1).hom q' =
          B.inclusion.map (pullback.fst W.obj.hom p) ≫ B.inclusion.map tW.hom.left ≫
            B.inclusion.map (pullback.fst U.unop.1.obj.hom q) := by
        change ((toZ.map tZ).left ≫ isoPQ.left ≫
            ((smallEtaleBaseChangeComp' p' q' pq' hpq').hom.app (toY.obj U.unop.1)).left) ≫
            pullback.fst _ p' ≫ pullback.fst _ q' = _
        rw [Category.assoc, Category.assoc, smallEtaleBaseChangeComp'_fst_fst]
        change B.inclusion.map tZ.hom.left ≫
            (PreservesPullback.iso B.inclusion U.unop.1.obj.hom pq).hom ≫
            pullback.fst (B.inclusion.map U.unop.1.obj.hom) (B.inclusion.map pq) = _
        exact (congrArg (B.inclusion.map tZ.hom.left ≫ ·)
            (PreservesPullback.iso_hom_fst B.inclusion U.unop.1.obj.hom pq)).trans
          ((B.inclusion.map_comp _ _).symm.trans ((congrArg B.inclusion.map htZ_fst).trans
            ((B.inclusion.map_comp _ _).trans (congrArg _ (B.inclusion.map_comp _ _)))))
      have hR : m₂.left ≫ pullback.fst ((smallEtaleBaseChange q').obj (toY.obj U.unop.1)).hom p' ≫
            pullback.fst (toY.obj U.unop.1).hom q' =
          B.inclusion.map (pullback.fst W.obj.hom p) ≫ B.inclusion.map tW.hom.left ≫
            B.inclusion.map (pullback.fst U.unop.1.obj.hom q) := by
        change (isoP.left ≫ ((smallEtaleBaseChange p').map kW).left) ≫
            pullback.fst ((smallEtaleBaseChange q').obj (toY.obj U.unop.1)).hom p' ≫
            pullback.fst (toY.obj U.unop.1).hom q' = _
        have h1 : isoP.left ≫ ((smallEtaleBaseChange p').map kW).left ≫
            pullback.fst ((smallEtaleBaseChange q').obj (toY.obj U.unop.1)).hom p' ≫
            pullback.fst (toY.obj U.unop.1).hom q' =
            isoP.left ≫ (pullback.fst (toX.obj W).hom p' ≫ kW.left) ≫
            pullback.fst (toY.obj U.unop.1).hom q' :=
          congrArg (isoP.left ≫ ·) ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ pullback.fst (toY.obj U.unop.1).hom q')
              (smallEtaleBaseChange_map_left_fst p' kW)))
        rw [Category.assoc, h1]
        change (PreservesPullback.iso B.inclusion W.obj.hom p).hom ≫
            (pullback.fst (B.inclusion.map W.obj.hom) (B.inclusion.map p) ≫
              (B.inclusion.map tW.hom.left ≫
                (PreservesPullback.iso B.inclusion U.unop.1.obj.hom q).hom)) ≫
            pullback.fst (B.inclusion.map U.unop.1.obj.hom) (B.inclusion.map q) = _
        simp only [Category.assoc]
        rw [← Category.assoc (PreservesPullback.iso B.inclusion W.obj.hom p).hom,
          PreservesPullback.iso_hom_fst]
        exact congrArg (B.inclusion.map (pullback.fst W.obj.hom p) ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (B.inclusion.map tW.hom.left ≫ ·)
            (PreservesPullback.iso_hom_fst B.inclusion U.unop.1.obj.hom q)))
      exact hL.trans hR.symm
    have hstep2 : eZ.obj.map (isoP ≫ (smallEtaleBaseChange p').map kW).op (uP.hom.app _ s) =
        (toSheafify Z.1.smallEtaleTopology ((Functor.const _).obj A)).app (op (toZ.obj Wz.1)) a := by
      have hm : eZ.obj.map (isoP ≫ (smallEtaleBaseChange p').map kW).op (uP.hom.app _ s) =
          eZ.obj.map isoP.op (((smallEtalePushforwardAb p').obj eZ).obj.map kW.op (uP.hom.app _ s)) :=
        ConcreteCategory.congr_hom (eZ.obj.map_comp _ _) _
      have hnat_p_s : ((smallEtalePushforwardAb p').obj eZ).obj.map kW.op (uP.hom.app _ s) =
          uP.hom.app (op (toX.obj W)) (eX.obj.map kW.op s) :=
        (ConcreteCategory.congr_hom (uP.hom.naturality kW.op) s).symm
      have hu : uP.hom.app (op (toX.obj W))
            ((toSheafify X.1.smallEtaleTopology ((Functor.const _).obj A)).app (op (toX.obj W)) a) =
          (toSheafify Z.1.smallEtaleTopology ((Functor.const _).obj A)).app
            (op ((smallEtaleBaseChange p').obj (toX.obj W))) a :=
        constSheafPushforwardUnit_toSheafify p' A (toX.obj W) a
      exact (hm.trans (congrArg (eZ.obj.map isoP.op)
        ((hnat_p_s.trans (congrArg _ hsW)).trans hu))).trans (etaleConstObj_map_toSheafify A isoP a)
    have hspq_eq : F_Z.obj.map tZ.op s_pq =
        eZ.obj.map (toZ.map tZ ≫ isoPQ ≫
          (smallEtaleBaseChangeComp' p' q' pq' hpq').hom.app _).op
          (uP.hom.app _ s) := by
      have hβz := ConcreteCategory.congr_hom
        (toEtaleSitePushforwardBaseChangeIso_hom_app_app' B pq eZ U.unop.1)
        (φ.hom.app (op (toY.obj U.unop.1)) s)
      have hc := ConcreteCategory.congr_hom (smallEtalePushforwardAbComp'_hom_app_hom_app p' q' pq'
        hpq' eZ (op (toY.obj U.unop.1))) (uP.hom.app _ s)
      have h1 : F_Z.obj.map tZ.op s_pq = eZ.obj.map (toZ.map tZ).op (eZ.obj.map isoPQ.op
          (eZ.obj.map ((smallEtaleBaseChangeComp' p' q' pq' _).hom.app (toY.obj U.unop.1)).op
            (uP.hom.app _ s))) :=
        congrArg (eZ.obj.map (toZ.map tZ).op) (hβz.trans (congrArg _ hc))
      exact h1.trans (by simp only [op_comp, Functor.map_comp]; rfl)
    exact hspq_eq.trans ((congrArg (fun m => eZ.obj.map m.op _) htri).trans hstep2)
  have hfinal : (Limits.Sigma.π S_pq x₀) ((stalkPushforwardIsoDirectSum B pq y F_Z).hom
      (colimit.ι D_Ypq U s_pq)) =
      colimit.ι ((Functor.Elements.π (geometricPointFiber B Z.1 Z.property y_pq)).op ⋙ F_Z.obj)
        (op Wz) (F_Z.obj.map tZ.op s_pq) :=
    ConcreteCategory.congr_hom hgerm_pq s_pq
  have hι : etaleStalkMap B Y.1 Y.property y (ρY.map φ ≫ β_pq) (colimit.ι D_Y U s) =
      colimit.ι D_Ypq U s_pq :=
    ConcreteCategory.congr_hom (etaleStalkMap_ι B Y.1 Y.property y (ρY.map φ ≫ β_pq) U.unop) s
  have hlhs : lhsHom (colimit.ι D_Y U s) = (constStalkIso B Z y_pq A).hom
      ((Limits.Sigma.π S_pq x₀) ((stalkPushforwardIsoDirectSum B pq y F_Z).hom
        (colimit.ι D_Ypq U s_pq))) :=
    congrArg (fun w => (constStalkIso B Z y_pq A).hom
      ((Limits.Sigma.π S_pq x₀) ((stalkPushforwardIsoDirectSum B pq y F_Z).hom w))) hι
  exact hlhs.trans ((congrArg (constStalkIso B Z y_pq A).hom
    (hfinal.trans (congrArg _ hres_pq))).trans (constStalkIso_germ B Z y_pq A Wz a))

end ConstantSheafStalks

/-! ## Section 2: Short Exactness of the Normalization Complex on Geometric Stalks -/

section NormalizationShortExact

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

set_option backward.isDefEq.respectTransparency false in
/-- Stalk of a finite biproduct of finite pushforwards of constant sheaves decomposes as the
product over the index type of functions on geometric lifts. -/
private def biproductFinitePushforwardStalkEquiv (B : BigEtaleSite.{u}) {Y : B.Scheme}
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (X : ι → B.Scheme) (f : ∀ i : ι, X i ⟶ Y) [∀ i, IsFinite (B.inclusion.map (f i))]
    (y : GeometricPoint Y.1) (A : AddCommGrpCat.{u + 1}) :
    let ρ := (SmallEtale.sheafEquiv B Y.1 Y.property AddCommGrpCat.{u + 1}).inverse
    let Φ := sheafToPresheaf (SmallEtale.topology B Y.1 Y.property) AddCommGrpCat.{u + 1} ⋙
      etaleStalkPresheafFunctor B Y.1 Y.property y AddCommGrpCat.{u + 1}
    Φ.obj (ρ.obj (⨁ fun i : ι =>
        (smallEtalePushforwardAb (B.inclusion.map (f i))).obj (etaleConstObj (X i).1 A))) ≃+
      (∀ i : ι, GeometricLifts B (f i) y → A) := by
  intro ρ Φ
  let G : ι → Sheaf Y.1.smallEtaleTopology AddCommGrpCat.{u + 1} := fun i =>
    (smallEtalePushforwardAb (B.inclusion.map (f i))).obj (etaleConstObj (X i).1 A)
  refine
    { toFun := fun z i => finitePushforwardConstStalkEquiv B (f i) y A
        ((Φ.map (ρ.map (biproduct.π G i))).hom z)
      invFun := fun g => ∑ i : ι,
        (Φ.map (ρ.map (biproduct.ι G i))).hom
          ((finitePushforwardConstStalkEquiv B (f i) y A).symm (g i))
      map_add' := fun _ _ => by ext i x; simp
      left_inv := fun z => by
        have htot : ∑ i : ι, (Φ.map (ρ.map (biproduct.π G i))) ≫
            (Φ.map (ρ.map (biproduct.ι G i))) = 𝟙 _ := by
          simp only [← Functor.map_comp, ← Functor.map_sum, biproduct.total,
            CategoryTheory.Functor.map_id]
        have hz := ConcreteCategory.congr_hom htot z
        rw [ConcreteCategory.id_apply, ab_hom_sum_apply] at hz
        simpa only [ConcreteCategory.comp_apply, AddEquiv.symm_apply_apply] using hz
      right_inv := fun g => by
        funext i x
        change (finitePushforwardConstStalkEquiv B (f i) y A
          ((Φ.map (ρ.map (biproduct.π G i))).hom (∑ j : ι, _))) x = g i x
        rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
        · have h1 : ρ.map (biproduct.ι G i) ≫ ρ.map (biproduct.π G i) = 𝟙 _ := by
            rw [← Functor.map_comp, biproduct.ι_π_self, CategoryTheory.Functor.map_id]
          have h2 : Φ.map (ρ.map (biproduct.ι G i)) ≫ Φ.map (ρ.map (biproduct.π G i)) = 𝟙 _ := by
            rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id]
          change (finitePushforwardConstStalkEquiv B (f i) y A
            ((Φ.map (ρ.map (biproduct.ι G i)) ≫ Φ.map (ρ.map (biproduct.π G i))) _)) x = g i x
          rw [h2, ConcreteCategory.id_apply, AddEquiv.apply_symm_apply]
        · intro j _ hji
          have h1 : ρ.map (biproduct.ι G j) ≫ ρ.map (biproduct.π G i) = 0 := by
            rw [← Functor.map_comp, biproduct.ι_π_ne G hji, Functor.map_zero]
          have h2 : Φ.map (ρ.map (biproduct.ι G j)) ≫ Φ.map (ρ.map (biproduct.π G i)) = 0 := by
            rw [← Functor.map_comp, h1, Functor.map_zero]
          change (finitePushforwardConstStalkEquiv B (f i) y A
            ((Φ.map (ρ.map (biproduct.ι G j)) ≫ Φ.map (ρ.map (biproduct.π G i))) _)) x = 0
          rw [h2]; simp
        · intro hi; exact absurd (Finset.mem_univ i) hi }

/-- **Exactness of the normalization short complex** on `M.specialFibre.smallEtaleTopology`. -/
theorem normShortComplexObj_shortExact (M : SemistableModel p L H) (A : AddCommGrpCat.{u + 1}) :
    (normShortComplexObj M A).ShortExact := by
  classical
  let S₀ : Set Scheme.{u} := {M.specialFibre, Spec (.of (residueAlgCl L))} ∪
    Set.range (fun v : M.graph.V => (M.graph.C v).toScheme)
  have _ : Small.{u} ({M.specialFibre, Spec (.of (residueAlgCl L))} : Set Scheme.{u}) := small_pair _ _
  have _ : Small.{u} (Set.range (fun v : M.graph.V => (M.graph.C v).toScheme)) := small_range _
  have _ : Small.{u} S₀ := small_union _ _
  let B := BigEtaleSite.ofSet S₀
  have hX₀ : B.Contains M.specialFibre := BigEtaleSite.contains_ofSet S₀ (Or.inl (Set.mem_insert _ _))
  have hSk : B.Contains (Spec (.of (residueAlgCl L))) :=
    BigEtaleSite.contains_ofSet S₀ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hCv : ∀ v : M.graph.V, B.Contains (M.graph.C v).toScheme := fun v =>
    BigEtaleSite.contains_ofSet S₀ (Or.inr ⟨v, rfl⟩)
  let bX₀ : B.Scheme := B.obj M.specialFibre hX₀
  let bSk : B.Scheme := B.obj (Spec (.of (residueAlgCl L))) hSk
  let bCv : M.graph.V → B.Scheme := fun v => B.obj (M.graph.C v).toScheme (hCv v)
  let νB : ∀ v : M.graph.V, bCv v ⟶ bX₀ := fun v => ObjectProperty.homMk (M.norm.ν_v v)
  let iB : ∀ e : M.graph.E, bSk ⟶ bX₀ := fun e => ObjectProperty.homMk (nodeClosedPoint M e)
  let pSrcB : ∀ e : M.graph.E, bSk ⟶ bCv (M.graph.src e) := fun e => ObjectProperty.homMk (pSrcPoint M e)
  let pDstB : ∀ e : M.graph.E, bSk ⟶ bCv (M.graph.dst e) := fun e => ObjectProperty.homMk (pDstPoint M e)
  have hνB : ∀ v, B.inclusion.map (νB v) = M.norm.ν_v v := fun _ => rfl
  have hiB : ∀ e, B.inclusion.map (iB e) = nodeClosedPoint M e := fun _ => rfl
  have hpSrcB : ∀ e, iB e = pSrcB e ≫ νB (M.graph.src e) := fun e =>
    B.inclusion.map_injective (pSrcPoint_comp_ν M e).symm
  have hpDstB : ∀ e, iB e = pDstB e ≫ νB (M.graph.dst e) := fun e =>
    B.inclusion.map_injective (pDstPoint_comp_ν M e).symm
  let ρ := (SmallEtale.sheafEquiv B M.specialFibre hX₀ AddCommGrpCat.{u + 1}).inverse
  let T := normShortComplexObj M A; let TB := T.map ρ
  -- Check stalk short exactness at every geometric point `y : GeometricPoint M.specialFibre`.
  have hstalk : ∀ y : GeometricPoint M.specialFibre,
      let Φ := sheafToPresheaf (SmallEtale.topology B M.specialFibre hX₀) AddCommGrpCat.{u + 1} ⋙
        etaleStalkPresheafFunctor B M.specialFibre hX₀ y AddCommGrpCat.{u + 1}
      Function.Injective (Φ.map TB.f).hom ∧
      (∀ b : Φ.obj TB.X₂, (Φ.map TB.g).hom b = 0 ↔ ∃ a : Φ.obj TB.X₁, (Φ.map TB.f).hom a = b) ∧
      Function.Surjective (Φ.map TB.g).hom := by
    intro y Φ
    have _ : ∀ v, IsFinite (B.inclusion.map (νB v)) := fun v => inferInstanceAs (IsFinite (M.norm.ν_v v))
    have _ : ∀ e, IsFinite (B.inclusion.map (iB e)) := fun e =>
      inferInstanceAs (IsFinite (nodeClosedPoint M e))
    let G_V : M.graph.V → Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1} := fun v =>
      (smallEtalePushforwardAb (M.norm.ν_v v)).obj (etaleConstObj (M.graph.C v).toScheme A)
    let G_E : M.graph.E → Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1} := fun e =>
      (smallEtalePushforwardAb (nodeClosedPoint M e)).obj (etaleConstObj (Spec (.of (residueAlgCl L))) A)
    let e1 : Φ.obj TB.X₁ ≃+ A := (constStalkIso B bX₀ y A).addCommGroupIsoToAddEquiv
    let e2 : Φ.obj TB.X₂ ≃+ (∀ v : M.graph.V, GeometricLifts B (νB v) y → A) :=
      biproductFinitePushforwardStalkEquiv B bCv νB y A
    let e3 : Φ.obj TB.X₃ ≃+ (∀ e : M.graph.E, GeometricLifts B (iB e) y → A) :=
      biproductFinitePushforwardStalkEquiv B (fun _ => bSk) iB y A
    have hf_eval : ∀ a : A, e2 ((Φ.map TB.f).hom (e1.symm a)) = fun _ _ => a := fun a => by
      funext v x
      have hTf : T.f ≫ biproduct.π G_V v = constSheafPushforwardUnit (M.norm.ν_v v) A :=
        biproduct.lift_π _ v
      have hcomp : TB.f ≫ ρ.map (biproduct.π G_V v) =
          ρ.map (constSheafPushforwardUnit (B.inclusion.map (νB v)) A) :=
        (ρ.map_comp T.f (biproduct.π G_V v)).symm.trans (congrArg ρ.map hTf)
      have h1 : (Φ.map (ρ.map (biproduct.π G_V v))).hom ((Φ.map TB.f).hom (e1.symm a)) =
          (Φ.map (ρ.map (constSheafPushforwardUnit (B.inclusion.map (νB v)) A))).hom (e1.symm a) :=
        ConcreteCategory.congr_hom
          ((Φ.map_comp TB.f (ρ.map (biproduct.π G_V v))).symm.trans (congrArg Φ.map hcomp))
          (e1.symm a)
      exact (congrFun (congrArg (finitePushforwardConstStalkEquiv B (νB v) y A) h1) x).trans
        (congrFun (finitePushforwardConstStalkEquiv_unit B (νB v) y A a) x)
    have he1 : ∀ a : Φ.obj TB.X₁, e2 ((Φ.map TB.f).hom a) = fun _ _ => e1 a := fun a => by
      have := hf_eval (e1 a); rwa [e1.symm_apply_apply] at this
    have hg_eval : ∀ z : Φ.obj TB.X₂, ∀ e : M.graph.E, ∀ x₀ : GeometricLifts B (iB e) y,
        e3 ((Φ.map TB.g).hom z) e x₀ =
          e2 z (M.graph.dst e) ⟨x₀.1 ≫ pDstPoint M e, by
            rw [Category.assoc, hνB, pDstPoint_comp_ν, ← hiB, x₀.2]⟩ -
          e2 z (M.graph.src e) ⟨x₀.1 ≫ pSrcPoint M e, by
            rw [Category.assoc, hνB, pSrcPoint_comp_ν, ← hiB, x₀.2]⟩ := fun z e x₀ => by
      have hTg : T.g ≫ biproduct.π G_E e = normEvDst M A e - normEvSrc M A e :=
        biproduct.lift_π _ e
      have hcomp : TB.g ≫ ρ.map (biproduct.π G_E e) =
          ρ.map (normEvDst M A e) - ρ.map (normEvSrc M A e) :=
        (ρ.map_comp T.g (biproduct.π G_E e)).symm.trans
          ((congrArg ρ.map hTg).trans ρ.map_sub)
      have hstep : (Φ.map (ρ.map (biproduct.π G_E e))).hom ((Φ.map TB.g).hom z) =
          (Φ.map (ρ.map (normEvDst M A e))).hom z - (Φ.map (ρ.map (normEvSrc M A e))).hom z :=
        ConcreteCategory.congr_hom
          ((Φ.map_comp TB.g (ρ.map (biproduct.π G_E e))).symm.trans
            ((congrArg Φ.map hcomp).trans Φ.map_sub)) z
      have hev : ∀ (v : M.graph.V) (pB : bSk ⟶ bCv v) (hp : iB e = pB ≫ νB v),
          finitePushforwardConstStalkEquiv B (iB e) y A
              ((Φ.map (ρ.map (biproduct.π G_V v ≫
                (smallEtalePushforwardAb (B.inclusion.map (νB v))).map
                  (constSheafPushforwardUnit (B.inclusion.map pB) A) ≫
                (smallEtalePushforwardAbComp' (B.inclusion.map pB)
                  (B.inclusion.map (νB v)) (B.inclusion.map (iB e))
                  (by rw [hp, B.inclusion.map_comp])).hom.app _))).hom z) x₀ =
            e2 z v ⟨x₀.1 ≫ B.inclusion.map pB, by
              rw [Category.assoc, ← B.inclusion.map_comp, ← hp, x₀.2]⟩ := fun v pB hp => by
        let φ := (smallEtalePushforwardAb (B.inclusion.map (νB v))).map
            (constSheafPushforwardUnit (B.inclusion.map pB) A) ≫
          (smallEtalePushforwardAbComp' (B.inclusion.map pB)
            (B.inclusion.map (νB v)) (B.inclusion.map (iB e))
            (by rw [hp, B.inclusion.map_comp])).hom.app _
        have hcomp_v : (Φ.map (ρ.map (biproduct.π G_V v ≫ φ))).hom z =
            etaleStalkMap B M.specialFibre hX₀ y (ρ.map φ)
              ((Φ.map (ρ.map (biproduct.π G_V v))).hom z) :=
          ConcreteCategory.congr_hom
            ((congrArg Φ.map (ρ.map_comp (biproduct.π G_V v) φ)).trans
              (Φ.map_comp (ρ.map (biproduct.π G_V v)) (ρ.map φ))) z
        exact (congrFun (congrArg (finitePushforwardConstStalkEquiv B (iB e) y A) hcomp_v) x₀).trans
          (congrFun (finitePushforwardConstStalkEquiv_comp_unit B pB (νB v) (iB e) hp y A
            ((Φ.map (ρ.map (biproduct.π G_V v))).hom z)) x₀)
      have heval : finitePushforwardConstStalkEquiv B (iB e) y A
            ((Φ.map (ρ.map (biproduct.π G_E e))).hom ((Φ.map TB.g).hom z)) x₀ =
          finitePushforwardConstStalkEquiv B (iB e) y A
            ((Φ.map (ρ.map (normEvDst M A e))).hom z) x₀ -
          finitePushforwardConstStalkEquiv B (iB e) y A
            ((Φ.map (ρ.map (normEvSrc M A e))).hom z) x₀ :=
        congrFun ((congrArg (finitePushforwardConstStalkEquiv B (iB e) y A) hstep).trans
          (map_sub (finitePushforwardConstStalkEquiv B (iB e) y A) _ _)) x₀
      exact heval.trans (congrArg₂ (· - ·)
        (hev (M.graph.dst e) (pDstB e) (hpDstB e))
        (hev (M.graph.src e) (pSrcB e) (hpSrcB e)))
    let pt := IsLocalRing.closedPoint y.residueField
    by_cases hnode : ∃ e₀ : M.graph.E, y.hom pt = (M.norm.nodeIso e₀).1
    · obtain ⟨e₀, he₀⟩ := hnode
      let s₀ : y.source ⟶ Spec (.of (residueAlgCl L)) := y.hom ≫ specialFibreStr M
      have hx₀_comp : s₀ ≫ B.inclusion.map (iB e₀) = y.hom := by
        rw [hiB]; exact (eq_comp_pointOfClosedPoint (specialFibreStr M) _ (node_isClosed M e₀)
          y.hom he₀).symm
      let x₀ : GeometricLifts B (iB e₀) y := ⟨s₀, hx₀_comp⟩
      let x_src : GeometricLifts B (νB (M.graph.src e₀)) y :=
        ⟨s₀ ≫ pSrcPoint M e₀, by rw [Category.assoc, hνB, pSrcPoint_comp_ν, ← hiB, hx₀_comp]⟩
      let x_dst : GeometricLifts B (νB (M.graph.dst e₀)) y :=
        ⟨s₀ ≫ pDstPoint M e₀, by rw [Category.assoc, hνB, pDstPoint_comp_ν, ← hiB, hx₀_comp]⟩
      have huniq_i : ∀ e (x : GeometricLifts B (iB e) y), ∃ he : e = e₀, x = he ▸ x₀ := fun e x => by
        have hpt : (M.norm.nodeIso e).1 = (M.norm.nodeIso e₀).1 := by
          have h1 : (nodeClosedPoint M e) (x.1 pt) = y.hom pt := by
            have hx : x.1 ≫ nodeClosedPoint M e = y.hom := by rw [← hiB]; exact x.2
            exact (Scheme.Hom.comp_apply _ _ _).symm.trans
              (congrArg (fun m : y.source ⟶ M.specialFibre => m pt) hx)
          dsimp only [nodeClosedPoint] at h1; rw [pointOfClosedPoint_apply] at h1
          exact h1.trans he₀
        have he : e = e₀ := M.norm.nodeIso.injective (Subtype.ext hpt)
        subst he; refine ⟨rfl, Subtype.ext ?_⟩
        have h1 : x.1 ≫ (nodeClosedPoint M e ≫ specialFibreStr M) = s₀ := by
          rw [← Category.assoc, ← hiB, x.2]
        dsimp only [nodeClosedPoint] at h1; rw [pointOfClosedPoint_comp, Category.comp_id] at h1
        exact h1
      have hlifts_ν : ∀ v (x : GeometricLifts B (νB v) y),
          (⟨v, x⟩ : Σ w, GeometricLifts B (νB w) y) = ⟨M.graph.src e₀, x_src⟩ ∨
          (⟨v, x⟩ : Σ w, GeometricLifts B (νB w) y) = ⟨M.graph.dst e₀, x_dst⟩ := fun v x => by
        have hpt : (M.norm.ν_v v).base (x.1 pt) = (M.norm.nodeIso e₀).1 := by
          have h1 : (M.norm.ν_v v).base (x.1 pt) = y.hom pt := by
            have hx : x.1 ≫ M.norm.ν_v v = y.hom := by rw [← hνB]; exact x.2
            exact (Scheme.Hom.comp_apply _ _ _).symm.trans
              (congrArg (fun m : y.source ⟶ M.specialFibre => m pt) hx)
          exact h1.trans he₀
        rcases (M.norm.ν_node_fiber e₀ v _).mp hpt with h | h
        · obtain ⟨hv, hpt_heq⟩ := Sigma.mk.inj h; subst v
          left; refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          have := eq_comp_pointOfClosedPoint (M.graph.C (M.graph.src e₀)).str (M.norm.p_src e₀)
            (p_src_isClosed M e₀) x.1 (eq_of_heq hpt_heq)
          have hstr : x.1 ≫ (M.graph.C (M.graph.src e₀)).str = s₀ := by
            rw [← M.norm.ν_v_over, ← Category.assoc, ← hνB, x.2]
          exact this.trans (congrArg (· ≫ pSrcPoint M e₀) hstr)
        · obtain ⟨hv, hpt_heq⟩ := Sigma.mk.inj h; subst v
          right; refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          have := eq_comp_pointOfClosedPoint (M.graph.C (M.graph.dst e₀)).str (M.norm.p_dst e₀)
            (p_dst_isClosed M e₀) x.1 (eq_of_heq hpt_heq)
          have hstr : x.1 ≫ (M.graph.C (M.graph.dst e₀)).str = s₀ := by
            rw [← M.norm.ν_v_over, ← Category.assoc, ← hνB, x.2]
          exact this.trans (congrArg (· ≫ pDstPoint M e₀) hstr)
      have hne_sd : (⟨M.graph.src e₀, x_src⟩ : Σ w, GeometricLifts B (νB w) y) ≠
          ⟨M.graph.dst e₀, x_dst⟩ := fun h => by
        apply M.norm.p_src_ne_p_dst e₀
        have heval := congrArg (fun p : Σ w : M.graph.V, GeometricLifts B (νB w) y =>
          (⟨p.1, p.2.1 pt⟩ : Σ w : M.graph.V, (M.graph.C w).toScheme)) h
        have hsrc : x_src.1 pt = M.norm.p_src e₀ := by
          change (pSrcPoint M e₀) (s₀ pt) = _; exact pointOfClosedPoint_apply _ _ _ _
        have hdst : x_dst.1 pt = M.norm.p_dst e₀ := by
          change (pDstPoint M e₀) (s₀ pt) = _; exact pointOfClosedPoint_apply _ _ _ _
        simpa only [hsrc, hdst] using heval
      refine ⟨?_, ?_, ?_⟩
      · intro a₁ a₂ ha; apply e1.injective
        have h1 := congrFun (congrFun (congrArg e2 ha) (M.graph.src e₀)) x_src
        rw [he1, he1] at h1; exact h1
      · intro b
        refine ⟨fun hb => ?_, fun ⟨a, ha⟩ => by
          subst ha; apply e3.injective; funext e x
          rw [map_zero, Pi.zero_apply, Pi.zero_apply, hg_eval, he1, sub_self]⟩
        have h0 := congrFun (congrFun (congrArg e3 hb) e₀) x₀
        rw [map_zero, Pi.zero_apply, Pi.zero_apply, hg_eval] at h0
        have heq_sd : e2 b (M.graph.dst e₀) x_dst = e2 b (M.graph.src e₀) x_src := sub_eq_zero.mp h0
        refine ⟨e1.symm (e2 b (M.graph.src e₀) x_src), e2.injective ?_⟩
        rw [hf_eval]; funext v x
        rcases hlifts_ν v x with h | h
        · obtain ⟨rfl, hxe⟩ := Sigma.mk.inj h; rw [eq_of_heq hxe]
        · obtain ⟨rfl, hxe⟩ := Sigma.mk.inj h; rw [eq_of_heq hxe, heq_sd]
      · intro c
        let bfun : ∀ v, GeometricLifts B (νB v) y → A := fun v x =>
          if (⟨v, x⟩ : Σ w, GeometricLifts B (νB w) y) = ⟨M.graph.dst e₀, x_dst⟩ then e3 c e₀ x₀
          else 0
        refine ⟨e2.symm bfun, e3.injective ?_⟩
        funext e x; obtain ⟨rfl, rfl⟩ := huniq_i e x
        rw [hg_eval, e2.apply_symm_apply]; dsimp only [bfun]
        rw [ite_eq_left rfl, ite_eq_right hne_sd, sub_zero]
    · push Not at hnode
      have hempty_i : ∀ e, IsEmpty (GeometricLifts B (iB e) y) := fun e => ⟨fun x => by
        have h1 : (nodeClosedPoint M e) (x.1 pt) = y.hom pt := by
          have hx : x.1 ≫ nodeClosedPoint M e = y.hom := by rw [← hiB]; exact x.2
          exact (Scheme.Hom.comp_apply _ _ _).symm.trans
            (congrArg (fun m : y.source ⟶ M.specialFibre => m pt) hx)
        dsimp only [nodeClosedPoint] at h1; rw [pointOfClosedPoint_apply] at h1
        exact hnode e h1.symm⟩
      obtain ⟨⟨v₀, ⟨g₀, hg₀⟩⟩, _, huniq_ν⟩ := existsUnique_geomLift_of_smooth M y.hom hnode
      let x₀ : GeometricLifts B (νB v₀) y := ⟨g₀, by rw [hνB]; exact hg₀⟩
      have huniq_lift : ∀ v (x : GeometricLifts B (νB v) y),
          (⟨v, x⟩ : Σ w, GeometricLifts B (νB w) y) = ⟨v₀, x₀⟩ := fun v x => by
        have h := huniq_ν ⟨v, ⟨x.1, by rw [← hνB]; exact x.2⟩⟩ trivial
        obtain ⟨rfl, hge⟩ := Sigma.mk.inj h
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Subtype.val (eq_of_heq hge))))
      refine ⟨fun a₁ a₂ ha => e1.injective (by
          have h1 := congrFun (congrFun (congrArg e2 ha) v₀) x₀; rw [he1, he1] at h1; exact h1),
        fun b => ⟨fun _ => ⟨e1.symm (e2 b v₀ x₀), e2.injective (by
          rw [hf_eval]; funext v x
          obtain ⟨rfl, hxe⟩ := Sigma.mk.inj (huniq_lift v x); rw [eq_of_heq hxe])⟩,
          fun _ => e3.injective (funext fun e => funext fun x => (hempty_i e).elim x)⟩,
        fun _ => ⟨0, e3.injective (funext fun e => funext fun x => (hempty_i e).elim x)⟩⟩
  -- Transfer exactness, mono, and epi from geometric stalks via `exact_iff_etaleStalk_exact`.
  have hexB : TB.Exact :=
    (exact_iff_etaleStalk_exact.{u, 0} B M.specialFibre hX₀ TB).mpr fun y => (hstalk y).2.1
  have hmonoB : Mono TB.f := by
    let S₀ : ShortComplex (Sheaf (SmallEtale.topology B M.specialFibre hX₀) AddCommGrpCat.{u + 1}) :=
      ShortComplex.mk (0 : TB.X₁ ⟶ TB.X₁) TB.f (by simp)
    refine (S₀.exact_iff_mono rfl).mp
      ((exact_iff_etaleStalk_exact.{u, 0} B M.specialFibre hX₀ S₀).mpr fun y b => ?_)
    let Φ := sheafToPresheaf (SmallEtale.topology B M.specialFibre hX₀) AddCommGrpCat.{u + 1} ⋙
      etaleStalkPresheafFunctor B M.specialFibre hX₀ y AddCommGrpCat.{u + 1}
    refine ⟨fun hb => ⟨0, by rw [(hstalk y).1 (hb.trans (map_zero _).symm), map_zero]⟩, ?_⟩
    rintro ⟨a, rfl⟩; change (Φ.map TB.f).hom ((Φ.map (0 : TB.X₁ ⟶ TB.X₁)).hom a) = 0
    rw [Functor.map_zero]; simp
  have hepiB : Epi TB.g := by
    let S₁ : ShortComplex (Sheaf (SmallEtale.topology B M.specialFibre hX₀) AddCommGrpCat.{u + 1}) :=
      ShortComplex.mk TB.g (0 : TB.X₃ ⟶ TB.X₃) (by simp)
    refine (S₁.exact_iff_epi rfl).mp
      ((exact_iff_etaleStalk_exact.{u, 0} B M.specialFibre hX₀ S₁).mpr fun y c =>
        ⟨fun _ => (hstalk y).2.2 c, fun _ => ?_⟩)
    let Φ := sheafToPresheaf (SmallEtale.topology B M.specialFibre hX₀) AddCommGrpCat.{u + 1} ⋙
      etaleStalkPresheafFunctor B M.specialFibre hX₀ y AddCommGrpCat.{u + 1}
    change (Φ.map (0 : TB.X₃ ⟶ TB.X₃)).hom c = 0; rw [Functor.map_zero]; rfl
  have hSE_B : TB.ShortExact := { exact := hexB, mono_f := hmonoB, epi_g := hepiB }
  let E := SmallEtale.sheafEquiv B M.specialFibre hX₀ AddCommGrpCat.{u + 1}
  have _ : PreservesBinaryBiproducts E.functor :=
    preservesBinaryBiproducts_of_preservesBinaryProducts E.functor
  have _ : E.functor.Additive := E.functor.additive_of_preservesBinaryBiproducts
  exact ShortComplex.shortExact_of_iso (ShortComplex.mapNatIso T E.counitIso)
    (hSE_B.map_of_exact E.functor)

end NormalizationShortExact

end SimplyBranched.Conductors.DDMM
