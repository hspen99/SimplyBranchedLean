/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.RepresentationTheory.Basic

/-!
# `ℓ`-Adic Pro-Étale Cohomology and Galois Action on `H¹_ét(C_{K̄}, ℚ_ℓ)`

Defines `geomBaseChange`, the `ℤ_[ℓ]`-module structure on `X.EllAdicCohomology ℓ n`,
functorial pullbacks along scheme isomorphisms `h : X ≅ Y`, and the Galois representation
`elladicH1Rep : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) (elladicH1 C ℓ)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.WildConductor

open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped TensorProduct IntermediateField NNReal Polynomial nonZeroDivisors

universe u

section ElladicAction

/-- Geometric base change `C ×_K Spec K̄` of a smooth curve `C` over `K`. -/
def geomBaseChange {K : Type u} [Field K] (C : SmoothCurve K) : Scheme.{u} :=
  Limits.pullback C.str
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

/-- Multiplication by `c : ℤ_[ℓ]` as a continuous endomorphism of `ℤ_[ℓ]`. -/
def mulPadicIntCont {ℓ : ℕ} [Fact ℓ.Prime] (c : ℤ_[ℓ]) :
    ContinuousMap ℤ_[ℓ] ℤ_[ℓ] where
  toFun a := c * a
  continuous_toFun := continuous_const.mul continuous_id

/-- Multiplication by `c : ℤ_[ℓ]` on the presheaf `continuousMapPresheafAb (ℤ_[ℓ])`. -/
def mulEllAdicPresheaf (ℓ : ℕ) [Fact ℓ.Prime] (c : ℤ_[ℓ]) :
    continuousMapPresheafAb.{0} (ℤ_[ℓ]) ⟶ continuousMapPresheafAb.{0} (ℤ_[ℓ]) where
  app U := AddCommGrpCat.ofHom
    { toFun := fun f => (mulPadicIntCont c).comp f
      map_zero' := ContinuousMap.ext fun x => by simp [mulPadicIntCont]
      map_add' := fun f g => ContinuousMap.ext fun x => by simp [mulPadicIntCont, mul_add] }
  naturality _ _ _ :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => ContinuousMap.ext fun _ => rfl)

lemma mulEllAdicPresheaf_one {ℓ : ℕ} [Fact ℓ.Prime] :
    mulEllAdicPresheaf ℓ 1 = 𝟙 _ :=
  NatTrans.ext <| funext fun _ =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ =>
      ContinuousMap.ext fun _ => by
        dsimp [mulEllAdicPresheaf, mulPadicIntCont]
        exact one_mul _

lemma mulEllAdicPresheaf_zero {ℓ : ℕ} [Fact ℓ.Prime] :
    mulEllAdicPresheaf ℓ 0 = 0 :=
  NatTrans.ext <| funext fun _ =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ =>
      ContinuousMap.ext fun _ => by
        dsimp [mulEllAdicPresheaf, mulPadicIntCont]
        exact zero_mul _

lemma mulEllAdicPresheaf_add {ℓ : ℕ} [Fact ℓ.Prime] (a b : ℤ_[ℓ]) :
    mulEllAdicPresheaf ℓ (a + b) = mulEllAdicPresheaf ℓ a + mulEllAdicPresheaf ℓ b :=
  NatTrans.ext <| funext fun _ =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ =>
      ContinuousMap.ext fun _ => by
        dsimp [mulEllAdicPresheaf, mulPadicIntCont]
        exact add_mul _ _ _

lemma mulEllAdicPresheaf_mul {ℓ : ℕ} [Fact ℓ.Prime] (a b : ℤ_[ℓ]) :
    mulEllAdicPresheaf ℓ (a * b) = mulEllAdicPresheaf ℓ b ≫ mulEllAdicPresheaf ℓ a :=
  NatTrans.ext <| funext fun _ =>
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ =>
      ContinuousMap.ext fun _ => by
        dsimp [mulEllAdicPresheaf, mulPadicIntCont]
        exact mul_assoc _ _ _

/-- Induced endomorphism of `X.ellAdicSheaf ℓ` given by scalar multiplication by `c : ℤ_[ℓ]`. -/
def ellAdicSheafSMul (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (c : ℤ_[ℓ]) :
    X.ellAdicSheaf ℓ ⟶ X.ellAdicSheaf ℓ :=
  ((Scheme.ProEt.forget X ⋙ Over.forget _).sheafPushforwardContinuous _ _
    Scheme.proetaleTopology).map ⟨mulEllAdicPresheaf ℓ c⟩

/-- Induced endomorphism of the universe-lifted sheaf defining `X.EllAdicCohomology ℓ n`. -/
def ellAdicCohomologySheafSMul (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (c : ℤ_[ℓ]) :
    (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) :=
  (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).map
    (ellAdicSheafSMul X ℓ c)

set_option backward.isDefEq.respectTransparency false in
/-- `ℤ_[ℓ]`-module structure on `X.EllAdicCohomology ℓ n`. -/
instance instModulePadicIntEllAdicCohomology (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Module ℤ_[ℓ] (X.EllAdicCohomology ℓ n) where
  smul c x := Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ c) n x
  one_smul x := by
    have h1 : ellAdicCohomologySheafSMul X ℓ 1 = 𝟙 _ := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨f⟩
      dsimp [ellAdicCohomologySheafSMul, ellAdicSheafSMul, mulEllAdicPresheaf, mulPadicIntCont]
      exact congrArg ULift.up (ContinuousMap.ext fun y => one_mul _)
    change Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ 1) n x = x
    rw [h1]
    exact Sheaf.H.map_id_apply x
  mul_smul a b x := by
    have hm : ellAdicCohomologySheafSMul X ℓ (a * b) =
        ellAdicCohomologySheafSMul X ℓ b ≫ ellAdicCohomologySheafSMul X ℓ a := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨f⟩
      dsimp [ellAdicCohomologySheafSMul, ellAdicSheafSMul, mulEllAdicPresheaf, mulPadicIntCont]
      exact congrArg ULift.up (ContinuousMap.ext fun y => mul_assoc _ _ _)
    change x.comp (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ (a * b))) (add_zero n) =
      (x.comp (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ b)) (add_zero n)).comp
        (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ a)) (add_zero n)
    rw [hm, ← Abelian.Ext.mk₀_comp_mk₀,
      Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by lia)]
  smul_zero c := (Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ c) n).map_zero
  smul_add c x y := (Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ c) n).map_add x y
  add_smul a b x := by
    have ha : ellAdicCohomologySheafSMul X ℓ (a + b) =
        ellAdicCohomologySheafSMul X ℓ a + ellAdicCohomologySheafSMul X ℓ b := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨f⟩
      dsimp [ellAdicCohomologySheafSMul, ellAdicSheafSMul, mulEllAdicPresheaf, mulPadicIntCont]
      exact congrArg ULift.up (ContinuousMap.ext fun y => add_mul _ _ _)
    change Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ (a + b)) n x =
      Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ a) n x +
        Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ b) n x
    rw [ha]
    exact Sheaf.H.map_add_apply (ellAdicCohomologySheafSMul X ℓ a)
      (ellAdicCohomologySheafSMul X ℓ b) x
  zero_smul x := by
    have hz : ellAdicCohomologySheafSMul X ℓ 0 = 0 := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      rintro ⟨f⟩
      dsimp [ellAdicCohomologySheafSMul, ellAdicSheafSMul, mulEllAdicPresheaf, mulPadicIntCont]
      exact congrArg ULift.up (ContinuousMap.ext fun y => zero_mul _)
    change Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ 0) n x = 0
    have hzz : ellAdicCohomologySheafSMul X ℓ 0 + ellAdicCohomologySheafSMul X ℓ 0 =
        ellAdicCohomologySheafSMul X ℓ 0 := by rw [hz, zero_add]
    have h0 := Sheaf.H.map_add_apply (ellAdicCohomologySheafSMul X ℓ 0)
      (ellAdicCohomologySheafSMul X ℓ 0) x
    rw [hzz] at h0
    exact add_left_cancel (a := Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ 0) n x)
      (by simpa [add_zero] using h0.symm)

/-- The first `ℓ`-adic étale cohomology `H¹_ét(C_{K̄}, ℚ_ℓ) = ℚ_ℓ ⊗_{ℤ_ℓ} H¹(C_{K̄}, ℤ_ℓ)`. -/
def elladicH1 {K : Type u} [Field K] (C : SmoothCurve K) (ℓ : ℕ) [Fact ℓ.Prime] :
    Type (u + 1) :=
  ℚ_[ℓ] ⊗[ℤ_[ℓ]] ((geomBaseChange C).EllAdicCohomology ℓ 1)

instance instAddCommGroupElladicH1 {K : Type u} [Field K] (C : SmoothCurve K)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    AddCommGroup (elladicH1 C ℓ) :=
  inferInstanceAs (AddCommGroup (ℚ_[ℓ] ⊗[ℤ_[ℓ]] ((geomBaseChange C).EllAdicCohomology ℓ 1)))

instance instModulePadicElladicH1 {K : Type u} [Field K] (C : SmoothCurve K)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Module ℚ_[ℓ] (elladicH1 C ℓ) :=
  inferInstanceAs (Module ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] ((geomBaseChange C).EllAdicCohomology ℓ 1)))

section ProEtPullback

set_option backward.isDefEq.respectTransparency.types false in
/-- Post-composition functor `X.ProEt ⥤ Y.ProEt` along an isomorphism `f : X ⟶ Y`. -/
def proEtMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : X.ProEt ⥤ Y.ProEt where
  obj U := @Scheme.ProEt.mk Y U.left (U.hom ≫ f) inferInstance
  map {U V} g := MorphismProperty.Over.homMk g.left
    (by change g.left ≫ (V.hom ≫ f) = U.hom ≫ f
        rw [← Category.assoc, MorphismProperty.Over.w g])
  map_id _ := MorphismProperty.Over.Hom.ext rfl
  map_comp _ _ := MorphismProperty.Over.Hom.ext rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma proEtMap_obj_left {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] (U : X.ProEt) :
    ((proEtMap f).obj U).left = U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma proEtMap_map_left {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] {U V : X.ProEt} (g : U ⟶ V) :
    ((proEtMap f).map g).left = g.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Equivalence `X.ProEt ≌ Y.ProEt` induced by an isomorphism `h : X ≅ Y`. -/
def proEtEquiv {X Y : Scheme.{u}} (h : X ≅ Y) : X.ProEt ≌ Y.ProEt where
  functor := proEtMap h.hom
  inverse := proEtMap h.inv
  unitIso := NatIso.ofComponents (fun U => MorphismProperty.Over.isoMk (Iso.refl _)
    (by change 𝟙 U.left ≫ ((U.hom ≫ h.hom) ≫ h.inv) = U.hom; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))
  counitIso := NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk (Iso.refl _)
    (by change 𝟙 V.left ≫ V.hom = (V.hom ≫ h.inv) ≫ h.hom; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))
  functor_unitIso_comp _ :=
    MorphismProperty.Over.Hom.ext (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMap_preserves_precoverage {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    {U : X.ProEt} {R : Presieve U} (hR : R ∈ Scheme.ProEt.precoverage X U) :
    R.map (proEtMap f) ∈ Scheme.ProEt.precoverage Y ((proEtMap f).obj U) := by
  change (R.map (proEtMap f)).map (Scheme.ProEt.forget Y ⋙ Over.forget Y) ∈
    Scheme.proetalePrecoverage _
  have heq : (R.map (proEtMap f)).map (Scheme.ProEt.forget Y ⋙ Over.forget Y) =
      R.map (Scheme.ProEt.forget X ⋙ Over.forget X) := by
    funext Z g
    apply propext
    constructor
    · rintro ⟨⟨hq⟩⟩
      exact Presieve.map_map hq
    · rintro ⟨hq⟩
      exact Presieve.map_map (Presieve.map_map hq)
  rw [heq]
  exact hR

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtEquiv_functor_coverPreserving {X Y : Scheme.{u}} (h : X ≅ Y) :
    CoverPreserving (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y) (proEtEquiv h).functor where
  cover_preserve {U S} hS := by
    let e := proEtEquiv h
    have hpush_id : ∀ {A : X.ProEt} (T : Sieve A) {B : Y.ProEt} (g : B ⟶ e.functor.obj A),
        T.functorPushforward e.functor g ↔
          T (e.inverse.map g ≫ e.unitIso.inv.app A : e.inverse.obj B ⟶ A) := by
      intro A T B g
      constructor
      · rintro ⟨W, p, u, hp, rfl⟩
        have hnat := e.unitIso.inv.naturality p
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
        have hinv : (e.inverse.map u ≫ e.inverse.map (e.functor.map p) ≫ e.unitIso.inv.app A :
              e.inverse.obj B ⟶ A) =
            ((e.inverse.map u ≫ e.unitIso.inv.app W : e.inverse.obj B ⟶ W) ≫ p) := by
          rw [hnat, ← Category.assoc]
        rw [Functor.map_comp, Category.assoc, hinv]
        exact T.downward_closed hp _
      · intro hg
        refine ⟨e.inverse.obj B, (e.inverse.map g ≫ e.unitIso.inv.app A : e.inverse.obj B ⟶ A),
          e.counitIso.inv.app B, hg, ?_⟩
        have hc := e.counitIso.inv.naturality g
        have htri := e.counitInv_functor_comp A
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          Equivalence.counitInv, Equivalence.unitInv] at hc htri
        rw [Functor.map_comp, ← Category.assoc, ← hc, Category.assoc, htri, Category.comp_id]
    induction hS with
    | of A R hR =>
      rw [← Sieve.generate_map_eq_functorPushforward]
      exact Precoverage.generate_mem_toGrothendieck (proEtMap_preserves_precoverage h.hom hR)
    | top =>
      rw [Sieve.functorPushforward_top]
      exact GrothendieckTopology.top_mem _ _
    | pullback A T hT B f ih =>
      have hpb : (T.pullback f).functorPushforward e.functor =
          (T.functorPushforward e.functor).pullback (e.functor.map f) := by
        ext W g
        simp only [hpush_id, Sieve.pullback_apply]
        simp [Functor.map_comp, Category.assoc]
      rw [hpb]
      exact GrothendieckTopology.pullback_stable _ _ ih
    | transitive A R T hR hT ihR ihT =>
      refine GrothendieckTopology.transitive _ ihR _ ?_
      intro B g hg
      obtain ⟨W, p, u, hp, rfl⟩ := hg
      have hpb : (T.pullback p).functorPushforward e.functor =
          (T.functorPushforward e.functor).pullback (e.functor.map p) := by
        ext Z q
        simp only [hpush_id, Sieve.pullback_apply]
        simp [Functor.map_comp, Category.assoc]
      have hstep : (T.functorPushforward e.functor).pullback (e.functor.map p) ∈
          Scheme.ProEt.topology Y (e.functor.obj W) := hpb ▸ ihT hp
      rw [Sieve.pullback_comp]
      exact GrothendieckTopology.pullback_stable _ u hstep

set_option backward.isDefEq.respectTransparency.types false in
instance instFullProEtMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (proEtMap f).Full :=
  (proEtEquiv (asIso f)).fullyFaithfulFunctor.full

set_option backward.isDefEq.respectTransparency.types false in
instance instFaithfulProEtMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (proEtMap f).Faithful :=
  (proEtEquiv (asIso f)).fullyFaithfulFunctor.faithful

set_option backward.isDefEq.respectTransparency.types false in
instance instIsContinuousProEtMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (proEtMap f).IsContinuous (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed (Scheme.ProEt.topology Y) (proEtMap f)
      (fun {_ d} _ => ⟨(proEtEquiv (asIso f)).inverse.obj d,
        (proEtEquiv (asIso f)).counitIso.app d⟩))
    (proEtEquiv_functor_coverPreserving (asIso f))

set_option backward.isDefEq.respectTransparency.types false in
instance instIsContinuousProEtMapComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso f] [IsIso g] :
    (proEtMap f ⋙ proEtMap g).IsContinuous (Scheme.ProEt.topology X) (Scheme.ProEt.topology Z) :=
  Functor.isContinuous_comp (proEtMap f) (proEtMap g)
    (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y) (Scheme.ProEt.topology Z)

set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical isomorphism `proEtMap h.inv ⋙ proEtMap h.hom ≅ 𝟭 Y.ProEt` for `h : X ≅ Y`. -/
def proEtMapInvCompIso {X Y : Scheme.{u}} (h : X ≅ Y) :
    proEtMap h.inv ⋙ proEtMap h.hom ≅ 𝟭 Y.ProEt :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (Iso.refl U.left)
      (by change 𝟙 U.left ≫ U.hom = (U.hom ≫ h.inv) ≫ h.hom; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapInvCompIso_hom_app_left {X Y : Scheme.{u}} (h : X ≅ Y) (U : Y.ProEt) :
    ((proEtMapInvCompIso h).hom.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapInvCompIso_inv_app_left {X Y : Scheme.{u}} (h : X ≅ Y) (U : Y.ProEt) :
    ((proEtMapInvCompIso h).inv.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical isomorphism `proEtMap (𝟙 X) ≅ 𝟭 X.ProEt`. -/
def proEtMapIdIso (X : Scheme.{u}) :
    proEtMap (𝟙 X) ≅ 𝟭 X.ProEt :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (Iso.refl U.left)
      (by change 𝟙 U.left ≫ U.hom = U.hom ≫ 𝟙 X; simp))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapIdIso_hom_app_left (X : Scheme.{u}) (U : X.ProEt) :
    ((proEtMapIdIso X).hom.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapIdIso_inv_app_left (X : Scheme.{u}) (U : X.ProEt) :
    ((proEtMapIdIso X).inv.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Canonical isomorphism `proEtMap f ⋙ proEtMap g ≅ proEtMap (f ≫ g)`. -/
def proEtMapCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] [IsIso g] :
    proEtMap f ⋙ proEtMap g ≅ proEtMap (f ≫ g) :=
  NatIso.ofComponents
    (fun U => MorphismProperty.Over.isoMk (Iso.refl U.left)
      (by change 𝟙 U.left ≫ U.hom ≫ (f ≫ g) = (U.hom ≫ f) ≫ g; simp [Category.assoc]))
    (fun _ => MorphismProperty.Over.Hom.ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapCompIso_hom_app_left {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso f] [IsIso g] (U : X.ProEt) :
    ((proEtMapCompIso f g).hom.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma proEtMapCompIso_inv_app_left {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso f] [IsIso g] (U : X.ProEt) :
    ((proEtMapCompIso f g).inv.app U).left = 𝟙 U.left :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Equivalence of sheaf categories `Sheaf (Scheme.ProEt.topology Y) Ab ≌ Sheaf (Scheme.ProEt.topology X) Ab`
induced by a scheme isomorphism `h : X ≅ Y`. -/
def proEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1} ≌ Sheaf (Scheme.ProEt.topology X) Ab.{u + 1} where
  functor := (proEtMap h.hom).sheafPushforwardContinuous Ab.{u + 1}
    (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y)
  inverse := (proEtMap h.inv).sheafPushforwardContinuous Ab.{u + 1}
    (Scheme.ProEt.topology Y) (Scheme.ProEt.topology X)
  unitIso :=
    (Functor.sheafPushforwardContinuousId' (eF'' := proEtMapInvCompIso h)
      Ab.{u + 1} (Scheme.ProEt.topology Y)).symm ≪≫
      (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm
  counitIso :=
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _) ≪≫
      Functor.sheafPushforwardContinuousId' (eF'' := proEtMapInvCompIso h.symm)
        Ab.{u + 1} (Scheme.ProEt.topology X)
  functor_unitIso_comp F := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    have hmor : (proEtMap h.hom).map ((proEtMapInvCompIso h.symm).inv.app U.unop) ≫
        (proEtMapInvCompIso h).hom.app ((proEtMap h.hom).obj U.unop) =
        𝟙 ((proEtMap h.hom).obj U.unop) :=
      MorphismProperty.Over.Hom.ext (by change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)
    change F.obj.map ((proEtMapInvCompIso h).hom.app ((proEtMap h.hom).obj U.unop)).op ≫
        F.obj.map ((proEtMap h.hom).map ((proEtMapInvCompIso h.symm).inv.app U.unop)).op =
      𝟙 (F.obj.obj (op ((proEtMap h.hom).obj U.unop)))
    rw [← Functor.map_comp, ← op_comp, hmor]
    exact F.obj.map_id _

instance instAdditiveProEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    (proEtSheafEquiv h).functor.Additive where
  map_add := by intros; ext1; rfl

instance instIsEquivalenceProEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    (proEtSheafEquiv h).functor.IsEquivalence :=
  (proEtSheafEquiv h).isEquivalence_functor

instance instPreservesFiniteLimitsProEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    PreservesFiniteLimits (proEtSheafEquiv h).functor :=
  inferInstance

instance instPreservesFiniteColimitsProEtSheafEquiv {X Y : Scheme.{u}} (h : X ≅ Y) :
    PreservesFiniteColimits (proEtSheafEquiv h).functor :=
  inferInstance

set_option backward.isDefEq.respectTransparency.types false in
/-- The terminal object `Scheme.ProEt.mk (𝟙 X)` of `X.ProEt`. -/
def proEtTerminal (X : Scheme.{u}) : X.ProEt :=
  @Scheme.ProEt.mk X X (𝟙 X) inferInstance

set_option backward.isDefEq.respectTransparency.types false in
def isTerminal_proEtTerminal (X : Scheme.{u}) : IsTerminal (proEtTerminal X) :=
  IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom
      (by change U.hom ≫ 𝟙 X = U.hom; simp))
    (fun U m => MorphismProperty.Over.Hom.ext (by
      have hw := MorphismProperty.Over.w m
      erw [Category.comp_id] at hw
      exact hw))

set_option backward.isDefEq.respectTransparency false in
/-- Canonical morphism `constZ_X ⟶ Φ_k (constZ_Y)` on `X.ProEt`, built via `constantSheafAdj`. -/
def constSheafPullbackHom {X Y : Scheme.{u}} (k : X ≅ Y) :
    (constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ)) ⟶
      (proEtSheafEquiv k).functor.obj
        ((constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))) :=
  let hTX := isTerminal_proEtTerminal X
  let hTY := isTerminal_proEtTerminal Y
  let adjX := constantSheafAdj (Scheme.ProEt.topology X) Ab.{u + 1} hTX
  let adjY := constantSheafAdj (Scheme.ProEt.topology Y) Ab.{u + 1} hTY
  let constZ_Y := (constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  (adjX.homEquiv (AddCommGrpCat.of (ULift ℤ)) ((proEtSheafEquiv k).functor.obj constZ_Y)).symm
    (adjY.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
      constZ_Y.obj.map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X))).op)

lemma constSheafPullbackHom_unit_comp {X Y : Scheme.{u}} (k : X ≅ Y) :
    let hTX := isTerminal_proEtTerminal X
    let hTY := isTerminal_proEtTerminal Y
    let adjX := constantSheafAdj (Scheme.ProEt.topology X) Ab.{u + 1} hTX
    let adjY := constantSheafAdj (Scheme.ProEt.topology Y) Ab.{u + 1} hTY
    let constZ_Y := (constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
    adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
        (constSheafPullbackHom k).hom.app (op (proEtTerminal X)) =
      adjY.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
        constZ_Y.obj.map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X))).op := by
  let hTX := isTerminal_proEtTerminal X
  let adjX := constantSheafAdj (Scheme.ProEt.topology X) Ab.{u + 1} hTX
  exact (adjX.homEquiv _ _).right_inv _

set_option backward.isDefEq.respectTransparency false in
lemma constSheafPullbackHom_hom_inv {X Y : Scheme.{u}} (k : X ≅ Y) :
    constSheafPullbackHom k ≫
        (proEtSheafEquiv k).functor.map (constSheafPullbackHom k.symm) ≫
        (proEtSheafEquiv k).counitIso.hom.app
          ((constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))) =
      𝟙 _ := by
  let JX := Scheme.ProEt.topology X
  let JY := Scheme.ProEt.topology Y
  let constZ_X := (constantSheaf JX Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let constZ_Y := (constantSheaf JY Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let hTX := isTerminal_proEtTerminal X
  let hTY := isTerminal_proEtTerminal Y
  let adjX := constantSheafAdj JX Ab.{u + 1} hTX
  apply (adjX.homEquiv (AddCommGrpCat.of (ULift ℤ)) constZ_X).injective
  simp only [Adjunction.homEquiv_unit]
  have hcounit : ((proEtSheafEquiv k).counitIso.hom.app constZ_X).hom.app (op (proEtTerminal X)) =
      constZ_X.obj.map ((proEtMapInvCompIso k.symm).inv.app (proEtTerminal X)).op := by
    ext x
    rfl
  change adjX.unit.app _ ≫ (constSheafPullbackHom k).hom.app (op (proEtTerminal X)) ≫
      (constSheafPullbackHom k.symm).hom.app (op ((proEtMap k.hom).obj (proEtTerminal X))) ≫
      ((proEtSheafEquiv k).counitIso.hom.app constZ_X).hom.app (op (proEtTerminal X)) =
    adjX.unit.app _ ≫ 𝟙 _
  rw [Category.comp_id, ← Category.assoc, constSheafPullbackHom_unit_comp k, Category.assoc]
  have hnat := (constSheafPullbackHom k.symm).hom.naturality
    (hTY.from ((proEtMap k.hom).obj (proEtTerminal X))).op
  change constZ_Y.obj.map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X))).op ≫
      (constSheafPullbackHom k.symm).hom.app (op ((proEtMap k.hom).obj (proEtTerminal X))) =
    (constSheafPullbackHom k.symm).hom.app (op (proEtTerminal Y)) ≫
      constZ_X.obj.map ((proEtMap k.inv).map
        (hTY.from ((proEtMap k.hom).obj (proEtTerminal X)))).op at hnat
  rw [← Category.assoc (constZ_Y.obj.map _), hnat]
  simp only [← Category.assoc]
  erw [constSheafPullbackHom_unit_comp k.symm]
  simp only [Category.assoc]
  erw [hcounit]
  erw [← Functor.map_comp, ← Functor.map_comp, ← op_comp]
  have hfin : adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫ constZ_X.obj.map
      (((proEtMapInvCompIso k.symm).inv.app (proEtTerminal X) ≫
        (proEtMap k.inv).map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X)))) ≫
        hTX.from ((proEtMap k.symm.hom).obj (proEtTerminal Y))).op =
      adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) := by
    rw [hTX.hom_ext (((proEtMapInvCompIso k.symm).inv.app (proEtTerminal X) ≫
        (proEtMap k.inv).map (hTY.from ((proEtMap k.hom).obj (proEtTerminal X)))) ≫
        hTX.from ((proEtMap k.symm.hom).obj (proEtTerminal Y))) (𝟙 (proEtTerminal X))]
    erw [show constZ_X.obj.map (𝟙 (proEtTerminal X)).op = 𝟙 _ from constZ_X.obj.map_id _,
      Category.comp_id]
  exact hfin

set_option backward.isDefEq.respectTransparency false in
/-- The canonical isomorphism `constZ_X ≅ Φ_h (constZ_Y)` on `X.ProEt`, built via `constantSheafAdj`. -/
def constSheafPullbackIso {X Y : Scheme.{u}} (h : X ≅ Y) :
    (constantSheaf (Scheme.ProEt.topology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
      (proEtSheafEquiv h).functor.obj
        ((constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))) :=
  let JX := Scheme.ProEt.topology X
  let JY := Scheme.ProEt.topology Y
  let constZ_X := (constantSheaf JX Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let constZ_Y := (constantSheaf JY Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  { hom := constSheafPullbackHom h
    inv := (proEtSheafEquiv h).functor.map (constSheafPullbackHom h.symm) ≫
      (proEtSheafEquiv h).counitIso.hom.app constZ_X
    hom_inv_id := constSheafPullbackHom_hom_inv h
    inv_hom_id := by
      let e := proEtSheafEquiv h
      let homInv : constZ_Y ⟶ e.inverse.obj constZ_X := constSheafPullbackHom h.symm
      apply e.fullyFaithfulInverse.map_injective
      rw [CategoryTheory.Functor.map_id]
      have hc : e.unitIso.inv.app constZ_Y =
          (proEtSheafEquiv h.symm).counitIso.hom.app constZ_Y := by
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext U
        change constZ_Y.obj.map ((proEtMapInvCompIso h).inv.app U.unop).op =
          constZ_Y.obj.map ((proEtMapInvCompIso h.symm.symm).inv.app U.unop).op
        have heq : (proEtMapInvCompIso h).inv.app U.unop =
            (proEtMapInvCompIso h.symm.symm).inv.app U.unop :=
          MorphismProperty.Over.Hom.ext (by simp)
        rw [heq]
      have hconj : e.unitIso.hom.app constZ_Y ≫
          e.inverse.map ((e.functor.map homInv ≫
            e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) ≫
          e.unitIso.inv.app constZ_Y = 𝟙 constZ_Y := by
        calc
          e.unitIso.hom.app constZ_Y ≫
              e.inverse.map ((e.functor.map homInv ≫
                e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) ≫
              e.unitIso.inv.app constZ_Y
            = ((e.unitIso.hom.app constZ_Y ≫
                e.inverse.map (e.functor.map homInv)) ≫
                e.inverse.map (e.counitIso.hom.app constZ_X)) ≫
                e.inverse.map (constSheafPullbackHom h) ≫ e.unitIso.inv.app constZ_Y := by
                  simp only [Functor.map_comp, Category.assoc]
          _ = (homInv ≫ (e.unitIso.hom.app (e.inverse.obj constZ_X) ≫
                e.inverse.map (e.counitIso.hom.app constZ_X))) ≫
                e.inverse.map (constSheafPullbackHom h) ≫ e.unitIso.inv.app constZ_Y := by
                  rw [← Functor.comp_map e.functor e.inverse homInv,
                    ← e.unitIso.hom.naturality homInv]
                  simp only [Functor.id_map, Category.assoc]
          _ = homInv ≫
                e.inverse.map (constSheafPullbackHom h) ≫ e.unitIso.inv.app constZ_Y := by
                  rw [e.unit_inverse_comp constZ_X, Category.comp_id]
          _ = constSheafPullbackHom h.symm ≫
                (proEtSheafEquiv h.symm).functor.map (constSheafPullbackHom h) ≫
                (proEtSheafEquiv h.symm).counitIso.hom.app constZ_Y := by
                  erw [hc]; rfl
          _ = 𝟙 constZ_Y := by simpa using constSheafPullbackHom_hom_inv h.symm
      calc
        e.inverse.map ((e.functor.map (constSheafPullbackHom h.symm) ≫
            e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h)
          = e.inverse.map ((e.functor.map homInv ≫
              e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) := rfl
        _ = (e.unitIso.inv.app constZ_Y ≫ e.unitIso.hom.app constZ_Y) ≫
              e.inverse.map ((e.functor.map homInv ≫
                e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) ≫
              (e.unitIso.inv.app constZ_Y ≫ e.unitIso.hom.app constZ_Y) := by
                rw [← NatTrans.comp_app, e.unitIso.inv_hom_id, NatTrans.id_app, Category.id_comp]
                exact (Category.comp_id _).symm
        _ = e.unitIso.inv.app constZ_Y ≫ (e.unitIso.hom.app constZ_Y ≫
              e.inverse.map ((e.functor.map homInv ≫
                e.counitIso.hom.app constZ_X) ≫ constSheafPullbackHom h) ≫
              e.unitIso.inv.app constZ_Y) ≫ e.unitIso.hom.app constZ_Y := by
                simp only [Category.assoc]
        _ = e.unitIso.inv.app constZ_Y ≫ 𝟙 constZ_Y ≫ e.unitIso.hom.app constZ_Y := by rw [hconj]
        _ = 𝟙 _ := by simp }

set_option backward.isDefEq.respectTransparency false in
/-- Natural isomorphism `((proEtSheafEquiv h).functor).obj F_Y ≅ F_X` on the `ℓ`-adic sheaf
for a scheme isomorphism `h : X ≅ Y`. -/
def ellAdicSheafPullbackIsoOfIso {X Y : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] (h : X ≅ Y) :
    (proEtSheafEquiv h).functor.obj
        ((sheafCompose (Scheme.ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u + 1}).obj
          (Y.ellAdicSheaf ℓ)) ≅
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) where
  hom := ⟨{
    app := fun _ => 𝟙 _
    naturality := fun {U V} g => by
      simp only [Category.comp_id, Category.id_comp]
      change AddCommGrpCat.uliftFunctor.map
          ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map ((proEtMap h.hom).map g.unop).left.op) =
        AddCommGrpCat.uliftFunctor.map
          ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map g.unop.left.op)
      rw [proEtMap_map_left] }⟩
  inv := ⟨{
    app := fun _ => 𝟙 _
    naturality := fun {U V} g => by
      simp only [Category.comp_id, Category.id_comp]
      change AddCommGrpCat.uliftFunctor.map
          ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map g.unop.left.op) =
        AddCommGrpCat.uliftFunctor.map
          ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map ((proEtMap h.hom).map g.unop).left.op)
      rw [proEtMap_map_left] }⟩
  hom_inv_id := by
    ext1
    ext1
    funext U
    exact Category.id_comp _
  inv_hom_id := by
    ext1
    ext1
    funext U
    exact Category.id_comp _

/-- Natural isomorphism `((proEtSheafEquiv h).functor).obj F_X ≅ F_X` on the `ℓ`-adic sheaf. -/
abbrev ellAdicSheafPullbackIso (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (h : X ≅ X) :
    (proEtSheafEquiv h).functor.obj
        ((sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
          (X.ellAdicSheaf ℓ)) ≅
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) :=
  ellAdicSheafPullbackIsoOfIso ℓ h

set_option backward.isDefEq.respectTransparency false in
/-- Pullback `ℤ_[ℓ]`-linear map `Y.EllAdicCohomology ℓ n →ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n`
induced by a scheme isomorphism `h : X ≅ Y`. -/
def ellAdicMapOfSchemeIso {X Y : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (h : X ≅ Y) :
    Y.EllAdicCohomology ℓ n →ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n :=
  let Φ := (proEtSheafEquiv h).functor
  let F_Y := (sheafCompose (Scheme.ProEt.topology Y) AddCommGrpCat.uliftFunctor.{u + 1}).obj
    (Y.ellAdicSheaf ℓ)
  let constZ_Y := (constantSheaf (Scheme.ProEt.topology Y) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let f : Y.EllAdicCohomology ℓ n →+ X.EllAdicCohomology ℓ n :=
    { toFun := fun e =>
        ((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
          (Φ.mapExtAddHom constZ_Y F_Y n e) (zero_add n)).comp
          (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n)
      map_zero' := by
        simp only [map_zero, Abelian.Ext.comp_zero, Abelian.Ext.zero_comp]
      map_add' := fun x y => by
        simp only [map_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp] }
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun c x => by
      dsimp [f]
      change (((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
          (Φ.mapExtAddHom constZ_Y F_Y n
            (Sheaf.H.map (ellAdicCohomologySheafSMul Y ℓ c) n x)) (zero_add n)).comp
          (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n)) =
        Sheaf.H.map (ellAdicCohomologySheafSMul X ℓ c) n
          (((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
            (Φ.mapExtAddHom constZ_Y F_Y n x) (zero_add n)).comp
            (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n))
      simp only [Sheaf.H.map_apply, Functor.mapExtAddHom_apply,
        Abelian.Ext.mapExactFunctor_comp _ _ _ (add_zero n), Abelian.Ext.mapExactFunctor_mk₀]
      have hcomm : Φ.map (ellAdicCohomologySheafSMul Y ℓ c) ≫
          (ellAdicSheafPullbackIsoOfIso ℓ h).hom =
          (ellAdicSheafPullbackIsoOfIso ℓ h).hom ≫ ellAdicCohomologySheafSMul X ℓ c := by
        ext1
        ext1
        funext U
        dsimp only [Φ, proEtSheafEquiv, ellAdicCohomologySheafSMul,
          Functor.sheafPushforwardContinuous]
        ext x
        rfl
      calc
        ((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
            ((x.mapExactFunctor Φ).comp (Abelian.Ext.mk₀ (Φ.map (ellAdicCohomologySheafSMul Y ℓ c)))
              (add_zero n)) (zero_add n)).comp
            (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n)
          = (Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              (((x.mapExactFunctor Φ).comp (Abelian.Ext.mk₀ (Φ.map (ellAdicCohomologySheafSMul Y ℓ c)))
                (add_zero n)).comp (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero n))
              (zero_add n) :=
              Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)
        _ = (Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              ((x.mapExactFunctor Φ).comp
                ((Abelian.Ext.mk₀ (Φ.map (ellAdicCohomologySheafSMul Y ℓ c))).comp
                  (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom) (add_zero 0))
                (add_zero n)) (zero_add n) := by
              rw [Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by lia)]
        _ = (Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              ((x.mapExactFunctor Φ).comp
                ((Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom).comp
                  (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ c)) (add_zero 0))
                (add_zero n)) (zero_add n) := by
              rw [Abelian.Ext.mk₀_comp_mk₀, hcomm, ← Abelian.Ext.mk₀_comp_mk₀]
        _ = (Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              (((x.mapExactFunctor Φ).comp (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom)
                (add_zero n)).comp (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ c)) (add_zero n))
              (zero_add n) := by
              rw [← Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by lia)]
        _ = ((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp
              ((x.mapExactFunctor Φ).comp (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom)
                (add_zero n)) (zero_add n)).comp
              (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ c)) (add_zero n) :=
              (Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)).symm
        _ = (((Abelian.Ext.mk₀ (constSheafPullbackIso h).hom).comp (x.mapExactFunctor Φ)
              (zero_add n)).comp (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h).hom)
              (add_zero n)).comp (Abelian.Ext.mk₀ (ellAdicCohomologySheafSMul X ℓ c)) (add_zero n) := by
              congr 1
              exact (Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)).symm }

/-- Automorphism of `X.EllAdicCohomology ℓ n` induced by `h : X ≅ X`, `ℤ_[ℓ]`-linear. -/
abbrev ellAdicAutOfSchemeIso (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (h : X ≅ X) :
    X.EllAdicCohomology ℓ n →ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n :=
  ellAdicMapOfSchemeIso ℓ n h

/-- Underlying ring endomorphism of an element of `Field.absoluteGaloisGroup K`. -/
def absGalHom {K : Type u} [Field K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K →+* AlgebraicClosure K :=
  (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).toRingEquiv.toRingHom

set_option backward.isDefEq.respectTransparency false in
/-- Scheme automorphism of `geomBaseChange C` induced by `σ : Gal(K̄/K)`. -/
def baseGalIso {K : Type u} [Field K] (C : SmoothCurve K)
    (σ : Field.absoluteGaloisGroup K) :
    geomBaseChange C ≅ geomBaseChange C :=
  have hw : ∀ (τ : Field.absoluteGaloisGroup K),
      Spec.map (CommRingCat.ofHom (absGalHom τ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := by
    intro τ
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    exact (τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).commutes x
  let hom : geomBaseChange C ⟶ geomBaseChange C :=
    Limits.pullback.map C.str _ C.str _ (𝟙 _)
      (Spec.map (CommRingCat.ofHom (absGalHom σ))) (𝟙 _)
      (by simp) (by simpa using (hw σ).symm)
  let inv : geomBaseChange C ⟶ geomBaseChange C :=
    Limits.pullback.map C.str _ C.str _ (𝟙 _)
      (Spec.map (CommRingCat.ofHom (absGalHom σ⁻¹))) (𝟙 _)
      (by simp) (by simpa using (hw σ⁻¹).symm)
  { hom := hom
    inv := inv
    hom_inv_id := by
      dsimp [hom, inv]
      rw [Limits.pullback.map_comp]
      apply Limits.pullback.hom_ext
      · simp [geomBaseChange, Limits.pullback.map]
      · simp only [geomBaseChange, Limits.pullback.map, Limits.pullback.lift_snd,
          Category.id_comp]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        nth_rw 2 [← Category.comp_id (Limits.pullback.snd C.str _)]
        congr 1
        rw [← Spec.map_id (CommRingCat.of (AlgebraicClosure K)), ← CommRingCat.ofHom_id]
        congr 2
        ext x
        exact (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).apply_symm_apply x
    inv_hom_id := by
      dsimp [hom, inv]
      rw [Limits.pullback.map_comp]
      apply Limits.pullback.hom_ext
      · simp [geomBaseChange, Limits.pullback.map]
      · simp only [geomBaseChange, Limits.pullback.map, Limits.pullback.lift_snd,
          Category.id_comp]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        nth_rw 2 [← Category.comp_id (Limits.pullback.snd C.str _)]
        congr 1
        rw [← Spec.map_id (CommRingCat.of (AlgebraicClosure K)), ← CommRingCat.ofHom_id]
        congr 2
        ext x
        exact (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).symm_apply_apply x }

set_option backward.isDefEq.respectTransparency false in
lemma baseGalIso_mul {K : Type u} [Field K] (C : SmoothCurve K)
    (σ τ : Field.absoluteGaloisGroup K) :
    baseGalIso C (σ * τ) = baseGalIso C σ ≪≫ baseGalIso C τ := by
  ext1
  dsimp [baseGalIso]
  rw [Limits.pullback.map_comp]
  apply Limits.pullback.hom_ext
  · simp [Limits.pullback.map]
  · simp only [Limits.pullback.map, Limits.pullback.lift_snd]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2

set_option backward.isDefEq.respectTransparency false in
lemma baseGalIso_one {K : Type u} [Field K] (C : SmoothCurve K) :
    baseGalIso C 1 = Iso.refl (geomBaseChange C) := by
  ext1
  dsimp only [baseGalIso, geomBaseChange]
  apply Limits.pullback.hom_ext
  · simp [Limits.pullback.map]
  · simp only [Limits.pullback.map, Limits.pullback.lift_snd, Iso.refl_hom,
      Category.id_comp]
    nth_rw 2 [← Category.comp_id (Limits.pullback.snd C.str _)]
    congr 1
    rw [← Spec.map_id (CommRingCat.of (AlgebraicClosure K)), ← CommRingCat.ofHom_id]
    congr 2

set_option backward.isDefEq.respectTransparency.types false in
lemma ellAdicAutOfSchemeIso_id (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (x) :
    ellAdicAutOfSchemeIso X ℓ n (Iso.refl X) x = x := by
  let J := Scheme.ProEt.topology X
  let constZ := (constantSheaf J Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let F := (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1}).obj (X.ellAdicSheaf ℓ)
  let hT := isTerminal_proEtTerminal X
  let adj := constantSheafAdj J Ab.{u + 1} hT
  let tau : (proEtSheafEquiv (Iso.refl X)).functor ≅ 𝟭 _ :=
    Functor.sheafPushforwardContinuousId' (eF'' := proEtMapIdIso X) Ab.{u + 1} J
  have hκ : (constSheafPullbackIso (Iso.refl X)).hom ≫ tau.hom.app constZ = 𝟙 constZ := by
    apply (adj.homEquiv (AddCommGrpCat.of (ULift ℤ)) constZ).injective
    simp only [Adjunction.homEquiv_unit]
    have htau : (tau.hom.app constZ).hom.app (op (proEtTerminal X)) =
        constZ.obj.map ((proEtMapIdIso X).inv.app (proEtTerminal X)).op := by
      ext y
      rfl
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    change adj.unit.app _ ≫ (constSheafPullbackHom (Iso.refl X)).hom.app (op (proEtTerminal X)) ≫
        (tau.hom.app constZ).hom.app (op (proEtTerminal X)) = adj.unit.app _ ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, constSheafPullbackHom_unit_comp (Iso.refl X)]
    dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at htau ⊢
    rw [Category.assoc, htau, ← Functor.map_comp, ← op_comp]
    have ht : (proEtMapIdIso X).inv.app (proEtTerminal X) ≫
        hT.from ((proEtMap (Iso.refl X).hom).obj (proEtTerminal X)) = 𝟙 (proEtTerminal X) :=
      hT.hom_ext _ _
    erw [ht, constZ.obj.map_id, Category.comp_id]
  have hη : tau.inv.app F ≫ (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom = 𝟙 F := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    have htau : (tau.inv.app F).hom.app U = F.obj.map ((proEtMapIdIso X).hom.app U.unop).op := by
      ext y
      rfl
    have hl : ((proEtMapIdIso X).hom.app U.unop).left = 𝟙 U.unop.left :=
      proEtMapIdIso_hom_app_left X U.unop
    dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at htau ⊢
    change (tau.inv.app F).hom.app U ≫ 𝟙 _ = 𝟙 _
    rw [htau, Category.comp_id]
    change AddCommGrpCat.uliftFunctor.map
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map ((proEtMapIdIso X).hom.app U.unop).left.op) = 𝟙 _
    rw [hl]
    have hgoal (S : _) : AddCommGrpCat.uliftFunctor.map
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map (𝟙 S).op) =
      𝟙 (AddCommGrpCat.uliftFunctor.obj
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).obj (op S))) := by
      rw [op_id, (continuousMapPresheafAb.{0} ℤ_[ℓ]).map_id, AddCommGrpCat.uliftFunctor.map_id]
    exact hgoal U.unop.left
  have hη' : (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom = tau.hom.app F := by
    calc
      (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom
        = (tau.hom.app F ≫ tau.inv.app F) ≫ (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom := by
            rw [← NatTrans.comp_app, tau.hom_inv_id, NatTrans.id_app, Category.id_comp]
      _ = tau.hom.app F ≫ (tau.inv.app F ≫ (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom) :=
            Category.assoc _ _ _
      _ = tau.hom.app F := by rw [hη]; erw [Category.comp_id]
  change ((Abelian.Ext.mk₀ (constSheafPullbackIso (Iso.refl X)).hom).comp
      (x.mapExactFunctor (proEtSheafEquiv (Iso.refl X)).functor) (zero_add n)).comp
      (Abelian.Ext.mk₀ (ellAdicSheafPullbackIso X ℓ (Iso.refl X)).hom) (add_zero n) = x
  rw [hη', Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia),
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp (τ := tau.hom) x,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by lia),
    Abelian.Ext.mk₀_comp_mk₀, hκ, Abelian.Ext.mk₀_id_comp, Abelian.Ext.id_mapExactFunctor]

set_option backward.isDefEq.respectTransparency.types false in
/-- Contravariant functoriality of `ellAdicMapOfSchemeIso` under composition of scheme isomorphisms. -/
lemma ellAdicMapOfSchemeIso_comp {X Y Z : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (h₁ : X ≅ Y) (h₂ : Y ≅ Z) :
    ellAdicMapOfSchemeIso ℓ n (h₁ ≪≫ h₂) =
      (ellAdicMapOfSchemeIso ℓ n h₁).comp (ellAdicMapOfSchemeIso ℓ n h₂) := by
  ext x
  let JX := Scheme.ProEt.topology X
  let JY := Scheme.ProEt.topology Y
  let JZ := Scheme.ProEt.topology Z
  let constZ_Y := (constantSheaf JY Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let constZ_Z := (constantSheaf JZ Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))
  let F_Z := (sheafCompose JZ AddCommGrpCat.uliftFunctor.{u + 1}).obj (Z.ellAdicSheaf ℓ)
  let hTX := isTerminal_proEtTerminal X
  let hTY := isTerminal_proEtTerminal Y
  let hTZ := isTerminal_proEtTerminal Z
  let adjX := constantSheafAdj JX Ab.{u + 1} hTX
  let adjZ := constantSheafAdj JZ Ab.{u + 1} hTZ
  let tau : (proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor ≅
      (proEtSheafEquiv (h₁ ≪≫ h₂)).functor :=
    Functor.sheafPushforwardContinuousComp' (eFG := proEtMapCompIso h₁.hom h₂.hom)
      Ab.{u + 1} JX JY JZ
  have hκ : (constSheafPullbackIso (h₁ ≪≫ h₂)).hom ≫ tau.inv.app constZ_Z =
      (constSheafPullbackIso h₁).hom ≫
        (proEtSheafEquiv h₁).functor.map (constSheafPullbackIso h₂).hom := by
    apply (adjX.homEquiv (AddCommGrpCat.of (ULift ℤ)) _).injective
    simp only [Adjunction.homEquiv_unit]
    have htau : (tau.inv.app constZ_Z).hom.app (op (proEtTerminal X)) =
        constZ_Z.obj.map ((proEtMapCompIso h₁.hom h₂.hom).hom.app (proEtTerminal X)).op := by
      ext y
      rfl
    change adjX.unit.app _ ≫ (constSheafPullbackHom (h₁ ≪≫ h₂)).hom.app (op (proEtTerminal X)) ≫
        (tau.inv.app constZ_Z).hom.app (op (proEtTerminal X)) =
      adjX.unit.app _ ≫ (constSheafPullbackHom h₁).hom.app (op (proEtTerminal X)) ≫
        (constSheafPullbackHom h₂).hom.app (op ((proEtMap h₁.hom).obj (proEtTerminal X)))
    have hnat := (constSheafPullbackHom h₂).hom.naturality
      (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X))).op
    change constZ_Y.obj.map (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X))).op ≫
        (constSheafPullbackHom h₂).hom.app (op ((proEtMap h₁.hom).obj (proEtTerminal X))) =
      (constSheafPullbackHom h₂).hom.app (op (proEtTerminal Y)) ≫
        constZ_Z.obj.map ((proEtMap h₂.hom).map
          (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X)))).op at hnat
    have hL :
        adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
            (constSheafPullbackHom (h₁ ≪≫ h₂)).hom.app (op (proEtTerminal X)) ≫
              (tau.inv.app constZ_Z).hom.app (op (proEtTerminal X)) =
          adjZ.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫ constZ_Z.obj.map
            ((proEtMapCompIso h₁.hom h₂.hom).hom.app (proEtTerminal X) ≫
              hTZ.from ((proEtMap (h₁ ≪≫ h₂).hom).obj (proEtTerminal X))).op := by
      rw [← Category.assoc, constSheafPullbackHom_unit_comp (h₁ ≪≫ h₂)]
      dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at htau ⊢
      rw [Category.assoc, htau, ← Functor.map_comp, ← op_comp]
    have hR :
        adjX.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
            (constSheafPullbackHom h₁).hom.app (op (proEtTerminal X)) ≫
              (constSheafPullbackHom h₂).hom.app (op ((proEtMap h₁.hom).obj (proEtTerminal X))) =
          adjZ.unit.app (AddCommGrpCat.of (ULift ℤ)) ≫ constZ_Z.obj.map
            ((proEtMap h₂.hom).map (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X))) ≫
              hTZ.from ((proEtMap h₂.hom).obj (proEtTerminal Y))).op := by
      rw [← Category.assoc]
      erw [constSheafPullbackHom_unit_comp h₁]
      dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at hnat ⊢
      rw [Category.assoc, hnat, ← Category.assoc]
      erw [constSheafPullbackHom_unit_comp h₂]
      rw [Category.assoc, ← Functor.map_comp, ← op_comp]
    have hEq :
        ((proEtMapCompIso h₁.hom h₂.hom).hom.app (proEtTerminal X) ≫
          hTZ.from ((proEtMap (h₁ ≪≫ h₂).hom).obj (proEtTerminal X))) =
        ((proEtMap h₂.hom).map (hTY.from ((proEtMap h₁.hom).obj (proEtTerminal X))) ≫
          hTZ.from ((proEtMap h₂.hom).obj (proEtTerminal Y))) :=
      hTZ.hom_ext _ _
    refine Eq.trans hL ?_
    rw [hEq]
    exact hR.symm
  have hη : tau.hom.app F_Z ≫ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom =
      (proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
        (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    have htau : (tau.hom.app F_Z).hom.app U =
        F_Z.obj.map ((proEtMapCompIso h₁.hom h₂.hom).inv.app U.unop).op := by
      ext y
      rfl
    have hl : ((proEtMapCompIso h₁.hom h₂.hom).inv.app U.unop).left = 𝟙 U.unop.left :=
      proEtMapCompIso_inv_app_left h₁.hom h₂.hom U.unop
    dsimp only [proEtSheafEquiv, Functor.sheafPushforwardContinuous] at htau ⊢
    change (tau.hom.app F_Z).hom.app U ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [htau, Category.comp_id, Category.comp_id]
    change AddCommGrpCat.uliftFunctor.map
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map
          ((proEtMapCompIso h₁.hom h₂.hom).inv.app U.unop).left.op) = 𝟙 _
    rw [hl]
    have hgoal (S : _) : AddCommGrpCat.uliftFunctor.map
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).map (𝟙 S).op) =
      𝟙 (AddCommGrpCat.uliftFunctor.obj
        ((continuousMapPresheafAb.{0} ℤ_[ℓ]).obj (op S))) := by
      rw [op_id, (continuousMapPresheafAb.{0} ℤ_[ℓ]).map_id, AddCommGrpCat.uliftFunctor.map_id]
    exact hgoal U.unop.left
  have hη' : (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom =
      tau.inv.app F_Z ≫ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
        (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) := by
    calc
      (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom
        = (tau.inv.app F_Z ≫ tau.hom.app F_Z) ≫ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom := by
            rw [← NatTrans.comp_app, tau.inv_hom_id, NatTrans.id_app, Category.id_comp]
      _ = tau.inv.app F_Z ≫ (tau.hom.app F_Z ≫ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom) :=
            Category.assoc _ _ _
      _ = tau.inv.app F_Z ≫ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
            (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) := by rw [hη]
  change ((Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
      (x.mapExactFunctor (proEtSheafEquiv (h₁ ≪≫ h₂)).functor) (zero_add n)).comp
      (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom) (add_zero n) =
    ((Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom).comp
      ((((Abelian.Ext.mk₀ (constSheafPullbackIso h₂).hom).comp
        (x.mapExactFunctor (proEtSheafEquiv h₂).functor) (zero_add n)).comp
        (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom) (add_zero n)).mapExactFunctor
          (proEtSheafEquiv h₁).functor) (zero_add n)).comp
      (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) (add_zero n)
  calc
    ((Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
        (x.mapExactFunctor (proEtSheafEquiv (h₁ ≪≫ h₂)).functor) (zero_add n)).comp
        (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ (h₁ ≪≫ h₂)).hom) (add_zero n)
      = ((Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
          (x.mapExactFunctor (proEtSheafEquiv (h₁ ≪≫ h₂)).functor) (zero_add n)).comp
          ((Abelian.Ext.mk₀ (tau.inv.app F_Z)).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
              (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)) (add_zero 0)) (add_zero n) := by
            rw [Abelian.Ext.mk₀_comp_mk₀, hη']
    _ = (Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
          (((x.mapExactFunctor (proEtSheafEquiv (h₁ ≪≫ h₂)).functor).comp
            (Abelian.Ext.mk₀ (tau.inv.app F_Z)) (add_zero n)).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
              (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)) (add_zero n)) (zero_add n) := by
            rw [Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia),
              ← Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by lia)]
    _ = (Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
          (((Abelian.Ext.mk₀ (tau.inv.app constZ_Z)).comp
            (x.mapExactFunctor ((proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor))
            (zero_add n)).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
              (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)) (add_zero n)) (zero_add n) := by
            rw [Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp (τ := tau.inv) x]
    _ = (((Abelian.Ext.mk₀ (constSheafPullbackIso (h₁ ≪≫ h₂)).hom).comp
            (Abelian.Ext.mk₀ (tau.inv.app constZ_Z)) (zero_add 0)).comp
          (x.mapExactFunctor ((proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor))
          (zero_add n)).comp
          (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom ≫
            (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)) (add_zero n) := by
            rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia),
              ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by lia)]
    _ = (((Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (constSheafPullbackIso h₂).hom))
            (zero_add 0)).comp
          (x.mapExactFunctor ((proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor))
          (zero_add n)).comp
          ((Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom)).comp
            (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) (add_zero 0)) (add_zero n) := by
            rw [Abelian.Ext.mk₀_comp_mk₀, hκ,
              ← Abelian.Ext.mk₀_comp_mk₀ (constSheafPullbackIso h₁).hom
                ((proEtSheafEquiv h₁).functor.map (constSheafPullbackIso h₂).hom),
              ← Abelian.Ext.mk₀_comp_mk₀
                ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom)
                (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom]
    _ = ((Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom).comp
          (((Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (constSheafPullbackIso h₂).hom)).comp
            (x.mapExactFunctor ((proEtSheafEquiv h₂).functor ⋙ (proEtSheafEquiv h₁).functor))
            (zero_add n)).comp
            (Abelian.Ext.mk₀ ((proEtSheafEquiv h₁).functor.map (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom))
            (add_zero n)) (zero_add n)).comp
          (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) (add_zero n) := by
            rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom) _ _
                (zero_add 0) (zero_add n) (by lia),
              ← Abelian.Ext.comp_assoc _ _
                (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom)
                (add_zero n) (add_zero 0) (by lia),
              Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom) _ _
                (zero_add n) (add_zero n) (by lia)]
    _ = ((Abelian.Ext.mk₀ (constSheafPullbackIso h₁).hom).comp
          ((((Abelian.Ext.mk₀ (constSheafPullbackIso h₂).hom).comp
            (x.mapExactFunctor (proEtSheafEquiv h₂).functor) (zero_add n)).comp
            (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₂).hom) (add_zero n)).mapExactFunctor
              (proEtSheafEquiv h₁).functor) (zero_add n)).comp
          (Abelian.Ext.mk₀ (ellAdicSheafPullbackIsoOfIso ℓ h₁).hom) (add_zero n) := by
            simp only [Abelian.Ext.comp_mapExactFunctor, Abelian.Ext.mapExactFunctor_comp,
              Abelian.Ext.mapExactFunctor_mk₀]

lemma ellAdicAutOfSchemeIso_comp (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (h₁ h₂ : X ≅ X) (x) :
    ellAdicAutOfSchemeIso X ℓ n (h₁ ≪≫ h₂) x =
      ellAdicAutOfSchemeIso X ℓ n h₁ (ellAdicAutOfSchemeIso X ℓ n h₂ x) :=
  LinearMap.congr_fun (ellAdicMapOfSchemeIso_comp ℓ n h₁ h₂) x

set_option backward.isDefEq.respectTransparency.types false in
/-- The `ℚ_[ℓ]`-linear representation of `Gal(K̄/K)` on `H¹_ét(C_{K̄}, ℚ_ℓ)`. -/
def elladicH1Rep {K : Type u} [Field K] (C : SmoothCurve K) (ℓ : ℕ) [Fact ℓ.Prime] :
    Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) (elladicH1 C ℓ) where
  toFun σ :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id
      (ellAdicAutOfSchemeIso (geomBaseChange C) ℓ 1 (baseGalIso C σ))
  map_one' := by
    ext x
    refine TensorProduct.inductionOn x (fun q m => ?_) (fun x y hx hy => by
      simp only [map_add] at hx hy ⊢
      rw [hx, hy])
    dsimp only [Module.End.one_apply, TensorProduct.AlgebraTensorModule.map_tmul]
    rw [baseGalIso_one, ellAdicAutOfSchemeIso_id]
    rfl
  map_mul' σ τ := by
    ext x
    refine TensorProduct.inductionOn x (fun q m => ?_) (fun x y hx hy => by
      simp only [map_add] at hx hy ⊢
      rw [hx, hy])
    dsimp only [Module.End.mul_apply, TensorProduct.AlgebraTensorModule.map_tmul]
    rw [baseGalIso_mul, ellAdicAutOfSchemeIso_comp]
    rfl

end ProEtPullback

end ElladicAction

end SimplyBranched.WildConductor
