/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.EtaleCohomologyDefs
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Topology.LocallyConstant.Algebra
public import StacksFrontier.AlgebraicGeometry.ProEtale.WeaklyContractible.ProetaleTestingFamily

/-!
# Pro-Étale Milnor Short Exact Sequence and AB4* for `Sheaf (Scheme.ProEt.topology X) Ab`

This file proves:
1. `proEtConstSheafIsoLocallyConstant`: the constant pro-étale abelian sheaf with value `A`
   is canonically isomorphic to the sheaf of locally constant `A`-valued functions on `X.ProEt`,
   naturally in `A` and equivariantly under scheme automorphisms `h : X ≅ X`.
2. `proEtAb_hasExactLimitsOfShape_nat`: `Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}` satisfies
   exact countable products (`HasExactLimitsOfShape (Discrete ℕ)`), using w-contractible affine
   covers (`Scheme.ProEt.hasEnoughObjects_isAffineWContractible`).
3. `ellAdicSheaf_ses_proEtale`: constructs compatible reduction maps
   `red n : ulift(X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n))` such that the Milnor
   short complex `proEtMilnorShortComplex X ℓ red hcompat` is short exact, `ℤ_[ℓ]`-linear, and
   compatible with scheme-automorphism pullbacks.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor

universe u

/-- `WEqualsLocallyBijective` for `Scheme.ProEt.topology X` in universe `u + 1`. -/
instance (priority := 3000) instWEqualsLocallyBijectiveProEtU1 (X : Scheme.{u}) :
    (Scheme.ProEt.topology X).WEqualsLocallyBijective AddCommGrpCat.{u + 1} := by
  have _ : EssentiallySmall.{u + 1} X.ProEt := inferInstance
  have _ : ((equivSmallModel.{u + 1} X.ProEt).inverse.inducedTopology
      (Scheme.ProEt.topology X)).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    CategoryTheory.smallSiteWEqualsLocallyBijective _
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, _, u + 1, _, u + 1}
    (Scheme.ProEt.topology X)

/-! ## Section 1: Constant Pro-Étale Sheaves as Locally Constant Maps -/

section LocallyConstantSheaf

/-- Presheaf of locally constant `A`-valued maps on `Scheme.{u}`. -/
def locallyConstantPresheafAb (A : Type (u + 1)) [AddCommGroup A] :
    Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj T := AddCommGrpCat.of (LocallyConstant T.unop A)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.base.hom)
  map_id _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro f
    exact LocallyConstant.ext fun _ => rfl
  map_comp _ _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro f
    exact LocallyConstant.ext fun _ => rfl

private lemma locallyConstantPresheafAb_isSheaf_fpqc (A : Type (u + 1)) [AddCommGroup A] :
    Presheaf.IsSheaf Scheme.fpqcTopology (locallyConstantPresheafAb.{u} A) := by
  let _ : TopologicalSpace A := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u + 1}) ?_
  let e : locallyConstantPresheafAb.{u} A ⋙ forget AddCommGrpCat.{u + 1} ≅
      continuousMapPresheaf.{u + 1, u} A :=
    NatIso.ofComponents
      (fun T => Equiv.toIso
        { toFun := fun (f : LocallyConstant T.unop A) => f.toContinuousMap
          invFun := fun (f : C(T.unop, A)) =>
            ⟨(f : T.unop → A), (IsLocallyConstant.iff_continuous (f : T.unop → A)).2 f.continuous⟩
          left_inv := fun _ => LocallyConstant.ext fun _ => rfl
          right_inv := fun _ => ContinuousMap.ext fun _ => rfl })
      (fun _ => by
        ext g
        exact ContinuousMap.ext fun _ => rfl)
  exact (Presheaf.isSheaf_of_iso_iff e).mpr (isSheaf_fpqcTopology_continuousMapPresheaf A)

/-- Presheaf of locally constant `A`-valued maps on `X.ProEt`. -/
def proEtLocallyConstantPresheaf (X : Scheme.{u}) (A : Type (u + 1)) [AddCommGroup A] :
    (X.ProEt)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (Scheme.ProEt.forget X ⋙ Over.forget X).op ⋙ locallyConstantPresheafAb.{u} A

lemma proEtLocallyConstantPresheaf_isSheaf (X : Scheme.{u}) (A : Type (u + 1)) [AddCommGroup A] :
    Presheaf.IsSheaf (Scheme.ProEt.topology X) (proEtLocallyConstantPresheaf X A) :=
  Functor.op_comp_isSheaf_of_isSheaf (Scheme.ProEt.forget X ⋙ Over.forget X) _
    Scheme.proetaleTopology _
    ((locallyConstantPresheafAb_isSheaf_fpqc.{u} A).of_le Scheme.proetaleTopology_le_fpqcTopology)

/-- Sheaf of locally constant `A`-valued maps on `X.ProEt`. -/
def proEtLocallyConstantSheaf (X : Scheme.{u}) (A : Type (u + 1)) [AddCommGroup A] :
    Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
  ⟨proEtLocallyConstantPresheaf X A, proEtLocallyConstantPresheaf_isSheaf X A⟩

/-- Functoriality of `proEtLocallyConstantSheaf` in an additive homomorphism `g : A →+ B`. -/
def proEtLocallyConstantMap (X : Scheme.{u}) {A B : Type (u + 1)}
    [AddCommGroup A] [AddCommGroup B] (g : A →+ B) :
    proEtLocallyConstantSheaf X A ⟶ proEtLocallyConstantSheaf X B :=
  ⟨{ app := fun T => AddCommGrpCat.ofHom
        { toFun := fun f => LocallyConstant.map g f
          map_zero' := LocallyConstant.ext fun _ => g.map_zero
          map_add' := fun f₁ f₂ => LocallyConstant.ext fun _ => g.map_add _ _ }
     naturality := fun _ _ _ => by
       apply AddCommGrpCat.hom_ext
       apply AddMonoidHom.ext
       intro f
       exact LocallyConstant.ext fun _ => rfl }⟩

/-- Constant-function map from the constant presheaf to `proEtLocallyConstantPresheaf`. -/
def constToProEtLocallyConstant (X : Scheme.{u}) (A : Type (u + 1)) [AddCommGroup A] :
    (Functor.const (X.ProEt)ᵒᵖ).obj (AddCommGrpCat.of A) ⟶ proEtLocallyConstantPresheaf X A where
  app T := AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom (X := T.unop.left))
  naturality _ _ _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro _
    exact LocallyConstant.ext fun _ => rfl

private lemma isLocallyInjective_constToProEtLocallyConstant (X : Scheme.{u})
    (A : Type (u + 1)) [AddCommGroup A] :
    Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) (constToProEtLocallyConstant X A) := by
  refine ⟨fun {T} a b hab => ?_⟩
  by_cases hEmpty : IsEmpty T.unop.left
  · exact (Scheme.ProEt.topology X).superset_covering bot_le (Scheme.ProEt.bot_mem_topology T.unop)
  · obtain ⟨x⟩ := not_isEmpty_iff.mp hEmpty
    have hab' : LocallyConstant.const T.unop.left a = LocallyConstant.const T.unop.left b := hab
    obtain rfl : a = b := by
      simpa using congrArg (fun f : LocallyConstant T.unop.left A => f x) hab'
    rw [Presheaf.equalizerSieve_self_eq_top]
    exact (Scheme.ProEt.topology X).top_mem T.unop

set_option backward.isDefEq.respectTransparency.types false in
private lemma isLocallySurjective_constToProEtLocallyConstant (X : Scheme.{u})
    (A : Type (u + 1)) [AddCommGroup A] :
    Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) (constToProEtLocallyConstant X A) := by
  classical
  refine ⟨fun {T} s => ?_⟩
  let s₀ : LocallyConstant T.left A := s
  choose O hO hx hconst using s₀.isLocallyConstant.exists_open
  let U : T.left → T.left.Opens := fun x => ⟨O x, hO x⟩
  have hW_we : ∀ x : T.left, WeaklyEtale ((U x).ι ≫ T.hom) := by
    intro x
    have _ : WeaklyEtale T.hom := T.prop
    infer_instance
  let W : T.left → X.ProEt := fun x => @Scheme.ProEt.mk X _ ((U x).ι ≫ T.hom) (hW_we x)
  let a : ∀ x : T.left, W x ⟶ T := fun x => MorphismProperty.Over.homMk (U x).ι rfl
  have hcover : Sieve.ofArrows W a ∈ Scheme.ProEt.topology X T := by
    refine Precoverage.generate_mem_toGrothendieck ?_
    change Presieve.map (Scheme.ProEt.forget X ⋙ Over.forget X) (Presieve.ofArrows W a) ∈
      Scheme.proetalePrecoverage T.left
    rw [Presieve.map_ofArrows]
    refine Scheme.etalePrecoverage_le_proetalePrecoverage _ ?_
    refine (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨fun y => ?_, fun x => ?_⟩
    · refine ⟨y, ?_⟩
      change y ∈ Set.range (U y).ι.base
      rw [Scheme.Opens.range_ι]
      exact hx y
    · change Etale (U x).ι
      infer_instance
  refine (Scheme.ProEt.topology X).superset_covering (fun V f hf => ?_) hcover
  obtain ⟨x, g, rfl⟩ := (Sieve.mem_ofArrows_iff W a f).mp hf
  refine (Presheaf.imageSieve (constToProEtLocallyConstant X A) s).downward_closed ?_ g
  refine ⟨s₀ x, ?_⟩
  change LocallyConstant.const (W x).left (s₀ x) =
    LocallyConstant.comapAddMonoidHom
      ((Scheme.ProEt.forget X ⋙ Over.forget X).map (a x)).base.hom s₀
  refine LocallyConstant.ext fun y => ?_
  exact (hconst x ((U x).ι.base y) y.2).symm

/-- Canonical lift `proEtConstObj X (of A) ⟶ proEtLocallyConstantSheaf X A`. -/
def constToProEtLocallyConstantLift (X : Scheme.{u}) (A : Type (u + 1)) [AddCommGroup A] :
    proEtConstObj X (AddCommGrpCat.of A) ⟶ proEtLocallyConstantSheaf X A :=
  ((sheafificationAdjunction (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).homEquiv
      ((Functor.const (X.ProEt)ᵒᵖ).obj (AddCommGrpCat.of A))
      (proEtLocallyConstantSheaf X A)).symm
    (constToProEtLocallyConstant X A)

set_option backward.isDefEq.respectTransparency false in
lemma isIso_constToProEtLocallyConstant_lift (X : Scheme.{u})
    (A : Type (u + 1)) [AddCommGroup A] :
    IsIso (constToProEtLocallyConstantLift X A) := by
  let J := Scheme.ProEt.topology X
  let L := proEtLocallyConstantSheaf X A
  let α : (Functor.const (X.ProEt)ᵒᵖ).obj (AddCommGrpCat.of A) ⟶
      (sheafToPresheaf J AddCommGrpCat.{u + 1}).obj L :=
    constToProEtLocallyConstant X A
  have _ : IsIso ((presheafToSheaf J AddCommGrpCat.{u + 1}).map α) := by
    rw [← J.W_iff]
    exact (J.W_iff_isLocallyBijective α).mpr
      ⟨isLocallyInjective_constToProEtLocallyConstant X A,
        isLocallySurjective_constToProEtLocallyConstant X A⟩
  have _ : IsIso ((sheafificationAdjunction J AddCommGrpCat.{u + 1}).counit.app L) :=
    isIso_sheafificationAdjunction_counit L
  have hhom_eq : constToProEtLocallyConstantLift X A =
      (presheafToSheaf J AddCommGrpCat.{u + 1}).map α ≫
        (sheafificationAdjunction J AddCommGrpCat.{u + 1}).counit.app L :=
    (sheafificationAdjunction J AddCommGrpCat.{u + 1}).homEquiv_counit _ L α
  rw [hhom_eq]
  exact IsIso.comp_isIso

/-- Canonical isomorphism between the constant pro-étale sheaf `A_X` and locally constant maps. -/
def proEtConstSheafIsoLocallyConstant (X : Scheme.{u}) (A : Type (u + 1)) [AddCommGroup A] :
    proEtConstObj X (AddCommGrpCat.of A) ≅ proEtLocallyConstantSheaf X A :=
  @asIso _ _ _ _ (constToProEtLocallyConstantLift X A) (isIso_constToProEtLocallyConstant_lift X A)

lemma proEtConstSheafIsoLocallyConstant_toSheafify (X : Scheme.{u})
    (A : Type (u + 1)) [AddCommGroup A] :
    toSheafify (Scheme.ProEt.topology X)
        ((Functor.const (X.ProEt)ᵒᵖ).obj (AddCommGrpCat.of A)) ≫
      (proEtConstSheafIsoLocallyConstant X A).hom.hom =
      constToProEtLocallyConstant X A :=
  toSheafify_sheafifyLift (Scheme.ProEt.topology X)
    (constToProEtLocallyConstant X A) (proEtLocallyConstantSheaf X A).property

set_option backward.isDefEq.respectTransparency false in
lemma proEtConstSheafIsoLocallyConstant_naturality (X : Scheme.{u})
    {A B : Type (u + 1)} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) :
    proEtConstMap X (AddCommGrpCat.ofHom g) ≫ (proEtConstSheafIsoLocallyConstant X B).hom =
      (proEtConstSheafIsoLocallyConstant X A).hom ≫ proEtLocallyConstantMap X g := by
  let J := Scheme.ProEt.topology X
  let adj := sheafificationAdjunction J AddCommGrpCat.{u + 1}
  dsimp only [proEtConstObj, proEtConstMap, constantSheaf, CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.comp_map, proEtConstSheafIsoLocallyConstant, asIso_hom,
    constToProEtLocallyConstantLift]
  apply (adj.homEquiv ((Functor.const (X.ProEt)ᵒᵖ).obj (AddCommGrpCat.of A))
      (proEtLocallyConstantSheaf X B)).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply NatTrans.ext; funext U
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
  intro a
  exact LocallyConstant.ext fun _ => rfl

lemma proEtConstSheafIsoLocallyConstant_naturality_hom (X : Scheme.{u})
    {A B : Type (u + 1)} [AddCommGroup A] [AddCommGroup B]
    (g : AddCommGrpCat.of A ⟶ AddCommGrpCat.of B) :
    proEtConstMap X g ≫ (proEtConstSheafIsoLocallyConstant X B).hom =
      (proEtConstSheafIsoLocallyConstant X A).hom ≫ proEtLocallyConstantMap X g.hom :=
  proEtConstSheafIsoLocallyConstant_naturality X g.hom

lemma proEtConstSheafPullbackHom_unit_comp {X : Scheme.{u}} (k : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    let hT := isTerminal_proEtTerminal X
    let adj := constantSheafAdj (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} hT
    adj.unit.app A ≫ (proEtConstSheafPullbackHom k A).hom.app (op (proEtTerminal X)) =
      adj.unit.app A ≫
        (proEtConstObj X A).obj.map (hT.from ((proEtMap k.hom).obj (proEtTerminal X))).op := by
  let hT := isTerminal_proEtTerminal X
  let adj := constantSheafAdj (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} hT
  exact (adj.homEquiv A ((proEtSheafEquiv k).functor.obj (proEtConstObj X A))).right_inv _

set_option backward.isDefEq.respectTransparency false in
lemma proEtConstSheafPullbackHom_hom_inv {X : Scheme.{u}} (k : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    proEtConstSheafPullbackHom k A ≫ proEtConstSheafPullbackInv k A = 𝟙 _ := by
  let J := Scheme.ProEt.topology X
  let constA := proEtConstObj X A
  let hT := isTerminal_proEtTerminal X
  let adj := constantSheafAdj J AddCommGrpCat.{u + 1} hT
  apply (adj.homEquiv A constA).injective
  simp only [Adjunction.homEquiv_unit]
  have hcounit : ((proEtSheafEquiv k).counitIso.hom.app constA).hom.app (op (proEtTerminal X)) =
      constA.obj.map ((proEtMapInvCompIso k.symm).inv.app (proEtTerminal X)).op := by
    ext x
    rfl
  change adj.unit.app A ≫ (proEtConstSheafPullbackHom k A).hom.app (op (proEtTerminal X)) ≫
      (proEtConstSheafPullbackHom k.symm A).hom.app (op ((proEtMap k.hom).obj (proEtTerminal X))) ≫
      ((proEtSheafEquiv k).counitIso.hom.app constA).hom.app (op (proEtTerminal X)) =
    adj.unit.app A ≫ 𝟙 _
  rw [Category.comp_id, ← Category.assoc, proEtConstSheafPullbackHom_unit_comp k A, Category.assoc]
  have hnat := (proEtConstSheafPullbackHom k.symm A).hom.naturality
    (hT.from ((proEtMap k.hom).obj (proEtTerminal X))).op
  change constA.obj.map (hT.from ((proEtMap k.hom).obj (proEtTerminal X))).op ≫
      (proEtConstSheafPullbackHom k.symm A).hom.app (op ((proEtMap k.hom).obj (proEtTerminal X))) =
    (proEtConstSheafPullbackHom k.symm A).hom.app (op (proEtTerminal X)) ≫
      constA.obj.map ((proEtMap k.inv).map
        (hT.from ((proEtMap k.hom).obj (proEtTerminal X)))).op at hnat
  rw [← Category.assoc (constA.obj.map _), hnat]
  simp only [← Category.assoc]
  erw [proEtConstSheafPullbackHom_unit_comp k.symm A]
  simp only [Category.assoc]
  have hcomp_op :
      (hT.from ((proEtMap k.symm.hom).obj (proEtTerminal X))).op ≫
        ((proEtMap k.inv).map (hT.from ((proEtMap k.hom).obj (proEtTerminal X)))).op ≫
        ((proEtMapInvCompIso k.symm).inv.app (proEtTerminal X)).op =
      (𝟙 (proEtTerminal X)).op := by
    rw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (hT.hom_ext _ _)
  erw [hcounit, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hcomp_op,
    op_id, CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
lemma proEtConstSheafPullbackInv_comp_hom {X : Scheme.{u}} (h : X ≅ X) (A : AddCommGrpCat.{u + 1}) :
    proEtConstSheafPullbackInv h A ≫ proEtConstSheafPullbackHom h A = 𝟙 _ := by
  let e := proEtSheafEquiv h
  let constA := proEtConstObj X A
  let homInv : constA ⟶ e.inverse.obj constA := proEtConstSheafPullbackHom h.symm A
  apply e.fullyFaithfulInverse.map_injective
  rw [e.inverse.map_id]
  have hc : e.unitIso.inv.app constA = (proEtSheafEquiv h.symm).counitIso.hom.app constA := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    change constA.obj.map ((proEtMapInvCompIso h).inv.app U.unop).op =
      constA.obj.map ((proEtMapInvCompIso h.symm.symm).inv.app U.unop).op
    have heq : (proEtMapInvCompIso h).inv.app U.unop =
        (proEtMapInvCompIso h.symm.symm).inv.app U.unop :=
      MorphismProperty.Over.Hom.ext (by simp)
    rw [heq]
  have hconj : e.unitIso.hom.app constA ≫
      e.inverse.map (proEtConstSheafPullbackInv h A ≫ proEtConstSheafPullbackHom h A) ≫
      e.unitIso.inv.app constA = 𝟙 constA := by
    calc e.unitIso.hom.app constA ≫
          e.inverse.map ((e.functor.map homInv ≫ e.counitIso.hom.app constA) ≫
            proEtConstSheafPullbackHom h A) ≫ e.unitIso.inv.app constA
        = ((e.unitIso.hom.app constA ≫ e.inverse.map (e.functor.map homInv)) ≫
            e.inverse.map (e.counitIso.hom.app constA)) ≫
            e.inverse.map (proEtConstSheafPullbackHom h A) ≫ e.unitIso.inv.app constA := by
            simp only [e.inverse.map_comp, Category.assoc]
      _ = (homInv ≫ (e.unitIso.hom.app (e.inverse.obj constA) ≫
            e.inverse.map (e.counitIso.hom.app constA))) ≫
            e.inverse.map (proEtConstSheafPullbackHom h A) ≫ e.unitIso.inv.app constA := by
            rw [← CategoryTheory.Functor.comp_map e.functor e.inverse homInv,
              ← e.unitIso.hom.naturality homInv]
            simp only [CategoryTheory.Functor.id_map, Category.assoc]
      _ = homInv ≫ e.inverse.map (proEtConstSheafPullbackHom h A) ≫
            e.unitIso.inv.app constA := by
            rw [e.unit_inverse_comp constA, Category.comp_id]
      _ = proEtConstSheafPullbackHom h.symm A ≫ proEtConstSheafPullbackInv h.symm A := by
            erw [hc]; rfl
      _ = 𝟙 constA := proEtConstSheafPullbackHom_hom_inv h.symm A
  calc e.inverse.map (proEtConstSheafPullbackInv h A ≫ proEtConstSheafPullbackHom h A)
      = (e.unitIso.inv.app constA ≫ e.unitIso.hom.app constA) ≫
          e.inverse.map (proEtConstSheafPullbackInv h A ≫ proEtConstSheafPullbackHom h A) ≫
          (e.unitIso.inv.app constA ≫ e.unitIso.hom.app constA) := by
          rw [← NatTrans.comp_app, e.unitIso.inv_hom_id, NatTrans.id_app, Category.id_comp]
          exact (Category.comp_id _).symm
    _ = e.unitIso.inv.app constA ≫ (e.unitIso.hom.app constA ≫
          e.inverse.map (proEtConstSheafPullbackInv h A ≫ proEtConstSheafPullbackHom h A) ≫
          e.unitIso.inv.app constA) ≫ e.unitIso.hom.app constA := by
          simp only [Category.assoc]
    _ = e.unitIso.inv.app constA ≫ 𝟙 constA ≫ e.unitIso.hom.app constA := by rw [hconj]
    _ = 𝟙 _ := by simp

set_option backward.isDefEq.respectTransparency false in
/-- Canonical pullback iso `Φ_h(proEtLocallyConstantSheaf X A) ≅ proEtLocallyConstantSheaf X A`
whose components on every `U : X.ProEt` are the identity map. -/
def proEtLocallyConstantPullbackIso {X : Scheme.{u}} (h : X ≅ X)
    (A : Type (u + 1)) [AddCommGroup A] :
    (proEtSheafEquiv h).functor.obj (proEtLocallyConstantSheaf X A) ≅
      proEtLocallyConstantSheaf X A where
  hom := ⟨{
    app := fun _ => 𝟙 _
    naturality := fun {U V} g => by
      simp only [Category.comp_id, Category.id_comp]
      change (locallyConstantPresheafAb A).map ((proEtMap h.hom).map g.unop).left.op =
        (locallyConstantPresheafAb A).map g.unop.left.op
      rw [proEtMap_map_left] }⟩
  inv := ⟨{
    app := fun _ => 𝟙 _
    naturality := fun {U V} g => by
      simp only [Category.comp_id, Category.id_comp]
      change (locallyConstantPresheafAb A).map g.unop.left.op =
        (locallyConstantPresheafAb A).map ((proEtMap h.hom).map g.unop).left.op
      rw [proEtMap_map_left] }⟩
  hom_inv_id := by ext1; ext1; funext U; exact Category.id_comp _
  inv_hom_id := by ext1; ext1; funext U; exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
lemma proEtConstSheafIsoLocallyConstant_pullback {X : Scheme.{u}} (h : X ≅ X)
    (A : Type (u + 1)) [AddCommGroup A] :
    (proEtSheafEquiv h).functor.map (proEtConstSheafIsoLocallyConstant X A).hom ≫
        (proEtLocallyConstantPullbackIso h A).hom =
      proEtConstSheafPullbackInv h (AddCommGrpCat.of A) ≫
        (proEtConstSheafIsoLocallyConstant X A).hom := by
  let J := Scheme.ProEt.topology X
  let A_ab := AddCommGrpCat.of A
  let constA := proEtConstObj X A_ab
  let e := proEtConstSheafIsoLocallyConstant X A
  let hT := isTerminal_proEtTerminal X
  let adj := constantSheafAdj J AddCommGrpCat.{u + 1} hT
  have hpre : proEtConstSheafPullbackHom h A_ab ≫
      ((proEtSheafEquiv h).functor.map e.hom ≫ (proEtLocallyConstantPullbackIso h A).hom) =
      e.hom := by
    apply (adj.homEquiv A_ab (proEtLocallyConstantSheaf X A)).injective
    simp only [Adjunction.homEquiv_unit]
    have hunit_e : adj.unit.app A_ab ≫ e.hom.hom.app (op (proEtTerminal X)) =
        (constToProEtLocallyConstant X A).app (op (proEtTerminal X)) := by
      have hts : (toSheafify J ((Functor.const (X.ProEt)ᵒᵖ).obj A_ab)).app (op (proEtTerminal X)) ≫
          e.hom.hom.app (op (proEtTerminal X)) =
          (constToProEtLocallyConstant X A).app (op (proEtTerminal X)) :=
        congrArg (fun τ => τ.app (op (proEtTerminal X)))
          (proEtConstSheafIsoLocallyConstant_toSheafify X A)
      have hunit_eq : adj.unit.app A_ab =
          (toSheafify J ((Functor.const (X.ProEt)ᵒᵖ).obj A_ab)).app (op (proEtTerminal X)) := by
        dsimp only [adj, constantSheafAdj]
        rw [Adjunction.comp_unit_app, constantPresheafAdj_unit_app]
        exact Category.id_comp _
      rw [hunit_eq]
      exact hts
    change adj.unit.app A_ab ≫
        (proEtConstSheafPullbackHom h A_ab).hom.app (op (proEtTerminal X)) ≫
        e.hom.hom.app (op ((proEtMap h.hom).obj (proEtTerminal X))) ≫ 𝟙 _ =
      adj.unit.app A_ab ≫ e.hom.hom.app (op (proEtTerminal X))
    rw [Category.comp_id, ← Category.assoc, proEtConstSheafPullbackHom_unit_comp h A_ab,
      Category.assoc]
    have hnat := e.hom.hom.naturality (hT.from ((proEtMap h.hom).obj (proEtTerminal X))).op
    rw [hnat, ← Category.assoc, hunit_e]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    exact LocallyConstant.ext fun _ => rfl
  calc (proEtSheafEquiv h).functor.map e.hom ≫ (proEtLocallyConstantPullbackIso h A).hom
      = (proEtConstSheafPullbackInv h A_ab ≫ proEtConstSheafPullbackHom h A_ab) ≫
          ((proEtSheafEquiv h).functor.map e.hom ≫ (proEtLocallyConstantPullbackIso h A).hom) := by
          rw [proEtConstSheafPullbackInv_comp_hom, Category.id_comp]
    _ = proEtConstSheafPullbackInv h A_ab ≫ e.hom := by rw [Category.assoc, hpre]

end LocallyConstantSheaf

/-! ## Section 2: `p`-adic Continuous Sections and Reduction Morphisms -/

section PadicSections

private lemma padicIntOfCompat'_dvd {ℓ : ℕ} [Fact ℓ.Prime]
    (c : ∀ n : ℕ, ZMod (ℓ ^ n))
    (hc : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (c (n + 1)) = c n)
    (i : ℕ) :
    (ℓ : ℤ) ^ i ∣ ((c (i + 1)).val : ℤ) - ((c i).val : ℤ) := by
  have _ : NeZero (ℓ ^ i) := ⟨(pow_pos (Fact.out : Nat.Prime ℓ).pos i).ne'⟩
  have hcast : (((c (i + 1)).val : ℤ) : ZMod (ℓ ^ i)) = (((c i).val : ℤ) : ZMod (ℓ ^ i)) := by
    have h1 := hc i
    have h2 : c (i + 1) = ((c (i + 1)).val : ZMod (ℓ ^ (i + 1))) := (ZMod.natCast_zmod_val _).symm
    rw [h2, map_natCast] at h1
    rw [Int.cast_natCast, Int.cast_natCast, h1, ZMod.natCast_zmod_val]
  rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast, sub_self]

private def padicIntOfCompat' {ℓ : ℕ} [Fact ℓ.Prime]
    (c : ∀ n : ℕ, ZMod (ℓ ^ n))
    (hc : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (c (n + 1)) = c n) :
    ℤ_[ℓ] :=
  PadicInt.ofIntSeq (fun n => ((c n).val : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => ((c n).val : ℤ)) ℓ
      (padicIntOfCompat'_dvd c hc))

private lemma toZModPow_padicIntOfCompat' {ℓ : ℕ} [Fact ℓ.Prime]
    (c : ∀ n : ℕ, ZMod (ℓ ^ n))
    (hc : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (c (n + 1)) = c n)
    (n : ℕ) :
    PadicInt.toZModPow n (padicIntOfCompat' c hc) = c n := by
  have _ : NeZero (ℓ ^ n) := ⟨(pow_pos (Fact.out : Nat.Prime ℓ).pos n).ne'⟩
  dsimp only [padicIntOfCompat']
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (padicIntOfCompat'_dvd c hc),
    Int.cast_natCast, ZMod.natCast_zmod_val]

lemma isLocallyConstant_toZModPow (ℓ n : ℕ) [Fact ℓ.Prime] :
    IsLocallyConstant (PadicInt.toZModPow (p := ℓ) n) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  have hpos : (0 : ℝ) < (ℓ : ℝ) ^ (-(n : ℤ)) :=
    zpow_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime ℓ).pos) _
  refine ⟨Metric.ball z ((ℓ : ℝ) ^ (-(n : ℤ))), Metric.isOpen_ball, Metric.mem_ball_self hpos, ?_⟩
  intro y hy
  have hle : ‖y - z‖ ≤ (ℓ : ℝ) ^ (-(n : ℤ)) := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hmem : y - z ∈ RingHom.ker (PadicInt.toZModPow (p := ℓ) n) := by
    rw [PadicInt.ker_toZModPow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow (y - z) n).mp hle
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  exact hmem

private lemma continuous_padicIntOfCompat {T : Type*} [TopologicalSpace T] {ℓ : ℕ} [Fact ℓ.Prime]
    (g : ∀ n : ℕ, LocallyConstant T (ZMod (ℓ ^ n)))
    (hg : ∀ (n : ℕ) (x : T),
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (g (n + 1) x) = g n x) :
    Continuous (fun x : T => padicIntOfCompat' (fun n => g n x) (fun n => hg n x)) := by
  rw [Metric.continuous_iff']
  intro x ε hε
  have hp_gt : (1 : ℝ) < (ℓ : ℝ) := Nat.one_lt_cast.mpr (Fact.out : Nat.Prime ℓ).one_lt
  have hinv_lt : ((ℓ : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hp_gt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hinv_lt
  obtain ⟨V, hV_open, hxV, hV_const⟩ := (g N).isLocallyConstant.exists_open x
  refine Filter.eventually_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hxV, fun y hy => ?_⟩
  have hmod : PadicInt.toZModPow N (padicIntOfCompat' (fun n => g n y) (fun n => hg n y) -
      padicIntOfCompat' (fun n => g n x) (fun n => hg n x)) = 0 := by
    rw [map_sub, toZModPow_padicIntOfCompat', toZModPow_padicIntOfCompat',
      show (g N) y = (g N) x from hV_const y hy, sub_self]
  have hmem : padicIntOfCompat' (fun n => g n y) (fun n => hg n y) -
      padicIntOfCompat' (fun n => g n x) (fun n => hg n x) ∈
      (Ideal.span {(ℓ : ℤ_[ℓ]) ^ N} : Ideal ℤ_[ℓ]) := by
    rw [← PadicInt.ker_toZModPow]
    exact hmod
  have hnorm : ‖padicIntOfCompat' (fun n => g n y) (fun n => hg n y) -
      padicIntOfCompat' (fun n => g n x) (fun n => hg n x)‖ ≤ (ℓ : ℝ) ^ (-(N : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ N).mpr hmem
  have hpow_eq : (ℓ : ℝ) ^ (-(N : ℤ)) = ((ℓ : ℝ)⁻¹) ^ N := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [dist_eq_norm]
  exact hnorm.trans_lt (hpow_eq ▸ hN)

set_option backward.isDefEq.respectTransparency false in
/-- Reduction from `ulift(X.ellAdicSheaf ℓ)` to `proEtLocallyConstantSheaf X (ULift (ZMod (ℓ ^ n)))`. -/
def redLC (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶
      proEtLocallyConstantSheaf X (ULift.{u + 1, 0} (ZMod (ℓ ^ n))) :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom
        { toFun := fun f =>
            let fc : C(U.unop.left, ℤ_[ℓ]) := f.down
            ⟨fun x => ULift.up (PadicInt.toZModPow n (fc x)),
              ((isLocallyConstant_toZModPow ℓ n).comp_continuous fc.continuous).comp ULift.up⟩
          map_zero' := LocallyConstant.ext fun _ => congrArg ULift.up (map_zero _)
          map_add' := fun f₁ f₂ => LocallyConstant.ext fun _ => congrArg ULift.up (map_add _ _ _) }
     naturality := fun _ _ _ => by
       apply AddCommGrpCat.hom_ext
       apply AddMonoidHom.ext
       intro _
       exact LocallyConstant.ext fun _ => rfl }⟩

/-- Reduction from `ulift(X.ellAdicSheaf ℓ)` to `proEtConstSheaf X (ZMod (ℓ ^ n))`. -/
def ellAdicRed (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n)) :=
  redLC X ℓ n ≫ (proEtConstSheafIsoLocallyConstant X (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))).inv

set_option backward.isDefEq.respectTransparency false in
lemma ellAdicRed_compat (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ellAdicRed X ℓ (n + 1) ≫ proEtConstCast X ℓ n = ellAdicRed X ℓ n := by
  let e₁ := proEtConstSheafIsoLocallyConstant X (ULift.{u + 1, 0} (ZMod (ℓ ^ (n + 1))))
  let e₀ := proEtConstSheafIsoLocallyConstant X (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))
  dsimp only [ellAdicRed]
  rw [← cancel_mono e₀.hom]
  calc ((redLC X ℓ (n + 1) ≫ e₁.inv) ≫ proEtConstCast X ℓ n) ≫ e₀.hom
      = redLC X ℓ (n + 1) ≫ e₁.inv ≫ (proEtConstMap X (zmodPowCastHom.{u} ℓ n) ≫ e₀.hom) := by
          simp only [proEtConstCast, Category.assoc]
    _ = redLC X ℓ (n + 1) ≫ e₁.inv ≫
          (e₁.hom ≫ proEtLocallyConstantMap X (zmodPowCastHom.{u} ℓ n).hom) := by
          rw [proEtConstSheafIsoLocallyConstant_naturality_hom]
    _ = redLC X ℓ (n + 1) ≫ proEtLocallyConstantMap X (zmodPowCastHom.{u} ℓ n).hom := by
          rw [← Category.assoc e₁.inv, Iso.inv_hom_id, Category.id_comp]
    _ = redLC X ℓ n := by
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U
          apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
          intro f
          let fc : C(U.unop.left, ℤ_[ℓ]) := f.down
          refine LocallyConstant.ext fun x => congrArg ULift.up ?_
          exact congrArg (fun φ : ℤ_[ℓ] →+* ZMod (ℓ ^ n) => φ (fc x))
            (PadicInt.zmod_cast_comp_toZModPow n (n + 1) (Nat.le_succ n))
    _ = (redLC X ℓ n ≫ e₀.inv) ≫ e₀.hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
lemma ellAdicRed_smul (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (c : ℤ_[ℓ]) (n : ℕ) :
    ellAdicCohomologySheafSMul X ℓ c ≫ ellAdicRed X ℓ n =
      ellAdicRed X ℓ n ≫ proEtConstSheafSMul X (ZMod (ℓ ^ n)) (PadicInt.toZModPow n c) := by
  let e := proEtConstSheafIsoLocallyConstant X (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))
  let g := etaleSMulHom.{u} (ZMod (ℓ ^ n)) (PadicInt.toZModPow n c)
  dsimp only [ellAdicRed, proEtConstSheafSMul]
  rw [← cancel_mono e.hom]
  calc (ellAdicCohomologySheafSMul X ℓ c ≫ redLC X ℓ n ≫ e.inv) ≫ e.hom
      = ellAdicCohomologySheafSMul X ℓ c ≫ redLC X ℓ n := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = redLC X ℓ n ≫ proEtLocallyConstantMap X g.hom := by
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U
          apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
          intro f
          let fc : C(U.unop.left, ℤ_[ℓ]) := f.down
          refine LocallyConstant.ext fun x => congrArg ULift.up ?_
          exact map_mul (PadicInt.toZModPow n) c (fc x)
    _ = redLC X ℓ n ≫ (e.inv ≫ e.hom) ≫ proEtLocallyConstantMap X g.hom := by
          rw [Iso.inv_hom_id, Category.id_comp]
    _ = redLC X ℓ n ≫ e.inv ≫ (proEtConstMap X g ≫ e.hom) := by
          rw [Category.assoc e.inv, ← proEtConstSheafIsoLocallyConstant_naturality_hom X g]
    _ = ((redLC X ℓ n ≫ e.inv) ≫ proEtConstMap X g) ≫ e.hom := by
          simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
lemma ellAdicRed_pullback (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (h : X ≅ X) (n : ℕ) :
    (proEtSheafEquiv h).functor.map (ellAdicRed X ℓ n) ≫
        proEtConstSheafPullbackInv h (AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))) =
      (ellAdicSheafPullbackIso X ℓ h).hom ≫ ellAdicRed X ℓ n := by
  let A := ULift.{u + 1, 0} (ZMod (ℓ ^ n))
  let e := proEtConstSheafIsoLocallyConstant X A
  let Φ := (proEtSheafEquiv h).functor
  dsimp only [ellAdicRed]
  rw [← cancel_mono e.hom]
  calc (Φ.map (redLC X ℓ n ≫ e.inv) ≫ proEtConstSheafPullbackInv h (AddCommGrpCat.of A)) ≫ e.hom
      = Φ.map (redLC X ℓ n) ≫ Φ.map e.inv ≫
          (proEtConstSheafPullbackInv h (AddCommGrpCat.of A) ≫ e.hom) := by
          simp only [Φ.map_comp, Category.assoc]
    _ = Φ.map (redLC X ℓ n) ≫ Φ.map e.inv ≫
          (Φ.map e.hom ≫ (proEtLocallyConstantPullbackIso h A).hom) := by
          rw [← proEtConstSheafIsoLocallyConstant_pullback h A]
    _ = Φ.map (redLC X ℓ n) ≫ (proEtLocallyConstantPullbackIso h A).hom := by
          rw [← Category.assoc (Φ.map e.inv), ← Φ.map_comp, Iso.inv_hom_id, Φ.map_id,
            Category.id_comp]
    _ = (ellAdicSheafPullbackIso X ℓ h).hom ≫ redLC X ℓ n := by
          apply Sheaf.hom_ext; apply NatTrans.ext; funext U
          apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
          intro f
          exact LocallyConstant.ext fun _ => rfl
    _ = ((ellAdicSheafPullbackIso X ℓ h).hom ≫ redLC X ℓ n ≫ e.inv) ≫ e.hom := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end PadicSections

/-! ## Section 3: Kernel Property of the Pro-Étale Milnor Complex -/

section MilnorKernel

set_option backward.isDefEq.respectTransparency false in
private def proEtMilnor_isKernel (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    IsLimit (KernelFork.ofι
      (proEtMilnorShortComplex X ℓ (ellAdicRed X ℓ) (ellAdicRed_compat X ℓ)).f
      (proEtMilnorShortComplex X ℓ (ellAdicRed X ℓ) (ellAdicRed_compat X ℓ)).zero) := by
  dsimp only [proEtMilnorShortComplex]
  let F : ℕ → Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
    fun n => proEtConstSheaf X (ZMod (ℓ ^ n))
  let F_inf :=
    (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
      (X.ellAdicSheaf ℓ)
  let g_milnor : ∏ᶜ F ⟶ ∏ᶜ F :=
    Limits.Pi.lift fun n : ℕ =>
      Limits.Pi.π F n - Limits.Pi.π F (n + 1) ≫ proEtConstCast X ℓ n
  let e (n : ℕ) := proEtConstSheafIsoLocallyConstant X (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))
  let toLC {A : Type (u + 1)} [AddCommGroup A] (U : (X.ProEt)ᵒᵖ)
      (s : (proEtLocallyConstantSheaf X A).obj.obj U) : LocallyConstant U.unop.left A := s
  have hker_compat : ∀ {G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}
      (k : G ⟶ ∏ᶜ F) (_ : k ≫ g_milnor = 0) (n : ℕ),
      (k ≫ Limits.Pi.π F (n + 1)) ≫ proEtConstCast X ℓ n = k ≫ Limits.Pi.π F n := by
    intro G k hk n
    have h0 : k ≫ (Limits.Pi.π F n - Limits.Pi.π F (n + 1) ≫ proEtConstCast X ℓ n) = 0 := by
      have h1 := congrArg (fun f => f ≫ Limits.Pi.π F n) hk
      simp only [Category.assoc, zero_comp] at h1
      simpa [g_milnor] using h1
    rw [Preadditive.comp_sub, sub_eq_zero] at h0
    exact (Category.assoc _ _ _).trans h0.symm
  have hlc_val : ∀ {G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}
      (k : G ⟶ ∏ᶜ F) (hk : k ≫ g_milnor = 0) (U : (X.ProEt)ᵒᵖ) (s : G.obj.obj U) (n : ℕ)
      (x : U.unop.left),
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
        ((toLC U ((k ≫ Limits.Pi.π F (n + 1) ≫ (e (n + 1)).hom).hom.app U s) x).down) =
        (toLC U ((k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U s) x).down := by
    intro G k hk U s n x
    have hnat := proEtConstSheafIsoLocallyConstant_naturality_hom X (zmodPowCastHom.{u} ℓ n)
    have hcomp : k ≫ Limits.Pi.π F (n + 1) ≫ (e (n + 1)).hom ≫
        proEtLocallyConstantMap X (zmodPowCastHom.{u} ℓ n).hom =
        k ≫ Limits.Pi.π F n ≫ (e n).hom := by
      rw [← hnat, ← Category.assoc (Limits.Pi.π F (n + 1)), ← Category.assoc k]
      change ((k ≫ Limits.Pi.π F (n + 1)) ≫ proEtConstCast X ℓ n) ≫ (e n).hom = _
      rw [hker_compat k hk n, Category.assoc]
    exact congrArg (fun f => (toLC U (f.hom.app U s) x).down) hcomp
  let g_sec {G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}
      (k : G ⟶ ∏ᶜ F) (U : (X.ProEt)ᵒᵖ) (s : G.obj.obj U) (n : ℕ) :
      LocallyConstant U.unop.left (ZMod (ℓ ^ n)) :=
    LocallyConstant.map ULift.down (toLC U ((k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U s))
  let mkLift : ∀ {G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}
      (k : G ⟶ ∏ᶜ F) (_ : k ≫ g_milnor = 0), G ⟶ F_inf := fun {G} k hk =>
    let funSec (U : (X.ProEt)ᵒᵖ) (s : G.obj.obj U) : C(U.unop.left, ℤ_[ℓ]) :=
      ⟨fun x => padicIntOfCompat' (fun n => g_sec k U s n x) (fun n => hlc_val k hk U s n x),
       continuous_padicIntOfCompat (g_sec k U s) (fun n x => hlc_val k hk U s n x)⟩
    ⟨{ app := fun U => AddCommGrpCat.ofHom
          { toFun := fun s => ULift.up (funSec U s)
            map_zero' := congrArg ULift.up <| ContinuousMap.ext fun x =>
              PadicInt.ext_of_toZModPow.mp fun n => by
                change PadicInt.toZModPow n
                    (padicIntOfCompat' (fun m => g_sec k U 0 m x)
                      (fun m => hlc_val k hk U 0 m x)) =
                  PadicInt.toZModPow n 0
                rw [toZModPow_padicIntOfCompat', map_zero]
                have h0 : (k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U 0 = 0 := map_zero _
                change (toLC U ((k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U 0) x).down = 0
                rw [h0]; rfl
            map_add' := fun s₁ s₂ => congrArg ULift.up <| ContinuousMap.ext fun x =>
              PadicInt.ext_of_toZModPow.mp fun n => by
                change PadicInt.toZModPow n
                    (padicIntOfCompat' (fun m => g_sec k U (s₁ + s₂) m x)
                      (fun m => hlc_val k hk U (s₁ + s₂) m x)) =
                  PadicInt.toZModPow n
                    (padicIntOfCompat' (fun m => g_sec k U s₁ m x)
                        (fun m => hlc_val k hk U s₁ m x) +
                     padicIntOfCompat' (fun m => g_sec k U s₂ m x)
                        (fun m => hlc_val k hk U s₂ m x))
                rw [map_add, toZModPow_padicIntOfCompat', toZModPow_padicIntOfCompat',
                  toZModPow_padicIntOfCompat']
                have hadd : (k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U (s₁ + s₂) =
                    (k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U s₁ +
                    (k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U s₂ := map_add _ s₁ s₂
                change (toLC U ((k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U (s₁ + s₂)) x).down =
                  (toLC U ((k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U s₁) x).down +
                  (toLC U ((k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.app U s₂) x).down
                rw [hadd]; rfl }
       naturality := fun {U V} f => by
         apply AddCommGrpCat.hom_ext
         apply AddMonoidHom.ext
         intro s
         refine congrArg ULift.up <| ContinuousMap.ext fun x =>
           PadicInt.ext_of_toZModPow.mp fun n => ?_
         change PadicInt.toZModPow n
             (padicIntOfCompat' (fun m => g_sec k V (G.obj.map f s) m x)
               (fun m => hlc_val k hk V (G.obj.map f s) m x)) =
           PadicInt.toZModPow n
             (padicIntOfCompat' (fun m => g_sec k U s m (f.unop.left.base x))
               (fun m => hlc_val k hk U s m (f.unop.left.base x)))
         rw [toZModPow_padicIntOfCompat', toZModPow_padicIntOfCompat']
         have hnat := ConcreteCategory.congr_hom
           ((k ≫ Limits.Pi.π F n ≫ (e n).hom).hom.naturality f) s
         exact congrArg (fun φ => (toLC V φ x).down) hnat }⟩
  refine KernelFork.IsLimit.ofι (Limits.Pi.lift (ellAdicRed X ℓ)) _ (fun k hk => mkLift k hk) ?_ ?_
  · intro G k hk
    apply Limits.Pi.hom_ext
    intro n
    have hlift_π : Limits.Pi.lift (ellAdicRed X ℓ) ≫ Limits.Pi.π F n = ellAdicRed X ℓ n :=
      Limits.Pi.lift_comp_π (ellAdicRed X ℓ) n
    rw [Category.assoc, hlift_π]
    rw [← cancel_mono (e n).hom]
    dsimp only [ellAdicRed, e]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
    intro s
    refine LocallyConstant.ext fun x => congrArg ULift.up ?_
    change PadicInt.toZModPow n
        (padicIntOfCompat' (fun m => g_sec k U s m x) (fun m => hlc_val k hk U s m x)) = _
    rw [toZModPow_padicIntOfCompat']
    rfl
  · intro G k hk m hm
    apply Sheaf.hom_ext; apply NatTrans.ext; funext U
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
    intro s
    refine congrArg ULift.up <| ContinuousMap.ext fun x =>
      PadicInt.ext_of_toZModPow.mp fun n => ?_
    have hmn : m ≫ redLC X ℓ n = k ≫ Limits.Pi.π F n ≫ (e n).hom := by
      have h1 := congrArg (fun f => f ≫ Limits.Pi.π F n ≫ (e n).hom) hm
      have h2 : Limits.Pi.lift (ellAdicRed X ℓ) ≫ Limits.Pi.π F n = ellAdicRed X ℓ n :=
        Limits.Pi.lift_comp_π (ellAdicRed X ℓ) n
      simp only [Category.assoc] at h1
      rw [← Category.assoc (Limits.Pi.lift (ellAdicRed X ℓ)), h2] at h1
      dsimp only [ellAdicRed, e] at h1
      rw [Category.assoc (redLC X ℓ n), Iso.inv_hom_id, Category.comp_id] at h1
      exact h1
    have hpt := congrArg (fun f => (toLC U (f.hom.app U s) x).down) hmn
    let fc : C(U.unop.left, ℤ_[ℓ]) := (m.hom.app U s).down
    change PadicInt.toZModPow n (fc x) =
      PadicInt.toZModPow n
        (padicIntOfCompat' (fun m => g_sec k U s m x) (fun m => hlc_val k hk U s m x))
    rw [toZModPow_padicIntOfCompat']
    exact hpt

end MilnorKernel

/-! ## Section 4: Weakly Contractible Epimorphisms, AB4*, and `ellAdicSheaf_ses_proEtale` -/

section WeaklyContractibleExactness

/-- Elementary surjectivity of `1 - shift` on a countable product of abelian groups with
surjective transition maps. -/
lemma surjective_pi_sub_shift {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]
    (π : ∀ n, G (n + 1) →+ G n) (hπ : ∀ n, Function.Surjective (π n)) :
    Function.Surjective (fun x : ∀ n, G n => fun n => x n - π n (x (n + 1))) := by
  intro y
  let x : ∀ n, G n := Nat.rec (0 : G 0) (fun n prev => (hπ n (prev - y n)).choose)
  refine ⟨x, funext fun n => ?_⟩
  have hx : π n (x (n + 1)) = x n - y n := (hπ n (x n - y n)).choose_spec
  dsimp only
  rw [hx, sub_sub_cancel]

private lemma isLocallySurjective_of_surjective_on_wContractible (X : Scheme.{u})
    {F G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}} (f : F ⟶ G)
    (hsurj : ∀ U : X.ProEt, Scheme.ProEt.IsAffineWContractible U →
      Function.Surjective (f.hom.app (op U))) :
    Sheaf.IsLocallySurjective f := by
  rw [← Sheaf.isLocallySurjective_sheafToPresheaf_map_iff]
  refine ⟨fun {U} s => ?_⟩
  obtain ⟨I, Ui, p, hp, hUi⟩ := Scheme.ProEt.hasEnoughObjects_isAffineWContractible U
  refine (Scheme.ProEt.topology X).superset_covering (fun V q hq => ?_) hp
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff Ui p q).mp hq
  obtain ⟨u, hu⟩ := hsurj (Ui i) (hUi i) (G.obj.map (p i).op s)
  refine ⟨F.obj.map a.op u, ?_⟩
  change f.hom.app (op V) (F.obj.map a.op u) = G.obj.map (a ≫ p i).op s
  have hnat : f.hom.app (op V) (F.obj.map a.op u) = G.obj.map a.op (f.hom.app (op (Ui i)) u) :=
    ConcreteCategory.congr_hom (f.hom.naturality a.op) u
  rw [hnat, hu, ← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp]

private def limSectionsCone (X : Scheme.{u}) (U : X.ProEt)
    (D : Discrete ℕ ⥤ Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :
    Cone (D ⋙ (sheafToPresheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⋙
      (evaluation (X.ProEt)ᵒᵖ AddCommGrpCat.{u + 1}).obj (op U))) where
  pt := AddCommGrpCat.of (∀ n : ℕ, (D.obj ⟨n⟩).obj.obj (op U))
  π :=
    { app := fun j => AddCommGrpCat.ofHom
        (Pi.evalAddMonoidHom (fun m => (D.obj ⟨m⟩).obj.obj (op U)) j.as)
      naturality := fun {j₁ j₂} f => by
        cases j₁ with | mk n₁ =>
        cases j₂ with | mk n₂ =>
        have h : n₁ = n₂ := Discrete.eq_of_hom f
        subst h
        have hf : f = 𝟙 (Discrete.mk n₁) := Subsingleton.elim _ _
        subst hf
        simp }

private def limSectionsIsLimit (X : Scheme.{u}) (U : X.ProEt)
    (D : Discrete ℕ ⥤ Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :
    IsLimit (limSectionsCone X U D) where
  lift s := AddCommGrpCat.ofHom
    { toFun := fun x n => (s.π.app ⟨n⟩).hom x
      map_zero' := funext fun n => (s.π.app ⟨n⟩).hom.map_zero
      map_add' := fun x y => funext fun n => (s.π.app ⟨n⟩).hom.map_add x y }
  fac s j := by
    cases j
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro _
    rfl
  uniq s m hm := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    funext n
    exact ConcreteCategory.congr_hom (hm ⟨n⟩) x

private def limSectionsIso (X : Scheme.{u}) (U : X.ProEt)
    (D : Discrete ℕ ⥤ Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :
    (limit D).obj.obj (op U) ≅ AddCommGrpCat.of (∀ n : ℕ, (D.obj ⟨n⟩).obj.obj (op U)) :=
  IsLimit.conePointUniqueUpToIso
    (isLimitOfPreserves
      (sheafToPresheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⋙
        (evaluation (X.ProEt)ᵒᵖ AddCommGrpCat.{u + 1}).obj (op U))
      (limit.isLimit D))
    (limSectionsIsLimit X U D)

private lemma limSectionsIso_hom_apply (X : Scheme.{u}) (U : X.ProEt)
    (D : Discrete ℕ ⥤ Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})
    (x : (limit D).obj.obj (op U)) (n : ℕ) :
    (limSectionsIso X U D).hom x n = (limit.π D ⟨n⟩).hom.app (op U) x :=
  ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_hom_comp
      (isLimitOfPreserves
        (sheafToPresheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⋙
          (evaluation (X.ProEt)ᵒᵖ AddCommGrpCat.{u + 1}).obj (op U))
        (limit.isLimit D))
      (limSectionsIsLimit X U D) ⟨n⟩) x

private lemma epi_proEtConstCast (X : Scheme.{u}) (ℓ n : ℕ) :
    Epi (proEtConstCast X ℓ n) := by
  have _ : Epi (zmodPowCastHom.{u} ℓ n) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro ⟨y⟩
    obtain ⟨x, hx⟩ := ZMod.ringHom_surjective
      (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) y
    exact ⟨⟨x⟩, congrArg ULift.up hx⟩
  let adj := constantSheafAdj (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} (isTerminal_proEtTerminal X)
  refine ⟨fun {Z} a b hab => ?_⟩
  dsimp only [proEtConstCast, proEtConstMap, proEtConstSheaf, proEtConstObj] at a b hab ⊢
  apply (adj.homEquiv _ _).injective
  have h1 := congrArg (adj.homEquiv _ _) hab
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at h1
  exact (cancel_epi (zmodPowCastHom.{u} ℓ n)).mp h1

private lemma epi_proEtMilnor_g (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    Epi (proEtMilnorShortComplex X ℓ (ellAdicRed X ℓ) (ellAdicRed_compat X ℓ)).g := by
  dsimp only [proEtMilnorShortComplex]
  let F : ℕ → Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
    fun n => proEtConstSheaf X (ZMod (ℓ ^ n))
  let g : ∏ᶜ F ⟶ ∏ᶜ F :=
    Limits.Pi.lift fun n : ℕ =>
      Limits.Pi.π F n - Limits.Pi.π F (n + 1) ≫ proEtConstCast X ℓ n
  change Epi g
  have _ : Sheaf.IsLocallySurjective g := by
    refine isLocallySurjective_of_surjective_on_wContractible X g fun U hU => ?_
    have _ : IsAffine U.left := hU.1
    have hπ_surj : ∀ n : ℕ, Function.Surjective ((proEtConstCast X ℓ n).hom.app (op U)) := by
      intro n
      have _ : Epi (proEtConstCast X ℓ n) := epi_proEtConstCast X ℓ n
      have hloc : Sheaf.IsLocallySurjective (proEtConstCast X ℓ n) :=
        (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u + 1}
          (proEtConstCast X ℓ n)).mpr inferInstance
      exact Scheme.ProEt.surjective_app_of_isWContractible_of_concrete U hU.2
        (proEtConstCast X ℓ n) hloc
    let eU : (∏ᶜ F).obj.obj (op U) ≅ AddCommGrpCat.of (∀ n : ℕ, (F n).obj.obj (op U)) :=
      limSectionsIso X U (Discrete.functor F)
    have heU : ∀ (x : (∏ᶜ F).obj.obj (op U)) (n : ℕ),
        eU.hom x n = (Limits.Pi.π F n).hom.app (op U) x :=
      fun x n => limSectionsIso_hom_apply X U (Discrete.functor F) x n
    have hconj : ∀ x : (∏ᶜ F).obj.obj (op U), ∀ n : ℕ,
        eU.hom (g.hom.app (op U) x) n =
          eU.hom x n - (proEtConstCast X ℓ n).hom.app (op U) (eU.hom x (n + 1)) := by
      intro x n
      rw [heU, heU, heU]
      have hfac : g ≫ Limits.Pi.π F n =
          Limits.Pi.π F n - Limits.Pi.π F (n + 1) ≫ proEtConstCast X ℓ n :=
        Limits.Pi.lift_comp_π _ n
      exact ConcreteCategory.congr_hom (congrArg (fun τ => τ.hom.app (op U)) hfac) x
    intro y
    obtain ⟨v, hv⟩ := surjective_pi_sub_shift
      (fun n => ((proEtConstCast X ℓ n).hom.app (op U)).hom) hπ_surj (eU.hom y)
    refine ⟨eU.inv v, ?_⟩
    have hinj : Function.Injective eU.hom := fun a b hab => by
      have ha : eU.inv (eU.hom a) = a := ConcreteCategory.congr_hom eU.hom_inv_id a
      have hb : eU.inv (eU.hom b) = b := ConcreteCategory.congr_hom eU.hom_inv_id b
      rw [← ha, ← hb, hab]
    apply hinj
    funext n
    rw [hconj (eU.inv v) n]
    have hev : eU.hom (eU.inv v) = v := ConcreteCategory.congr_hom eU.inv_hom_id v
    rw [hev]
    exact congrFun hv n
  exact Sheaf.epi_of_isLocallySurjective g

/-- Countable products in `Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}` are exact (Stacks 0947(4)). -/
theorem proEtAb_hasExactLimitsOfShape_nat (X : Scheme.{u}) :
    HasExactLimitsOfShape (Discrete ℕ) (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) := by
  have _ : (lim (J := Discrete ℕ)
      (C := Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})).PreservesEpimorphisms := by
    refine ⟨fun {F G} φ hφ => ?_⟩
    have _ : Sheaf.IsLocallySurjective (limMap φ) := by
      refine isLocallySurjective_of_surjective_on_wContractible X (limMap φ) fun U hU => ?_
      have _ : IsAffine U.left := hU.1
      have hsurj : ∀ n : ℕ, Function.Surjective ((φ.app ⟨n⟩).hom.app (op U)) := by
        intro n
        have _ : Epi (φ.app ⟨n⟩) := inferInstance
        have hloc : Sheaf.IsLocallySurjective (φ.app ⟨n⟩) :=
          (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u + 1} (φ.app ⟨n⟩)).mpr inferInstance
        exact Scheme.ProEt.surjective_app_of_isWContractible_of_concrete U hU.2 (φ.app ⟨n⟩) hloc
      let eF := limSectionsIso X U F
      let eG := limSectionsIso X U G
      intro y
      choose x_n hx_n using fun n : ℕ => hsurj n ((limit.π G ⟨n⟩).hom.app (op U) y)
      refine ⟨eF.inv x_n, ?_⟩
      have hinjG : Function.Injective eG.hom := fun a b hab => by
        have ha : eG.inv (eG.hom a) = a := ConcreteCategory.congr_hom eG.hom_inv_id a
        have hb : eG.inv (eG.hom b) = b := ConcreteCategory.congr_hom eG.hom_inv_id b
        rw [← ha, ← hb, hab]
      apply hinjG
      funext n
      rw [limSectionsIso_hom_apply, limSectionsIso_hom_apply]
      have hfac : limMap φ ≫ limit.π G ⟨n⟩ = limit.π F ⟨n⟩ ≫ φ.app ⟨n⟩ := limMap_π φ ⟨n⟩
      have hpt := ConcreteCategory.congr_hom (congrArg (fun τ => τ.hom.app (op U)) hfac) (eF.inv x_n)
      change (limit.π G ⟨n⟩).hom.app (op U) ((limMap φ).hom.app (op U) (eF.inv x_n)) =
        (φ.app ⟨n⟩).hom.app (op U) ((limit.π F ⟨n⟩).hom.app (op U) (eF.inv x_n)) at hpt
      rw [hpt, ← limSectionsIso_hom_apply X U F (eF.inv x_n) n]
      have hev : eF.hom (eF.inv x_n) = x_n := ConcreteCategory.congr_hom eF.inv_hom_id x_n
      rw [hev]
      exact hx_n n
    exact Sheaf.epi_of_isLocallySurjective (limMap φ)
  exact hasExactLimitsOfShape_of_preservesEpi _ _

/-- **Pro-étale Milnor Short Exact Sequence**:
Constructs compatible reduction maps `red n : ulift(X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n))`
yielding a short exact sequence `0 → ℤ_ℓ → ∏_n (ℤ/ℓ^n) → ∏_n (ℤ/ℓ^n) → 0` in
`Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}`, compatible with `ℤ_[ℓ]`-scalars and scheme automorphisms. -/
theorem ellAdicSheaf_ses_proEtale (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (red : ∀ n : ℕ,
        (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
          (X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n))),
      ∃ (hcompat : ∀ n : ℕ, red (n + 1) ≫ proEtConstCast X ℓ n = red n),
        (proEtMilnorShortComplex X ℓ red hcompat).ShortExact ∧
        (∀ (c : ℤ_[ℓ]) (n : ℕ),
          ellAdicCohomologySheafSMul X ℓ c ≫ red n =
            red n ≫ proEtConstSheafSMul X (ZMod (ℓ ^ n)) (PadicInt.toZModPow n c)) ∧
        (∀ (h : X ≅ X) (n : ℕ),
          (proEtSheafEquiv h).functor.map (red n) ≫
              proEtConstSheafPullbackInv h (AddCommGrpCat.of (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))) =
            (ellAdicSheafPullbackIso X ℓ h).hom ≫ red n) := by
  refine ⟨ellAdicRed X ℓ, ellAdicRed_compat X ℓ, ?_, ellAdicRed_smul X ℓ, ellAdicRed_pullback X ℓ⟩
  let hK := proEtMilnor_isKernel X ℓ
  have hEx : (proEtMilnorShortComplex X ℓ (ellAdicRed X ℓ) (ellAdicRed_compat X ℓ)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ hK
  have hMono : Mono (proEtMilnorShortComplex X ℓ (ellAdicRed X ℓ) (ellAdicRed_compat X ℓ)).f :=
    mono_of_isLimit_fork hK
  have hEpi : Epi (proEtMilnorShortComplex X ℓ (ellAdicRed X ℓ) (ellAdicRed_compat X ℓ)).g :=
    epi_proEtMilnor_g X ℓ
  exact { exact := hEx, mono_f := hMono, epi_g := hEpi }

end WeaklyContractibleExactness

end SimplyBranched.Conductors.DDMM
