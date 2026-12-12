/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.GoodLocusBridge
public import SimplyBranched.Deformation.MainTheoremGenericFibreBase
public import SimplyBranched.Deformation.MainTheoremGenericFibreCharts
public import SimplyBranched.Deformation.MainTheoremGenericFibreCluster
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderBridge
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderStalk
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderComp

/-! # First-order test jets and stalk evaluation lemmas -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SimplyBranched.Deformation SimplyBranched.CurveCover
open AlgebraicGeometry.RingedSpaceThickening (inverseImageBaseRing structureRingMap prescribedIdealSection)
open AlgebraicGeometry.SheafOfModules (stalkMap_germ germ_hom_smul)
open Stacks.SheafOfModules (freeAlgebraStalkBackHom stalkMap_presentation_freeAlgebraStalkBackHom
  freeAlgebraStalkBackHom_coefficientMap presentationStalkSection presentationStalkSection_spec presentationStalkVariable_germ)
open Stacks.Sites.Conormal (conormalSheafStalkLinearEquiv kernelIdeal stalkKernelIdeal conormalClass
  conormalSheafStalkLinearEquiv_germ_conormalClass tensorDifferential conormalSequence_f_class
  tensorDifferentialsSheafStalkLinearEquiv tensorDifferentialsSheafStalkLinearEquiv_germ_tensorDifferential stalkMap_surjective)
open Stacks.Sites.FreeAlgebra (underlyingPresheaf freeAlgebraSheafStalkRingEquiv
  freeAlgebraSheafStalkRingEquiv_variable freeAlgebraSheafVariable freeAlgebraSheafCoefficientMap freeAlgebraSheafCoefficientMap_comp_desc)
open Stacks.RelativeDifferentialStalk (algebraStalk)
open TopCat.Presheaf (exists_germ_eq germ_res_apply germ_stalkSpecializes_apply stalkPushforward_germ stalkFunctor_map_germ_apply stalkCongr_hom germ_eq germ_ext)

universe u
namespace SimplyBranched.Deformation
attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] CategoryTheory.sheafCompose

/-- `PowerSeries.map f` is a local homomorphism whenever `f` is. -/
lemma isLocalHom_powerSeriesMap_of_isLocalHom {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] : IsLocalHom (PowerSeries.map f) :=
  ⟨fun p hp => PowerSeries.isUnit_iff_constantCoeff.mpr <|
    isUnit_of_map_unit f (PowerSeries.constantCoeff p) <| by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map f 0 p, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact PowerSeries.isUnit_iff_constantCoeff.mp hp⟩

section FirstOrderJets
section AbstractJets
set_option backward.isDefEq.respectTransparency false in
lemma ringStalkRingEquiv_germ_abs {X : Scheme.{u}} (x : X.toRingedSpace.carrier)
    (U : Opens X.toRingedSpace.carrier) (hx : x ∈ U) (r : X.toRingedSpace.sheaf.obj.obj (op U)) :
    (TopCat.Presheaf.germ (tenRing X.toRingedSpace.sheaf).obj U x hx).hom r =
      (ringStalkRingEquiv X x).symm ((TopCat.Presheaf.germ X.toRingedSpace.sheaf.obj U x hx).hom r) :=
  ((ringStalkRingEquiv X x).symm_apply_eq.mpr (ringStalkRingEquiv_germ X x U hx r).symm).symm

set_option backward.isDefEq.respectTransparency false in
lemma stalkMap_germ_abs {X : Scheme.{u}} (x : X.toRingedSpace.carrier)
    {M N : SheafOfModules.{u} (tenRing X.toRingedSpace.sheaf)} (φ : M ⟶ N)
    (U : Opens X.toRingedSpace.carrier) (hx : x ∈ U) (s : M.val.presheaf.obj (op U)) :
    ((stalkF X.toRingedSpace.sheaf x).map φ).hom ((modGerm M U x hx).hom s) = (modGerm N U x hx).hom ((φ.val.app (op U)).hom s) :=
  stalkMap_germ (tenRing X.toRingedSpace.sheaf) x φ U hx s

set_option backward.isDefEq.respectTransparency false in
/-- Lift of a stalk element of a sheaf of commutative rings to the stalk of its underlying type presheaf. -/
def toUndAbs {X : TopCat.{u}} (B_tot : Sheaf (siteTop X) CommRingCat.{u}) (x : X)
    (b : ToType (TopCat.Presheaf.stalk B_tot.obj x)) : TopCat.Presheaf.stalk (underlyingPresheaf (siteTop X) B_tot) x :=
  let ex := exists_germ_eq B_tot.obj b
  TopCat.Presheaf.germ (underlyingPresheaf (siteTop X) B_tot) ex.choose x ex.choose_spec.choose ex.choose_spec.choose_spec.choose

set_option backward.isDefEq.respectTransparency false in
lemma toUndAbs_germ {X : TopCat.{u}} (B_tot : Sheaf (siteTop X) CommRingCat.{u}) (x : X)
    (U : Opens X) (hx : x ∈ U) (s : B_tot.obj.obj (op U)) :
    toUndAbs B_tot x ((TopCat.Presheaf.germ B_tot.obj U x hx).hom s) = TopCat.Presheaf.germ (underlyingPresheaf (siteTop X) B_tot) U x hx s := by
  dsimp only [toUndAbs]; let ex := exists_germ_eq B_tot.obj ((TopCat.Presheaf.germ B_tot.obj U x hx).hom s)
  obtain ⟨W, hxW, i₁, i₂, hi⟩ := germ_eq B_tot.obj x ex.choose_spec.choose hx _ s ex.choose_spec.choose_spec.choose_spec
  exact germ_ext (underlyingPresheaf (siteTop X) B_tot) W hxW i₁ i₂ (show ((underlyingPresheaf (siteTop X) B_tot).map i₁.op) _ = ((underlyingPresheaf (siteTop X) B_tot).map i₂.op) s from hi)

set_option backward.isDefEq.respectTransparency false in
/-- Abstract canonical stalk differential class on a sheaf site `X : TopCat`. -/
def tdX₂StalkTop {X : TopCat.{u}} (R₂ B_tot : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (a₂ : R₂ ⟶ B_tot)
    (x : X) (b : ToType (TopCat.Presheaf.stalk B_tot.obj x)) :
    (stalkF B_tot x).obj (presSeq R₂ B_tot a₂ (underlyingPresheaf (Opens.grothendieckTopology X) B_tot) (𝟙 _)).X₂ :=
  let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds x)) := Classical.decEq _
  let J := Opens.grothendieckTopology X; let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
  let e_free := freeAlgebraSheafStalkRingEquiv R₂ (underlyingPresheaf J B_tot) x
  let e_td := tensorDifferentialsSheafStalkLinearEquiv R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can x
  let _ : Algebra (ToType (TopCat.Presheaf.stalk (presFree R₂ (underlyingPresheaf J B_tot)).obj x)) (ToType (TopCat.Presheaf.stalk B_tot.obj x)) :=
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P_can.hom).hom.toAlgebra
  let _ := algebraStalk (presCoeff R₂ (underlyingPresheaf J B_tot)).hom x
  e_td.symm ((1 : _ ⧸ stalkKernelIdeal P_can.hom x) ⊗ₜ KaehlerDifferential.D _ _ (e_free.symm (MvPolynomial.X (toUndAbs B_tot x b))))

set_option backward.isDefEq.respectTransparency false in
lemma tdX₂_germ_stalk_top {X : TopCat.{u}} (R₂ B_tot : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (a₂ : R₂ ⟶ B_tot)
    (x : X) (U : Opens X) (hx : x ∈ U) (s : B_tot.obj.obj (op U)) :
    let J := Opens.grothendieckTopology X; let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
    (modGerm (presSeq R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)).X₂ U x hx).hom
        (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)) =
      tdX₂StalkTop R₂ B_tot a₂ x ((TopCat.Presheaf.germ B_tot.obj U x hx).hom s) := by
  intro J P_can; let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds x)) := Classical.decEq _; dsimp only [tdX₂StalkTop]
  let e_free := freeAlgebraSheafStalkRingEquiv R₂ (underlyingPresheaf J B_tot) x
  let e_td := tensorDifferentialsSheafStalkLinearEquiv R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can x
  let _ : Algebra (ToType (TopCat.Presheaf.stalk (presFree R₂ (underlyingPresheaf J B_tot)).obj x)) (ToType (TopCat.Presheaf.stalk B_tot.obj x)) :=
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P_can.hom).hom.toAlgebra
  let _ := algebraStalk (presCoeff R₂ (underlyingPresheaf J B_tot)).hom x
  apply e_td.injective
  have h1 := tensorDifferentialsSheafStalkLinearEquiv_germ_tensorDifferential R₂
    (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can x U hx
    ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)
  have h2 : (1 : _ ⧸ stalkKernelIdeal P_can.hom x) ⊗ₜ[ToType (TopCat.Presheaf.stalk (presFree R₂ (underlyingPresheaf J B_tot)).obj x)]
      KaehlerDifferential.D (ToType (TopCat.Presheaf.stalk R₂.obj x))
        (ToType (TopCat.Presheaf.stalk (presFree R₂ (underlyingPresheaf J B_tot)).obj x))
        ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U x hx).hom
          ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)) =
      e_td (e_td.symm ((1 : _ ⧸ stalkKernelIdeal P_can.hom x) ⊗ₜ
        KaehlerDifferential.D _ _ (e_free.symm (MvPolynomial.X (toUndAbs B_tot x ((TopCat.Presheaf.germ B_tot.obj U x hx).hom s)))))) := by
    rw [e_td.apply_symm_apply]; congr 1; congr 1
    rw [toUndAbs_germ]
    exact ((congrArg e_free.symm (freeAlgebraSheafStalkRingEquiv_variable R₂ (underlyingPresheaf J B_tot) x U hx s).symm).trans
      (e_free.symm_apply_apply _)).symm
  exact h1.trans h2

set_option backward.isDefEq.respectTransparency false in
lemma freeAlgebraStalkBackHom_var_top {X : TopCat.{u}} (R₂ B_tot : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (a₂ : R₂ ⟶ B_tot) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (Opens.grothendieckTopology X) B_tot)
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (presMap R₂ B_tot a₂ E α).hom]
    (x : X) (U : Opens X) (hx : x ∈ U) (s : B_tot.obj.obj (op U)) :
    let J := Opens.grothendieckTopology X
    freeAlgebraStalkBackHom R₂ B_tot a₂ E α x
        ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U x hx).hom
          ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)) =
      presentationStalkSection R₂ B_tot a₂ E α x (toUndAbs B_tot x ((TopCat.Presheaf.germ B_tot.obj U x hx).hom s)) := by
  refine (congrArg (MvPolynomial.eval₂Hom _ (presentationStalkSection R₂ B_tot a₂ E α x))
    (freeAlgebraSheafStalkRingEquiv_variable R₂ (underlyingPresheaf (Opens.grothendieckTopology X) B_tot) x U hx s)).trans ?_
  rw [MvPolynomial.eval₂Hom_X', toUndAbs_germ]

set_option backward.isDefEq.respectTransparency false in
lemma freeAlgebraStalkBackHom_coeff_top {X : TopCat.{u}} (R₂ B_tot : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (a₂ : R₂ ⟶ B_tot) (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (Opens.grothendieckTopology X) B_tot)
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (presMap R₂ B_tot a₂ E α).hom]
    (B' : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (lift : presFree R₂ E ⟶ B') (base : R₂ ⟶ B')
    (hcomp : (freeAlgebraSheafCoefficientMap (Opens.grothendieckTopology X) R₂ E).hom ≫ lift.hom = base.hom)
    (x : X) (U : Opens X) (hx : x ∈ U) (c_sec : R₂.obj.obj (op U)) :
    let J := Opens.grothendieckTopology X
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map lift.hom).hom
        (freeAlgebraStalkBackHom R₂ B_tot a₂ E α x
          ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U x hx).hom
            ((presCoeff R₂ (underlyingPresheaf J B_tot)).hom.app (op U) c_sec))) =
      (TopCat.Presheaf.germ B'.obj U x hx).hom ((base.hom.app (op U)).hom c_sec) := by
  dsimp only [presFree, presCoeff, siteTop]
  rw [← stalkFunctor_map_germ_apply, freeAlgebraStalkBackHom_coefficientMap, ← RingHom.comp_apply,
    ← CommRingCat.hom_comp, ← CategoryTheory.Functor.map_comp, hcomp, stalkFunctor_map_germ_apply]

set_option backward.isDefEq.respectTransparency false in
lemma conormal_germ_top {X : TopCat.{u}} (R₂ B_tot : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (a₂ : R₂ ⟶ B_tot) (x : X) [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]
    (U : Opens X) (hx : x ∈ U)
    (s_P : kernelIdeal (presMap R₂ B_tot a₂ (underlyingPresheaf (Opens.grothendieckTopology X) B_tot) (𝟙 _)).hom (op U)) :
    let J := Opens.grothendieckTopology X; let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
    let q_B := (TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U x hx).hom s_P.1
    (modGerm (presSeq R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)).X₁ U x hx).hom
        (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P) =
      (conormalSheafStalkLinearEquiv (presFree R₂ (underlyingPresheaf J B_tot)) B_tot P_can x).symm
        ((stalkKernelIdeal P_can.hom x).toCotangent ⟨q_B, by
          change ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P_can.hom).hom q_B = 0
          rw [stalkFunctor_map_germ_apply, s_P.2, map_zero]⟩) := by
  intro J P_can q_B
  let e_c := conormalSheafStalkLinearEquiv (presFree R₂ (underlyingPresheaf J B_tot)) B_tot P_can x
  apply e_c.injective
  exact (conormalSheafStalkLinearEquiv_germ_conormalClass (presFree R₂ (underlyingPresheaf J B_tot)) B_tot P_can x R₂ (presCoeff R₂ (underlyingPresheaf J B_tot)) U hx s_P).trans
    (e_c.apply_symm_apply _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Abstract canonical stalk differential class attached to a stalk element `b`. -/
abbrev tdX₂StalkAbs {X : Scheme.{u}} {Y S : RingedSpace.{u, u}} (h : X.toRingedSpace ⟶ Y) (t : Y ⟶ S)
    (x : X.toRingedSpace.carrier) (b : ToType (TopCat.Presheaf.stalk X.toRingedSpace.sheaf.obj x)) :
    (stalkF X.toRingedSpace.sheaf x).obj
      (presSeq (inverseImageBaseRing (h ≫ t)) X.toRingedSpace.sheaf (structureRingMap (h ≫ t)) (underlyingPresheaf (siteTop X.toRingedSpace.carrier) X.toRingedSpace.sheaf) (𝟙 _)).X₂ :=
  tdX₂StalkTop (inverseImageBaseRing (h ≫ t)) X.toRingedSpace.sheaf (structureRingMap (h ≫ t)) x b

set_option backward.isDefEq.respectTransparency false in
lemma tdX₂_germ_stalk_abs {X : Scheme.{u}} {Y S : RingedSpace.{u, u}} (h : X.toRingedSpace ⟶ Y) (t : Y ⟶ S)
    (x : X.toRingedSpace.carrier) (U : Opens X.toRingedSpace.carrier) (hx : x ∈ U) (s : X.toRingedSpace.sheaf.obj.obj (op U)) :
    let J := siteTop X.toRingedSpace.carrier; let B_tot := X.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (h ≫ t); let a₂ := structureRingMap (h ≫ t); let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
    (modGerm (presSeq R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)).X₂ U x hx).hom
        (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)) =
      tdX₂StalkAbs h t x ((TopCat.Presheaf.germ B_tot.obj U x hx).hom s) :=
  tdX₂_germ_stalk_top (inverseImageBaseRing (h ≫ t)) X.toRingedSpace.sheaf (structureRingMap (h ≫ t)) x U hx s

section
variable {K : Type u} [Field K] {C D : SmoothCurve K} {π : CurveCover K C D}
  {A' A : Type u} [CommRing A'] [CommRing A] [Algebra K A'] [Algebra K A] [IsLocalRing A'] [IsLocalRing A] [IsArtinianRing A'] [IsArtinianRing A]
  {E : SmallExtension K A' A} {𝒟 : DeformationOver π E.aug}

set_option backward.isDefEq.respectTransparency false in
/-- Pullback stalk homomorphism on `L.toSolution.thickenedSheaf` along a test morphism `σ`. -/
def solStalkPhiAbs (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R : Type u} [CommRing R] [IsLocalRing R] (σ : Spec (.of R) ⟶ L.𝒟'.C_A.toScheme)
    (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) = x) : ToType (TopCat.Presheaf.stalk L.toSolution.thickenedSheaf.obj x) →+* R :=
  CommRingCat.Hom.hom <| TopCat.Presheaf.stalkSpecializes L.toSolution.thickenedSheaf.obj (hpt ▸ specializes_rfl) ≫
    L.toSolution.X'.presheaf.stalkPushforward CommRingCat.{u} L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) ≫ Scheme.stalkClosedPointTo σ

set_option backward.isDefEq.respectTransparency false in
lemma solStalkPhiAbs_germ (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R : Type u} [CommRing R] [IsLocalRing R] (σ : Spec (.of R) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) = x)
    (U : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier) (hx : x ∈ U) (s : L.toSolution.thickenedSheaf.obj.obj (op U)) :
    solStalkPhiAbs L x σ hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U x hx).hom s) =
      (Scheme.stalkClosedPointTo σ).hom ((L.𝒟'.C_A.toScheme.presheaf.germ ((Opens.map L.toSolution.baseIso.inv).obj U) (σ.base (IsLocalRing.closedPoint R)) (by change _ ∈ U; rw [hpt]; exact hx)).hom s) := by
  dsimp only [solStalkPhiAbs, CommRingCat.hom_comp, RingHom.comp_apply]
  change (Scheme.stalkClosedPointTo σ).hom ((L.toSolution.X'.presheaf.stalkPushforward _ _ _).hom ((TopCat.Presheaf.stalkSpecializes L.toSolution.thickenedSheaf.obj _).hom ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U x hx).hom s))) = _
  have hsp : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) ⤳ x := hpt ▸ specializes_rfl
  have hpf := congrArg (·.hom s) (stalkPushforward_germ CommRingCat.{u} L.toSolution.baseIso.inv L.toSolution.X'.presheaf U (σ.base (IsLocalRing.closedPoint R)) (hsp.mem_open U.isOpen hx))
  dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hpf; rw [germ_stalkSpecializes_apply]; exact congrArg (Scheme.stalkClosedPointTo σ).hom hpf

set_option backward.isDefEq.respectTransparency false in
lemma aug_solStalkPhiAbs (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R' R : Type u} [CommRing R'] [CommRing R] [IsLocalRing R'] [IsLocalRing R] (φ : R' →+* R) [IsLocalHom φ]
    {X_red : Scheme.{u}} (i_red : X_red ⟶ 𝒟.C_A.toScheme) (σ_red : Spec (.of R) ⟶ X_red) (h_pt_red : (σ_red ≫ i_red).base (IsLocalRing.closedPoint R) = x)
    (σ : Spec (.of R') ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R')) = x)
    (haug : Spec.map (CommRingCat.ofHom φ) ≫ σ = σ_red ≫ i_red ≫ L.i) (y : ToType (TopCat.Presheaf.stalk L.toSolution.thickenedSheaf.obj x)) :
    φ (solStalkPhiAbs L x σ hpt y) =
      (Scheme.stalkClosedPointTo σ_red).hom ((i_red.stalkMap (σ_red.base (IsLocalRing.closedPoint R))).hom
        ((𝒟.C_A.toScheme.presheaf.stalkCongr (.of_eq h_pt_red.symm)).hom (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map L.toSolution.thickenedSheafReduction.hom).hom y))) := by
  let _ : IsLocalHom (CommRingCat.ofHom φ).hom := ‹IsLocalHom φ›; obtain ⟨U, hxU, s, rfl⟩ := exists_germ_eq L.toSolution.thickenedSheaf.obj y
  let Q := L.toSolution; let U' : Opens L.𝒟'.C_A.toScheme.toRingedSpace.carrier := (Opens.map Q.baseIso.inv).obj U
  have hxU' : σ.base (IsLocalRing.closedPoint R') ∈ U' := by change Q.baseIso.inv _ ∈ U; rw [hpt]; exact hxU
  have haug_pt : (Spec.map (CommRingCat.ofHom φ) ≫ σ).base (IsLocalRing.closedPoint R) ∈ U' := by change σ.base ((Spec.map (CommRingCat.ofHom φ)) (IsLocalRing.closedPoint R)) ∈ U'; rw [AlgebraicGeometry.Spec_closedPoint]; exact hxU'
  let σ_triv : Spec (.of R) ⟶ 𝒟.C_A.toScheme := σ_red ≫ i_red
  have h_L_pt : (σ_triv ≫ L.i).base (IsLocalRing.closedPoint R) ∈ U' := by
    change (σ_red ≫ i_red ≫ L.i).base (IsLocalRing.closedPoint R) ∈ U'
    rw [← haug]; exact haug_pt
  have hstep1 : φ (solStalkPhiAbs L x σ hpt ((TopCat.Presheaf.germ Q.thickenedSheaf.obj U x hxU).hom s)) =
      (Scheme.stalkClosedPointTo (σ_triv ≫ L.i)).hom ((L.𝒟'.C_A.toScheme.presheaf.germ U' _ h_L_pt).hom s) := by
    rw [solStalkPhiAbs_germ L x σ hpt U hxU s, ← stalkClosedPointTo_specMap_comp φ σ U' haug_pt hxU' s, stalkClosedPointTo_congr haug, stalkCongr_hom, germ_stalkSpecializes_apply]; rfl
  have hstep2 : (Scheme.stalkClosedPointTo (σ_triv ≫ L.i)).hom ((L.𝒟'.C_A.toScheme.presheaf.germ U' _ h_L_pt).hom s) =
      (Scheme.stalkClosedPointTo σ_triv).hom ((𝒟.C_A.toScheme.presheaf.germ (L.i ⁻¹ᵁ U') _ (by change L.i.base _ ∈ U'; exact h_L_pt)).hom ((L.i.app U').hom s)) :=
    (germ_stalkClosedPointTo_comp_congr σ_triv L.i rfl U' _ h_L_pt s).symm
  have hstep3 : (Scheme.stalkClosedPointTo σ_triv).hom ((𝒟.C_A.toScheme.presheaf.germ (L.i ⁻¹ᵁ U') _ (by change L.i.base _ ∈ U'; exact h_L_pt)).hom ((L.i.app U').hom s)) =
      (Scheme.stalkClosedPointTo σ_red).hom ((X_red.presheaf.germ (i_red ⁻¹ᵁ (L.i ⁻¹ᵁ U')) _ (by change σ_triv.base (IsLocalRing.closedPoint R) ∈ L.i ⁻¹ᵁ U'; rw [h_pt_red]; exact Q.opens_roundTrip U ▸ hxU)).hom ((i_red.app (L.i ⁻¹ᵁ U')).hom ((L.i.app U').hom s))) :=
    (germ_stalkClosedPointTo_comp_congr σ_red i_red rfl (L.i ⁻¹ᵁ U') _ _ ((L.i.app U').hom s)).symm
  have hround : (TopCat.Presheaf.germ 𝒟.C_A.toScheme.sheaf.obj U x hxU).hom ((𝒟.C_A.toScheme.presheaf.map (Q.roundTripHom (op U))).hom ((Q.i.hom.c.app (op U')).hom s)) =
      (𝒟.C_A.toScheme.presheaf.germ (L.i ⁻¹ᵁ U') x (Q.opens_roundTrip U ▸ hxU)).hom ((L.i.app U').hom s) := by
    rw [show Q.roundTripHom (op U) = (homOfLE (Q.opens_roundTrip U).ge).op from Subsingleton.elim _ _]
    exact TopCat.Presheaf.germ_res_apply 𝒟.C_A.toScheme.presheaf (homOfLE (Q.opens_roundTrip U).ge) x (Q.opens_roundTrip U ▸ hxU) ((Q.i.hom.c.app (op U')).hom s)
  have hred_app : (L.toSolution.thickenedSheafReduction.hom.app (op U)).hom s =
      (𝒟.C_A.toScheme.presheaf.map (Q.roundTripHom (op U))).hom ((Q.i.hom.c.app (op U')).hom s) := Q.thickenedReduction_app (op U) s
  have hpt_i : i_red.base (σ_red.base (IsLocalRing.closedPoint R)) ∈ L.i ⁻¹ᵁ U' := by
    change σ_triv.base (IsLocalRing.closedPoint R) ∈ L.i ⁻¹ᵁ U'; rw [h_pt_red]; exact Q.opens_roundTrip U ▸ hxU
  have h4 : (X_red.presheaf.germ (i_red ⁻¹ᵁ (L.i ⁻¹ᵁ U')) (σ_red.base (IsLocalRing.closedPoint R)) hpt_i).hom ((i_red.app (L.i ⁻¹ᵁ U')).hom ((L.i.app U').hom s)) =
      (i_red.stalkMap (σ_red.base (IsLocalRing.closedPoint R))).hom ((𝒟.C_A.toScheme.presheaf.germ (L.i ⁻¹ᵁ U') (i_red.base (σ_red.base (IsLocalRing.closedPoint R))) hpt_i).hom ((L.i.app U').hom s)) :=
    (Scheme.Hom.germ_stalkMap_apply i_red (L.i ⁻¹ᵁ U') (σ_red.base (IsLocalRing.closedPoint R)) hpt_i ((L.i.app U').hom s)).symm
  have h5 : (𝒟.C_A.toScheme.presheaf.stalkCongr (.of_eq h_pt_red.symm)).hom (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map L.toSolution.thickenedSheafReduction.hom).hom ((TopCat.Presheaf.germ Q.thickenedSheaf.obj U x hxU).hom s)) =
      (𝒟.C_A.toScheme.presheaf.germ (L.i ⁻¹ᵁ U') (i_red.base (σ_red.base (IsLocalRing.closedPoint R))) hpt_i).hom ((L.i.app U').hom s) := by
    rw [stalkFunctor_map_germ_apply, hred_app, hround, stalkCongr_hom, germ_stalkSpecializes_apply]; rfl
  exact hstep1.trans (hstep2.trans (hstep3.trans (congrArg (Scheme.stalkClosedPointTo σ_red).hom (h4.trans (congrArg (i_red.stalkMap (σ_red.base (IsLocalRing.closedPoint R))).hom h5.symm)))))

set_option backward.isDefEq.respectTransparency false in
lemma solStalkPhiAbs_deformedBase (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R : Type u} [CommRing R] [IsLocalRing R] (σ : Spec (.of R) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) = x)
    (V₁ : (constCurve D A').toScheme.Opens) (s₁ : Γ((constCurve D A').toScheme, V₁)) (hV₁ : (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D)).hom.base x ∈ V₁) :
    let g := toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D); let U₁ : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier := (Opens.map g.hom.base).obj V₁
    solStalkPhiAbs L x σ hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U₁ x hV₁).hom ((L.toSolution.deformedBasePresheafMap.app (op V₁)).hom s₁)) =
      (Scheme.stalkClosedPointTo (σ ≫ L.𝒟'.cover.toHom)).hom ((constCurve D A').toScheme.presheaf.germ V₁ _ (by change L.toSolution.f'.hom.base (σ.base _) ∈ V₁; rw [← L.toSolution.baseIso_inv_comp_base, ConcreteCategory.comp_apply, hpt]; exact hV₁) s₁) := by
  intro g U₁; let Q := L.toSolution; rw [solStalkPhiAbs_germ L x σ hpt U₁ hV₁ ((Q.deformedBasePresheafMap.app (op V₁)).hom s₁), Q.deformedBasePresheafMap_app (op V₁) s₁]
  have hσU₁ : σ.base (IsLocalRing.closedPoint R) ∈ (Opens.map Q.baseIso.inv).obj U₁ := by change Q.baseIso.inv _ ∈ U₁; rw [hpt]; exact hV₁
  have hσV₁ : σ.base (IsLocalRing.closedPoint R) ∈ L.𝒟'.cover.toHom ⁻¹ᵁ V₁ := by change L.toSolution.f'.hom.base (σ.base _) ∈ V₁; rw [← L.toSolution.baseIso_inv_comp_base, ConcreteCategory.comp_apply, hpt]; exact hV₁
  have hres : (L.𝒟'.C_A.toScheme.presheaf.germ ((Opens.map Q.baseIso.inv).obj U₁) (σ.base (IsLocalRing.closedPoint R)) hσU₁).hom ((Q.X'.presheaf.map (eqToHom (congrArg op (Q.opens_map_f' V₁)))).hom ((Q.f'.hom.c.app (op V₁)).hom s₁)) =
      (L.𝒟'.C_A.toScheme.presheaf.germ (L.𝒟'.cover.toHom ⁻¹ᵁ V₁) (σ.base (IsLocalRing.closedPoint R)) hσV₁).hom ((L.𝒟'.cover.toHom.app V₁).hom s₁) := by
    rw [show eqToHom (congrArg op (Q.opens_map_f' V₁)) = (homOfLE (Q.opens_map_f' V₁).ge).op from Subsingleton.elim _ _]
    exact TopCat.Presheaf.germ_res_apply Q.X'.presheaf (homOfLE (Q.opens_map_f' V₁).ge) (σ.base (IsLocalRing.closedPoint R)) hσU₁ ((Q.f'.hom.c.app (op V₁)).hom s₁)
  rw [hres]; exact germ_stalkClosedPointTo_comp_congr σ L.𝒟'.cover.toHom rfl V₁ _ _ s₁

set_option backward.isDefEq.respectTransparency false in
lemma solStalkPhiAbs_base (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R : Type u} [CommRing R] [IsLocalRing R] (σ : Spec (.of R) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) = x)
    (V₁ : (constCurve D A').toScheme.Opens) (s₁ : Γ((constCurve D A').toScheme, V₁)) (hV₁ : (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D)).hom.base x ∈ V₁) :
    let g := toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D); let U₁ : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier := (Opens.map g.hom.base).obj V₁
    let u₁ := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).unit.app (constCurve D A').toScheme.sheaf |>.hom.app (op V₁)).hom s₁
    solStalkPhiAbs L x σ hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U₁ x hV₁).hom ((L.toSolution.toAlgebraExtension.base.hom.app (op U₁)).hom u₁)) =
      (Scheme.stalkClosedPointTo (σ ≫ L.𝒟'.cover.toHom)).hom ((constCurve D A').toScheme.presheaf.germ V₁ _ (by change L.toSolution.f'.hom.base (σ.base _) ∈ V₁; rw [← L.toSolution.baseIso_inv_comp_base, ConcreteCategory.comp_apply, hpt]; exact hV₁) s₁) := by
  intro g U₁ u₁; let Q := L.toSolution
  have hadj : (Q.toAlgebraExtension.base.hom.app (op U₁)).hom u₁ = (Q.deformedBasePresheafMap.app (op V₁)).hom s₁ := by
    change ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).homEquiv _ _ Q.thickenedSheafBase |>.hom.app (op V₁)).hom s₁ = _; rw [Q.adjoint_thickenedSheafBase]; rfl
  dsimp only [Q]; rw [hadj]; exact solStalkPhiAbs_deformedBase L x σ hpt V₁ s₁ hV₁

set_option backward.isDefEq.respectTransparency false in
lemma psCoeffT₁_ker_abs (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier) (U : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier) (hx : x ∈ U)
    (s_k : kernelIdeal L.toSolution.thickenedSheafReduction.hom (op U)) (s_t1 : (constCurve D A').toScheme.sheaf.obj.obj (op ⊤))
    (ht1_zero : ((toSh (baseThickening E D)).hom.c.app (op ⊤)).hom s_t1 = 0) (e_unit : pulledIdeal E 𝒟 ≅ SheafOfModules.unit 𝒟.C_A.toScheme.ringCatSheaf)
    (ht1_unit : (e_unit.hom.val.app (op ((Opens.map (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D)).hom.base).obj ⊤))).hom
      (prescribedIdealSection (f := toSh 𝒟.cover.toHom) (t := toSh (baseThickening E D)) (𝟙 _) (op ⊤) s_t1 ht1_zero) =
      (1 : 𝒟.C_A.toScheme.toRingedSpace.sheaf.obj.obj (op ((Opens.map (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D)).hom.base).obj ⊤)))) :
    let Q := L.toSolution; let B_tot := 𝒟.C_A.toScheme.toRingedSpace.sheaf; let g := toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D); let U₀ : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier := (Opens.map g.hom.base).obj ⊤
    let r_sec : B_tot.obj.obj (op U) := (e_unit.hom.val.app (op U)).hom (Q.thickenedIdeal.app (op U) s_k)
    let M_id : ModuleCat.{u} (stalkR B_tot x) := (stalkF B_tot x).obj (pulledIdeal E 𝒟)
    ∃ (V : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier) (hxV : x ∈ V) (r_V : Q.thickenedSheaf.obj.obj (op V)),
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map Q.thickenedSheafReduction.hom).hom ((TopCat.Presheaf.germ Q.thickenedSheaf.obj V x hxV).hom r_V) = (TopCat.Presheaf.germ B_tot.obj U x hx).hom r_sec ∧
      (TopCat.Presheaf.germ Q.thickenedSheaf.obj U x hx).hom s_k.1 = (TopCat.Presheaf.germ Q.thickenedSheaf.obj V x hxV).hom r_V * (TopCat.Presheaf.germ Q.thickenedSheaf.obj U₀ x (Set.mem_univ _)).hom ((Q.deformedBasePresheafMap.app (op ⊤)).hom s_t1) ∧
      ((modGerm (pulledIdeal E 𝒟) U x hx).hom (Q.thickenedIdeal.app (op U) s_k) : M_id) =
        ((ringStalkRingEquiv 𝒟.C_A.toScheme x).symm ((TopCat.Presheaf.germ B_tot.obj U x hx).hom r_sec) •
          (modGerm (pulledIdeal E 𝒟) U₀ x (Set.mem_univ _)).hom (prescribedIdealSection (f := toSh 𝒟.cover.toHom) (t := toSh (baseThickening E D)) (𝟙 _) (op ⊤) s_t1 ht1_zero) : M_id) := by
  intro Q B_tot g U₀ r_sec M_id; have hxU₀ : x ∈ U₀ := Set.mem_univ _; have hUU₀ : U ≤ U₀ := fun _ _ => Set.mem_univ _
  have ht1_sec : (Q.deformedBasePresheafMap.app (op ⊤)).hom s_t1 ∈ kernelIdeal Q.thickenedSheafReduction.hom (op U₀) := by
    have h := congrArg (fun φ => (φ.app (op ⊤)).hom s_t1) Q.deformedBasePresheafMap_comp_reduction
    change (Q.thickenedSheafReduction.hom.app (op U₀)).hom ((Q.deformedBasePresheafMap.app (op ⊤)).hom s_t1) = (g.hom.c.app (op ⊤)).hom s_t1 at h
    change (Q.thickenedSheafReduction.hom.app (op U₀)).hom ((Q.deformedBasePresheafMap.app (op ⊤)).hom s_t1) = 0
    rw [h]; exact (congrArg ((toSh 𝒟.cover.toHom).hom.c.app (op ⊤)).hom ht1_zero).trans (map_zero _)
  let _ : Presheaf.IsLocallySurjective (siteTop 𝒟.C_A.toScheme.toRingedSpace.carrier) Q.thickenedSheafReduction.hom := Q.isLocallySurjective_thickenedReduction
  obtain ⟨r_st, hr_st⟩ := stalkMap_surjective Q.thickenedSheafReduction.hom x ((TopCat.Presheaf.germ B_tot.obj U x hx).hom r_sec)
  obtain ⟨U₁, hx₁, r₁, rfl⟩ := exists_germ_eq Q.thickenedSheaf.obj r_st; rw [stalkFunctor_map_germ_apply] at hr_st
  obtain ⟨V, hxV, i₁, i₂, hi⟩ := germ_eq B_tot.obj x hx₁ hx _ r_sec hr_st
  have hVU : V ≤ U := i₂.le; have hVU₁ : V ≤ U₁ := i₁.le; have hVU₀ : V ≤ U₀ := fun _ _ => Set.mem_univ _
  let r_V := (Q.thickenedSheaf.obj.map (homOfLE hVU₁).op).hom r₁
  have hr_V_red : (Q.thickenedSheafReduction.hom.app (op V)).hom r_V = (B_tot.obj.map (homOfLE hVU).op).hom r_sec := by
    dsimp only [r_V]; rw [Subsingleton.elim (homOfLE hVU₁) i₁, Subsingleton.elim (homOfLE hVU) i₂]
    exact (NatTrans.naturality_apply Q.thickenedSheafReduction.hom i₁.op r₁).trans hi
  have hr_V_germ : ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map Q.thickenedSheafReduction.hom).hom ((TopCat.Presheaf.germ Q.thickenedSheaf.obj V x hxV).hom r_V) =
      (TopCat.Presheaf.germ B_tot.obj U x hx).hom r_sec := by rw [stalkFunctor_map_germ_apply, hr_V_red, germ_res_apply]
  let t1_V : kernelIdeal Q.thickenedSheafReduction.hom (op V) := ⟨(Q.thickenedSheaf.obj.map (homOfLE hVU₀).op).hom ((Q.deformedBasePresheafMap.app (op ⊤)).hom s_t1),
    by change (Q.thickenedSheafReduction.hom.app (op V)).hom _ = 0; rw [NatTrans.naturality_apply Q.thickenedSheafReduction.hom (homOfLE hVU₀).op, ht1_sec, map_zero]⟩
  let s_k_V : kernelIdeal Q.thickenedSheafReduction.hom (op V) := ⟨(Q.thickenedSheaf.obj.map (homOfLE hVU).op).hom s_k.1,
    by change (Q.thickenedSheafReduction.hom.app (op V)).hom _ = 0; rw [NatTrans.naturality_apply Q.thickenedSheafReduction.hom (homOfLE hVU).op, s_k.2, map_zero]⟩
  have he_inj : ∀ (W : (Opens 𝒟.C_A.toScheme.toRingedSpace.carrier)ᵒᵖ) {a b : (pulledIdeal E 𝒟).val.obj W},
      e_unit.hom.val.app W a = e_unit.hom.val.app W b → a = b := fun W {a b} hab => by
    have h1 := congrArg (e_unit.inv.val.app W) hab
    have hl : e_unit.inv.val.app W (e_unit.hom.val.app W a) = a := congrArg (fun f : pulledIdeal E 𝒟 ⟶ pulledIdeal E 𝒟 => f.val.app W a) e_unit.hom_inv_id
    have hr : e_unit.inv.val.app W (e_unit.hom.val.app W b) = b := congrArg (fun f : pulledIdeal E 𝒟 ⟶ pulledIdeal E 𝒟 => f.val.app W b) e_unit.hom_inv_id
    exact hl.symm.trans (h1.trans hr)
  have ht1_unit' : e_unit.hom.val.app (op U₀) (prescribedIdealSection (f := toSh 𝒟.cover.toHom) (t := toSh (baseThickening E D)) (𝟙 _) (op ⊤) s_t1 ht1_zero) = (1 : B_tot.obj.obj (op U₀)) := ht1_unit
  have hid_t1 : Q.thickenedIdeal.app (op V) ⟨r_V * t1_V.1, by change (Q.thickenedSheafReduction.hom.app (op V)).hom (r_V * t1_V.1) = 0; rw [map_mul, t1_V.2, mul_zero]⟩ = Q.thickenedIdeal.app (op V) s_k_V := by
    apply he_inj (op V)
    have hsm := Q.toAlgebraExtension.ideal.app_smul (op V) r_V t1_V
    change Q.thickenedIdeal.app (op V) ⟨r_V * t1_V.1, _⟩ = (Q.thickenedSheafReduction.hom.app (op V)).hom r_V • Q.thickenedIdeal.app (op V) t1_V at hsm
    have hqt1 : Q.thickenedIdeal.app (op U₀) ⟨(Q.deformedBasePresheafMap.app (op ⊤)).hom s_t1, ht1_sec⟩ =
        prescribedIdealSection (f := toSh 𝒟.cover.toHom) (t := toSh (baseThickening E D)) (𝟙 _) (op ⊤) s_t1 ht1_zero :=
      Q.thickenedIdeal_deformedBasePresheafMap (op ⊤) s_t1 ht1_zero ht1_sec
    have ht1_map : Q.thickenedIdeal.app (op V) t1_V = (pulledIdeal E 𝒟).val.map (homOfLE hVU₀).op (Q.thickenedIdeal.app (op U₀) ⟨_, ht1_sec⟩) :=
      Q.toAlgebraExtension.ideal.app_map (homOfLE hVU₀).op ⟨_, ht1_sec⟩
    have hnat1 : (e_unit.hom.val.app (op V)).hom ((pulledIdeal E 𝒟).val.map (homOfLE hVU₀).op (prescribedIdealSection (f := toSh 𝒟.cover.toHom) (t := toSh (baseThickening E D)) (𝟙 _) (op ⊤) s_t1 ht1_zero)) =
        (1 : B_tot.obj.obj (op V)) := by
      have hn := PresheafOfModules.naturality_apply e_unit.hom.val (homOfLE hVU₀).op
        (prescribedIdealSection (f := toSh 𝒟.cover.toHom) (t := toSh (baseThickening E D)) (𝟙 _) (op ⊤) s_t1 ht1_zero)
      rw [ht1_unit'] at hn
      exact hn.trans (PresheafOfModules.unit_map_one (R := 𝒟.C_A.toScheme.ringCatSheaf.obj) (homOfLE hVU₀).op)
    have hL : (e_unit.hom.val.app (op V)).hom (Q.thickenedIdeal.app (op V) ⟨r_V * t1_V.1, by change (Q.thickenedSheafReduction.hom.app (op V)).hom (r_V * t1_V.1) = 0; rw [map_mul, t1_V.2, mul_zero]⟩) =
        (B_tot.obj.map (homOfLE hVU).op).hom r_sec := by
      rw [hsm, hr_V_red, (e_unit.hom.val.app (op V)).hom.map_smul, ht1_map, hqt1, hnat1, smul_eq_mul, mul_one]
    have hsk_map : Q.thickenedIdeal.app (op V) s_k_V = (pulledIdeal E 𝒟).val.map (homOfLE hVU).op (Q.thickenedIdeal.app (op U) s_k) :=
      Q.toAlgebraExtension.ideal.app_map (homOfLE hVU).op s_k
    have hR : (e_unit.hom.val.app (op V)).hom (Q.thickenedIdeal.app (op V) s_k_V) = (B_tot.obj.map (homOfLE hVU).op).hom r_sec := by
      rw [hsk_map]; exact (PresheafOfModules.naturality_apply e_unit.hom.val (homOfLE hVU).op _).trans (by dsimp only [r_sec]; rfl)
    exact hL.trans hR.symm
  have hmul_V : r_V * t1_V.1 = s_k_V.1 := Subtype.ext_iff.mp ((Q.thickenedIdeal_bijective (op V)).1 hid_t1)
  have hgerm_s : (TopCat.Presheaf.germ Q.thickenedSheaf.obj U x hx).hom s_k.1 = (TopCat.Presheaf.germ Q.thickenedSheaf.obj V x hxV).hom r_V * (TopCat.Presheaf.germ Q.thickenedSheaf.obj U₀ x hxU₀).hom ((Q.deformedBasePresheafMap.app (op ⊤)).hom s_t1) := by
    dsimp only [t1_V, s_k_V] at hmul_V
    rw [← germ_res_apply Q.thickenedSheaf.obj (homOfLE hVU) x hxV s_k.1, ← hmul_V, map_mul, ← germ_res_apply Q.thickenedSheaf.obj (homOfLE hVU₀) x hxV _]
  have hg₁_eq : ((modGerm (pulledIdeal E 𝒟) U x hx).hom (Q.thickenedIdeal.app (op U) s_k) : M_id) =
      ((ringStalkRingEquiv 𝒟.C_A.toScheme x).symm ((TopCat.Presheaf.germ B_tot.obj U x hx).hom r_sec) •
        (modGerm (pulledIdeal E 𝒟) U₀ x hxU₀).hom (prescribedIdealSection (f := toSh 𝒟.cover.toHom) (t := toSh (baseThickening E D)) (𝟙 _) (op ⊤) s_t1 ht1_zero) : M_id) := by
    let sec₀ := prescribedIdealSection (f := toSh 𝒟.cover.toHom) (t := toSh (baseThickening E D)) (𝟙 _) (op ⊤) s_t1 ht1_zero
    have hsec_eq : Q.thickenedIdeal.app (op U) s_k = r_sec • (pulledIdeal E 𝒟).val.map (homOfLE hUU₀).op sec₀ := by
      apply he_inj (op U)
      have hmap_u : (e_unit.hom.val.app (op U)).hom (r_sec • (pulledIdeal E 𝒟).val.map (homOfLE hUU₀).op sec₀) = r_sec := by
        have hnat := PresheafOfModules.naturality_apply e_unit.hom.val (homOfLE hUU₀).op sec₀
        rw [ht1_unit'] at hnat
        have hn1 := hnat.trans (PresheafOfModules.unit_map_one (R := 𝒟.C_A.toScheme.ringCatSheaf.obj) (homOfLE hUU₀).op)
        exact ((e_unit.hom.val.app (op U)).hom.map_smul r_sec _).trans ((congrArg (r_sec • ·) hn1).trans ((smul_eq_mul r_sec 1).trans (mul_one r_sec)))
      exact hmap_u.symm
    have hg_sm := germ_hom_smul 𝒟.C_A.toScheme.ringCatSheaf x (pulledIdeal E 𝒟).val U hx r_sec (((pulledIdeal E 𝒟).val.map (homOfLE hUU₀).op) sec₀)
    have hres_sec : (modGerm (pulledIdeal E 𝒟) U x hx).hom (((pulledIdeal E 𝒟).val.map (homOfLE hUU₀).op) sec₀) =
        (modGerm (pulledIdeal E 𝒟) U₀ x hxU₀).hom sec₀ := by
      change (TopCat.Presheaf.germ (pulledIdeal E 𝒟).val.presheaf U x hx).hom (((pulledIdeal E 𝒟).val.presheaf.map (homOfLE hUU₀).op).hom sec₀) = _
      exact germ_res_apply (pulledIdeal E 𝒟).val.presheaf (homOfLE hUU₀) x hx sec₀
    have hr_eq : ((TopCat.Presheaf.germ 𝒟.C_A.toScheme.ringCatSheaf.obj U x hx).hom r_sec : stalkR B_tot x) =
        (ringStalkRingEquiv 𝒟.C_A.toScheme x).symm ((TopCat.Presheaf.germ B_tot.obj U x hx).hom r_sec) :=
      ringStalkRingEquiv_germ_abs x U hx r_sec
    rw [hsec_eq]
    exact hg_sm.trans (congrArg₂ (· • ·) hr_eq hres_sec)
  exact ⟨V, hxV, r_V, hr_V_germ, hgerm_s, hg₁_eq⟩

set_option backward.isDefEq.respectTransparency false in
/-- Abstract evaluation homomorphism from the canonical free-algebra stalk at `x`. -/
def freeLiftPhiAbs (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R : Type u} [CommRing R] [IsLocalRing R] (σ : Spec (.of R) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) = x) :
    ToType (TopCat.Presheaf.stalk (presFree (inverseImageBaseRing (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D)))
        (underlyingPresheaf (siteTop 𝒟.C_A.toScheme.toRingedSpace.carrier) 𝒟.C_A.toScheme.toRingedSpace.sheaf)).obj x) →+* R :=
  let J := siteTop 𝒟.C_A.toScheme.toRingedSpace.carrier; let B_tot := 𝒟.C_A.toScheme.toRingedSpace.sheaf; let g := toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D)
  let R₂ := inverseImageBaseRing g; let a₂ := structureRingMap g; let P := L.toSolution.toAlgebraExtension
  let _ : Presheaf.IsLocallySurjective J (presMap R₂ B_tot a₂ P.generators P.generatorsMap).hom := P.presentation_isLocallySurjective
  (solStalkPhiAbs L x σ hpt).comp (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P.lift.hom).hom.comp (freeAlgebraStalkBackHom R₂ B_tot a₂ P.generators P.generatorsMap x))

set_option backward.isDefEq.respectTransparency false in
/-- Abstract lifted formal value on `𝒪_{𝒟.C_A, x}` via `presentationStalkSection`. -/
def liftValAbs (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R : Type u} [CommRing R] [IsLocalRing R] (σ : Spec (.of R) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) = x)
    (b : ToType (TopCat.Presheaf.stalk 𝒟.C_A.toScheme.toRingedSpace.sheaf.obj x)) : R :=
  let B_tot := 𝒟.C_A.toScheme.toRingedSpace.sheaf; let g := toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D); let R₂ := inverseImageBaseRing g; let a₂ := structureRingMap g; let P := L.toSolution.toAlgebraExtension
  let _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology _) (Stacks.SheafOfModules.presentation (Opens.grothendieckTopology _) R₂ B_tot a₂ P.generators P.generatorsMap).hom := P.presentation_isLocallySurjective
  solStalkPhiAbs L x σ hpt (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P.lift.hom).hom (presentationStalkSection R₂ B_tot a₂ P.generators P.generatorsMap x (toUndAbs B_tot x b)))

set_option backward.isDefEq.respectTransparency false in
lemma freeLift_var_abs (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R : Type u} [CommRing R] [IsLocalRing R] (σ : Spec (.of R) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) = x)
    (U : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier) (hx : x ∈ U) (s : 𝒟.C_A.toScheme.toRingedSpace.sheaf.obj.obj (op U)) :
    let J := siteTop 𝒟.C_A.toScheme.toRingedSpace.carrier; let B_tot := 𝒟.C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))
    freeLiftPhiAbs L x σ hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U x hx).hom ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)) =
      liftValAbs L x σ hpt ((TopCat.Presheaf.germ B_tot.obj U x hx).hom s) := by
  intro J B_tot R₂; let P := L.toSolution.toAlgebraExtension
  let _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology _) (presMap R₂ B_tot (structureRingMap (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))) P.generators P.generatorsMap).hom := P.presentation_isLocallySurjective
  refine congrArg (solStalkPhiAbs L x σ hpt) (congrArg ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P.lift.hom).hom ?_)
  exact freeAlgebraStalkBackHom_var_top R₂ B_tot (structureRingMap (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))) P.generators P.generatorsMap x U hx s

set_option backward.isDefEq.respectTransparency false in
lemma freeLift_coeff_abs (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R : Type u} [CommRing R] [IsLocalRing R] (σ : Spec (.of R) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R)) = x)
    (U : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier) (hx : x ∈ U) (c_sec : (inverseImageBaseRing (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))).obj.obj (op U)) :
    let J := siteTop 𝒟.C_A.toScheme.toRingedSpace.carrier; let B_tot := 𝒟.C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))
    freeLiftPhiAbs L x σ hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U x hx).hom ((presCoeff R₂ (underlyingPresheaf J B_tot)).hom.app (op U) c_sec)) =
      solStalkPhiAbs L x σ hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U x hx).hom ((L.toSolution.toAlgebraExtension.base.hom.app (op U)).hom c_sec)) := by
  let B_tot := 𝒟.C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))
  let P := L.toSolution.toAlgebraExtension
  let _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology _) (presMap R₂ B_tot (structureRingMap (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))) P.generators P.generatorsMap).hom := P.presentation_isLocallySurjective
  refine congrArg (solStalkPhiAbs L x σ hpt) ?_
  exact freeAlgebraStalkBackHom_coeff_top R₂ B_tot (structureRingMap (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))) P.generators P.generatorsMap L.toSolution.thickenedSheaf P.lift P.base
    (congrArg (fun φ : R₂ ⟶ L.toSolution.thickenedSheaf => φ.hom)
      (freeAlgebraSheafCoefficientMap_comp_desc (Opens.grothendieckTopology _) R₂ L.toSolution.thickenedSheaf P.generators P.base (𝟙 _))) x U hx c_sec

set_option backward.isDefEq.respectTransparency false in
lemma aug_liftVal_abs (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier)
    {R' R : Type u} [CommRing R'] [CommRing R] [IsLocalRing R'] [IsLocalRing R] (φ : R' →+* R) [IsLocalHom φ]
    {X_red : Scheme.{u}} (i_red : X_red ⟶ 𝒟.C_A.toScheme) (σ_red : Spec (.of R) ⟶ X_red) (h_pt_red : (σ_red ≫ i_red).base (IsLocalRing.closedPoint R) = x)
    (σ : Spec (.of R') ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint R')) = x)
    (haug : Spec.map (CommRingCat.ofHom φ) ≫ σ = σ_red ≫ i_red ≫ L.i) (b : ToType (TopCat.Presheaf.stalk 𝒟.C_A.toScheme.toRingedSpace.sheaf.obj x)) :
    φ (liftValAbs L x σ hpt b) = (Scheme.stalkClosedPointTo σ_red).hom ((i_red.stalkMap (σ_red.base (IsLocalRing.closedPoint R))).hom ((𝒟.C_A.toScheme.presheaf.stalkCongr (.of_eq h_pt_red.symm)).hom b)) := by
  let B_tot := 𝒟.C_A.toScheme.toRingedSpace.sheaf; let g := toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D); let R₂ := inverseImageBaseRing g; let a₂ := structureRingMap g; let P := L.toSolution.toAlgebraExtension
  let _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology _) (Stacks.SheafOfModules.presentation (Opens.grothendieckTopology _) R₂ B_tot a₂ P.generators P.generatorsMap).hom := P.presentation_isLocallySurjective
  let ex := exists_germ_eq B_tot.obj b; dsimp only [liftValAbs]; rw [aug_solStalkPhiAbs L x φ i_red σ_red h_pt_red σ hpt haug]
  change (Scheme.stalkClosedPointTo σ_red).hom ((i_red.stalkMap _).hom ((𝒟.C_A.toScheme.presheaf.stalkCongr (.of_eq h_pt_red.symm)).hom
    ((CommRingCat.Hom.hom (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P.lift.hom) ≫ ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map L.toSolution.thickenedSheafReduction.hom))) _))) = _
  rw [← CategoryTheory.Functor.map_comp, show P.lift.hom ≫ L.toSolution.thickenedSheafReduction.hom = (P.lift ≫ P.reduction).hom from rfl, P.lift_comp_reduction]
  rw [presentationStalkSection_spec R₂ B_tot a₂ P.generators P.generatorsMap x]; dsimp only [toUndAbs]; rw [presentationStalkVariable_germ]
  exact congrArg (fun t => (Scheme.stalkClosedPointTo σ_red).hom ((i_red.stalkMap (σ_red.base (IsLocalRing.closedPoint R))).hom ((𝒟.C_A.toScheme.presheaf.stalkCongr (.of_eq h_pt_red.symm)).hom t))) ex.choose_spec.choose_spec.choose_spec

set_option backward.isDefEq.respectTransparency false in
lemma evalP_abs (L : LiftOfDeformation π E 𝒟) (x : 𝒟.C_A.toScheme.toRingedSpace.carrier) (U : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier) (hx : x ∈ U)
    (s_P : kernelIdeal (presMap (inverseImageBaseRing (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))) 𝒟.C_A.toScheme.toRingedSpace.sheaf
      (structureRingMap (toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D))) (underlyingPresheaf (siteTop 𝒟.C_A.toScheme.toRingedSpace.carrier) 𝒟.C_A.toScheme.toRingedSpace.sheaf) (𝟙 _)).hom (op U)) :
    let J := siteTop 𝒟.C_A.toScheme.toRingedSpace.carrier; let B_tot := 𝒟.C_A.toScheme.toRingedSpace.sheaf; let g := toSh 𝒟.cover.toHom ≫ toSh (baseThickening E D)
    let R₂ := inverseImageBaseRing g; let a₂ := structureRingMap g; let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _); let P := L.toSolution.toAlgebraExtension
    let q_B := (TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U x hx).hom s_P.1
    ∃ (V : Opens 𝒟.C_A.toScheme.toRingedSpace.carrier) (hxV : x ∈ V) (s_k : kernelIdeal L.toSolution.thickenedSheafReduction.hom (op V)),
      ((stalkF B_tot x).map P.toPresented.conormalToIdeal).hom ((stalkBackConormalHom R₂ B_tot a₂ P.generators P.generatorsMap x).hom
          ((modGerm (presSeq R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)).X₁ U x hx).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P))) =
        (modGerm (pulledIdeal E 𝒟) V x hxV).hom (L.toSolution.thickenedIdeal.app (op V) s_k) ∧
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P.lift.hom).hom (freeAlgebraStalkBackHom R₂ B_tot a₂ P.generators P.generatorsMap x q_B) =
        (TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj V x hxV).hom s_k.1 := by
  intro J B_tot g R₂ a₂ P_can P q_B; let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds x)) := Classical.decEq _
  let e_c := conormalSheafStalkLinearEquiv (presFree R₂ (underlyingPresheaf J B_tot)) B_tot P_can x
  have hq_B : q_B ∈ stalkKernelIdeal P_can.hom x := by change ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P_can.hom).hom q_B = 0; rw [stalkFunctor_map_germ_apply, s_P.2, map_zero]
  let _ : Presheaf.IsLocallySurjective J (presMap R₂ B_tot a₂ P.generators P.generatorsMap).hom := P.presentation_isLocallySurjective
  let y_P := freeAlgebraStalkBackHom R₂ B_tot a₂ P.generators P.generatorsMap x q_B; obtain ⟨U₁, hx₁, s₁, hs₁⟩ := exists_germ_eq (presFree R₂ P.generators).obj y_P
  have h0 : (TopCat.Presheaf.germ B_tot.obj U₁ x hx₁).hom ((P.presentation.hom.app (op U₁)).hom s₁) = 0 := by
    dsimp only [y_P] at hs₁; rw [← stalkFunctor_map_germ_apply, hs₁]
    change ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P.presentation.hom).hom (freeAlgebraStalkBackHom R₂ B_tot a₂ P.generators P.generatorsMap x q_B) = 0
    exact (stalkMap_presentation_freeAlgebraStalkBackHom R₂ B_tot a₂ P.generators P.generatorsMap x q_B).trans hq_B
  obtain ⟨V, hxV, i₁, i₂, hi⟩ := germ_eq B_tot.obj x hx₁ hx₁ _ 0 (h0.trans (map_zero _).symm)
  let s_V : kernelIdeal P.presentation.hom (op V) := ⟨((presFree R₂ P.generators).obj.map i₁.op).hom s₁, by change (P.presentation.hom.app (op V)).hom _ = 0; rw [NatTrans.naturality_apply P.presentation.hom i₁.op s₁, hi, map_zero]⟩
  have hgs : (TopCat.Presheaf.germ (presFree R₂ P.generators).obj V x hxV).hom s_V.1 = y_P := (germ_res_apply _ i₁ x hxV s₁).trans hs₁
  have hcon := conormalToIdeal_stalk_eq g P x hq_B V hxV s_V hgs
  have hx_eq : (modGerm (presSeq R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)).X₁ U x hx).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P) =
      e_c.symm ((stalkKernelIdeal P_can.hom x).toCotangent ⟨q_B, hq_B⟩) :=
    conormal_germ_top R₂ B_tot a₂ x U hx s_P
  refine ⟨V, hxV, ⟨(P.lift.hom.app (op V)).hom s_V.1, P.lift_mem_kernelIdeal (op V) s_V⟩, ?_, ?_⟩
  · rw [hx_eq]; exact hcon
  · exact (congrArg ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map P.lift.hom).hom hgs.symm).trans
      (stalkFunctor_map_germ_apply V x hxV P.lift.hom s_V.1)
end
end AbstractJets

section
variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}

set_option backward.isDefEq.respectTransparency false in
/-- Test jet `Spec (Ω[t]/(t²))⟦u⟧ ⟶ C'` lifting `Spec Ω⟦u⟧ ⟶ C_z` with compatible structure morphism. -/
structure FirstOrderTestJet (π : CurveCover K C D) (z : ramSupport π) (L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π))
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) where
  σ : Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ L.𝒟'.C_A.toScheme
  hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) = ptX_K π z
  hstr : σ ≫ L.𝒟'.C_A.str = Spec.map (CommRingCat.ofHom (PowerSeries.C.comp truncPolyMap))
  haug : Spec.map (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := AlgebraicClosure K) 1).toRingHom)) ≫ σ =
    Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange (AlgebraicClosure K)).toScheme.fromSpecStalk z.1 ≫ bcProj C ≫ (trivIso π).hom ≫ L.i

set_option backward.isDefEq.respectTransparency false in
/-- Pullback stalk homomorphism on `L.toSolution.thickenedSheaf` induced by a test jet `σ`. -/
def solStalkPhi {π : CurveCover K C D} {z : ramSupport π} {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (σ : Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ L.𝒟'.C_A.toScheme)
    (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) = ptX_K π z) :
    ToType (TopCat.Presheaf.stalk L.toSolution.thickenedSheaf.obj (ptX_K π z)) →+* PowerSeries (TruncPoly (AlgebraicClosure K) 1) :=
  solStalkPhiAbs L (ptX_K π z) σ hpt

set_option backward.isDefEq.respectTransparency false in
lemma solStalkPhi_germ {π : CurveCover K C D} {z : ramSupport π} {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (σ : Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) = ptX_K π z)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U) (s : L.toSolution.thickenedSheaf.obj.obj (op U)) :
    solStalkPhi σ hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U (ptX_K π z) hx).hom s) =
      (Scheme.stalkClosedPointTo σ).hom ((L.𝒟'.C_A.toScheme.presheaf.germ ((Opens.map L.toSolution.baseIso.inv).obj U) (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) (by change _ ∈ U; rw [hpt]; exact hx)).hom s) :=
  solStalkPhiAbs_germ L (ptX_K π z) σ hpt U hx s

set_option backward.isDefEq.respectTransparency false in
private lemma redStalk_to_Φ₀ (π : CurveCover K C D) (z : ramSupport π)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (h_pt_red : ((Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange (AlgebraicClosure K)).toScheme.fromSpecStalk z.1) ≫ (bcProj C ≫ (trivIso π).hom)).base (IsLocalRing.closedPoint (PowerSeries (AlgebraicClosure K))) = ptX_K π z)
    (y_red : (triv𝒟₀ π).C_A.toScheme.presheaf.stalk (ptX_K π z)) :
    let Ω := AlgebraicClosure K; let σ_red := Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1
    (Scheme.stalkClosedPointTo σ_red).hom (((bcProj C ≫ (trivIso π).hom).stalkMap (σ_red.base (IsLocalRing.closedPoint (PowerSeries Ω)))).hom (((triv𝒟₀ π).C_A.toScheme.presheaf.stalkCongr (.of_eq h_pt_red.symm)).hom y_red)) =
      Φ₀ (((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom y_red)) := by
  intro Ω σ_red; obtain ⟨U_red, hx_red, s_red, rfl⟩ := exists_germ_eq (triv𝒟₀ π).C_A.toScheme.presheaf y_red
  have hpt' : ((bcProj C ≫ (trivIso π).hom).base (σ_red.base (IsLocalRing.closedPoint (PowerSeries (AlgebraicClosure K))))) ∈ U_red := by
    change (σ_red ≫ bcProj C ≫ (trivIso π).hom).base _ ∈ U_red; rw [h_pt_red]; exact hx_red
  have h1 : ((triv𝒟₀ π).C_A.toScheme.presheaf.stalkCongr (.of_eq h_pt_red.symm)).hom
      ((triv𝒟₀ π).C_A.toScheme.presheaf.germ U_red (ptX_K π z) hx_red s_red) =
      (triv𝒟₀ π).C_A.toScheme.presheaf.germ U_red ((bcProj C ≫ (trivIso π).hom).base (σ_red.base (IsLocalRing.closedPoint (PowerSeries (AlgebraicClosure K))))) hpt' s_red := by
    rw [stalkCongr_hom, germ_stalkSpecializes_apply]; rfl
  have h2 : (Scheme.stalkClosedPointTo σ_red).hom (((bcProj C ≫ (trivIso π).hom).stalkMap (σ_red.base (IsLocalRing.closedPoint (PowerSeries (AlgebraicClosure K))))).hom
      ((triv𝒟₀ π).C_A.toScheme.presheaf.germ U_red ((bcProj C ≫ (trivIso π).hom).base (σ_red.base (IsLocalRing.closedPoint (PowerSeries (AlgebraicClosure K))))) hpt' s_red)) =
      Φ₀ (((C.baseChange Ω).toScheme.presheaf.germ ((bcProj C ≫ (trivIso π).hom) ⁻¹ᵁ U_red) z.1 hx_red).hom (((bcProj C ≫ (trivIso π).hom).app U_red).hom s_red)) := by
    rw [Scheme.Hom.germ_stalkMap_apply (bcProj C ≫ (trivIso π).hom), ← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk]; rfl
  have h3 : Φ₀ (((C.baseChange Ω).toScheme.presheaf.germ ((bcProj C ≫ (trivIso π).hom) ⁻¹ᵁ U_red) z.1 hx_red).hom (((bcProj C ≫ (trivIso π).hom).app U_red).hom s_red)) =
      Φ₀ (((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom ((triv𝒟₀ π).C_A.toScheme.presheaf.germ U_red (ptX_K π z) hx_red s_red))) := by
    refine congrArg Φ₀ ?_
    rw [Scheme.Hom.comp_app]
    change ((C.baseChange Ω).toScheme.presheaf.germ (bcProj C ⁻¹ᵁ ((trivIso π).hom ⁻¹ᵁ U_red)) z.1 _).hom (((bcProj C).app ((trivIso π).hom ⁻¹ᵁ U_red)).hom (((trivIso π).hom.app U_red).hom s_red)) = _
    rw [← Scheme.Hom.germ_stalkMap_apply (bcProj C) ((trivIso π).hom ⁻¹ᵁ U_red) z.1, ← Scheme.Hom.germ_stalkMap_apply (trivIso π).hom U_red (ptZ_K C π z) hx_red]
  exact (congrArg (fun t => (Scheme.stalkClosedPointTo σ_red).hom (((bcProj C ≫ (trivIso π).hom).stalkMap _).hom t)) h1).trans (h2.trans h3)

set_option backward.isDefEq.respectTransparency false in
lemma aug_solStalkPhi (π : CurveCover K C D) (z : ramSupport π) {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j : FirstOrderTestJet π z L Φ₀) (y : ToType (TopCat.Presheaf.stalk L.toSolution.thickenedSheaf.obj (ptX_K π z))) :
    let _ : IsLocalHom (TruncPoly.aug (k := AlgebraicClosure K) 1).toRingHom := ⟨fun _ h => TruncPoly.isUnit_of_aug_ne_zero 1 _ h.ne_zero⟩
    PowerSeries.map (TruncPoly.aug (k := AlgebraicClosure K) 1).toRingHom (solStalkPhi j.σ j.hpt y) =
      Φ₀ (((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (ptX_K π z)).map L.toSolution.thickenedSheafReduction.hom).hom y))) := by
  intro _instAug; let _ := _instAug; let Ω := AlgebraicClosure K; let _ : IsLocalHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom) := isLocalHom_powerSeriesMap_of_isLocalHom _
  let _ : IsLocalHom (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom)).hom := isLocalHom_powerSeriesMap_of_isLocalHom _
  have h_pt_red : ((Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1) ≫ (bcProj C ≫ (trivIso π).hom)).base (IsLocalRing.closedPoint (PowerSeries Ω)) = ptX_K π z := by
    dsimp only [ptX_K, ptZ_K]; simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply]
    exact congrArg (trivIso π).hom.base (congrArg (bcProj C).base ((congrArg ((C.baseChange Ω).toScheme.fromSpecStalk z.1).base (AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom Φ₀))).trans (C.baseChange Ω).toScheme.fromSpecStalk_closedPoint))
  have haug_abs : Spec.map (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom)) ≫ j.σ = (Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1) ≫ (bcProj C ≫ (trivIso π).hom) ≫ L.i := by
    simp only [Category.assoc]; exact j.haug
  exact (aug_solStalkPhiAbs L (ptX_K π z) (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom) (bcProj C ≫ (trivIso π).hom) (Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1) h_pt_red j.σ j.hpt haug_abs y).trans (redStalk_to_Φ₀ π z Φ₀ h_pt_red _)

set_option backward.isDefEq.respectTransparency false in
lemma solStalkPhi_base (π : CurveCover K C D) (z : ramSupport π) {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (σ : Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) = ptX_K π z)
    (V₁ : (constCurve D (TruncPoly K 1)).toScheme.Opens) (s₁ : Γ((constCurve D (TruncPoly K 1)).toScheme, V₁)) (hV₁ : (trivH₀ π ≫ trivJ₀ K D).hom.base (ptX_K π z) ∈ V₁) :
    let g := trivH₀ π ≫ trivJ₀ K D; let U₁ : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier := (Opens.map g.hom.base).obj V₁
    let u₁ := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).unit.app (constCurve D (TruncPoly K 1)).toScheme.sheaf |>.hom.app (op V₁)).hom s₁
    solStalkPhi σ hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U₁ (ptX_K π z) hV₁).hom ((L.toSolution.toAlgebraExtension.base.hom.app (op U₁)).hom u₁)) =
      (Scheme.stalkClosedPointTo (σ ≫ L.𝒟'.cover.toHom)).hom ((constCurve D (TruncPoly K 1)).toScheme.presheaf.germ V₁ _ (by change L.toSolution.f'.hom.base (σ.base _) ∈ V₁; rw [← L.toSolution.baseIso_inv_comp_base, ConcreteCategory.comp_apply, hpt]; exact hV₁) s₁) :=
  solStalkPhiAbs_base L (ptX_K π z) σ hpt V₁ s₁ hV₁

set_option backward.isDefEq.respectTransparency false in
lemma psCoeffT₁_t1_phi (π : CurveCover K C D) (z : ramSupport π) {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) (j : FirstOrderTestJet π z L Φ₀) :
    let Q := L.toSolution; let U₀ : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier := (Opens.map (trivH₀ π ≫ trivJ₀ K D).hom.base).obj ⊤; let s_t1 := truncGlobalSection D 1 (truncVar K 1)
    solStalkPhi j.σ j.hpt ((TopCat.Presheaf.germ Q.thickenedSheaf.obj U₀ (ptX_K π z) (Set.mem_univ _)).hom ((Q.deformedBasePresheafMap.app (op ⊤)).hom s_t1)) = PowerSeries.C (truncPolyOneT (L := AlgebraicClosure K)) := by
  intro Q U₀ s_t1; let d1 := (constCurve D (TruncPoly K 1)).toScheme; let y₁ := (j.σ ≫ L.𝒟'.cover.toHom).base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))
  dsimp only [solStalkPhi, Q, U₀, trivH₀, trivJ₀]; rw [solStalkPhiAbs_deformedBase L (ptX_K π z) j.σ j.hpt ⊤ s_t1 (Set.mem_univ _)]
  have hst1 : (d1.presheaf.germ ⊤ y₁ (Set.mem_univ y₁)).hom s_t1 =
      ((constCurve D (TruncPoly K 1)).toScheme.presheaf.germ ((constCurve D (TruncPoly K 1)).str ⁻¹ᵁ ⊤) _ (Set.mem_univ _)).hom
        (((constCurve D (TruncPoly K 1)).str.app ⊤).hom ((Scheme.ΓSpecIso _).inv.hom (truncVar K 1))) := rfl
  rw [hst1, germ_stalkClosedPointTo_comp_congr (j.σ ≫ L.𝒟'.cover.toHom) (constCurve D (TruncPoly K 1)).str (by rw [Category.assoc, L.𝒟'.cover.over, j.hstr]) ⊤ (Set.mem_univ _) (Set.mem_univ _)]
  change (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom (PowerSeries.C.comp truncPolyMap)))).hom _ = _
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.germ_stalkClosedPointTo_Spec, CommRingCat.hom_comp, RingHom.comp_apply]
  have hinv : (Scheme.ΓSpecIso (.of (TruncPoly K 1))).hom.hom ((Scheme.ΓSpecIso (.of (TruncPoly K 1))).inv.hom (truncVar K 1)) = truncVar K 1 := by
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, RingHom.id_apply]
  rw [hinv]
  exact congrArg PowerSeries.C truncPolyMap_t1

set_option backward.isDefEq.respectTransparency false in
private lemma psCoeffT₁_Φ_isoG_step (π : CurveCover K C D) (z : ramSupport π)
    (g₁ : (stalkFunctorX₀ π z).obj (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)))
    (r_stalk : (triv𝒟₀ π).C_A.toScheme.presheaf.stalk (ptX_K π z))
    (hg₁ : g₁ = (ringStalkRingEquiv (triv𝒟₀ π).C_A.toScheme (ptX_K π z)).symm r_stalk •
      (modGerm (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)) ((Opens.map (trivH₀ π ≫ trivJ₀ K D).hom.base).obj ⊤) (ptX_K π z) (Set.mem_univ _)).hom
        (prescribedIdealSection (f := trivH₀ π) (t := trivJ₀ K D) (𝟙 _) (op ⊤) (truncGlobalSection D 1 (truncVar K 1)) (trivJ₀_s_t1_eq_zero K D))) :
    (isoG_XΩ π z).hom.hom (unitXΩ π z _ g₁) = ((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom r_stalk) := by
  let M_id : ModuleCat.{u} (stalkR (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf (ptX_K π z)) := (stalkFunctorX₀ π z).obj (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π))
  have h1 := (congrArg (unitXΩ π z M_id) hg₁).trans (unitXΩ_smul_comm π z M_id _ _)
  have h2 := (congrArg (isoG_XΩ π z).hom.hom h1).trans ((isoG_XΩ π z).hom.hom.map_smul _ _)
  have h3 : (isoG_XΩ π z).hom.hom (unitXΩ π z M_id ((modGerm (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)) ((Opens.map (trivH₀ π ≫ trivJ₀ K D).hom.base).obj ⊤) (ptX_K π z) (Set.mem_univ _)).hom (prescribedIdealSection (f := trivH₀ π) (t := trivJ₀ K D) (𝟙 _) (op ⊤) (truncGlobalSection D 1 (truncVar K 1)) (trivJ₀_s_t1_eq_zero K D)))) = (1 : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1) := isoG_XΩ_t1 π z
  have h4 := (congrArg (((bcProj C).stalkMap z.1).hom (((trivIso π).hom.stalkMap (ptZ_K C π z)).hom r_stalk) * ·) h3).trans (mul_one _)
  exact h2.trans ((smul_eq_mul _ _).trans h4)

set_option backward.isDefEq.respectTransparency false in
private lemma psCoeffT₁_Φ_hR_step (π : CurveCover K C D) (z : ramSupport π) {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j : FirstOrderTestJet π z L Φ₀) (U V : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U) (hxV : ptX_K π z ∈ V)
    (s_k : kernelIdeal L.toSolution.thickenedSheafReduction.hom (op U)) (r_V : L.toSolution.thickenedSheaf.obj.obj (op V)) (r_sec : (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj.obj (op U))
    (hr_V_germ : ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (ptX_K π z)).map L.toSolution.thickenedSheafReduction.hom).hom ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj V (ptX_K π z) hxV).hom r_V) = (TopCat.Presheaf.germ (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj U (ptX_K π z) hx).hom r_sec)
    (hgerm_s : (TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U (ptX_K π z) hx).hom s_k.1 = (TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj V (ptX_K π z) hxV).hom r_V *
        (TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj ((Opens.map (toSh (triv𝒟₀ π).cover.toHom ≫ toSh (baseThickening (TruncPoly.smallExtension (k := K) 0) D)).hom.base).obj ⊤) (ptX_K π z) (Set.mem_univ _)).hom ((L.toSolution.deformedBasePresheafMap.app (op ⊤)).hom (truncGlobalSection D 1 (truncVar K 1)))) :
    let Ω := AlgebraicClosure K; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let f_XtoRz : (triv𝒟₀ π).C_A.toScheme.presheaf.stalk (ptX_K π z) →+* (C.baseChange Ω).toScheme.presheaf.stalk z.1 := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    psCoeffT₁ Ω (solStalkPhi j.σ j.hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U (ptX_K π z) hx).hom s_k.1)) = Φ₀ (f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom r_sec)) := by
  intro Ω B_tot f_XtoRz; let _ : IsLocalHom (TruncPoly.aug (k := Ω) 1).toRingHom := ⟨fun _ h => TruncPoly.isUnit_of_aug_ne_zero 1 _ h.ne_zero⟩
  have ht1 := psCoeffT₁_t1_phi π z Φ₀ j; dsimp only [trivH₀, trivJ₀] at ht1
  rw [hgerm_s, map_mul, ht1, mul_comm, psCoeffT₁_t1_mul]
  have haug_r := aug_solStalkPhi π z Φ₀ j ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj V (ptX_K π z) hxV).hom r_V)
  have haug_r' := haug_r.trans (congrArg (fun t => Φ₀ (f_XtoRz t)) hr_V_germ)
  ext n; rw [PowerSeries.coeff_map]; exact congrArg (PowerSeries.coeff n) haug_r'

set_option backward.isDefEq.respectTransparency false in
lemma psCoeffT₁_Φ_of_mem_ker_reduction (π : CurveCover K C D) (z : ramSupport π) {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j : FirstOrderTestJet π z L Φ₀) (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U) (s_k : kernelIdeal L.toSolution.thickenedSheafReduction.hom (op U)) :
    let Ω := AlgebraicClosure K; let Q := L.toSolution; let g₁ := (modGerm (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)) U (ptX_K π z) hx).hom (Q.thickenedIdeal.app (op U) s_k)
    Φ₀ ((isoG_XΩ π z).hom.hom (unitXΩ π z _ g₁)) = psCoeffT₁ Ω (solStalkPhi j.σ j.hpt ((TopCat.Presheaf.germ Q.thickenedSheaf.obj U (ptX_K π z) hx).hom s_k.1)) := by
  intro Ω Q g₁; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let s_t1 := truncGlobalSection D 1 (truncVar K 1); let e_unit := pulledIdeal_trivialZero_iso_unit π
  let r_sec : B_tot.obj.obj (op U) := (e_unit.hom.val.app (op U)).hom (Q.thickenedIdeal.app (op U) s_k)
  obtain ⟨V, hxV, r_V, hr_V_germ, hgerm_s, hg₁_eq⟩ := psCoeffT₁_ker_abs L (ptX_K π z) U hx s_k s_t1 (trivJ₀_s_t1_eq_zero K D) e_unit (pulledIdeal_trivialZero_iso_unit_t1 π)
  exact (congrArg Φ₀ (psCoeffT₁_Φ_isoG_step π z g₁ ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom r_sec) hg₁_eq)).trans (psCoeffT₁_Φ_hR_step π z Φ₀ j U V hx hxV s_k r_V r_sec hr_V_germ hgerm_s).symm

set_option backward.isDefEq.respectTransparency false in
lemma stalkTotXΩ_map_germ (π : CurveCover K C D) (z : ramSupport π) {M N : SheafOfModules.{u} (tenRing (triv𝒟₀ π).C_A.toScheme.sheaf)} (φ : M ⟶ N)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U) (s : M.val.presheaf.obj (op U)) :
    ((stalkTotXΩ π z).map φ).hom (unitXΩ π z _ ((modGerm M U (ptX_K π z) hx).hom s)) = unitXΩ π z _ ((modGerm N U (ptX_K π z) hx).hom ((φ.val.app (op U)).hom s)) :=
  (unitXΩ_naturality π z φ ((modGerm M U (ptX_K π z) hx).hom s)).trans
    (congrArg (unitXΩ π z _) (stalkMap_germ_abs (ptX_K π z) φ U hx s))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation homomorphism from the canonical free-algebra stalk at `x_K` via a test jet `σ`. -/
def freeLiftPhi {π : CurveCover K C D} {z : ramSupport π} {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (σ : Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) = ptX_K π z) :
    ToType (TopCat.Presheaf.stalk (presFree (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf)).obj (ptX_K π z)) →+*
      PowerSeries (TruncPoly (AlgebraicClosure K) 1) :=
  freeLiftPhiAbs L (ptX_K π z) σ hpt

set_option backward.isDefEq.respectTransparency false in
private lemma eval_conormal_diff_hc_eq (π : CurveCover K C D) (z : ramSupport π)
    {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (U V : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U) (hxV : ptX_K π z ∈ V)
    (s_P : kernelIdeal (presMap (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf) (𝟙 _)).hom (op U))
    (s_k : kernelIdeal L.toSolution.thickenedSheafReduction.hom (op V))
    (hc_abs : let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D); let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _); let P := L.toSolution.toAlgebraExtension
      ((stalkF B_tot (ptX_K π z)).map P.toPresented.conormalToIdeal).hom ((stalkBackConormalHom R₂ B_tot a₂ P.generators P.generatorsMap (ptX_K π z)).hom
        ((modGerm (trivSeqComp π).X₁ U (ptX_K π z) hx).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P))) =
      (modGerm (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)) V (ptX_K π z) hxV).hom (L.toSolution.thickenedIdeal.app (op V) s_k)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D); let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
    let ξ_q := unitXΩ π z _ ((modGerm (trivSeqComp π).X₁ U (ptX_K π z) hx).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P))
    (conormalδ π z L.toSolution.toAlgebraExtension).hom ξ_q = (isoG_XΩ π z).hom.hom (unitXΩ π z _ ((modGerm (pulledIdeal (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)) V (ptX_K π z) hxV).hom (L.toSolution.thickenedIdeal.app (op V) s_k))) := by
  dsimp only [conormalδ]
  exact congrArg (isoG_XΩ π z).hom.hom ((unitXΩ_scalar_map π z _ _).trans (congrArg (unitXΩ π z _) hc_abs))

set_option backward.isDefEq.respectTransparency false in
private lemma eval_conormal_diff_evalP (π : CurveCover K C D) (z : ramSupport π)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)} (j : FirstOrderTestJet π z L Φ₀)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U)
    (s_P : kernelIdeal (presMap (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf) (𝟙 _)).hom (op U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
    let Ω := AlgebraicClosure K; let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _); let q_B := (TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom s_P.1
    let ξ_q := unitXΩ π z _ ((modGerm (trivSeqComp π).X₁ U (ptX_K π z) hx).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P))
    Φ₀ ((conormalδ π z L.toSolution.toAlgebraExtension).hom ξ_q) = psCoeffT₁ Ω (freeLiftPhi j.σ j.hpt q_B) := by
  obtain ⟨V, hxV, s_k, hc_abs, hlift_abs⟩ := evalP_abs L (ptX_K π z) U hx s_P
  refine (congrArg Φ₀ (eval_conormal_diff_hc_eq π z U V hx hxV s_P s_k hc_abs)).trans ((psCoeffT₁_Φ_of_mem_ker_reduction π z Φ₀ j V hxV s_k).trans ?_)
  exact congrArg (psCoeffT₁ (AlgebraicClosure K)) (congrArg (solStalkPhiAbs L (ptX_K π z) j.σ j.hpt) hlift_abs.symm)

private lemma module_comp_apply_eq {R : Type u} [CommRing R] {A B C E : ModuleCat.{u} R} {g₁ : A ⟶ B} {f₁ : B ⟶ E}
    {p₁ : A ⟶ C} {p₂ : C ⟶ E} (h : g₁ ≫ f₁ = p₁ ≫ p₂) (x : A) {y : C} (hy : p₁.hom x = y) :
    f₁.hom (g₁.hom x) = p₂.hom y := by
  have h0 := congrArg (fun φ : A ⟶ E => φ.hom x) h
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, hy] at h0; exact h0

set_option backward.isDefEq.respectTransparency false in
private lemma eval_conormal_diff_htd_hlu (π : CurveCover K C D) (z : ramSupport π)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U)
    (s_P : kernelIdeal (presMap (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf) (𝟙 _)).hom (op U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
    let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _); let ξ_q := unitXΩ π z _ ((modGerm (trivSeqComp π).X₁ U (ptX_K π z) hx).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P))
    let l_u : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 := ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z).hom ξ_q
    ((stalkTotXΩ π z).map (trivSeqComp π).f).hom ξ_q = unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P.1)) ∧
    (ramShortComplex π z).f.hom l_u = (L_u_comp π z).hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P.1))) := by
  intro J B_tot R₂ a₂ P_can ξ_q l_u
  have hcf : ((trivSeqComp π).f.val.app (op U)).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P) =
      (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P.1 : (trivSeqComp π).X₂.val.presheaf.obj (op U)) :=
    conormalSequence_f_class J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P
  have htd : ((stalkTotXΩ π z).map (trivSeqComp π).f).hom ξ_q = unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P.1)) :=
    (stalkTotXΩ_map_germ π z (trivSeqComp π).f U hx (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P)).trans
      (congrArg (unitXΩ π z ((stalkFunctorX₀ π z).obj (trivSeqComp π).X₂)) (congrArg (modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom hcf))
  exact ⟨htd, module_comp_apply_eq (conormalBaseMap_L_u_comp π z) ξ_q htd⟩

private lemma eval_hom_sub_eq_add {R S : Type u} [CommRing R] [CommRing S] (Φ : R →+* S) {M : ModuleCat.{u} R}
    (f₁ f₀ g₁ g₂ : M ⟶ ModuleCat.of R R) (r : R) (x : M) (h : f₁ - f₀ = r • g₁ + g₂) {a₁ a₀ b₂ : S}
    (h₁ : Φ (f₁.hom x) = a₁) (h₀ : Φ (f₀.hom x) = a₀) (hb : Φ (g₂.hom x) = b₂) : a₁ - a₀ = Φ (r * g₁.hom x) + b₂ := by
  have hev := congrArg (fun φ : M ⟶ ModuleCat.of R R => Φ (φ.hom x)) h
  rw [ModuleCat.hom_sub, LinearMap.sub_apply, map_sub, h₁, h₀, ModuleCat.hom_add, ModuleCat.hom_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_add, hb] at hev; exact hev

set_option backward.isDefEq.respectTransparency false in
lemma eval_conormal_diff_sec (π : CurveCover K C D) (z : ramSupport π) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    {r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1}
    (θ : (stalkTotXΩ π z).obj (trivSeqComp π).X₂ ⟶ ModuleCat.of ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1) ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1))
    (hθ : conormalδ π z (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution.toAlgebraExtension - conormalδ π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))).toSolution.toAlgebraExtension =
      r_ext • ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z) + (stalkTotXΩ π z).map (trivSeqComp π).f ≫ θ)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j₁ : FirstOrderTestJet π z (liftFromCompat₁ π 𝒟_inf hcompat1) Φ₀) (j₀ : FirstOrderTestJet π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))) Φ₀)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U)
    (s_P : kernelIdeal (presMap (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf) (𝟙 _)).hom (op U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
    let Ω := AlgebraicClosure K; let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _); let q_B := (TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom s_P.1
    let ξ_q := unitXΩ π z _ ((modGerm (trivSeqComp π).X₁ U (ptX_K π z) hx).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P))
    let l_u : (C.baseChange Ω).toScheme.presheaf.stalk z.1 := ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z).hom ξ_q
    psCoeffT₁ Ω (freeLiftPhi j₁.σ j₁.hpt q_B) - psCoeffT₁ Ω (freeLiftPhi j₀.σ j₀.hpt q_B) =
      Φ₀ (r_ext * l_u) + Φ₀ (θ.hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P.1)))) ∧
      (ramShortComplex π z).f.hom l_u = (L_u_comp π z).hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P.1))) := by
  intro J B_tot R₂ a₂ Ω P_can q_B ξ_q l_u
  obtain ⟨htd, hlu_eq⟩ := eval_conormal_diff_htd_hlu π z U hx s_P
  exact ⟨eval_hom_sub_eq_add Φ₀ _ _ _ _ r_ext ξ_q hθ (eval_conormal_diff_evalP π z Φ₀ j₁ U hx s_P) (eval_conormal_diff_evalP π z Φ₀ j₀ U hx s_P) (congrArg (fun t => Φ₀ (θ.hom t)) htd), hlu_eq⟩

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_haug_fst (π : CurveCover K C D) (z : ramSupport π) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc) (L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)) :
    let Ω := AlgebraicClosure K; let aug_ps : Spec (.of (PowerSeries Ω)) ⟶ Spec (.of (PowerSeries (TruncPoly Ω 1))) := Spec.map (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom))
    let σ_red : Spec (.of (PowerSeries Ω)) ⟶ (triv𝒟₀ π).C_A.toScheme := Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1 ≫ bcProj C ≫ (trivIso π).hom
    aug_ps ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C.comp truncPolyMap)) = σ_red ≫ L.i ≫ L.𝒟'.C_A.str := by
  intro Ω aug_ps σ_red
  have hD0 : (truncZeroSchemeIso D).hom ≫ (constCurve D (TruncPoly K 0)).str = D.str ≫ Spec.map (CommRingCat.ofHom (TruncPoly.aug (k := K) 0).toRingHom) := by
    dsimp only [truncZeroSchemeIso, Iso.trans_hom]; rw [Category.assoc, constCurveProj_comp_str, ← Category.assoc, curveIsoConstCurveBase_hom_str]
  have htriv_str : (trivIso π).hom ≫ L.i ≫ L.𝒟'.C_A.str = C.str ≫ Spec.map (CommRingCat.ofHom (TruncPoly.aug (k := K) 1).toRingHom) := by
    rw [L.isPullback_str.w, ← Category.assoc, ← (triv𝒟₀ π).cover.over, ← Category.assoc, trivialZeroSchemeIso_hom_cover, Category.assoc, Category.assoc, ← Category.assoc (truncZeroSchemeIso D).hom, hD0, Category.assoc, ← Spec.map_comp, ← Category.assoc, π.over]
    exact congrArg (C.str ≫ ·) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => RingHom.congr_fun (congrArg AlgHom.toRingHom (TruncPoly.comp_aug (Nat.zero_le 1))) x)))
  have hbc : bcProj C ≫ C.str = (C.baseChange Ω).str ≫ baseSpecMap K Ω := (pullback.condition (f := baseSpecMap K Ω) (g := C.str)).symm
  dsimp only [σ_red]; simp only [Category.assoc]; rw [htriv_str, ← Category.assoc (bcProj C) C.str, hbc, Category.assoc (C.baseChange Ω).str, ← Category.assoc (Spec.map (CommRingCat.ofHom Φ₀)), ← Category.assoc _ (C.baseChange Ω).str, fromSpecStalk_comp_str (C.baseChange Ω) z.1 Φ₀ (PowerSeries.C.comp (RingHom.id Ω)) hΦ₀_alg]
  simp only [aug_ps, baseSpecMap, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun a => ?_
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, ConcreteCategory.hom_ofHom]; rw [PowerSeries.map_C]
  exact congrArg PowerSeries.C (aug_truncPolyMap a)

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
lemma firstOrder_htriv_red (π : CurveCover K C D) (L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)) :
    (trivIso π).hom ≫ L.i = L.𝒟'.redIso.inv ≫ pullback.snd (reductionPoint (TruncPoly.aug (k := K) 1)) L.𝒟'.C_A.str := by
  obtain ⟨e₀, he₀_snd, he₀_red⟩ := L.red_compat
  have hinv : (triv𝒟₀ π).redIso.inv ≫ e₀.hom = L.𝒟'.redIso.inv := by
    have he₀' : e₀.hom = (triv𝒟₀ π).redIso.hom ≫ L.𝒟'.redIso.inv := calc e₀.hom = e₀.hom ≫ (L.𝒟'.redIso.hom ≫ L.𝒟'.redIso.inv) := by rw [Iso.hom_inv_id, Category.comp_id]
      _ = (e₀.hom ≫ L.𝒟'.redIso.hom) ≫ L.𝒟'.redIso.inv := (Category.assoc _ _ _).symm
      _ = (triv𝒟₀ π).redIso.hom ≫ L.𝒟'.redIso.inv := by rw [he₀_red]
    rw [he₀', Iso.inv_hom_id_assoc]
  change ((triv𝒟₀ π).redIso.inv ≫ pullback.snd (reductionPoint (TruncPoly.smallExtension (k := K) 0).aug) (triv𝒟₀ π).C_A.str) ≫ L.i = L.𝒟'.redIso.inv ≫ pullback.snd (reductionPoint (TruncPoly.smallExtension (k := K) 0).aug') L.𝒟'.C_A.str
  rw [Category.assoc, ← he₀_snd, ← Category.assoc, hinv]

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_pt_of_aug (π : CurveCover K C D) (z : ramSupport π) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)} (σ : Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ L.𝒟'.C_A.toScheme)
    (haug : Spec.map (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := AlgebraicClosure K) 1).toRingHom)) ≫ σ = Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange (AlgebraicClosure K)).toScheme.fromSpecStalk z.1 ≫ bcProj C ≫ (trivIso π).hom ≫ L.i) :
    L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) = ptX_K π z := by
  let Ω := AlgebraicClosure K; let PS_Ω1 := PowerSeries (TruncPoly Ω 1); let aug_ps_hom := PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom; let aug_ps : Spec (.of (PowerSeries Ω)) ⟶ Spec (.of PS_Ω1) := Spec.map (CommRingCat.ofHom aug_ps_hom)
  let _ : IsLocalHom (TruncPoly.aug (k := Ω) 1).toRingHom := ⟨fun _ h => TruncPoly.isUnit_of_aug_ne_zero 1 _ h.ne_zero⟩; let _ : IsLocalHom (CommRingCat.ofHom aug_ps_hom).hom := isLocalHom_powerSeriesMap_of_isLocalHom _
  have h1 : σ.base (IsLocalRing.closedPoint PS_Ω1) = (aug_ps ≫ σ).base (IsLocalRing.closedPoint (PowerSeries Ω)) := by change σ.base (IsLocalRing.closedPoint PS_Ω1) = σ.base (aug_ps (IsLocalRing.closedPoint (PowerSeries Ω))); rw [AlgebraicGeometry.Spec_closedPoint]
  rw [h1, haug]; change L.toSolution.baseIso.inv (L.i.base ((trivIso π).hom.base ((bcProj C).base ((C.baseChange Ω).toScheme.fromSpecStalk z.1 (Spec.map (CommRingCat.ofHom Φ₀) (IsLocalRing.closedPoint (PowerSeries Ω))))))) = ptX_K π z
  rw [AlgebraicGeometry.Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]; change L.toSolution.baseIso.inv (L.toSolution.baseIso.hom (ptX_K π z)) = ptX_K π z
  exact congrArg (fun φ : (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier ⟶ _ => φ (ptX_K π z)) L.toSolution.baseIso.hom_inv_id

set_option backward.isDefEq.respectTransparency false in
/-- Formal test jet morphism `Spec Ω[t]/(t²)⟦u⟧ ⟶ (𝒟_inf)_Ω` attached to a local formal chart `c`. -/
def tauInf (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) (z : ramSupport π) (c : LocalFormalChart π 𝒟_inf z) :
    Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme :=
  Spec.map (CommRingCat.ofHom ((PowerSeries.map (truncToTruncPoly (AlgebraicClosure K) 1).toRingHom).comp c.Φ_C)) ≫ c.hW.fromSpec

set_option backward.isDefEq.respectTransparency false in
lemma tauInf_str (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) (z : ramSupport π) (c : LocalFormalChart π 𝒟_inf z) :
    tauInf π 𝒟_inf z c ≫ (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str = Spec.map (CommRingCat.ofHom (PowerSeries.C.comp (truncToTruncPoly (AlgebraicClosure K) 1).toRingHom)) := by
  let Ω := AlgebraicClosure K; let PS_Ω1 := PowerSeries (TruncPoly Ω 1); let Φ_C_1 : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, c.W) →+* PS_Ω1 := (PowerSeries.map (truncToTruncPoly Ω 1).toRingHom).comp c.Φ_C
  apply AlgebraicGeometry.ext_of_isAffine; apply (cancel_epi (Scheme.ΓSpecIso (.of (PowerSeries Ω))).inv).mp; dsimp only [tauInf]
  have hle : ⊤ ≤ (Spec.map (CommRingCat.ofHom Φ_C_1) ≫ c.hW.fromSpec) ⁻¹ᵁ c.W := fun x _ => by change (Spec.map (CommRingCat.ofHom Φ_C_1)).base x ∈ c.hW.fromSpec ⁻¹ᵁ c.W; rw [c.hW.fromSpec_preimage_self]; exact Set.mem_univ _
  have happ : ((Spec.map (CommRingCat.ofHom Φ_C_1) ≫ c.hW.fromSpec) ≫ (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str).appTop = (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str.appLE ⊤ c.W le_top ≫ (Spec.map (CommRingCat.ofHom Φ_C_1) ≫ c.hW.fromSpec).appLE c.W ⊤ hle := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; exact (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom Φ_C_1) ≫ c.hW.fromSpec) _ ⊤ c.W ⊤ le_top hle).symm
  rw [happ, specMap_fromSpec_appLE c.hW Φ_C_1 hle, ← Scheme.ΓSpecIso_inv_naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (Scheme.ΓSpecIso (.of PS_Ω1)).inv) (CommRingCat.hom_ext (RingHom.ext fun f => (congrArg (PowerSeries.map (truncToTruncPoly Ω 1).toRingHom) (c.hstr f)).trans (PowerSeries.map_C _ _)))

set_option backward.isDefEq.respectTransparency false in
lemma tauInf_haug (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) (z : ramSupport π) (c : LocalFormalChart π 𝒟_inf z) (hzW : (redToBaseCΩ π 𝒟_inf).base z.1 ∈ c.W)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (hΦ₀_comp : ∀ s : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, c.W),
      Φ₀ (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hzW).hom (((redToBaseCΩ π 𝒟_inf).appLE c.W ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ c.W) le_rfl).hom s)) = (c.Φ_C s).map (powerSeriesAug (AlgebraicClosure K)).toRingHom) :
    Spec.map (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := AlgebraicClosure K) 1).toRingHom)) ≫ tauInf π 𝒟_inf z c = Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange (AlgebraicClosure K)).toScheme.fromSpecStalk z.1 ≫ redToBaseCΩ π 𝒟_inf := by
  let Ω := AlgebraicClosure K; let PS_Ω1 := PowerSeries (TruncPoly Ω 1); let aug_ps_hom := PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom; let Φ_C_1 : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, c.W) →+* PS_Ω1 := (PowerSeries.map (truncToTruncPoly Ω 1).toRingHom).comp c.Φ_C
  change Spec.map (CommRingCat.ofHom aug_ps_hom) ≫ Spec.map (CommRingCat.ofHom Φ_C_1) ≫ c.hW.fromSpec = _
  rw [← Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk (f := redToBaseCΩ π 𝒟_inf) (x := z.1), ← Category.assoc, ← Spec.map_comp, ← c.hW.fromSpecStalk_eq_fromSpecStalk hzW, IsAffineOpen.fromSpecStalk, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext; refine RingHom.ext fun s => PowerSeries.ext fun n => ?_
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, ConcreteCategory.hom_ofHom]; dsimp only [Φ_C_1, aug_ps_hom]
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.app_eq_appLE, hΦ₀_comp s, RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact RingHom.congr_fun (congrArg AlgHom.toRingHom (aug_comp_truncToTruncPoly Ω 1)) _

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
private lemma baseChange_redIso_inv_snd (π : CurveCover K C D) {A' A : Type u} [CommRing A'] [CommRing A] [Algebra K A'] [Algebra K A]
    {aug' : A' →ₐ[K] K} {aug : A →ₐ[K] K} (φ : A' →ₐ[K] A) (hφ : aug.comp φ = aug') (𝒟 : DeformationOver π aug') :
    (𝒟.baseChange φ hφ).redIso.inv ≫ pullback.snd (reductionPoint aug) (𝒟.baseChange φ hφ).C_A.str ≫
        pullback.snd (Spec.map (CommRingCat.ofHom φ.toRingHom)) 𝒟.C_A.str =
      𝒟.redIso.inv ≫ pullback.snd (reductionPoint aug') 𝒟.C_A.str := by
  dsimp only [DeformationOver.baseChange, RelativeSmoothCurve.fibre, RelativeSmoothCurve.baseChange]
  rw [Iso.trans_inv, Category.assoc]; congr 1; rw [Iso.inv_comp_eq]; dsimp only; rw [pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Underlying scheme morphism `Spec (Ω[t]/(t²))⟦u⟧ ⟶ (𝒟_inf.baseChange (truncToTruncPoly K 1) _).C_A` for `mkFirstOrderTestJet₁`. -/
def jet1Hom (π : CurveCover K C D) (z : ramSupport π) (𝒟_inf : DeformationOver π (powerSeriesAug K)) (c : LocalFormalChart π 𝒟_inf z) :
    Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)).C_A.toScheme :=
  let Ω := AlgebraicClosure K; let τ := tauInf π 𝒟_inf z c
  pullback.lift (Spec.map (CommRingCat.ofHom (PowerSeries.C.comp truncPolyMap))) (τ ≫ pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str) (by
    calc Spec.map (CommRingCat.ofHom (PowerSeries.C.comp truncPolyMap)) ≫ Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)
        = Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom ≫ CommRingCat.ofHom (PowerSeries.C.comp truncPolyMap)) := (Spec.map_comp _ _).symm
      _ = Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K Ω)) ≫ CommRingCat.ofHom (PowerSeries.C.comp (truncToTruncPoly Ω 1).toRingHom)) := by
          congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun f => ?_; change PowerSeries.C (truncPolyMap (truncToTruncPoly K 1 f)) = PowerSeries.C (truncToTruncPoly Ω 1 (PowerSeries.map (algebraMap K Ω) f)); rw [truncPolyMap_truncToTruncPoly]
      _ = Spec.map (CommRingCat.ofHom (PowerSeries.C.comp (truncToTruncPoly Ω 1).toRingHom)) ≫ decompBaseMapKΩ K := Spec.map_comp _ _
      _ = (τ ≫ (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str) ≫ decompBaseMapKΩ K := by rw [tauInf_str π 𝒟_inf z c]
      _ = τ ≫ (pullback.fst (decompBaseMapKΩ K) 𝒟_inf.C_A.str ≫ decompBaseMapKΩ K) := Category.assoc τ _ _
      _ = τ ≫ (pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str ≫ 𝒟_inf.C_A.str) := congrArg (τ ≫ ·) (pullback.condition (f := decompBaseMapKΩ K) (g := 𝒟_inf.C_A.str))
      _ = (τ ≫ pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str) ≫ 𝒟_inf.C_A.str := (Category.assoc τ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
lemma jet1Hom_hstr (π : CurveCover K C D) (z : ramSupport π) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀)) (c : LocalFormalChart π 𝒟_inf z) :
    jet1Hom π z 𝒟_inf c ≫ (liftFromCompat₁ π 𝒟_inf hcompat1).𝒟'.C_A.str = Spec.map (CommRingCat.ofHom (PowerSeries.C.comp truncPolyMap)) := by dsimp only [jet1Hom]; exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma jet1Hom_haug (π : CurveCover K C D) (z : ramSupport π) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    (c : LocalFormalChart π 𝒟_inf z) (hzW : (redToBaseCΩ π 𝒟_inf).base z.1 ∈ c.W) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (hΦ₀_comp : ∀ s : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, c.W),
      Φ₀ (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hzW).hom (((redToBaseCΩ π 𝒟_inf).appLE c.W ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ c.W) le_rfl).hom s)) = (c.Φ_C s).map (powerSeriesAug (AlgebraicClosure K)).toRingHom) :
    let Ω := AlgebraicClosure K; let L₁ := liftFromCompat₁ π 𝒟_inf hcompat1
    Spec.map (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom)) ≫ jet1Hom π z 𝒟_inf c = Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1 ≫ bcProj C ≫ (trivIso π).hom ≫ L₁.i := by
  intro Ω L₁; apply pullback.hom_ext
  · rw [Category.assoc]; dsimp only [jet1Hom]; rw [pullback.lift_fst]
    exact (firstOrder_haug_fst π z Φ₀ hΦ₀_alg L₁).trans (by simp only [Category.assoc]; rfl)
  · rw [Category.assoc]; dsimp only [jet1Hom]; rw [pullback.lift_snd, ← Category.assoc, tauInf_haug π 𝒟_inf z c hzW Φ₀ hΦ₀_comp]
    have hred_snd : ((trivIso π).hom ≫ L₁.i) ≫ pullback.snd (Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)) 𝒟_inf.C_A.str = 𝒟_inf.redIso.inv ≫ pullback.snd (reductionPoint (powerSeriesAug K)) 𝒟_inf.C_A.str := by
      have h1 := firstOrder_htriv_red π L₁
      have h2 := baseChange_redIso_inv_snd π (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1) 𝒟_inf
      dsimp only [L₁, liftFromCompat₁] at h1 ⊢
      rw [h1, Category.assoc]; exact h2
    have hrhs : (bcProj C ≫ (trivIso π).hom ≫ L₁.i) ≫ pullback.snd (Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)) 𝒟_inf.C_A.str = redToBaseCΩ π 𝒟_inf ≫ pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str := by
      calc (bcProj C ≫ (trivIso π).hom ≫ L₁.i) ≫ pullback.snd (Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)) 𝒟_inf.C_A.str
          = bcProj C ≫ ((trivIso π).hom ≫ L₁.i) ≫ pullback.snd (Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)) 𝒟_inf.C_A.str :=
              Category.assoc (bcProj C) ((trivIso π).hom ≫ L₁.i) _
        _ = bcProj C ≫ 𝒟_inf.redIso.inv ≫ pullback.snd (reductionPoint (powerSeriesAug K)) 𝒟_inf.C_A.str := congrArg (bcProj C ≫ ·) hred_snd
        _ = redToBaseCΩ π 𝒟_inf ≫ pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str := by dsimp only [redToBaseCΩ]; exact (pullback.lift_snd _ _ _).symm
    simp only [Category.assoc]; exact congrArg (Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1 ≫ ·) hrhs.symm

set_option backward.isDefEq.respectTransparency false in
/-- First-order test jet on `liftFromCompat₁ π 𝒟_inf hcompat1` coming from a local formal chart `c`. -/
def mkFirstOrderTestJet₁ (π : CurveCover K C D) (z : ramSupport π) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    (c : LocalFormalChart π 𝒟_inf z) (hzW : (redToBaseCΩ π 𝒟_inf).base z.1 ∈ c.W) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (hΦ₀_comp : ∀ s : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, c.W),
      Φ₀ (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hzW).hom (((redToBaseCΩ π 𝒟_inf).appLE c.W ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ c.W) le_rfl).hom s)) = (c.Φ_C s).map (powerSeriesAug (AlgebraicClosure K)).toRingHom) :
    FirstOrderTestJet π z (liftFromCompat₁ π 𝒟_inf hcompat1) Φ₀ :=
  let haug := jet1Hom_haug π z 𝒟_inf hcompat1 c hzW Φ₀ hΦ₀_alg hΦ₀_comp
  ⟨jet1Hom π z 𝒟_inf c, firstOrder_pt_of_aug π z Φ₀ (L := liftFromCompat₁ π 𝒟_inf hcompat1) (jet1Hom π z 𝒟_inf c) haug, jet1Hom_hstr π z 𝒟_inf hcompat1 c, haug⟩

set_option backward.isDefEq.respectTransparency false in
lemma mkFirstOrderTestJet₁_snd (π : CurveCover K C D) (z : ramSupport π) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    (c : LocalFormalChart π 𝒟_inf z) (hzW : (redToBaseCΩ π 𝒟_inf).base z.1 ∈ c.W) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (hΦ₀_comp : ∀ s : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, c.W),
      Φ₀ (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hzW).hom (((redToBaseCΩ π 𝒟_inf).appLE c.W ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ c.W) le_rfl).hom s)) = (c.Φ_C s).map (powerSeriesAug (AlgebraicClosure K)).toRingHom) :
    (mkFirstOrderTestJet₁ π z 𝒟_inf hcompat1 c hzW Φ₀ hΦ₀_alg hΦ₀_comp).σ ≫ pullback.snd (Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)) 𝒟_inf.C_A.str = tauInf π 𝒟_inf z c ≫ pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str := by
  dsimp only [mkFirstOrderTestJet₁, jet1Hom]; exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Underlying scheme morphism `Spec (Ω[t]/(t²))⟦u⟧ ⟶ C_{K[t]/(t²)}` for `mkFirstOrderTestJet₀`. -/
def jet0Hom (π : CurveCover K C D) (z : ramSupport π) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc) :
    Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ (Deformation.constCurve C (TruncPoly K 1)).toScheme :=
  let Ω := AlgebraicClosure K; let Φ_0_CΩ := (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1))).comp Φ₀
  let σ₀_toC : Spec (.of (PowerSeries (TruncPoly Ω 1))) ⟶ C.toScheme := Spec.map (CommRingCat.ofHom Φ_0_CΩ) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1 ≫ bcProj C
  pullback.lift (Spec.map (CommRingCat.ofHom (PowerSeries.C.comp truncPolyMap))) σ₀_toC (by
    have hbc : bcProj C ≫ C.str = (C.baseChange Ω).str ≫ baseSpecMap K Ω := (pullback.condition (f := baseSpecMap K Ω) (g := C.str)).symm
    dsimp only [σ₀_toC, SmoothCurve.toRelativeSmoothCurve]; rw [Category.assoc, Category.assoc, hbc, ← Category.assoc (Spec.map (CommRingCat.ofHom Φ_0_CΩ)), ← Category.assoc _ (C.baseChange Ω).str,
      fromSpecStalk_comp_str (C.baseChange Ω) z.1 Φ_0_CΩ (PowerSeries.C.comp (algebraMap Ω (TruncPoly Ω 1))) (fun a => by dsimp only [Φ_0_CΩ]; rw [RingHom.comp_apply, hΦ₀_alg a, PowerSeries.map_C]; rfl)]
    simp only [baseSpecMap, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun x => congrArg PowerSeries.C ?_
    change truncPolyMap (algebraMap K (TruncPoly K 1) x) = algebraMap Ω (TruncPoly Ω 1) (algebraMap K Ω x)
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) (TruncPoly K 1), IsScalarTower.algebraMap_apply Ω (Polynomial Ω) (TruncPoly Ω 1),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, Polynomial.algebraMap_eq, Polynomial.algebraMap_eq]
    dsimp only [truncPolyMap]; rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C])

set_option backward.isDefEq.respectTransparency false in
lemma jet0Hom_hstr (π : CurveCover K C D) (z : ramSupport π) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc) :
    jet0Hom π z Φ₀ hΦ₀_alg ≫ (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))).𝒟'.C_A.str = Spec.map (CommRingCat.ofHom (PowerSeries.C.comp truncPolyMap)) := by dsimp only [jet0Hom]; exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma jet0Hom_haug (π : CurveCover K C D) (z : ramSupport π) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc) :
    let Ω := AlgebraicClosure K; let L₀ := zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))
    Spec.map (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom)) ≫ jet0Hom π z Φ₀ hΦ₀_alg = Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1 ≫ bcProj C ≫ (trivIso π).hom ≫ L₀.i := by
  intro Ω L₀; let Φ_0_CΩ := (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1))).comp Φ₀; apply pullback.hom_ext
  · rw [Category.assoc]; dsimp only [jet0Hom]; rw [pullback.lift_fst]
    exact (firstOrder_haug_fst π z Φ₀ hΦ₀_alg L₀).trans (by simp only [Category.assoc]; rfl)
  · rw [Category.assoc]; dsimp only [jet0Hom]
    rw [pullback.lift_snd, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
      show CommRingCat.ofHom Φ_0_CΩ ≫ CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom) = CommRingCat.ofHom Φ₀ from
        CommRingCat.hom_ext (RingHom.ext fun x => PowerSeries.ext fun n => by
          change PowerSeries.coeff n (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom (Φ_0_CΩ x)) = PowerSeries.coeff n (Φ₀ x)
          dsimp only [Φ_0_CΩ]; rw [RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, (TruncPoly.aug (k := Ω) 1).commutes, Algebra.algebraMap_self, RingHom.id_apply])]
    have hred0 : (trivIso π).hom ≫ L₀.i ≫ pullback.snd (baseSpecMap K (TruncPoly K 1)) C.toRelativeSmoothCurve.str = 𝟙 C.toScheme := by
      dsimp only [SmoothCurve.toRelativeSmoothCurve]; rw [← Category.assoc (trivIso π).hom L₀.i, firstOrder_htriv_red π L₀, Category.assoc L₀.𝒟'.redIso.inv]; exact L₀.𝒟'.redIso.inv_hom_id
    have hrhs0 : bcProj C ≫ (trivIso π).hom ≫ L₀.i ≫ pullback.snd (baseSpecMap K (TruncPoly K 1)) C.toRelativeSmoothCurve.str = bcProj C := by rw [hred0, Category.comp_id]
    simp only [Category.assoc]; exact congrArg (Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1 ≫ ·) hrhs0.symm

set_option backward.isDefEq.respectTransparency false in
/-- Trivial zero first-order test jet on `zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))`. -/
def mkFirstOrderTestJet₀ (π : CurveCover K C D) (z : ramSupport π) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc) :
    FirstOrderTestJet π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))) Φ₀ :=
  let haug := jet0Hom_haug π z Φ₀ hΦ₀_alg
  ⟨jet0Hom π z Φ₀ hΦ₀_alg, firstOrder_pt_of_aug π z Φ₀ (L := zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))) (jet0Hom π z Φ₀ hΦ₀_alg) haug, jet0Hom_hstr π z Φ₀ hΦ₀_alg, haug⟩

set_option backward.isDefEq.respectTransparency false in
lemma mkFirstOrderTestJet₀_snd (π : CurveCover K C D) (z : ramSupport π) (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc) :
    (mkFirstOrderTestJet₀ π z Φ₀ hΦ₀_alg).σ ≫ Deformation.constCurveToCurve C (TruncPoly K 1) =
      Spec.map (CommRingCat.ofHom ((PowerSeries.map (algebraMap (AlgebraicClosure K) (TruncPoly (AlgebraicClosure K) 1))).comp Φ₀)) ≫ (C.baseChange (AlgebraicClosure K)).toScheme.fromSpecStalk z.1 ≫ bcProj C := by
  dsimp only [mkFirstOrderTestJet₀, jet0Hom]; exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Lift of a stalk element of `𝒪_{𝒟₀}` at `x_K` to the stalk of the underlying type presheaf. -/
def toUndB (π : CurveCover K C D) (z : ramSupport π) (b : ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z))) :
    TopCat.Presheaf.stalk (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf) (ptX_K π z) :=
  toUndAbs (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf (ptX_K π z) b

set_option backward.isDefEq.respectTransparency false in
lemma toUndB_germ (π : CurveCover K C D) (z : ramSupport π) (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U) (s : (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj.obj (op U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    toUndB π z ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s) = TopCat.Presheaf.germ (underlyingPresheaf J B_tot) U (ptX_K π z) hx s := by
  dsimp only [toUndB]; exact toUndAbs_germ (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf (ptX_K π z) U hx s

set_option backward.isDefEq.respectTransparency false in
/-- Lifted formal value on `𝒪_{𝒟₀, x}` along a test jet `σ` via `presentationStalkSection`. -/
def liftValB (π : CurveCover K C D) (z : ramSupport π) {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (σ : Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) = ptX_K π z)
    (b : ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z))) : PowerSeries (TruncPoly (AlgebraicClosure K) 1) := liftValAbs L (ptX_K π z) σ hpt b

set_option backward.isDefEq.respectTransparency false in
lemma freeLift_var_eq (π : CurveCover K C D) (z : ramSupport π) {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (σ : Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) = ptX_K π z)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U) (s : (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj.obj (op U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)
    freeLiftPhi σ hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s)) =
      liftValB π z σ hpt ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s) := by dsimp only [freeLiftPhi, liftValB]; exact freeLift_var_abs L (ptX_K π z) σ hpt U hx s

set_option backward.isDefEq.respectTransparency false in
lemma freeLift_coeff_eq (π : CurveCover K C D) (z : ramSupport π) {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (σ : Spec (.of (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) ⟶ L.𝒟'.C_A.toScheme) (hpt : L.toSolution.baseIso.inv (σ.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1)))) = ptX_K π z)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U) (c_sec : (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)).obj.obj (op U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)
    freeLiftPhi σ hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom ((presCoeff R₂ (underlyingPresheaf J B_tot)).hom.app (op U) c_sec)) =
      solStalkPhi σ hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U (ptX_K π z) hx).hom ((L.toSolution.toAlgebraExtension.base.hom.app (op U)).hom c_sec)) := by dsimp only [freeLiftPhi, solStalkPhi]; exact freeLift_coeff_abs L (ptX_K π z) σ hpt U hx c_sec

set_option backward.isDefEq.respectTransparency false in
lemma aug_liftVal_eq (π : CurveCover K C D) (z : ramSupport π) {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀] (j : FirstOrderTestJet π z L Φ₀)
    (b : ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z))) :
    let Ω := AlgebraicClosure K; let f_XtoRz : (triv𝒟₀ π).C_A.toScheme.presheaf.stalk (ptX_K π z) →+* (C.baseChange Ω).toScheme.presheaf.stalk z.1 := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom (liftValB π z j.σ j.hpt b) = Φ₀ (f_XtoRz b) := by
  let Ω := AlgebraicClosure K; let _ : IsLocalHom (TruncPoly.aug (k := Ω) 1).toRingHom := ⟨fun _ h => TruncPoly.isUnit_of_aug_ne_zero 1 _ h.ne_zero⟩
  let _ : IsLocalHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom) := isLocalHom_powerSeriesMap_of_isLocalHom _; let _ : IsLocalHom (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom)).hom := isLocalHom_powerSeriesMap_of_isLocalHom _
  have h_pt_red : ((Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1) ≫ (bcProj C ≫ (trivIso π).hom)).base (IsLocalRing.closedPoint (PowerSeries Ω)) = ptX_K π z := by
    dsimp only [ptX_K, ptZ_K]; simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply]
    exact congrArg (trivIso π).hom.base (congrArg (bcProj C).base ((congrArg ((C.baseChange Ω).toScheme.fromSpecStalk z.1).base (AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom Φ₀))).trans (C.baseChange Ω).toScheme.fromSpecStalk_closedPoint))
  have haug_abs : Spec.map (CommRingCat.ofHom (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom)) ≫ j.σ = (Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1) ≫ (bcProj C ≫ (trivIso π).hom) ≫ L.i := by
    simp only [Category.assoc]; exact j.haug
  exact (aug_liftVal_abs L (ptX_K π z) (PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom) (bcProj C ≫ (trivIso π).hom) (Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1) h_pt_red j.σ j.hpt haug_abs b).trans (redStalk_to_Φ₀ π z Φ₀ h_pt_red b)

set_option backward.isDefEq.respectTransparency false in
/-- Canonical stalk differential class in `(stalkTotXΩ π z).obj (trivSeqComp π).X₂` attached to `b`. -/
def tdX₂B (π : CurveCover K C D) (z : ramSupport π) (b : ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z))) : (stalkTotXΩ π z).obj (trivSeqComp π).X₂ :=
  let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds (ptX_K π z))) := Classical.decEq _; unitXΩ π z _ (tdX₂StalkAbs (trivH₀ π) (trivJ₀ K D) (ptX_K π z) b)

set_option backward.isDefEq.respectTransparency false in
lemma tdX₂_germ_eq (π : CurveCover K C D) (z : ramSupport π) (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U) (s : (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj.obj (op U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D); let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
    unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s))) =
      tdX₂B π z ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s) := by
  let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds (ptX_K π z))) := Classical.decEq _; dsimp only [tdX₂B]; exact congrArg (unitXΩ π z _) (tdX₂_germ_stalk_abs (trivH₀ π) (trivJ₀ K D) (ptX_K π z) U hx s)
end
end FirstOrderJets
end SimplyBranched.Deformation
