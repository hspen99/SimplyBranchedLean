/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgTwistNakayama

/-!
# Twist lifting and compatible two-term presentations

This module provides:
* `pullback_sectionsEquivTop_lift`, `exists_liftTwistHom`, and `exists_liftBiprodTwistHom`:
  `H¹`-vanishing lifting of twist morphisms across `truncProjImm D n`.
* `CompatModuleSeq`, `TwistPresentationSeq`, `nonempty_liftTwistPresentationSeq`,
  `liftTwistPresentationSeq`, and the concrete sequences `coverModuleSeq sys` (`𝒜_n`) and
  `dualCoverModuleSeq sys` (`ℬ_n`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section TwistLift

/-- Generic lifting of a section morphism out of `schemeUnit` along any scheme morphism `π`. -/
theorem pullback_sectionsEquivTop_lift_aux {X₀ X₁ : Scheme.{u}} (π : X₀ ⟶ X₁) (M : X₁.Modules)
    {s₀ : schemeUnit X₀ ⟶ (Scheme.Modules.pullback π).obj M}
    (σ₁ : Γ(M, ⊤))
    (hσ₁ : (((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M).app ⊤).hom σ₁ =
      sectionsEquivTop ((Scheme.Modules.pullback π).obj M) s₀) :
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso π.toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback π).map ((sectionsEquivTop M).symm σ₁) =
      s₀ := by
  let s₁ : schemeUnit X₁ ⟶ M := (sectionsEquivTop M).symm σ₁
  apply (sectionsEquivTop ((Scheme.Modules.pullback π).obj M)).injective
  change (((Scheme.Modules.pullback π).map s₁).val.app (op ⊤)).hom
      (((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso π.toLRSHom.toShHom).inv.val.app
        (op ⊤)).hom (1 : Γ(X₀, ⊤))) =
    sectionsEquivTop ((Scheme.Modules.pullback π).obj M) s₀
  have hinv1 : ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso π.toLRSHom.toShHom).inv.val.app
      (op ⊤)).hom (1 : Γ(X₀, ⊤)) =
      Stacks.RingedSpace.pullbackUnit π.toLRSHom.toShHom (schemeUnit X₁)
        (op ⊤) (1 : Γ(X₁, ⊤)) := by
    have hadj : ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso π.toLRSHom.toShHom).hom.val.app
        (op ⊤)).hom (Stacks.RingedSpace.pullbackUnit π.toLRSHom.toShHom
          (schemeUnit X₁) (op ⊤) (1 : Γ(X₁, ⊤))) = (1 : Γ(X₀, ⊤)) := by
      have h1 := (SheafOfModules.pullbackPushforwardAdjunction
        (RingedSpaceModuleAdjunction.structureSheafHom π.toLRSHom.toShHom)).homEquiv_unit
        (f := SheafOfModules.pullbackObjUnitToUnit
          (RingedSpaceModuleAdjunction.structureSheafHom π.toLRSHom.toShHom))
      rw [SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit] at h1
      exact (congrArg (fun φ => (φ.val.app (op ⊤)).hom (1 : Γ(X₁, ⊤))) h1).symm.trans
        (map_one (π.app ⊤).hom)
    have hinj := congrArg (fun z =>
      ((RingedSpaceModuleAdjunction.modulePullbackObjUnitIso π.toLRSHom.toShHom).inv.val.app
        (op ⊤)).hom z) hadj
    have hid2 := congrArg (fun f => (f.val.app (op ⊤)).hom
        (Stacks.RingedSpace.pullbackUnit π.toLRSHom.toShHom (schemeUnit X₁)
          (op ⊤) (1 : Γ(X₁, ⊤))))
      (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso π.toLRSHom.toShHom).hom_inv_id
    exact hinj.symm.trans hid2
  rw [hinv1]
  have hnat : Stacks.RingedSpace.pullbackUnit π.toLRSHom.toShHom M (op ⊤)
        ((s₁.val.app (op ⊤)).hom (1 : Γ(X₁, ⊤))) =
      (((Scheme.Modules.pullback π).map s₁).val.app (op ⊤)).hom
        (Stacks.RingedSpace.pullbackUnit π.toLRSHom.toShHom
          (schemeUnit X₁) (op ⊤) (1 : Γ(X₁, ⊤))) :=
    congrArg (fun φ => (φ.val.app (op ⊤)).hom (1 : Γ(X₁, ⊤)))
      ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
        π.toLRSHom.toShHom).unit.naturality s₁)
  rw [← hnat]
  have hs1 : (s₁.val.app (op ⊤)).hom (1 : Γ(X₁, ⊤)) = σ₁ :=
    (sectionsEquivTop M).apply_symm_apply σ₁
  rw [hs1]
  exact hσ₁

/-- Generic categorical chase for `exists_liftTwistHom_aux`. -/
theorem lift_twist_chase {C : Type*} [Category C]
    {A₀ B₀ U A₁ B₁ : C}
    (eA : A₁ ≅ A₀) (eB : B₁ ≅ B₀) (eU : A₁ ≅ U) (eU0 : A₀ ≅ U)
    (hU0 : eU0 = eA.symm ≪≫ eU)
    (m₁ : A₁ ⟶ B₁) (m₀ : A₀ ⟶ B₀) (f₀' : A₀ ⟶ B₀) (s₀ : U ⟶ B₁)
    (hnat : m₁ ≫ eB.hom = eA.hom ≫ m₀)
    (hs₀ : s₀ = eU0.inv ≫ f₀' ≫ eB.inv)
    (hmap : m₁ = eU.hom ≫ s₀) :
    m₀ = f₀' := by
  subst hU0 hs₀
  have h1 : m₀ = eA.inv ≫ m₁ ≫ eB.hom := (Iso.eq_inv_comp eA).mpr hnat.symm
  rw [h1, hmap]
  simp [Category.assoc]

/-- Generic lifting of a morphism along `π : X₀ ⟶ X₁` using `H¹`-vanishing data `hsurj`. -/
theorem exists_liftTwistHom_aux {X₀ X₁ : Scheme.{u}} (π : X₀ ⟶ X₁)
    (L₁ L₁_neg G₁ : X₁.Modules) (L₀_neg G₀ : X₀.Modules)
    [Stacks.Ample.IsInvertibleModule X₁ L₁]
    (eUnit₁ : schemeTensor L₁_neg L₁ ≅ schemeUnit X₁)
    (eL : (Scheme.Modules.pullback π).obj L₁_neg ≅ L₀_neg)
    (eG : (Scheme.Modules.pullback π).obj G₁ ≅ G₀)
    (hsurj : Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app
        (schemeTensor G₁ L₁)).app ⊤).hom)
    (f₀ : L₀_neg ⟶ G₀) :
    ∃ f₁ : L₁_neg ⟶ G₁, eL.inv ≫ (Scheme.Modules.pullback π).map f₁ ≫ eG.hom = f₀ := by
  have _ : Stacks.Ample.IsInvertibleModule X₀ ((Scheme.Modules.pullback π).obj L₁) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback π L₁
  let tens₁ : X₁.Modules ⥤ X₁.Modules :=
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X₁.toRingedSpace.presheaf, X₁.toRingedSpace.IsSheaf⟩).flip.obj L₁
  let tens₀ : X₀.Modules ⥤ X₀.Modules :=
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X₀.toRingedSpace.presheaf, X₀.toRingedSpace.IsSheaf⟩).flip.obj
        ((Scheme.Modules.pullback π).obj L₁)
  have _ : tens₁.IsEquivalence :=
    Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X₁ L₁
  have _ : tens₀.IsEquivalence :=
    Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X₀
      ((Scheme.Modules.pullback π).obj L₁)
  let eU : (Scheme.Modules.pullback π).obj (tens₁.obj L₁_neg) ≅ schemeUnit X₀ :=
    (Scheme.Modules.pullback π).mapIso eUnit₁ ≪≫
      RingedSpaceModuleAdjunction.modulePullbackObjUnitIso π.toLRSHom.toShHom
  let isoUnit₀ : tens₀.obj ((Scheme.Modules.pullback π).obj L₁_neg) ≅ schemeUnit X₀ :=
    (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso π L₁_neg L₁).symm ≪≫ eU
  let f₀' : (Scheme.Modules.pullback π).obj L₁_neg ⟶ (Scheme.Modules.pullback π).obj G₁ :=
    eL.hom ≫ f₀ ≫ eG.inv
  let s₀ : schemeUnit X₀ ⟶ (Scheme.Modules.pullback π).obj (tens₁.obj G₁) :=
    isoUnit₀.inv ≫ tens₀.map f₀' ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso π G₁ L₁).inv
  obtain ⟨σ₁, hσ₁⟩ := hsurj (sectionsEquivTop ((Scheme.Modules.pullback π).obj (tens₁.obj G₁)) s₀)
  let s₁ : schemeUnit X₁ ⟶ tens₁.obj G₁ :=
    (sectionsEquivTop (tens₁.obj G₁)).symm σ₁
  have hs_compat : (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
      π.toLRSHom.toShHom).inv ≫ (Scheme.Modules.pullback π).map s₁ = s₀ :=
    pullback_sectionsEquivTop_lift_aux π (tens₁.obj G₁) σ₁ hσ₁
  let f₁ : L₁_neg ⟶ G₁ := tens₁.preimage (eUnit₁.hom ≫ s₁)
  refine ⟨f₁, ?_⟩
  have hm1 : (Scheme.Modules.pullback π).map (tens₁.map f₁) = eU.hom ≫ s₀ := by
    have hs1' : (Scheme.Modules.pullback π).map s₁ =
        (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso π.toLRSHom.toShHom).hom ≫ s₀ :=
      (Iso.inv_comp_eq _).mp hs_compat
    rw [tens₁.map_preimage, Functor.map_comp, hs1']
    rfl
  have hf1_eq : tens₀.map ((Scheme.Modules.pullback π).map f₁) = tens₀.map f₀' :=
    lift_twist_chase
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso π L₁_neg L₁)
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso π G₁ L₁)
      eU isoUnit₀ rfl _ _ _ s₀
      (pullbackTensorIso_naturality_left π L₁ f₁) rfl hm1
  have hpf : (Scheme.Modules.pullback π).map f₁ = f₀' := tens₀.map_injective hf1_eq
  rw [hpf]
  simp [f₀', Category.assoc]

/-- Lifting a morphism `twistAt D hproj (TruncPoly k n) (-m) ⟶ G₀` along `truncProjImm D n`
when `H¹(D, (truncAugImm D (n + 1))^* (G₁ ⊗ twistAt (n + 1) m)) = 0`. -/
theorem exists_liftTwistHom {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (n : ℕ) (m : ℤ)
    {G₁ : (constCurve D (TruncPoly k (n + 1))).toScheme.Modules}
    {G₀ : (constCurve D (TruncPoly k n)).toScheme.Modules}
    (hG₁ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} G₁)
    (e : (Scheme.Modules.pullback (truncProjImm D n)).obj G₁ ≅ G₀)
    (hH1 : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      ((Scheme.Modules.pullback (truncAugImm D (n + 1))).obj
        (schemeTensor G₁ (twistAt D hproj (TruncPoly k (n + 1)) m)))))
    (f₀ : twistAt D hproj (TruncPoly k n) (-m) ⟶ G₀) :
    ∃ f₁ : twistAt D hproj (TruncPoly k (n + 1)) (-m) ⟶ G₁,
      (twistAtPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) (-m)).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map f₁ ≫ e.hom = f₀ := by
  let X₁ := (constCurve D (TruncPoly k (n + 1))).toScheme
  let L₁ := twistAt D hproj (TruncPoly k (n + 1)) m
  let L₁_neg := twistAt D hproj (TruncPoly k (n + 1)) (-m)
  have _ : Stacks.Ample.IsInvertibleModule X₁ L₁ :=
    isInvertibleModule_twistAt D hproj (TruncPoly k (n + 1)) m
  let eUnit₁ : schemeTensor L₁_neg L₁ ≅ schemeUnit X₁ :=
    twistAtTensorIso D hproj (TruncPoly k (n + 1)) (-m) m ≪≫
      (Scheme.Modules.pullback (constCurveToCurve D (TruncPoly k (n + 1)))).mapIso
        (eqToIso (by ring_nf : twistBase D hproj (-m + m) = twistBase D hproj 0)) ≪≫
      twistAtZeroIso D hproj (TruncPoly k (n + 1))
  have hTens_flf : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (schemeTensor G₁ L₁) :=
    isFiniteLocallyFree_schemeTensor_rank_one G₁ L₁ hG₁
      (isFiniteLocallyFreeOfRank_twistAt D hproj (TruncPoly k (n + 1)) m)
  have _ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (schemeTensor G₁ L₁) := hTens_flf
  have hTens_lf : SheafOfModules.IsLocallyFree.{u, u, u} (schemeTensor G₁ L₁) :=
    Stacks.FiniteLocallyFree.instIsLocallyFree (schemeTensor G₁ L₁)
  exact exists_liftTwistHom_aux (truncProjImm D n) L₁ L₁_neg G₁ _ G₀ eUnit₁
    (twistAtPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) (-m)) e
    (surjective_pullbackUnit_appTop_of_isZero_H1 D n (schemeTensor G₁ L₁) hTens_lf hH1) f₀

/-- Pulling back a finite biproduct of twists `biproductMod r (twistAt A' m)` along
`constCurveProj D φ`. -/
def twistAtBiprodPullbackIso {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {A' A : Type u}
    [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A)
    (r : ℕ) (m : ℤ) :
    (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).obj
        (biproductMod r (twistAt D hproj A' m)) ≅
      biproductMod r (twistAt D hproj A m) :=
  pullbackBiprodIso (CompatibleFormalSystem.constCurveProj D φ) r (twistAt D hproj A' m) ≪≫
    biproduct.mapIso (fun _ => twistAtPullbackIso D hproj φ m)

/-- Generic lifting compatibility for finite biproduct desc maps under an additive functor. -/
theorem biproduct_lift_compat {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] {r : ℕ} {L₁ G₁ : C} {L₀ G₀ : D}
    (eL : F.obj L₁ ≅ L₀) (eG : F.obj G₁ ≅ G₀)
    (g : Fin r → (L₁ ⟶ G₁)) (f₀ : biproduct (fun _ : Fin r => L₀) ⟶ G₀)
    (hg : ∀ i : Fin r, eL.inv ≫ F.map (g i) ≫ eG.hom =
      biproduct.ι (fun _ : Fin r => L₀) i ≫ f₀) :
    (F.mapBiproduct (fun _ : Fin r => L₁) ≪≫
        biproduct.mapIso (fun _ => eL)).inv ≫
      F.map (biproduct.desc g) ≫ eG.hom = f₀ := by
  apply biproduct.hom_ext'
  intro i
  rw [← hg i]
  have hcomp : (biproduct.desc fun j => F.map (biproduct.ι (fun _ : Fin r => L₁) j)) ≫
      F.map (biproduct.desc g) =
      biproduct.desc fun j => F.map (g j) := by
    apply biproduct.hom_ext'
    intro j
    rw [biproduct.ι_desc_assoc, biproduct.ι_desc, ← F.map_comp, biproduct.ι_desc]
  simp only [Iso.trans_inv, biproduct.mapIso_inv, Functor.mapBiproduct_inv, Category.assoc]
  rw [← Category.assoc (biproduct.desc fun j => F.map _), hcomp]
  simp only [biproduct.ι_map_assoc, biproduct.ι_desc_assoc]

/-- Generic biproduct lifting helper along an arbitrary morphism `π : X₀ ⟶ X₁`. -/
theorem exists_liftBiprodTwistHom_aux {X₀ X₁ : Scheme.{u}} (π : X₀ ⟶ X₁) (r : ℕ)
    (L₁ G₁ : X₁.Modules) (L₀ G₀ : X₀.Modules)
    (eL : (Scheme.Modules.pullback π).obj L₁ ≅ L₀)
    (eG : (Scheme.Modules.pullback π).obj G₁ ≅ G₀)
    (hlift : ∀ (f₀' : L₀ ⟶ G₀),
      ∃ f₁' : L₁ ⟶ G₁, eL.inv ≫ (Scheme.Modules.pullback π).map f₁' ≫ eG.hom = f₀')
    (f₀ : biproductMod r L₀ ⟶ G₀) :
    ∃ f₁ : biproductMod r L₁ ⟶ G₁,
      (pullbackBiprodIso π r L₁ ≪≫ biproduct.mapIso (fun _ => eL)).inv ≫
        (Scheme.Modules.pullback π).map f₁ ≫ eG.hom = f₀ := by
  have hcomp : ∀ i : Fin r, ∃ g : L₁ ⟶ G₁,
      eL.inv ≫ (Scheme.Modules.pullback π).map g ≫ eG.hom =
        biproduct.ι (fun _ : Fin r => L₀) i ≫ f₀ :=
    fun i => hlift (biproduct.ι (fun _ : Fin r => L₀) i ≫ f₀)
  choose g hg using hcomp
  refine ⟨biproduct.desc g, ?_⟩
  have _ : (Scheme.Modules.pullback π).Additive := pullback_additive π
  exact biproduct_lift_compat (Scheme.Modules.pullback π) eL eG g f₀ hg

/-- Lifting a morphism `biproductMod r (twistAt A_n (-m)) ⟶ G₀` along `truncProjImm D n`. -/
theorem exists_liftBiprodTwistHom {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (n : ℕ) (r : ℕ) (m : ℤ)
    {G₁ : (constCurve D (TruncPoly k (n + 1))).toScheme.Modules}
    {G₀ : (constCurve D (TruncPoly k n)).toScheme.Modules}
    (hG₁ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} G₁)
    (e : (Scheme.Modules.pullback (truncProjImm D n)).obj G₁ ≅ G₀)
    (hH1 : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      ((Scheme.Modules.pullback (truncAugImm D (n + 1))).obj
        (schemeTensor G₁ (twistAt D hproj (TruncPoly k (n + 1)) m)))))
    (f₀ : biproductMod r (twistAt D hproj (TruncPoly k n) (-m)) ⟶ G₀) :
    ∃ f₁ : biproductMod r (twistAt D hproj (TruncPoly k (n + 1)) (-m)) ⟶ G₁,
      (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r (-m)).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map f₁ ≫ e.hom = f₀ :=
  exists_liftBiprodTwistHom_aux (truncProjImm D n) r _ G₁ _ G₀
    (twistAtPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) (-m)) e
    (fun g₀ => exists_liftTwistHom D hproj n m hG₁ e hH1 g₀) f₀

end TwistLift

section TwistPresentationSequence

/-- A compatible inverse system of finite locally free sheaves of rank `r` over
`D_n := constCurve D (TruncPoly k n)` reducing to `atZero` on `D`. -/
structure CompatModuleSeq {k : Type u} [Field k] (D : SmoothCurve k) (r : ℕ) where
  /-- Module sheaf at level `n`. -/
  atLevel : ∀ n : ℕ, (constCurve D (TruncPoly k n)).toScheme.Modules
  /-- Underlying rank-`r` finite locally free sheaf on `D`. -/
  atZero : D.toScheme.Modules
  /-- Finite local freeness of rank `r` at every level `n`. -/
  rank : ∀ n : ℕ, SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (atLevel n) r
  /-- Finite local freeness of rank `r` on `D`. -/
  rankZero : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} atZero r
  /-- Compatibility isomorphism along `truncProjImm D n`. -/
  projIso : ∀ n : ℕ, (Scheme.Modules.pullback (truncProjImm D n)).obj (atLevel (n + 1)) ≅
    atLevel n
  /-- Identification on `D` at level `0`. -/
  zeroIso : (Scheme.Modules.pullback (truncAugImm D 0)).obj (atLevel 0) ≅ atZero

/-- Derived identification `(truncAugImm D n)^* (G.atLevel n) ≅ G.atZero` for every `n : ℕ`. -/
def CompatModuleSeq.augIso {k : Type u} [Field k] {D : SmoothCurve k} {r : ℕ}
    (G : CompatModuleSeq D r) :
    ∀ n : ℕ, (Scheme.Modules.pullback (truncAugImm D n)).obj (G.atLevel n) ≅ G.atZero
  | 0 => G.zeroIso
  | n + 1 =>
    (Scheme.Modules.pullbackCongr (truncAugImm_comp_truncProjImm D n).symm).app
        (G.atLevel (n + 1)) ≪≫
      (Scheme.Modules.pullbackComp (truncAugImm D n) (truncProjImm D n)).symm.app
        (G.atLevel (n + 1)) ≪≫
      (Scheme.Modules.pullback (truncAugImm D n)).mapIso (G.projIso n) ≪≫
      G.augIso n

/-- A compatible sequence of two-term free-twist presentations
`F₂_n --d_n--> F₁_n --p₁_n--> G.atLevel n ⟶ 0` with `H¹`-vanishing at level `0`. -/
structure TwistPresentationSeq {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {r : ℕ} (G : CompatModuleSeq D r) where
  /-- First twist degree (`≥ 0`). -/
  m₁ : ℤ
  /-- Second twist degree (`≥ m₁`). -/
  m₂ : ℤ
  /-- First biproduct rank. -/
  r₁ : ℕ
  /-- Second biproduct rank. -/
  r₂ : ℕ
  hm₁ : 0 ≤ m₁
  hm₁₂ : m₁ ≤ m₂
  /-- Base level surjection `F₁_base ⟶ G.atZero`. -/
  p₁Base : biproductMod r₁ (twistBase D hproj (-m₁)) ⟶ G.atZero
  epi_p₁Base : Epi p₁Base
  /-- Base level surjection `F₂_base ⟶ kernel p₁Base`. -/
  p₂Base : biproductMod r₂ (twistBase D hproj (-m₂)) ⟶ kernel p₁Base
  epi_p₂Base : Epi p₂Base
  /-- `H¹(D, G.atZero(m₁)) = 0`. -/
  hH1_G : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1 (schemeTensor G.atZero (twistBase D hproj m₁)))
  /-- `H¹(D, (kernel p₁Base)(m₂)) = 0`. -/
  hH1_K : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
    (schemeTensor (kernel p₁Base) (twistBase D hproj m₂)))
  /-- `H¹(D, 𝒪(m₂ - m₁)) = 0`. -/
  hH1_twist : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1 (twistBase D hproj (m₂ - m₁)))
  /-- Level-`n` surjection `F₁_n ⟶ G.atLevel n`. -/
  p₁ : ∀ n : ℕ, biproductMod r₁ (twistAt D hproj (TruncPoly k n) (-m₁)) ⟶ G.atLevel n
  epi_p₁ : ∀ n : ℕ, Epi (p₁ n)
  /-- Level-`n` finite locally freeness of `kernel (p₁ n)`. -/
  K_flf : ∀ n : ℕ, SheafOfModules.IsFiniteLocallyFree.{u, u, u} (kernel (p₁ n))
  /-- Level-`n` surjection `F₂_n ⟶ kernel (p₁ n)`. -/
  p₂ : ∀ n : ℕ, biproductMod r₂ (twistAt D hproj (TruncPoly k n) (-m₂)) ⟶ kernel (p₁ n)
  epi_p₂ : ∀ n : ℕ, Epi (p₂ n)
  /-- Compatibility of `p₁` across `truncProjImm D n`. -/
  p₁_compat : ∀ n : ℕ,
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r₁ (-m₁)).inv ≫
      (Scheme.Modules.pullback (truncProjImm D n)).map (p₁ (n + 1)) ≫ (G.projIso n).hom = p₁ n
  /-- Pullback compatibility of `kernel (p₁ n)` across `truncProjImm D n`. -/
  K_projIso : ∀ n : ℕ,
    (Scheme.Modules.pullback (truncProjImm D n)).obj (kernel (p₁ (n + 1))) ≅ kernel (p₁ n)
  /-- `K_projIso` intertwines `kernel.ι`. -/
  K_projIso_ι : ∀ n : ℕ,
    (K_projIso n).inv ≫ (Scheme.Modules.pullback (truncProjImm D n)).map (kernel.ι (p₁ (n + 1))) ≫
      (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r₁ (-m₁)).hom =
      kernel.ι (p₁ n)
  /-- Compatibility of `p₂` across `truncProjImm D n`. -/
  p₂_compat : ∀ n : ℕ,
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r₂ (-m₂)).inv ≫
      (Scheme.Modules.pullback (truncProjImm D n)).map (p₂ (n + 1)) ≫ (K_projIso n).hom = p₂ n

/-- Presentation morphism `d n := p₂ n ≫ kernel.ι (p₁ n)` at level `n`. -/
def TwistPresentationSeq.d {k : Type u} [Field k] {D : SmoothCurve k}
    {hproj : Stacks.HProjective.IsHProjective D.str} {r : ℕ} {G : CompatModuleSeq D r}
    (T : TwistPresentationSeq D hproj G) (n : ℕ) :
    biproductMod T.r₂ (twistAt D hproj (TruncPoly k n) (-T.m₂)) ⟶
      biproductMod T.r₁ (twistAt D hproj (TruncPoly k n) (-T.m₁)) :=
  T.p₂ n ≫ kernel.ι (T.p₁ n)

/-- Compatibility of `T.d` along `truncProjImm D n`. -/
theorem TwistPresentationSeq.d_compat {k : Type u} [Field k] {D : SmoothCurve k}
    {hproj : Stacks.HProjective.IsHProjective D.str} {r : ℕ} {G : CompatModuleSeq D r}
    (T : TwistPresentationSeq D hproj G) (n : ℕ) :
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) T.r₂ (-T.m₂)).inv ≫
      (Scheme.Modules.pullback (truncProjImm D n)).map (T.d (n + 1)) ≫
      (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) T.r₁ (-T.m₁)).hom =
      T.d n := by
  dsimp only [TwistPresentationSeq.d]
  rw [Functor.map_comp, Category.assoc]
  calc _ = ((twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) T.r₂ (-T.m₂)).inv ≫
          (Scheme.Modules.pullback (truncProjImm D n)).map (T.p₂ (n + 1)) ≫
          (T.K_projIso n).hom) ≫
        ((T.K_projIso n).inv ≫
          (Scheme.Modules.pullback (truncProjImm D n)).map (kernel.ι (T.p₁ (n + 1))) ≫
          (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) T.r₁ (-T.m₁)).hom) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = T.p₂ n ≫ kernel.ι (T.p₁ n) := by
        rw [T.p₂_compat n, T.K_projIso_ι n]

/-- `cokernel (T.d n) ≅ G.atLevel n` at every level `n`. -/
def TwistPresentationSeq.cokernelIso {k : Type u} [Field k] {D : SmoothCurve k}
    {hproj : Stacks.HProjective.IsHProjective D.str} {r : ℕ} {G : CompatModuleSeq D r}
    (T : TwistPresentationSeq D hproj G) (n : ℕ) :
    cokernel (T.d n) ≅ G.atLevel n := by
  have _ : Epi (T.p₁ n) := T.epi_p₁ n
  have _ : Epi (T.p₂ n) := T.epi_p₂ n
  let e1 : cokernel (T.d n) ≅ cokernel (kernel.ι (T.p₁ n)) :=
    { hom := cokernel.desc (T.d n) (cokernel.π (kernel.ι (T.p₁ n))) (by
        dsimp [TwistPresentationSeq.d]
        rw [Category.assoc, cokernel.condition, comp_zero])
      inv := cokernel.desc (kernel.ι (T.p₁ n)) (cokernel.π (T.d n)) (by
        rw [← cancel_epi (T.p₂ n), ← Category.assoc]
        exact (cokernel.condition (T.d n)).trans (comp_zero.symm))
      hom_inv_id := by
        rw [← cancel_epi (cokernel.π (T.d n)), cokernel.π_desc_assoc, cokernel.π_desc,
          Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (cokernel.π (kernel.ι (T.p₁ n))), cokernel.π_desc_assoc, cokernel.π_desc,
          Category.comp_id] }
  let S := ShortComplex.mk (kernel.ι (T.p₁ n)) (T.p₁ n) (kernel.condition (T.p₁ n))
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (T.p₁ n))
    inferInstance (T.epi_p₁ n)
  exact e1 ≪≫ ((colimit.isColimit _).coconePointUniqueUpToIso hS.gIsCokernel)

/-- `K_projIso` constructor from `p₁_compat` using `pullback_kernel_iso_of_epi_of_isFiniteLocallyFree_target`. -/
def buildKProjIso {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (r₁ : ℕ) (m₁ : ℤ) (n : ℕ)
    {G₁ : (constCurve D (TruncPoly k (n + 1))).toScheme.Modules}
    {G₀ : (constCurve D (TruncPoly k n)).toScheme.Modules}
    (hG₁ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} G₁)
    (eG : (Scheme.Modules.pullback (truncProjImm D n)).obj G₁ ≅ G₀)
    (p₁' : biproductMod r₁ (twistAt D hproj (TruncPoly k (n + 1)) (-m₁)) ⟶ G₁)
    (p₁₀ : biproductMod r₁ (twistAt D hproj (TruncPoly k n) (-m₁)) ⟶ G₀)
    [Epi p₁']
    (hp₁ : (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r₁ (-m₁)).inv ≫
      (Scheme.Modules.pullback (truncProjImm D n)).map p₁' ≫ eG.hom = p₁₀) :
    { eK : (Scheme.Modules.pullback (truncProjImm D n)).obj (kernel p₁') ≅ kernel p₁₀ //
      eK.inv ≫ (Scheme.Modules.pullback (truncProjImm D n)).map (kernel.ι p₁') ≫
        (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r₁ (-m₁)).hom =
        kernel.ι p₁₀ } := by
  let π := truncProjImm D n
  let eB := twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r₁ (-m₁)
  let ePB := pullback_kernel_iso_of_epi_of_isFiniteLocallyFree_target π p₁' hG₁
  let eMap : kernel ((Scheme.Modules.pullback π).map p₁') ≅ kernel p₁₀ :=
    kernel.mapIso ((Scheme.Modules.pullback π).map p₁') p₁₀ eB eG (by
      rw [← hp₁, Iso.hom_inv_id_assoc])
  refine ⟨ePB ≪≫ eMap, ?_⟩
  simp only [Iso.trans_inv, Category.assoc]
  have h1 : ePB.inv ≫ (Scheme.Modules.pullback π).map (kernel.ι p₁') =
      kernel.ι ((Scheme.Modules.pullback π).map p₁') := by
    dsimp [ePB, pullback_kernel_iso_of_epi_of_isFiniteLocallyFree_target]
    exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero
  change eMap.inv ≫ ePB.inv ≫ (Scheme.Modules.pullback π).map (kernel.ι p₁') ≫ eB.hom =
    kernel.ι p₁₀
  rw [reassoc_of% h1]
  have h2 : eMap.inv ≫ kernel.ι ((Scheme.Modules.pullback π).map p₁') =
      kernel.ι p₁₀ ≫ eB.symm.hom := by
    dsimp [eMap]
    exact kernel.lift_ι _ _ _
  rw [reassoc_of% h2]
  simp [eB]

/-- Inductive level data used to construct `liftTwistPresentationSeq`. -/
structure PresStepData {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {r : ℕ} (G : CompatModuleSeq D r)
    (m₁ m₂ : ℤ) (r₁ r₂ : ℕ)
    (p₁Base : biproductMod r₁ (twistBase D hproj (-m₁)) ⟶ G.atZero) (n : ℕ) where
  p₁ : biproductMod r₁ (twistAt D hproj (TruncPoly k n) (-m₁)) ⟶ G.atLevel n
  epi_p₁ : Epi p₁
  K_flf : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (kernel p₁)
  K_augIso : (Scheme.Modules.pullback (truncAugImm D n)).obj (kernel p₁) ≅ kernel p₁Base
  p₂ : biproductMod r₂ (twistAt D hproj (TruncPoly k n) (-m₂)) ⟶ kernel p₁
  epi_p₂ : Epi p₂

/-- `twistBase D hproj m` is finite locally free of rank `1`. -/
theorem isFiniteLocallyFreeOfRank_twistBase {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (m : ℤ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (twistBase D hproj m) 1 := by
  have _ : Stacks.Ample.IsInvertibleModule D.toScheme (twistBase D hproj m) :=
    isInvertibleModule_twistBase D hproj m
  exact Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule
    D.toScheme (twistBase D hproj m)

/-- Transfer of epimorphy across source and target isomorphisms. -/
theorem epi_of_iso_comp_epi {C : Type*} [Category C] {A B A' B' : C}
    (eA : A' ≅ A) (eB : B' ≅ B) (f : A' ⟶ B') (g : A ⟶ B) [Epi g]
    (h : eA.inv ≫ f ≫ eB.hom = g) : Epi f := by
  have hf : f = eA.hom ≫ g ≫ eB.inv := by
    subst h
    simp [Category.assoc]
  rw [hf]
  exact epi_comp _ _

/-- Base-level inductive presentation datum at `n = 0`. -/
def presStepData_zero {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {r : ℕ} (G : CompatModuleSeq D r)
    (m₁ m₂ : ℤ) (r₁ r₂ : ℕ)
    (p₁Base : biproductMod r₁ (twistBase D hproj (-m₁)) ⟶ G.atZero) (hp1_epi : Epi p₁Base)
    (p₂Base : biproductMod r₂ (twistBase D hproj (-m₂)) ⟶ kernel p₁Base) (hp2_epi : Epi p₂Base) :
    PresStepData D hproj G m₁ m₂ r₁ r₂ p₁Base 0 := by
  have _ : Epi p₁Base := hp1_epi
  have _ : Epi p₂Base := hp2_epi
  have hct0 : constCurveToCurve D (TruncPoly k 0) = (curveIsoConstCurveZero D).inv := by
    rw [← cancel_epi (curveIsoConstCurveZero D).hom, Iso.hom_inv_id]
    rw [curveIsoConstCurveZero_hom_eq, truncAugImm, Category.assoc,
      constCurveProj_comp_toCurve, curveIsoConstCurveBase_hom_toCurve]
  let twistZeroInvIso (m : ℤ) :
      (Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).obj (twistBase D hproj m) ≅
        twistAt D hproj (TruncPoly k 0) m :=
    (Scheme.Modules.pullbackCongr hct0).symm.app (twistBase D hproj m)
  let biprodZeroInvIso (s : ℕ) (m : ℤ) :
      (Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).obj
          (biproductMod s (twistBase D hproj m)) ≅
        biproductMod s (twistAt D hproj (TruncPoly k 0) m) :=
    pullbackBiprodIso (curveIsoConstCurveZero D).inv s _ ≪≫
      biproduct.mapIso (fun _ => twistZeroInvIso m)
  let G0_back : (Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).obj G.atZero ≅
      G.atLevel 0 :=
    (Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).mapIso G.zeroIso.symm ≪≫
      (Scheme.Modules.pullbackComp (curveIsoConstCurveZero D).inv (truncAugImm D 0)).app
        (G.atLevel 0) ≪≫
      (Scheme.Modules.pullbackCongr (by rw [← curveIsoConstCurveZero_hom_eq, Iso.inv_hom_id])).app
        (G.atLevel 0) ≪≫
      (Scheme.Modules.pullbackId _).app (G.atLevel 0)
  let p₁0 : biproductMod r₁ (twistAt D hproj (TruncPoly k 0) (-m₁)) ⟶ G.atLevel 0 :=
    (biprodZeroInvIso r₁ (-m₁)).inv ≫
      (Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).map p₁Base ≫ G0_back.hom
  have hp10_epi : Epi p₁0 := by
    have _ : Epi ((Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).map p₁Base) :=
      (Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).map_epi p₁Base
    exact epi_comp _ _
  have hBip1_0_flf : SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (biproductMod r₁ (twistAt D hproj (TruncPoly k 0) (-m₁))) :=
    isFiniteLocallyFree_of_rank _ r₁
      (isFiniteLocallyFreeOfRank_biproduct_rank_one r₁ _
        (isFiniteLocallyFreeOfRank_twistAt D hproj (TruncPoly k 0) (-m₁)))
  have hG0_0_flf : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (G.atLevel 0) :=
    isFiniteLocallyFree_of_rank _ r (G.rank 0)
  have _ : IsLocallyNoetherian (constCurve D (TruncPoly k 0)).toScheme :=
    isLocallyNoetherian_constCurve_trunc D 0
  have hK0_flf : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (kernel p₁0) :=
    isFiniteLocallyFree_kernel_of_shortExact
      (ShortComplex.mk (kernel.ι p₁0) p₁0 (kernel.condition p₁0))
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p₁0) inferInstance hp10_epi)
      hBip1_0_flf hG0_0_flf
  have hG0_flf := isFiniteLocallyFree_of_rank G.atZero r G.rankZero
  let ePB0 := pullback_kernel_iso_of_epi_of_isFiniteLocallyFree_target
    (curveIsoConstCurveZero D).inv p₁Base hG0_flf
  let eK0_inv : (Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).obj (kernel p₁Base) ≅
      kernel p₁0 :=
    ePB0 ≪≫ kernel.mapIso _ p₁0 (biprodZeroInvIso r₁ (-m₁)) G0_back (by simp [p₁0])
  let K0_augIso : (Scheme.Modules.pullback (truncAugImm D 0)).obj (kernel p₁0) ≅ kernel p₁Base :=
    (Scheme.Modules.pullback (truncAugImm D 0)).mapIso eK0_inv.symm ≪≫
      (Scheme.Modules.pullbackComp (truncAugImm D 0) (curveIsoConstCurveZero D).inv).app
        (kernel p₁Base) ≪≫
      (Scheme.Modules.pullbackCongr (by rw [← curveIsoConstCurveZero_hom_eq, Iso.hom_inv_id])).app
        (kernel p₁Base) ≪≫
      (Scheme.Modules.pullbackId _).app (kernel p₁Base)
  let p₂0 : biproductMod r₂ (twistAt D hproj (TruncPoly k 0) (-m₂)) ⟶ kernel p₁0 :=
    (biprodZeroInvIso r₂ (-m₂)).inv ≫
      (Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).map p₂Base ≫ eK0_inv.hom
  have hp20_epi : Epi p₂0 := by
    have _ : Epi ((Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).map p₂Base) :=
      (Scheme.Modules.pullback (curveIsoConstCurveZero D).inv).map_epi p₂Base
    exact epi_comp _ _
  exact
    { p₁ := p₁0
      epi_p₁ := hp10_epi
      K_flf := hK0_flf
      K_augIso := K0_augIso
      p₂ := p₂0
      epi_p₂ := hp20_epi }

/-- Inductive step building level `n + 1` presentation datum from level `n`. -/
def presStepData_step {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {r : ℕ} (G : CompatModuleSeq D r)
    (m₁ m₂ : ℤ) (r₁ r₂ : ℕ)
    (p₁Base : biproductMod r₁ (twistBase D hproj (-m₁)) ⟶ G.atZero)
    (hH1G : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      (schemeTensor G.atZero (twistBase D hproj m₁))))
    (hH1K : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      (schemeTensor (kernel p₁Base) (twistBase D hproj m₂))))
    (n : ℕ) (L : PresStepData D hproj G m₁ m₂ r₁ r₂ p₁Base n) :
    { L' : PresStepData D hproj G m₁ m₂ r₁ r₂ p₁Base (n + 1) //
      ((twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r₁ (-m₁)).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map L'.p₁ ≫ (G.projIso n).hom =
        L.p₁) ∧
      ∃ eK : (Scheme.Modules.pullback (truncProjImm D n)).obj (kernel L'.p₁) ≅ kernel L.p₁,
        (eK.inv ≫ (Scheme.Modules.pullback (truncProjImm D n)).map (kernel.ι L'.p₁) ≫
          (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r₁ (-m₁)).hom =
          kernel.ι L.p₁) ∧
        ((twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r₂ (-m₂)).inv ≫
          (Scheme.Modules.pullback (truncProjImm D n)).map L'.p₂ ≫ eK.hom = L.p₂) } := by
  have _ : Epi L.p₁ := L.epi_p₁
  have hG1_flf : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (G.atLevel (n + 1)) :=
    isFiniteLocallyFree_of_rank _ r (G.rank (n + 1))
  have hH1_G1 : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      ((Scheme.Modules.pullback (truncAugImm D (n + 1))).obj
        (schemeTensor (G.atLevel (n + 1)) (twistAt D hproj (TruncPoly k (n + 1)) m₁)))) := by
    let eTens : (Scheme.Modules.pullback (truncAugImm D (n + 1))).obj
          (schemeTensor (G.atLevel (n + 1)) (twistAt D hproj (TruncPoly k (n + 1)) m₁)) ≅
        schemeTensor G.atZero (twistBase D hproj m₁) :=
      Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (truncAugImm D (n + 1)) _ _ ≪≫
        schemeTensorMapIso (G.augIso (n + 1)) (twistAtTruncAugIso D hproj (n + 1) m₁)
    exact ((Hfunctor D.toScheme.ringCatSheaf ⊤ 1).mapIso eTens).isZero_iff.mpr hH1G
  have hex1 := exists_liftBiprodTwistHom D hproj n r₁ m₁ hG1_flf (G.projIso n) hH1_G1 L.p₁
  let p₁' := Classical.choose hex1
  have hp1' := Classical.choose_spec hex1
  have hp1'_epi : Epi p₁' :=
    epi_of_pullback_truncProj_epi D n p₁' (epi_of_iso_comp_epi _ (G.projIso n) _ L.p₁ hp1')
  have _ : IsLocallyNoetherian (constCurve D (TruncPoly k (n + 1))).toScheme :=
    isLocallyNoetherian_constCurve_trunc D (n + 1)
  have hBip1'_flf : SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (biproductMod r₁ (twistAt D hproj (TruncPoly k (n + 1)) (-m₁))) :=
    isFiniteLocallyFree_of_rank _ r₁
      (isFiniteLocallyFreeOfRank_biproduct_rank_one r₁ _
        (isFiniteLocallyFreeOfRank_twistAt D hproj (TruncPoly k (n + 1)) (-m₁)))
  have hK'_flf : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (kernel p₁') :=
    isFiniteLocallyFree_kernel_of_shortExact
      (ShortComplex.mk (kernel.ι p₁') p₁' (kernel.condition p₁'))
      (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p₁') inferInstance hp1'_epi)
      hBip1'_flf hG1_flf
  have _ : Epi p₁' := hp1'_epi
  obtain ⟨eK, heKι⟩ := buildKProjIso D hproj r₁ m₁ n hG1_flf (G.projIso n) p₁' L.p₁ hp1'
  let K'_augIso : (Scheme.Modules.pullback (truncAugImm D (n + 1))).obj (kernel p₁') ≅
      kernel p₁Base :=
    (Scheme.Modules.pullbackCongr (truncAugImm_comp_truncProjImm D n).symm).app (kernel p₁') ≪≫
      (Scheme.Modules.pullbackComp (truncAugImm D n) (truncProjImm D n)).symm.app (kernel p₁') ≪≫
      (Scheme.Modules.pullback (truncAugImm D n)).mapIso eK ≪≫ L.K_augIso
  have hH1_K' : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      ((Scheme.Modules.pullback (truncAugImm D (n + 1))).obj
        (schemeTensor (kernel p₁') (twistAt D hproj (TruncPoly k (n + 1)) m₂)))) := by
    let eTens : (Scheme.Modules.pullback (truncAugImm D (n + 1))).obj
          (schemeTensor (kernel p₁') (twistAt D hproj (TruncPoly k (n + 1)) m₂)) ≅
        schemeTensor (kernel p₁Base) (twistBase D hproj m₂) :=
      Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (truncAugImm D (n + 1)) _ _ ≪≫
        schemeTensorMapIso K'_augIso (twistAtTruncAugIso D hproj (n + 1) m₂)
    exact ((Hfunctor D.toScheme.ringCatSheaf ⊤ 1).mapIso eTens).isZero_iff.mpr hH1K
  have hex2 := exists_liftBiprodTwistHom D hproj n r₂ m₂ hK'_flf eK hH1_K' L.p₂
  let p₂' := Classical.choose hex2
  have hp2' := Classical.choose_spec hex2
  have _ : Epi L.p₂ := L.epi_p₂
  have hp2'_epi : Epi p₂' :=
    epi_of_pullback_truncProj_epi D n p₂' (epi_of_iso_comp_epi _ eK _ L.p₂ hp2')
  exact ⟨⟨p₁', hp1'_epi, hK'_flf, K'_augIso, p₂', hp2'_epi⟩, hp1', eK, heKι, hp2'⟩

/-- Recursive sequence of inductive presentation data over all levels `n : ℕ`. -/
def presStepData_seq {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {r : ℕ} (G : CompatModuleSeq D r)
    (m₁ m₂ : ℤ) (r₁ r₂ : ℕ)
    (p₁Base : biproductMod r₁ (twistBase D hproj (-m₁)) ⟶ G.atZero) (hp1_epi : Epi p₁Base)
    (p₂Base : biproductMod r₂ (twistBase D hproj (-m₂)) ⟶ kernel p₁Base) (hp2_epi : Epi p₂Base)
    (hH1G : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      (schemeTensor G.atZero (twistBase D hproj m₁))))
    (hH1K : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      (schemeTensor (kernel p₁Base) (twistBase D hproj m₂)))) :
    ∀ n : ℕ, PresStepData D hproj G m₁ m₂ r₁ r₂ p₁Base n
  | 0 => presStepData_zero D hproj G m₁ m₂ r₁ r₂ p₁Base hp1_epi p₂Base hp2_epi
  | n + 1 =>
    (presStepData_step D hproj G m₁ m₂ r₁ r₂ p₁Base hH1G hH1K n
      (presStepData_seq D hproj G m₁ m₂ r₁ r₂ p₁Base hp1_epi p₂Base hp2_epi hH1G hH1K n)).1

/-- Existence of a lifted two-term twist presentation from `D` to all
`D_n := constCurve D (TruncPoly k n)`. -/
theorem nonempty_liftTwistPresentationSeq {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {r : ℕ} (G : CompatModuleSeq D r) :
    Nonempty (TwistPresentationSeq D hproj G) := by
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  have hG0_flf := isFiniteLocallyFree_of_rank G.atZero r G.rankZero
  have _ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} G.atZero := hG0_flf
  have _ : G.atZero.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree D.toScheme G.atZero
  obtain ⟨m₁, m₂, r₁, r₂, hm1, hm12, p₁Base, p₂Base, hp1_epi, hp2_epi, hH1G, hH1K, hH1tw⟩ :=
    exists_finiteTwistPresentation_with_vanishing D hproj G.atZero
  let seq := presStepData_seq D hproj G m₁ m₂ r₁ r₂ p₁Base hp1_epi p₂Base hp2_epi hH1G hH1K
  exact
    ⟨{ m₁ := m₁
       m₂ := m₂
       r₁ := r₁
       r₂ := r₂
       hm₁ := hm1
       hm₁₂ := hm12
       p₁Base := p₁Base
       epi_p₁Base := hp1_epi
       p₂Base := p₂Base
       epi_p₂Base := hp2_epi
       hH1_G := hH1G
       hH1_K := hH1K
       hH1_twist := hH1tw
       p₁ := fun n => (seq n).p₁
       epi_p₁ := fun n => (seq n).epi_p₁
       K_flf := fun n => (seq n).K_flf
       p₂ := fun n => (seq n).p₂
       epi_p₂ := fun n => (seq n).epi_p₂
       p₁_compat := fun n =>
         (presStepData_step D hproj G m₁ m₂ r₁ r₂ p₁Base hH1G hH1K n (seq n)).2.1
       K_projIso := fun n =>
         (presStepData_step D hproj G m₁ m₂ r₁ r₂ p₁Base hH1G hH1K n (seq n)).2.2.choose
       K_projIso_ι := fun n =>
         (presStepData_step D hproj G m₁ m₂ r₁ r₂ p₁Base hH1G hH1K n (seq n)).2.2.choose_spec.1
       p₂_compat := fun n =>
         (presStepData_step D hproj G m₁ m₂ r₁ r₂ p₁Base hH1G hH1K n (seq n)).2.2.choose_spec.2 }⟩

/-- Lifting a two-term twist presentation from `D` to all `D_n := constCurve D (TruncPoly k n)`. -/
def liftTwistPresentationSeq {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) {r : ℕ} (G : CompatModuleSeq D r) :
    TwistPresentationSeq D hproj G :=
  (nonempty_liftTwistPresentationSeq D hproj G).some

/-- The `CompatModuleSeq` of pushforwards `𝒜_n := pushforwardStructureSheaf (sys.defAt n).cover.toHom`. -/
def coverModuleSeq {k : Type u} [Field k] {C D : SmoothCurve k} {π : CurveCover k C D}
    (sys : CompatibleFormalSystem π) : CompatModuleSeq D π.deg where
  atLevel n := Stacks.Morphisms.pushforwardStructureSheaf (sys.defAt n).cover.toHom
  atZero := Stacks.Morphisms.pushforwardStructureSheaf π.toHom
  rank n :=
    have _ : IsFinite (sys.defAt n).cover.toHom := (sys.defAt n).cover.finite
    have _ : Flat (sys.defAt n).cover.toHom := (sys.defAt n).cover.flat
    have hflf : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (sys.defAt n).cover.toHom π.deg :=
      (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq
        (sys.defAt n).cover.toHom π.deg).mpr (fun y =>
        ((sys.defAt n).cover.finrank_eq y).trans (sys.defAt n).deg_eq)
    hflf.toIsFiniteLocallyFreeOfRank
  rankZero :=
    have _ : IsFinite π.toHom := π.finite
    have _ : Flat π.toHom := π.flat
    have hflf : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π.toHom π.deg :=
      (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq π.toHom π.deg).mpr
        π.finrank_eq
    hflf.toIsFiniteLocallyFreeOfRank
  projIso n :=
    have _ : IsAffineHom (sys.defAt (n + 1)).cover.toHom :=
      have _ : IsFinite (sys.defAt (n + 1)).cover.toHom := (sys.defAt (n + 1)).cover.finite
      inferInstance
    pullbackPushforwardStructureSheafIso (isPullback_cover_truncProj sys n)
  zeroIso :=
    have _ : IsAffineHom (sys.defAt 0).cover.toHom :=
      have _ : IsFinite (sys.defAt 0).cover.toHom := (sys.defAt 0).cover.finite
      inferInstance
    pullbackPushforwardStructureSheafIso (isPullback_cover_truncAug sys 0)

/-- The `CompatModuleSeq` of dual sheaves `ℬ_n := dualMod ((coverModuleSeq sys).atLevel n)`. -/
def dualCoverModuleSeq {k : Type u} [Field k] {C D : SmoothCurve k} {π : CurveCover k C D}
    (sys : CompatibleFormalSystem π) : CompatModuleSeq D π.deg :=
  let 𝒜 := coverModuleSeq sys
  { atLevel := fun n => dualMod (𝒜.atLevel n)
    atZero := dualMod 𝒜.atZero
    rank := fun n => isFiniteLocallyFreeOfRank_dualMod (𝒜.atLevel n) π.deg (𝒜.rank n)
    rankZero := isFiniteLocallyFreeOfRank_dualMod 𝒜.atZero π.deg 𝒜.rankZero
    projIso := fun n =>
      pullbackDualIso (truncProjImm D n) (𝒜.atLevel (n + 1)) π.deg (𝒜.rank (n + 1)) ≪≫
        dualIsoMod (𝒜.projIso n)
    zeroIso :=
      pullbackDualIso (truncAugImm D 0) (𝒜.atLevel 0) π.deg (𝒜.rank 0) ≪≫
        dualIsoMod 𝒜.zeroIso }

end TwistPresentationSequence

end SimplyBranched.Deformation
