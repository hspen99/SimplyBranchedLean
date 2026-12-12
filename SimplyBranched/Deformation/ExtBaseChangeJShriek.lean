/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.ExtBaseChangeCotangent

/-!
# Pullback of `Ext¹` and Extension-by-Zero Unit Sheaves

This helper module provides:
1. `SimplyBranched.extPullbackMap`: the `k`-linear pullback map on `Ext¹(Ω_{C/D}, 𝒪_C)`.
2. `SimplyBranched.sheafOfModules_hom_ext_of_stalk`: stalkwise extensionality for `SheafOfModules`.
3. `SimplyBranched.resUnitIso`, `SimplyBranched.jShriekUnitCounit`, `SimplyBranched.stalkFunctor_jShriekUnitHom_symm`,
   `SimplyBranched.pullbackJShriekUnitIso`, `SimplyBranched.pullbackJShriekUnitIso_inv_comp_symm`, and
   `SimplyBranched.pullbackJShriekUnitIso_map_smul`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

open SimplyBranched.Deformation SimplyBranched.CurveCover

namespace SimplyBranched

attribute [local instance] HasDerivedCategory.standard

section PullbackExt

/-- Build a `k`-linear map `(M₁ →ₗ[k] M₂)` over `algebraMap k Ω` from explicit `Module` instances. -/
def extLinearMapOf {k Ω M₁ M₂ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommMonoid M₁] [AddCommMonoid M₂]
    (modk : Module k M₁) (modΩ : Module Ω M₂) (f : M₁ → M₂)
    (hadd : ∀ x y : M₁, f (x + y) = f x + f y)
    (hsmul : ∀ (c : k) (x : M₁),
      f (@HSMul.hSMul k M₁ M₁ (@instHSMul k M₁ modk.toSMul) c x) =
        @HSMul.hSMul Ω M₂ M₂ (@instHSMul Ω M₂ modΩ.toSMul) (algebraMap k Ω c) (f x)) :
    @LinearMap k k _ _ (RingHom.id k) M₁ M₂ inferInstance inferInstance modk
      (@Module.compHom Ω k M₂ _ _ modΩ _ (algebraMap k Ω)) :=
  @LinearMap.mk k k _ _ (RingHom.id k) M₁ M₂ inferInstance inferInstance modk
    (@Module.compHom Ω k M₂ _ _ modΩ _ (algebraMap k Ω))
    ⟨f, hadd⟩ fun c x => (hsmul c x).trans (by rw [RingHom.id_apply]; rfl)

variable {k : Type u} [Field k] {C D : SmoothCurve k} (π : CurveCover k C D)
  (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- Underlying function of `extPullbackMap`. -/
def extPullbackFun :
    Abelian.Ext.{u} (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 →
      Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
        (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1 :=
  fun ξ =>
    let O := structureSheafRing C.toScheme.toSheafedSpace
    let O' := structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace
    let pb := RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom
    let ΩC : SheafOfModules.{u} O := curveCoverCotangentSheaf π
    let eCot : pb.obj ΩC ≅ curveCoverCotangentSheaf (CurveCover.baseChange Ω π) :=
      pullbackCotangentIso π Ω
    let eUnit : pb.obj (SheafOfModules.unit O) ≅ SheafOfModules.unit O' := pullbackUnitIso C Ω
    let ξ' : Abelian.Ext.{u} ΩC (SheafOfModules.unit O) 1 := ξ
    ((Abelian.Ext.mk₀ eCot.inv).comp
      (Abelian.Ext.mapExactFunctor pb ξ') (zero_add 1)).comp
      (Abelian.Ext.mk₀ eUnit.hom) (add_zero 1)

/-- Additivity of `extPullbackFun`. -/
lemma extPullbackFun_add
    (ξ₁ ξ₂ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    extPullbackFun π Ω (ξ₁ + ξ₂) = extPullbackFun π Ω ξ₁ + extPullbackFun π Ω ξ₂ := by
  let O := structureSheafRing C.toScheme.toSheafedSpace
  let O' := structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace
  let pb := RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom
  let ΩC : SheafOfModules.{u} O := curveCoverCotangentSheaf π
  let ΩCΩ : SheafOfModules.{u} O' := curveCoverCotangentSheaf (CurveCover.baseChange Ω π)
  let eCot : pb.obj ΩC ≅ ΩCΩ := pullbackCotangentIso π Ω
  let eUnit : pb.obj (SheafOfModules.unit O) ≅ SheafOfModules.unit O' := pullbackUnitIso C Ω
  let ξ₁' : Abelian.Ext.{u} ΩC (SheafOfModules.unit O) 1 := ξ₁
  let ξ₂' : Abelian.Ext.{u} ΩC (SheafOfModules.unit O) 1 := ξ₂
  change ((Abelian.Ext.mk₀ eCot.inv).comp
      (Abelian.Ext.mapExactFunctor pb (ξ₁' + ξ₂')) (zero_add 1)).comp
      (Abelian.Ext.mk₀ eUnit.hom) (add_zero 1) =
    ((Abelian.Ext.mk₀ eCot.inv).comp
        (Abelian.Ext.mapExactFunctor pb ξ₁') (zero_add 1)).comp
        (Abelian.Ext.mk₀ eUnit.hom) (add_zero 1) +
      ((Abelian.Ext.mk₀ eCot.inv).comp
        (Abelian.Ext.mapExactFunctor pb ξ₂') (zero_add 1)).comp
        (Abelian.Ext.mk₀ eUnit.hom) (add_zero 1)
  rw [Abelian.Ext.mapExactFunctor_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp]

/-- Scalar compatibility of `extPullbackFun`. -/
lemma extPullbackFun_smul (c : k)
    (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    extPullbackFun π Ω
        (@HSMul.hSMul k _ _ (@instHSMul k _
          (extModuleOfLinear (schemeSectionLinear.{u} C.str)
            (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1).toSMul) c ξ) =
      @HSMul.hSMul Ω _ _ (@instHSMul Ω _
        (extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
          (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
          (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1).toSMul)
        (algebraMap k Ω c) (extPullbackFun π Ω ξ) := by
  let O := structureSheafRing C.toScheme.toSheafedSpace
  let O' := structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace
  let pb := RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom
  let ΩC : SheafOfModules.{u} O := curveCoverCotangentSheaf π
  let ΩCΩ : SheafOfModules.{u} O' := curveCoverCotangentSheaf (CurveCover.baseChange Ω π)
  let eCot : pb.obj ΩC ≅ ΩCΩ := pullbackCotangentIso π Ω
  let eUnit : pb.obj (SheafOfModules.unit O) ≅ SheafOfModules.unit O' := pullbackUnitIso C Ω
  let ξ' : Abelian.Ext.{u} ΩC (SheafOfModules.unit O) 1 := ξ
  let linC : Linear k (SheafOfModules.{u} O) := schemeSectionLinear.{u} C.str
  let linCΩ : Linear Ω (SheafOfModules.{u} O') := schemeSectionLinear.{u} (C.baseChange Ω).str
  let smC : SheafOfModules.unit O ⟶ SheafOfModules.unit O :=
    schemeSmul C.str c (SheafOfModules.unit O)
  let smCΩ_pb : pb.obj (SheafOfModules.unit O) ⟶ pb.obj (SheafOfModules.unit O) :=
    schemeSmul (C.baseChange Ω).str (algebraMap k Ω c) (pb.obj (SheafOfModules.unit O))
  let smCΩ_u : SheafOfModules.unit O' ⟶ SheafOfModules.unit O' :=
    schemeSmul (C.baseChange Ω).str (algebraMap k Ω c) (SheafOfModules.unit O')
  change ((Abelian.Ext.mk₀ eCot.inv).comp
      (Abelian.Ext.mapExactFunctor pb
        (@HSMul.hSMul _ _ _ (@instHSMul _ _ (extModuleOfLinear linC ΩC (SheafOfModules.unit O) 1).toSMul) c ξ'))
      (zero_add 1)).comp (Abelian.Ext.mk₀ eUnit.hom) (add_zero 1) =
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (extModuleOfLinear linCΩ ΩCΩ (SheafOfModules.unit O') 1).toSMul)
      (algebraMap k Ω c)
      (((Abelian.Ext.mk₀ eCot.inv).comp (Abelian.Ext.mapExactFunctor pb ξ') (zero_add 1)).comp
        (Abelian.Ext.mk₀ eUnit.hom) (add_zero 1))
  have hc : @HSMul.hSMul _ _ _
        (@instHSMul _ _ (extModuleOfLinear linC ΩC (SheafOfModules.unit O) 1).toSMul) c ξ' =
      ξ'.comp (Abelian.Ext.mk₀ smC) (add_zero 1) := by
    refine (@Abelian.Ext.smul_eq_comp_mk₀ k _ (SheafOfModules.{u} O) _ _ linC _ ΩC
      (SheafOfModules.unit O) 1 ξ' c).trans ?_
    have hsm1 : @HSMul.hSMul _ _ _
        (@instHSMul _ _ (linC.homModule (SheafOfModules.unit O) (SheafOfModules.unit O)).toSMul)
        c (𝟙 (SheafOfModules.unit O)) = smC :=
      Category.comp_id smC
    rw [hsm1]
  have hsm_pb : pb.map smC = smCΩ_pb :=
    modulePullback_map_schemeSmul C Ω c (SheafOfModules.unit O)
  have hcomm_unit : smCΩ_pb ≫ eUnit.hom = eUnit.hom ≫ smCΩ_u :=
    (comp_schemeSmul (C.baseChange Ω).str (algebraMap k Ω c) eUnit.hom).symm
  have hmk : (Abelian.Ext.mk₀ smCΩ_pb).comp (Abelian.Ext.mk₀ eUnit.hom) (zero_add 0) =
      (Abelian.Ext.mk₀ eUnit.hom).comp (Abelian.Ext.mk₀ smCΩ_u) (zero_add 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀, hcomm_unit]
  have hR : @HSMul.hSMul _ _ _
        (@instHSMul _ _ (extModuleOfLinear linCΩ ΩCΩ (SheafOfModules.unit O') 1).toSMul)
        (algebraMap k Ω c)
        (((Abelian.Ext.mk₀ eCot.inv).comp (Abelian.Ext.mapExactFunctor pb ξ') (zero_add 1)).comp
          (Abelian.Ext.mk₀ eUnit.hom) (add_zero 1)) =
      (((Abelian.Ext.mk₀ eCot.inv).comp (Abelian.Ext.mapExactFunctor pb ξ') (zero_add 1)).comp
        (Abelian.Ext.mk₀ eUnit.hom) (add_zero 1)).comp (Abelian.Ext.mk₀ smCΩ_u) (add_zero 1) := by
    refine (@Abelian.Ext.smul_eq_comp_mk₀ Ω _ (SheafOfModules.{u} O') _ _ linCΩ _ ΩCΩ
      (SheafOfModules.unit O') 1
      (((Abelian.Ext.mk₀ eCot.inv).comp (Abelian.Ext.mapExactFunctor pb ξ') (zero_add 1)).comp
        (Abelian.Ext.mk₀ eUnit.hom) (add_zero 1)) (algebraMap k Ω c)).trans ?_
    have hsm1 : @HSMul.hSMul _ _ _
        (@instHSMul _ _ (linCΩ.homModule (SheafOfModules.unit O') (SheafOfModules.unit O')).toSMul)
        (algebraMap k Ω c) (𝟙 (SheafOfModules.unit O')) = smCΩ_u :=
      Category.comp_id smCΩ_u
    rw [hsm1]
  rw [hc, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀, hsm_pb, hR]
  simp only [Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (add_zero 1)]
  rw [Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1), hmk,
    ← Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1)]

/-- The `k`-linear pullback map `Ext¹_C(Ω_{C/D}, 𝒪_C) →ₗ[k] Ext¹_{C_Ω}(Ω_{C_Ω/D_Ω}, 𝒪_{C_Ω})`. -/
def extPullbackMap :
    @LinearMap k k _ _ (RingHom.id k)
      (Abelian.Ext.{u} (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
        (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1)
      inferInstance inferInstance
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (@Module.compHom Ω k
        (Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
          (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1)
        _ _
        (extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
          (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
          (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1)
        _ (algebraMap k Ω)) :=
  extLinearMapOf _ _ (extPullbackFun π Ω) (extPullbackFun_add π Ω) (extPullbackFun_smul π Ω)

end PullbackExt

section PullbackJShriek

/-- Two morphisms of sheaves of modules are equal if they agree on all stalks. -/
theorem sheafOfModules_hom_ext_of_stalk {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {M N : SheafOfModules.{u} O} {α β : M ⟶ N}
    (h : ∀ x : X, (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map α =
      (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map β) :
    α = β := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf O).obj N)
  intro x hx
  have h1 := AlgebraicGeometry.SheafOfModules.stalkMap_germ O x α V.unop hx m
  have h2 := AlgebraicGeometry.SheafOfModules.stalkMap_germ O x β V.unop hx m
  have heq := congrArg (fun φ : (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj M ⟶
      (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj N =>
      φ.hom ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.val.presheaf V.unop x hx).hom m))
    (h x)
  exact h1.symm.trans (heq.trans h2)

/-- Canonical isomorphism `unit (resRing U O) ≅ (jStar U O).obj (unit O)`. -/
def resUnitIso {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (U : Opens X) :
    SheafOfModules.unit (ExtensionByZeroModules.resRing U O) ≅
      (ExtensionByZeroModules.jStar U O).obj (SheafOfModules.unit O) where
  hom :=
    ⟨PresheafOfModules.Hom.mk
      (fun V => ModuleCat.ofHom
        (X := (SheafOfModules.unit (ExtensionByZeroModules.resRing U O)).val.obj V)
        (Y := ((ExtensionByZeroModules.jStar U O).obj (SheafOfModules.unit O)).val.obj V)
        { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))⟩
  inv :=
    ⟨PresheafOfModules.Hom.mk
      (fun V => ModuleCat.ofHom
        (X := ((ExtensionByZeroModules.jStar U O).obj (SheafOfModules.unit O)).val.obj V)
        (Y := (SheafOfModules.unit (ExtensionByZeroModules.resRing U O)).val.obj V)
        { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))⟩
  hom_inv_id := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  inv_hom_id := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- Canonical counit morphism `(jShriek U O).obj (unit (resRing U O)) ⟶ unit O`. -/
def jShriekUnitCounit {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    (ExtensionByZeroModules.jShriek U O).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing U O)) ⟶
      SheafOfModules.unit O :=
  (ExtensionByZeroModules.jShriek U O).map (resUnitIso O U).hom ≫
    (ExtensionByZeroModules.jShriekAdjunction U O).counit.app (SheafOfModules.unit O)

/-- Adjunction transpose of `jShriekUnitCounit` equals `resUnitIso.hom`. -/
lemma homEquiv_jShriekUnitCounit {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    (ExtensionByZeroModules.jShriekAdjunction U O).homEquiv
        (SheafOfModules.unit (ExtensionByZeroModules.resRing U O))
        (SheafOfModules.unit O) (jShriekUnitCounit O U) =
      (resUnitIso O U).hom := by
  rw [(ExtensionByZeroModules.jShriekAdjunction U O).homEquiv_unit]
  dsimp only [jShriekUnitCounit]
  rw [Functor.map_comp, ← Category.assoc,
    ← Functor.comp_map (ExtensionByZeroModules.jShriek U O) (ExtensionByZeroModules.jStar U O),
    ← (ExtensionByZeroModules.jShriekAdjunction U O).unit.naturality (resUnitIso O U).hom,
    Category.assoc,
    (ExtensionByZeroModules.jShriekAdjunction U O).right_triangle_components (SheafOfModules.unit O),
    Functor.id_map]
  exact Category.comp_id (resUnitIso O U).hom

/-- `(jStar U O).map (jShriekUnitCounit O U)` is an isomorphism. -/
theorem isIso_jStar_map_jShriekUnitCounit {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    IsIso ((ExtensionByZeroModules.jStar U O).map (jShriekUnitCounit O U)) := by
  let adj := ExtensionByZeroModules.jShriekAdjunction U O
  let unitU := SheafOfModules.unit (ExtensionByZeroModules.resRing U O)
  have instUnit : IsIso (adj.unit.app unitU) :=
    (NatTrans.isIso_iff_isIso_app adj.unit).mp
      (ExtensionByZeroModules.isIso_jShriekAdjunction_unit U O) unitU
  have hcomp : adj.unit.app unitU ≫ (ExtensionByZeroModules.jStar U O).map (jShriekUnitCounit O U) =
      (resUnitIso O U).hom :=
    ((adj.homEquiv_unit (X := unitU) (Y := SheafOfModules.unit O) (f := jShriekUnitCounit O U)).symm).trans
      (homEquiv_jShriekUnitCounit O U)
  have hiso : IsIso (adj.unit.app unitU ≫
      (ExtensionByZeroModules.jStar U O).map (jShriekUnitCounit O U)) := by
    rw [hcomp]
    exact (resUnitIso O U).isIso_hom
  exact isIso_of_comp_left' instUnit hiso

/-- `jShriekUnitCounit` is an isomorphism on stalks at every `x ∈ U`. -/
theorem isIso_stalk_jShriekUnitCounit {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X} {x : X} (hx : x ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((ExtensionByZeroModules.toAb O).map (jShriekUnitCounit O U))) := by
  have hJ : IsIso ((ExtensionByZeroModules.jStar U O).map (jShriekUnitCounit O U)) :=
    isIso_jStar_map_jShriekUnitCounit O U
  have hwhisk : IsIso (Functor.whiskerLeft (TopCat.Presheaf.imF U).op
      ((ExtensionByZeroModules.toAb O).map (jShriekUnitCounit O U))) := by
    rw [← ExtensionByZeroModules.toAb_jStar_map U O (jShriekUnitCounit O U)]
    exact isIso_map' (ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U O)) hJ
  have hw : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
      (⟨x, hx⟩ : ExtensionByZeroModules.Usp U)).map
      (Functor.whiskerLeft (TopCat.Presheaf.imF U).op
        ((ExtensionByZeroModules.toAb O).map (jShriekUnitCounit O U)))) :=
    isIso_map' _ hwhisk
  exact (TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff U _ _
    ((ExtensionByZeroModules.toAb O).map (jShriekUnitCounit O U)) ⟨x, hx⟩).mp hw

/-- `jShriekUnitCounit` equals `(jShriekUnitHomLinearEquiv s U).symm 1`. -/
theorem jShriekUnitCounit_eq_symm_one {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k₀)) (U : X.Opens) :
    jShriekUnitCounit X.ringCatSheaf U = (jShriekUnitHomLinearEquiv s U).symm 1 := by
  symm
  refine (jShriekUnitHomLinearEquiv s U).symm_apply_eq.mpr (Eq.symm ?_)
  let adj := ExtensionByZeroModules.jShriekAdjunction U X.ringCatSheaf
  let unitU := SheafOfModules.unit (ExtensionByZeroModules.resRing U X.ringCatSheaf)
  have hhom : adj.homEquiv unitU (SheafOfModules.unit X.ringCatSheaf)
      (jShriekUnitCounit X.ringCatSheaf U) = (resUnitIso X.ringCatSheaf U).hom :=
    homEquiv_jShriekUnitCounit X.ringCatSheaf U
  change (X.presheaf.map (homOfLE (opens_imF_top_eq U).ge).op).hom
    ((adj.homEquiv unitU (SheafOfModules.unit X.ringCatSheaf)
      (jShriekUnitCounit X.ringCatSheaf U)).val.app (op ⊤)
      (1 : Γ(X, (TopCat.Presheaf.imF U).obj ⊤))) = 1
  rw [hhom]
  change (X.presheaf.map (homOfLE (opens_imF_top_eq U).ge).op).hom
    (1 : Γ(X, (TopCat.Presheaf.imF U).obj ⊤)) = 1
  exact map_one _

lemma stalkRestrictIso_smul_unit {X : Scheme.{u}} (U : X.Opens) {x : X} (hx : x ∈ U)
    (V : Opens (ExtensionByZeroModules.Usp U)) (hxV : (⟨x, hx⟩ : ExtensionByZeroModules.Usp U) ∈ V)
    (s0 : (ExtensionByZeroModules.resRing U (structureSheafRing X.toRingedSpace)).obj.obj (op V))
    (m0 : (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (ExtensionByZeroModules.resRing U (structureSheafRing X.toRingedSpace)) ⟨x, hx⟩).obj
      ((ExtensionByZeroModules.jStar U (structureSheafRing X.toRingedSpace)).obj
        (SheafOfModules.unit (structureSheafRing X.toRingedSpace)))) :
    let O := structureSheafRing X.toRingedSpace; let u : ExtensionByZeroModules.Usp U := ⟨x, hx⟩
    let f_res : ((AlgebraicGeometry.SheafOfModules.stalkFunctor (ExtensionByZeroModules.resRing U O) u).obj
        ((ExtensionByZeroModules.jStar U O).obj (SheafOfModules.unit O))) →
      ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj (SheafOfModules.unit O)) :=
      (TopCat.Presheaf.stalkRestrictIso U ((ExtensionByZeroModules.toAb O).obj (SheafOfModules.unit O)) u).hom
    f_res ((TopCat.Presheaf.germ (C := RingCat.{u}) (ExtensionByZeroModules.resRing U O).obj V u hxV s0) • m0) =
      (TopCat.Presheaf.germ (C := RingCat.{u}) O.obj ((TopCat.Presheaf.imF U).obj V) x ⟨u, hxV, rfl⟩ s0) • f_res m0 := by
  intro O u f_res
  let jUnit := (ExtensionByZeroModules.jStar U O).obj (SheafOfModules.unit O)
  let jStalk := (AlgebraicGeometry.SheafOfModules.stalkFunctor (ExtensionByZeroModules.resRing U O) u).obj jUnit
  let uStalk := (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj (SheafOfModules.unit O)
  obtain ⟨W, hxW, b0, rfl⟩ := TopCat.Presheaf.exists_germ_eq jUnit.val.presheaf m0
  let VW := V ⊓ W; have hxVW : u ∈ VW := ⟨hxV, hxW⟩
  have hs1 := TopCat.Presheaf.germ_res_apply (ExtensionByZeroModules.resRing U O).obj (homOfLE (inf_le_left : VW ≤ V)) u hxVW s0
  have hm1 := TopCat.Presheaf.germ_res_apply jUnit.val.presheaf (homOfLE (inf_le_right : VW ≤ W)) u hxVW b0
  have hsm_germ : (TopCat.Presheaf.germ (C := RingCat.{u}) (ExtensionByZeroModules.resRing U O).obj V u hxV s0) •
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) jUnit.val.presheaf W u hxW b0 : jStalk) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) jUnit.val.presheaf VW u hxVW
        (((ExtensionByZeroModules.resRing U O).obj.map (homOfLE (inf_le_left : VW ≤ V)).op) s0 •
          jUnit.val.map (homOfLE (inf_le_right : VW ≤ W)).op b0) :=
    (congrArg₂ (fun a (b : jStalk) => a • b) hs1.symm hm1.symm).trans
      (PresheafOfModules.germ_ringCat_smul jUnit.val u VW hxVW _ _).symm
  have hg1 : f_res (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) jUnit.val.presheaf VW u hxVW
        (((ExtensionByZeroModules.resRing U O).obj.map (homOfLE (inf_le_left : VW ≤ V)).op) s0 •
          jUnit.val.map (homOfLE (inf_le_right : VW ≤ W)).op b0)) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (SheafOfModules.unit O).val.presheaf
        ((TopCat.Presheaf.imF U).obj VW) x ⟨u, hxVW, rfl⟩
        ((O.obj.map ((TopCat.Presheaf.imF U).map (homOfLE (inf_le_left : VW ≤ V))).op) s0 •
          (SheafOfModules.unit O).val.map ((TopCat.Presheaf.imF U).map (homOfLE (inf_le_right : VW ≤ W))).op b0) := by
    change ((TopCat.Presheaf.germ ((TopCat.Presheaf.imF U).op ⋙
        ((ExtensionByZeroModules.toAb O).obj (SheafOfModules.unit O))) VW u hxVW ≫
        (TopCat.Presheaf.stalkRestrictIso U ((ExtensionByZeroModules.toAb O).obj (SheafOfModules.unit O)) u).hom).hom _) = _
    rw [TopCat.Presheaf.stalkRestrictIso_germ]; rfl
  have hg2 : f_res (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) jUnit.val.presheaf W u hxW b0) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (SheafOfModules.unit O).val.presheaf
        ((TopCat.Presheaf.imF U).obj W) x ⟨u, hxW, rfl⟩ b0 := by
    change ((TopCat.Presheaf.germ ((TopCat.Presheaf.imF U).op ⋙
        ((ExtensionByZeroModules.toAb O).obj (SheafOfModules.unit O))) W u hxW ≫
        (TopCat.Presheaf.stalkRestrictIso U ((ExtensionByZeroModules.toAb O).obj (SheafOfModules.unit O)) u).hom).hom _) = _
    rw [TopCat.Presheaf.stalkRestrictIso_germ]; rfl
  refine (congrArg f_res hsm_germ).trans (hg1.trans ?_); rw [hg2]
  exact (PresheafOfModules.germ_ringCat_smul (SheafOfModules.unit O).val x
    ((TopCat.Presheaf.imF U).obj VW) ⟨u, hxVW, rfl⟩ _ _).trans
    (congrArg₂ (fun a (b : uStalk) => a • b)
      (TopCat.Presheaf.germ_res_apply O.obj ((TopCat.Presheaf.imF U).map (homOfLE (inf_le_left : VW ≤ V))) x ⟨u, hxVW, rfl⟩ s0)
      (TopCat.Presheaf.germ_res_apply (SheafOfModules.unit O).val.presheaf ((TopCat.Presheaf.imF U).map (homOfLE (inf_le_right : VW ≤ W))) x ⟨u, hxVW, rfl⟩ b0))

lemma stalk_whiskerLeft_unit_apply {X : Scheme.{u}} (U : X.Opens) (u : ExtensionByZeroModules.Usp U)
    (f : (ExtensionByZeroModules.jShriek U (structureSheafRing X.toRingedSpace)).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing U (structureSheafRing X.toRingedSpace))) ⟶
      SheafOfModules.unit (structureSheafRing X.toRingedSpace))
    (g : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      (SheafOfModules.unit (ExtensionByZeroModules.resRing U (structureSheafRing X.toRingedSpace))).val.presheaf u) :
    let O := structureSheafRing X.toRingedSpace; let adj := ExtensionByZeroModules.jShriekAdjunction U O
    let unitU := SheafOfModules.unit (ExtensionByZeroModules.resRing U O)
    let stU := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u
    let abRes := ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U O)
    ((stU.map (Functor.whiskerLeft (TopCat.Presheaf.imF U).op ((ExtensionByZeroModules.toAb O).map f))).hom
      ((stU.map (abRes.map (adj.unit.app unitU))).hom g) :
      (AlgebraicGeometry.SheafOfModules.stalkFunctor (ExtensionByZeroModules.resRing U O) u).obj
        ((ExtensionByZeroModules.jStar U O).obj (SheafOfModules.unit O))) =
    (stU.map (abRes.map (adj.homEquiv unitU (SheafOfModules.unit O) f))).hom g := by
  intro O adj unitU stU abRes
  let u_unit : unitU ⟶ (ExtensionByZeroModules.jStar U O).obj ((ExtensionByZeroModules.jShriek U O).obj unitU) := adj.unit.app unitU
  have h1 : Functor.whiskerLeft (TopCat.Presheaf.imF U).op ((ExtensionByZeroModules.toAb O).map f) =
      abRes.map ((ExtensionByZeroModules.jStar U O).map f) := (ExtensionByZeroModules.toAb_jStar_map U O f).symm
  have h2 : stU.map (abRes.map u_unit) ≫ stU.map (abRes.map ((ExtensionByZeroModules.jStar U O).map f)) =
      stU.map (abRes.map (adj.homEquiv unitU (SheafOfModules.unit O) f)) :=
    ((stU.map_comp _ _).symm.trans (congrArg stU.map (abRes.map_comp _ _).symm)).trans
      (congrArg (fun k => stU.map (abRes.map k)) (adj.homEquiv_unit (f := f)).symm)
  exact (congrArg (fun h => (stU.map h).hom ((stU.map (abRes.map u_unit)).hom g)) h1).trans
    ((ConcreteCategory.comp_apply (stU.map (abRes.map u_unit)) _ g).symm.trans (congrArg (fun k => k.hom g) h2))

/-- On stalks inside `U`, `(jShriekUnitHomLinearEquiv s U).symm a` scales `jShriekUnitCounit` by `germ a`. -/
theorem stalkFunctor_jShriekUnitHom_symm {k₀ : Type u} [Field k₀] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k₀)) (U : X.Opens) (a : Γ(X, U)) {x : X} (hx : x ∈ U)
    (z : (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X.toRingedSpace) x).obj
      ((ExtensionByZeroModules.jShriek U (structureSheafRing X.toRingedSpace)).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing U (structureSheafRing X.toRingedSpace))))) :
    ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X.toRingedSpace) x).map
        ((jShriekUnitHomLinearEquiv s U).symm a)).hom z =
      ((ringStalkRingEquiv X x).symm (X.presheaf.germ U x hx a)) •
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X.toRingedSpace) x).map
          (jShriekUnitCounit (structureSheafRing X.toRingedSpace) U)).hom z := by
  let O := structureSheafRing X.toRingedSpace
  let adj := ExtensionByZeroModules.jShriekAdjunction U O
  let unitU := SheafOfModules.unit (ExtensionByZeroModules.resRing U O)
  let φa : (ExtensionByZeroModules.jShriek U O).obj unitU ⟶ SheafOfModules.unit O :=
    (jShriekUnitHomLinearEquiv s U).symm a
  let cU := jShriekUnitCounit O U
  let sa := (ringStalkRingEquiv X x).symm (X.presheaf.germ U x hx a)
  let u : ExtensionByZeroModules.Usp U := ⟨x, hx⟩
  let stU := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u
  have hiso_unit_app : IsIso (adj.unit.app unitU) :=
    (NatTrans.isIso_iff_isIso_app adj.unit).mp
      (ExtensionByZeroModules.isIso_jShriekAdjunction_unit U O) unitU
  have hiso_unit : IsIso (stU.map ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U O)).map
      (adj.unit.app unitU))) :=
    isIso_map' stU (isIso_map' (ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U O)) hiso_unit_app)
  have hsec_eq : ∀ (V : Opens (ExtensionByZeroModules.Usp U))
      (r : (ExtensionByZeroModules.resRing U O).obj.obj (op V)),
      (adj.homEquiv unitU (SheafOfModules.unit O) φa).val.app (op V) r =
        let rV : (ExtensionByZeroModules.resRing U O).obj.obj (op V) :=
          (X.presheaf.map (homOfLE (opens_imF_le_self U V)).op).hom a
        rV • (adj.homEquiv unitU (SheafOfModules.unit O) cU).val.app (op V) r := fun V r => by
    let rV : Γ(X, (TopCat.Presheaf.imF U).obj V) :=
      (X.presheaf.map (homOfLE (opens_imF_le_self U V)).op).hom a
    let rΓ : Γ(X, (TopCat.Presheaf.imF U).obj V) := r
    let fV := (adj.homEquiv unitU (SheafOfModules.unit O) φa).val.app (op V)
    have ha_app : jShriekUnitHomLinearEquiv s U φa = a :=
      (jShriekUnitHomLinearEquiv s U).apply_symm_apply a
    have hc_app : adj.homEquiv unitU (SheafOfModules.unit O) cU = (resUnitIso O U).hom :=
      homEquiv_jShriekUnitCounit O U
    rw [hc_app]
    have hres_1 : (resUnitIso O U).hom.val.app (op V) r = r := rfl
    rw [hres_1]
    let i : (op (⊤ : Opens (ExtensionByZeroModules.Usp U))) ⟶ op V := (homOfLE le_top).op
    let oneTop : unitU.val.obj (op ⊤) := (1 : Γ(X, (TopCat.Presheaf.imF U).obj ⊤))
    let oneV : unitU.val.obj (op V) := unitU.val.map i oneTop
    let rU : unitU.val.obj (op V) := r
    have honeV : oneV = (1 : Γ(X, (TopCat.Presheaf.imF U).obj V)) :=
      PresheafOfModules.unit_map_one (ExtensionByZeroModules.resRing U O).obj i
    have hrU : rU = r • oneV := by
      let oneV_R : Γ(X, (TopCat.Presheaf.imF U).obj V) := oneV
      change rΓ = rΓ * oneV_R; have honeV_R : oneV_R = 1 := honeV; rw [honeV_R, mul_one]
    have hsm : fV rU = r • fV oneV := by
      rw [hrU]
      exact fV.hom.map_smul r oneV
    have hnat : fV oneV = ((ExtensionByZeroModules.jStar U O).obj (SheafOfModules.unit O)).val.map i
        ((adj.homEquiv unitU (SheafOfModules.unit O) φa).val.app (op ⊤) oneTop) :=
      PresheafOfModules.naturality_apply (adj.homEquiv unitU (SheafOfModules.unit O) φa).val i oneTop
    have htop1 : (adj.homEquiv unitU (SheafOfModules.unit O) φa).val.app (op ⊤) oneTop =
        (X.presheaf.map (homOfLE (opens_imF_top_eq U).le).op).hom a := by
      have hresTop : (X.presheaf.map (homOfLE (opens_imF_top_eq U).ge).op).hom
          ((adj.homEquiv unitU (SheafOfModules.unit O) φa).val.app (op ⊤) oneTop) = a := ha_app
      have hcomp := congrArg (X.presheaf.map (homOfLE (opens_imF_top_eq U).le).op).hom hresTop
      change ((X.presheaf.map (homOfLE (opens_imF_top_eq U).ge).op ≫
        X.presheaf.map (homOfLE (opens_imF_top_eq U).le).op).hom _) = _ at hcomp
      rw [← Functor.map_comp, show (homOfLE (opens_imF_top_eq U).ge).op ≫
          (homOfLE (opens_imF_top_eq U).le).op = 𝟙 _ from opens_op_eq _ _,
        X.presheaf.map_id] at hcomp
      exact hcomp
    let rV' : (ExtensionByZeroModules.resRing U O).obj.obj (op V) := rV
    change fV rU = rV' • r; rw [hsm, hnat, htop1]
    change rΓ * ((X.presheaf.map (homOfLE (opens_imF_top_eq U).le).op ≫
        X.presheaf.map ((TopCat.Presheaf.imF U).map i.unop).op).hom a) = rV * rΓ
    rw [← Functor.map_comp, show (homOfLE (opens_imF_top_eq U).le).op ≫
        ((TopCat.Presheaf.imF U).map i.unop).op =
      (homOfLE (opens_imF_le_self U V)).op from opens_op_eq _ _, mul_comm]
  let hres_iso := TopCat.Presheaf.stalkRestrictIso U
    ((ExtensionByZeroModules.toAb O).obj ((ExtensionByZeroModules.jShriek U O).obj unitU)) u
  let zAb : ((ExtensionByZeroModules.toAb O).obj
      ((ExtensionByZeroModules.jShriek U O).obj unitU)).stalk ((Opens.inclusion' U) u) := z
  let y := hres_iso.inv zAb
  let e_unit := asIso' hiso_unit
  obtain ⟨w, hw⟩ : ∃ w, (stU.map ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U O)).map
      (adj.unit.app unitU))).hom w = y :=
    ⟨e_unit.inv.hom y, by change (e_unit.inv ≫ e_unit.hom).hom y = y; rw [e_unit.inv_hom_id]; rfl⟩
  obtain ⟨V, hxV, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq unitU.val.presheaf w
  let g_r := TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) unitU.val.presheaf V u hxV r
  let u_g : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      ((TopCat.Presheaf.imF U).op ⋙ ((ExtensionByZeroModules.toAb O).obj
        ((ExtensionByZeroModules.jShriek U O).obj unitU))) u :=
    (stU.map ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U O)).map
      (adj.unit.app unitU))).hom g_r
  have h_ug_eq : u_g = y := hw
  have hz_eq : zAb = hres_iso.hom u_g := by
    rw [h_ug_eq]
    exact (Iso.inv_hom_id_apply hres_iso zAb).symm
  have hnat_a := TopCat.Presheaf.stalkRestrictIso_naturality U _ _
    ((ExtensionByZeroModules.toAb O).map φa) u
  have hnat_c := TopCat.Presheaf.stalkRestrictIso_naturality U _ _
    ((ExtensionByZeroModules.toAb O).map cU) u
  have hstep_a : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((Opens.inclusion' U) u)).map
        ((ExtensionByZeroModules.toAb O).map φa)).hom (hres_iso.hom u_g) =
      (TopCat.Presheaf.stalkRestrictIso U ((ExtensionByZeroModules.toAb O).obj (SheafOfModules.unit O)) u).hom
        ((stU.map (Functor.whiskerLeft (TopCat.Presheaf.imF U).op ((ExtensionByZeroModules.toAb O).map φa))).hom u_g) :=
    (ConcreteCategory.comp_apply _ _ u_g).symm.trans
      ((congrArg (fun k => k.hom u_g) hnat_a).symm.trans (ConcreteCategory.comp_apply _ _ u_g))
  have hstep_c : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((Opens.inclusion' U) u)).map
        ((ExtensionByZeroModules.toAb O).map cU)).hom (hres_iso.hom u_g) =
      (TopCat.Presheaf.stalkRestrictIso U ((ExtensionByZeroModules.toAb O).obj (SheafOfModules.unit O)) u).hom
        ((stU.map (Functor.whiskerLeft (TopCat.Presheaf.imF U).op ((ExtensionByZeroModules.toAb O).map cU))).hom u_g) :=
    (ConcreteCategory.comp_apply _ _ u_g).symm.trans
      ((congrArg (fun k => k.hom u_g) hnat_c).symm.trans (ConcreteCategory.comp_apply _ _ u_g))
  let jUnit := (ExtensionByZeroModules.jStar U O).obj (SheafOfModules.unit O)
  let jStalk := (AlgebraicGeometry.SheafOfModules.stalkFunctor
    (ExtensionByZeroModules.resRing U O) u).obj jUnit
  let uStalk := (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj (SheafOfModules.unit O)
  let f_res : jStalk → uStalk :=
    (TopCat.Presheaf.stalkRestrictIso U ((ExtensionByZeroModules.toAb O).obj (SheafOfModules.unit O)) u).hom
  let m_phi : jStalk :=
    (stU.map (Functor.whiskerLeft (TopCat.Presheaf.imF U).op ((ExtensionByZeroModules.toAb O).map φa))).hom u_g
  let m_cU : jStalk :=
    (stU.map (Functor.whiskerLeft (TopCat.Presheaf.imF U).op ((ExtensionByZeroModules.toAb O).map cU))).hom u_g
  let abRes := ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U O)
  let aV : (ExtensionByZeroModules.resRing U O).obj.obj (op V) := (X.presheaf.map (homOfLE (opens_imF_le_self U V)).op).hom a
  let f_φ : unitU.val.presheaf ⟶ jUnit.val.presheaf := abRes.map (adj.homEquiv unitU (SheafOfModules.unit O) φa)
  let f_c : unitU.val.presheaf ⟶ jUnit.val.presheaf := abRes.map (adj.homEquiv unitU (SheafOfModules.unit O) cU)
  let m_phi0 : jStalk := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u).map f_φ).hom g_r
  let m_cU0 : jStalk := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u).map f_c).hom g_r
  have hgerm_sm : m_phi0 =
      (TopCat.Presheaf.germ (C := RingCat.{u}) (ExtensionByZeroModules.resRing U O).obj V u hxV aV) • m_cU0 := by
    have hL : m_phi0 = TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) jUnit.val.presheaf V u hxV
        (((adj.homEquiv unitU (SheafOfModules.unit O) φa).val.app (op V)) r) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) V u hxV f_φ r
    have hR : m_cU0 = TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) jUnit.val.presheaf V u hxV
        (((adj.homEquiv unitU (SheafOfModules.unit O) cU).val.app (op V)) r) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) V u hxV f_c r
    rw [hL, hR, hsec_eq V r]; exact PresheafOfModules.germ_ringCat_smul jUnit.val u V hxV aV _
  have ha_germ : (TopCat.Presheaf.germ (C := RingCat.{u}) O.obj ((TopCat.Presheaf.imF U).obj V) x ⟨u, hxV, rfl⟩ aV) = sa := by
    apply (ringStalkRingEquiv X x).injective
    change ringStalkRingEquiv X x ((TopCat.Presheaf.germ (C := RingCat.{u}) O.obj
        ((TopCat.Presheaf.imF U).obj V) x ⟨u, hxV, rfl⟩).hom _) = ringStalkRingEquiv X x sa
    rw [ringStalkRingEquiv_germ X x ((TopCat.Presheaf.imF U).obj V) ⟨u, hxV, rfl⟩, (ringStalkRingEquiv X x).apply_symm_apply]
    exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (opens_imF_le_self U V)) x ⟨u, hxV, rfl⟩ a
  have hwhisk : m_phi = (TopCat.Presheaf.germ (C := RingCat.{u}) (ExtensionByZeroModules.resRing U O).obj V u hxV aV) • m_cU := by
    have hm_phi : m_phi = m_phi0 := stalk_whiskerLeft_unit_apply U u φa g_r
    have hm_cU : m_cU = m_cU0 := stalk_whiskerLeft_unit_apply U u cU g_r
    rw [hm_phi, hm_cU]; exact hgerm_sm
  have hL_st : ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φa).hom z = f_res m_phi := by
    change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((Opens.inclusion' U) u)).map
      ((ExtensionByZeroModules.toAb O).map φa)).hom zAb = f_res m_phi; rw [hz_eq, hstep_a]
  have hR_st : ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map cU).hom z = f_res m_cU := by
    change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((Opens.inclusion' U) u)).map
      ((ExtensionByZeroModules.toAb O).map cU)).hom zAb = f_res m_cU; rw [hz_eq, hstep_c]
  exact hL_st.trans ((congrArg f_res hwhisk).trans
    ((stalkRestrictIso_smul_unit U hx V hxV aV m_cU).trans (congrArg₂ (· • ·) ha_germ hR_st.symm)))

/-- `ModuleCat.extendScalars` preserves pointwise scalar multiplication on morphisms. -/
lemma extendScalars_map_eq_smul {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {A B : ModuleCat.{u} R} (f g : A ⟶ B) (r : R) (hfg : ∀ m : A, f.hom m = r • g.hom m)
    (z : (ModuleCat.extendScalars.{u, u, u} φ).obj A) :
    ((ModuleCat.extendScalars.{u, u, u} φ).map f).hom z =
      (φ r) • ((ModuleCat.extendScalars.{u, u, u} φ).map g).hom z := by
  let ext := ModuleCat.extendScalars.{u, u, u} φ
  let res := ModuleCat.restrictScalars.{u, u, u} φ
  let adjExt := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ
  let gScaled : ext.obj A ⟶ ext.obj B :=
    ModuleCat.ofHom (X := ext.obj A) (Y := ext.obj B)
      { toFun := fun w => (φ r) • (ext.map g).hom w
        map_add' := fun w₁ w₂ =>
          (congrArg ((φ r) • ·) ((ext.map g).hom.map_add w₁ w₂)).trans (smul_add (φ r) _ _)
        map_smul' := fun c w => by
          change (φ r) • (ext.map g).hom (c • w) = c • ((φ r) • (ext.map g).hom w)
          rw [(ext.map g).hom.map_smul, ← mul_smul, ← mul_smul, mul_comm (φ r) c] }
  have hEq : ext.map f = gScaled := by
    apply (adjExt.homEquiv A (ext.obj B)).injective
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    have hnat_f : ((adjExt.homEquiv A (ext.obj B)) (ext.map f)).hom m =
        (adjExt.unit.app B).hom (f.hom m) := by
      rw [adjExt.homEquiv_unit]
      exact congrArg (fun k : A ⟶ res.obj (ext.obj B) => k.hom m)
        (adjExt.unit.naturality f).symm
    have hnat_g : ((adjExt.homEquiv A (ext.obj B)) (ext.map g)).hom m =
        (adjExt.unit.app B).hom (g.hom m) := by
      rw [adjExt.homEquiv_unit]
      exact congrArg (fun k : A ⟶ res.obj (ext.obj B) => k.hom m)
        (adjExt.unit.naturality g).symm
    let uB : ext.obj B := (adjExt.unit.app B).hom (g.hom m)
    have hsm : (adjExt.unit.app B).hom (r • g.hom m) = (φ r) • uB := by
      rw [(adjExt.unit.app B).hom.map_smul]
      rfl
    have hL : ((adjExt.homEquiv A (ext.obj B)) (ext.map f)).hom m = (φ r) • uB :=
      hnat_f.trans ((congrArg (adjExt.unit.app B).hom (hfg m)).trans hsm)
    have hR : ((adjExt.homEquiv A (ext.obj B)) gScaled).hom m = (φ r) • uB := by
      have h1 : ((adjExt.homEquiv A (ext.obj B)) gScaled).hom m =
          (φ r) • ((adjExt.homEquiv A (ext.obj B)) (ext.map g)).hom m := by
        rw [adjExt.homEquiv_unit, adjExt.homEquiv_unit]; rfl
      rw [h1, hnat_g]; rfl
    exact hL.trans hR.symm
  exact congrArg (fun k : ext.obj A ⟶ ext.obj B => k.hom z) hEq

/-- `stalkBaseChange psh x'` preserves pointwise scalar multiplication on stalk morphisms. -/
lemma stalkBaseChange_map_eq_smul {X Y : AlgebraicGeometry.RingedSpace.{u, u}}
    (psh : X ⟶ Y) (x' : X.carrier)
    {A B : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y.carrier)
      (structureSheafRing Y).obj (psh.hom.base x'))}
    (f g : A ⟶ B)
    (r : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y.carrier)
      (structureSheafRing Y).obj (psh.hom.base x'))
    (hfg : ∀ m : A, f.hom m = r • g.hom m)
    (z : (Stacks.RingedSpace.stalkBaseChange psh x').obj A) :
    ((Stacks.RingedSpace.stalkBaseChange psh x').map f).hom z =
      ((Stacks.RingedSpace.stalkRingMap psh x').hom r) •
        ((Stacks.RingedSpace.stalkBaseChange psh x').map g).hom z :=
  @extendScalars_map_eq_smul _ _
    (Stacks.RingedSpace.structureStalkCommRing Y (psh.hom.base x'))
    (Stacks.RingedSpace.structureStalkCommRing X x')
    (Stacks.RingedSpace.stalkRingMap psh x').hom A B f g r hfg z

variable {k : Type u} [Field k] (C : SmoothCurve k) (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- The extension-by-zero adjunction counit on `p^*(j_{U!} 𝒪_U)` is an isomorphism. -/
lemma isIso_counit_pullback_jShriek (U : C.toScheme.Opens) :
    let p := baseChangeProj C Ω
    let psh := p.toLRSHom.toShHom
    let O := structureSheafRing C.toScheme.toRingedSpace
    let O' := structureSheafRing (C.baseChange Ω).toScheme.toRingedSpace
    let U' := p ⁻¹ᵁ U
    let src := (RingedSpaceModuleAdjunction.modulePullback psh).obj
      ((ExtensionByZeroModules.jShriek U O).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing U O)))
    IsIso ((ExtensionByZeroModules.jShriekAdjunction U' O').counit.app src) := by
  intro p psh O O' U' src
  have hzero_off : ∀ x' : (C.baseChange Ω).toScheme, x' ∉ U' →
      IsZero (TopCat.Presheaf.stalk (X := (C.baseChange Ω).toScheme) src.val.presheaf x') := by
    intro x' hx'
    have hx : p.base x' ∉ U := hx'
    have h0 := ExtensionByZeroModules.isZero_stalk_jShriek U O
      (SheafOfModules.unit (ExtensionByZeroModules.resRing U O)) (p.base x') hx
    rw [← AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff] at h0 ⊢
    refine IsZero.of_iso ?_ (Stacks.RingedSpace.stalkModulePullbackIso psh x' _)
    exact Functor.map_isZero _ h0
  exact ExtensionByZeroModules.counit_isIso_of_stalk_isZero U' O' src hzero_off

/-- For an open `U : C.Opens`, `p^* (j_{U!} 𝒪_U) ≅ j_{(p⁻¹ᵁ U)!} 𝒪_{p⁻¹ᵁ U}`. -/
def pullbackJShriekUnitIso (U : C.toScheme.Opens) :
    let p := baseChangeProj C Ω
    let U' := p ⁻¹ᵁ U
    (RingedSpaceModuleAdjunction.modulePullback p.toLRSHom.toShHom).obj
        ((ExtensionByZeroModules.jShriek U C.toScheme.ringCatSheaf).obj
          (SheafOfModules.unit (ExtensionByZeroModules.resRing U C.toScheme.ringCatSheaf))) ≅
      (ExtensionByZeroModules.jShriek U' (C.baseChange Ω).toScheme.ringCatSheaf).obj
        (SheafOfModules.unit (ExtensionByZeroModules.resRing U'
          (C.baseChange Ω).toScheme.ringCatSheaf)) := by
  let p := baseChangeProj C Ω
  let psh := p.toLRSHom.toShHom
  let O := structureSheafRing C.toScheme.toRingedSpace
  let O' := structureSheafRing (C.baseChange Ω).toScheme.toRingedSpace
  let U' := p ⁻¹ᵁ U
  let unitU := SheafOfModules.unit (ExtensionByZeroModules.resRing U O)
  let unitU' := SheafOfModules.unit (ExtensionByZeroModules.resRing U' O')
  let cU := jShriekUnitCounit O U
  let ψ1 : (RingedSpaceModuleAdjunction.modulePullback psh).obj ((ExtensionByZeroModules.jShriek U O).obj unitU) ⟶ SheafOfModules.unit O' :=
    (RingedSpaceModuleAdjunction.modulePullback psh).map cU ≫ (pullbackUnitIso C Ω).hom
  let src := (RingedSpaceModuleAdjunction.modulePullback psh).obj ((ExtensionByZeroModules.jShriek U O).obj unitU)
  let ε' := (ExtensionByZeroModules.jShriekAdjunction U' O').counit.app src
  have instIso_ε' : IsIso ε' := isIso_counit_pullback_jShriek C Ω U
  let φ_res : (ExtensionByZeroModules.jStar U' O').obj src ⟶ unitU' := (ExtensionByZeroModules.jStar U' O').map ψ1 ≫ (resUnitIso O' U').inv
  let mapR : (ExtensionByZeroModules.jShriek U' O').obj ((ExtensionByZeroModules.jStar U' O').obj src) ⟶ (ExtensionByZeroModules.jShriek U' O').obj unitU' :=
    (ExtensionByZeroModules.jShriek U' O').map φ_res
  have instIso_mapR : IsIso mapR := by
    refine ExtensionByZeroModules.isIso_of_stalk_isIso O' mapR fun x' => ?_
    by_cases hx' : x' ∈ U'
    · let u' : ExtensionByZeroModules.Usp U' := ⟨x', hx'⟩
      have hstalk_cU := isIso_stalk_jShriekUnitCounit O (U := U) (x := p.base x') hx'
      have hstalk_cU_mod : IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor O (p.base x')).map cU) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr
          ((ConcreteCategory.isIso_iff_bijective
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (p.base x')).map
              ((ExtensionByZeroModules.toAb O).map cU))).mp hstalk_cU)
      let isoPBx := Stacks.RingedSpace.stalkModulePullbackFunctorIso psh x'
      have eNat : (AlgebraicGeometry.SheafOfModules.stalkFunctor O' x').map
            ((RingedSpaceModuleAdjunction.modulePullback psh).map cU) ≫
            isoPBx.hom.app (SheafOfModules.unit O) =
          isoPBx.hom.app ((ExtensionByZeroModules.jShriek U O).obj unitU) ≫
            (Stacks.RingedSpace.stalkBaseChange psh x').map
              ((AlgebraicGeometry.SheafOfModules.stalkFunctor O (p.base x')).map cU) :=
        isoPBx.hom.naturality cU
      have hcomp : IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor O' x').map
            ((RingedSpaceModuleAdjunction.modulePullback psh).map cU) ≫
            isoPBx.hom.app (SheafOfModules.unit O)) :=
        (congrArg IsIso eNat).mpr
          (isIso_comp' (isoPBx.app ((ExtensionByZeroModules.jShriek U O).obj unitU)).isIso_hom
            (isIso_map' _ hstalk_cU_mod))
      have hstalk_pbcU : IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor O' x').map
          ((RingedSpaceModuleAdjunction.modulePullback psh).map cU)) :=
        let eg := isoPBx.app (SheafOfModules.unit O)
        have hf_eq : (AlgebraicGeometry.SheafOfModules.stalkFunctor O' x').map
              ((RingedSpaceModuleAdjunction.modulePullback psh).map cU) =
            ((AlgebraicGeometry.SheafOfModules.stalkFunctor O' x').map
              ((RingedSpaceModuleAdjunction.modulePullback psh).map cU) ≫ eg.hom) ≫ eg.inv :=
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) eg.hom_inv_id).trans (Category.comp_id _))).symm
        (congrArg IsIso hf_eq).mpr (isIso_comp' hcomp eg.isIso_inv)
      have hstalk_ψ1 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x').map
          ((ExtensionByZeroModules.toAb O').map ψ1)) :=
        have hm : IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor O' x').map ψ1) :=
          (congrArg IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor O' x').map_comp
            ((RingedSpaceModuleAdjunction.modulePullback psh).map cU)
            (pullbackUnitIso C Ω).hom)).mpr
            (isIso_comp' hstalk_pbcU (isIso_map' _ (pullbackUnitIso C Ω).isIso_hom))
        isIso_map' (forget₂ _ AddCommGrpCat.{u}) hm
      have hw1 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
          ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map ((ExtensionByZeroModules.jStar U' O').map ψ1))) :=
        (TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff U' _ _ ((ExtensionByZeroModules.toAb O').map ψ1) u').mpr hstalk_ψ1
      have hw_φ : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
          ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map φ_res)) :=
        have hφ_comp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map φ_res) =
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map
                ((ExtensionByZeroModules.jStar U' O').map ψ1)) ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map
                (resUnitIso O' U').inv) :=
          (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
            ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map_comp _ _)).trans
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map_comp _ _)
        (congrArg IsIso hφ_comp).mpr
          (isIso_comp' hw1 (isIso_map' _ (isIso_map' _ (resUnitIso O' U').symm.isIso_hom)))
      have hnat : (ExtensionByZeroModules.jShriekAdjunction U' O').unit.app
            ((ExtensionByZeroModules.jStar U' O').obj src) ≫
            (ExtensionByZeroModules.jStar U' O').map mapR =
          φ_res ≫ (ExtensionByZeroModules.jShriekAdjunction U' O').unit.app unitU' :=
        ((ExtensionByZeroModules.jShriekAdjunction U' O').unit.naturality φ_res).symm
      have instUnitU' : IsIso ((ExtensionByZeroModules.jShriekAdjunction U' O').unit.app ((ExtensionByZeroModules.jStar U' O').obj src)) :=
        (NatTrans.isIso_iff_isIso_app _).mp (ExtensionByZeroModules.isIso_jShriekAdjunction_unit U' O') _
      have instUnitR : IsIso ((ExtensionByZeroModules.jShriekAdjunction U' O').unit.app unitU') :=
        (NatTrans.isIso_iff_isIso_app _).mp (ExtensionByZeroModules.isIso_jShriekAdjunction_unit U' O') unitU'
      have hw_jstar : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
          ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map
            ((ExtensionByZeroModules.jStar U' O').map mapR))) :=
        have hcomp_j : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map
                ((ExtensionByZeroModules.jShriekAdjunction U' O').unit.app
                    ((ExtensionByZeroModules.jStar U' O').obj src) ≫
                  (ExtensionByZeroModules.jStar U' O').map mapR)) =
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map
                ((ExtensionByZeroModules.jShriekAdjunction U' O').unit.app
                    ((ExtensionByZeroModules.jStar U' O').obj src))) ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map
                ((ExtensionByZeroModules.jStar U' O').map mapR)) :=
          (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
            ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map_comp _ _)).trans
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map_comp _ _)
        have hnat_j : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map
                ((ExtensionByZeroModules.jShriekAdjunction U' O').unit.app
                    ((ExtensionByZeroModules.jStar U' O').obj src) ≫
                  (ExtensionByZeroModules.jStar U' O').map mapR)) =
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map φ_res) ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map
                ((ExtensionByZeroModules.jShriekAdjunction U' O').unit.app unitU')) :=
          (congrArg (fun k => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
            ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map k)) hnat).trans
            ((congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
              ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map_comp _ _)).trans
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map_comp _ _))
        have hm : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} u').map
            ((ExtensionByZeroModules.toAb (ExtensionByZeroModules.resRing U' O')).map
              ((ExtensionByZeroModules.jShriekAdjunction U' O').unit.app
                  ((ExtensionByZeroModules.jStar U' O').obj src) ≫
                (ExtensionByZeroModules.jStar U' O').map mapR))) :=
          (congrArg IsIso hnat_j).mpr
            (isIso_comp' hw_φ (isIso_map' _ (isIso_map' _ instUnitR)))
        isIso_of_comp_left' (isIso_map' _ (isIso_map' _ instUnitU'))
          ((congrArg IsIso hcomp_j).mp hm)
      exact (TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff U' _ _
        ((ExtensionByZeroModules.toAb O').map mapR) u').mp hw_jstar
    · exact (ExtensionByZeroModules.isZero_stalk_jShriek U' O' _ x' hx').isIso
        (ExtensionByZeroModules.isZero_stalk_jShriek U' O' _ x' hx') _
  exact (asIso' instIso_ε').symm ≪≫ asIso' instIso_mapR

/-- Triangle compatibility of `pullbackJShriekUnitIso` with `jShriekUnitCounit`. -/
theorem pullbackJShriekUnitIso_inv_comp_counit (U : C.toScheme.Opens) :
    let p := baseChangeProj C Ω
    let U' := p ⁻¹ᵁ U
    (pullbackJShriekUnitIso C Ω U).inv ≫
        (RingedSpaceModuleAdjunction.modulePullback p.toLRSHom.toShHom).map
          (jShriekUnitCounit C.toScheme.ringCatSheaf U) ≫
        (pullbackUnitIso C Ω).hom =
      jShriekUnitCounit (C.baseChange Ω).toScheme.ringCatSheaf U' := by
  let p := baseChangeProj C Ω; let psh := p.toLRSHom.toShHom
  let O := structureSheafRing C.toScheme.toSheafedSpace; let O' := structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace
  let U' := p ⁻¹ᵁ U; let unitU := SheafOfModules.unit (ExtensionByZeroModules.resRing U O)
  let unitU' := SheafOfModules.unit (ExtensionByZeroModules.resRing U' O')
  let src := (RingedSpaceModuleAdjunction.modulePullback psh).obj ((ExtensionByZeroModules.jShriek U O).obj unitU)
  let eIso : src ≅ (ExtensionByZeroModules.jShriek U' O').obj unitU' := pullbackJShriekUnitIso C Ω U
  let uIso : (RingedSpaceModuleAdjunction.modulePullback psh).obj (SheafOfModules.unit O) ≅ SheafOfModules.unit O' := pullbackUnitIso C Ω
  let ψ1 : src ⟶ SheafOfModules.unit O' :=
    (RingedSpaceModuleAdjunction.modulePullback psh).map (jShriekUnitCounit O U) ≫ uIso.hom
  have hnat := (ExtensionByZeroModules.jShriekAdjunction U' O').counit.naturality ψ1
  have hε' := isIso_counit_pullback_jShriek C Ω U
  let eε' := asIso' hε'
  change eIso.inv ≫ ψ1 = jShriekUnitCounit O' U'
  refine (Iso.inv_comp_eq eIso).mpr ?_
  change ψ1 = (eε'.inv ≫ (ExtensionByZeroModules.jShriek U' O').map
      ((ExtensionByZeroModules.jStar U' O').map ψ1 ≫ (resUnitIso O' U').inv)) ≫
    jShriekUnitCounit O' U'
  rw [Category.assoc]
  refine (Iso.eq_inv_comp eε').mpr ?_
  refine Eq.trans hnat.symm ?_
  dsimp only [jShriekUnitCounit]
  rw [← Category.assoc ((ExtensionByZeroModules.jShriek U' O').map _), ← Functor.map_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl

/-- `pullbackJShriekUnitIso` intertwines `(jShriekUnitHomLinearEquiv C.str U).symm a` with
`(jShriekUnitHomLinearEquiv C_Ω.str (p⁻¹ᵁ U)).symm ((p.app U).hom a)`. -/
theorem pullbackJShriekUnitIso_inv_comp_symm (U : C.toScheme.Opens) (a : Γ(C.toScheme, U)) :
    let p := baseChangeProj C Ω
    let U' := p ⁻¹ᵁ U
    (pullbackJShriekUnitIso C Ω U).inv ≫
        (RingedSpaceModuleAdjunction.modulePullback p.toLRSHom.toShHom).map
          ((jShriekUnitHomLinearEquiv C.str U).symm a) ≫
        (pullbackUnitIso C Ω).hom =
      (jShriekUnitHomLinearEquiv (C.baseChange Ω).str U').symm ((p.app U).hom a) := by
  let p := baseChangeProj C Ω; let psh := p.toLRSHom.toShHom
  let O := structureSheafRing C.toScheme.toSheafedSpace; let O' := structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace
  let U' := p ⁻¹ᵁ U; let unitU := SheafOfModules.unit (ExtensionByZeroModules.resRing U O)
  let unitU' := SheafOfModules.unit (ExtensionByZeroModules.resRing U' O')
  let eIso : (RingedSpaceModuleAdjunction.modulePullback psh).obj ((ExtensionByZeroModules.jShriek U O).obj unitU) ≅
    (ExtensionByZeroModules.jShriek U' O').obj unitU' := pullbackJShriekUnitIso C Ω U
  let uIso : (RingedSpaceModuleAdjunction.modulePullback psh).obj (SheafOfModules.unit O) ≅ SheafOfModules.unit O' := pullbackUnitIso C Ω
  let φa : (ExtensionByZeroModules.jShriek U O).obj unitU ⟶ SheafOfModules.unit O := (jShriekUnitHomLinearEquiv C.str U).symm a
  let φa' : (ExtensionByZeroModules.jShriek U' O').obj unitU' ⟶ SheafOfModules.unit O' :=
    (jShriekUnitHomLinearEquiv (C.baseChange Ω).str U').symm ((p.app U).hom a)
  change eIso.inv ≫ (RingedSpaceModuleAdjunction.modulePullback psh).map φa ≫ uIso.hom = φa'
  refine sheafOfModules_hom_ext_of_stalk O' fun x' => ?_
  by_cases hx' : x' ∈ U'
  · have hx : psh.hom.base x' ∈ U := hx'
    let sa_C := (ringStalkRingEquiv C.toScheme (psh.hom.base x')).symm (C.toScheme.presheaf.germ U (psh.hom.base x') hx a)
    let sa_CΩ := (ringStalkRingEquiv (C.baseChange Ω).toScheme x').symm
      ((C.baseChange Ω).toScheme.presheaf.germ U' x' hx' ((p.app U).hom a))
    let stC := AlgebraicGeometry.SheafOfModules.stalkFunctor O (psh.hom.base x')
    let stCΩ := AlgebraicGeometry.SheafOfModules.stalkFunctor O' x'
    have hL_c : ∀ m, (stC.map φa).hom m =
        sa_C • (stC.map (jShriekUnitCounit O U)).hom m :=
      fun m => stalkFunctor_jShriekUnitHom_symm C.str U a hx m
    have hR_c : ∀ z, (stCΩ.map φa').hom z =
        sa_CΩ • (stCΩ.map (jShriekUnitCounit O' U')).hom z :=
      fun z => stalkFunctor_jShriekUnitHom_symm (C.baseChange Ω).str U' ((p.app U).hom a) hx' z
    let isoPB := Stacks.RingedSpace.stalkModulePullbackFunctorIso psh x'
    let sb := Stacks.RingedSpace.stalkBaseChange psh x'
    have hnat_pb' : stCΩ.map ((RingedSpaceModuleAdjunction.modulePullback psh).map φa) =
        (isoPB.hom.app ((ExtensionByZeroModules.jShriek U O).obj unitU) ≫
          sb.map (stC.map φa)) ≫
          isoPB.inv.app (SheafOfModules.unit O) :=
      have h1 : isoPB.inv.app ((ExtensionByZeroModules.jShriek U O).obj unitU) ≫
            stCΩ.map ((RingedSpaceModuleAdjunction.modulePullback psh).map φa) =
          sb.map (stC.map φa) ≫ isoPB.inv.app (SheafOfModules.unit O) :=
        (isoPB.inv.naturality φa).symm
      (Category.id_comp _).symm.trans
        ((congrArg (· ≫ _) (isoPB.app ((ExtensionByZeroModules.jShriek U O).obj unitU)).hom_inv_id.symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (isoPB.hom.app _ ≫ ·) h1).trans (Category.assoc _ _ _).symm)))
    have hnat_cU' : stCΩ.map ((RingedSpaceModuleAdjunction.modulePullback psh).map
          (jShriekUnitCounit O U)) =
        (isoPB.hom.app ((ExtensionByZeroModules.jShriek U O).obj unitU) ≫
          sb.map (stC.map (jShriekUnitCounit O U))) ≫
          isoPB.inv.app (SheafOfModules.unit O) :=
      have h1 : isoPB.inv.app ((ExtensionByZeroModules.jShriek U O).obj unitU) ≫
            stCΩ.map ((RingedSpaceModuleAdjunction.modulePullback psh).map
              (jShriekUnitCounit O U)) =
          sb.map (stC.map (jShriekUnitCounit O U)) ≫
            isoPB.inv.app (SheafOfModules.unit O) :=
        (isoPB.inv.naturality (jShriekUnitCounit O U)).symm
      (Category.id_comp _).symm.trans
        ((congrArg (· ≫ _) (isoPB.app ((ExtensionByZeroModules.jShriek U O).obj unitU)).hom_inv_id.symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (isoPB.hom.app _ ≫ ·) h1).trans (Category.assoc _ _ _).symm)))
    have hring_sa : (Stacks.RingedSpace.stalkRingMap psh x').hom sa_C = sa_CΩ := by
      apply (ringStalkRingEquiv (C.baseChange Ω).toScheme x').injective
      have h1 : ringStalkRingEquiv C.toScheme (p.base x') sa_C = C.toScheme.presheaf.germ U (p.base x') hx a :=
        (ringStalkRingEquiv C.toScheme (p.base x')).apply_symm_apply _
      have h2 : ringStalkRingEquiv (C.baseChange Ω).toScheme x' sa_CΩ =
          (C.baseChange Ω).toScheme.presheaf.germ U' x' hx' ((p.app U).hom a) :=
        (ringStalkRingEquiv (C.baseChange Ω).toScheme x').apply_symm_apply _
      exact (ringStalkRingEquiv_stalkRingMap Ω x' sa_C).trans
        ((congrArg (p.stalkMap x').hom h1).trans ((Scheme.Hom.germ_stalkMap_apply p U x' hx a).trans h2.symm))
    have hsb_smul : ∀ z, (sb.map (stC.map φa)).hom z =
        sa_CΩ • (sb.map (stC.map (jShriekUnitCounit O U))).hom z := fun z =>
      (stalkBaseChange_map_eq_smul psh x' _ _ sa_C hL_c z).trans
        (congrArg (· • (sb.map (stC.map (jShriekUnitCounit O U))).hom z) hring_sa)
    have hcU_eq : eIso.inv ≫ (RingedSpaceModuleAdjunction.modulePullback psh).map (jShriekUnitCounit O U) ≫
          uIso.hom =
        jShriekUnitCounit O' U' := pullbackJShriekUnitIso_inv_comp_counit C Ω U
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    rw [Functor.map_comp, Functor.map_comp, hnat_pb']
    let z₀ := (isoPB.hom.app ((ExtensionByZeroModules.jShriek U O).obj unitU)).hom
      ((stCΩ.map eIso.inv).hom z)
    change (stCΩ.map uIso.hom).hom
        ((isoPB.inv.app (SheafOfModules.unit O)).hom
          ((sb.map (stC.map φa)).hom z₀)) = _
    rw [hsb_smul z₀, (isoPB.inv.app (SheafOfModules.unit O)).hom.map_smul,
      (stCΩ.map uIso.hom).hom.map_smul]
    change sa_CΩ • ((stCΩ.map eIso.inv ≫
        ((isoPB.hom.app ((ExtensionByZeroModules.jShriek U O).obj unitU) ≫
          sb.map (stC.map (jShriekUnitCounit O U))) ≫
          isoPB.inv.app (SheafOfModules.unit O)) ≫
        stCΩ.map uIso.hom).hom z) = _
    rw [← hnat_cU', ← Functor.map_comp, ← Functor.map_comp, hcU_eq]
    exact (hR_c z).symm
  · have hz1 : IsZero (TopCat.Presheaf.stalk (X := (C.baseChange Ω).toScheme)
        ((ExtensionByZeroModules.jShriek U' O').obj unitU').val.presheaf x') :=
      ExtensionByZeroModules.isZero_stalk_jShriek U' O' unitU' x' hx'
    rw [← AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff] at hz1
    exact hz1.eq_of_src _ _

/-- `pullbackJShriekUnitIso` intertwines multiplication by `m` on `U` with multiplication by `p.app U m` on `p⁻¹ᵁ U`. -/
theorem pullbackJShriekUnitIso_map_smul (U : C.toScheme.Opens) (m : Γ(C.toScheme, U)) :
    let p := baseChangeProj C Ω
    let U' := p ⁻¹ᵁ U
    (pullbackJShriekUnitIso C Ω U).inv ≫
        (RingedSpaceModuleAdjunction.modulePullback p.toLRSHom.toShHom).map
          ((ExtensionByZeroModules.jShriek U C.toScheme.ringCatSheaf).map
            (jShriekSmulUnit C.toScheme U m)) ≫
        (pullbackJShriekUnitIso C Ω U).hom =
      (ExtensionByZeroModules.jShriek U' (C.baseChange Ω).toScheme.ringCatSheaf).map
        (jShriekSmulUnit (C.baseChange Ω).toScheme U' ((p.app U).hom m)) := by
  let p := baseChangeProj C Ω; let psh := p.toLRSHom.toShHom
  let O := structureSheafRing C.toScheme.toSheafedSpace; let O' := structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace
  let U' := p ⁻¹ᵁ U; let unitU := SheafOfModules.unit (ExtensionByZeroModules.resRing U O)
  let unitU' := SheafOfModules.unit (ExtensionByZeroModules.resRing U' O')
  let eIso : (RingedSpaceModuleAdjunction.modulePullback psh).obj ((ExtensionByZeroModules.jShriek U O).obj unitU) ≅
    (ExtensionByZeroModules.jShriek U' O').obj unitU' := pullbackJShriekUnitIso C Ω U
  let uIso : (RingedSpaceModuleAdjunction.modulePullback psh).obj (SheafOfModules.unit O) ≅ SheafOfModules.unit O' := pullbackUnitIso C Ω
  let smC : unitU ⟶ unitU := jShriekSmulUnit C.toScheme U m
  let smCΩ : unitU' ⟶ unitU' := jShriekSmulUnit (C.baseChange Ω).toScheme U' ((p.app U).hom m)
  let cU := jShriekUnitCounit O U; let cU' := jShriekUnitCounit O' U'
  let φm : (ExtensionByZeroModules.jShriek U O).obj unitU ⟶ SheafOfModules.unit O := (jShriekUnitHomLinearEquiv C.str U).symm m
  let φm' : (ExtensionByZeroModules.jShriek U' O').obj unitU' ⟶ SheafOfModules.unit O' :=
    (jShriekUnitHomLinearEquiv (C.baseChange Ω).str U').symm ((p.app U).hom m)
  change eIso.inv ≫ (RingedSpaceModuleAdjunction.modulePullback psh).map
      ((ExtensionByZeroModules.jShriek U O).map smC) ≫ eIso.hom =
    (ExtensionByZeroModules.jShriek U' O').map smCΩ
  suffices hpost : (eIso.inv ≫
      (RingedSpaceModuleAdjunction.modulePullback psh).map
        ((ExtensionByZeroModules.jShriek U O).map smC) ≫ eIso.hom) ≫ cU' =
      (ExtensionByZeroModules.jShriek U' O').map smCΩ ≫ cU' by
    let adj' := ExtensionByZeroModules.jShriekAdjunction U' O'
    apply (adj'.homEquiv unitU' ((ExtensionByZeroModules.jShriek U' O').obj unitU')).injective
    let e_j := asIso' (isIso_jStar_map_jShriekUnitCounit O' U')
    apply (cancel_mono e_j.hom).mp
    change ((adj'.homEquiv unitU' ((ExtensionByZeroModules.jShriek U' O').obj unitU')) _) ≫
        (ExtensionByZeroModules.jStar U' O').map cU' =
      ((adj'.homEquiv unitU' ((ExtensionByZeroModules.jShriek U' O').obj unitU')) _) ≫
        (ExtensionByZeroModules.jStar U' O').map cU'
    rw [adj'.homEquiv_unit, adj'.homEquiv_unit, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hpost]
  have hm_eq0 : (ExtensionByZeroModules.jShriek U C.toScheme.ringCatSheaf).map
        (jShriekSmulUnit C.toScheme U m) ≫
      jShriekUnitCounit C.toScheme.ringCatSheaf U = (jShriekUnitHomLinearEquiv C.str U).symm m := by
    apply (jShriekUnitHomLinearEquiv C.str U).injective
    rw [jShriekUnitHomLinearEquiv_precomp_smul, jShriekUnitCounit_eq_symm_one C.str U,
      (jShriekUnitHomLinearEquiv C.str U).apply_symm_apply,
      (jShriekUnitHomLinearEquiv C.str U).apply_symm_apply, mul_one]
  have hm'_eq0 : (ExtensionByZeroModules.jShriek U' (C.baseChange Ω).toScheme.ringCatSheaf).map
        (jShriekSmulUnit (C.baseChange Ω).toScheme U' ((p.app U).hom m)) ≫
      jShriekUnitCounit (C.baseChange Ω).toScheme.ringCatSheaf U' =
      (jShriekUnitHomLinearEquiv (C.baseChange Ω).str U').symm ((p.app U).hom m) := by
    apply (jShriekUnitHomLinearEquiv (C.baseChange Ω).str U').injective
    rw [jShriekUnitHomLinearEquiv_precomp_smul, jShriekUnitCounit_eq_symm_one (C.baseChange Ω).str U',
      (jShriekUnitHomLinearEquiv (C.baseChange Ω).str U').apply_symm_apply,
      (jShriekUnitHomLinearEquiv (C.baseChange Ω).str U').apply_symm_apply, mul_one]
  have hm_eq : (ExtensionByZeroModules.jShriek U O).map smC ≫ cU = φm := hm_eq0
  have hm'_eq : (ExtensionByZeroModules.jShriek U' O').map smCΩ ≫ cU' = φm' := hm'_eq0
  have hcU'_eq : eIso.inv ≫ (RingedSpaceModuleAdjunction.modulePullback psh).map cU ≫ uIso.hom = cU' :=
    pullbackJShriekUnitIso_inv_comp_counit C Ω U
  have hsymm : eIso.inv ≫ (RingedSpaceModuleAdjunction.modulePullback psh).map φm ≫ uIso.hom = φm' :=
    pullbackJShriekUnitIso_inv_comp_symm C Ω U m
  rw [hm'_eq, Category.assoc, Category.assoc, ← hcU'_eq, Iso.hom_inv_id_assoc,
    ← Category.assoc ((RingedSpaceModuleAdjunction.modulePullback psh).map _),
    ← Functor.map_comp, hm_eq]
  exact hsymm

end PullbackJShriek

end SimplyBranched
