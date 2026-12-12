/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.ExtLocal
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Etale.Kaehler
public import StacksFrontier.Topology.Sheaves.Functors.Module.FlatPullback
public import StacksFrontier.Topology.Sheaves.Modules.StalkExactness
public import StacksFrontier.Topology.Sheaves.RingedSpace.FlatModulePullback
public import StacksFrontier.Topology.Sheaves.RingedSpace.ModulePullbackUnit
public import StacksFrontier.Topology.Sheaves.RingedSpace.StalkModulePullback

/-!
# Base Change for `curveCoverCotangentSheaf` (Setup for Spencer Lemma 2.6)

This module provides:
1. `SimplyBranched.finiteDimensional_extOne_cotangent`: `Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C)` is
   finite-dimensional over `k`.
2. `SimplyBranched.baseChangeProj`, its flatness (`Flat`, `AlgebraicGeometry.IsFlat`),
   affineness (`IsAffineHom`), exactness of `modulePullback`, `pullbackUnitIso`, and
   `Algebra.IsPushout` on affine preimages.
3. `SimplyBranched.pullbackCotangentIso`: the canonical isomorphism
   `p^* (curveCoverCotangentSheaf π) ≅ curveCoverCotangentSheaf (π.baseChange Ω)`
   proved stalkwise via `stalkKaehlerBaseChangeMap` and `stalkModulePullbackFunctorIso`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

open SimplyBranched.Deformation SimplyBranched.CurveCover

namespace SimplyBranched

attribute [local instance] HasDerivedCategory.standard

/-! ### Section 1: Finite dimensionality of `Ext¹(Ω_{C/D}, 𝒪_C)` -/

section FiniteDimensional

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k} (π : CurveCover k C D)

/-- `Ext¹_{𝒪_C}(Ω_{C/D}, 𝒪_C)` is finite-dimensional over `k`. -/
theorem finiteDimensional_extOne_cotangent :
    @Module.Finite k
      (Abelian.Ext.{u} (curveCoverCotangentSheaf π)
        (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) _ _
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) := by
  classical
  obtain ⟨charts⟩ := nonempty_isolatingCharts π
  let e := extOne_cotangent_equiv_pi_chartQuot π charts.V charts.W
    charts.hV charts.hW charts.hzW charts.hWV charts.hW_iso charts.hstdV charts.hstdW
  have hfin : ∀ z : ramificationSupportFinset π,
      @Module.Finite k (Γ(C.toScheme, charts.W z) ⧸
        Ideal.span {isolatingChartGen π charts z}) _ _
        (idealQuotientModuleOf (schemeSectionScalarHom C.str (op (charts.W z))).toAlgebra
          (Ideal.span {isolatingChartGen π charts z})) := fun z => by
    have hspec := (chart_shortExact_jShriek π (charts.hV z) (charts.hW z) (charts.hWV z)
      ⟨⟨z.1, charts.hzW z⟩⟩ (charts.hstdV z) (charts.hstdW z)).choose_spec.choose_spec.choose_spec.choose_spec
    exact finite_sectionQuot_of_chart π z.2 (charts.hW z) (charts.hzW z) (charts.hW_iso z)
      (isolatingChartGen π charts z) hspec.2.2.1 hspec.2.2.2.2
  let _instMod : ∀ z : ramificationSupportFinset π,
      Module k (Γ(C.toScheme, charts.W z) ⧸ Ideal.span {isolatingChartGen π charts z}) :=
    fun z => idealQuotientModuleOf (schemeSectionScalarHom C.str (op (charts.W z))).toAlgebra
      (Ideal.span {isolatingChartGen π charts z})
  let _instFin : ∀ z : ramificationSupportFinset π,
      @Module.Finite k (Γ(C.toScheme, charts.W z) ⧸ Ideal.span {isolatingChartGen π charts z})
        _ _ (_instMod z) := hfin
  have hfin_pi : @Module.Finite k
      (∀ z : ramificationSupportFinset π, Γ(C.toScheme, charts.W z) ⧸
        Ideal.span {isolatingChartGen π charts z}) _ _
      (piModuleOf _instMod) :=
    Module.Finite.pi (R := k) (ι := ramificationSupportFinset π)
      (M := fun z => Γ(C.toScheme, charts.W z) ⧸ Ideal.span {isolatingChartGen π charts z})
  exact moduleFiniteOn_equiv e.symm hfin_pi

end FiniteDimensional

/-! ### Section 2: Flat base-change projection and affine pushout charts -/

section BaseChangeSetup

variable {k : Type u} [Field k] (C D : SmoothCurve k) (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- Helper: `appLE` along equal scheme morphisms agrees. -/
theorem schemeHom_appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst h
  rfl

/-- Helper: `appLE` along `f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U` agrees with `f.app U`. -/
theorem schemeHom_appLE_top_refl {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    f.appLE U (f ⁻¹ᵁ U) le_rfl = f.app U := Scheme.Hom.appLE_eq_app f

/-- The canonical projection `C_Ω ⟶ C` from the base change to `Ω`. -/
def baseChangeProj : (C.baseChange Ω).toScheme ⟶ C.toScheme :=
  pullback.snd (baseSpecMap k Ω) C.str

/-- The base-change projection `C_Ω ⟶ C` is flat. -/
instance instFlatBaseChangeProj : Flat (baseChangeProj C Ω) := by
  let _instFlat : Flat (baseSpecMap k Ω) := by
    rw [baseSpecMap, Flat.SpecMap_iff]
    simpa using RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k Ω)
  dsimp only [baseChangeProj]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
    (IsPullback.of_hasPullback (baseSpecMap k Ω) C.str) _instFlat

/-- The base-change projection `C_Ω ⟶ C` is an affine morphism. -/
instance instIsAffineHomBaseChangeProj : IsAffineHom (baseChangeProj C Ω) := by
  dsimp only [baseChangeProj]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback (baseSpecMap k Ω) C.str)
    (inferInstance : IsAffineHom (baseSpecMap k Ω))

/-- Ringed-space flatness of `baseChangeProj C Ω`. -/
theorem isFlat_baseChangeProj :
    AlgebraicGeometry.IsFlat (baseChangeProj C Ω).toLRSHom.toShHom := fun x =>
  Flat.stalkMap (baseChangeProj C Ω) x

/-- Pullback of sheaves of modules along `baseChangeProj C Ω` preserves finite limits. -/
instance instPreservesFiniteLimitsModulePullbackBaseChangeProj :
    PreservesFiniteLimits
      (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom) :=
  RingedSpaceModuleAdjunction.preservesFiniteLimits_modulePullback_of_isFlat
    (baseChangeProj C Ω).toLRSHom.toShHom (isFlat_baseChangeProj C Ω)

/-- Pullback of sheaves of modules along `baseChangeProj C Ω` preserves finite colimits. -/
instance instPreservesFiniteColimitsModulePullbackBaseChangeProj :
    PreservesFiniteColimits
      (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom) := by
  let _instPres : PreservesColimitsOfSize.{0, 0}
      (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom) :=
    (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction _).leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- `p^* 𝒪_C ≅ 𝒪_{C_Ω}` via `RingedSpaceModuleAdjunction.modulePullbackUnitIso`. -/
def pullbackUnitIso :
    (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom).obj
        (SheafOfModules.unit C.toScheme.ringCatSheaf) ≅
      SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf :=
  RingedSpaceModuleAdjunction.modulePullbackUnitIso (baseChangeProj C Ω).toLRSHom.toShHom

/-- The scalar compatibility between `C.str` and `(C.baseChange Ω).str` along `baseChangeProj C Ω`. -/
theorem baseChangeProj_comp_str :
    baseChangeProj C Ω ≫ C.str = (C.baseChange Ω).str ≫ baseSpecMap k Ω :=
  pullback.condition.symm

/-- `baseChangeProj C Ω` intertwines `schemeSectionScalarHom` via `algebraMap k Ω`. -/
theorem schemeSectionScalarHom_baseChangeProj (U : C.toScheme.Opens) (c : k) :
    ((baseChangeProj C Ω).app U).hom (schemeSectionScalarHom C.str (op U) c) =
      schemeSectionScalarHom (C.baseChange Ω).str (op (baseChangeProj C Ω ⁻¹ᵁ U))
        (algebraMap k Ω c) := by
  let p := baseChangeProj C Ω
  have hcongr := schemeHom_appLE_congr (baseChangeProj_comp_str C Ω) ⊤ (p ⁻¹ᵁ U) le_top le_top
  have hcomp := congrArg (fun φ : CommRingCat.of k ⟶ Γ((C.baseChange Ω).toScheme, p ⁻¹ᵁ U) =>
      φ.hom c)
    (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) hcongr)
  have hl : ((Scheme.ΓSpecIso (.of k)).inv ≫ (p ≫ C.str).appLE ⊤ (p ⁻¹ᵁ U) le_top).hom c =
      (p.app U).hom (schemeSectionScalarHom C.str (op U) c) := by
    rw [← Scheme.Hom.appLE_comp_appLE p C.str ⊤ U (p ⁻¹ᵁ U) le_top le_rfl]
    change (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom
        (((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ U le_top).hom c) = _
    rw [← schemeSectionScalarHom_eq_appLE C.str U, schemeHom_appLE_top_refl p U]
    rfl
  have hr : ((Scheme.ΓSpecIso (.of k)).inv ≫
        ((C.baseChange Ω).str ≫ baseSpecMap k Ω).appLE ⊤ (p ⁻¹ᵁ U) le_top).hom c =
      schemeSectionScalarHom (C.baseChange Ω).str (op (p ⁻¹ᵁ U)) (algebraMap k Ω c) := by
    rw [← Scheme.Hom.appLE_comp_appLE (C.baseChange Ω).str (baseSpecMap k Ω) ⊤ ⊤ (p ⁻¹ᵁ U)
      le_top (le_top : p ⁻¹ᵁ U ≤ (C.baseChange Ω).str ⁻¹ᵁ ⊤)]
    have hnat' : ((baseSpecMap k Ω).appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) =
        (Scheme.ΓSpecIso (.of Ω)).inv.hom (algebraMap k Ω c) := by
      have happ : (baseSpecMap k Ω).appLE ⊤ ⊤ le_top = (baseSpecMap k Ω).app ⊤ :=
        Scheme.Hom.appLE_eq_app (baseSpecMap k Ω)
      rw [happ]
      exact congrArg (fun φ : CommRingCat.of k ⟶ Γ(Spec (.of Ω), ⊤) => φ.hom c)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k Ω))).symm
    change ((C.baseChange Ω).str.appLE ⊤ (p ⁻¹ᵁ U)
        (le_top : p ⁻¹ᵁ U ≤ (C.baseChange Ω).str ⁻¹ᵁ ⊤)).hom
        (((baseSpecMap k Ω).appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) = _
    rw [hnat']
    exact (congrArg (fun f => f (algebraMap k Ω c))
      (schemeSectionScalarHom_eq_appLE (C.baseChange Ω).str (p ⁻¹ᵁ U))).symm
  exact hl.symm.trans (hcomp.trans hr)

/-- `modulePullback (baseChangeProj C Ω)` intertwines `schemeSmul` via `algebraMap k Ω`. -/
theorem modulePullback_map_schemeSmul (c : k) (M : C.toScheme.Modules) :
    (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom).map
        (schemeSmul C.str c M) =
      schemeSmul (C.baseChange Ω).str (algebraMap k Ω c)
        ((RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom).obj M) := by
  let p := baseChangeProj C Ω
  let psh := p.toLRSHom.toShHom
  let adj := RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction psh
  let M' : SheafOfModules (structureSheafRing C.toScheme.toSheafedSpace) := M
  let P := (RingedSpaceModuleAdjunction.modulePullback psh).obj M'
  let f : M' ⟶ M' := schemeSmul C.str c M'
  let g : P ⟶ P := schemeSmul (C.baseChange Ω).str (algebraMap k Ω c) P
  change (RingedSpaceModuleAdjunction.modulePullback psh).map f ≫ 𝟙 P = 𝟙 P ≫ g
  have hunitId : (adj.homEquiv M' P) (𝟙 P) = adj.unit.app M' :=
    (adj.homEquiv_unit (X := M') (Y := P) (f := 𝟙 P)).trans
      ((congrArg (adj.unit.app M' ≫ ·) ((RingedSpaceModuleAdjunction.modulePushforward psh).map_id P)).trans
        (Category.comp_id (adj.unit.app M')))
  have hL : (adj.homEquiv M' P) ((RingedSpaceModuleAdjunction.modulePullback psh).map f ≫ 𝟙 P) = f ≫ adj.unit.app M' :=
    (adj.homEquiv_naturality_left f (𝟙 P)).trans (congrArg (f ≫ ·) hunitId)
  have hR : (adj.homEquiv M' P) (𝟙 P ≫ g) = adj.unit.app M' ≫ (RingedSpaceModuleAdjunction.modulePushforward psh).map g :=
    (adj.homEquiv_naturality_right (𝟙 P) g).trans (congrArg (· ≫ (RingedSpaceModuleAdjunction.modulePushforward psh).map g) hunitId)
  refine (adj.homEquiv M' P).injective (hL.trans (Eq.trans ?_ hR.symm))
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
  let sc : (structureSheafRing C.toScheme.toSheafedSpace).obj.obj U := schemeSectionScalarHom C.str U c
  let sc' : (structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace).obj.obj (op (p ⁻¹ᵁ U.unop)) :=
    (p.app U.unop).hom (schemeSectionScalarHom C.str U c)
  let zP : P.val.obj (op (p ⁻¹ᵁ U.unop)) := (adj.unit.app M').val.app U m
  change (adj.unit.app M').val.app U (sc • m) =
    ((RingedSpaceModuleAdjunction.modulePushforward psh).map g).val.app U zP
  rw [((adj.unit.app M').val.app U).hom.map_smul sc m]
  exact congrArg (fun r : (structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace).obj.obj (op (p ⁻¹ᵁ U.unop)) =>
    r • zP) (schemeSectionScalarHom_baseChangeProj C Ω U.unop c)

/-- Compatibility between `baseChangeProj.app` and `baseChangeProj.appLE`. -/
theorem appLE_baseChangeProj_refl (W : C.toScheme.Opens) :
    (baseChangeProj C Ω).appLE W (baseChangeProj C Ω ⁻¹ᵁ W) le_rfl =
      (baseChangeProj C Ω).app W :=
  schemeHom_appLE_top_refl (baseChangeProj C Ω) W

/-- For any affine open `W : C.toScheme.Opens`, `Γ(C_Ω, p ⁻¹ᵁ W)` is the pushout `Ω ⊗_k Γ(C, W)`. -/
theorem isPushout_preimage_baseChangeProj {W : C.toScheme.Opens} (hW : IsAffineOpen W) :
    let _algkW : Algebra k Γ(C.toScheme, W) :=
      (schemeSectionScalarHom C.str (op W)).toAlgebra
    let _algΩW : Algebra Ω Γ((C.baseChange Ω).toScheme, baseChangeProj C Ω ⁻¹ᵁ W) :=
      (schemeSectionScalarHom (C.baseChange Ω).str (op (baseChangeProj C Ω ⁻¹ᵁ W))).toAlgebra
    let _algWW : Algebra Γ(C.toScheme, W)
        Γ((C.baseChange Ω).toScheme, baseChangeProj C Ω ⁻¹ᵁ W) :=
      ((baseChangeProj C Ω).app W).hom.toAlgebra
    let _algkW' : Algebra k Γ((C.baseChange Ω).toScheme, baseChangeProj C Ω ⁻¹ᵁ W) :=
      (_algWW.algebraMap.comp _algkW.algebraMap).toAlgebra
    let _t1 : IsScalarTower k Ω Γ((C.baseChange Ω).toScheme, baseChangeProj C Ω ⁻¹ᵁ W) :=
      IsScalarTower.of_algebraMap_eq fun c =>
        schemeSectionScalarHom_baseChangeProj C Ω W c
    let _t2 : IsScalarTower k Γ(C.toScheme, W)
        Γ((C.baseChange Ω).toScheme, baseChangeProj C Ω ⁻¹ᵁ W) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    Algebra.IsPushout k Ω Γ(C.toScheme, W)
      Γ((C.baseChange Ω).toScheme, baseChangeProj C Ω ⁻¹ᵁ W) := by
  intro _algkW _algΩW _algWW _algkW' _t1 _t2
  let hpb : IsPullback (baseChangeProj C Ω) (C.baseChange Ω).str
      C.str (baseSpecMap k Ω) :=
    (IsPullback.of_hasPullback (baseSpecMap k Ω) C.str).flip
  have hinf : baseChangeProj C Ω ⁻¹ᵁ W =
      baseChangeProj C Ω ⁻¹ᵁ W ⊓ (C.baseChange Ω).str ⁻¹ᵁ ⊤ := by
    ext z
    simp
  have hle_top : (⊤ : (Spec (.of Ω)).Opens) ≤ baseSpecMap k Ω ⁻¹ᵁ ⊤ := le_top
  have hle_W : W ≤ C.str ⁻¹ᵁ ⊤ := le_top
  have hiso := isIso_pushoutSection_of_isAffineOpen hpb hle_top hle_W hinf
    (isAffineOpen_top (Spec (.of k))) (isAffineOpen_top (Spec (.of Ω))) hW
  have hpush1 := ((isIso_pushoutSection_iff hpb hle_top hle_W hinf).mp hiso).flip
  refine (CommRingCat.isPushout_iff_isPushout (R := k) (S := Γ(C.toScheme, W))
    (R' := Ω) (S' := Γ((C.baseChange Ω).toScheme, baseChangeProj C Ω ⁻¹ᵁ W))).mp ?_
  refine hpush1.of_iso' (Scheme.ΓSpecIso (.of k)).symm (Scheme.ΓSpecIso (.of Ω)).symm
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom]
    change (Scheme.ΓSpecIso (.of k)).inv ≫
        (baseSpecMap k Ω).appLE ⊤ ((baseSpecMap k Ω) ⁻¹ᵁ ⊤) le_rfl = _
    rw [Scheme.Hom.appLE_eq_app (baseSpecMap k Ω)]
    exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k Ω))).symm
  · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    ext c
    exact (congrArg (fun f => f c) (schemeSectionScalarHom_eq_appLE C.str W).symm).symm
  · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    ext c
    exact (congrArg (fun f => f c)
      (schemeSectionScalarHom_eq_appLE (C.baseChange Ω).str (baseChangeProj C Ω ⁻¹ᵁ W)).symm).symm
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact appLE_baseChangeProj_refl C Ω W

/-- Compatibility of `Algebra.IsPushout` on `V ⊆ D` and `W ⊆ C` with `W ≤ π⁻¹ V`. -/
theorem isPushout_preimage_cover {C D : SmoothCurve k} (π : CurveCover k C D)
    {V : D.toScheme.Opens} (hV : IsAffineOpen V)
    {W : C.toScheme.Opens} (hW : IsAffineOpen W) (hWV : W ≤ π.toHom ⁻¹ᵁ V) :
    let pC := baseChangeProj C Ω
    let pD := baseChangeProj D Ω
    let πΩ := (CurveCover.baseChange Ω π)
    let VΩ := pD ⁻¹ᵁ V
    let WΩ := pC ⁻¹ᵁ W
    have hWVΩ : WΩ ≤ πΩ.toHom ⁻¹ᵁ VΩ := by
      intro x hx
      have hc := congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base x)
        (isPullback_baseChangeCover Ω π).w
      change π.toHom.base (pC.base x) = pD.base (πΩ.toHom.base x) at hc
      change pD.base (πΩ.toHom.base x) ∈ V
      rw [← hc]
      exact hWV hx
    let _algVW : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W) :=
      Stacks.Smooth.algebraAppLE π.toHom hWV
    let _algVV : Algebra Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ) :=
      (pD.app V).hom.toAlgebra
    let _algWW : Algebra Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) :=
      (pC.app W).hom.toAlgebra
    let _algVW' : Algebra Γ((D.baseChange Ω).toScheme, VΩ) Γ((C.baseChange Ω).toScheme, WΩ) :=
      Stacks.Smooth.algebraAppLE πΩ.toHom hWVΩ
    let _algV_W' : Algebra Γ(D.toScheme, V) Γ((C.baseChange Ω).toScheme, WΩ) :=
      (_algWW.algebraMap.comp _algVW.algebraMap).toAlgebra
    let _t1 : IsScalarTower Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ)
        Γ((C.baseChange Ω).toScheme, WΩ) :=
      IsScalarTower.of_algebraMap_eq fun d => by
        have hcomp := schemeHom_appLE_congr (isPullback_baseChangeCover Ω π).w V WΩ (fun _ hx => hWV hx) (fun _ hx => hWVΩ hx)
        have hl : (πΩ.toHom.appLE VΩ WΩ hWVΩ).hom ((pD.app V).hom d) =
            ((πΩ.toHom ≫ pD).appLE V WΩ (fun _ hx => hWVΩ hx)).hom d := by
          rw [← appLE_baseChangeProj_refl D Ω V]
          exact congrArg (fun φ : CommRingCat.of _ ⟶ CommRingCat.of _ => φ.hom d)
            (Scheme.Hom.appLE_comp_appLE πΩ.toHom pD V VΩ WΩ le_rfl hWVΩ)
        have hr : (pC.app W).hom ((π.toHom.appLE V W hWV).hom d) =
            ((pC ≫ π.toHom).appLE V WΩ (fun _ hx => hWV hx)).hom d := by
          rw [← appLE_baseChangeProj_refl C Ω W]
          exact congrArg (fun φ : CommRingCat.of _ ⟶ CommRingCat.of _ => φ.hom d)
            (Scheme.Hom.appLE_comp_appLE pC π.toHom V W WΩ hWV le_rfl)
        exact (hl.trans ((congrArg (fun φ : CommRingCat.of _ ⟶ CommRingCat.of _ => φ.hom d)
          hcomp.symm).trans hr.symm)).symm
    let _t2 : IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W)
        Γ((C.baseChange Ω).toScheme, WΩ) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    Algebra.IsPushout Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ)
      Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) := by
  intro pC pD πΩ VΩ WΩ hWVΩ _algVW _algVV _algWW _algVW' _algV_W' _t1 _t2
  let _algkV : Algebra k Γ(D.toScheme, V) := (schemeSectionScalarHom D.str (op V)).toAlgebra
  let _algkW : Algebra k Γ(C.toScheme, W) := (schemeSectionScalarHom C.str (op W)).toAlgebra
  let _algΩV : Algebra Ω Γ((D.baseChange Ω).toScheme, VΩ) :=
    (schemeSectionScalarHom (D.baseChange Ω).str (op VΩ)).toAlgebra
  let _algΩW : Algebra Ω Γ((C.baseChange Ω).toScheme, WΩ) :=
    (schemeSectionScalarHom (C.baseChange Ω).str (op WΩ)).toAlgebra
  let _algkV' : Algebra k Γ((D.baseChange Ω).toScheme, VΩ) :=
    (_algVV.algebraMap.comp _algkV.algebraMap).toAlgebra
  let _algkW' : Algebra k Γ((C.baseChange Ω).toScheme, WΩ) :=
    (_algWW.algebraMap.comp _algkW.algebraMap).toAlgebra
  let _t3 : IsScalarTower k Ω Γ((D.baseChange Ω).toScheme, VΩ) :=
    IsScalarTower.of_algebraMap_eq fun c => schemeSectionScalarHom_baseChangeProj D Ω V c
  let _t4 : IsScalarTower k Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _t5 : IsScalarTower k Ω Γ((C.baseChange Ω).toScheme, WΩ) :=
    IsScalarTower.of_algebraMap_eq fun c => schemeSectionScalarHom_baseChangeProj C Ω W c
  let _t6 : IsScalarTower k Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpV : Algebra.IsPushout k Ω Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ) :=
    isPushout_preimage_baseChangeProj D Ω hV
  have hpW : Algebra.IsPushout k Ω Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) :=
    isPushout_preimage_baseChangeProj C Ω hW
  have hcV : CategoryTheory.IsPushout
      (CommRingCat.ofHom (algebraMap k Ω))
      (CommRingCat.ofHom (algebraMap k Γ(D.toScheme, V)))
      (CommRingCat.ofHom (algebraMap Ω Γ((D.baseChange Ω).toScheme, VΩ)))
      (CommRingCat.ofHom (algebraMap Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ))) :=
    (CommRingCat.isPushout_iff_isPushout).mpr hpV
  have hcW : CategoryTheory.IsPushout
      (CommRingCat.ofHom (algebraMap k Ω))
      (CommRingCat.ofHom (algebraMap k Γ(C.toScheme, W)))
      (CommRingCat.ofHom (algebraMap Ω Γ((C.baseChange Ω).toScheme, WΩ)))
      (CommRingCat.ofHom (algebraMap Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ))) :=
    (CommRingCat.isPushout_iff_isPushout).mpr hpW
  have hk_VW : CommRingCat.ofHom (algebraMap k Γ(D.toScheme, V)) ≫
      CommRingCat.ofHom (algebraMap Γ(D.toScheme, V) Γ(C.toScheme, W)) =
      CommRingCat.ofHom (algebraMap k Γ(C.toScheme, W)) := by
    apply CommRingCat.hom_ext
    ext c
    change (π.toHom.appLE V W hWV).hom (schemeSectionScalarHom D.str (op V) c) =
      schemeSectionScalarHom C.str (op W) c
    have hstr := congrArg (fun φ : CommRingCat.of k ⟶ Γ(C.toScheme, W) =>
        φ.hom c)
      (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
        (schemeHom_appLE_congr π.over.symm ⊤ W le_top le_top))
    rw [← Scheme.Hom.appLE_comp_appLE π.toHom D.str ⊤ V W le_top hWV] at hstr
    rw [schemeSectionScalarHom_eq_appLE D.str V, schemeSectionScalarHom_eq_appLE C.str W]
    exact hstr.symm
  have hΩ_VW' : CommRingCat.ofHom (algebraMap Ω Γ((D.baseChange Ω).toScheme, VΩ)) ≫
      CommRingCat.ofHom (algebraMap Γ((D.baseChange Ω).toScheme, VΩ)
        Γ((C.baseChange Ω).toScheme, WΩ)) =
      CommRingCat.ofHom (algebraMap Ω Γ((C.baseChange Ω).toScheme, WΩ)) := by
    apply CommRingCat.hom_ext
    ext c
    change (πΩ.toHom.appLE VΩ WΩ hWVΩ).hom (schemeSectionScalarHom (D.baseChange Ω).str (op VΩ) c) =
      schemeSectionScalarHom (C.baseChange Ω).str (op WΩ) c
    have hstr := congrArg (fun φ : CommRingCat.of Ω ⟶ Γ((C.baseChange Ω).toScheme, WΩ) =>
        φ.hom c)
      (congrArg ((Scheme.ΓSpecIso (.of Ω)).inv ≫ ·)
        (schemeHom_appLE_congr πΩ.over.symm ⊤ WΩ le_top le_top))
    rw [← Scheme.Hom.appLE_comp_appLE πΩ.toHom (D.baseChange Ω).str ⊤ VΩ WΩ
      le_top hWVΩ] at hstr
    rw [schemeSectionScalarHom_eq_appLE (D.baseChange Ω).str VΩ,
      schemeSectionScalarHom_eq_appLE (C.baseChange Ω).str WΩ]
    exact hstr.symm
  have hcW' : CategoryTheory.IsPushout
      (CommRingCat.ofHom (algebraMap k Ω))
      (CommRingCat.ofHom (algebraMap k Γ(D.toScheme, V)) ≫
        CommRingCat.ofHom (algebraMap Γ(D.toScheme, V) Γ(C.toScheme, W)))
      (CommRingCat.ofHom (algebraMap Ω Γ((D.baseChange Ω).toScheme, VΩ)) ≫
        CommRingCat.ofHom (algebraMap Γ((D.baseChange Ω).toScheme, VΩ)
          Γ((C.baseChange Ω).toScheme, WΩ)))
      (CommRingCat.ofHom (algebraMap Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ))) := by
    rw [hk_VW, hΩ_VW']
    exact hcW
  have hright : CategoryTheory.IsPushout
      (CommRingCat.ofHom (algebraMap Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ)))
      (CommRingCat.ofHom (algebraMap Γ(D.toScheme, V) Γ(C.toScheme, W)))
      (CommRingCat.ofHom (algebraMap Γ((D.baseChange Ω).toScheme, VΩ)
        Γ((C.baseChange Ω).toScheme, WΩ)))
      (CommRingCat.ofHom (algebraMap Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ))) := by
    refine CategoryTheory.IsPushout.of_top hcW' ?_ hcV
    apply CommRingCat.hom_ext
    ext d
    exact (IsScalarTower.algebraMap_apply Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ) Γ((C.baseChange Ω).toScheme, WΩ) d).symm
  exact (CommRingCat.isPushout_iff_isPushout).mp hright

end BaseChangeSetup

/-! ### Section 3: Base change isomorphism for `curveCoverCotangentSheaf` -/

section CotangentBaseChange

variable {k : Type u} [Field k] {C D : SmoothCurve k} (π : CurveCover k C D)
  (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- `stalkModulePullbackFunctorIso` evaluates `1 ⊗ germ s` to the germ of the adjunction unit. -/
theorem stalkModulePullbackFunctorIso_inv_app_unit
    {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)
    (M : SheafOfModules.{u} (structureSheafRing Y))
    (U : Opens Y.carrier) (hx : f.hom.base x ∈ U) (s : M.val.obj (op U)) :
    let _instRY := Stacks.RingedSpace.structureStalkCommRing Y (f.hom.base x)
    let _instRX := Stacks.RingedSpace.structureStalkCommRing X x
    ((Stacks.RingedSpace.stalkModulePullbackFunctorIso f x).inv.app M).hom
        (((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
          (Stacks.RingedSpace.stalkRingMap f x).hom).unit.app
            ((AlgebraicGeometry.SheafOfModules.stalkFunctor
              (structureSheafRing Y) (f.hom.base x)).obj M)).hom
          ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.val.presheaf U
            (f.hom.base x) hx).hom s)) =
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          ((RingedSpaceModuleAdjunction.modulePullback f).obj M).val.presheaf
          ((AlgebraicGeometry.SheafOfModules.opensMap f.hom.base).obj U) x hx).hom
        (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f).unit.app M).val.app
          (op U) s) := by
  let _instRY := Stacks.RingedSpace.structureStalkCommRing Y (f.hom.base x)
  let _instRX := Stacks.RingedSpace.structureStalkCommRing X x
  exact (congrArg (fun φ => φ.val.app (op U) s ⟨hx⟩)
    (CategoryTheory.unit_conjugateEquiv_symm
      (Stacks.RingedSpace.stalkPullbackAdjunction f x)
      (Stacks.RingedSpace.stalkBaseChangeAdjunction f x)
      (Stacks.RingedSpace.pushforwardSkyscraperIso f x).hom M)).symm

/-- Canonical `p^* (curveCoverCotangentSheaf π) ⟶ curveCoverCotangentSheaf (π.baseChange Ω)`. -/
def pullbackCotangentMap :
    (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom).obj
        (curveCoverCotangentSheaf π) ⟶
      curveCoverCotangentSheaf (CurveCover.baseChange Ω π) :=
  Stacks.Sheaves.RingedSpaceDifferentials.differentialMap
    (baseChangeProj C Ω).toLRSHom.toShHom
    π.toHom.toLRSHom.toShHom
    (CurveCover.baseChange Ω π).toHom.toLRSHom.toShHom
    (baseChangeProj D Ω).toLRSHom.toShHom
    (by
      have hw := congrArg Scheme.Hom.toLRSHom (isPullback_baseChangeCover Ω π).w
      exact congrArg LocallyRingedSpace.Hom.toShHom hw)

/-- Canonical `Sx'`-linear map on stalk Kaehler differentials at `x' : C_Ω`. -/
def stalkKaehlerBaseChangeMap (x' : (C.baseChange Ω).toScheme) :
    let p := baseChangeProj C Ω; let x := p.base x'; let πΩ := (CurveCover.baseChange Ω π); let pD := baseChangeProj D Ω
    let hb_eq : π.toHom.base x = pD.base (πΩ.toHom.base x') :=
      congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base x') (isPullback_baseChangeCover Ω π).w
    let _algx : Algebra (D.toScheme.presheaf.stalk (π.toHom.base x)) (C.toScheme.presheaf.stalk x) := schemeStalkAlgebra π.toHom x
    let _algx' : Algebra ((D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')) ((C.baseChange Ω).toScheme.presheaf.stalk x') :=
      schemeStalkAlgebra πΩ.toHom x'
    let _algp : Algebra (C.toScheme.presheaf.stalk x) ((C.baseChange Ω).toScheme.presheaf.stalk x') := (p.stalkMap x').hom.toAlgebra
    let _algPx : Algebra (D.toScheme.presheaf.stalk (π.toHom.base x)) ((D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')) :=
      (CommRingCat.Hom.hom ((D.toScheme.presheaf.stalkCongr (.of_eq hb_eq)).hom ≫ pD.stalkMap (πΩ.toHom.base x'))).toAlgebra
    let _algPC' : Algebra (D.toScheme.presheaf.stalk (π.toHom.base x)) ((C.baseChange Ω).toScheme.presheaf.stalk x') :=
      (_algp.algebraMap.comp _algx.algebraMap).toAlgebra
    let _t1 : IsScalarTower (D.toScheme.presheaf.stalk (π.toHom.base x)) ((D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x'))
        ((C.baseChange Ω).toScheme.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq fun d => by
      have hc := Scheme.Hom.stalkMap_congr_hom (p ≫ π.toHom) (πΩ.toHom ≫ pD) (isPullback_baseChangeCover Ω π).w x'
      rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hc
      exact congrArg (fun φ => φ.hom d) hc
    let _t2 : IsScalarTower (D.toScheme.presheaf.stalk (π.toHom.base x)) (C.toScheme.presheaf.stalk x)
        ((C.baseChange Ω).toScheme.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ((C.baseChange Ω).toScheme.presheaf.stalk x') ⊗[C.toScheme.presheaf.stalk x]
        KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base x)) (C.toScheme.presheaf.stalk x) →ₗ[
      (C.baseChange Ω).toScheme.presheaf.stalk x']
      KaehlerDifferential ((D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')) ((C.baseChange Ω).toScheme.presheaf.stalk x') := by
  intro p x πΩ pD hb_eq _algx _algx' _algp _algPx _algPC' _t1 _t2
  exact LinearMap.liftBaseChange ((C.baseChange Ω).toScheme.presheaf.stalk x')
    (KaehlerDifferential.map (D.toScheme.presheaf.stalk (π.toHom.base x))
      ((D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')) (C.toScheme.presheaf.stalk x) ((C.baseChange Ω).toScheme.presheaf.stalk x'))

/-- Two `R_C'`-linear maps out of `R_C' ⊗[R_C] Ω[R_C ⁄ R_D]` agree once they agree on `1 ⊗ₜ e1 (1 ⊗ₜ D r)`. -/
lemma kaehler_baseChange_lift_ext
    {B_D B_C R_D R_C R_C' N : Type u}
    [CommRing B_D] [CommRing B_C] [CommRing R_D] [CommRing R_C] [CommRing R_C']
    [Algebra R_D R_C] [Algebra R_C R_C'] [Algebra B_D B_C] [Algebra B_C R_C]
    [AddCommGroup N] [Module R_C' N]
    (e1 : R_C ⊗[B_C] Ω[B_C ⁄ B_D] ≃ₗ[R_C] Ω[R_C ⁄ R_D])
    {f g : R_C' ⊗[R_C] Ω[R_C ⁄ R_D] →ₗ[R_C'] N}
    (hgen : ∀ r : B_C,
      f ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C r)) =
        g ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C r))) :
    f = g := by
  have hsm : ∀ (s : R_C) (v : Ω[B_C ⁄ B_D]), (1 : R_C') ⊗ₜ[R_C] e1 (s ⊗ₜ[B_C] v) =
      (algebraMap R_C R_C' s) • ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] v)) := fun s v => by
    have h1 : s ⊗ₜ[B_C] v = s • ((1 : R_C) ⊗ₜ[B_C] v) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    calc (1 : R_C') ⊗ₜ[R_C] e1 (s ⊗ₜ[B_C] v)
        = (1 : R_C') ⊗ₜ[R_C] (s • e1 ((1 : R_C) ⊗ₜ[B_C] v)) := by rw [h1, e1.map_smul]
      _ = (s • (1 : R_C')) ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] v) := (TensorProduct.smul_tmul s (1 : R_C') _).symm
      _ = (algebraMap R_C R_C' s * 1) ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] v) := by rw [Algebra.smul_def]
      _ = (algebraMap R_C R_C' s) • ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] v)) := by
          rw [mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hU : ∀ u : Ω[B_C ⁄ B_D],
      f ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] u)) = g ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] u)) := fun u => by
    have hspan : u ∈ Submodule.span B_C (Set.range (KaehlerDifferential.D B_D B_C)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hspan using Submodule.span_induction with
    | mem _ hs => obtain ⟨r, rfl⟩ := hs; exact hgen r
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add _ _ _ _ ih₁ ih₂ => simp only [TensorProduct.tmul_add, map_add, ih₁, ih₂]
    | smul b y _ hy =>
      have hby : (1 : R_C) ⊗ₜ[B_C] (b • y) = (algebraMap B_C R_C b) ⊗ₜ[B_C] y := by
        rw [← TensorProduct.smul_tmul b (1 : R_C) y, Algebra.smul_def, mul_one]
      rw [hby, hsm (algebraMap B_C R_C b) y, f.map_smul, g.map_smul, hy]
  have hT : ∀ t : R_C ⊗[B_C] Ω[B_C ⁄ B_D], f ((1 : R_C') ⊗ₜ[R_C] e1 t) = g ((1 : R_C') ⊗ₜ[R_C] e1 t) := fun t => by
    induction t with
    | tmul s u => rw [hsm s u, f.map_smul, g.map_smul, hU u]
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  have hΩ : ∀ ω : Ω[R_C ⁄ R_D], f ((1 : R_C') ⊗ₜ[R_C] ω) = g ((1 : R_C') ⊗ₜ[R_C] ω) := fun ω => by
    obtain ⟨t, rfl⟩ := e1.surjective ω; exact hT t
  refine LinearMap.ext fun z => ?_
  induction z with
  | tmul s' ω =>
    have hs (k : R_C' ⊗[R_C] Ω[R_C ⁄ R_D] →ₗ[R_C'] N) : k (s' ⊗ₜ[R_C] ω) = s' • k ((1 : R_C') ⊗ₜ[R_C] ω) := by
      rw [← k.map_smul]; congr 1; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (hs f).trans ((congrArg (s' • ·) (hΩ ω)).trans (hs g).symm)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Base change along `R_C → R_C'` of relative Kähler differentials is bijective for pushout/localization squares. -/
theorem bijective_kaehlerBaseChange_of_isPushout_isLocalization
    {B_D B_C B_D' B_C' R_D R_C R_D' R_C' : Type u}
    [CommRing B_D] [CommRing B_C] [CommRing B_D'] [CommRing B_C']
    [CommRing R_D] [CommRing R_C] [CommRing R_D'] [CommRing R_C']
    [Algebra R_D R_C] [Algebra R_D' R_C'] [Algebra R_C R_C'] [Algebra R_D R_D'] [Algebra R_D R_C']
    [IsScalarTower R_D R_D' R_C'] [IsScalarTower R_D R_C R_C']
    [Algebra B_D B_C] [Algebra B_D B_D'] [Algebra B_C B_C'] [Algebra B_D' B_C'] [Algebra B_D B_C']
    [Algebra B_D R_D] [Algebra B_C R_C] [Algebra B_D' R_D'] [Algebra B_C' R_C']
    [Algebra B_D R_D'] [Algebra B_D R_C] [Algebra B_D R_C'] [Algebra B_C R_C'] [Algebra B_D' R_C']
    [IsScalarTower B_D R_D R_C] [IsScalarTower B_D B_C R_C] [IsScalarTower B_C R_C R_C']
    [IsScalarTower B_D R_D' R_C'] [IsScalarTower B_D' R_D' R_C'] [IsScalarTower B_D' B_C' R_C']
    [IsScalarTower B_D B_D' B_C'] [IsScalarTower B_D B_C B_C'] [IsScalarTower B_C B_C' R_C']
    [Algebra.IsPushout B_D B_D' B_C B_C']
    (pD : Submonoid B_D) [IsLocalization pD R_D] (pC : Submonoid B_C) [IsLocalization pC R_C]
    (pD' : Submonoid B_D') [IsLocalization pD' R_D'] (pC' : Submonoid B_C') [IsLocalization pC' R_C'] :
    Function.Bijective (LinearMap.liftBaseChange R_C' (KaehlerDifferential.map R_D R_D' R_C R_C')) := by
  let f := LinearMap.liftBaseChange R_C' (KaehlerDifferential.map R_D R_D' R_C R_C')
  let e1 : R_C ⊗[B_C] Ω[B_C ⁄ B_D] ≃ₗ[R_C] Ω[R_C ⁄ R_D] := localizationKaehlerQuotient pD pC
  let e2 : R_C' ⊗[B_C'] Ω[B_C' ⁄ B_D'] ≃ₗ[R_C'] Ω[R_C' ⁄ R_D'] := localizationKaehlerQuotient pD' pC'
  let ePush : B_C' ⊗[B_C] Ω[B_C ⁄ B_D] ≃ₗ[B_C'] Ω[B_C' ⁄ B_D'] := KaehlerDifferential.tensorKaehlerEquiv B_D B_D' B_C B_C'
  let eqA := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_C' R_C') e1.symm
  let eqB := TensorProduct.AlgebraTensorModule.cancelBaseChange B_C R_C R_C' R_C' Ω[B_C ⁄ B_D]
  let eqC := (TensorProduct.AlgebraTensorModule.cancelBaseChange B_C B_C' R_C' R_C' Ω[B_C ⁄ B_D]).symm
  let eqD := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_C' R_C') ePush
  let eqTotal := ((eqA.trans eqB).trans eqC).trans (eqD.trans e2)
  have hEqTot : ∀ z, eqTotal.toLinearMap z = e2 (eqD (eqC (eqB (eqA z)))) := fun z => by
    change (((eqA.trans eqB).trans eqC).trans (eqD.trans e2)) z = _
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have hGen : ∀ r : B_C, f ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C r)) =
      eqTotal.toLinearMap ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] KaehlerDifferential.D B_D B_C r)) := fun r =>
    let dW := KaehlerDifferential.D B_D B_C r
    have hL : f ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] dW)) =
        KaehlerDifferential.D R_D' R_C' (algebraMap R_C R_C' (algebraMap B_C R_C r)) :=
      (congrArg (fun ω => f ((1 : R_C') ⊗ₜ[R_C] ω)) (localizationKaehlerQuotient_tmul_D pD pC r)).trans
        ((one_smul R_C' _).trans (KaehlerDifferential.map_D R_D R_D' R_C R_C' (algebraMap B_C R_C r)))
    have h1 : eqA ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] dW)) = (1 : R_C') ⊗ₜ[R_C] ((1 : R_C) ⊗ₜ[B_C] dW) :=
      (TensorProduct.AlgebraTensorModule.congr_tmul (LinearEquiv.refl R_C' R_C') e1.symm (1 : R_C') (e1 ((1 : R_C) ⊗ₜ[B_C] dW))).trans (congrArg ((1 : R_C') ⊗ₜ[R_C] ·) (e1.symm_apply_apply _))
    have h2 : eqB ((1 : R_C') ⊗ₜ[R_C] ((1 : R_C) ⊗ₜ[B_C] dW)) = (1 : R_C') ⊗ₜ[B_C] dW :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul B_C R_C R_C' (1 : R_C') dW (1 : R_C)).trans (congrArg (· ⊗ₜ[B_C] dW) (one_smul R_C (1 : R_C')))
    have h12 : eqB (eqA ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] dW))) = (1 : R_C') ⊗ₜ[B_C] dW := (congrArg eqB h1).trans h2
    have h3 : eqC ((1 : R_C') ⊗ₜ[B_C] dW) = (1 : R_C') ⊗ₜ[B_C'] ((1 : B_C') ⊗ₜ[B_C] dW) := TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul B_C B_C' R_C' (1 : R_C') dW
    have h123 : eqC (eqB (eqA ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] dW)))) = (1 : R_C') ⊗ₜ[B_C'] ((1 : B_C') ⊗ₜ[B_C] dW) := (congrArg eqC h12).trans h3
    have h4 : eqD ((1 : R_C') ⊗ₜ[B_C'] ((1 : B_C') ⊗ₜ[B_C] dW)) = (1 : R_C') ⊗ₜ[B_C'] KaehlerDifferential.D B_D' B_C' (algebraMap B_C B_C' r) :=
      (TensorProduct.AlgebraTensorModule.congr_tmul (LinearEquiv.refl R_C' R_C') ePush (1 : R_C') ((1 : B_C') ⊗ₜ[B_C] dW)).trans
        (congrArg ((1 : R_C') ⊗ₜ[B_C'] ·) ((KaehlerDifferential.tensorKaehlerEquiv_tmul_D B_D B_D' B_C B_C' (1 : B_C') r).trans (one_smul B_C' _)))
    have h1234 : eqD (eqC (eqB (eqA ((1 : R_C') ⊗ₜ[R_C] e1 ((1 : R_C) ⊗ₜ[B_C] dW))))) = (1 : R_C') ⊗ₜ[B_C'] KaehlerDifferential.D B_D' B_C' (algebraMap B_C B_C' r) := (congrArg eqD h123).trans h4
    have hAlg_eq : algebraMap B_C' R_C' (algebraMap B_C B_C' r) = algebraMap R_C R_C' (algebraMap B_C R_C r) := (IsScalarTower.algebraMap_apply B_C B_C' R_C' r).symm.trans (IsScalarTower.algebraMap_apply B_C R_C R_C' r)
    have h5 : e2 ((1 : R_C') ⊗ₜ[B_C'] KaehlerDifferential.D B_D' B_C' (algebraMap B_C B_C' r)) = KaehlerDifferential.D R_D' R_C' (algebraMap R_C R_C' (algebraMap B_C R_C r)) :=
      (localizationKaehlerQuotient_tmul_D (B_D := B_D') (B_C := B_C') (R_D := R_D') (R_C := R_C') pD' pC' (algebraMap B_C B_C' r)).trans (congrArg (KaehlerDifferential.D R_D' R_C') hAlg_eq)
    hL.trans ((hEqTot _).trans ((congrArg e2 h1234).trans h5)).symm
  have heq : f = eqTotal.toLinearMap := kaehler_baseChange_lift_ext e1 hGen
  exact (congrArg (fun k : R_C' ⊗[R_C] Ω[R_C ⁄ R_D] →ₗ[R_C'] Ω[R_C' ⁄ R_D'] => Function.Bijective ⇑k) heq).mpr eqTotal.bijective

/-- `stalkKaehlerBaseChangeMap` is bijective at every point `x' : C_Ω`. -/
theorem bijective_stalkKaehlerBaseChangeMap (x' : (C.baseChange Ω).toScheme) :
    Function.Bijective (stalkKaehlerBaseChangeMap π Ω x') := by
  let p := baseChangeProj C Ω
  let x := p.base x'
  let πΩ := (CurveCover.baseChange Ω π)
  let pD := baseChangeProj D Ω
  let b := π.toHom.base x
  let b' := πΩ.toHom.base x'
  have hb_eq : b = pD.base b' :=
    congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base x') (isPullback_baseChangeCover Ω π).w
  obtain ⟨V, hV, hbV, -⟩ := Opens.isBasis_iff_nbhd.mp D.toScheme.isBasis_affineOpens
    (show b ∈ (⊤ : D.toScheme.Opens) from Set.mem_univ b)
  obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.mp C.toScheme.isBasis_affineOpens
    (show x ∈ π.toHom ⁻¹ᵁ V from hbV)
  let VΩ : (D.baseChange Ω).toScheme.Opens := pD ⁻¹ᵁ V
  let WΩ : (C.baseChange Ω).toScheme.Opens := p ⁻¹ᵁ W
  have hVΩ : IsAffineOpen VΩ := hV.preimage pD
  have hWΩ : IsAffineOpen WΩ := hW.preimage p
  have hb'VΩ : b' ∈ VΩ := by change pD.base b' ∈ V; rw [← hb_eq]; exact hbV
  have hx'WΩ : x' ∈ WΩ := hxW
  have hWVΩ : WΩ ≤ πΩ.toHom ⁻¹ᵁ VΩ := fun y hy => by
    have hc := congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base y) (isPullback_baseChangeCover Ω π).w
    change π.toHom.base (p.base y) = pD.base (πΩ.toHom.base y) at hc; change pD.base (πΩ.toHom.base y) ∈ V
    rw [← hc]; exact hWV hy
  let _algx : Algebra (D.toScheme.presheaf.stalk b) (C.toScheme.presheaf.stalk x) := schemeStalkAlgebra π.toHom x
  let _algx' : Algebra ((D.baseChange Ω).toScheme.presheaf.stalk b') ((C.baseChange Ω).toScheme.presheaf.stalk x') := schemeStalkAlgebra πΩ.toHom x'
  let _algp : Algebra (C.toScheme.presheaf.stalk x) ((C.baseChange Ω).toScheme.presheaf.stalk x') := (p.stalkMap x').hom.toAlgebra
  let _algPx : Algebra (D.toScheme.presheaf.stalk b) ((D.baseChange Ω).toScheme.presheaf.stalk b') :=
    (CommRingCat.Hom.hom ((D.toScheme.presheaf.stalkCongr (.of_eq hb_eq)).hom ≫ pD.stalkMap b')).toAlgebra
  let _algPC' : Algebra (D.toScheme.presheaf.stalk b) ((C.baseChange Ω).toScheme.presheaf.stalk x') :=
    (_algp.algebraMap.comp _algx.algebraMap).toAlgebra
  let _tPC'_1 : IsScalarTower (D.toScheme.presheaf.stalk b) ((D.baseChange Ω).toScheme.presheaf.stalk b')
      ((C.baseChange Ω).toScheme.presheaf.stalk x') :=
    IsScalarTower.of_algebraMap_eq fun d => by
      have hc := Scheme.Hom.stalkMap_congr_hom (p ≫ π.toHom) (πΩ.toHom ≫ pD) (isPullback_baseChangeCover Ω π).w x'
      rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hc
      exact congrArg (fun φ => φ.hom d) hc
  let _tPC'_2 : IsScalarTower (D.toScheme.presheaf.stalk b) (C.toScheme.presheaf.stalk x)
      ((C.baseChange Ω).toScheme.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _algVW : Algebra Γ(D.toScheme, V) Γ(C.toScheme, W) := Stacks.Smooth.algebraAppLE π.toHom hWV
  let _algVV' : Algebra Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ) := (pD.app V).hom.toAlgebra
  let _algWW' : Algebra Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) := (p.app W).hom.toAlgebra
  let _algV'W' : Algebra Γ((D.baseChange Ω).toScheme, VΩ) Γ((C.baseChange Ω).toScheme, WΩ) := Stacks.Smooth.algebraAppLE πΩ.toHom hWVΩ
  let _algVW' : Algebra Γ(D.toScheme, V) Γ((C.baseChange Ω).toScheme, WΩ) := (_algWW'.algebraMap.comp _algVW.algebraMap).toAlgebra
  let _algV_b : Algebra Γ(D.toScheme, V) (D.toScheme.presheaf.stalk b) := D.toScheme.presheaf.algebra_section_stalk ⟨b, hbV⟩
  let _algW_Sx : Algebra Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) := C.toScheme.presheaf.algebra_section_stalk ⟨x, hxW⟩
  let _algV'_b' : Algebra Γ((D.baseChange Ω).toScheme, VΩ) ((D.baseChange Ω).toScheme.presheaf.stalk b') := (D.baseChange Ω).toScheme.presheaf.algebra_section_stalk ⟨b', hb'VΩ⟩
  let _algW'_Sx' : Algebra Γ((C.baseChange Ω).toScheme, WΩ) ((C.baseChange Ω).toScheme.presheaf.stalk x') := (C.baseChange Ω).toScheme.presheaf.algebra_section_stalk ⟨x', hx'WΩ⟩
  let _algV_b' : Algebra Γ(D.toScheme, V) ((D.baseChange Ω).toScheme.presheaf.stalk b') := (_algPx.algebraMap.comp _algV_b.algebraMap).toAlgebra
  let _algV_Sx : Algebra Γ(D.toScheme, V) (C.toScheme.presheaf.stalk x) := (_algx.algebraMap.comp _algV_b.algebraMap).toAlgebra
  let _algV_Sx' : Algebra Γ(D.toScheme, V) ((C.baseChange Ω).toScheme.presheaf.stalk x') := (_algp.algebraMap.comp _algV_Sx.algebraMap).toAlgebra
  let _algW_Sx' : Algebra Γ(C.toScheme, W) ((C.baseChange Ω).toScheme.presheaf.stalk x') := (_algp.algebraMap.comp _algW_Sx.algebraMap).toAlgebra
  let _algV'_Sx' : Algebra Γ((D.baseChange Ω).toScheme, VΩ) ((C.baseChange Ω).toScheme.presheaf.stalk x') := (_algx'.algebraMap.comp _algV'_b'.algebraMap).toAlgebra
  let _t1 : IsScalarTower Γ(D.toScheme, V) (D.toScheme.presheaf.stalk b) (C.toScheme.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _t2 : IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun d => by
      change (π.toHom.stalkMap x).hom (D.toScheme.presheaf.germ V b hbV d) = (C.toScheme.presheaf.germ W x hxW).hom ((π.toHom.appLE V W hWV).hom d)
      rw [Scheme.Hom.germ_stalkMap_apply π.toHom V x hbV d, Scheme.Hom.appLE]
      exact (TopCat.Presheaf.germ_res_apply C.toScheme.presheaf (homOfLE hWV) x hxW ((π.toHom.app V).hom d)).symm
  let _t3 : IsScalarTower Γ(C.toScheme, W) (C.toScheme.presheaf.stalk x) ((C.baseChange Ω).toScheme.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _t4 : IsScalarTower Γ(D.toScheme, V) ((D.baseChange Ω).toScheme.presheaf.stalk b') ((C.baseChange Ω).toScheme.presheaf.stalk x') :=
    IsScalarTower.of_algebraMap_eq fun d => by
      have hsq := Scheme.Hom.stalkMap_congr_hom (p ≫ π.toHom) (πΩ.toHom ≫ pD) (isPullback_baseChangeCover Ω π).w x'
      rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hsq
      exact congrArg (fun φ => φ.hom (D.toScheme.presheaf.germ V b hbV d)) hsq
  let _t5 : IsScalarTower Γ((D.baseChange Ω).toScheme, VΩ) ((D.baseChange Ω).toScheme.presheaf.stalk b') ((C.baseChange Ω).toScheme.presheaf.stalk x') :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _t6 : IsScalarTower Γ((D.baseChange Ω).toScheme, VΩ) Γ((C.baseChange Ω).toScheme, WΩ) ((C.baseChange Ω).toScheme.presheaf.stalk x') :=
    IsScalarTower.of_algebraMap_eq fun d => by
      change (πΩ.toHom.stalkMap x').hom ((D.baseChange Ω).toScheme.presheaf.germ VΩ b' hb'VΩ d) =
        ((C.baseChange Ω).toScheme.presheaf.germ WΩ x' hx'WΩ).hom ((πΩ.toHom.appLE VΩ WΩ hWVΩ).hom d)
      rw [Scheme.Hom.germ_stalkMap_apply πΩ.toHom VΩ x' hb'VΩ d, Scheme.Hom.appLE]
      exact (TopCat.Presheaf.germ_res_apply (C.baseChange Ω).toScheme.presheaf (homOfLE hWVΩ) x' hx'WΩ ((πΩ.toHom.app VΩ).hom d)).symm
  let _t7 : IsScalarTower Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ) Γ((C.baseChange Ω).toScheme, WΩ) :=
    IsScalarTower.of_algebraMap_eq fun d => by
      have hcomp := schemeHom_appLE_congr (isPullback_baseChangeCover Ω π).w V WΩ (fun _ hx => hWV hx) (fun _ hx => hWVΩ hx)
      have hl : (πΩ.toHom.appLE VΩ WΩ hWVΩ).hom ((pD.app V).hom d) = ((πΩ.toHom ≫ pD).appLE V WΩ (fun _ hx => hWVΩ hx)).hom d := by
        rw [← appLE_baseChangeProj_refl D Ω V]
        exact congrArg (fun φ : CommRingCat.of _ ⟶ CommRingCat.of _ => φ.hom d) (Scheme.Hom.appLE_comp_appLE πΩ.toHom pD V VΩ WΩ le_rfl hWVΩ)
      have hr : (p.app W).hom ((π.toHom.appLE V W hWV).hom d) = ((p ≫ π.toHom).appLE V WΩ (fun _ hx => hWV hx)).hom d := by
        rw [← appLE_baseChangeProj_refl C Ω W]
        exact congrArg (fun φ : CommRingCat.of _ ⟶ CommRingCat.of _ => φ.hom d) (Scheme.Hom.appLE_comp_appLE p π.toHom V W WΩ hWV le_rfl)
      exact (hl.trans ((congrArg (fun φ : CommRingCat.of _ ⟶ CommRingCat.of _ => φ.hom d) hcomp.symm).trans hr.symm)).symm
  let _t8 : IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _t9 : IsScalarTower Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) ((C.baseChange Ω).toScheme.presheaf.stalk x') :=
    IsScalarTower.of_algebraMap_eq fun w => Scheme.Hom.germ_stalkMap_apply p W x' hxW w
  let _locD : IsLocalization.AtPrime (D.toScheme.presheaf.stalk b) (hV.primeIdealOf ⟨b, hbV⟩).asIdeal := hV.isLocalization_stalk ⟨b, hbV⟩
  let _locC : IsLocalization.AtPrime (C.toScheme.presheaf.stalk x) (hW.primeIdealOf ⟨x, hxW⟩).asIdeal := hW.isLocalization_stalk ⟨x, hxW⟩
  let _locD' : IsLocalization.AtPrime ((D.baseChange Ω).toScheme.presheaf.stalk b') (hVΩ.primeIdealOf ⟨b', hb'VΩ⟩).asIdeal := hVΩ.isLocalization_stalk ⟨b', hb'VΩ⟩
  let _locC' : IsLocalization.AtPrime ((C.baseChange Ω).toScheme.presheaf.stalk x') (hWΩ.primeIdealOf ⟨x', hx'WΩ⟩).asIdeal := hWΩ.isLocalization_stalk ⟨x', hx'WΩ⟩
  let _instPush : Algebra.IsPushout Γ(D.toScheme, V) Γ((D.baseChange Ω).toScheme, VΩ) Γ(C.toScheme, W) Γ((C.baseChange Ω).toScheme, WΩ) :=
    isPushout_preimage_cover Ω π hV hW hWV
  change Function.Bijective (LinearMap.liftBaseChange ((C.baseChange Ω).toScheme.presheaf.stalk x')
    (KaehlerDifferential.map (D.toScheme.presheaf.stalk b) ((D.baseChange Ω).toScheme.presheaf.stalk b')
      (C.toScheme.presheaf.stalk x) ((C.baseChange Ω).toScheme.presheaf.stalk x')))
  exact bijective_kaehlerBaseChange_of_isPushout_isLocalization
    (hV.primeIdealOf ⟨b, hbV⟩).asIdeal.primeCompl (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl
    (hVΩ.primeIdealOf ⟨b', hb'VΩ⟩).asIdeal.primeCompl (hWΩ.primeIdealOf ⟨x', hx'WΩ⟩).asIdeal.primeCompl

section ExtendScalarsTensor

variable {Rx Rx' Sx Sx' : Type u} [CommRing Rx] [CommRing Rx'] [CommRing Sx] [CommRing Sx']
  (φR : Rx →+* Rx') (φS : Sx →+* Sx') (eqRx : Rx ≃+* Sx) (eqRx' : Rx' ≃+* Sx')
  (hring : ∀ r : Rx, eqRx' (φR r) = φS (eqRx r)) (S : ModuleCat.{u} Rx) [Module Sx S]
  (hmod : ∀ (r : Rx) (m : S), r • m = (eqRx r) • m) {W : Type u} [AddCommGroup W] [Module Sx W]
  (ex : (S : Type u) ≃ₗ[Sx] W)

/-- Adjoint base map `S ⟶ restrictScalars φR (of Rx' (Sx' ⊗[Sx] W))` induced by `ex : S ≃ₗ[Sx] W`. -/
noncomputable def extendScalarsTensorBase :
    let _algS : Algebra Sx Sx' := φS.toAlgebra
    let _modTgt : Module Rx' (Sx' ⊗[Sx] W) := Module.compHom _ eqRx'.toRingHom
    S ⟶ (ModuleCat.restrictScalars.{u, u, u} φR).obj (ModuleCat.of Rx' (Sx' ⊗[Sx] W)) :=
  let _algS : Algebra Sx Sx' := φS.toAlgebra
  let _modTgt : Module Rx' (Sx' ⊗[Sx] W) := Module.compHom _ eqRx'.toRingHom
  let M_rest := (ModuleCat.restrictScalars.{u, u, u} φR).obj (ModuleCat.of Rx' (Sx' ⊗[Sx] W))
  let _instMod_rest : Module Rx M_rest := M_rest.isModule
  ModuleCat.ofHom (Y := M_rest)
    { toFun := fun m => (1 : Sx') ⊗ₜ[Sx] ex m
      map_add' := fun m₁ m₂ =>
        (congrArg ((1 : Sx') ⊗ₜ[Sx] ·) (ex.map_add m₁ m₂)).trans (TensorProduct.tmul_add (1 : Sx') (ex m₁) (ex m₂))
      map_smul' := fun r m => by
        change (1 : Sx') ⊗ₜ[Sx] ex (r • m) = (eqRx' (φR r)) • ((1 : Sx') ⊗ₜ[Sx] ex m)
        rw [hmod r m, ex.map_smul (eqRx r) m, TensorProduct.tmul_smul, hring r,
          TensorProduct.smul_tmul' (eqRx r), TensorProduct.smul_tmul' (φS (eqRx r)),
          Algebra.smul_def (R := Sx) (eqRx r) 1, smul_eq_mul]
        simp only [mul_one]; rfl }

/-- Adjunction transpose `(ModuleCat.extendScalars φR).obj S ⟶ ModuleCat.of Rx' (Sx' ⊗[Sx] W)`. -/
noncomputable def extendScalarsTensorHom :
    let _algS : Algebra Sx Sx' := φS.toAlgebra
    let _modTgt : Module Rx' (Sx' ⊗[Sx] W) := Module.compHom _ eqRx'.toRingHom
    (ModuleCat.extendScalars φR).obj S ⟶ ModuleCat.of Rx' (Sx' ⊗[Sx] W) :=
  let _algS : Algebra Sx Sx' := φS.toAlgebra
  let _modTgt : Module Rx' (Sx' ⊗[Sx] W) := Module.compHom _ eqRx'.toRingHom
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φR).homEquiv S
    (ModuleCat.of Rx' (Sx' ⊗[Sx] W))).symm (extendScalarsTensorBase φR φS eqRx eqRx' hring S hmod ex)

/-- `extendScalarsTensorHom` sends the adjunction unit image of `m` to `1 ⊗ₜ ex m`. -/
theorem extendScalarsTensorHom_unit (m : S) :
    let _algS : Algebra Sx Sx' := φS.toAlgebra
    let _modTgt : Module Rx' (Sx' ⊗[Sx] W) := Module.compHom _ eqRx'.toRingHom
    (extendScalarsTensorHom φR φS eqRx eqRx' hring S hmod ex).hom
        (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} φR).unit.app S).hom m) =
      (1 : Sx') ⊗ₜ[Sx] ex m := by
  let _algS : Algebra Sx Sx' := φS.toAlgebra
  let _modTgt : Module Rx' (Sx' ⊗[Sx] W) := Module.compHom _ eqRx'.toRingHom
  let adjExt := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φR
  let φSrc := extendScalarsTensorHom φR φS eqRx eqRx' hring S hmod ex
  exact congrArg (fun ψ => ψ.hom m) ((adjExt.homEquiv_unit (f := φSrc)).symm.trans
    (Equiv.apply_symm_apply (adjExt.homEquiv S _) (extendScalarsTensorBase φR φS eqRx eqRx' hring S hmod ex)))

/-- Canonical isomorphism `(ModuleCat.extendScalars φR).obj S ≅ ModuleCat.of Rx' (Sx' ⊗[Sx] W)`. -/
noncomputable def extendScalarsTensorEquivIso :
    let _algS : Algebra Sx Sx' := φS.toAlgebra
    let _modTgt : Module Rx' (Sx' ⊗[Sx] W) := Module.compHom _ eqRx'.toRingHom
    (ModuleCat.extendScalars φR).obj S ≅ ModuleCat.of Rx' (Sx' ⊗[Sx] W) := by
  let _algS : Algebra Sx Sx' := φS.toAlgebra
  let _modTgt : Module Rx' (Sx' ⊗[Sx] W) := Module.compHom _ eqRx'.toRingHom
  let adjExt := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φR
  let src0 := (ModuleCat.extendScalars φR).obj S
  let φSrc := extendScalarsTensorHom φR φS eqRx eqRx' hring S hmod ex
  let ιS (m : S) : src0 := (adjExt.unit.app S).hom m
  have hι_smul : ∀ (r : Rx) (a : S), ιS (r • a) = φR r • ιS a := fun r a => ((adjExt.unit.app S).hom.map_smul r a).trans rfl
  let _instMod_src0 : Module Sx' src0 := Module.compHom src0 eqRx'.symm.toRingHom
  let _instMod_Sx_src0 : Module Sx src0 := Module.compHom src0 (eqRx'.symm.toRingHom.comp φS)
  let _instTower_src0 : IsScalarTower Sx Sx' src0 := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _instComm_src0 : SMulCommClass Sx Sx' src0 := ⟨fun c s' u => by
    change (eqRx'.symm (φS c)) • ((eqRx'.symm s') • u) = (eqRx'.symm s') • ((eqRx'.symm (φS c)) • u)
    rw [← mul_smul, ← mul_smul, mul_comm]⟩
  let invFunLin (s' : Sx') : W →ₗ[Sx] src0 :=
    { toFun := fun ω => (eqRx'.symm s') • ιS (ex.symm ω)
      map_add' := fun ω₁ ω₂ => (congrArg (eqRx'.symm s' • ·) ((congrArg ιS (ex.symm.map_add ω₁ ω₂)).trans
        ((adjExt.unit.app S).hom.map_add (ex.symm ω₁) (ex.symm ω₂)))).trans (smul_add _ _ _)
      map_smul' := fun c ω => by
        have hsm : ιS (ex.symm (c • ω)) = φR (eqRx.symm c) • ιS (ex.symm ω) :=
          ((congrArg ιS (ex.symm.map_smul c ω)).trans
            (congrArg ιS ((congrArg (· • ex.symm ω) (eqRx.apply_symm_apply c).symm).trans
              (hmod (eqRx.symm c) (ex.symm ω)).symm))).trans
            (hι_smul (eqRx.symm c) (ex.symm ω))
        have hc : eqRx'.symm (φS c) = φR (eqRx.symm c) :=
          eqRx'.symm_apply_eq.mpr ((hring (eqRx.symm c)).trans (congrArg φS (eqRx.apply_symm_apply c))).symm
        change (eqRx'.symm s') • ιS (ex.symm (c • ω)) = (eqRx'.symm (φS c)) • ((eqRx'.symm s') • ιS (ex.symm ω))
        rw [hsm, hc, ← mul_smul, mul_comm (eqRx'.symm s'), mul_smul] }
  let invL : Sx' ⊗[Sx] W →ₗ[Sx'] src0 := TensorProduct.AlgebraTensorModule.lift
    { toFun := invFunLin
      map_add' := fun s₁ s₂ => LinearMap.ext fun ω => (congrArg (· • ιS (ex.symm ω)) (map_add eqRx'.symm s₁ s₂)).trans (add_smul _ _ _)
      map_smul' := fun a s' => LinearMap.ext fun ω => (congrArg (· • ιS (ex.symm ω)) (map_mul eqRx'.symm a s')).trans (mul_smul _ _ _) }
  have hiso : IsIso φSrc := (ConcreteCategory.isIso_iff_bijective φSrc).mpr ⟨fun x₁ x₂ h => by
    have hl : ∀ z : src0, invL (φSrc z) = z := fun z => by
      suffices heq : φSrc ≫ (ModuleCat.ofHom (Y := src0)
          { toFun := invL, map_add' := fun y₁ y₂ => invL.map_add y₁ y₂
            map_smul' := fun r' y => (invL.map_smul (eqRx' r') y).trans (congrArg (fun a : Rx' => a • invL y) (eqRx'.symm_apply_apply r')) } :
          ModuleCat.of Rx' (Sx' ⊗[Sx] W) ⟶ src0) = 𝟙 src0 from congrArg (fun k : src0 ⟶ src0 => k.hom z) heq
      apply (adjExt.homEquiv S _).injective
      refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
      have hunit : φSrc.hom (ιS m) = (1 : Sx') ⊗ₜ[Sx] ex m := extendScalarsTensorHom_unit φR φS eqRx eqRx' hring S hmod ex m
      change invL (φSrc.hom (ιS m)) = ιS m
      rw [hunit]
      exact (congrArg (fun a : Rx' => a • ιS (ex.symm (ex m))) (map_one eqRx'.symm)).trans
        ((one_smul Rx' (ιS (ex.symm (ex m)))).trans (congrArg ιS (ex.symm_apply_apply m)))
    exact (hl x₁).symm.trans ((congrArg invL h).trans (hl x₂)), fun y => ⟨invL y, by
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂]
    | tmul s' ω =>
      have hunit : φSrc.hom (ιS (ex.symm ω)) = (1 : Sx') ⊗ₜ[Sx] ex (ex.symm ω) :=
        extendScalarsTensorHom_unit φR φS eqRx eqRx' hring S hmod ex (ex.symm ω)
      have h1 : φSrc.hom ((eqRx'.symm s') • ιS (ex.symm ω)) = s' ⊗ₜ[Sx] ω := by
        rw [φSrc.hom.map_smul, hunit, ex.apply_symm_apply]
        change (eqRx' (eqRx'.symm s')) • ((1 : Sx') ⊗ₜ[Sx] ω) = s' ⊗ₜ[Sx] ω
        rw [eqRx'.apply_symm_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change φSrc.hom ((eqRx'.symm s') • ιS (ex.symm ω)) = s' ⊗ₜ[Sx] ω; exact h1⟩⟩
  let _instIso := hiso
  exact asIso φSrc

end ExtendScalarsTensor

/-- Compatibility of `ringStalkRingEquiv` with `Stacks.RingedSpace.stalkRingMap` along `baseChangeProj`. -/
theorem ringStalkRingEquiv_stalkRingMap (x' : (C.baseChange Ω).toScheme)
    (r : TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafRing C.toScheme.toSheafedSpace).obj ((baseChangeProj C Ω).toLRSHom.toShHom.hom.base x')) :
    ringStalkRingEquiv (C.baseChange Ω).toScheme x'
        ((Stacks.RingedSpace.stalkRingMap (baseChangeProj C Ω).toLRSHom.toShHom x').hom r) =
      ((baseChangeProj C Ω).stalkMap x').hom (ringStalkRingEquiv C.toScheme ((baseChangeProj C Ω).base x') r) := by
  let p := baseChangeProj C Ω
  let psh := p.toLRSHom.toShHom
  let x := psh.hom.base x'
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (structureSheafRing C.toScheme.toSheafedSpace).obj r
  let sC : Γ(C.toScheme, U) := s
  have h1 := Stacks.RingedSpace.stalkRingMap_germ psh x' U hxU sC
  have h2 : (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing (C.baseChange Ω).toScheme.toRingedSpace).obj (p ⁻¹ᵁ U) x' hxU).hom ((p.app U).hom sC) =
      (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace).obj ((RingedSpaceModuleAdjunction.opensMap psh).obj U) x' hxU).hom
        ((RingedSpaceModuleAdjunction.structureSheafHom psh).hom.app (op U) sC) := rfl
  have h3 : (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing C.toScheme.toRingedSpace).obj U x hxU).hom sC =
      (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing C.toScheme.toSheafedSpace).obj U x hxU).hom sC := rfl
  have hL := (congrArg (ringStalkRingEquiv (C.baseChange Ω).toScheme x') (h1.trans h2.symm)).trans
    (ringStalkRingEquiv_germ (C.baseChange Ω).toScheme x' (p ⁻¹ᵁ U) hxU ((p.app U).hom sC))
  have hR := (congrArg (p.stalkMap x').hom ((congrArg (ringStalkRingEquiv C.toScheme x) h3.symm).trans
    (ringStalkRingEquiv_germ C.toScheme x U hxU sC))).trans (Scheme.Hom.germ_stalkMap_apply p U x' hxU sC)
  exact hL.trans hR.symm

/-- `pullbackCotangentMap π Ω` is an isomorphism of sheaves of modules on `C_Ω`. -/
theorem isIso_pullbackCotangentMap : IsIso (pullbackCotangentMap π Ω) := by
  let p := baseChangeProj C Ω
  let psh := p.toLRSHom.toShHom
  let O := structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace
  refine ExtensionByZeroModules.isIso_of_stalk_isIso O (pullbackCotangentMap π Ω) fun x' => ?_
  let πΩ := (CurveCover.baseChange Ω π)
  let x := p.base x'
  let Rx := TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing C.toScheme.toSheafedSpace).obj (psh.hom.base x')
  let Rx' := TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing (C.baseChange Ω).toScheme.toSheafedSpace).obj x'
  let Sx := C.toScheme.presheaf.stalk x
  let Sx' := (C.baseChange Ω).toScheme.presheaf.stalk x'
  let _instCommRx : CommRing Rx := Stacks.RingedSpace.structureStalkCommRing C.toScheme.toSheafedSpace (psh.hom.base x')
  let _instCommRx' : CommRing Rx' := Stacks.RingedSpace.structureStalkCommRing (C.baseChange Ω).toScheme.toSheafedSpace x'
  suffices hiso : IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x').map (pullbackCotangentMap π Ω)) from
    (ConcreteCategory.isIso_iff_bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x').map
      ((ExtensionByZeroModules.toAb O).map (pullbackCotangentMap π Ω)))).mpr
      ((ConcreteCategory.isIso_iff_bijective ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x').map
        (pullbackCotangentMap π Ω))).mp hiso)
  let isoPB := (Stacks.RingedSpace.stalkModulePullbackFunctorIso psh x').app (curveCoverCotangentSheaf π)
  suffices hcomp : IsIso (isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x').map (pullbackCotangentMap π Ω)) by
    let _instComp := hcomp
    exact IsIso.of_isIso_comp_left isoPB.inv _
  let _instMod_x := stalkObjSchemeModule C.toScheme x (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials π.toHom.toLRSHom.toShHom)
  let _instMod_x' := stalkObjSchemeModule (C.baseChange Ω).toScheme x' (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials πΩ.toHom.toLRSHom.toShHom)
  let _algp : Algebra Sx Sx' := (p.stalkMap x').hom.toAlgebra
  let _algx : Algebra (D.toScheme.presheaf.stalk (π.toHom.base x)) Sx := schemeStalkAlgebra π.toHom x
  let _algx' : Algebra ((D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')) Sx' := schemeStalkAlgebra πΩ.toHom x'
  let eqRx : Rx ≃+* Sx := ringStalkRingEquiv C.toScheme x
  let eqRx' : Rx' ≃+* Sx' := ringStalkRingEquiv (C.baseChange Ω).toScheme x'
  let S := (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing C.toScheme.toSheafedSpace) (psh.hom.base x')).obj (curveCoverCotangentSheaf π)
  let _instMod_S : Module Sx S := Module.compHom S eqRx.symm.toRingHom
  let ex : (S : Type u) ≃ₗ[Sx] Ω[Sx ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)] := moduleOfDifferentials_stalkLinearEquiv_kaehler π.toHom x
  let ex' := moduleOfDifferentials_stalkLinearEquiv_kaehler πΩ.toHom x'
  let hring : ∀ r : Rx, eqRx' ((Stacks.RingedSpace.stalkRingMap psh x').hom r) = (p.stalkMap x').hom (eqRx r) :=
    ringStalkRingEquiv_stalkRingMap Ω x'
  let modRx'_Tgt : Module Rx' (Ω[Sx' ⁄ (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')]) := Module.compHom _ eqRx'.toRingHom
  let eTgt : ModuleCat.of Rx' ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x').obj (curveCoverCotangentSheaf πΩ)) ≅
      ModuleCat.of Rx' Ω[Sx' ⁄ (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')] :=
    LinearEquiv.toModuleIso
      { toAddEquiv := ex'.toAddEquiv
        map_smul' := fun r' m => (congrArg ex' (congrArg (· • m) (eqRx'.symm_apply_apply r').symm)).trans (ex'.map_smul (eqRx' r') m) }
  let modRx'_Src : Module Rx' (Sx' ⊗[Sx] Ω[Sx ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)]) := Module.compHom _ eqRx'.toRingHom
  let algRxRx' : Algebra Rx Rx' := (Stacks.RingedSpace.stalkRingMap psh x').hom.toAlgebra
  let ψMap : ModuleCat.of Rx' (Sx' ⊗[Sx] Ω[Sx ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)]) ⟶
      ModuleCat.of Rx' Ω[Sx' ⁄ (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')] :=
    ModuleCat.ofHom
      { toFun := stalkKaehlerBaseChangeMap π Ω x'
        map_add' := fun v₁ v₂ => (stalkKaehlerBaseChangeMap π Ω x').map_add v₁ v₂
        map_smul' := fun r' v => (stalkKaehlerBaseChangeMap π Ω x').map_smul (eqRx' r') v }
  let hψIso : IsIso ψMap := (ConcreteCategory.isIso_iff_bijective ψMap).mpr (bijective_stalkKaehlerBaseChangeMap π Ω x')
  let β_base := isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x').map (pullbackCotangentMap π Ω)
  let adjExt := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (Stacks.RingedSpace.stalkRingMap psh x').hom
  let src0 := (Stacks.RingedSpace.stalkBaseChange psh x').obj S
  let ιS (m : S) : src0 := (adjExt.unit.app S).hom m
  have hι_zero : ιS 0 = 0 := (adjExt.unit.app S).hom.map_zero
  have hι_add : ∀ a b : S, ιS (a + b) = ιS a + ιS b := fun a b => (adjExt.unit.app S).hom.map_add a b
  have hι_smul : ∀ (r : Rx) (a : S), ιS (r • a) = (Stacks.RingedSpace.stalkRingMap psh x').hom r • ιS a :=
    fun r a => ((adjExt.unit.app S).hom.map_smul r a).trans rfl
  let hmodS : ∀ (r : Rx) (m : S), r • m = (eqRx r) • m := fun r m => congrArg (· • m) (eqRx.symm_apply_apply r).symm
  let φSrcIso := extendScalarsTensorEquivIso (Stacks.RingedSpace.stalkRingMap psh x').hom (p.stalkMap x').hom eqRx eqRx' hring S hmodS ex
  let φSrc : src0 ⟶ ModuleCat.of Rx' (Sx' ⊗[Sx] Ω[Sx ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)]) := φSrcIso.hom
  let hφSrcIso : IsIso φSrc := (inferInstance : IsIso φSrcIso.hom)
  have htri : β_base ≫ eTgt.hom = φSrc ≫ ψMap := by
    apply (adjExt.homEquiv S _).injective
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    have hgen : ex m ∈ Submodule.span Sx (Set.range (KaehlerDifferential.D (D.toScheme.presheaf.stalk (π.toHom.base x)) Sx)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    suffices hD : ∀ (r_m : S) (U : C.toScheme.Opens) (hxU : psh.hom.base x' ∈ U) (a : Γ(C.toScheme, U)),
        r_m = (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (curveCoverCotangentSheaf π).val.presheaf U (psh.hom.base x') hxU).hom
          ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation π.toHom.toLRSHom.toShHom).d a) →
        eTgt.hom (β_base.hom (ιS r_m)) = ψMap.hom (φSrc.hom (ιS r_m)) by
      suffices hspan : ∀ ω ∈ Submodule.span Sx (Set.range (KaehlerDifferential.D (D.toScheme.presheaf.stalk (π.toHom.base x)) Sx)),
          eTgt.hom (β_base.hom (ιS (ex.symm ω))) = ψMap.hom (φSrc.hom (ιS (ex.symm ω))) from
        (congrArg (fun z => eTgt.hom (β_base.hom (ιS z))) (ex.symm_apply_apply m).symm).trans
          ((hspan (ex m) hgen).trans (congrArg (fun z => ψMap.hom (φSrc.hom (ιS z))) (ex.symm_apply_apply m)))
      intro ω hω
      induction hω using Submodule.span_induction with
      | mem _ hr =>
        obtain ⟨s, rfl⟩ := hr
        obtain ⟨U, hxU, a, rfl⟩ := C.toScheme.presheaf.exists_germ_eq s
        have hex_germ : ex.symm (KaehlerDifferential.D (D.toScheme.presheaf.stalk (π.toHom.base x)) Sx
            ((C.toScheme.presheaf.germ U x hxU).hom a)) =
            (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (curveCoverCotangentSheaf π).val.presheaf U (psh.hom.base x') hxU).hom
              ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation π.toHom.toLRSHom.toShHom).d a) :=
          ex.symm_apply_eq.mpr (moduleOfDifferentials_stalkLinearEquiv_kaehler_germ π.toHom x U hxU a).symm
        exact hD _ U hxU a hex_germ
      | zero =>
        have h0 : ιS (ex.symm (0 : Ω[Sx ⁄ D.toScheme.presheaf.stalk (π.toHom.base x)])) = 0 := (congrArg ιS ex.symm.map_zero).trans hι_zero
        exact ((congrArg (fun z => eTgt.hom.hom (β_base.hom z)) h0).trans ((congrArg eTgt.hom.hom β_base.hom.map_zero).trans eTgt.hom.hom.map_zero)).trans
          (((congrArg (fun z => ψMap.hom (φSrc.hom z)) h0).trans ((congrArg ψMap.hom φSrc.hom.map_zero).trans ψMap.hom.map_zero)).symm)
      | add a b _ _ ih₁ ih₂ =>
        have ha : ιS (ex.symm (a + b)) = ιS (ex.symm a) + ιS (ex.symm b) := (congrArg ιS (ex.symm.map_add a b)).trans (hι_add _ _)
        exact ((congrArg (fun z => eTgt.hom.hom (β_base.hom z)) ha).trans ((congrArg eTgt.hom.hom (β_base.hom.map_add _ _)).trans
          ((eTgt.hom.hom.map_add _ _).trans (congrArg₂ (· + ·) ih₁ ih₂)))).trans
          (((congrArg (fun z => ψMap.hom (φSrc.hom z)) ha).trans ((congrArg ψMap.hom (φSrc.hom.map_add _ _)).trans (ψMap.hom.map_add _ _))).symm)
      | smul c y _ hy =>
        have hunit_sm : ιS (ex.symm (c • y)) = ((Stacks.RingedSpace.stalkRingMap psh x').hom (eqRx.symm c)) • ιS (ex.symm y) := (congrArg ιS (ex.symm.map_smul c y)).trans (hι_smul (eqRx.symm c) (ex.symm y))
        exact ((congrArg (fun z => eTgt.hom.hom (β_base.hom z)) hunit_sm).trans ((congrArg eTgt.hom.hom (β_base.hom.map_smul _ _)).trans
          ((eTgt.hom.hom.map_smul _ _).trans (congrArg (_ • ·) hy)))).trans
          (((congrArg (fun z => ψMap.hom (φSrc.hom z)) hunit_sm).trans ((congrArg ψMap.hom (φSrc.hom.map_smul _ _)).trans (ψMap.hom.map_smul _ _))).symm)
    intro r_m U hxU a hr_eq
    subst hr_eq
    let da := (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation π.toHom.toLRSHom.toShHom).d a
    let ga := (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (curveCoverCotangentSheaf π).val.presheaf U (psh.hom.base x') hxU).hom da
    let unit_da := ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction psh).unit.app (curveCoverCotangentSheaf π)).val.app (op U) da
    have hunit_app := stalkModulePullbackFunctorIso_inv_app_unit psh x' (curveCoverCotangentSheaf π) U hxU da
    have hφSrc_unit : φSrc.hom (ιS ga) = (1 : Sx') ⊗ₜ[Sx] ex ga :=
      extendScalarsTensorHom_unit (Stacks.RingedSpace.stalkRingMap psh x').hom (p.stalkMap x').hom eqRx eqRx' hring S hmodS ex ga
    have hdiff' : ((pullbackCotangentMap π Ω).val.app (op (p ⁻¹ᵁ U))).hom unit_da = (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation πΩ.toHom.toLRSHom.toShHom).d ((p.app U).hom a) :=
      Stacks.Sheaves.RingedSpaceDifferentials.differentialMap_isDifferentialMap psh π.toHom.toLRSHom.toShHom πΩ.toHom.toLRSHom.toShHom
        (baseChangeProj D Ω).toLRSHom.toShHom (congrArg LocallyRingedSpace.Hom.toShHom (congrArg Scheme.Hom.toLRSHom (isPullback_baseChangeCover Ω π).w)) U a
    have hL12 := (congrArg (fun z => ex' (((AlgebraicGeometry.SheafOfModules.stalkFunctor O x').map (pullbackCotangentMap π Ω)).hom z)) hunit_app).trans
      (congrArg ex' (AlgebraicGeometry.SheafOfModules.stalkMap_germ O x' (pullbackCotangentMap π Ω) (p ⁻¹ᵁ U) hxU unit_da))
    have hL34 := (congrArg (fun z => ex' ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (curveCoverCotangentSheaf πΩ).val.presheaf (p ⁻¹ᵁ U) x' hxU).hom z)) hdiff').trans
      (moduleOfDifferentials_stalkLinearEquiv_kaehler_germ πΩ.toHom x' (p ⁻¹ᵁ U) hxU ((p.app U).hom a))
    have hga : ex ga = KaehlerDifferential.D (D.toScheme.presheaf.stalk (π.toHom.base x)) Sx ((C.toScheme.presheaf.germ U x hxU).hom a) :=
      moduleOfDifferentials_stalkLinearEquiv_kaehler_germ π.toHom x U hxU a
    have hR2 : stalkKaehlerBaseChangeMap π Ω x' ((1 : Sx') ⊗ₜ[Sx] ex ga) =
        KaehlerDifferential.D ((D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')) Sx'
          ((p.stalkMap x').hom ((C.toScheme.presheaf.germ U x hxU).hom a)) := by
      rw [hga]
      dsimp [stalkKaehlerBaseChangeMap]
      rw [LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
      rfl
    exact (hL12.trans hL34).trans ((congrArg ψMap.hom hφSrc_unit).trans (hR2.trans (congrArg (KaehlerDifferential.D ((D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base x')) Sx') (Scheme.Hom.germ_stalkMap_apply p U x' hxU a)))).symm
  let _instIso_tri : IsIso (β_base ≫ eTgt.hom) := by rw [htri]; exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right β_base eTgt.hom

/-- `p^* (curveCoverCotangentSheaf π) ≅ curveCoverCotangentSheaf (π.baseChange Ω)`. -/
def pullbackCotangentIso :
    (RingedSpaceModuleAdjunction.modulePullback (baseChangeProj C Ω).toLRSHom.toShHom).obj
        (curveCoverCotangentSheaf π) ≅
      curveCoverCotangentSheaf (CurveCover.baseChange Ω π) :=
  let _instIso : IsIso (pullbackCotangentMap π Ω) := isIso_pullbackCotangentMap π Ω
  asIso (pullbackCotangentMap π Ω)

end CotangentBaseChange

end SimplyBranched
