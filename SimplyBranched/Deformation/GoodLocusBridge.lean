/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.ExtBaseChange
public import SimplyBranched.Deformation.Prop23
public import SimplyBranched.Deformation.FormalAlgLift
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackComp

/-!
# First-Order Deformation Bridge for `Ext¹(Ω_{C/D}, 𝒪_C)`

This helper module connects `Abelian.Ext¹(curveCoverCotangentSheaf π, 𝒪_C)` to first-order
deformations `DeformationOver π (TruncPoly.aug 1)` via `prop_2_2_torsor` and
`curveCover_cotangentComplexDerived_iso_single`:
1. `SimplyBranched.truncZeroSchemeIso`: `D ≅ constCurve D (TruncPoly k 0)`.
2. `SimplyBranched.pulledIdeal_trivialZero_iso_unit`:
   `pulledIdeal (TruncPoly.smallExtension 0) 𝒟₀ ≅ SheafOfModules.unit 𝒪_{𝒟₀.C_A}`.
3. `SimplyBranched.extOneToCotangentExt`: additive equivalence
   `Abelian.Ext¹(curveCoverCotangentSheaf π, 𝒪_C) ≃+ cotangentExt 𝒟₀.cover (pulledIdeal E₀ 𝒟₀) 1`.
4. `SimplyBranched.firstOrderDeformationOfExtClass` together with `AddTorsor` `vsub` and
   `differenceClass` compatibility.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

open SimplyBranched.Deformation SimplyBranched.CurveCover

namespace SimplyBranched

attribute [local instance] HasDerivedCategory.standard

section FirstOrderBridge

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k} (π : CurveCover k C D)

/-- Scheme isomorphism `D ≅ D ×_k Spec (TruncPoly k 0)` compatible with `truncAugImm D 1` and
`truncProjImm D 0`. -/
def truncZeroSchemeIso (D : SmoothCurve k) :
    D.toScheme ≅ (Deformation.constCurve D (Deformation.TruncPoly k 0)).toScheme :=
  Deformation.curveIsoConstCurveBase D ≪≫
    { hom := Deformation.CompatibleFormalSystem.constCurveProj D (Deformation.TruncPoly.aug (k := k) 0)
      inv := Deformation.CompatibleFormalSystem.constCurveProj D
        (Deformation.truncPolyZeroEquivBase k).symm.toAlgHom
      hom_inv_id := Deformation.constCurveProj_comp_eq_id D _ _
        (AlgHom.ext fun c => (Deformation.truncPolyZeroEquivBase k).right_inv c)
      inv_hom_id := Deformation.constCurveProj_comp_eq_id D _ _
        (AlgHom.ext fun x => (Deformation.truncPolyZeroEquivBase k).left_inv x) }

omit [CharZero k] in
theorem truncZeroSchemeIso_hom_comp_truncProjImm (D : SmoothCurve k) :
    (truncZeroSchemeIso D).hom ≫ Deformation.truncProjImm D 0 = Deformation.truncAugImm D 1 := by
  dsimp only [truncZeroSchemeIso, Iso.trans_hom, Deformation.truncProjImm, Deformation.truncAugImm]
  rw [Category.assoc, Deformation.constCurveProj_comp]
  congr 1
  congr 1
  exact Deformation.TruncPoly.comp_aug (Nat.zero_le 1)

omit [CharZero k] in
theorem truncZeroSchemeIso_inv_eq_constCurveToCurve (D : SmoothCurve k) :
    (truncZeroSchemeIso D).inv = Deformation.constCurveToCurve D (Deformation.TruncPoly k 0) := by
  dsimp only [truncZeroSchemeIso, Iso.trans_inv, Iso.symm_inv]
  have hinv : (Deformation.curveIsoConstCurveBase D).inv = Deformation.constCurveToCurve D k := rfl
  rw [hinv]
  exact Deformation.constCurveProj_comp_toCurve D _

set_option backward.isDefEq.respectTransparency false in
/-- For any scheme isomorphism `e : X ≅ Y`, `unitToPushforwardObjUnit` at `e.hom` is an isomorphism. -/
theorem isIso_unitToPushforwardObjUnit_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit
      (RingedSpaceModuleAdjunction.structureSheafHom f.toLRSHom.toShHom)) := by
  change @IsIso Y.Modules _ _ _
    (SheafOfModules.unitToPushforwardObjUnit
      (RingedSpaceModuleAdjunction.structureSheafHom f.toLRSHom.toShHom))
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  have happ : IsIso (f.app U) := inferInstance
  have hring : IsIso ((forget₂ CommRingCat.{u} RingCat.{u}).map (f.app U)) :=
    isIso_map' _ happ
  have hab : IsIso ((forget₂ RingCat.{u} AddCommGrpCat.{u}).map
      ((forget₂ CommRingCat.{u} RingCat.{u}).map (f.app U))) :=
    isIso_map' _ hring
  have hbij : Function.Bijective ((SheafOfModules.unitToPushforwardObjUnit
      (RingedSpaceModuleAdjunction.structureSheafHom f.toLRSHom.toShHom)).val.app (op U)).hom := by
    change Function.Bijective ((forget₂ RingCat.{u} AddCommGrpCat.{u}).map
      ((forget₂ CommRingCat.{u} RingCat.{u}).map (f.app U)))
    exact (ConcreteCategory.isIso_iff_bijective _).mp hab
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij

/-- Helper: counit isomorphism from `[G.Full]` and `[G.Faithful]`. -/
def adjCounitIsoOfFullFaithful {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) [G.Full] [G.Faithful] (X : 𝒟) :
    F.obj (G.obj X) ≅ X :=
  Deformation.asIso' (inferInstance : IsIso (adj.counit.app X))

/-- Helper: `pullback.snd f g` is an isomorphism whenever `f` is. -/
def pullbackSndIsoOfIso {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞}
    (f : X ⟶ Z) (g : Y ⟶ Z) [Limits.HasPullback f g] [IsIso f] :
    Limits.pullback f g ≅ Y :=
  Deformation.asIso' (inferInstance : IsIso (Limits.pullback.snd f g))

set_option backward.isDefEq.respectTransparency false in
lemma isLocallyFree_unit {X : Scheme.{u}} :
    SheafOfModules.IsLocallyFree.{u, u, u} (SheafOfModules.unit X.ringCatSheaf) := by
  let u := SheafOfModules.unit X.ringCatSheaf
  let c : Cofan (fun (_ : PUnit.{u + 1}) => u) := Cofan.mk u (fun _ => 𝟙 u)
  have hc : IsColimit c := Cofan.IsColimit.mk c (fun s => s.inj PUnit.unit)
    (fun s j => by cases j; exact Category.id_comp _)
    (fun s m hm => (Category.id_comp m).symm.trans (hm PUnit.unit))
  let e : SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} ≅ u :=
    IsColimit.coconePointUniqueUpToIso (SheafOfModules.isColimitFreeCofan PUnit.{u + 1}) hc
  obtain ⟨q, hq⟩ :=
    (inferInstance :
      (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).IsLocallyFree).exists_isLocallyFreeData
  have _hiso_over : ∀ i, IsIso (e.hom.over (q.X i)) := fun i =>
    Functor.map_isIso (SheafOfModules.overFunctor X.ringCatSheaf (q.X i)) e.hom
  let q' : u.LocalGeneratorsData :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      generators := fun i => (q.generators i).ofEpi (e.hom.over (q.X i)) }
  have _hq' : q'.IsLocallyFreeData := ⟨fun i => by
    have _hqi := hq.isIso i
    change IsIso ((q.generators i).ofEpi (e.hom.over (q.X i))).π
    rw [SheafOfModules.GeneratingSections.ofEpi_π]
    exact IsIso.comp_isIso⟩
  exact q'.isLocallyFree

set_option backward.isDefEq.respectTransparency false in
/-- Helper: `idealSheaf` of `baseThickening (TruncPoly.smallExtension 0) D` is isomorphic to
`(modulePushforward (baseThickening (TruncPoly.smallExtension 0) D)).obj (unit _)`. -/
def idealSheaf_truncZero_iso_pushforward (D : SmoothCurve k) :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
    let j₀ := Deformation.baseThickening E₀ D
    AlgebraicGeometry.SheafOfModules.idealSheaf j₀.toLRSHom.toShHom ≅
      (RingedSpaceModuleAdjunction.modulePushforward j₀.toLRSHom.toShHom).obj
        (SheafOfModules.unit (structureSheafRing
          (Deformation.constCurve D (Deformation.TruncPoly k 0)).toScheme.toRingedSpace)) := by
  intro E₀ j₀
  let D₀ := (Deformation.constCurve D (Deformation.TruncPoly k 0)).toScheme
  let D₁ := (Deformation.constCurve D (Deformation.TruncPoly k 1)).toScheme
  let unit₁ := SheafOfModules.unit D₁.ringCatSheaf
  let unit₀ := SheafOfModules.unit D₀.ringCatSheaf
  let unitD := SheafOfModules.unit D.toScheme.ringCatSheaf
  let hS := Deformation.shortExact_thickeningShortComplex D 0 unit₁ isLocallyFree_unit
  let S := Deformation.thickeningShortComplex D 0 unit₁
  let u_pb := RingedSpaceModuleAdjunction.modulePullbackUnitIso j₀.toLRSHom.toShHom
  let g_id : S.X₂ ⟶ (RingedSpaceModuleAdjunction.modulePushforward j₀.toLRSHom.toShHom).obj unit₀ :=
    SheafOfModules.unitToPushforwardObjUnit
      (RingedSpaceModuleAdjunction.structureSheafHom j₀.toLRSHom.toShHom)
  have hg_comm : S.g ≫ (RingedSpaceModuleAdjunction.modulePushforward j₀.toLRSHom.toShHom).map u_pb.hom =
      g_id :=
    RingedSpaceModuleAdjunction.unit_app_unit_comp_modulePushforward_map j₀.toLRSHom.toShHom
  let e_X₃ : S.X₃ ≅ (RingedSpaceModuleAdjunction.modulePushforward j₀.toLRSHom.toShHom).obj unit₀ :=
    (RingedSpaceModuleAdjunction.modulePushforward j₀.toLRSHom.toShHom).mapIso u_pb
  let S' : ShortComplex D₁.Modules :=
    ShortComplex.mk S.f g_id (by rw [← hg_comm, ← Category.assoc, S.zero, zero_comp])
  have hS' : S'.ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := S) (S₂ := S') (Iso.refl _) (Iso.refl _) e_X₃
        (by dsimp only [Iso.refl_hom]; rw [Category.id_comp, Category.comp_id])
        (by dsimp only [Iso.refl_hom]; rw [Category.id_comp]; exact hg_comm.symm))
      hS
  have he_ker : S'.X₁ ≅ AlgebraicGeometry.SheafOfModules.idealSheaf j₀.toLRSHom.toShHom :=
    hS'.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)
  let isoD := truncZeroSchemeIso D
  let e_aug_pb : (Scheme.Modules.pullback (Deformation.truncAugImm D 1)).obj unit₁ ≅ unitD :=
    RingedSpaceModuleAdjunction.modulePullbackUnitIso (Deformation.truncAugImm D 1).toLRSHom.toShHom
  let hIso_unitD : IsIso (SheafOfModules.unitToPushforwardObjUnit
      (RingedSpaceModuleAdjunction.structureSheafHom isoD.hom.toLRSHom.toShHom)) :=
    isIso_unitToPushforwardObjUnit_of_isIso isoD.hom
  let e_unitD : (RingedSpaceModuleAdjunction.modulePushforward isoD.hom.toLRSHom.toShHom).obj unitD ≅
      unit₀ :=
    (Deformation.asIso' hIso_unitD).symm
  have hcomp_iso : (Deformation.truncAugImm D 1).toLRSHom.toShHom =
      isoD.hom.toLRSHom.toShHom ≫ j₀.toLRSHom.toShHom :=
    congrArg (fun φ : D.toScheme ⟶ D₁ => φ.toLRSHom.toShHom)
      (truncZeroSchemeIso_hom_comp_truncProjImm D).symm
  let e_pf_comp : (RingedSpaceModuleAdjunction.modulePushforward
        (Deformation.truncAugImm D 1).toLRSHom.toShHom).obj unitD ≅
      (RingedSpaceModuleAdjunction.modulePushforward j₀.toLRSHom.toShHom).obj
        ((RingedSpaceModuleAdjunction.modulePushforward isoD.hom.toLRSHom.toShHom).obj unitD) :=
    eqToIso (by rw [hcomp_iso]) ≪≫
      (RingedSpaceModuleAdjunction.modulePushforwardComp
        isoD.hom.toLRSHom.toShHom j₀.toLRSHom.toShHom).symm.app unitD
  exact he_ker.symm ≪≫
    (RingedSpaceModuleAdjunction.modulePushforward
      (Deformation.truncAugImm D 1).toLRSHom.toShHom).mapIso e_aug_pb ≪≫
    e_pf_comp ≪≫
    (RingedSpaceModuleAdjunction.modulePushforward j₀.toLRSHom.toShHom).mapIso e_unitD

set_option backward.isDefEq.respectTransparency false in
/-- Generic `Scheme`-level isomorphism `f^* t^* ℐ_t ≅ 𝒪_X` built from `ψ : ℐ_t ≅ t_* 𝒪_Y`. -/
def schemePulledIdealIsoUnit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (t : Y ⟶ Z) [(RingedSpaceModuleAdjunction.modulePushforward t.toLRSHom.toShHom).Full] [(RingedSpaceModuleAdjunction.modulePushforward t.toLRSHom.toShHom).Faithful]
    (ψ : AlgebraicGeometry.SheafOfModules.idealSheaf t.toLRSHom.toShHom ≅ (RingedSpaceModuleAdjunction.modulePushforward t.toLRSHom.toShHom).obj (SheafOfModules.unit (structureSheafRing Y.toRingedSpace))) :
    (RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).obj ((RingedSpaceModuleAdjunction.modulePullback t.toLRSHom.toShHom).obj (AlgebraicGeometry.SheafOfModules.idealSheaf t.toLRSHom.toShHom)) ≅ SheafOfModules.unit X.ringCatSheaf :=
  (RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).mapIso ((RingedSpaceModuleAdjunction.modulePullback t.toLRSHom.toShHom).mapIso ψ ≪≫
    adjCounitIsoOfFullFaithful (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction t.toLRSHom.toShHom) (SheafOfModules.unit (structureSheafRing Y.toRingedSpace))) ≪≫ RingedSpaceModuleAdjunction.modulePullbackUnitIso f.toLRSHom.toShHom

set_option backward.isDefEq.respectTransparency false in
/-- Formula for `(schemePulledIdealIsoUnit f t ψ).hom`. -/
theorem schemePulledIdealIsoUnit_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (t : Y ⟶ Z) [(RingedSpaceModuleAdjunction.modulePushforward t.toLRSHom.toShHom).Full] [(RingedSpaceModuleAdjunction.modulePushforward t.toLRSHom.toShHom).Faithful]
    (ψ : AlgebraicGeometry.SheafOfModules.idealSheaf t.toLRSHom.toShHom ≅ (RingedSpaceModuleAdjunction.modulePushforward t.toLRSHom.toShHom).obj (SheafOfModules.unit (structureSheafRing Y.toRingedSpace))) :
    (schemePulledIdealIsoUnit f t ψ).hom = (RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom).map ((RingedSpaceModuleAdjunction.modulePullback t.toLRSHom.toShHom).map ψ.hom ≫
      (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction t.toLRSHom.toShHom).counit.app (SheafOfModules.unit (structureSheafRing Y.toRingedSpace))) ≫ RingedSpaceModuleAdjunction.modulePullbackUnitToUnit f.toLRSHom.toShHom := by
  simp only [schemePulledIdealIsoUnit, Iso.trans_hom, Functor.mapIso_hom, adjCounitIsoOfFullFaithful, Deformation.asIso', asIso_hom, RingedSpaceModuleAdjunction.modulePullbackUnitIso]

set_option backward.isDefEq.respectTransparency false in
/-- Canonical identification `pulledIdeal (TruncPoly.smallExtension 0) 𝒟₀ ≅ unit 𝒪_{𝒟₀.C_A}` for the base-changed trivial deformation `𝒟₀`. -/
def pulledIdeal_trivialZero_iso_unit :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0; let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    Deformation.pulledIdeal E₀ 𝒟₀ ≅ SheafOfModules.unit 𝒟₀.C_A.toScheme.ringCatSheaf := by
  intro E₀ 𝒟₀; let j₀ := Deformation.baseThickening E₀ D; have hbot := Deformation.isFirstOrderThickening_baseThickening E₀ D; have _ : IsClosedImmersion j₀ := hbot.1
  let S := AlgebraicGeometry.RingedSpaceThickening.closedQuotientOfIsThickening j₀.toLRSHom.toShHom (Stacks.Thickenings.isFirstOrderThickening_toShHom j₀ hbot.2).1
  have _ : (RingedSpaceModuleAdjunction.modulePushforward j₀.toLRSHom.toShHom).Full := S.full_modulePushforward; have _ : (RingedSpaceModuleAdjunction.modulePushforward j₀.toLRSHom.toShHom).Faithful := S.faithful_modulePushforward
  exact schemePulledIdealIsoUnit 𝒟₀.cover.toHom j₀ (idealSheaf_truncZero_iso_pushforward D)

set_option backward.isDefEq.respectTransparency false in
omit [CharZero k] in
/-- `.hom` formula for `pulledIdeal_trivialZero_iso_unit π`. -/
theorem pulledIdeal_trivialZero_iso_unit_hom :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0; let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1)); let j₀ := (Deformation.baseThickening E₀ D).toLRSHom.toShHom; let f₀ := 𝒟₀.cover.toHom.toLRSHom.toShHom
    (pulledIdeal_trivialZero_iso_unit π).hom = (RingedSpaceModuleAdjunction.modulePullback f₀).map ((RingedSpaceModuleAdjunction.modulePullback j₀).map (idealSheaf_truncZero_iso_pushforward D).hom ≫
      (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction j₀).counit.app (SheafOfModules.unit (structureSheafRing (Deformation.constCurve D (Deformation.TruncPoly k 0)).toScheme.toRingedSpace))) ≫ RingedSpaceModuleAdjunction.modulePullbackUnitToUnit f₀ := by
  intro E₀ 𝒟₀ j₀ f₀; have hbot := Deformation.isFirstOrderThickening_baseThickening E₀ D; have _ : IsClosedImmersion (Deformation.baseThickening E₀ D) := hbot.1
  let S := AlgebraicGeometry.RingedSpaceThickening.closedQuotientOfIsThickening j₀ (Stacks.Thickenings.isFirstOrderThickening_toShHom (Deformation.baseThickening E₀ D) hbot.2).1
  have _ : (RingedSpaceModuleAdjunction.modulePushforward j₀).Full := S.full_modulePushforward; have _ : (RingedSpaceModuleAdjunction.modulePushforward j₀).Faithful := S.faithful_modulePushforward
  exact schemePulledIdealIsoUnit_hom 𝒟₀.cover.toHom (Deformation.baseThickening E₀ D) (idealSheaf_truncZero_iso_pushforward D)

set_option backward.isDefEq.respectTransparency false in
/-- Canonical scheme isomorphism `C ≅ 𝒟₀.C_A` for the base-changed trivial deformation `𝒟₀` over
`TruncPoly k 0`. -/
def trivialZeroSchemeIso :
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    C.toScheme ≅ 𝒟₀.C_A.toScheme := by
  intro 𝒟₀
  let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
  have hIso_aug : IsIso (Deformation.reductionPoint E₀.aug) := by
    let eSpec := Scheme.Spec.mapIso
      (RingEquiv.toCommRingCatIso (Deformation.truncPolyZeroEquivBase k).toRingEquiv).op
    change IsIso eSpec.hom
    infer_instance
  exact 𝒟₀.redIso.symm ≪≫
    @pullbackSndIsoOfIso _ _ _ _ _ (Deformation.reductionPoint E₀.aug) 𝒟₀.C_A.str _ hIso_aug

set_option backward.isDefEq.respectTransparency false in
omit [CharZero k] in
theorem trivialZeroSchemeIso_hom_cover :
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    (trivialZeroSchemeIso π).hom ≫ 𝒟₀.cover.toHom = π.toHom ≫ (truncZeroSchemeIso D).hom := by
  intro 𝒟₀
  let aug₀ : Deformation.TruncPoly k 0 →ₐ[k] k := Deformation.TruncPoly.aug 0
  have hsnd_D : pullback.snd (Deformation.reductionPoint aug₀)
        (Deformation.constCurve D (Deformation.TruncPoly k 0)).str =
      (Deformation.constCurveFibreIso D aug₀).hom ≫ (truncZeroSchemeIso D).hom := by
    have hcomp : pullback.snd (Deformation.reductionPoint aug₀)
          (Deformation.constCurve D (Deformation.TruncPoly k 0)).str ≫
          (truncZeroSchemeIso D).inv =
        (Deformation.constCurveFibreIso D aug₀).hom :=
      (congrArg (_ ≫ ·) (truncZeroSchemeIso_inv_eq_constCurveToCurve D)).trans rfl
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (truncZeroSchemeIso D).inv_hom_id.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (truncZeroSchemeIso D).hom) hcomp)))
  have hfib : (𝒟₀.cover.fibre (Deformation.reductionPoint aug₀)).toHom ≫
        pullback.snd (Deformation.reductionPoint aug₀)
          (Deformation.constCurve D (Deformation.TruncPoly k 0)).str =
      pullback.snd (Deformation.reductionPoint aug₀) 𝒟₀.C_A.str ≫ 𝒟₀.cover.toHom :=
    pullback.lift_snd _ _ _
  have h_iso_left : (trivialZeroSchemeIso π).hom =
      𝒟₀.redIso.inv ≫ pullback.snd (Deformation.reductionPoint aug₀) 𝒟₀.C_A.str := rfl
  have h_iso : (trivialZeroSchemeIso π).hom ≫ 𝒟₀.cover.toHom =
      𝒟₀.redIso.inv ≫ (pullback.snd (Deformation.reductionPoint aug₀) 𝒟₀.C_A.str ≫ 𝒟₀.cover.toHom) :=
    (congrArg (· ≫ 𝒟₀.cover.toHom) h_iso_left).trans (Category.assoc _ _ _)
  have hstep1 : 𝒟₀.redIso.inv ≫
        (pullback.snd (Deformation.reductionPoint aug₀) 𝒟₀.C_A.str ≫ 𝒟₀.cover.toHom) =
      𝒟₀.redIso.inv ≫
        (((𝒟₀.cover.fibre (Deformation.reductionPoint aug₀)).toHom ≫
          (Deformation.constCurveFibreIso D aug₀).hom) ≫ (truncZeroSchemeIso D).hom) :=
    congrArg (𝒟₀.redIso.inv ≫ ·)
      (hfib.symm.trans ((congrArg (_ ≫ ·) hsnd_D).trans (Category.assoc _ _ _).symm))
  have hstep2 : 𝒟₀.redIso.inv ≫
        (((𝒟₀.cover.fibre (Deformation.reductionPoint aug₀)).toHom ≫
          (Deformation.constCurveFibreIso D aug₀).hom) ≫ (truncZeroSchemeIso D).hom) =
      (𝒟₀.redIso.inv ≫ 𝒟₀.redIso.hom) ≫ (π.toHom ≫ (truncZeroSchemeIso D).hom) :=
    (congrArg (fun f => 𝒟₀.redIso.inv ≫ (f ≫ (truncZeroSchemeIso D).hom))
      𝒟₀.redIso_cover).trans
      ((congrArg (𝒟₀.redIso.inv ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)
  have hstep3 : (𝒟₀.redIso.inv ≫ 𝒟₀.redIso.hom) ≫ (π.toHom ≫ (truncZeroSchemeIso D).hom) =
      π.toHom ≫ (truncZeroSchemeIso D).hom :=
    (congrArg (· ≫ (π.toHom ≫ (truncZeroSchemeIso D).hom)) 𝒟₀.redIso.inv_hom_id).trans
      (Category.id_comp _)
  exact h_iso.trans (hstep1.trans (hstep2.trans hstep3))

/-- Helper: induction principle on `Ω[S ⁄ B]` from `KaehlerDifferential.span_range_derivation`. -/
theorem forall_kaehler_eq_of_linear {B S : Type u} [CommRing B] [CommRing S] [Algebra B S]
    (P : Ω[S ⁄ B] → Prop) (hD : ∀ s : S, P (KaehlerDifferential.D B S s))
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (s : S) x, P x → P (s • x)) (ω : Ω[S ⁄ B]) : P ω := by
  have hmem : ω ∈ (⊤ : Submodule S Ω[S ⁄ B]) := Submodule.mem_top
  rw [← KaehlerDifferential.span_range_derivation] at hmem
  refine Submodule.span_induction ?_ h0 (fun _ _ _ _ => hadd _ _) (fun s _ _ => hsmul s _) hmem
  rintro _ ⟨s, rfl⟩
  exact hD s

/-- Helper: mutually inverse `KaehlerDifferential.map` along inverse ring equivalences `eSx`, `eBy`. -/
theorem kaehlerDifferential_map_comp_eq_self
    {By' By Sx' Sx : Type u} [CommRing By'] [CommRing By] [CommRing Sx'] [CommRing Sx]
    [Algebra By' Sx'] [Algebra By Sx] [Algebra By' By] [Algebra Sx' Sx]
    [Algebra By' Sx] [IsScalarTower By' By Sx] [IsScalarTower By' Sx' Sx]
    [Algebra By By'] [Algebra Sx Sx'] [Algebra By Sx']
    [IsScalarTower By By' Sx'] [IsScalarTower By Sx Sx']
    (h_inv : ∀ s : Sx', algebraMap Sx Sx' (algebraMap Sx' Sx s) = s)
    (ω : Ω[Sx' ⁄ By']) :
    KaehlerDifferential.map By By' Sx Sx' (KaehlerDifferential.map By' By Sx' Sx ω) = ω := by
  refine forall_kaehler_eq_of_linear
    (fun ω => KaehlerDifferential.map By By' Sx Sx' (KaehlerDifferential.map By' By Sx' Sx ω) = ω)
    (fun s => by rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]; exact congrArg _ (h_inv s))
    (by simp) (fun _ _ h1 h2 => by simp [h1, h2])
    (fun s ω' hω => by
      rw [(KaehlerDifferential.map By' By Sx' Sx).map_smul, ← algebraMap_smul Sx s,
        (KaehlerDifferential.map By By' Sx Sx').map_smul, hω,
        ← algebraMap_smul Sx' (algebraMap Sx' Sx s), h_inv s]) ω

/-- Helper: isomorphism `(ModuleCat.extendScalars fR).obj st_x' ≅ ModuleCat.of Rx Ω[Sx / By]`
induced by stalk ring equivalences `eSx : Sx' ≃+* Sx`, `eBy : By' ≃+* By`. -/
def trivialZeroStalkBaseChangeEquiv
    {Rx Rx' Sx Sx' By By' : Type u}
    [CommRing Rx] [CommRing Rx'] [CommRing Sx] [CommRing Sx'] [CommRing By] [CommRing By']
    (fR : Rx' →+* Rx) (eqRx : Rx ≃+* Sx) (eqRx' : Rx' ≃+* Sx')
    (eSx : Sx' ≃+* Sx) (_eBy : By' ≃+* By)
    (hring : ∀ r : Rx', eqRx (fR r) = eSx (eqRx' r))
    [algp : Algebra Sx' Sx] [algx : Algebra By Sx] [algx' : Algebra By' Sx']
    [algPx : Algebra By' By] [algPC : Algebra By' Sx]
    [IsScalarTower By' By Sx] [IsScalarTower By' Sx' Sx]
    [alg_inv_C : Algebra Sx Sx'] [alg_inv_B : Algebra By By'] [alg_inv_BC' : Algebra By Sx']
    [IsScalarTower By By' Sx'] [IsScalarTower By Sx Sx']
    (halgp : algebraMap Sx' Sx = eSx.toRingHom)
    (halg_inv_C : algebraMap Sx Sx' = eSx.symm.toRingHom)
    (st_x' : ModuleCat.{u} Rx')
    [mod_x' : Module Sx' st_x']
    (hmod_x' : ∀ (r : Rx') (m : st_x'), r • m = eqRx' r • m)
    (ex' : st_x' ≃ₗ[Sx'] Ω[Sx' ⁄ By'])
    [modRxK : Module Rx Ω[Sx ⁄ By]]
    (hmodRxK : ∀ (r : Rx) (ω : Ω[Sx ⁄ By]),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ modRxK.toSMul) r ω = eqRx r • ω) :
    (ModuleCat.extendScalars.{u, u, u} fR).obj st_x' ≅ ModuleCat.of Rx Ω[Sx ⁄ By] := by
  let adjExt := ModuleCat.extendRestrictScalarsAdj.{u, u, u} fR
  let M_rest := (ModuleCat.restrictScalars fR).obj (ModuleCat.of Rx Ω[Sx ⁄ By])
  let _instMod_rest : Module Rx' M_rest := M_rest.isModule
  let mSrcLin : st_x' →ₗ[Rx'] M_rest :=
    { toFun := fun m => KaehlerDifferential.map By' By Sx' Sx (ex' m)
      map_add' := fun _ _ => by rw [map_add, map_add]; rfl
      map_smul' := fun r m => by
        have hr_eq : ((fR r) • (KaehlerDifferential.map By' By Sx' Sx (ex' m) :
            ModuleCat.of Rx Ω[Sx ⁄ By])) =
            (eqRx (fR r)) • KaehlerDifferential.map By' By Sx' Sx (ex' m) :=
          hmodRxK (fR r) _
        change KaehlerDifferential.map By' By Sx' Sx (ex' (r • m)) =
          (fR r) • (KaehlerDifferential.map By' By Sx' Sx (ex' m) : ModuleCat.of Rx Ω[Sx ⁄ By])
        rw [hr_eq, hmod_x' r m, ex'.map_smul (eqRx' r) m,
          (KaehlerDifferential.map By' By Sx' Sx).map_smul (eqRx' r),
          ← algebraMap_smul Sx (eqRx' r), halgp]
        change eSx (eqRx' r) • _ = eqRx (fR r) • _
        rw [hring r] }
  let mSrc : st_x' ⟶ M_rest := ModuleCat.ofHom (Y := M_rest) mSrcLin
  let φ_alg : (ModuleCat.extendScalars.{u, u, u} fR).obj st_x' ⟶ ModuleCat.of Rx Ω[Sx ⁄ By] :=
    (adjExt.homEquiv _ _).symm mSrc
  have hφ_iso : IsIso φ_alg := by
    let u_st : st_x' →+ (ModuleCat.extendScalars.{u, u, u} fR).obj st_x' :=
      (adjExt.unit.app st_x').hom.toAddMonoidHom
    have hu_smul : ∀ (r : Rx') (m : st_x'), u_st (r • m) = (fR r) • u_st m := fun r m =>
      ((adjExt.unit.app st_x').hom).map_smul r m
    let bwd : Ω[Sx ⁄ By] →ₛₗ[eqRx.symm.toRingHom]
        (ModuleCat.extendScalars.{u, u, u} fR).obj st_x' :=
      { toFun := fun ω => u_st (ex'.symm (KaehlerDifferential.map By By' Sx Sx' ω))
        map_add' := fun _ _ => by rw [map_add, map_add, map_add]
        map_smul' := fun s ω => by
          change u_st (ex'.symm (KaehlerDifferential.map By By' Sx Sx' (s • ω))) =
            (eqRx.symm s) • u_st (ex'.symm (KaehlerDifferential.map By By' Sx Sx' ω))
          rw [(KaehlerDifferential.map By By' Sx Sx').map_smul s ω,
            ← algebraMap_smul Sx' s, halg_inv_C]
          change u_st (ex'.symm (eSx.symm s • _)) = _
          rw [← eqRx'.apply_symm_apply (eSx.symm s), ex'.symm.map_smul,
            ← hmod_x' (eqRx'.symm (eSx.symm s)) _, hu_smul]
          congr 1
          apply eqRx.injective
          rw [hring, eqRx'.apply_symm_apply, eSx.apply_symm_apply, eqRx.apply_symm_apply] }
    let invMap : ModuleCat.of Rx Ω[Sx ⁄ By] ⟶
        (ModuleCat.extendScalars.{u, u, u} fR).obj st_x' :=
      ModuleCat.ofHom (X := ModuleCat.of Rx Ω[Sx ⁄ By])
        (Y := (ModuleCat.extendScalars.{u, u, u} fR).obj st_x')
        { toFun := bwd
          map_add' := fun ω₁ ω₂ => bwd.map_add ω₁ ω₂
          map_smul' := fun r ω =>
            (congrArg bwd (hmodRxK r ω)).trans
              ((bwd.map_smulₛₗ (eqRx r) ω).trans (congrArg (· • bwd ω) (eqRx.symm_apply_apply r))) }
    refine ⟨invMap, ?_, ?_⟩
    · have hL := adjExt.homEquiv_unit st_x'
        ((ModuleCat.extendScalars.{u, u, u} fR).obj st_x') (φ_alg ≫ invMap)
      have hR : adjExt.homEquiv st_x' ((ModuleCat.extendScalars.{u, u, u} fR).obj st_x')
          (𝟙 ((ModuleCat.extendScalars.{u, u, u} fR).obj st_x')) = adjExt.unit.app st_x' :=
        (adjExt.homEquiv_unit st_x' _ (𝟙 _)).trans
          (by rw [CategoryTheory.Functor.map_id]; exact Category.comp_id _)
      have hmid : adjExt.unit.app st_x' ≫ (ModuleCat.restrictScalars fR).map (φ_alg ≫ invMap) =
          adjExt.unit.app st_x' := by
        refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
        have h1 : φ_alg.hom ((adjExt.unit.app st_x').hom m) = mSrc.hom m :=
          (congrArg (fun ψ => ψ.hom m) (adjExt.homEquiv_unit st_x' _ φ_alg)).symm.trans
            (congrArg (fun ψ => ψ.hom m) (Equiv.apply_symm_apply (adjExt.homEquiv _ _) mSrc))
        have hinv : ∀ ω : Ω[Sx' ⁄ By'],
            KaehlerDifferential.map By By' Sx Sx' (KaehlerDifferential.map By' By Sx' Sx ω) = ω :=
          kaehlerDifferential_map_comp_eq_self fun s => by
            rw [halgp, halg_inv_C]; exact eSx.symm_apply_apply s
        change invMap.hom (φ_alg.hom ((adjExt.unit.app st_x').hom m)) = u_st m
        exact (congrArg invMap.hom h1).trans
          ((congrArg (fun ω => u_st (ex'.symm ω)) (hinv (ex' m))).trans
            (congrArg u_st (ex'.symm_apply_apply m)))
      exact (adjExt.homEquiv _ _).injective (hL.trans (hmid.trans hR.symm))
    · refine ModuleCat.hom_ext (LinearMap.ext fun ω => ?_)
      have h1 : φ_alg.hom (u_st (ex'.symm (KaehlerDifferential.map By By' Sx Sx' ω))) =
          mSrc.hom (ex'.symm (KaehlerDifferential.map By By' Sx Sx' ω)) :=
        (congrArg (fun ψ => ψ.hom (ex'.symm (KaehlerDifferential.map By By' Sx Sx' ω)))
          (adjExt.homEquiv_unit st_x' _ φ_alg)).symm.trans
          (congrArg (fun ψ => ψ.hom (ex'.symm (KaehlerDifferential.map By By' Sx Sx' ω)))
            (Equiv.apply_symm_apply (adjExt.homEquiv _ _) mSrc))
      change φ_alg.hom (u_st (ex'.symm (KaehlerDifferential.map By By' Sx Sx' ω))) = ω
      exact h1.trans
        ((congrArg (KaehlerDifferential.map By' By Sx' Sx) (ex'.apply_symm_apply _)).trans
          (kaehlerDifferential_map_comp_eq_self (By' := By) (By := By') (Sx' := Sx) (Sx := Sx')
            (fun s => by rw [halg_inv_C, halgp]; exact eSx.apply_symm_apply s) ω))
  exact Deformation.asIso' hφ_iso

theorem trivialZeroStalkBaseChangeEquiv_hom_unit
    {Rx Rx' Sx Sx' By By' : Type u}
    [CommRing Rx] [CommRing Rx'] [CommRing Sx] [CommRing Sx'] [CommRing By] [CommRing By']
    (fR : Rx' →+* Rx) (eqRx : Rx ≃+* Sx) (eqRx' : Rx' ≃+* Sx')
    (eSx : Sx' ≃+* Sx) (eBy : By' ≃+* By)
    (hring : ∀ r : Rx', eqRx (fR r) = eSx (eqRx' r))
    [algp : Algebra Sx' Sx] [algx : Algebra By Sx] [algx' : Algebra By' Sx']
    [algPx : Algebra By' By] [algPC : Algebra By' Sx]
    [IsScalarTower By' By Sx] [IsScalarTower By' Sx' Sx]
    [alg_inv_C : Algebra Sx Sx'] [alg_inv_B : Algebra By By'] [alg_inv_BC' : Algebra By Sx']
    [IsScalarTower By By' Sx'] [IsScalarTower By Sx Sx']
    (halgp : algebraMap Sx' Sx = eSx.toRingHom)
    (halg_inv_C : algebraMap Sx Sx' = eSx.symm.toRingHom)
    (st_x' : ModuleCat.{u} Rx')
    [mod_x' : Module Sx' st_x']
    (hmod_x' : ∀ (r : Rx') (m : st_x'), r • m = eqRx' r • m)
    (ex' : st_x' ≃ₗ[Sx'] Ω[Sx' ⁄ By'])
    [modRxK : Module Rx Ω[Sx ⁄ By]]
    (hmodRxK : ∀ (r : Rx) (ω : Ω[Sx ⁄ By]),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ modRxK.toSMul) r ω = eqRx r • ω)
    (m : st_x') :
    (@trivialZeroStalkBaseChangeEquiv Rx Rx' Sx Sx' By By' _ _ _ _ _ _ fR eqRx eqRx' eSx eBy hring
        algp algx algx' algPx algPC _ _ alg_inv_C alg_inv_B alg_inv_BC' _ _ halgp halg_inv_C
        st_x' mod_x' hmod_x' ex' modRxK hmodRxK).hom.hom
        (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} fR).unit.app st_x').hom m) =
      KaehlerDifferential.map By' By Sx' Sx (ex' m) := by
  dsimp only [trivialZeroStalkBaseChangeEquiv, Deformation.asIso']
  let adjExt := ModuleCat.extendRestrictScalarsAdj.{u, u, u} fR
  exact congrArg (fun ψ => ψ.hom m)
    ((adjExt.homEquiv st_x' (ModuleCat.of Rx Ω[Sx ⁄ By])).right_inv _)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of relative differentials along scheme isomorphisms `iC`, `iD` in a commuting square is
an isomorphism. -/
theorem isIso_differentialMap_of_isIso
    {C₁ C₂ D₁ D₂ : Scheme.{u}} (f₁ : C₁ ⟶ D₁) (f₂ : C₂ ⟶ D₂)
    (iC : C₁ ⟶ C₂) (iD : D₁ ⟶ D₂) [IsIso iC] [IsIso iD] (hcomm : iC ≫ f₂ = f₁ ≫ iD) :
    IsIso (Stacks.Sheaves.RingedSpaceDifferentials.differentialMap
      iC.toLRSHom.toShHom f₂.toLRSHom.toShHom f₁.toLRSHom.toShHom iD.toLRSHom.toShHom
      (congrArg LocallyRingedSpace.Hom.toShHom (congrArg Scheme.Hom.toLRSHom hcomm))) := by
  let iC_sh := iC.toLRSHom.toShHom
  let φ := Stacks.Sheaves.RingedSpaceDifferentials.differentialMap
    iC_sh f₂.toLRSHom.toShHom f₁.toLRSHom.toShHom iD.toLRSHom.toShHom
    (congrArg LocallyRingedSpace.Hom.toShHom (congrArg Scheme.Hom.toLRSHom hcomm))
  let O := C₁.ringCatSheaf
  refine ExtensionByZeroModules.isIso_of_stalk_isIso O φ fun x => ?_
  let x' := iC_sh.hom.base x
  let Rx := TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing C₁.toSheafedSpace).obj x
  let Rx' := TopCat.Presheaf.stalk (C := RingCat.{u}) (structureSheafRing C₂.toSheafedSpace).obj x'
  let _instCommRx : CommRing Rx := Stacks.RingedSpace.structureStalkCommRing C₁.toSheafedSpace x
  let _instCommRx' : CommRing Rx' := Stacks.RingedSpace.structureStalkCommRing C₂.toSheafedSpace x'
  suffices hiso_st : IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) by
    have hbij : Function.Bijective ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) :=
      (ConcreteCategory.isIso_iff_bijective
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ)).mp hiso_st
    exact (ConcreteCategory.isIso_iff_bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((ExtensionByZeroModules.toAb O).map φ))).mpr hbij
  let isoPB := (Stacks.RingedSpace.stalkModulePullbackFunctorIso iC_sh x).app
    (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f₂.toLRSHom.toShHom)
  suffices hcomp : IsIso (isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) from
    isIso_of_comp_left' isoPB.isIso_inv hcomp
  let Sx := C₁.presheaf.stalk x
  let Sx' := C₂.presheaf.stalk x'
  let By := D₁.presheaf.stalk (f₁.base x)
  let By' := D₂.presheaf.stalk (f₂.base x')
  let eqRx : Rx ≃+* Sx := Deformation.ringStalkRingEquiv C₁ x
  let eqRx' : Rx' ≃+* Sx' := Deformation.ringStalkRingEquiv C₂ x'
  have hring : ∀ r : Rx', eqRx ((Stacks.RingedSpace.stalkRingMap iC_sh x).hom r) =
      (iC.stalkMap x).hom (eqRx' r) := fun r => by
    obtain ⟨U, hxU, s0, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      (structureSheafRing C₂.toSheafedSpace).obj r
    let s : Γ(C₂, U) := s0
    have h1 := Stacks.RingedSpace.stalkRingMap_germ iC_sh x U hxU s
    have h2 : (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing C₁.toRingedSpace).obj
        (iC ⁻¹ᵁ U) x hxU).hom ((iC.app U).hom s) =
        (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing C₁.toSheafedSpace).obj
          ((RingedSpaceModuleAdjunction.opensMap iC_sh).obj U) x hxU).hom
          ((RingedSpaceModuleAdjunction.structureSheafHom iC_sh).hom.app (op U) s) := rfl
    have h3 : (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing C₂.toRingedSpace).obj
        U x' hxU).hom s =
        (TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing C₂.toSheafedSpace).obj
          U x' hxU).hom s := rfl
    change Deformation.ringStalkRingEquiv C₁ x ((Stacks.RingedSpace.stalkRingMap iC_sh x).hom
        ((TopCat.Presheaf.germ (C := RingCat.{u}) (structureSheafRing C₂.toSheafedSpace).obj
          U (iC_sh.hom.base x) hxU).hom s)) = _
    rw [h1, ← h2]
    change Deformation.ringStalkRingEquiv C₁ x _ =
      (iC.stalkMap x).hom (Deformation.ringStalkRingEquiv C₂ x' _)
    rw [Deformation.ringStalkRingEquiv_germ C₁ x (iC ⁻¹ᵁ U) hxU ((iC.app U).hom s),
      ← h3, Deformation.ringStalkRingEquiv_germ C₂ x' U hxU s]
    exact (Scheme.Hom.germ_stalkMap_apply iC U x hxU s).symm
  let _instMod_x := Deformation.stalkObjSchemeModule C₁ x
    (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f₁.toLRSHom.toShHom)
  let _instMod_x' := Deformation.stalkObjSchemeModule C₂ x'
    (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f₂.toLRSHom.toShHom)
  let ex := Deformation.moduleOfDifferentials_stalkLinearEquiv_kaehler f₁ x
  let ex' := Deformation.moduleOfDifferentials_stalkLinearEquiv_kaehler f₂ x'
  let st_x := (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj
    (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f₁.toLRSHom.toShHom)
  let st_x' := (AlgebraicGeometry.SheafOfModules.stalkFunctor _ x').obj
    (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f₂.toLRSHom.toShHom)
  let _instMod_st_x : Module Rx st_x := st_x.isModule
  let _instMod_RxK : Module Rx (@KaehlerDifferential By Sx _ _
      (Deformation.schemeStalkAlgebra f₁ x)) := Module.compHom _ eqRx.toRingHom
  let eTgt : ModuleCat.of Rx st_x ≅
      ModuleCat.of Rx (@KaehlerDifferential By Sx _ _ (Deformation.schemeStalkAlgebra f₁ x)) :=
    LinearEquiv.toModuleIso (X₁ := st_x)
      (X₂ := @KaehlerDifferential By Sx _ _ (Deformation.schemeStalkAlgebra f₁ x))
      { toAddEquiv := ex.toAddEquiv
        map_smul' := fun r m =>
          (congrArg ex (congrArg (· • m) (eqRx.symm_apply_apply r).symm)).trans
            (ex.map_smul (eqRx r) m) }
  let _algp : Algebra Sx' Sx := (iC.stalkMap x).hom.toAlgebra
  let _algx : Algebra By Sx := Deformation.schemeStalkAlgebra f₁ x
  let _algx' : Algebra By' Sx' := Deformation.schemeStalkAlgebra f₂ x'
  let hb_eq : f₂.base x' = iD.base (f₁.base x) :=
    congrArg (fun f : C₁ ⟶ D₂ => f.base x) hcomm
  let _algPx : Algebra By' By :=
    (CommRingCat.Hom.hom ((D₂.presheaf.stalkCongr (.of_eq hb_eq)).hom ≫
      iD.stalkMap (f₁.base x))).toAlgebra
  let _algPC : Algebra By' Sx := (_algp.algebraMap.comp _algx'.algebraMap).toAlgebra
  let _t1 : IsScalarTower By' By Sx := IsScalarTower.of_algebraMap_eq fun d => by
    have hc := Scheme.Hom.stalkMap_congr_hom (iC ≫ f₂) (f₁ ≫ iD) hcomm x
    rw [Scheme.Hom.stalkMap_comp iC f₂ x, Scheme.Hom.stalkMap_comp f₁ iD x] at hc
    change (iC.stalkMap x).hom ((f₂.stalkMap x').hom d) =
      (f₁.stalkMap x).hom (((D₂.presheaf.stalkCongr (.of_eq hb_eq)).hom ≫
        iD.stalkMap (f₁.base x)).hom d)
    exact congrArg (fun k : CommRingCat.of _ ⟶ _ => k.hom d) hc
  let _t2 : IsScalarTower By' Sx' Sx := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _instIso_C : IsIso (iC.stalkMap x) :=
    (AlgebraicGeometry.isIso_iff_isIso_stalkMap iC).mp inferInstance |>.2 x
  let _instIso_D : IsIso (iD.stalkMap (f₁.base x)) :=
    (AlgebraicGeometry.isIso_iff_isIso_stalkMap iD).mp inferInstance |>.2 (f₁.base x)
  let _instIso_congr : IsIso ((D₂.presheaf.stalkCongr (.of_eq hb_eq)).hom ≫
      iD.stalkMap (f₁.base x)) := isIso_comp' (inferInstanceAs (IsIso _)) _instIso_D
  let eSx : Sx' ≃+* Sx := (Deformation.asIso' _instIso_C).commRingCatIsoToRingEquiv
  let eBy : By' ≃+* By := (Deformation.asIso' _instIso_congr).commRingCatIsoToRingEquiv
  let _alg_inv_C : Algebra Sx Sx' := eSx.symm.toRingHom.toAlgebra
  let _alg_inv_B : Algebra By By' := eBy.symm.toRingHom.toAlgebra
  let _alg_inv_BC' : Algebra By Sx' := (_alg_inv_C.algebraMap.comp _algx.algebraMap).toAlgebra
  let _t1_inv : IsScalarTower By By' Sx' := IsScalarTower.of_algebraMap_eq fun d => by
    apply eSx.injective
    change eSx (eSx.symm ((algebraMap By Sx) d)) = eSx ((algebraMap By' Sx') (eBy.symm d))
    exact (eSx.apply_symm_apply ((algebraMap By Sx) d)).trans
      ((congrArg (algebraMap By Sx) (eBy.apply_symm_apply d).symm).trans
        ((@IsScalarTower.algebraMap_apply By' By Sx _ _ _ _ _ _ _t1 (eBy.symm d)).symm.trans
          (@IsScalarTower.algebraMap_apply By' Sx' Sx _ _ _ _ _ _ _t2 (eBy.symm d))))
  let _t2_inv : IsScalarTower By Sx Sx' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let adjExt := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (Stacks.RingedSpace.stalkRingMap iC_sh x).hom
  let hmod_x' : ∀ (r : Rx') (m : st_x'),
      r • m = @HSMul.hSMul Sx' _ _ (@instHSMul _ _ _instMod_x'.toSMul) (eqRx' r) m := fun r m =>
    congrArg (· • m) (eqRx'.symm_apply_apply r).symm
  let eΦ : (Stacks.RingedSpace.stalkBaseChange iC_sh x).obj st_x' ≅
      ModuleCat.of Rx (@KaehlerDifferential By Sx _ _ _algx) :=
    @trivialZeroStalkBaseChangeEquiv Rx Rx' Sx Sx' By By' _ _ _ _ _ _
      (Stacks.RingedSpace.stalkRingMap iC_sh x).hom eqRx eqRx' eSx eBy hring
      _algp _algx _algx' _algPx _algPC _t1 _t2 _alg_inv_C _alg_inv_B _alg_inv_BC'
      _t1_inv _t2_inv rfl rfl _ _instMod_x' hmod_x' ex' _instMod_RxK fun _ _ => rfl
  let tgtK := ModuleCat.of Rx (@KaehlerDifferential By Sx _ _ _algx)
  have htri : (isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) ≫
      eTgt.hom = eΦ.hom := by
    have hL := adjExt.homEquiv_unit st_x' tgtK
      ((isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) ≫ eTgt.hom)
    have hR := adjExt.homEquiv_unit st_x' tgtK eΦ.hom
    have hmid : adjExt.unit.app st_x' ≫
        (ModuleCat.restrictScalars (Stacks.RingedSpace.stalkRingMap iC_sh x).hom).map
          ((isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) ≫ eTgt.hom) =
        adjExt.unit.app st_x' ≫
        (ModuleCat.restrictScalars (Stacks.RingedSpace.stalkRingMap iC_sh x).hom).map eΦ.hom := by
      refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
      have hD : ∀ ω : @KaehlerDifferential By' Sx' _ _ _algx',
          ((isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) ≫
            eTgt.hom).hom ((adjExt.unit.app st_x').hom (ex'.symm ω)) =
          eΦ.hom.hom ((adjExt.unit.app st_x').hom (ex'.symm ω)) :=
        @forall_kaehler_eq_of_linear By' Sx' _ _ _algx'
          (fun ω => ((isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) ≫
              eTgt.hom).hom ((adjExt.unit.app st_x').hom (ex'.symm ω)) =
            eΦ.hom.hom ((adjExt.unit.app st_x').hom (ex'.symm ω)))
          (fun r => by
            obtain ⟨U, hxU, a, ha⟩ := TopCat.Presheaf.exists_germ_eq C₂.presheaf r
            subst ha
            have hex_germ : ex'.symm (KaehlerDifferential.D By' Sx'
                ((C₂.presheaf.germ U x' hxU).hom a)) =
                (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
                  (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
                    f₂.toLRSHom.toShHom).val.presheaf U x' hxU).hom
                  ((Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation
                    f₂.toLRSHom.toShHom).d a) :=
              ex'.symm_apply_eq.mpr
                (Deformation.moduleOfDifferentials_stalkLinearEquiv_kaehler_germ f₂ x' U hxU a).symm
            let da := (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation
              f₂.toLRSHom.toShHom).d a
            let gda := (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
              (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
                f₂.toLRSHom.toShHom).val.presheaf U x' hxU).hom da
            have hunit_app := stalkModulePullbackFunctorIso_inv_app_unit iC_sh x
              (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f₂.toLRSHom.toShHom)
              U hxU da
            have hRHS : eΦ.hom.hom ((adjExt.unit.app st_x').hom (ex'.symm (KaehlerDifferential.D By' Sx'
                ((C₂.presheaf.germ U x' hxU).hom a)))) =
                KaehlerDifferential.D By Sx ((iC.stalkMap x).hom ((C₂.presheaf.germ U x' hxU).hom a)) :=
              (@trivialZeroStalkBaseChangeEquiv_hom_unit Rx Rx' Sx Sx' By By' _ _ _ _ _ _
                (Stacks.RingedSpace.stalkRingMap iC_sh x).hom eqRx eqRx' eSx eBy hring
                _algp _algx _algx' _algPx _algPC _t1 _t2 _alg_inv_C _alg_inv_B _alg_inv_BC'
                _t1_inv _t2_inv rfl rfl st_x' _instMod_x' hmod_x' ex' _instMod_RxK
                (fun _ _ => rfl) _).trans
                ((congrArg (KaehlerDifferential.map By' By Sx' Sx)
                  (ex'.apply_symm_apply _)).trans (KaehlerDifferential.map_D _ _ _ _ _))
            have hLHS1 : ex (((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ).hom
                (isoPB.inv.hom ((adjExt.unit.app st_x').hom gda))) =
                ex ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
                  (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
                    f₁.toLRSHom.toShHom).val.presheaf (iC ⁻¹ᵁ U) x hxU).hom
                  ((φ.val.app (op (iC ⁻¹ᵁ U))).hom
                    (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC_sh).unit.app
                      (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
                        f₂.toLRSHom.toShHom)).val.app (op U) da))) :=
              (congrArg (fun z => ex (((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ).hom z))
                hunit_app).trans
                (congrArg ex (AlgebraicGeometry.SheafOfModules.stalkMap_germ O x φ (iC ⁻¹ᵁ U) hxU _))
            have hdiff := Stacks.Sheaves.RingedSpaceDifferentials.differentialMap_isDifferentialMap
              iC_sh f₂.toLRSHom.toShHom f₁.toLRSHom.toShHom iD.toLRSHom.toShHom
              (congrArg LocallyRingedSpace.Hom.toShHom (congrArg Scheme.Hom.toLRSHom hcomm)) U a
            have hLHS2 : ex ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
                (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
                  f₁.toLRSHom.toShHom).val.presheaf (iC ⁻¹ᵁ U) x hxU).hom
                ((φ.val.app (op (iC ⁻¹ᵁ U))).hom
                  (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC_sh).unit.app
                    (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
                      f₂.toLRSHom.toShHom)).val.app (op U) da))) =
                KaehlerDifferential.D By Sx ((iC.stalkMap x).hom ((C₂.presheaf.germ U x' hxU).hom a)) :=
              (congrArg (fun z => ex ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
                  (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
                    f₁.toLRSHom.toShHom).val.presheaf (iC ⁻¹ᵁ U) x hxU).hom z)) hdiff).trans
                ((Deformation.moduleOfDifferentials_stalkLinearEquiv_kaehler_germ
                    f₁ x (iC ⁻¹ᵁ U) hxU ((iC.app U).hom a)).trans
                  (congrArg (KaehlerDifferential.D By Sx)
                    (Scheme.Hom.germ_stalkMap_apply iC U x hxU a).symm))
            exact (congrArg (fun z => ((isoPB.inv ≫
                (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) ≫ eTgt.hom).hom
                ((adjExt.unit.app st_x').hom z)) hex_germ).trans
              ((hLHS1.trans hLHS2).trans hRHS.symm))
          (by simp only [map_zero])
          (fun _ _ h1 h2 => by simp only [map_add] at h1 h2 ⊢; rw [h1, h2])
          (fun s ω hω => by
            have hs : ex'.symm (s • ω) = (eqRx'.symm s) • ex'.symm ω :=
              (ex'.symm.map_smul s ω).trans
                ((congrArg (· • ex'.symm ω) (eqRx'.apply_symm_apply s).symm).trans
                  (hmod_x' (eqRx'.symm s) (ex'.symm ω)).symm)
            let u_st : st_x' →+ (ModuleCat.extendScalars.{u, u, u}
                (Stacks.RingedSpace.stalkRingMap iC_sh x).hom).obj st_x' :=
              (adjExt.unit.app st_x').hom.toAddMonoidHom
            have hu1 : u_st ((eqRx'.symm s) • ex'.symm ω) =
                ((Stacks.RingedSpace.stalkRingMap iC_sh x).hom (eqRx'.symm s)) • u_st (ex'.symm ω) :=
              ((adjExt.unit.app st_x').hom).map_smul (eqRx'.symm s) (ex'.symm ω)
            change ((isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) ≫
                eTgt.hom).hom (u_st (ex'.symm (s • ω))) = eΦ.hom.hom (u_st (ex'.symm (s • ω)))
            rw [hs, hu1, LinearMap.map_smul, LinearMap.map_smul]
            exact congrArg _ hω)
      have hm := hD (ex' m)
      rw [ex'.symm_apply_apply] at hm
      exact hm
    exact (adjExt.homEquiv st_x' tgtK).injective (hL.trans (hmid.trans hR.symm))
  have hiso_tri : IsIso ((isoPB.inv ≫
      (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) ≫ eTgt.hom) := by
    rw [htri]; exact eΦ.isIso_hom
  have hre : (isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) =
      ((isoPB.inv ≫ (AlgebraicGeometry.SheafOfModules.stalkFunctor O x).map φ) ≫ eTgt.hom) ≫
        eTgt.inv :=
    (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) eTgt.hom_inv_id.symm).trans (Category.assoc _ _ _).symm)
  rw [hre]
  exact isIso_comp' hiso_tri eTgt.isIso_inv

set_option backward.isDefEq.respectTransparency false in
/-- Cotangent pullback isomorphism `(modulePullback (trivialZeroSchemeIso π).hom).obj Ω_{𝒟₀} ≅ Ω_{C/D}`. -/
def trivialZeroPullbackCotangentIso :
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    let iC := (trivialZeroSchemeIso π).hom.toLRSHom.toShHom
    (RingedSpaceModuleAdjunction.modulePullback iC).obj
        (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
          𝒟₀.cover.toHom.toLRSHom.toShHom) ≅
      curveCoverCotangentSheaf π := by
  intro 𝒟₀ _
  exact Deformation.asIso' (isIso_differentialMap_of_isIso π.toHom 𝒟₀.cover.toHom
    (trivialZeroSchemeIso π).hom (truncZeroSchemeIso D).hom (trivialZeroSchemeIso_hom_cover π))

set_option backward.isDefEq.respectTransparency false in
/-- Abstract `Ext¹` equivalence along mutually inverse exact equivalences of abelian categories. -/
def extEquivOfPullbackEquiv
    {𝒜 ℬ : Type*} [Category.{u} 𝒜] [Category.{u} ℬ]
    [Abelian 𝒜] [Abelian ℬ] [HasExt.{u} 𝒜] [HasExt.{u} ℬ]
    (pb : 𝒜 ⥤ ℬ) (pbInv : ℬ ⥤ 𝒜)
    [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    [pbInv.Additive] [PreservesFiniteLimits pbInv] [PreservesFiniteColimits pbInv]
    (η₁ : pb ⋙ pbInv ≅ 𝟭 𝒜) (η₂ : pbInv ⋙ pb ≅ 𝟭 ℬ)
    {Ω₀ G₀ : 𝒜} {Ω₁ G₁ : ℬ}
    (eΩ : pb.obj Ω₀ ≅ Ω₁) (eG : pb.obj G₀ ≅ G₁) :
    Abelian.Ext.{u} Ω₁ G₁ 1 ≃+ Abelian.Ext.{u} Ω₀ G₀ 1 := by
  have _hcomp1_add : (pb ⋙ pbInv).Additive := inferInstance
  have _hcomp1_lim : PreservesFiniteLimits (pb ⋙ pbInv) :=
    Limits.comp_preservesFiniteLimits pb pbInv
  have _hcomp1_colim : PreservesFiniteColimits (pb ⋙ pbInv) :=
    Limits.comp_preservesFiniteColimits pb pbInv
  have _hcomp2_add : (pbInv ⋙ pb).Additive := inferInstance
  have _hcomp2_lim : PreservesFiniteLimits (pbInv ⋙ pb) :=
    Limits.comp_preservesFiniteLimits pbInv pb
  have _hcomp2_colim : PreservesFiniteColimits (pbInv ⋙ pb) :=
    Limits.comp_preservesFiniteColimits pbInv pb
  let map_fwd : Abelian.Ext.{u} Ω₀ G₀ 1 →+ Abelian.Ext.{u} Ω₁ G₁ 1 :=
    AddMonoidHom.mk'
      (fun α => ((Abelian.Ext.mk₀ eΩ.inv).comp (Abelian.Ext.mapExactFunctor pb α) (zero_add 1)).comp
        (Abelian.Ext.mk₀ eG.hom) (add_zero 1))
      fun α₁ α₂ => by rw [Abelian.Ext.mapExactFunctor_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp]
  let eΩ' : pbInv.obj Ω₁ ≅ Ω₀ := pbInv.mapIso eΩ.symm ≪≫ η₁.app Ω₀
  let eG' : pbInv.obj G₁ ≅ G₀ := pbInv.mapIso eG.symm ≪≫ η₁.app G₀
  let map_bwd : Abelian.Ext.{u} Ω₁ G₁ 1 →+ Abelian.Ext.{u} Ω₀ G₀ 1 :=
    AddMonoidHom.mk'
      (fun β => ((Abelian.Ext.mk₀ eΩ'.inv).comp (Abelian.Ext.mapExactFunctor pbInv β) (zero_add 1)).comp
        (Abelian.Ext.mk₀ eG'.hom) (add_zero 1))
      fun β₁ β₂ => by rw [Abelian.Ext.mapExactFunctor_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp]
  have h1 : ∀ α : Abelian.Ext.{u} Ω₀ G₀ 1, map_bwd (map_fwd α) = α := fun α => by
    have hnat1 := Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp α η₁.hom
    dsimp only [map_bwd, map_fwd]
    rw [AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply]
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
      Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
      ← Abelian.Ext.comp_mapExactFunctor α pb pbInv,
      Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
      Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero,
      ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Abelian.Ext.mk₀_comp_mk₀]
    have hL : eΩ'.inv ≫ pbInv.map eΩ.inv = (η₁.app Ω₀).inv := by
      dsimp only [eΩ', Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv]
      rw [Category.assoc, ← pbInv.map_comp, eΩ.hom_inv_id, pbInv.map_id, Category.comp_id]
    have hR : pbInv.map eG.hom ≫ eG'.hom = η₁.hom.app G₀ := by
      dsimp only [eG', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
      rw [← Category.assoc, ← pbInv.map_comp, eG.hom_inv_id, pbInv.map_id, Category.id_comp]; rfl
    rw [hL, hR, hnat1,
      ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Abelian.Ext.mk₀_comp_mk₀, show (η₁.app Ω₀).inv ≫ η₁.hom.app Ω₀ = 𝟙 _ from η₁.inv_hom_id_app Ω₀]
    exact (Abelian.Ext.mk₀_id_comp (Abelian.Ext.mapExactFunctor (𝟭 𝒜) α)).trans
      (Abelian.Ext.id_mapExactFunctor α)
  let eΩ₂ : pb.obj Ω₀ ≅ Ω₁ := (pb.mapIso eΩ').symm ≪≫ η₂.app Ω₁
  let eG₂ : pb.obj G₀ ≅ G₁ := (pb.mapIso eG').symm ≪≫ η₂.app G₁
  let map_fwd₂ : Abelian.Ext.{u} Ω₀ G₀ 1 →+ Abelian.Ext.{u} Ω₁ G₁ 1 :=
    AddMonoidHom.mk'
      (fun α => ((Abelian.Ext.mk₀ eΩ₂.inv).comp (Abelian.Ext.mapExactFunctor pb α) (zero_add 1)).comp
        (Abelian.Ext.mk₀ eG₂.hom) (add_zero 1))
      fun α₁ α₂ => by rw [Abelian.Ext.mapExactFunctor_add, Abelian.Ext.comp_add, Abelian.Ext.add_comp]
  have h2 : ∀ β : Abelian.Ext.{u} Ω₁ G₁ 1, map_fwd₂ (map_bwd β) = β := fun β => by
    have hnat2 := Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp β η₂.hom
    dsimp only [map_fwd₂, map_bwd]
    rw [AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply]
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
      Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
      ← Abelian.Ext.comp_mapExactFunctor β pbInv pb,
      Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
      Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero,
      ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Abelian.Ext.mk₀_comp_mk₀]
    have hL : eΩ₂.inv ≫ pb.map eΩ'.inv = (η₂.app Ω₁).inv := by
      dsimp only [eΩ₂, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom]
      rw [Category.assoc, ← pb.map_comp, eΩ'.hom_inv_id, pb.map_id, Category.comp_id]
    have hR : pb.map eG'.hom ≫ eG₂.hom = η₂.hom.app G₁ := by
      dsimp only [eG₂, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
      rw [← Category.assoc, ← pb.map_comp, eG'.hom_inv_id, pb.map_id, Category.id_comp]; rfl
    rw [hL, hR, hnat2,
      ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
      Abelian.Ext.mk₀_comp_mk₀, show (η₂.app Ω₁).inv ≫ η₂.hom.app Ω₁ = 𝟙 _ from η₂.inv_hom_id_app Ω₁]
    exact (Abelian.Ext.mk₀_id_comp (Abelian.Ext.mapExactFunctor (𝟭 ℬ) β)).trans
      (Abelian.Ext.id_mapExactFunctor β)
  exact AddEquiv.ofBijective map_bwd ⟨fun x y hxy => by
    have heq_fwd := congrArg map_fwd₂ hxy
    rwa [h2, h2] at heq_fwd,
    fun y => ⟨map_fwd y, h1 y⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Canonical isomorphism `L_{𝒟₀.C_A / 𝒟₀.D_A} ≅ Ω_{𝒟₀.C_A / 𝒟₀.D_A}[0]` normalized so that
`H⁰` agrees with `Stacks.Sheaves.RingedSpaceCotangent.cotangentComplex_homologyZeroIso`. -/
def canonicalCotangentComplexIso :
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    Stacks.Sheaves.RingedSpaceCotangent.cotangentComplexDerived.{u, u + 1}
        𝒟₀.cover.toHom.toLRSHom.toShHom ≅
      (DerivedCategory.singleFunctor
        (SheafOfModules.{u} (structureSheafRing 𝒟₀.C_A.toScheme.toSheafedSpace)) 0).obj
        (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
          𝒟₀.cover.toHom.toLRSHom.toShHom) :=
  let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
  let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
    (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
  let h := 𝒟₀.cover.toHom.toLRSHom.toShHom
  let Ω₀ := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h
  let e₀ := (Deformation.curveCover_cotangentComplexDerived_iso_single π E₀.aug 𝒟₀).some
  let u₀ : Ω₀ ≅ Ω₀ :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app Ω₀).symm ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso e₀.symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
      Stacks.Sheaves.RingedSpaceCotangent.cotangentComplex_homologyZeroIso h
  e₀ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso u₀

set_option backward.isDefEq.respectTransparency false in
/-- Helper: `extOneToCotangentExt` with explicit exactness instances on `pb` and `pbInv`. -/
def extOneToCotangentExt_of
    [(RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).hom.toLRSHom.toShHom).Additive]
    [PreservesFiniteLimits (RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).hom.toLRSHom.toShHom)]
    [PreservesFiniteColimits (RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).hom.toLRSHom.toShHom)]
    [(RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).inv.toLRSHom.toShHom).Additive]
    [PreservesFiniteLimits (RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).inv.toLRSHom.toShHom)]
    [PreservesFiniteColimits (RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).inv.toLRSHom.toShHom)] :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 ≃+
      Stacks.Sheaves.RingedSpaceCotangent.cotangentExt
        𝒟₀.cover.toHom.toLRSHom.toShHom (Deformation.pulledIdeal E₀ 𝒟₀) 1 := by
  intro E₀ 𝒟₀
  let iC := (trivialZeroSchemeIso π).hom.toLRSHom.toShHom
  let jC := (trivialZeroSchemeIso π).inv.toLRSHom.toShHom
  have hij : iC ≫ jC = 𝟙 _ := congrArg (fun φ : C.toScheme ⟶ C.toScheme => φ.toLRSHom.toShHom)
    (Iso.hom_inv_id (trivialZeroSchemeIso π))
  have hji : jC ≫ iC = 𝟙 _ := congrArg (fun φ : 𝒟₀.C_A.toScheme ⟶ 𝒟₀.C_A.toScheme => φ.toLRSHom.toShHom)
    (Iso.inv_hom_id (trivialZeroSchemeIso π))
  let pb := RingedSpaceModuleAdjunction.modulePullback iC
  let pbInv := RingedSpaceModuleAdjunction.modulePullback jC
  have _hpb_add : pb.Additive := inferInstanceAs ((RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).hom.toLRSHom.toShHom).Additive)
  have _hpb_lim : PreservesFiniteLimits pb := inferInstanceAs (PreservesFiniteLimits (RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).hom.toLRSHom.toShHom))
  have _hpb_colim : PreservesFiniteColimits pb := inferInstanceAs (PreservesFiniteColimits (RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).hom.toLRSHom.toShHom))
  have _hpbInv_add : pbInv.Additive := inferInstanceAs ((RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).inv.toLRSHom.toShHom).Additive)
  have _hpbInv_lim : PreservesFiniteLimits pbInv := inferInstanceAs (PreservesFiniteLimits (RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).inv.toLRSHom.toShHom))
  have _hpbInv_colim : PreservesFiniteColimits pbInv := inferInstanceAs (PreservesFiniteColimits (RingedSpaceModuleAdjunction.modulePullback (trivialZeroSchemeIso π).inv.toLRSHom.toShHom))
  let η₁ : pb ⋙ pbInv ≅ 𝟭 _ := (RingedSpaceModuleAdjunction.modulePullbackComp jC iC).symm ≪≫
    eqToIso (congrArg RingedSpaceModuleAdjunction.modulePullback hji) ≪≫ RingedSpaceModuleAdjunction.modulePullbackId _
  let η₂ : pbInv ⋙ pb ≅ 𝟭 _ := (RingedSpaceModuleAdjunction.modulePullbackComp iC jC).symm ≪≫
    eqToIso (congrArg RingedSpaceModuleAdjunction.modulePullback hij) ≪≫ RingedSpaceModuleAdjunction.modulePullbackId _
  let Ω₀ := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials 𝒟₀.cover.toHom.toLRSHom.toShHom
  let G₀ : SheafOfModules (structureSheafRing 𝒟₀.C_A.toScheme.toSheafedSpace) := Deformation.pulledIdeal E₀ 𝒟₀
  let eΩ : pb.obj Ω₀ ≅ curveCoverCotangentSheaf π := trivialZeroPullbackCotangentIso π
  let eG : pb.obj G₀ ≅ SheafOfModules.unit C.toScheme.ringCatSheaf :=
    pb.mapIso (pulledIdeal_trivialZero_iso_unit π) ≪≫ RingedSpaceModuleAdjunction.modulePullbackUnitIso iC
  let e_ext := extEquivOfPullbackEquiv pb pbInv η₁ η₂ eΩ eG
  let e_L := canonicalCotangentComplexIso π
  let e_shift : Abelian.Ext.{u} Ω₀ G₀ 1 ≃+
      Stacks.Sheaves.RingedSpaceCotangent.cotangentExt 𝒟₀.cover.toHom.toLRSHom.toShHom G₀ 1 :=
    (Abelian.Ext.homAddEquiv (X := Ω₀) (Y := G₀)).trans
      { toFun := fun f => e_L.hom ≫ f
        invFun := fun g => e_L.inv ≫ g
        left_inv := fun f => by dsimp only; rw [← Category.assoc, e_L.inv_hom_id, Category.id_comp]
        right_inv := fun g => by dsimp only; rw [← Category.assoc, e_L.hom_inv_id, Category.id_comp]
        map_add' := fun a b => by rw [Preadditive.comp_add] }
  exact e_ext.trans e_shift

/-- Canonical additive equivalence connecting `Abelian.Ext¹(Ω_{C/D}, 𝒪_C)` with the deformation
torsor group `cotangentExt 𝒟₀.cover (pulledIdeal E₀ 𝒟₀) 1`. -/
def extOneToCotangentExt :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1 ≃+
      Stacks.Sheaves.RingedSpaceCotangent.cotangentExt
        𝒟₀.cover.toHom.toLRSHom.toShHom (Deformation.pulledIdeal E₀ 𝒟₀) 1 :=
  let iC := (trivialZeroSchemeIso π).hom.toLRSHom.toShHom
  let jC := (trivialZeroSchemeIso π).inv.toLRSHom.toShHom
  let _hflat_i : Flat (trivialZeroSchemeIso π).hom := inferInstance
  let _hflat_j : Flat (trivialZeroSchemeIso π).inv := inferInstance
  let _instFlat_i : AlgebraicGeometry.IsFlat iC := fun x => Flat.stalkMap (trivialZeroSchemeIso π).hom x
  let _instFlat_j : AlgebraicGeometry.IsFlat jC := fun x => Flat.stalkMap (trivialZeroSchemeIso π).inv x
  @extOneToCotangentExt_of k _ _ C D π
    (RingedSpaceModuleAdjunction.modulePullback_additive _)
    (RingedSpaceModuleAdjunction.preservesFiniteLimits_modulePullback_of_isFlat iC _instFlat_i)
    (@PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _ _ _ _ _
      (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction iC).leftAdjoint_preservesColimits)
    (RingedSpaceModuleAdjunction.modulePullback_additive _)
    (RingedSpaceModuleAdjunction.preservesFiniteLimits_modulePullback_of_isFlat jC _instFlat_j)
    (@PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _ _ _ _ _
      (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction jC).leftAdjoint_preservesColimits)

/-- The `Prop 2.2` torsor class in `LiftOfDeformation.Classes` attached to an element
`ξ : Ext¹(Ω_{C/D}, 𝒪_C)`, acting on `zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))`. -/
def firstOrderLiftClassOfExtClass (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
    (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    Deformation.LiftOfDeformation.Classes π E₀ 𝒟₀ :=
  let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
  let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
    (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
  let L₀ := Deformation.zeroLiftOfFirstOrder (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1))
  let _instTorsor := Deformation.prop_2_2_torsor E₀ 𝒟₀ ⟨L₀⟩
  (extOneToCotangentExt π ξ) +ᵥ (⟦L₀⟧ : Deformation.LiftOfDeformation.Classes π E₀ 𝒟₀)

/-- A representative `LiftOfDeformation` for `firstOrderLiftClassOfExtClass π ξ`. -/
def firstOrderLiftOfExtClass (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
    (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    Deformation.LiftOfDeformation π E₀ 𝒟₀ :=
  Quotient.out (firstOrderLiftClassOfExtClass π ξ)

/-- The first-order deformation `DeformationOver π (TruncPoly.aug 1)` realizing
`ξ : Ext¹(Ω_{C/D}, 𝒪_C)` via Proposition 2.2. -/
def firstOrderDeformationOfExtClass (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
    (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    Deformation.DeformationOver π (Deformation.TruncPoly.aug 1) :=
  (firstOrderLiftOfExtClass π ξ).𝒟'

theorem firstOrderLiftClassOfExtClass_zero :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    let _instTorsor := Deformation.prop_2_2_torsor E₀ 𝒟₀
      ⟨Deformation.zeroLiftOfFirstOrder (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1))⟩
    firstOrderLiftClassOfExtClass π 0 =
      (⟦Deformation.zeroLiftOfFirstOrder (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1))⟧ :
        Deformation.LiftOfDeformation.Classes π E₀ 𝒟₀) := by
  intro E₀ 𝒟₀ _instTorsor; dsimp only [firstOrderLiftClassOfExtClass]; rw [map_zero, zero_vadd]

theorem firstOrderLiftClassOfExtClass_vsub (ξ₁ ξ₂ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
    (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    let _instTorsor := Deformation.prop_2_2_torsor E₀ 𝒟₀
      ⟨Deformation.zeroLiftOfFirstOrder (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1))⟩
    (firstOrderLiftClassOfExtClass π ξ₁) -ᵥ (firstOrderLiftClassOfExtClass π ξ₂) =
      extOneToCotangentExt π (ξ₁ - ξ₂) := by
  intro E₀ 𝒟₀ _instTorsor; dsimp only [firstOrderLiftClassOfExtClass]; rw [vadd_vsub_vadd_cancel_right, map_sub]

theorem vadd_vsub_of {G P : Type*} [AddGroup G] [AddTorsor G P] (g : G) (p : P) : (g +ᵥ p) -ᵥ p = g := vadd_vsub g p

theorem firstOrderLiftOfExtClass_differenceClass (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
    (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    let E₀ := Deformation.TruncPoly.smallExtension (k := k) 0
    let 𝒟₀ := (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1)).baseChange
      (Deformation.TruncPoly.proj (Nat.zero_le 1)) (Deformation.TruncPoly.comp_aug (Nat.zero_le 1))
    let L₀ := Deformation.zeroLiftOfFirstOrder (Deformation.DeformationOver.trivial π (Deformation.TruncPoly.aug 1))
    Stacks.Sheaves.RingedSpaceCotangent.naiveExtCotangentAddEquiv
        𝒟₀.cover.toHom.toLRSHom.toShHom (Deformation.pulledIdeal E₀ 𝒟₀) le_rfl
        (AlgebraicGeometry.RingedSpaceThickening.differenceClass
          (firstOrderLiftOfExtClass π ξ).toSolution L₀.toSolution) =
      extOneToCotangentExt π ξ := by
  intro E₀ 𝒟₀ L₀
  let _instTorsor := Deformation.prop_2_2_torsor E₀ 𝒟₀ ⟨L₀⟩
  have hv1 : (⟦(firstOrderLiftOfExtClass π ξ)⟧ : Deformation.LiftOfDeformation.Classes π E₀ 𝒟₀) -ᵥ
      ⟦L₀⟧ = extOneToCotangentExt π ξ := by
    change ⟦Quotient.out (firstOrderLiftClassOfExtClass π ξ)⟧ -ᵥ ⟦L₀⟧ = _
    rw [Quotient.out_eq]; dsimp only [firstOrderLiftClassOfExtClass]
    exact @vadd_vsub_of _ _ _ _instTorsor (extOneToCotangentExt π ξ) ⟦L₀⟧
  have hv2 := AlgebraicGeometry.RingedSpaceThickening.solutionClassesCotangentAddTorsor_vsub
    ⟨L₀.toSolution⟩ (firstOrderLiftOfExtClass π ξ).toSolution L₀.toSolution
  exact hv2.symm.trans hv1

end FirstOrderBridge

end SimplyBranched
