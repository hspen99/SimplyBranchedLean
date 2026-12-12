/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgLift
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DualBasisRetract
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHom
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorDualEndomorphism
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPresentations
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafWorldBridge
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Units
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Module
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.Invertible
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Local
public import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Basic
public import StacksFrontier.AlgebraicGeometry.StalkFiniteType.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import StacksFrontier.RingTheory.Module.LocallyFree.SheafBridge
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace

/-!
# Twists and duality on sheaves of modules over `constCurve D A`

This module defines functorial twists `twistAt D hproj A m` and biproducts `biproductMod`,
packages `Stacks.SheafOfModules.dualSheaf` as `dualMod` on `X.Modules` with left exactness
(`dualMod_leftExact`), finite local freeness (`isFiniteLocallyFreeOfRank_dualMod`), pullback
compatibility (`pullbackDualIso`), and double-dual reflexivity (`toDoubleDualIso`), plus
stalkwise splitting and pullback compatibility for kernels of epimorphisms onto finite locally free
modules.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section TwistsAndBiproducts

variable {k : Type u} [Field k] (D : SmoothCurve k)

/-- The twist `𝒪(m)` pulled back to `constCurve D A` along `constCurveToCurve D A`. -/
def twistAt (hproj : Stacks.HProjective.IsHProjective D.str) (A : Type u)
    [CommRing A] [Algebra k A] (m : ℤ) : (constCurve D A).toScheme.Modules :=
  (Scheme.Modules.pullback (constCurveToCurve D A)).obj (twistBase D hproj m)

/-- Functoriality of `twistAt` under `CompatibleFormalSystem.constCurveProj D φ`. -/
def twistAtPullbackIso (hproj : Stacks.HProjective.IsHProjective D.str) {A' A : Type u}
    [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) (m : ℤ) :
    (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).obj
        (twistAt D hproj A' m) ≅
      twistAt D hproj A m :=
  (Scheme.Modules.pullbackComp (CompatibleFormalSystem.constCurveProj D φ)
      (constCurveToCurve D A')).app (twistBase D hproj m) ≪≫
    (Scheme.Modules.pullbackCongr (constCurveProj_comp_toCurve D φ)).app (twistBase D hproj m)

/-- `twistAt` pulls back to `twistBase` along `truncAugImm D n`. -/
def twistAtTruncAugIso (hproj : Stacks.HProjective.IsHProjective D.str) (n : ℕ) (m : ℤ) :
    (Scheme.Modules.pullback (truncAugImm D n)).obj (twistAt D hproj (TruncPoly k n) m) ≅
      twistBase D hproj m :=
  (Scheme.Modules.pullbackComp (truncAugImm D n) (constCurveToCurve D (TruncPoly k n))).app
      (twistBase D hproj m) ≪≫
    (Scheme.Modules.pullbackCongr (by
      rw [truncAugImm, Category.assoc, constCurveProj_comp_toCurve,
        curveIsoConstCurveBase_hom_toCurve])).app (twistBase D hproj m) ≪≫
    (Scheme.Modules.pullbackId D.toScheme).app (twistBase D hproj m)

/-- `twistAt` pulls back to `twistBase` along `powerSeriesAugImm`. -/
def twistAtPowerSeriesAugIso (hproj : Stacks.HProjective.IsHProjective D.str) (m : ℤ) :
    (Scheme.Modules.pullback ((curveIsoConstCurveBase D).hom ≫
        CompatibleFormalSystem.constCurveProj D (powerSeriesAug k))).obj
        (twistAt D hproj (PowerSeries k) m) ≅
      twistBase D hproj m :=
  (Scheme.Modules.pullbackComp _ (constCurveToCurve D (PowerSeries k))).app
      (twistBase D hproj m) ≪≫
    (Scheme.Modules.pullbackCongr (by
      rw [Category.assoc, constCurveProj_comp_toCurve, curveIsoConstCurveBase_hom_toCurve])).app
      (twistBase D hproj m) ≪≫
    (Scheme.Modules.pullbackId D.toScheme).app (twistBase D hproj m)

/-- Tensoring two twists on `constCurve D A` adds their degrees. -/
def twistAtTensorIso (hproj : Stacks.HProjective.IsHProjective D.str) (A : Type u)
    [CommRing A] [Algebra k A] (a b : ℤ) :
    schemeTensor (twistAt D hproj A a) (twistAt D hproj A b) ≅ twistAt D hproj A (a + b) :=
  (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso (constCurveToCurve D A)
      (twistBase D hproj a) (twistBase D hproj b)).symm ≪≫
    (Scheme.Modules.pullback (constCurveToCurve D A)).mapIso (twistBaseTensorIso D hproj a b)

/-- `twistBase D hproj 0 ≅ unit`. -/
def twistBaseZeroIso (hproj : Stacks.HProjective.IsHProjective D.str) :
    twistBase D hproj 0 ≅ SheafOfModules.unit D.toScheme.ringCatSheaf :=
  (Scheme.Modules.pullback (projEmbed D hproj)).mapIso
      ((@asIso _ _ _ _ (unitToTwistZero (R := k) (projEmbedDimSucc D hproj + 1))
        (isIso_unitToTwistZero (projEmbedDimSucc D hproj + 1))).symm) ≪≫
    Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso (projEmbed D hproj)

/-- `twistAt D hproj A 0 ≅ unit`. -/
def twistAtZeroIso (hproj : Stacks.HProjective.IsHProjective D.str) (A : Type u)
    [CommRing A] [Algebra k A] :
    twistAt D hproj A 0 ≅ SheafOfModules.unit (constCurve D A).toScheme.ringCatSheaf :=
  (Scheme.Modules.pullback (constCurveToCurve D A)).mapIso (twistBaseZeroIso D hproj) ≪≫
    RingedSpaceModuleAdjunction.modulePullbackObjUnitIso (constCurveToCurve D A).toLRSHom.toShHom

/-- `twistAt D hproj A m` is an invertible `𝒪`-module. -/
theorem isInvertibleModule_twistAt (hproj : Stacks.HProjective.IsHProjective D.str) (A : Type u)
    [CommRing A] [Algebra k A] (m : ℤ) :
    Stacks.Ample.IsInvertibleModule (constCurve D A).toScheme (twistAt D hproj A m) :=
  have _ : Stacks.Ample.IsInvertibleModule D.toScheme (twistBase D hproj m) :=
    isInvertibleModule_twistBase D hproj m
  Stacks.InvertiblePullback.isInvertibleModule_pullback (constCurveToCurve D A) (twistBase D hproj m)

/-- `twistAt D hproj A m` is finite locally free of rank `1`. -/
theorem isFiniteLocallyFreeOfRank_twistAt (hproj : Stacks.HProjective.IsHProjective D.str) (A : Type u)
    [CommRing A] [Algebra k A] (m : ℤ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (twistAt D hproj A m) 1 :=
  have _ : Stacks.Ample.IsInvertibleModule (constCurve D A).toScheme (twistAt D hproj A m) :=
    isInvertibleModule_twistAt D hproj A m
  Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule
    (constCurve D A).toScheme (twistAt D hproj A m)

/-- `twistAt D hproj A m` is coherent whenever `constCurve D A` is locally Noetherian. -/
theorem isCoherent_twistAt (hproj : Stacks.HProjective.IsHProjective D.str) (A : Type u)
    [CommRing A] [Algebra k A] [IsLocallyNoetherian (constCurve D A).toScheme] (m : ℤ) :
    (twistAt D hproj A m).IsCoherent :=
  have _ : Stacks.Ample.IsInvertibleModule (constCurve D A).toScheme (twistAt D hproj A m) :=
    isInvertibleModule_twistAt D hproj A m
  isCoherent_of_isInvertible (X := (constCurve D A).toScheme) (twistAt D hproj A m)

/-- Uniform finite biproduct `M^{⊕ r}` of a sheaf of modules `M` on `X`. -/
abbrev biproductMod {X : Scheme.{u}} (r : ℕ) (M : X.Modules) : X.Modules :=
  Limits.biproduct fun _ : Fin r => M

/-- `Scheme.Modules.pullback f` is additive. -/
theorem pullback_additive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).Additive :=
  Stacks.RingedSpace.pullbackFunctor_additive f.toLRSHom.toShHom

/-- Pullback commutes with `biproductMod`. -/
def pullbackBiprodIso {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ) (M : Y.Modules) :
    (Scheme.Modules.pullback f).obj (biproductMod r M) ≅
      biproductMod r ((Scheme.Modules.pullback f).obj M) :=
  have _ : (Scheme.Modules.pullback f).Additive := pullback_additive f
  (Scheme.Modules.pullback f).mapBiproduct (fun _ : Fin r => M)

/-- Restriction commutes with `biproductMod`. -/
def restrictBiprodIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (r : ℕ) (M : Y.Modules) :
    (Scheme.Modules.restrictFunctor f).obj (biproductMod r M) ≅
      biproductMod r ((Scheme.Modules.restrictFunctor f).obj M) :=
  ((Scheme.Modules.restrictFunctorIsoPullback f).app (biproductMod r M)) ≪≫
    pullbackBiprodIso f r M ≪≫
    biproduct.mapIso (fun _ => (Scheme.Modules.restrictFunctorIsoPullback f).symm.app M)

/-- `biproductMod r (SheafOfModules.unit X.ringCatSheaf)` is isomorphic to `free (ULift (Fin r))`. -/
def biproductUnitIsoFree {X : Scheme.{u}} (r : ℕ) :
    biproductMod r (SheafOfModules.unit X.ringCatSheaf : X.Modules) ≅
      SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin r)) :=
  let unitX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let f : Fin r → X.Modules := fun _ => unitX
  let c := SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) (ULift.{u} (Fin r))
  let hom : biproductMod r unitX ⟶ (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin r)) : X.Modules) :=
    biproduct.desc (C := X.Modules) (f := f) fun i : Fin r => (SheafOfModules.ιFree (R := X.ringCatSheaf) (ULift.up i) : unitX ⟶ _)
  let inv : (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin r)) : X.Modules) ⟶ biproductMod r unitX :=
    Cofan.IsColimit.desc c fun j : ULift.{u} (Fin r) => (biproduct.ι (C := X.Modules) f j.down : SheafOfModules.unit X.ringCatSheaf ⟶ biproductMod r unitX)
  { hom := hom, inv := inv
    hom_inv_id := by
      apply biproduct.hom_ext' (C := X.Modules) (f := f); intro i
      exact Eq.trans (Category.assoc _ _ _).symm
        (Eq.trans (congrArg (· ≫ inv) (biproduct.ι_desc (C := X.Modules) _ i)) ((Cofan.IsColimit.fac c _ (ULift.up i)).trans (Category.comp_id _).symm))
    inv_hom_id := by
      apply Cofan.IsColimit.hom_ext c; intro j
      exact Eq.trans (Category.assoc _ _ _).symm
        (Eq.trans (congrArg (· ≫ hom) (Cofan.IsColimit.fac c _ j)) ((biproduct.ι_desc (C := X.Modules) _ j.down).trans (Category.comp_id _).symm)) }

def punitEquivFinOneLocal : PUnit.{u + 1} ≃ Fin 1 where
  toFun _ := ⟨0, Nat.zero_lt_one⟩; invFun _ := PUnit.unit
  left_inv _ := rfl; right_inv x := by fin_cases x; rfl

/-- If `M` is finite locally free of rank `1`, then `biproductMod r M` is finite locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_biproduct_rank_one {X : Scheme.{u}} (r : ℕ) (M : X.Modules)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 1) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (biproductMod r M) r := by
  have hM' := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M 1).mpr hM; rw [← Scheme.Modules.isFiniteLocallyFreeOfRank_iff]
  intro x; obtain ⟨U, hxU, ⟨eU⟩⟩ := hM' x; let unitU : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  have eUnit : (Scheme.Modules.restrictFunctor U.ι).obj M ≅ unitU :=
    eU ≪≫ (SheafOfModules.freeFunctor (R := U.toScheme.ringCatSheaf)).mapIso
      (Equiv.ulift.trans punitEquivFinOneLocal.symm).toIso ≪≫ Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} => unitU)
  exact ⟨U, hxU, ⟨restrictBiprodIso U.ι r M ≪≫ biproduct.mapIso (C := U.toScheme.Modules)
    (f := fun _ : Fin r => (Scheme.Modules.restrictFunctor U.ι).obj M) (g := fun _ : Fin r => unitU) (fun _ => eUnit) ≪≫
    biproductUnitIsoFree r⟩⟩

/-- `schemeTensor` on `X.Modules` is preserved by `restrictFunctor U.ι`. -/
def restrictSchemeTensorIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M L : Y.Modules) :
    (Scheme.Modules.restrictFunctor f).obj (schemeTensor M L) ≅
      schemeTensor ((Scheme.Modules.restrictFunctor f).obj M) ((Scheme.Modules.restrictFunctor f).obj L) :=
  (Scheme.Modules.restrictFunctorIsoPullback f).app (schemeTensor M L) ≪≫
    Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f M L ≪≫
    schemeTensorMapIso ((Scheme.Modules.restrictFunctorIsoPullback f).symm.app M) ((Scheme.Modules.restrictFunctorIsoPullback f).symm.app L)

/-- Pointwise finite local freeness of rank `d` is inherited by `schemeTensor M L` when `L` is
finite locally free of rank `1`. -/
theorem isFiniteLocallyFreeOfRank_schemeTensor_rank_one {X : Scheme.{u}} (M L : X.Modules) (d : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M d)
    (hL : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (schemeTensor M L) d := by
  have hM' : Scheme.Modules.IsFiniteLocallyFreeOfRank M d :=
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M d).mpr hM
  have hL' : Scheme.Modules.IsFiniteLocallyFreeOfRank L 1 :=
    (Scheme.Modules.isFiniteLocallyFreeOfRank_iff L 1).mpr hL
  rw [← Scheme.Modules.isFiniteLocallyFreeOfRank_iff]
  intro x
  obtain ⟨U, hxU, ⟨eM⟩⟩ := hM' x
  obtain ⟨V, hxV, ⟨eL⟩⟩ := hL' x
  let W := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  let rU : W.toScheme ⟶ U.toScheme := X.homOfLE inf_le_left
  let rV : W.toScheme ⟶ V.toScheme := X.homOfLE inf_le_right
  have heM_W : (Scheme.Modules.restrictFunctor W.ι).obj M ≅
      SheafOfModules.free.{u} (ULift.{u} (Fin d)) :=
    (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι inf_le_left).symm).app M ≪≫
      (Scheme.Modules.restrictFunctorComp rU U.ι).app M ≪≫
      (Scheme.Modules.restrictFunctor rU).mapIso eM ≪≫
      Stacks.Modules.restrictFreeIso rU (ULift.{u} (Fin d))
  have heL_W : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
      SheafOfModules.free.{u} (ULift.{u} (Fin 1)) :=
    (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι inf_le_right).symm).app L ≪≫
      (Scheme.Modules.restrictFunctorComp rV V.ι).app L ≪≫
      (Scheme.Modules.restrictFunctor rV).mapIso eL ≪≫
      Stacks.Modules.restrictFreeIso rV (ULift.{u} (Fin 1))
  have heL_unit : (Scheme.Modules.restrictFunctor W.ι).obj L ≅
      (SheafOfModules.unit W.toScheme.ringCatSheaf : W.toScheme.Modules) :=
    heL_W ≪≫
      (SheafOfModules.freeFunctor (R := W.toScheme.ringCatSheaf)).mapIso
        (Equiv.ulift.trans punitEquivFinOneLocal.symm).toIso ≪≫
      Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} =>
        (SheafOfModules.unit W.toScheme.ringCatSheaf : W.toScheme.Modules))
  let eRightUnitor : schemeTensor (SheafOfModules.free.{u} (R := W.toScheme.ringCatSheaf)
      (ULift.{u} (Fin d))) (SheafOfModules.unit W.toScheme.ringCatSheaf) ≅
      SheafOfModules.free.{u} (R := W.toScheme.ringCatSheaf) (ULift.{u} (Fin d)) := by
    let _ : MonoidalCategory (SheafOfModules.{u}
        (CategoryTheory.Sheaf.toRingCat.{u, u, u}
          (Opens.grothendieckTopology ↥W.toScheme) W.toScheme.sheaf)) :=
      Stacks.TensorSheafWorld.monoidalCategory.{u, u, u}
        (J := Opens.grothendieckTopology ↥W.toScheme) W.toScheme.sheaf
    exact @CategoryTheory.MonoidalCategory.rightUnitor
      (SheafOfModules.{u} (CategoryTheory.Sheaf.toRingCat.{u, u, u}
        (Opens.grothendieckTopology ↥W.toScheme) W.toScheme.sheaf))
      inferInstance _ _
  exact ⟨W, hxW, ⟨restrictSchemeTensorIso W.ι M L ≪≫
    schemeTensorMapIso heM_W heL_unit ≪≫ eRightUnitor⟩⟩

end TwistsAndBiproducts

section Duality

/-- Construct a morphism `M ⟶ N` in `ModuleCat R` directly from `M.isModule` and `N.isModule`,
avoiding typeclass search across `TensorSheafification.structureSheaf` vs `X.ringCatSheaf`. -/
abbrev modHomMk {R : RingCat.{u}} {M N : ModuleCat.{u} R}
    (toFun : M → N)
    (map_add : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul : ∀ (r : R) (x : M), toFun (r • x) = r • toFun x) : M ⟶ N :=
  ConcreteCategory.ofHom (C := ModuleCat.{u} R) (X := M) (Y := N)
    (@LinearMap.mk R R _ _ (RingHom.id R) M N M.isAddCommGroup.toAddCommMonoid
      N.isAddCommGroup.toAddCommMonoid M.isModule N.isModule ⟨toFun, map_add⟩ map_smul)

/-- Bridge `X.ringCatSheaf.property` to `TensorSheafification.structureRingPresheaf`. -/
lemma structureRingPresheaf_isSheaf (X : Scheme.{u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥X)
      (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf
        X.toRingedSpace.presheaf) :=
  X.ringCatSheaf.property

/-- The dual sheaf `F^∨ = SheafHom(F, 𝒪_X)` on a scheme `X`, ascribed in `X.Modules`. -/
abbrev dualMod {X : Scheme.{u}} (F : X.Modules) : X.Modules :=
  Stacks.SheafOfModules.dualSheaf X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X) F

/-- The structure ring sheaf used for `dualMod` and tensor adjunction on `X`. -/
abbrev dualStructureSheaf (X : Scheme.{u}) :=
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
    X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X)

/-- Ring of sections of `dualStructureSheaf X` on `U`. -/
abbrev dualRing (X : Scheme.{u}) (U : X.Opens) :=
  (dualStructureSheaf X).obj.obj (op U)

/-- The unit sheaf of rings in `SheafOfModules (dualStructureSheaf X)`. -/
abbrev dualUnitObj (X : Scheme.{u}) : SheafOfModules.{u} (dualStructureSheaf X) :=
  SheafOfModules.unit (dualStructureSheaf X)

/-- Transport a section of `dualUnitObj X` to `Γ(X, V)` for `HMul`/`CommRing` operations. -/
def unitValToΓ {X : Scheme.{u}} {V : X.Opens}
    (x : (dualUnitObj X).val.obj (op V)) : Γ(X, V) := x

/-- Scalar action on sections of `dualMod F`. -/
lemma dualMod_smul_app {X : Scheme.{u}} {F : X.Modules} (U : X.Opens)
    (r : X.ringCatSheaf.obj.obj (op U))
    (α : (dualMod F).val.obj (op U)) (W : (Over U)ᵒᵖ) (x : F.val.obj (op W.unop.left)) :
    @unitValToΓ X W.unop.left (((r • α : (dualMod F).val.obj (op U)).app W).hom x) =
      (@id Γ(X, W.unop.left) ((X.toRingedSpace.presheaf.map W.unop.hom.op).hom r)) *
        @unitValToΓ X W.unop.left ((α.app W).hom x) := by
  let rD : dualRing X U := r
  exact Stacks.SheafOfModules.dualApp_smul_left
    (𝒪 := X.toRingedSpace.presheaf) (h𝒪 := structureRingPresheaf_isSheaf X) rD α W x

/-- Restriction map on sections of `dualMod F`. -/
lemma dualMod_map_app {X : Scheme.{u}} {F : X.Modules} {U V : (X.Opens)ᵒᵖ} (i : U ⟶ V)
    (α : (dualMod F).val.obj U) (W : (Over V.unop)ᵒᵖ) (x : F.val.obj (op W.unop.left)) :
    (((dualMod F).val.map i α).app W).hom x =
      (α.app (op ((Over.map i.unop).obj W.unop))).hom x :=
  Stacks.SheafOfModules.internalHom_map_app_apply X.toRingedSpace.presheaf F.val
    (dualUnitObj X).val i α W x

/-- Precomposition in the first argument on `dualMod`. -/
def dualMapMod {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G) : dualMod G ⟶ dualMod F :=
  ⟨PresheafOfModules.Hom.mk (fun U =>
    modHomMk
      (fun α =>
        (_root_.restrFun X.toRingedSpace.presheaf U.unop).map
          (f.val : (F.val : PresheafOfModules.{u} (_root_.Oforget X.toRingedSpace.presheaf)) ⟶
            G.val) ≫ α)
      (fun _ _ => PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      (fun _ _ => PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
    (fun {U _V} i => ModuleCat.hom_ext (LinearMap.ext fun α =>
      PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (dualMod_map_app i α W ((f.val.app (op W.unop.left)).hom x)).trans
          (dualMod_map_app i ((_root_.restrFun X.toRingedSpace.presheaf U.unop).map
            (f.val : (F.val : PresheafOfModules.{u} (_root_.Oforget X.toRingedSpace.presheaf)) ⟶
              G.val) ≫ α) W x).symm)))⟩

@[simp]
theorem dualMapMod_id {X : Scheme.{u}} (F : X.Modules) : dualMapMod (𝟙 F) = 𝟙 (dualMod F) :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ =>
      PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

@[simp]
theorem dualMapMod_comp {X : Scheme.{u}} {F G H : X.Modules} (f : F ⟶ G) (g : G ⟶ H) :
    dualMapMod (f ≫ g) = dualMapMod g ≫ dualMapMod f :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ =>
      PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

@[simp]
theorem dualMapMod_add {X : Scheme.{u}} {F G : X.Modules} (f g : F ⟶ G) :
    dualMapMod (f + g) = dualMapMod f + dualMapMod g :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun α =>
      PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x =>
        map_add (α.app W).hom ((f.val.app (op W.unop.left)).hom x)
          ((g.val.app (op W.unop.left)).hom x)))

@[simp]
theorem dualMapMod_zero {X : Scheme.{u}} {F G : X.Modules} :
    dualMapMod (0 : F ⟶ G) = 0 :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun α =>
      PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x => by
        change (α.app W).hom (0 : G.val.obj (op W.unop.left)) = 0
        exact map_zero (α.app W).hom))

/-- Functorial isomorphism on `dualMod`. -/
def dualIsoMod {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G) : dualMod F ≅ dualMod G where
  hom := dualMapMod e.inv
  inv := dualMapMod e.hom
  hom_inv_id := by rw [← dualMapMod_comp, e.hom_inv_id, dualMapMod_id]
  inv_hom_id := by rw [← dualMapMod_comp, e.inv_hom_id, dualMapMod_id]

/-- Packaging `dualMod F` into `_root_.SheafHom` for `SheafHomLeftExact`. -/
def dualSheafHom {X : Scheme.{u}} (F : X.Modules) :
    _root_.SheafHom X.toRingedSpace.sheaf F
      (SheafOfModules.unit (_root_.structureSheaf X.toRingedSpace.sheaf)) where
  obj := dualMod F
  sectionsEquiv := fun _ =>
    { toFun := fun α => ⟨α⟩
      invFun := fun φ => φ.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  restrict_natural := fun {_ _} hVU s {_} hWV x =>
    (dualMod_map_app (homOfLE hVU).op s (op (Over.mk (homOfLE hWV))) x).symm
  smul_natural U r s {_} hWU x :=
    Stacks.SheafOfModules.internalHom_smul_app_apply X.toRingedSpace.presheaf F.val
      (dualUnitObj X).val U r s (op (Over.mk (homOfLE hWU))) x

theorem dualSheafHom_isPrecomp {X : Scheme.{u}} {F₁ F : X.Modules} (f : F₁ ⟶ F) :
    _root_.SheafHom.IsPrecomp X.toRingedSpace.sheaf f (dualSheafHom F) (dualSheafHom F₁)
      (dualMapMod f) :=
  fun _ _ =>
    SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- **Left exactness of `dualMod`**: an exact sequence `F₂ ⟶ F₁ ⟶ F ⟶ 0` yields an exact
sequence `0 ⟶ dualMod F ⟶ dualMod F₁ ⟶ dualMod F₂`. -/
theorem dualMod_leftExact {X : Scheme.{u}} {F₂ F₁ F : X.Modules} (α : F₂ ⟶ F₁) (β : F₁ ⟶ F)
    (hE : (ComposableArrows.mk₂ α β).Exact) [Epi β] :
    (ComposableArrows.mk₃ (0 : (0 : X.Modules) ⟶ dualMod F)
      (dualMapMod β) (dualMapMod α)).Exact := by
  have hIC : (ComposableArrows.mk₃ α β (0 : F ⟶ 0)).IsComplex :=
    ComposableArrows.IsComplex.mk fun i hi => by
      match i with
      | 0 => exact hE.toIsComplex.zero 0 (by simp)
      | 1 => simp [ComposableArrows.map', ComposableArrows.mk₃, ComposableArrows.mk₂,
          ComposableArrows.mk₁, ComposableArrows.Precomp.map]
      | _ + 2 => omega
  have hin : (ComposableArrows.mk₃ α β (0 : F ⟶ 0)).Exact :=
    ComposableArrows.Exact.mk hIC fun i hi => by
      match i with
      | 0 => exact hE.exact 0 (by simp)
      | 1 => exact (ShortComplex.exact_iff_epi ((ComposableArrows.mk₃ α β (0 : F ⟶ 0)).sc hIC 1 hi)
          (by simp [ComposableArrows.map', ComposableArrows.mk₃, ComposableArrows.mk₂,
            ComposableArrows.mk₁, ComposableArrows.Precomp.map])).mpr ‹Epi β›
      | _ + 2 => omega
  exact _root_.sheafHom_leftExact_fst X.toRingedSpace.sheaf F₂ F₁ F
    (SheafOfModules.unit (_root_.structureSheaf X.toRingedSpace.sheaf))
    α β hin (dualSheafHom F) (dualSheafHom F₁) (dualSheafHom F₂)
    (dualMapMod β) (dualMapMod α) (dualSheafHom_isPrecomp β) (dualSheafHom_isPrecomp α)

/-- `dualMod` turns finite biproducts into finite biproducts. -/
def dualBiproductIso {X : Scheme.{u}} (r : ℕ) (M : X.Modules) :
    dualMod (biproductMod r M) ≅ biproductMod r (dualMod M) where
  hom := biproduct.lift fun i => dualMapMod (biproduct.ι (fun _ : Fin r => M) i)
  inv := biproduct.desc fun i => dualMapMod (biproduct.π (fun _ : Fin r => M) i)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    have hsum : (∑ i : Fin r, dualMapMod (biproduct.ι (fun _ : Fin r => M) i) ≫
        dualMapMod (biproduct.π (fun _ : Fin r => M) i)) =
        dualMapMod (∑ i : Fin r, biproduct.π (fun _ : Fin r => M) i ≫
          biproduct.ι (fun _ : Fin r => M) i) := by
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp [dualMapMod_zero]
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, dualMapMod_add, dualMapMod_comp, ih]
    rw [hsum, biproduct.total, dualMapMod_id]
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, Category.id_comp]
    rw [biproduct.ι_desc_assoc, biproduct.lift_π, ← dualMapMod_comp, biproduct.ι_π,
      biproduct.ι_π]
    by_cases h : j = i
    · subst h
      simp [dualMapMod_id]
    · simp [h, Ne.symm h, dualMapMod_zero]

/-- `dualMod (unit) ≅ unit` on any scheme `X`. -/
def dualUnitIso {X : Scheme.{u}} :
    dualMod (SheafOfModules.unit X.ringCatSheaf : X.Modules) ≅
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) := by
  let U_to : dualMod (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    ⟨PresheafOfModules.Hom.mk (fun U => modHomMk
        (fun α => @unitValToΓ X U.unop ((α.app (op (Over.mk (𝟙 U.unop)))).hom
          ((1 : Γ(X, U.unop)) : (SheafOfModules.unit X.ringCatSheaf).val.obj (op U.unop))))
        (fun _ _ => rfl)
        (fun r α =>
          let oneU : (SheafOfModules.unit X.ringCatSheaf).val.obj (op U.unop) := (1 : Γ(X, U.unop))
          (dualMod_smul_app U.unop r α (op (Over.mk (𝟙 U.unop))) oneU).trans
            (congrArg (· * @unitValToΓ X U.unop ((α.app (op (Over.mk (𝟙 U.unop)))).hom oneU))
              (ConcreteCategory.congr_hom (X.toRingedSpace.presheaf.map_id (op U.unop)) r))))
      (fun {U V} i => ModuleCat.hom_ext (LinearMap.ext fun α => by
        let oneV : (SheafOfModules.unit X.ringCatSheaf).val.obj (op V.unop) := (1 : Γ(X, V.unop))
        let oneU : (SheafOfModules.unit X.ringCatSheaf).val.obj (op U.unop) := (1 : Γ(X, U.unop))
        have hmap := congrArg (@unitValToΓ X V.unop) (dualMod_map_app i α (op (Over.mk (𝟙 V.unop))) oneV)
        have hnat := congrArg (@unitValToΓ X V.unop) (ConcreteCategory.congr_hom
          (α.naturality (Over.homMk i.unop : Over.mk i.unop ⟶ Over.mk (𝟙 U.unop)).op) oneU)
        have h1 : (X.toRingedSpace.presheaf.map i).hom oneU = oneV := map_one (X.toRingedSpace.presheaf.map i).hom
        let eOver : Over.mk i.unop ⟶ (Over.map i.unop).obj (Over.mk (𝟙 V.unop)) :=
          Over.homMk (𝟙 V.unop) (by simp)
        have heOver := congrArg (@unitValToΓ X V.unop) (ConcreteCategory.congr_hom (α.naturality eOver.op) oneV)
        have hid1 : (X.toRingedSpace.presheaf.map (𝟙 (op V.unop))).hom oneV = oneV :=
          ConcreteCategory.congr_hom (X.toRingedSpace.presheaf.map_id (op V.unop)) oneV
        have hid2 : @unitValToΓ X V.unop ((X.toRingedSpace.presheaf.map (𝟙 (op V.unop))).hom
              ((α.app (op ((Over.map i.unop).obj (Over.mk (𝟙 V.unop))))).hom oneV)) =
            @unitValToΓ X V.unop ((α.app (op ((Over.map i.unop).obj (Over.mk (𝟙 V.unop))))).hom oneV) :=
          ConcreteCategory.congr_hom (X.toRingedSpace.presheaf.map_id (op V.unop)) _
        exact (hnat.symm.trans
          ((congrArg (fun w => @unitValToΓ X V.unop ((α.app (op (Over.mk i.unop))).hom w)) (h1.trans hid1.symm)).trans
            (heOver.trans (hid2.trans hmap.symm)))).symm))⟩
  let idSec : (dualMod (SheafOfModules.unit X.ringCatSheaf : X.Modules)).val.sections :=
    PresheafOfModules.sectionsMk
      (fun _ => PresheafOfModules.Hom.mk (fun _ => modHomMk (fun x => x) (fun _ _ => rfl) (fun _ _ => rfl))
        (fun {_ _} _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
      (fun {_ _} _ => PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  let U_inv : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      dualMod (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    (dualMod (SheafOfModules.unit X.ringCatSheaf : X.Modules)).unitHomEquiv.symm idSec
  refine ⟨U_to, U_inv, ?_, ?_⟩
  · apply SheafOfModules.hom_ext
    refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun α =>
      PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    let oneU : (SheafOfModules.unit X.ringCatSheaf).val.obj (op U.unop) := (1 : Γ(X, U.unop))
    let oneW : ((_root_.restrFun X.toRingedSpace.presheaf U.unop).obj
        (SheafOfModules.unit X.ringCatSheaf).val).obj W := (1 : Γ(X, W.unop.left))
    let xO : (_root_.ORestr X.toRingedSpace.presheaf U.unop).obj W := x
    let xΓ : Γ(X, W.unop.left) := @unitValToΓ X W.unop.left x
    let aΓ : X.ringCatSheaf.obj.obj (op U.unop) := @unitValToΓ X U.unop ((α.app (op (Over.mk (𝟙 U.unop)))).hom oneU)
    have hsm := dualMod_smul_app U.unop aΓ (idSec.val U) W x
    have hL : @unitValToΓ X W.unop.left ((((U_inv.val.app U).hom ((U_to.val.app U).hom α)).app W).hom x) =
        xΓ * (X.toRingedSpace.presheaf.map W.unop.hom.op).hom (@unitValToΓ X U.unop ((α.app (op (Over.mk (𝟙 U.unop)))).hom oneU)) :=
      hsm.trans (mul_comm _ _)
    have hnat := congrArg (fun φ => φ.hom oneU) (α.naturality (Over.homMk W.unop.hom : W.unop ⟶ Over.mk (𝟙 U.unop)).op)
    have h1 : (X.toRingedSpace.presheaf.map W.unop.hom.op).hom oneU = oneW := map_one (X.toRingedSpace.presheaf.map W.unop.hom.op).hom
    have hms : (α.app W).hom (xO • oneW) = xO • (α.app W).hom oneW := (α.app W).hom.map_smul xO oneW
    have hx1 : xO • oneW = x := (@smul_eq_mul Γ(X, W.unop.left) _ xΓ (1 : Γ(X, W.unop.left))).trans (mul_one xΓ)
    exact hL.trans ((congrArg (fun t => xΓ * @unitValToΓ X W.unop.left t) hnat.symm).trans
      ((congrArg (fun w => xΓ * @unitValToΓ X W.unop.left ((α.app W).hom w)) h1).trans
        ((@smul_eq_mul Γ(X, W.unop.left) _ xΓ (@unitValToΓ X W.unop.left ((α.app W).hom oneW))).symm.trans
          ((congrArg (@unitValToΓ X W.unop.left) hms).symm.trans (congrArg (fun z => @unitValToΓ X W.unop.left ((α.app W).hom z)) hx1)))))
  · apply SheafOfModules.hom_ext
    refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    let oneU : (SheafOfModules.unit X.ringCatSheaf).val.obj (op U.unop) := (1 : Γ(X, U.unop))
    have hsm := dualMod_smul_app U.unop r (idSec.val U) (op (Over.mk (𝟙 U.unop))) oneU
    exact hsm.trans ((congrArg (· * @unitValToΓ X U.unop oneU)
      (ConcreteCategory.congr_hom (X.toRingedSpace.presheaf.map_id (op U.unop)) r)).trans (mul_one _))

/-- Compatibility of `appIso` on an open immersion `j` with restriction along `W₂ ⟶ W₁`. -/
lemma openImmersion_appIso_nat {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {W₁ W₂ : Y.Opens} (hW : W₂ ⟶ W₁) :
    X.presheaf.map (homOfLE (Scheme.Hom.image_mono j (leOfHom hW))).op ≫ (j.appIso W₂).hom =
      (j.appIso W₁).hom ≫ Y.presheaf.map hW.op := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- Inverse `appIso` compatibility on an open immersion `j` with restriction along `W₂ ⟶ W₁`. -/
lemma openImmersion_appIso_inv_nat {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {W₁ W₂ : Y.Opens} (hW : W₂ ⟶ W₁) :
    Y.presheaf.map hW.op ≫ (j.appIso W₂).inv =
      (j.appIso W₁).inv ≫ X.presheaf.map (homOfLE (Scheme.Hom.image_mono j (leOfHom hW))).op := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact (openImmersion_appIso_nat j hW).symm

lemma unitValToΓ_eq {Z : Scheme.{u}} {V : Z.Opens} {a₁ a₂ : (dualUnitObj Z).val.obj (op V)}
    (h : @unitValToΓ Z V a₁ = @unitValToΓ Z V a₂) : a₁ = a₂ := h

lemma restrictFunctor_dualMod_map {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    {V₁ V₂ : (Y.Opens)ᵒᵖ} (hV : V₁ ⟶ V₂) (α : ((Scheme.Modules.restrictFunctor j).obj (dualMod M)).val.obj V₁) :
    ((Scheme.Modules.restrictFunctor j).obj (dualMod M)).val.map hV α =
      (dualMod M).val.map (homOfLE (Scheme.Hom.image_mono j hV.unop.le)).op α := rfl

/-- Section-level forward map in `openImmersionDualIso`. -/
def openImmersionDualAppSection {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    (V : (Y.Opens)ᵒᵖ) (α : (dualMod M).val.obj (op (j ''ᵁ V.unop))) :
    (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj V :=
  let appW (W : (Over V.unop)ᵒᵖ) :
      ((_root_.restrFun Y.toRingedSpace.presheaf V.unop).obj ((Scheme.Modules.restrictFunctor j).obj M).val).obj W ⟶
      ((_root_.restrFun Y.toRingedSpace.presheaf V.unop).obj (dualUnitObj Y).val).obj W :=
    let W' : (Over (j ''ᵁ V.unop))ᵒᵖ := op (Over.mk (homOfLE (Scheme.Hom.image_mono j (leOfHom W.unop.hom))))
    let toY := (j.appIso W.unop.left).hom
    modHomMk (fun x => toY (@unitValToΓ X (j ''ᵁ W.unop.left) ((α.app W').hom x)))
      (fun a b =>
        let a' : ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V.unop)).obj M.val).obj W' := a
        let b' : ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V.unop)).obj M.val).obj W' := b
        (congrArg toY (map_add (α.app W').hom a' b')).trans (map_add toY.hom
          (@unitValToΓ X (j ''ᵁ W.unop.left) ((α.app W').hom a')) (@unitValToΓ X (j ''ᵁ W.unop.left) ((α.app W').hom b'))))
      (fun r x =>
        let x' : ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V.unop)).obj M.val).obj W' := x
        let rO : (_root_.ORestr X.toRingedSpace.presheaf (j ''ᵁ V.unop)).obj W' := (j.appIso W.unop.left).inv r
        let rΓ : Γ(X, j ''ᵁ W.unop.left) := (j.appIso W.unop.left).inv r
        (congrArg (fun y => toY (@unitValToΓ X (j ''ᵁ W.unop.left) y)) ((α.app W').hom.map_smul rO x')).trans
          ((congrArg toY (@smul_eq_mul Γ(X, j ''ᵁ W.unop.left) _ rΓ (@unitValToΓ X (j ''ᵁ W.unop.left) ((α.app W').hom x')))).trans
            ((map_mul toY.hom rΓ (@unitValToΓ X (j ''ᵁ W.unop.left) ((α.app W').hom x'))).trans
              (congrArg (· * toY (@unitValToΓ X (j ''ᵁ W.unop.left) ((α.app W').hom x'))) (Iso.inv_hom_id_apply (j.appIso W.unop.left) r)))))
  PresheafOfModules.Hom.mk appW (fun {W₁ W₂} hW => ModuleCat.hom_ext (LinearMap.ext fun x =>
    let W₁' : Over (j ''ᵁ V.unop) := Over.mk (homOfLE (Scheme.Hom.image_mono j (leOfHom W₁.unop.hom)))
    let W₂' : Over (j ''ᵁ V.unop) := Over.mk (homOfLE (Scheme.Hom.image_mono j (leOfHom W₂.unop.hom)))
    let hW' : W₂' ⟶ W₁' := Over.homMk (homOfLE (Scheme.Hom.image_mono j (leOfHom hW.unop.left))) (Subsingleton.elim _ _)
    let x' : M.val.obj (op (j ''ᵁ W₁.unop.left)) := x
    (congrArg (fun y => (j.appIso W₂.unop.left).hom (@unitValToΓ X (j ''ᵁ W₂.unop.left) y))
      (ConcreteCategory.congr_hom (α.naturality hW'.op) x')).trans
      (ConcreteCategory.congr_hom (openImmersion_appIso_nat j hW.unop.left) (@unitValToΓ X (j ''ᵁ W₁.unop.left) ((α.app (op W₁')).hom x')))))

lemma dualMod_section_ext {Z : Scheme.{u}} {F : Z.Modules} {V : (Z.Opens)ᵒᵖ} {φ ψ : (dualMod F).val.obj V}
    (h : ∀ (W : (Over V.unop)ᵒᵖ) (x : F.val.obj (op W.unop.left)),
      @unitValToΓ Z W.unop.left ((φ.app W).hom x) = @unitValToΓ Z W.unop.left ((ψ.app W).hom x)) : φ = ψ :=
  PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x => h W x)

lemma openImmersionDualAppSection_apply {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    (V : (Y.Opens)ᵒᵖ) (α : (dualMod M).val.obj (op (j ''ᵁ V.unop))) (W : (Over V.unop)ᵒᵖ) (x : M.val.obj (op (j ''ᵁ W.unop.left))) :
    @unitValToΓ Y W.unop.left (((openImmersionDualAppSection j M V α).app W).hom x) =
      (j.appIso W.unop.left).hom (@unitValToΓ X (j ''ᵁ W.unop.left)
        ((α.app (op (Over.mk (homOfLE (Scheme.Hom.image_mono j (leOfHom W.unop.hom)))))).hom x)) := rfl

/-- Scalar linearity of `openImmersionDualAppSection`. -/
lemma openImmersionDualToMap_map_smul {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    (V : (Y.Opens)ᵒᵖ) (r : Y.ringCatSheaf.obj.obj V) (α : ((Scheme.Modules.restrictFunctor j).obj (dualMod M)).val.obj V) :
    openImmersionDualAppSection j M V (r • α) = r • openImmersionDualAppSection j M V α := by
  refine dualMod_section_ext fun W x => ?_
  let W' : (Over (j ''ᵁ V.unop))ᵒᵖ := op (Over.mk (homOfLE (Scheme.Hom.image_mono j (leOfHom W.unop.hom))))
  let rX : X.ringCatSheaf.obj.obj (op (j ''ᵁ V.unop)) := (j.appIso V.unop).inv r
  let αX : (dualMod M).val.obj (op (j ''ᵁ V.unop)) := α; let x' : M.val.obj (op (j ''ᵁ W.unop.left)) := x
  have hnatJ := ConcreteCategory.congr_hom (openImmersion_appIso_inv_nat j W.unop.hom).symm r
  have hsmL := dualMod_smul_app (j ''ᵁ V.unop) rX αX W' x'
  have hsmR := dualMod_smul_app V.unop r (openImmersionDualAppSection j M V αX) W x'
  have hL : (j.appIso W.unop.left).hom (@unitValToΓ X (j ''ᵁ W.unop.left) (((rX • αX).app W').hom x')) =
      (Y.presheaf.map W.unop.hom.op).hom r * (j.appIso W.unop.left).hom (@unitValToΓ X (j ''ᵁ W.unop.left) ((αX.app W').hom x')) :=
    (congrArg (j.appIso W.unop.left).hom hsmL).trans ((map_mul (j.appIso W.unop.left).hom.hom _ _).trans
      (congrArg (· * (j.appIso W.unop.left).hom (@unitValToΓ X (j ''ᵁ W.unop.left) ((αX.app W').hom x')))
        ((congrArg (j.appIso W.unop.left).hom hnatJ).trans (Iso.inv_hom_id_apply (j.appIso W.unop.left) _))))
  exact ((openImmersionDualAppSection_apply j M V (rX • αX) W x').trans
    (hL.trans (congrArg ((Y.presheaf.map W.unop.hom.op).hom r * ·) (openImmersionDualAppSection_apply j M V αX W x').symm))).trans hsmR.symm

/-- Naturality of `openImmersionDualAppSection`. -/
lemma openImmersionDualToMap_naturality {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    {V₁ V₂ : (Y.Opens)ᵒᵖ} (hV : V₁ ⟶ V₂) (α : ((Scheme.Modules.restrictFunctor j).obj (dualMod M)).val.obj V₁) :
    openImmersionDualAppSection j M V₂ (((Scheme.Modules.restrictFunctor j).obj (dualMod M)).val.map hV α) =
      (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.map hV (openImmersionDualAppSection j M V₁ α) := by
  rw [restrictFunctor_dualMod_map]
  refine dualMod_section_ext fun W x => ?_
  let αX : (dualMod M).val.obj (op (j ''ᵁ V₁.unop)) := α
  let αres : (dualMod M).val.obj (op (j ''ᵁ V₂.unop)) := (dualMod M).val.map (homOfLE (Scheme.Hom.image_mono j hV.unop.le)).op αX
  let x' : M.val.obj (op (j ''ᵁ W.unop.left)) := x
  let W' : Over (j ''ᵁ V₂.unop) := Over.mk (homOfLE (Scheme.Hom.image_mono j (leOfHom W.unop.hom)))
  have h1 := openImmersionDualAppSection_apply j M V₂ αres W x'
  have h2 := congrArg (fun y => (j.appIso W.unop.left).hom (@unitValToΓ X (j ''ᵁ W.unop.left) y))
    (dualMod_map_app (homOfLE (Scheme.Hom.image_mono j hV.unop.le)).op αX (op W') x')
  have h4 := openImmersionDualAppSection_apply j M V₁ αX (op ((Over.map hV.unop).obj W.unop)) x'
  have h5 := congrArg (@unitValToΓ Y W.unop.left) (dualMod_map_app hV (openImmersionDualAppSection j M V₁ αX) W x)
  have h12 := h1.trans h2
  have h124 := h12.trans h4.symm
  have h1245 := h124.trans h5.symm
  exact h1245

/-- Forward sheaf morphism in `openImmersionDualIso`. -/
def openImmersionDualToMap {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) :
    (Scheme.Modules.restrictFunctor j).obj (dualMod M) ⟶ dualMod ((Scheme.Modules.restrictFunctor j).obj M) :=
  let toMapApp (V : (Y.Opens)ᵒᵖ) :
      ((Scheme.Modules.restrictFunctor j).obj (dualMod M)).val.obj V ⟶ (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj V :=
    modHomMk (openImmersionDualAppSection j M V)
      (fun α β => dualMod_section_ext fun W x =>
        let W' : (Over (j ''ᵁ V.unop))ᵒᵖ := op (Over.mk (homOfLE (Scheme.Hom.image_mono j (leOfHom W.unop.hom))))
        let αX : (dualMod M).val.obj (op (j ''ᵁ V.unop)) := α; let βX : (dualMod M).val.obj (op (j ''ᵁ V.unop)) := β
        let x' : M.val.obj (op (j ''ᵁ W.unop.left)) := x
        map_add (j.appIso W.unop.left).hom.hom
          (@unitValToΓ X (j ''ᵁ W.unop.left) ((αX.app W').hom x')) (@unitValToΓ X (j ''ᵁ W.unop.left) ((βX.app W').hom x')))
      (fun r α => openImmersionDualToMap_map_smul j M V r α)
  ⟨PresheafOfModules.Hom.mk toMapApp (fun {_ _} hV => ModuleCat.hom_ext (LinearMap.ext fun α => openImmersionDualToMap_naturality j M hV α))⟩

lemma openImmersionDual_hT_eq {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {V : Y.Opens}
    (W : (Over (j ''ᵁ V))ᵒᵖ) : j ''ᵁ (j ⁻¹ᵁ W.unop.left) = W.unop.left :=
  (Scheme.Hom.image_preimage_eq_opensRange_inf j W.unop.left).trans
    (inf_eq_right.mpr ((leOfHom W.unop.hom).trans (Scheme.Hom.image_le_opensRange j V)))

lemma openImmersionDual_hTV_le {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] {V : Y.Opens}
    (W : (Over (j ''ᵁ V))ᵒᵖ) : j ⁻¹ᵁ W.unop.left ≤ V :=
  (j.preimage_mono (leOfHom W.unop.hom)).trans_eq (j.preimage_image_eq V)

lemma openImmersionDualToMap_inj {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens) :
    Function.Injective ((openImmersionDualToMap j M).val.app (op V)) := by
  intro α β h
  refine dualMod_section_ext fun W x => ?_
  let T := j ⁻¹ᵁ W.unop.left; have hT := openImmersionDual_hT_eq j W; have hTV := openImmersionDual_hTV_le j W
  let hW_mem : j ''ᵁ T ≤ j ''ᵁ V := Scheme.Hom.image_mono j hTV
  let k : Over.mk (homOfLE hW_mem) ⟶ W.unop := Over.homMk (eqToHom hT) (Subsingleton.elim _ _)
  let W_TV : (Over V)ᵒᵖ := op (Over.mk (homOfLE hTV)); let x' : M.val.obj (op W.unop.left) := x
  let mx : M.val.obj (op (j ''ᵁ T)) := (M.presheaf.map (eqToHom hT).op).hom x'
  have hnat_α := congrArg (@unitValToΓ X (j ''ᵁ T)) (ConcreteCategory.congr_hom (α.naturality k.op) x')
  have hnat_β := congrArg (@unitValToΓ X (j ''ᵁ T)) (ConcreteCategory.congr_hom (β.naturality k.op) x')
  have hEq0 := congrArg (fun ψ => (j.appIso T).inv (@unitValToΓ Y T ((ψ.app W_TV).hom mx))) h
  have hL_app := congrArg (j.appIso T).inv (openImmersionDualAppSection_apply j M (op V) α W_TV mx)
  have hR_app := congrArg (j.appIso T).inv (openImmersionDualAppSection_apply j M (op V) β W_TV mx)
  have hEq : @unitValToΓ X (j ''ᵁ T) ((α.app (op (Over.mk (homOfLE hW_mem)))).hom mx) =
      @unitValToΓ X (j ''ᵁ T) ((β.app (op (Over.mk (homOfLE hW_mem)))).hom mx) :=
    (Iso.hom_inv_id_apply (j.appIso T) _).symm.trans (hL_app.symm.trans (hEq0.trans (hR_app.trans (Iso.hom_inv_id_apply (j.appIso T) _))))
  have hres := hnat_α.symm.trans (hEq.trans hnat_β)
  have hcomp : X.presheaf.map (eqToHom hT).op ≫ X.presheaf.map (eqToHom hT.symm).op = 𝟙 _ :=
    (X.presheaf.map_comp _ _).symm.trans ((congrArg X.presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))).trans (X.presheaf.map_id _))
  exact (ConcreteCategory.congr_hom hcomp _).symm.trans ((congrArg (X.presheaf.map (eqToHom hT.symm).op).hom hres).trans (ConcreteCategory.congr_hom hcomp _))

/-- Section-level function for the inverse map in `openImmersionDualIso`. -/
def openImmersionDualSurjFun {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj (op V)) (W : (Over (j ''ᵁ V))ᵒᵖ)
    (x : ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V)).obj M.val).obj W) :
    ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V)).obj (dualUnitObj X).val).obj W :=
  let T := j ⁻¹ᵁ W.unop.left; let hT := openImmersionDual_hT_eq j W; let x' : M.val.obj (op W.unop.left) := x
  (X.presheaf.map (eqToHom hT.symm).op).hom ((j.appIso T).inv.hom (@unitValToΓ Y T
    ((γ.app (op (Over.mk (homOfLE (openImmersionDual_hTV_le j W))))).hom ((M.presheaf.map (eqToHom hT).op).hom x'))))

lemma openImmersionDualSurjFun_eq {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj (op V)) (W : (Over (j ''ᵁ V))ᵒᵖ)
    (x : ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V)).obj M.val).obj W) :
    @unitValToΓ X W.unop.left (openImmersionDualSurjFun j M V γ W x) =
      (X.presheaf.map (eqToHom (openImmersionDual_hT_eq j W).symm).op).hom ((j.appIso (j ⁻¹ᵁ W.unop.left)).inv.hom (@unitValToΓ Y (j ⁻¹ᵁ W.unop.left)
        ((γ.app (op (Over.mk (homOfLE (openImmersionDual_hTV_le j W))))).hom ((M.presheaf.map (eqToHom (openImmersionDual_hT_eq j W)).op).hom x)))) := rfl

lemma openImmersionDualSurjApp_smul {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj (op V)) (W : (Over (j ''ᵁ V))ᵒᵖ)
    (r : (_root_.ORestr X.toRingedSpace.presheaf (j ''ᵁ V)).obj W) (x : ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V)).obj M.val).obj W) :
    openImmersionDualSurjFun j M V γ W (r • x) = r • openImmersionDualSurjFun j M V γ W x := by
  apply unitValToΓ_eq
  let T := j ⁻¹ᵁ W.unop.left; let hT := openImmersionDual_hT_eq j W
  let rO : X.ringCatSheaf.obj.obj (op W.unop.left) := r; let rΓ : Γ(X, W.unop.left) := r
  let x' : M.val.obj (op W.unop.left) := x; let m := (M.presheaf.map (eqToHom hT).op).hom; let mx : M.val.obj (op (j ''ᵁ T)) := m x'
  let g := (γ.app (op (Over.mk (homOfLE (openImmersionDual_hTV_le j W))))).hom
  let res := (X.presheaf.map (eqToHom hT.symm).op).hom; let invJ := (j.appIso T).inv.hom
  let rT : Γ(X, j ''ᵁ T) := (X.presheaf.map (eqToHom hT).op).hom rO; let rU : Γ(Y, T) := (j.appIso T).hom rT
  let rOU : (_root_.ORestr Y.toRingedSpace.presheaf V).obj (op (Over.mk (homOfLE (openImmersionDual_hTV_le j W)))) := rU
  let rXT : X.ringCatSheaf.obj.obj (op (j ''ᵁ T)) := (j.appIso T).inv rU
  let mxR : ((_root_.restrFun Y.toRingedSpace.presheaf V).obj ((Scheme.Modules.restrictFunctor j).obj M).val).obj
      (op (Over.mk (homOfLE (openImmersionDual_hTV_le j W)))) := mx
  have hmx_rfl : rOU • mxR = rXT • mx := rfl
  have hm : m (rO • x') = rXT • mx := (M.val.map_smul (eqToHom hT).op rO x').trans
    (congrArg (fun t : X.ringCatSheaf.obj.obj (op (j ''ᵁ T)) => t • mx) (Iso.hom_inv_id_apply (j.appIso T) rT).symm)
  have hsm : @unitValToΓ Y T (g (rXT • mx)) = rU * @unitValToΓ Y T (g mx) :=
    (congrArg (fun z => @unitValToΓ Y T (g z)) hmx_rfl.symm).trans
      ((congrArg (@unitValToΓ Y T) (g.map_smul rOU mxR)).trans (@smul_eq_mul Γ(Y, T) _ rU (@unitValToΓ Y T (g mxR))))
  have hj : invJ (@unitValToΓ Y T (g (rXT • mx))) = rT * invJ (@unitValToΓ Y T (g mx)) := (congrArg invJ hsm).trans
    ((map_mul invJ rU (@unitValToΓ Y T (g mx))).trans (congrArg (· * invJ (@unitValToΓ Y T (g mx))) (Iso.hom_inv_id_apply (j.appIso T) rT)))
  have hr_back : res rT = rO := ConcreteCategory.congr_hom ((X.presheaf.map_comp _ _).symm.trans
    ((congrArg X.presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))).trans (X.presheaf.map_id _))) rO
  have hrhs := (@smul_eq_mul Γ(X, W.unop.left) _ rΓ (@unitValToΓ X W.unop.left (openImmersionDualSurjFun j M V γ W x))).trans
    (congrArg (rΓ * ·) (openImmersionDualSurjFun_eq j M V γ W x))
  exact (openImmersionDualSurjFun_eq j M V γ W (r • x)).trans ((congrArg (fun z => res (invJ (@unitValToΓ Y T (g z)))) hm).trans
    ((congrArg res hj).trans ((map_mul res rT _).trans ((congrArg (· * res (invJ (@unitValToΓ Y T (g mx)))) hr_back).trans hrhs.symm))))

/-- Section-level inverse morphism on `Over (j ''ᵁ V)` for `openImmersionDualIso`. -/
def openImmersionDualSurjApp {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj (op V)) (W : (Over (j ''ᵁ V))ᵒᵖ) :
    ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V)).obj M.val).obj W ⟶
      ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V)).obj (dualUnitObj X).val).obj W :=
  let hT := openImmersionDual_hT_eq j W; let m := (M.presheaf.map (eqToHom hT).op).hom
  let g := (γ.app (op (Over.mk (homOfLE (openImmersionDual_hTV_le j W))))).hom
  let res := (X.presheaf.map (eqToHom hT.symm).op).hom; let invJ := (j.appIso (j ⁻¹ᵁ W.unop.left)).inv.hom
  modHomMk (openImmersionDualSurjFun j M V γ W)
    (fun a b => let a' : M.val.obj (op W.unop.left) := a; let b' : M.val.obj (op W.unop.left) := b
      (congrArg (fun z => res (invJ (@unitValToΓ Y (j ⁻¹ᵁ W.unop.left) (g z)))) (map_add m a' b')).trans
        ((congrArg (fun y => res (invJ y)) (map_add g (m a') (m b'))).trans ((congrArg res (map_add invJ _ _)).trans (map_add res _ _))))
    (fun r x => openImmersionDualSurjApp_smul j M V γ W r x)

lemma openImmersionDualSurjPre_naturality {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj (op V)) {W₁ W₂ : (Over (j ''ᵁ V))ᵒᵖ} (hW : W₁ ⟶ W₂) :
    ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V)).obj M.val).map hW ≫
        (ModuleCat.restrictScalars _).map (openImmersionDualSurjApp j M V γ W₂) =
      openImmersionDualSurjApp j M V γ W₁ ≫
        ((_root_.restrFun X.toRingedSpace.presheaf (j ''ᵁ V)).obj (dualUnitObj X).val).map hW := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => unitValToΓ_eq ?_)
  let T₁ := j ⁻¹ᵁ W₁.unop.left; let T₂ := j ⁻¹ᵁ W₂.unop.left
  have hT₁ := openImmersionDual_hT_eq j W₁; have hT₂ := openImmersionDual_hT_eq j W₂
  have hT₂₁ : T₂ ≤ T₁ := j.preimage_mono (leOfHom hW.unop.left); let x' : M.val.obj (op W₁.unop.left) := x
  let W₁γ : (Over V)ᵒᵖ := op (Over.mk (homOfLE (openImmersionDual_hTV_le j W₁)))
  let W₂γ : (Over V)ᵒᵖ := op (Over.mk (homOfLE (openImmersionDual_hTV_le j W₂)))
  let kγ : W₂γ.unop ⟶ W₁γ.unop := Over.homMk (homOfLE hT₂₁) (Subsingleton.elim _ _)
  let res₁ : ((_root_.restrFun Y.toRingedSpace.presheaf V).obj ((Scheme.Modules.restrictFunctor j).obj M).val).obj W₁γ :=
    (M.presheaf.map (eqToHom hT₁).op).hom x'
  let g₂ : ((_root_.restrFun Y.toRingedSpace.presheaf V).obj ((Scheme.Modules.restrictFunctor j).obj M).val).obj W₂γ → Γ(Y, T₂) :=
    fun z => @unitValToΓ Y T₂ ((γ.app W₂γ).hom z)
  have hnatγ := congrArg (@unitValToΓ Y T₂) (ConcreteCategory.congr_hom (γ.naturality kγ.op) res₁)
  have hnatJ := openImmersion_appIso_inv_nat j (homOfLE hT₂₁)
  have h1 : X.presheaf.map (eqToHom hT₁.symm).op ≫ X.presheaf.map hW.unop.left.op =
      X.presheaf.map (homOfLE (Scheme.Hom.image_mono j hT₂₁)).op ≫ X.presheaf.map (eqToHom hT₂.symm).op :=
    (X.presheaf.map_comp _ _).symm.trans ((congrArg X.presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))).trans (X.presheaf.map_comp _ _))
  have hM : M.presheaf.map (eqToHom hT₁).op ≫ M.presheaf.map (homOfLE (Scheme.Hom.image_mono j hT₂₁)).op =
      M.presheaf.map hW.unop.left.op ≫ M.presheaf.map (eqToHom hT₂).op :=
    (M.presheaf.map_comp _ _).symm.trans ((congrArg M.presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))).trans (M.presheaf.map_comp _ _))
  exact (openImmersionDualSurjFun_eq j M V γ W₂ ((M.presheaf.map hW.unop.left.op).hom x')).trans
    ((congrArg (fun z => (X.presheaf.map (eqToHom hT₂.symm).op).hom ((j.appIso T₂).inv.hom (g₂ z)))
      (ConcreteCategory.congr_hom hM x').symm).trans
      ((congrArg (fun z => (X.presheaf.map (eqToHom hT₂.symm).op).hom ((j.appIso T₂).inv.hom z)) hnatγ).trans
        ((congrArg (X.presheaf.map (eqToHom hT₂.symm).op).hom (ConcreteCategory.congr_hom hnatJ _)).trans
          ((ConcreteCategory.congr_hom h1 _).symm.trans
            (congrArg (X.presheaf.map hW.unop.left.op).hom (openImmersionDualSurjFun_eq j M V γ W₁ x')).symm))))

/-- Inverse section construction for `openImmersionDualIso`. -/
def openImmersionDualSurjPre {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj (op V)) : (dualMod M).val.obj (op (j ''ᵁ V)) :=
  PresheafOfModules.Hom.mk (openImmersionDualSurjApp j M V γ) (openImmersionDualSurjPre_naturality j M V γ)

def openImmersionDualInvFun {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : (Y.Opens)ᵒᵖ)
    (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj V) :
    ((Scheme.Modules.restrictFunctor j).obj (dualMod M)).val.obj V :=
  openImmersionDualSurjPre j M V.unop γ

lemma openImmersionDualToMap_surj_eq {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj (op V)) :
    (openImmersionDualToMap j M).val.app (op V) (openImmersionDualSurjPre j M V γ) = γ := by
  let α := openImmersionDualSurjPre j M V γ
  refine dualMod_section_ext fun W' x => ?_
  have hpre : j ⁻¹ᵁ (j ''ᵁ W'.unop.left) = W'.unop.left := j.preimage_image_eq _; let T := j ⁻¹ᵁ (j ''ᵁ W'.unop.left)
  let Wimg : (Over (j ''ᵁ V))ᵒᵖ := op (Over.mk (homOfLE (Scheme.Hom.image_mono j (leOfHom W'.unop.hom))))
  let hT := openImmersionDual_hT_eq j Wimg; let x' : M.val.obj (op (j ''ᵁ W'.unop.left)) := x
  let W_T : (Over V)ᵒᵖ := op (Over.mk (homOfLE (openImmersionDual_hTV_le j Wimg)))
  let mxR : ((_root_.restrFun Y.toRingedSpace.presheaf V).obj ((Scheme.Modules.restrictFunctor j).obj M).val).obj W_T :=
    (M.presheaf.map (eqToHom hT).op).hom x'
  have hnatγ := congrArg (@unitValToΓ Y W'.unop.left)
    (ConcreteCategory.congr_hom (γ.naturality (Over.homMk (eqToHom hpre.symm) : W'.unop ⟶ W_T.unop).op) mxR)
  have hnatJ := openImmersion_appIso_inv_nat j (eqToHom hpre.symm)
  rw [Subsingleton.elim (homOfLE (Scheme.Hom.image_mono j (leOfHom (eqToHom hpre.symm)))) (eqToHom hT.symm), Iso.comp_inv_eq, Category.assoc] at hnatJ
  have hresJ : (j.appIso T).inv ≫ X.presheaf.map (eqToHom hT.symm).op ≫ (j.appIso W'.unop.left).hom = Y.presheaf.map (eqToHom hpre.symm).op := hnatJ.symm
  have hMid : M.presheaf.map (eqToHom hT).op ≫ M.presheaf.map (homOfLE (Scheme.Hom.image_mono j (eqToHom hpre.symm).le)).op = 𝟙 _ :=
    (M.presheaf.map_comp _ _).symm.trans ((congrArg M.presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))).trans (M.presheaf.map_id _))
  have hα_app : @unitValToΓ X (j ''ᵁ W'.unop.left) ((α.app Wimg).hom x') =
      @unitValToΓ X (j ''ᵁ W'.unop.left) (openImmersionDualSurjFun j M V γ Wimg x') := rfl
  exact ((openImmersionDualAppSection_apply j M (op V) α W' x').trans
    (congrArg (j.appIso W'.unop.left).hom (hα_app.trans (openImmersionDualSurjFun_eq j M V γ Wimg x')))).trans
    ((ConcreteCategory.congr_hom hresJ (@unitValToΓ Y T ((γ.app W_T).hom mxR))).trans
      (hnatγ.symm.trans (congrArg (fun z => @unitValToΓ Y W'.unop.left ((γ.app W').hom z)) (ConcreteCategory.congr_hom hMid x'))))

lemma openImmersionDualInvMap_add {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    (V : (Y.Opens)ᵒᵖ) (γ₁ γ₂ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj V) :
    openImmersionDualInvFun j M V (γ₁ + γ₂) = openImmersionDualInvFun j M V γ₁ + openImmersionDualInvFun j M V γ₂ :=
  openImmersionDualToMap_inj j M V.unop ((openImmersionDualToMap_surj_eq j M V.unop (γ₁ + γ₂)).trans
    ((congrArg₂ (· + ·) (openImmersionDualToMap_surj_eq j M V.unop γ₁).symm (openImmersionDualToMap_surj_eq j M V.unop γ₂).symm).trans
      (map_add ((openImmersionDualToMap j M).val.app V).hom _ _).symm))

lemma openImmersionDualInvMap_smul {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    (V : (Y.Opens)ᵒᵖ) (r : Y.ringCatSheaf.obj.obj V) (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj V) :
    openImmersionDualInvFun j M V (r • γ) = r • openImmersionDualInvFun j M V γ :=
  openImmersionDualToMap_inj j M V.unop ((openImmersionDualToMap_surj_eq j M V.unop (r • γ)).trans
    ((congrArg (r • ·) (openImmersionDualToMap_surj_eq j M V.unop γ).symm).trans
      (((openImmersionDualToMap j M).val.app V).hom.map_smul r (openImmersionDualInvFun j M V γ)).symm))

lemma openImmersionDualInvMap_naturality {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    {V₁ V₂ : (Y.Opens)ᵒᵖ} (hV : V₁ ⟶ V₂) (γ : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.obj V₁) :
    openImmersionDualInvFun j M V₂ ((dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.map hV γ) =
      ((Scheme.Modules.restrictFunctor j).obj (dualMod M)).val.map hV (openImmersionDualInvFun j M V₁ γ) := by
  refine openImmersionDualToMap_inj j M V₂.unop ?_
  have hL := openImmersionDualToMap_surj_eq j M V₂.unop ((dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.map hV γ)
  have hR := congrArg ((dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.map hV) (openImmersionDualToMap_surj_eq j M V₁.unop γ)
  have hNat : (dualMod ((Scheme.Modules.restrictFunctor j).obj M)).val.map hV
        ((openImmersionDualToMap j M).val.app (op V₁.unop) (openImmersionDualSurjPre j M V₁.unop γ)) =
      (openImmersionDualToMap j M).val.app (op V₂.unop)
        (((Scheme.Modules.restrictFunctor j).obj (dualMod M)).val.map hV (openImmersionDualSurjPre j M V₁.unop γ)) :=
    (openImmersionDualToMap_naturality j M hV (openImmersionDualSurjPre j M V₁.unop γ)).symm
  exact hL.trans (hR.symm.trans hNat)

/-- Inverse sheaf morphism in `openImmersionDualIso`. -/
def openImmersionDualInvMap {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) :
    dualMod ((Scheme.Modules.restrictFunctor j).obj M) ⟶ (Scheme.Modules.restrictFunctor j).obj (dualMod M) :=
  ⟨PresheafOfModules.Hom.mk (fun V => modHomMk (openImmersionDualInvFun j M V)
      (fun γ₁ γ₂ => openImmersionDualInvMap_add j M V γ₁ γ₂) (fun r γ => openImmersionDualInvMap_smul j M V r γ))
    (fun {_ _} hV => ModuleCat.hom_ext (LinearMap.ext fun γ => openImmersionDualInvMap_naturality j M hV γ))⟩

/-- An open immersion `j : Y ⟶ X` commutes with `dualMod`. -/
def openImmersionDualIso {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) :
    (Scheme.Modules.restrictFunctor j).obj (dualMod M) ≅ dualMod ((Scheme.Modules.restrictFunctor j).obj M) where
  hom := openImmersionDualToMap j M; inv := openImmersionDualInvMap j M
  hom_inv_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext (LinearMap.ext fun α =>
    openImmersionDualToMap_inj j M V.unop (openImmersionDualToMap_surj_eq j M V.unop ((openImmersionDualToMap j M).val.app (op V.unop) α)))
  inv_hom_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun γ => openImmersionDualToMap_surj_eq j M V.unop γ)

/-- Restriction along an open immersion `U.ι : U.toScheme ⟶ X` commutes with `dualMod`. -/
def restrictDualIso {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).obj (dualMod M) ≅ dualMod ((Scheme.Modules.restrictFunctor U.ι).obj M) :=
  openImmersionDualIso U.ι M

/-- Pullback preserves `SheafOfModules.IsFiniteLocallyFreeOfRank`. -/
theorem isFiniteLocallyFreeOfRank_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} ((Scheme.Modules.pullback f).obj M) r := by
  have hM' := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M r).mpr hM; rw [← Scheme.Modules.isFiniteLocallyFreeOfRank_iff]
  intro x; obtain ⟨V, hxV, ⟨eV⟩⟩ := hM' (f.base x); let U : X.Opens := f ⁻¹ᵁ V
  exact ⟨U, hxV, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app ((Scheme.Modules.pullback f).obj M) ≪≫
    (Scheme.Modules.pullbackComp U.ι f).app M ≪≫ (Scheme.Modules.pullbackCongr (morphismRestrict_ι f V).symm).app M ≪≫
    (Scheme.Modules.pullbackComp (f ∣_ V) V.ι).symm.app M ≪≫
    (Scheme.Modules.pullback (f ∣_ V)).mapIso ((Scheme.Modules.restrictFunctorIsoPullback V.ι).symm.app M ≪≫ eV) ≪≫
    RingedSpaceModuleAdjunction.modulePullbackObjFreeIso (f ∣_ V).toLRSHom.toShHom (ULift.{u} (Fin r))⟩⟩

/-- Every finite locally free `𝒪_X`-module of rank `r` has finite locally free dual of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_dualMod {X : Scheme.{u}} (M : X.Modules) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (dualMod M) r := by
  have hM' := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M r).mpr hM; rw [← Scheme.Modules.isFiniteLocallyFreeOfRank_iff]
  intro x; obtain ⟨U, hxU, ⟨eU⟩⟩ := hM' x; let unitU : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  exact ⟨U, hxU, ⟨restrictDualIso U M ≪≫ dualIsoMod (eU ≪≫ (biproductUnitIsoFree (X := U.toScheme) r).symm) ≪≫ dualBiproductIso r _ ≪≫
    biproduct.mapIso (C := U.toScheme.Modules) (f := fun _ : Fin r => dualMod unitU) (g := fun _ : Fin r => unitU) (fun _ => dualUnitIso) ≪≫
    biproductUnitIsoFree r⟩⟩

/-- Turning `SheafOfModules.IsFiniteLocallyFreeOfRank` into `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`. -/
theorem isFiniteLocallyFree_of_rank {X : Scheme.{u}} (M : X.Modules) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M := by
  have hM' := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff M r).mpr hM
  refine (Scheme.Modules.isFiniteLocallyFree_iff M).mp fun x => ?_; obtain ⟨U, hxU, ⟨eU⟩⟩ := hM' x
  exact ⟨U, hxU, ULift (Fin r), inferInstance, ⟨eU⟩⟩

/-- On a locally Noetherian scheme, the dual of a finite locally free module is coherent. -/
theorem isCoherent_dualMod {X : Scheme.{u}} [IsLocallyNoetherian X] (M : X.Modules) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) : (dualMod M).IsCoherent :=
  have _ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (dualMod M) :=
    isFiniteLocallyFree_of_rank (dualMod M) r (isFiniteLocallyFreeOfRank_dualMod M r hM)
  Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X (dualMod M)

lemma tensorPt_add_right {X : Scheme.{u}} {N E : X.Modules} (U : (X.Opens)ᵒᵖ) (n : N.val.obj U) (e₁ e₂ : E.val.obj U) :
    Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X) N E U n (e₁ + e₂) =
      Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X) N E U n e₁ +
      Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X) N E U n e₂ := by
  have h : e₁ + e₂ = ∑ i : Fin 2, ![e₁, e₂] i := (Fin.sum_univ_two ![e₁, e₂]).symm
  rw [h]; exact (Stacks.SheafOfModules.tensorPt_sum_right X.toRingedSpace.presheaf
    (structureRingPresheaf_isSheaf X) (A := N) (B := E) U Finset.univ n ![e₁, e₂]).trans (Fin.sum_univ_two _)

lemma tensorPt_add_left {X : Scheme.{u}} {N E : X.Modules} (U : (X.Opens)ᵒᵖ) (n₁ n₂ : N.val.obj U) (e : E.val.obj U) :
    Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X) N E U (n₁ + n₂) e =
      Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X) N E U n₁ e +
      Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X) N E U n₂ e := by
  have h : n₁ + n₂ = ∑ i : Fin 2, ![n₁, n₂] i := (Fin.sum_univ_two ![n₁, n₂]).symm
  rw [h]; exact (Stacks.SheafOfModules.tensorPt_sum_left X.toRingedSpace.presheaf
    (structureRingPresheaf_isSheaf X) (A := N) (B := E) U Finset.univ ![n₁, n₂] e).trans (Fin.sum_univ_two _)

/-- Constructing a morphism `N ⟶ dualMod E` from a pairing `schemeTensor N E ⟶ unit`. -/
def curryToDual {X : Scheme.{u}} {N E : X.Modules} (p : schemeTensor N E ⟶ SheafOfModules.unit X.ringCatSheaf) : N ⟶ dualMod E :=
  let h𝒪 := structureRingPresheaf_isSheaf X
  let pt := Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf h𝒪 N E
  let sectionFun (U : (X.Opens)ᵒᵖ) (n : N.val.obj U) : (dualMod E).val.obj U :=
    PresheafOfModules.Hom.mk (fun W => modHomMk (fun e => p.val.app (op W.unop.left) (pt (op W.unop.left) (N.presheaf.map W.unop.hom.op n) e))
        (fun e₁ e₂ => (congrArg (p.val.app (op W.unop.left)).hom (tensorPt_add_right (op W.unop.left) (N.presheaf.map W.unop.hom.op n) e₁ e₂)).trans
            (map_add (p.val.app (op W.unop.left)).hom _ _))
        (fun r e => Eq.trans (congrArg (p.val.app (op W.unop.left)).hom
            (Stacks.SheafOfModules.tensorPt_smul_right X.toRingedSpace.presheaf h𝒪 (op W.unop.left) r (N.presheaf.map W.unop.hom.op n) e))
            ((p.val.app (op W.unop.left)).hom.map_smul r _)))
      (fun {W₁ W₂} hW => ModuleCat.hom_ext (LinearMap.ext fun e => by
        let N' : SheafOfModules (dualStructureSheaf X) := N; let E' : SheafOfModules (dualStructureSheaf X) := E
        let adj := Stacks.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨X.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.toRingedSpace.presheaf (forget₂ CommRingCat RingCat) h𝒪⟩
        let tObj := PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf) N'.val E'.val
        let n₁ : N'.val.obj (op W₁.unop.left) := N.presheaf.map W₁.unop.hom.op n; let e' : E'.val.obj (op W₁.unop.left) := e
        have htmul : tObj.map hW.unop.left.op (n₁ ⊗ₜ[dualRing X W₁.unop.left] e') =
            N'.val.map hW.unop.left.op n₁ ⊗ₜ[dualRing X W₂.unop.left] E'.val.map hW.unop.left.op e' :=
          PresheafOfModules.tensorObj_restrictₛₗ_tmul (O := X.toRingedSpace.presheaf) (F := N'.val) (G := E'.val) hW.unop.left.op n₁ e'
        have hnatTensor : pt (op W₂.unop.left) (N.presheaf.map hW.unop.left.op n₁) (E.presheaf.map hW.unop.left.op e) =
            (schemeTensor N E).val.map hW.unop.left.op (pt (op W₁.unop.left) n₁ e) :=
          (congrArg ((adj.unit.app tObj).app (op W₂.unop.left)).hom htmul).symm.trans
            (ConcreteCategory.congr_hom ((adj.unit.app tObj).naturality hW.unop.left.op) (n₁ ⊗ₜ[dualRing X W₁.unop.left] e'))
        have hnatp := ConcreteCategory.congr_hom (p.val.naturality hW.unop.left.op) (pt (op W₁.unop.left) n₁ e)
        have hN : N.presheaf.map W₂.unop.hom.op n = N.presheaf.map hW.unop.left.op n₁ :=
          (congrArg (fun φ => (N.presheaf.map φ).hom n) (congrArg Quiver.Hom.op (Subsingleton.elim W₂.unop.hom (hW.unop.left ≫ W₁.unop.hom)))).trans
            (ConcreteCategory.congr_hom (N.presheaf.map_comp W₁.unop.hom.op hW.unop.left.op) n)
        exact (congrArg (fun z => p.val.app (op W₂.unop.left) (pt (op W₂.unop.left) z (E.presheaf.map hW.unop.left.op e))) hN).trans
          ((congrArg (p.val.app (op W₂.unop.left)).hom hnatTensor).trans hnatp)))
  ⟨PresheafOfModules.Hom.mk (fun U => modHomMk (sectionFun U)
      (fun n₁ n₂ => PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun e =>
        let hn := map_add (N.presheaf.map W.unop.hom.op).hom n₁ n₂
        (congrArg (fun z => p.val.app (op W.unop.left) (pt (op W.unop.left) z e)) hn).trans
          ((congrArg (p.val.app (op W.unop.left)).hom (tensorPt_add_left (op W.unop.left) _ _ e)).trans
            (map_add (p.val.app (op W.unop.left)).hom _ _))))
      (fun r n => PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun e => by
        have hpt := (congrArg (fun z => pt (op W.unop.left) z e) (N.val.map_smul W.unop.hom.op r n)).trans
          (Stacks.SheafOfModules.tensorPt_smul_left X.toRingedSpace.presheaf h𝒪 (op W.unop.left)
            ((X.toRingedSpace.presheaf.map W.unop.hom.op).hom r) (N.presheaf.map W.unop.hom.op n) e)
        have hL := (congrArg (p.val.app (op W.unop.left)).hom hpt).trans
          ((p.val.app (op W.unop.left)).hom.map_smul ((X.toRingedSpace.presheaf.map W.unop.hom.op).hom r) _)
        exact hL.trans ((@smul_eq_mul Γ(X, W.unop.left) _ _ _).trans (dualMod_smul_app U.unop r (sectionFun U n) W e).symm))))
    (fun {U V} i => ModuleCat.hom_ext (LinearMap.ext fun n =>
      PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun e =>
        let hN : N.presheaf.map ((Over.map i.unop).obj W.unop).hom.op n = N.presheaf.map W.unop.hom.op (N.presheaf.map i n) :=
          (congrArg (fun φ => (N.presheaf.map φ).hom n) (congrArg Quiver.Hom.op (Subsingleton.elim ((Over.map i.unop).obj W.unop).hom
            (W.unop.hom ≫ i.unop)))).trans (ConcreteCategory.congr_hom (N.presheaf.map_comp i W.unop.hom.op) n)
        ((dualMod_map_app i (sectionFun U n) W e).trans
          (congrArg (fun z => p.val.app (op W.unop.left) (pt (op W.unop.left) z e)) hN)).symm)))⟩

@[simp]
theorem curryToDual_apply {X : Scheme.{u}} {N E : X.Modules}
    (p : schemeTensor N E ⟶ SheafOfModules.unit X.ringCatSheaf) (U : X.Opens) (n : Γ(N, U)) (e : Γ(E, U)) :
    ((((curryToDual p).val.app (op U) n).app (op (Over.mk (𝟙 U)))).hom e) =
      p.val.app (op U) (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf
        (structureRingPresheaf_isSheaf X) N E (op U) n e) :=
  congrArg (fun z => p.val.app (op U) (Stacks.SheafOfModules.tensorPt
    X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X) N E (op U) z e))
    ((ConcreteCategory.congr_hom (N.presheaf.map_id (op U)) n).trans (ConcreteCategory.id_apply n))

/-- Canonical comparison map `(pullback f).obj (dualMod M) ⟶ dualMod ((pullback f).obj M)`. -/
def pullbackDualHom {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullback f).obj (dualMod M) ⟶
      dualMod ((Scheme.Modules.pullback f).obj M) :=
  curryToDual
    ((Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f (dualMod M) M).inv ≫
      (Scheme.Modules.pullback f).map
        (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf
          (structureRingPresheaf_isSheaf Y) M) ≫
      (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso f.toLRSHom.toShHom).hom)

end Duality

end SimplyBranched.Deformation
