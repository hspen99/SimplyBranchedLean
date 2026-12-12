/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgTwistSectionsHelpers

/-!
# Global twist sections and inverse-limit lifting into `formalModule`

This module provides uniqueness and inverse-limit lifting of morphisms out of finite biproducts of
twists `biproductMod r (twistAt D hproj (PowerSeries k) (-m))` into `formalModule D hproj sys`:

* `formalBiprodHom_ext` and `liftFormalBiprodHom`: inverse-limit uniqueness and existence into
  `formalModule D hproj sys`.
* `formalTwistSection_ext`, `liftFormalTwistSection`, and `formalGlobalSection_ext`: rank-`1`
  twist-section and global-section uniqueness and lifting.
* `liftFormalUnitHom`: lifts compatible unit morphisms `SheafOfModules.unit _ ⟶ 𝒜_n` directly
  to `SheafOfModules.unit _ ⟶ formalModule D hproj sys`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section FormalBiprodHomLifting

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

/-- Helper isomorphism `((constCurveToCurve D B))^* (dualMod (biproductMod r (twistBase D hproj (-m))))
≅ dualMod (biproductMod r (twistAt D hproj B (-m)))`. -/
abbrev pbDualBiprodIso (r : ℕ) (m : ℤ) (B : Type u) [CommRing B] [Algebra k B] :=
  pbDualBiprodTwistIso D hproj r m B

/-- Shielded naturality morphism `q^* (constCurveToCurve D A')^* G ⟶ (constCurveToCurve D A)^* G`
built from `pullbackComp` and `pullbackCongr`. -/
def pullbackCompCongrHom {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
    (φ : A' →ₐ[k] A) (G : D.toScheme.Modules) :
    (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).obj
        ((Scheme.Modules.pullback (constCurveToCurve D A')).obj G) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D A)).obj G :=
  ((Scheme.Modules.pullbackComp (CompatibleFormalSystem.constCurveProj D φ)
      (constCurveToCurve D A')).app G ≪≫
    (Scheme.Modules.pullbackCongr (constCurveProj_comp_toCurve D φ)).app G).hom

/-- Rewriting `biprodPullbackMap` in terms of the shielded morphism `pullbackCompCongrHom`. -/
theorem biprodPullbackMap_eq_hom (r : ℕ) (m : ℤ) (G : D.toScheme.Modules)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A)
    (f : biproductMod r (twistAt D hproj A' (-m)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D A')).obj G) :
    biprodPullbackMap D hproj r m G φ f =
      (twistAtBiprodPullbackIso D hproj φ r (-m)).inv ≫
      (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map f ≫
      pullbackCompCongrHom D φ G := rfl

/-- Inverse form of `pbDualBiprodIso_naturality` using the shielded `pullbackCompCongrHom`. -/
theorem pbDualBiprodIso_inv_nat_hom (r : ℕ) (m : ℤ)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) :
    (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map
        (pbDualBiprodTwistIso D hproj r m A').inv ≫
      pullbackCompCongrHom D φ (dualMod (biproductMod r (twistBase D hproj (-m)))) =
      pullbackDualHom (CompatibleFormalSystem.constCurveProj D φ)
          (biproductMod r (twistAt D hproj A' (-m))) ≫
        dualMapMod (twistAtBiprodPullbackIso D hproj φ r (-m)).inv ≫
        (pbDualBiprodTwistIso D hproj r m A).inv := by
  have hpb := pbDualBiprodIso_naturality D hproj r m φ
  have hs := congrArg (fun z =>
    (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map
      (pbDualBiprodTwistIso D hproj r m A').inv ≫ z ≫
    (pbDualBiprodTwistIso D hproj r m A).inv) hpb
  simp only [Category.assoc] at hs
  rw [← Category.assoc ((Scheme.Modules.pullback _).map _) ((Scheme.Modules.pullback _).map _),
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id] at hs
  exact hs.symm

/-- Canonical inclusion `formalModule ⟶ dualMod F₁'` from `formalDualForkIsLimit` is mono. -/
theorem mono_formalModule_iota :
    Mono (dualMapMod (cokernel.π (formalDualPresMap D hproj sys))) :=
  Fork.IsLimit.mono (formalDualForkIsLimit D hproj sys)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility of the kernel inclusion `dualMapMod (cokernel.π (formalDualPresMap))`
with `S.p₁ n` and `pbDualBiprodTwistIso`. -/
theorem formalModule_iota_pullback (n : ℕ) :
    (formalModulePullbackIso D hproj sys n).inv ≫
      (Scheme.Modules.pullback
        (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))).map
          (dualMapMod (cokernel.π (formalDualPresMap D hproj sys))) ≫
      (Scheme.Modules.pullback
        (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))).map
          (pbDualBiprodTwistIso D hproj
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
            (PowerSeries k)).inv ≫
      pullbackCompCongrHom D (truncToTruncPoly k n)
        (dualMod (biproductMod
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (twistBase D hproj
            (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))) =
      toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫
        dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n) ≫
        (pbDualBiprodTwistIso D hproj
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
          (TruncPoly k n)).inv :=
  formalModule_iota_pullback_aux_opaque
    (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
    π.deg (isFiniteLocallyFreeOfRank_formalDualCokernel D hproj sys)
    ((coverModuleSeq sys).rank n)
    (M_Y := formalModule D hproj sys)
    (B' := (dualCoverModuleSeq sys).atLevel n)
    rfl rfl
    (cokernel.π (formalDualPresMap D hproj sys))
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n)
    (dualMapMod (cokernel.π (formalDualPresMap D hproj sys))) HEq.rfl
    (toDoubleDualMod ((coverModuleSeq sys).atLevel n)) HEq.rfl
    (formalDualCokernelPullbackIso D hproj sys n)
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n)
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))
    (formalModulePullbackIso D hproj sys n)
    (pullbackDualIso_trans3_congr
      (show powerSeriesToTruncImm D n =
        CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n) from rfl)
      (formalDualCokernel D hproj sys) π.deg
      (isFiniteLocallyFreeOfRank_formalDualCokernel D hproj sys)
      (formalDualCokernelPullbackIso D hproj sys n)
      (formalDualCokernelPullbackIso D hproj sys n) HEq.rfl
      (toDoubleDualIso ((coverModuleSeq sys).atLevel n) π.deg
        ((coverModuleSeq sys).rank n)).symm)
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (PowerSeries k))
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k n))
    (pullbackCompCongrHom D (truncToTruncPoly k n) _)
    (formalDualCokernelPullbackIso_hom_comp D hproj sys n)
    (pbDualBiprodIso_inv_nat_hom D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (truncToTruncPoly k n))

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness of morphisms `biproductMod r (twistAt D hproj (PowerSeries k) (-m)) ⟶ formalModule`
from their mod-`t^{n+1}` reductions. -/
theorem formalBiprodHom_ext (r : ℕ) (m : ℤ)
    {g₁ g₂ : biproductMod r (twistAt D hproj (PowerSeries k) (-m)) ⟶ formalModule D hproj sys}
    (h : ∀ n : ℕ,
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) r (-m)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map g₁ ≫
        (formalModulePullbackIso D hproj sys n).hom =
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) r (-m)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map g₂ ≫
        (formalModulePullbackIso D hproj sys n).hom) :
    g₁ = g₂ := by
  have _ : Mono (dualMapMod (cokernel.π (formalDualPresMap D hproj sys))) :=
    mono_formalModule_iota D hproj sys
  have hG₁_base : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (twistBase D hproj
          (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁ :=
    isFiniteLocallyFreeOfRank_biproduct_rank_one _ _
      (isFiniteLocallyFreeOfRank_twistBase D hproj _)
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  have hDualG₁_flf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (twistBase D hproj
          (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))) :=
    isFiniteLocallyFree_of_rank _ _ (isFiniteLocallyFreeOfRank_dualMod _ _ hG₁_base)
  have _ : (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (twistBase D hproj
        (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree D.toScheme _
  have _ : (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (twistBase D hproj
        (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))).IsQuasicoherent :=
    isQuasicoherent_dualBiprodTwist D hproj _ _
  apply (cancel_mono (dualMapMod (cokernel.π (formalDualPresMap D hproj sys)))).mp
  apply (cancel_mono (pbDualBiprodTwistIso D hproj
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (PowerSeries k)).inv).mp
  refine eq_of_forall_pullback_powerSeriesToTruncImm_eq D hproj r m
    (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (twistBase D hproj
        (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))))
    hDualG₁_flf fun n => ?_
  rw [biprodPullbackMap_eq_hom, biprodPullbackMap_eq_hom]
  have hn := h n
  dsimp only [powerSeriesToTruncImm] at hn
  exact formalBiprodHom_ext_step
    (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) r (-m))
    (formalModulePullbackIso D hproj sys n)
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (PowerSeries k))
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k n))
    (pullbackCompCongrHom D (truncToTruncPoly k n) _)
    (dualMapMod (cokernel.π (formalDualPresMap D hproj sys)))
    (toDoubleDualMod ((coverModuleSeq sys).atLevel n))
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n)
    g₁ g₂ (formalModule_iota_pullback D hproj sys n) hn

/-- Transport of `liftFormalBiprodHom_g_compat` across equal upper level indices `m₁ = m₂`. -/
theorem liftFormalBiprodHom_g_compat_of_eq (r : ℕ) (m : ℤ)
    (f : ∀ j : ℕ, biproductMod r (twistAt D hproj (TruncPoly k j) (-m)) ⟶
      (coverModuleSeq sys).atLevel j)
    (n m₁ m₂ : ℕ) (h₁ : n ≤ m₁) (h₂ : n ≤ m₂) (hm : m₁ = m₂)
    (h : biprodPullbackMap D hproj r m
          (dualMod (biproductMod
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
            (twistBase D hproj
              (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))))
          (TruncPoly.proj h₁)
          (f m₁ ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel m₁) ≫
            dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ m₁) ≫
            (pbDualBiprodTwistIso D hproj
              (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
              (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
              (TruncPoly k m₁)).inv) =
        f n ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫
          dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n) ≫
          (pbDualBiprodTwistIso D hproj
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
            (TruncPoly k n)).inv) :
    biprodPullbackMap D hproj r m
        (dualMod (biproductMod
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (twistBase D hproj
            (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))))
        (TruncPoly.proj h₂)
        (f m₂ ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel m₂) ≫
          dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ m₂) ≫
          (pbDualBiprodTwistIso D hproj
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
            (TruncPoly k m₂)).inv) =
      f n ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫
        dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n) ≫
        (pbDualBiprodTwistIso D hproj
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
          (TruncPoly k n)).inv := by
  subst hm
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Level-transition compatibility for the dual-presentation lift family in `liftFormalBiprodHom`
stated using `Nat.succ n`. -/
theorem liftFormalBiprodHom_g_compat_succ (r : ℕ) (m : ℤ)
    (f : ∀ n : ℕ, biproductMod r (twistAt D hproj (TruncPoly k n) (-m)) ⟶
      (coverModuleSeq sys).atLevel n)
    (hcompat : ∀ n : ℕ,
      (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r (-m)).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map (f (Nat.succ n)) ≫
        ((coverModuleSeq sys).projIso n).hom = f n)
    (n : ℕ) :
    biprodPullbackMap D hproj r m
        (dualMod (biproductMod
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (twistBase D hproj
            (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))))
        (TruncPoly.proj (Nat.le_succ n))
        (f (Nat.succ n) ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel (Nat.succ n)) ≫
          dualMapMod
            ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ (Nat.succ n)) ≫
          (pbDualBiprodTwistIso D hproj
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
            (TruncPoly k (Nat.succ n))).inv) =
      f n ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫
        dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n) ≫
        (pbDualBiprodTwistIso D hproj
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
          (TruncPoly k n)).inv := by
  rw [biprodPullbackMap_eq_hom]
  exact liftFormalBiprodHom_g_compat_aux_opaque
    (CompatibleFormalSystem.constCurveProj D (TruncPoly.proj (Nat.le_succ n)))
    π.deg ((coverModuleSeq sys).rank (Nat.succ n))
    (ℬ₁ := (dualCoverModuleSeq sys).atLevel (Nat.succ n))
    (ℬ₀ := (dualCoverModuleSeq sys).atLevel n)
    rfl rfl
    (toDoubleDualMod ((coverModuleSeq sys).atLevel (Nat.succ n))) HEq.rfl
    (toDoubleDualMod ((coverModuleSeq sys).atLevel n)) HEq.rfl
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r (-m))
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n))
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))
    ((coverModuleSeq sys).projIso n)
    ((dualCoverModuleSeq sys).projIso n)
    (pullbackDualIso_trans2_congr
      (show truncProjImm D n =
        CompatibleFormalSystem.constCurveProj D (TruncPoly.proj (Nat.le_succ n)) from rfl)
      ((coverModuleSeq sys).atLevel (Nat.succ n)) ((coverModuleSeq sys).atLevel n)
      π.deg ((coverModuleSeq sys).rank (Nat.succ n))
      ((coverModuleSeq sys).projIso n) ((coverModuleSeq sys).projIso n) HEq.rfl)
    (f (Nat.succ n)) (f n)
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ (Nat.succ n))
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n)
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
      (TruncPoly k (Nat.succ n)))
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
      (TruncPoly k n))
    (pullbackCompCongrHom D (TruncPoly.proj (Nat.le_succ n)) _)
    (hcompat n) ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁_compat n)
    (pbDualBiprodIso_inv_nat_hom D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
      (TruncPoly.proj (Nat.le_succ n)))

set_option backward.isDefEq.respectTransparency false in
/-- Level-transition compatibility for the dual-presentation lift family in `liftFormalBiprodHom`. -/
theorem liftFormalBiprodHom_g_compat (r : ℕ) (m : ℤ)
    (f : ∀ n : ℕ, biproductMod r (twistAt D hproj (TruncPoly k n) (-m)) ⟶
      (coverModuleSeq sys).atLevel n)
    (hcompat : ∀ n : ℕ,
      (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r (-m)).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map (f (n + 1)) ≫
        ((coverModuleSeq sys).projIso n).hom = f n)
    (n : ℕ) :
    biprodPullbackMap D hproj r m
        (dualMod (biproductMod
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (twistBase D hproj
            (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))))
        (TruncPoly.proj (Nat.le_succ n))
        (f (n + 1) ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel (n + 1)) ≫
          dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ (n + 1)) ≫
          (pbDualBiprodTwistIso D hproj
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
            (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
            (TruncPoly k (n + 1))).inv) =
      f n ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫
        dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n) ≫
        (pbDualBiprodTwistIso D hproj
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
          (TruncPoly k n)).inv :=
  liftFormalBiprodHom_g_compat_of_eq D hproj sys r m f n (Nat.succ n) (n + 1)
    (Nat.le_succ n) (Nat.le_succ n) rfl
    (liftFormalBiprodHom_g_compat_succ D hproj sys r m f hcompat n)

set_option backward.isDefEq.respectTransparency false in
/-- Levelwise pullback compatibility of `u_inf` with `S.p₁ n` in `liftFormalBiprodHom`. -/
theorem liftFormalBiprodHom_u_compat (r : ℕ) (m : ℤ)
    (f : ∀ n : ℕ, biproductMod r (twistAt D hproj (TruncPoly k n) (-m)) ⟶
      (coverModuleSeq sys).atLevel n)
    (v_inf : biproductMod r (twistAt D hproj (PowerSeries k) (-m)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D (PowerSeries k))).obj
        (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (twistBase D hproj
            (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))))
    (hv_inf : ∀ n : ℕ,
      let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
      let dualG₁ := dualMod (biproductMod S.r₁ (twistBase D hproj (-S.m₁)))
      let pbDual₁ := pbDualBiprodIso D hproj S.r₁ S.m₁
      biprodPullbackMap D hproj r m dualG₁ (truncToTruncPoly k n) v_inf =
        f n ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫
          dualMapMod (S.p₁ n) ≫ (pbDual₁ (TruncPoly k n)).inv) :
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    let pbDual₁ := pbDualBiprodIso D hproj S.r₁ S.m₁
    let u_inf := v_inf ≫ (pbDual₁ (PowerSeries k)).hom
    ∀ n : ℕ,
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) r (-m)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map u_inf ≫
        pullbackDualHom (powerSeriesToTruncImm D n) _ ≫
        dualMapMod (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁)).inv =
        f n ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫ dualMapMod (S.p₁ n) := by
  intro S pbDual₁ u_inf n
  dsimp only [u_inf]
  simp only [Functor.map_comp, Category.assoc]
  dsimp only [S, pbDual₁, pbDualBiprodIso, powerSeriesToTruncImm]
  rw [pbDualBiprodIso_naturality D hproj _ _ (truncToTruncPoly k n)]
  have hv' := congrArg (· ≫ (pbDualBiprodTwistIso D hproj
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
    (TruncPoly k n)).hom) (hv_inf n)
  dsimp only [biprodPullbackMap, pbDualBiprodIso] at hv'
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hv'
  exact hv'

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of `u_inf ≫ dualMapMod (formalDualPresMap)` in `liftFormalBiprodHom`. -/
theorem liftFormalBiprodHom_u_zero (r : ℕ) (m : ℤ)
    (f : ∀ n : ℕ, biproductMod r (twistAt D hproj (TruncPoly k n) (-m)) ⟶
      (coverModuleSeq sys).atLevel n)
    (u_inf : biproductMod r (twistAt D hproj (PowerSeries k) (-m)) ⟶
      dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (twistAt D hproj (PowerSeries k)
          (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))))
    (hu_compat : ∀ n : ℕ,
      let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) r (-m)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map u_inf ≫
        pullbackDualHom (powerSeriesToTruncImm D n) _ ≫
        dualMapMod (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁)).inv =
        f n ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫ dualMapMod (S.p₁ n)) :
    u_inf ≫ dualMapMod (formalDualPresMap D hproj sys) = 0 := by
  have hG₂_base : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
        (twistBase D hproj
          (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂)))
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂ :=
    isFiniteLocallyFreeOfRank_biproduct_rank_one _ _
      (isFiniteLocallyFreeOfRank_twistBase D hproj _)
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  have hDualG₂_flf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
        (twistBase D hproj
          (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂)))) :=
    isFiniteLocallyFree_of_rank _ _ (isFiniteLocallyFreeOfRank_dualMod _ _ hG₂_base)
  have _ : (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
      (twistBase D hproj
        (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂)))).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree D.toScheme _
  have _ : (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
      (twistBase D hproj
        (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂)))).IsQuasicoherent :=
    isQuasicoherent_dualBiprodTwist D hproj _ _
  apply (cancel_mono (pbDualBiprodTwistIso D hproj
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂ (PowerSeries k)).inv).mp
  rw [zero_comp]
  refine eq_of_forall_pullback_powerSeriesToTruncImm_eq D hproj r m
    (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
      (twistBase D hproj
        (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂))))
    hDualG₂_flf fun n => ?_
  rw [biprodPullbackMap_eq_hom, biprodPullbackMap_eq_hom, Functor.map_zero, zero_comp, comp_zero]
  have hdp : (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).d n ≫
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n = 0 := by
    dsimp only [TwistPresentationSeq.d]
    rw [Category.assoc, kernel.condition, comp_zero]
  exact liftFormalBiprodHom_u_zero_step
    (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) r (-m))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n)
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n)
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
      (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂))
    u_inf (formalDualPresMap D hproj sys)
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).d n)
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n) (f n)
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂ (PowerSeries k))
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂ (TruncPoly k n))
    (pullbackCompCongrHom D (truncToTruncPoly k n) _)
    (pbDualBiprodIso_inv_nat_hom D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂ (truncToTruncPoly k n))
    (formalDualPresMap_pullback D hproj sys n) (hu_compat n) hdp

set_option backward.isDefEq.respectTransparency false in
/-- Inverse-limit lifting of a compatible family
`f n : biproductMod r (twistAt D hproj (TruncPoly k n) (-m)) ⟶ (coverModuleSeq sys).atLevel n`
to `formalModule D hproj sys`. -/
def liftFormalBiprodHom (r : ℕ) (m : ℤ)
    (f : ∀ n : ℕ, biproductMod r (twistAt D hproj (TruncPoly k n) (-m)) ⟶
      (coverModuleSeq sys).atLevel n)
    (hcompat : ∀ n : ℕ,
      (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) r (-m)).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map (f (n + 1)) ≫
        ((coverModuleSeq sys).projIso n).hom = f n) :
    { f_inf : biproductMod r (twistAt D hproj (PowerSeries k) (-m)) ⟶ formalModule D hproj sys //
      ∀ n : ℕ,
        (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) r (-m)).inv ≫
          (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map f_inf ≫
          (formalModulePullbackIso D hproj sys n).hom = f n } := by
  have hG₁_base : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (twistBase D hproj
          (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁ :=
    isFiniteLocallyFreeOfRank_biproduct_rank_one _ _
      (isFiniteLocallyFreeOfRank_twistBase D hproj _)
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  have hDualG₁_flf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (twistBase D hproj
          (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))) :=
    isFiniteLocallyFree_of_rank _ _ (isFiniteLocallyFreeOfRank_dualMod _ _ hG₁_base)
  have _ : (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (twistBase D hproj
        (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree D.toScheme _
  have _ : (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (twistBase D hproj
        (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))).IsQuasicoherent :=
    isQuasicoherent_dualBiprodTwist D hproj _ _
  obtain ⟨v_inf, hv_inf⟩ := liftCompatBiprodHom D hproj r m
    (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (twistBase D hproj
        (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))))
    hDualG₁_flf
    (fun n => f n ≫ toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫
      dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n) ≫
      (pbDualBiprodTwistIso D hproj
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k n)).inv)
    (liftFormalBiprodHom_g_compat D hproj sys r m f hcompat)
  have hu_e := liftFormalBiprodHom_u_zero D hproj sys r m f
    (v_inf ≫ (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (PowerSeries k)).hom)
    (liftFormalBiprodHom_u_compat D hproj sys r m f v_inf hv_inf)
  let f_inf : biproductMod r (twistAt D hproj (PowerSeries k) (-m)) ⟶ formalModule D hproj sys :=
    (formalDualForkIsLimit D hproj sys).lift
      (KernelFork.ofι
        (v_inf ≫ (pbDualBiprodTwistIso D hproj
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (PowerSeries k)).hom)
        hu_e)
  have hf_ι : f_inf ≫ dualMapMod (cokernel.π (formalDualPresMap D hproj sys)) =
      v_inf ≫ (pbDualBiprodTwistIso D hproj
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (PowerSeries k)).hom :=
    (formalDualForkIsLimit D hproj sys).fac _ WalkingParallelPair.zero
  refine ⟨f_inf, fun n => ?_⟩
  have _ : Epi ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n) :=
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).epi_p₁ n
  have _ : Mono (dualMapMod
      ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n)) :=
    mono_dualMapMod_of_epi _
  dsimp only [powerSeriesToTruncImm]
  have hiota := formalModule_iota_pullback D hproj sys n
  have hv := hv_inf n
  rw [biprodPullbackMap_eq_hom] at hv
  exact liftFormalBiprodHom_compat_aux_opaque
    (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
    π.deg ((coverModuleSeq sys).rank n)
    (B' := (dualCoverModuleSeq sys).atLevel n) rfl
    (toDoubleDualMod ((coverModuleSeq sys).atLevel n)) HEq.rfl
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) r (-m))
    (formalModulePullbackIso D hproj sys n)
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (PowerSeries k))
    (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k n))
    (pullbackCompCongrHom D (truncToTruncPoly k n) _)
    (dualMapMod (cokernel.π (formalDualPresMap D hproj sys)))
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n)
    f_inf v_inf (f n) hf_ι hiota hv

end FormalBiprodHomLifting

section GlobalTwistSections

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness of twist sections `twistAt D hproj (PowerSeries k) (-m) ⟶ formalModule` from
their mod-`t^{n+1}` reductions. -/
theorem formalTwistSection_ext (m : ℤ)
    {g₁ g₂ : twistAt D hproj (PowerSeries k) (-m) ⟶ formalModule D hproj sys}
    (h : ∀ n : ℕ,
      (twistAtPullbackIso D hproj (truncToTruncPoly k n) (-m)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map g₁ ≫
        (formalModulePullbackIso D hproj sys n).hom =
      (twistAtPullbackIso D hproj (truncToTruncPoly k n) (-m)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map g₂ ≫
        (formalModulePullbackIso D hproj sys n).hom) :
    g₁ = g₂ := by
  let u_inf := unitBiprodIso (twistAt D hproj (PowerSeries k) (-m))
  apply (cancel_epi u_inf.hom).mp
  refine formalBiprodHom_ext D hproj sys 1 m fun n => ?_
  let p_n := powerSeriesToTruncImm D n
  let u_n := unitBiprodIso (twistAt D hproj (TruncPoly k n) (-m))
  have hb : (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) 1 (-m)).inv ≫
      (Scheme.Modules.pullback p_n).map u_inf.hom =
      u_n.hom ≫ (twistAtPullbackIso D hproj (truncToTruncPoly k n) (-m)).inv :=
    unitBiprodIso_pullback_naturality p_n (twistAt D hproj (PowerSeries k) (-m))
      (twistAt D hproj (TruncPoly k n) (-m))
      (twistAtPullbackIso D hproj (truncToTruncPoly k n) (-m))
  have hstep : ∀ g : twistAt D hproj (PowerSeries k) (-m) ⟶ formalModule D hproj sys,
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) 1 (-m)).inv ≫
        (Scheme.Modules.pullback p_n).map (u_inf.hom ≫ g) ≫
        (formalModulePullbackIso D hproj sys n).hom =
      u_n.hom ≫ (twistAtPullbackIso D hproj (truncToTruncPoly k n) (-m)).inv ≫
        (Scheme.Modules.pullback p_n).map g ≫
        (formalModulePullbackIso D hproj sys n).hom := by
    intro g
    rw [Functor.map_comp,
      Category.assoc ((Scheme.Modules.pullback p_n).map u_inf.hom),
      ← Category.assoc _ ((Scheme.Modules.pullback p_n).map u_inf.hom),
      hb, Category.assoc]
  dsimp only [p_n] at hstep
  rw [hstep g₁, hstep g₂, h n]

set_option backward.isDefEq.respectTransparency false in
/-- Lifting of a compatible family of twist sections
`f n : twistAt D hproj (TruncPoly k n) (-m) ⟶ (coverModuleSeq sys).atLevel n`
to `twistAt D hproj (PowerSeries k) (-m) ⟶ formalModule D hproj sys`. -/
def liftFormalTwistSection (m : ℤ)
    (f : ∀ n : ℕ, twistAt D hproj (TruncPoly k n) (-m) ⟶ (coverModuleSeq sys).atLevel n)
    (hcompat : ∀ n : ℕ,
      (twistAtPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) (-m)).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map (f (n + 1)) ≫
        ((coverModuleSeq sys).projIso n).hom = f n) :
    { f_inf : twistAt D hproj (PowerSeries k) (-m) ⟶ formalModule D hproj sys //
      ∀ n : ℕ,
        (twistAtPullbackIso D hproj (truncToTruncPoly k n) (-m)).inv ≫
          (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map f_inf ≫
          (formalModulePullbackIso D hproj sys n).hom = f n } := by
  let fB : ∀ n : ℕ, biproductMod 1 (twistAt D hproj (TruncPoly k n) (-m)) ⟶
      (coverModuleSeq sys).atLevel n :=
    fun n => (unitBiprodIso (twistAt D hproj (TruncPoly k n) (-m))).hom ≫ f n
  have hB_nat : ∀ {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A]
      (φ : A' →ₐ[k] A),
      (twistAtBiprodPullbackIso D hproj φ 1 (-m)).inv ≫
        (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map
          (unitBiprodIso (twistAt D hproj A' (-m))).hom =
        (unitBiprodIso (twistAt D hproj A (-m))).hom ≫ (twistAtPullbackIso D hproj φ (-m)).inv :=
    fun φ => unitBiprodIso_pullback_naturality (CompatibleFormalSystem.constCurveProj D φ)
      (twistAt D hproj _ (-m)) (twistAt D hproj _ (-m)) (twistAtPullbackIso D hproj φ (-m))
  have hfB : ∀ n : ℕ,
      (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) 1 (-m)).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map (fB (n + 1)) ≫
        ((coverModuleSeq sys).projIso n).hom = fB n := by
    intro n
    dsimp only [fB]
    simp only [Functor.map_comp]
    rw [Category.assoc ((Scheme.Modules.pullback (truncProjImm D n)).map _),
      ← Category.assoc _ ((Scheme.Modules.pullback (truncProjImm D n)).map _),
      hB_nat, Category.assoc, hcompat n]
  obtain ⟨g_inf, hg_inf⟩ := liftFormalBiprodHom D hproj sys 1 m fB hfB
  let u_inf := unitBiprodIso (twistAt D hproj (PowerSeries k) (-m))
  refine ⟨u_inf.inv ≫ g_inf, fun n => ?_⟩
  simp only [Functor.map_comp]
  have h1 : (twistAtPullbackIso D hproj (truncToTruncPoly k n) (-m)).inv ≫
      (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map u_inf.inv =
      (unitBiprodIso (twistAt D hproj (TruncPoly k n) (-m))).inv ≫
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) 1 (-m)).inv := by
    dsimp only [powerSeriesToTruncImm]
    symm
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hB_nat (truncToTruncPoly k n),
      Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [Category.assoc ((Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map u_inf.inv),
    ← Category.assoc _ ((Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map u_inf.inv),
    h1, Category.assoc, hg_inf n]
  dsimp only [fB]
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Index-transport wrapper around `formalTwistSection_ext` avoiding `-0` vs `0`
definitional unfolding. -/
theorem formalTwistSection_ext_of_eq (d m : ℤ) (hm : d = -m)
    {g₁ g₂ : twistAt D hproj (PowerSeries k) d ⟶ formalModule D hproj sys}
    (h : ∀ n : ℕ,
      (twistAtPullbackIso D hproj (truncToTruncPoly k n) d).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map g₁ ≫
        (formalModulePullbackIso D hproj sys n).hom =
      (twistAtPullbackIso D hproj (truncToTruncPoly k n) d).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map g₂ ≫
        (formalModulePullbackIso D hproj sys n).hom) :
    g₁ = g₂ := by
  subst hm
  exact formalTwistSection_ext D hproj sys m h

/-- Index-transport wrapper around `liftFormalTwistSection` avoiding `-0` vs `0`
definitional unfolding. -/
def liftFormalTwistSection_of_eq (d m : ℤ) (hm : d = -m)
    (f : ∀ n : ℕ, twistAt D hproj (TruncPoly k n) d ⟶ (coverModuleSeq sys).atLevel n)
    (hcompat : ∀ n : ℕ,
      (twistAtPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) d).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map (f (n + 1)) ≫
        ((coverModuleSeq sys).projIso n).hom = f n) :
    { f_inf : twistAt D hproj (PowerSeries k) d ⟶ formalModule D hproj sys //
      ∀ n : ℕ,
        (twistAtPullbackIso D hproj (truncToTruncPoly k n) d).inv ≫
          (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map f_inf ≫
          (formalModulePullbackIso D hproj sys n).hom = f n } := by
  subst hm
  exact liftFormalTwistSection D hproj sys m f hcompat

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness of global sections of `formalModule D hproj sys` from their mod-`t^{n+1}` images. -/
theorem formalGlobalSection_ext {s₁ s₂ : Γ(formalModule D hproj sys, ⊤)}
    (h : ∀ n : ℕ,
      (((formalModulePullbackIso D hproj sys n).hom.val.app (op ⊤)).hom
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom
          (powerSeriesToTruncImm D n) (formalModule D hproj sys) ⊤ ⊤
          (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top
            (powerSeriesToTruncImm D n) ⊤) s₁)) =
      (((formalModulePullbackIso D hproj sys n).hom.val.app (op ⊤)).hom
        (Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom
          (powerSeriesToTruncImm D n) (formalModule D hproj sys) ⊤ ⊤
          (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top
            (powerSeriesToTruncImm D n) ⊤) s₂))) :
    s₁ = s₂ := by
  let M_inf := formalModule D hproj sys
  let f₁ := (sectionsEquivTop M_inf).symm s₁
  let f₂ := (sectionsEquivTop M_inf).symm s₂
  refine (sectionsEquivTop M_inf).symm.injective ?_
  change f₁ = f₂
  let t0 := (twistAtZeroIso D hproj (PowerSeries k)).hom
  apply (Iso.cancel_iso_hom_left (twistAtZeroIso D hproj (PowerSeries k)) _ _).mp
  refine formalTwistSection_ext_of_eq D hproj sys 0 0 neg_zero.symm fun n => ?_
  let p_n := CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n)
  have ht0 := twistAtZeroIso_hom_naturality D hproj (truncToTruncPoly k n)
  let isoU := (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
    p_n.toLRSHom.toShHom)
  have hunit_eq : ∀ f : SheafOfModules.unit (constCurve D (PowerSeries k)).toScheme.ringCatSheaf ⟶ M_inf,
      (twistAtPullbackIso D hproj (truncToTruncPoly k n) 0).inv ≫
        (Scheme.Modules.pullback p_n).map (t0 ≫ f) ≫
        (formalModulePullbackIso D hproj sys n).hom =
      (twistAtZeroIso D hproj (TruncPoly k n)).hom ≫
        (isoU.inv ≫ (Scheme.Modules.pullback p_n).map f ≫
          (formalModulePullbackIso D hproj sys n).hom) := by
    intro f
    rw [Functor.map_comp, Category.assoc ((Scheme.Modules.pullback p_n).map t0),
      ← Category.assoc _ ((Scheme.Modules.pullback p_n).map t0),
      ← Category.assoc _ isoU.inv]
    refine congrArg
      (· ≫ (Scheme.Modules.pullback p_n).map f ≫ (formalModulePullbackIso D hproj sys n).hom) ?_
    dsimp only [t0, isoU]
    calc (twistAtPullbackIso D hproj (truncToTruncPoly k n) 0).inv ≫
          (Scheme.Modules.pullback p_n).map (twistAtZeroIso D hproj (PowerSeries k)).hom
        = ((twistAtPullbackIso D hproj (truncToTruncPoly k n) 0).inv ≫
            (Scheme.Modules.pullback p_n).map (twistAtZeroIso D hproj (PowerSeries k)).hom ≫
            (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p_n.toLRSHom.toShHom).hom) ≫
            (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p_n.toLRSHom.toShHom).inv := by
            rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (twistAtZeroIso D hproj (TruncPoly k n)).hom ≫
            (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p_n.toLRSHom.toShHom).inv := by
            rw [ht0]
  dsimp only [powerSeriesToTruncImm]
  rw [hunit_eq f₁, hunit_eq f₂]
  refine congrArg ((twistAtZeroIso D hproj (TruncPoly k n)).hom ≫ ·) ?_
  apply (sectionsEquivTop ((coverModuleSeq sys).atLevel n)).injective
  dsimp only [isoU, f₁, f₂]
  rw [sectionsEquivTop_pullbackUnit_comp_iso p_n M_inf _ (formalModulePullbackIso D hproj sys n).hom s₁,
    sectionsEquivTop_pullbackUnit_comp_iso p_n M_inf _ (formalModulePullbackIso D hproj sys n).hom s₂]
  have hn := h n
  dsimp only [powerSeriesToTruncImm] at hn
  exact hn

set_option backward.isDefEq.respectTransparency false in
/-- Lifting of a compatible family of unit morphisms `η n : unit ⟶ (coverModuleSeq sys).atLevel n`
to `SheafOfModules.unit _ ⟶ formalModule D hproj sys`. -/
def liftFormalUnitHom
    (η : ∀ n : ℕ,
      SheafOfModules.unit (constCurve D (TruncPoly k n)).toScheme.ringCatSheaf ⟶
        (coverModuleSeq sys).atLevel n)
    (hcompat : ∀ n : ℕ,
      (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
          (truncProjImm D n).toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map (η (n + 1)) ≫
        ((coverModuleSeq sys).projIso n).hom = η n) :
    { η_inf : SheafOfModules.unit (constCurve D (PowerSeries k)).toScheme.ringCatSheaf ⟶
        formalModule D hproj sys //
      ∀ n : ℕ,
        (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
            (powerSeriesToTruncImm D n).toLRSHom.toShHom).inv ≫
          (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map η_inf ≫
          (formalModulePullbackIso D hproj sys n).hom = η n } := by
  let f : ∀ n : ℕ, twistAt D hproj (TruncPoly k n) 0 ⟶ (coverModuleSeq sys).atLevel n :=
    fun n => (twistAtZeroIso D hproj (TruncPoly k n)).hom ≫ η n
  have hf : ∀ n : ℕ,
      (twistAtPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) 0).inv ≫
        (Scheme.Modules.pullback (truncProjImm D n)).map (f (n + 1)) ≫
        ((coverModuleSeq sys).projIso n).hom = f n := by
    intro n
    dsimp only [f]
    let q := truncProjImm D n
    let isoU := RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
      q.toLRSHom.toShHom
    have ht0 := twistAtZeroIso_hom_naturality D hproj (TruncPoly.proj (Nat.le_succ n))
    rw [Functor.map_comp, Category.assoc ((Scheme.Modules.pullback q).map _),
      ← Category.assoc _ ((Scheme.Modules.pullback q).map _)]
    calc ((twistAtPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) 0).inv ≫
          (Scheme.Modules.pullback q).map (twistAtZeroIso D hproj (TruncPoly k (n + 1))).hom) ≫
          (Scheme.Modules.pullback q).map (η (n + 1)) ≫ ((coverModuleSeq sys).projIso n).hom
        = (((twistAtPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) 0).inv ≫
            (Scheme.Modules.pullback q).map (twistAtZeroIso D hproj (TruncPoly k (n + 1))).hom ≫
            isoU.hom) ≫ isoU.inv) ≫ (Scheme.Modules.pullback q).map (η (n + 1)) ≫
            ((coverModuleSeq sys).projIso n).hom := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (twistAtZeroIso D hproj (TruncPoly k n)).hom ≫
            (isoU.inv ≫ (Scheme.Modules.pullback q).map (η (n + 1)) ≫
            ((coverModuleSeq sys).projIso n).hom) := by
            rw [ht0, Category.assoc]
      _ = (twistAtZeroIso D hproj (TruncPoly k n)).hom ≫ η n := by rw [hcompat n]
  obtain ⟨g_inf, hg_inf⟩ := liftFormalTwistSection_of_eq D hproj sys 0 0 neg_zero.symm f hf
  let t0 := twistAtZeroIso D hproj (PowerSeries k)
  refine ⟨t0.inv ≫ g_inf, fun n => ?_⟩
  let p_n := CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n)
  let isoU := RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
    p_n.toLRSHom.toShHom
  have ht0 := twistAtZeroIso_hom_naturality D hproj (truncToTruncPoly k n)
  have hlhs : (twistAtZeroIso D hproj (TruncPoly k n)).hom ≫ isoU.inv =
      (twistAtPullbackIso D hproj (truncToTruncPoly k n) 0).inv ≫
        (Scheme.Modules.pullback p_n).map (twistAtZeroIso D hproj (PowerSeries k)).hom := by
    dsimp only [p_n, isoU]
    rw [← ht0, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [p_n, isoU] at hlhs
  apply (Iso.cancel_iso_hom_left (twistAtZeroIso D hproj (TruncPoly k n)) _ _).mp
  dsimp only [powerSeriesToTruncImm]
  rw [← Category.assoc, hlhs]
  dsimp only [t0]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc _ ((Scheme.Modules.pullback _).map
        (twistAtZeroIso D hproj (PowerSeries k)).inv),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hg := hg_inf n
  dsimp only [powerSeriesToTruncImm, f] at hg
  exact hg

end GlobalTwistSections

section StructureUnitHelpers

open RingedSpaceModuleAdjunction Stacks.AlgebraicGeometry

/-- The structure sheaf of a scheme as an object of `X.Modules`. -/
def unitObj (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit (structureSheafRing X.toRingedSpace)

/-- The structure morphism `h^♯ : 𝒪_S ⟶ h_* 𝒪_X` in `S.Modules`. -/
def structureUnitHom {X S : Scheme.{u}} (h : X ⟶ S) :
    unitObj S ⟶ (Scheme.Modules.pushforward h).obj (unitObj X) :=
  structureSheafModuleHom h.toLRSHom.toShHom

/-- Canonical identification `h^* 𝒪_S ≅ 𝒪_X`. -/
def pullbackUnitIso {X S : Scheme.{u}} (h : X ⟶ S) :
    (Scheme.Modules.pullback h).obj (unitObj S) ≅ unitObj X :=
  modulePullbackObjUnitIso h.toLRSHom.toShHom

@[simp]
theorem pullbackUnitIso_hom {X S : Scheme.{u}} (h : X ⟶ S) :
    (pullbackUnitIso h).hom = (modulePullbackObjUnitIso h.toLRSHom.toShHom).hom :=
  rfl

@[simp]
theorem pullbackUnitIso_inv {X S : Scheme.{u}} (h : X ⟶ S) :
    (pullbackUnitIso h).inv = (modulePullbackObjUnitIso h.toLRSHom.toShHom).inv :=
  rfl

theorem homEquiv_pullbackUnitIso {X S : Scheme.{u}} (h : X ⟶ S) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ (pullbackUnitIso h).hom =
      structureUnitHom h :=
  homEquiv_modulePullbackUnitToUnit h.toLRSHom.toShHom

theorem unit_comp_map_pullbackUnitIso {X S : Scheme.{u}} (h : X ⟶ S) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app (unitObj S) ≫
        (Scheme.Modules.pushforward h).map (pullbackUnitIso h).hom =
      structureUnitHom h :=
  (Adjunction.homEquiv_unit (adj := Scheme.Modules.pullbackPushforwardAdjunction h)
      (X := unitObj S) (Y := unitObj X)
      (f := (pullbackUnitIso h).hom)).symm.trans
    (homEquiv_pullbackUnitIso h)

theorem structureUnitHom_comp {X S Z : Scheme.{u}} (h : X ⟶ S) (k : S ⟶ Z) :
    structureUnitHom (h ≫ k) =
      structureUnitHom k ≫ (Scheme.Modules.pushforward k).map (structureUnitHom h) :=
  structureSheafModuleHom_comp h.toLRSHom.toShHom k.toLRSHom.toShHom

theorem structureUnitHom_pushforwardCongr {X S : Scheme.{u}} {h₁ h₂ : X ⟶ S} (w : h₁ = h₂) :
    structureUnitHom h₁ ≫
        (Scheme.Modules.pushforwardCongr w).hom.app (unitObj X) =
      structureUnitHom h₂ := by
  subst w
  have h : (Scheme.Modules.pushforwardCongr (rfl : h₁ = h₁)).hom.app (unitObj X) = 𝟙 _ := by
    ext U
    simp
  rw [h, Category.comp_id]

theorem structureUnitHom_pushforwardSquareIso {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} (w : g' ≫ f = f' ≫ g) :
    structureUnitHom (g' ≫ f) ≫
        (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X') =
      structureUnitHom (f' ≫ g) := by
  have key : (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X') =
      (Scheme.Modules.pushforwardCongr w).hom.app (unitObj X') := by
    change 𝟙 ((Scheme.Modules.pushforward (g' ≫ f)).obj (unitObj X')) ≫
        (Scheme.Modules.pushforwardCongr w).hom.app (unitObj X') ≫
        𝟙 ((Scheme.Modules.pushforward (f' ≫ g)).obj (unitObj X')) = _
    rw [Category.id_comp, Category.comp_id]
  rw [key]
  exact structureUnitHom_pushforwardCongr w

theorem structureUnitHom_comp_pushforwardSquareIso {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} (w : g' ≫ f = f' ≫ g) :
    structureUnitHom f ≫ ((Scheme.Modules.pushforward f).map (structureUnitHom g') ≫
        (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X')) =
      structureUnitHom g ≫ (Scheme.Modules.pushforward g).map (structureUnitHom f') :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg
          (fun u => u ≫ (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X'))
          (structureUnitHom_comp g' f).symm).trans
      ((structureUnitHom_pushforwardSquareIso w).trans (structureUnitHom_comp f' g)))

theorem map_unit_comp_map_map_pullbackUnitIso {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} (w : g' ≫ f = f' ≫ g) :
    (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app (unitObj X)) ≫
        ((Scheme.Modules.pushforward f).map
            ((Scheme.Modules.pushforward g').map (pullbackUnitIso g').hom) ≫
          (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X')) =
      (Scheme.Modules.pushforward f).map (structureUnitHom g') ≫
        (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X') :=
  (Category.assoc _ _ _).symm.trans
    (congrArg
      (fun u => u ≫ (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X'))
      ((Functor.map_comp _ _ _).symm.trans
        (congrArg (fun u => (Scheme.Modules.pushforward f).map u)
          (unit_comp_map_pullbackUnitIso g'))))

theorem homEquiv_baseChangeNatTrans {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (w : g' ≫ f = f' ≫ g) (F : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        ((AffinePushforward.baseChangeNatTrans w).app F) =
      (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F) ≫
        (AffinePushforward.pushforwardSquareIso w).hom.app
          ((Scheme.Modules.pullback g').obj F) :=
  (Adjunction.homEquiv_unit (adj := Scheme.Modules.pullbackPushforwardAdjunction g)
      (f := (AffinePushforward.baseChangeNatTrans w).app F)).trans
    (AffineBaseChange.unit_comp_pushforward_baseChangeNatTrans w F)

theorem baseChangeNatTrans_structureUnitHom {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} (w : g' ≫ f = f' ≫ g) :
    (Scheme.Modules.pullback g).map (structureUnitHom f) ≫
        (AffinePushforward.baseChangeNatTrans w).app (unitObj X) ≫
          (Scheme.Modules.pushforward f').map (pullbackUnitIso g').hom =
      (pullbackUnitIso g).hom ≫ structureUnitHom f' := by
  have hnat : (AffinePushforward.pushforwardSquareIso w).hom.app
          ((Scheme.Modules.pullback g').obj (unitObj X)) ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pushforward f').map (pullbackUnitIso g').hom) =
      (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pushforward g').map (pullbackUnitIso g').hom) ≫
        (AffinePushforward.pushforwardSquareIso w).hom.app (unitObj X') :=
    ((AffinePushforward.pushforwardSquareIso w).hom.naturality
      (pullbackUnitIso g').hom).symm
  refine ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right, homEquiv_baseChangeNatTrans,
    homEquiv_pullbackUnitIso]
  exact (congrArg
        (fun z => structureUnitHom f ≫ (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app (unitObj X)) ≫ z)
        hnat).trans
    ((congrArg (fun z => structureUnitHom f ≫ z)
        (map_unit_comp_map_map_pullbackUnitIso w)).trans
      (structureUnitHom_comp_pushforwardSquareIso w))

end StructureUnitHelpers

end SimplyBranched.Deformation
