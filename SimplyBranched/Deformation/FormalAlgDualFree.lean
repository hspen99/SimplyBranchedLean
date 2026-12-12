/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgFreeSpread

/-!
# Formal module `𝒜_∞_mod`, reflexive identification, and global twist section lifting

This module constructs the formal algebraisation module `𝒜_∞_mod` over `D_∞ := constCurve D (PowerSeries k)`
from a compatible formal system `sys : CompatibleFormalSystem π`, proves its finite local freeness
of rank `π.deg`, identifies it with the lifted presentation cokernel `Ã_pr`, and establishes
lifting and uniqueness for global sections of twists `𝒜_∞_mod(m)`:

* `formalPresMap` (`d_∞`), `formalCokernel` (`Ã_pr`), `formalDualPresMap` (`e_∞`),
  `formalDualCokernel` (`B̃_pr`).
* `formalModule` (`𝒜_∞_mod := dualMod B̃_pr`), `isFiniteLocallyFreeOfRank_formalModule`, and
  `formalModulePullbackIso`.
* `formalComparison : formalCokernel D hproj sys ≅ formalModule D hproj sys`.
* `formalTwistSection_ext` and `liftFormalTwistSection` for all `m : ℤ`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

def cokernelIsoOfSquare {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞]
    {X₂ X₁ Y₂ Y₁ : 𝒞} {f : X₂ ⟶ X₁} {g : Y₂ ⟶ Y₁}
    (e₂ : Y₂ ≅ X₂) (e₁ : X₁ ≅ Y₁) (h : e₂.hom ≫ f ≫ e₁.hom = g) :
    cokernel f ≅ cokernel g where
  hom := cokernel.desc f (e₁.hom ≫ cokernel.π g) (by
    rw [← cancel_epi e₂.hom, ← Category.assoc f, ← Category.assoc, h, cokernel.condition, comp_zero])
  inv := cokernel.desc g (e₁.inv ≫ cokernel.π f) (by
    rw [← h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, cokernel.condition, comp_zero])
  hom_inv_id := by
    rw [← cancel_epi (cokernel.π f)]
    simp only [Category.assoc, cokernel.π_desc_assoc, Iso.hom_inv_id_assoc,
      cokernel.π_desc, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi (cokernel.π g)]
    simp only [Category.assoc, cokernel.π_desc_assoc, Iso.inv_hom_id_assoc,
      cokernel.π_desc, Category.comp_id]

theorem cokernelIsoOfSquare_π_hom {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞]
    {X₂ X₁ Y₂ Y₁ : 𝒞} {f : X₂ ⟶ X₁} {g : Y₂ ⟶ Y₁}
    (e₂ : Y₂ ≅ X₂) (e₁ : X₁ ≅ Y₁) (h : e₂.hom ≫ f ≫ e₁.hom = g) :
    cokernel.π f ≫ (cokernelIsoOfSquare e₂ e₁ h).hom = e₁.hom ≫ cokernel.π g :=
  cokernel.π_desc _ _ _

theorem cokernelPullbackSquare_hom_comp {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞]
    {B C₁ M : 𝒞} (p : B ⟶ C₁) {X₂ Y₂ Y₁ : 𝒞} {f' : X₂ ⟶ B} {g : Y₂ ⟶ Y₁}
    (e₂ : Y₂ ≅ X₂) (e₁ : B ≅ Y₁) (h : e₂.hom ≫ f' ≫ e₁.hom = g)
    (isoPres : C₁ ≅ cokernel f') (hπ : p ≫ isoPres.hom = cokernel.π f')
    (isoOut : cokernel g ≅ M) (q : Y₁ ⟶ M) (hq : cokernel.π g ≫ isoOut.hom = q) :
    e₁.inv ≫ p ≫ isoPres.hom ≫ (cokernelIsoOfSquare e₂ e₁ h).hom ≫ isoOut.hom = q := by
  have h1' : p ≫ isoPres.hom ≫ (cokernelIsoOfSquare e₂ e₁ h).hom = e₁.hom ≫ cokernel.π g :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hπ).trans (cokernelIsoOfSquare_π_hom e₂ e₁ h))
  calc e₁.inv ≫ p ≫ isoPres.hom ≫ (cokernelIsoOfSquare e₂ e₁ h).hom ≫ isoOut.hom
      = e₁.inv ≫ (p ≫ isoPres.hom ≫ (cokernelIsoOfSquare e₂ e₁ h).hom) ≫ isoOut.hom :=
        congrArg (e₁.inv ≫ ·) ((congrArg (p ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
    _ = e₁.inv ≫ (e₁.hom ≫ cokernel.π g) ≫ isoOut.hom := congrArg (fun x => e₁.inv ≫ x ≫ isoOut.hom) h1'
    _ = (e₁.inv ≫ e₁.hom) ≫ cokernel.π g ≫ isoOut.hom :=
        (congrArg (e₁.inv ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
    _ = cokernel.π g ≫ isoOut.hom := (congrArg (· ≫ _) e₁.inv_hom_id).trans (Category.id_comp _)
    _ = q := hq

theorem composableArrows_mk₂_exact_of_shortComplex {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞]
    {A B C : 𝒞} (α : A ⟶ B) (β : B ⟶ C) (h0 : α ≫ β = 0)
    (hE : (ShortComplex.mk α β h0).Exact) :
    (ComposableArrows.mk₂ α β).Exact := by
  change (ShortComplex.mk α β h0).toComposableArrows.Exact
  exact hE.exact_toComposableArrows

section FormalModuleConstruction

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

/-- Congruence of `pullbackDualHom` along an equality of scheme morphisms. -/
theorem pullbackDualHom_congr {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app (dualMod M) ≫ pullbackDualHom f₂ M =
      pullbackDualHom f₁ M ≫ dualMapMod ((Scheme.Modules.pullbackCongr h).inv.app M) := by
  subst h
  dsimp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app]
  rw [Category.id_comp, dualMapMod_id, Category.comp_id]

/-- The lifted presentation map `d_∞ : F₂_∞ ⟶ F₁_∞` for `coverModuleSeq sys`. -/
def formalPresMap :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    biproductMod T.r₂ (twistAt D hproj (PowerSeries k) (-T.m₂)) ⟶
      biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁)) :=
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  (liftCompatPresentationHom D hproj T.r₂ T.m₂ T.r₁ T.m₁ T.d
    (fun n => by dsimp only [presentationPullbackMap]; exact T.d_compat n)).1

/-- Pullback of `formalPresMap` along `powerSeriesToTruncImm D n` recovers `T.d n`. -/
theorem formalPresMap_pullback (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₂ (-T.m₂)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map
          (formalPresMap D hproj sys) ≫
        (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁)).hom =
      T.d n := by
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  have h := (liftCompatPresentationHom D hproj T.r₂ T.m₂ T.r₁ T.m₁ T.d
    (fun m => by dsimp only [presentationPullbackMap]; exact T.d_compat m)).2 n
  dsimp only [presentationPullbackMap, powerSeriesToTruncImm] at h ⊢
  exact h

/-- The cokernel presentation `Ã_pr := cokernel d_∞` on `D_∞`. -/
def formalCokernel : (constCurve D (PowerSeries k)).toScheme.Modules :=
  cokernel (formalPresMap D hproj sys)

/-- The lifted presentation map `e_∞ : G₂_∞ ⟶ G₁_∞` for `dualCoverModuleSeq sys`. -/
def formalDualPresMap :
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    biproductMod S.r₂ (twistAt D hproj (PowerSeries k) (-S.m₂)) ⟶
      biproductMod S.r₁ (twistAt D hproj (PowerSeries k) (-S.m₁)) :=
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  (liftCompatPresentationHom D hproj S.r₂ S.m₂ S.r₁ S.m₁ S.d
    (fun n => by dsimp only [presentationPullbackMap]; exact S.d_compat n)).1

/-- Pullback of `formalDualPresMap` along `powerSeriesToTruncImm D n` recovers `S.d n`. -/
theorem formalDualPresMap_pullback (n : ℕ) :
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₂ (-S.m₂)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map
          (formalDualPresMap D hproj sys) ≫
        (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁)).hom =
      S.d n := by
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  have h := (liftCompatPresentationHom D hproj S.r₂ S.m₂ S.r₁ S.m₁ S.d
    (fun m => by dsimp only [presentationPullbackMap]; exact S.d_compat m)).2 n
  dsimp only [presentationPullbackMap, powerSeriesToTruncImm] at h ⊢
  exact h

/-- The cokernel presentation `B̃_pr := cokernel e_∞` on `D_∞`. -/
def formalDualCokernel : (constCurve D (PowerSeries k)).toScheme.Modules :=
  cokernel (formalDualPresMap D hproj sys)

theorem cokernel_pi_comp_twistPresentationSeq_cokernelIso {r : ℕ} {G : CompatModuleSeq D r}
    (T : TwistPresentationSeq D hproj G) (n : ℕ) :
    cokernel.π (T.d n) ≫ (T.cokernelIso n).hom = T.p₁ n := by
  dsimp only [TwistPresentationSeq.cokernelIso]
  rw [Iso.trans_hom, ← Category.assoc, cokernel.π_desc]
  let SC := ShortComplex.mk (kernel.ι (T.p₁ n)) (T.p₁ n) (kernel.condition (T.p₁ n))
  have _ : Epi (T.p₁ n) := T.epi_p₁ n
  have hS : SC.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (T.p₁ n))
    inferInstance (T.epi_p₁ n)
  exact (colimit.isColimit (parallelPair (kernel.ι (T.p₁ n)) 0)).comp_coconePointUniqueUpToIso_hom
    hS.gIsCokernel WalkingParallelPair.one

/-- Mod-`t^{n+1}` identification of `formalCokernel` with `(coverModuleSeq sys).atLevel n`. -/
def formalCokernelPullbackIso (n : ℕ) :
    (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).obj (formalCokernel D hproj sys) ≅
      (coverModuleSeq sys).atLevel n :=
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  Limits.PreservesCokernel.iso
      (Scheme.Modules.pullback (powerSeriesToTruncImm D n))
      (formalPresMap D hproj sys) ≪≫
    cokernelIsoOfSquare
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₂ (-T.m₂)).symm
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁))
      (formalPresMap_pullback D hproj sys n) ≪≫ T.cokernelIso n

/-- Compatibility of `cokernel.π (formalPresMap ...)` under `formalCokernelPullbackIso`. -/
theorem formalCokernelPullbackIso_hom_comp (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map
          (cokernel.π (formalPresMap D hproj sys)) ≫
        (formalCokernelPullbackIso D hproj sys n).hom = T.p₁ n := by
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  let eT2 := twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₂ (-T.m₂)
  let eT1 := twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁)
  dsimp only [formalCokernelPullbackIso, formalCokernel, Iso.trans_hom]
  exact cokernelPullbackSquare_hom_comp _ eT2.symm eT1 (formalPresMap_pullback D hproj sys n)
    (Limits.PreservesCokernel.iso (Scheme.Modules.pullback (powerSeriesToTruncImm D n)) (formalPresMap D hproj sys))
    (Limits.PreservesCokernel.π_iso_hom _ _) (T.cokernelIso n) (T.p₁ n)
    (cokernel_pi_comp_twistPresentationSeq_cokernelIso D hproj T n)

/-- Mod-`t^{n+1}` identification of `formalDualCokernel` with `(dualCoverModuleSeq sys).atLevel n`. -/
def formalDualCokernelPullbackIso (n : ℕ) :
    (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).obj (formalDualCokernel D hproj sys) ≅
      (dualCoverModuleSeq sys).atLevel n :=
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  Limits.PreservesCokernel.iso
      (Scheme.Modules.pullback (powerSeriesToTruncImm D n))
      (formalDualPresMap D hproj sys) ≪≫
    cokernelIsoOfSquare
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₂ (-S.m₂)).symm
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁))
      (formalDualPresMap_pullback D hproj sys n) ≪≫ S.cokernelIso n

/-- Compatibility of `cokernel.π (formalDualPresMap ...)` under `formalDualCokernelPullbackIso`. -/
theorem formalDualCokernelPullbackIso_hom_comp (n : ℕ) :
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map
          (cokernel.π (formalDualPresMap D hproj sys)) ≫
        (formalDualCokernelPullbackIso D hproj sys n).hom = S.p₁ n := by
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  let eS2 := twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₂ (-S.m₂)
  let eS1 := twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁)
  dsimp only [formalDualCokernelPullbackIso, formalDualCokernel, Iso.trans_hom]
  exact cokernelPullbackSquare_hom_comp _ eS2.symm eS1 (formalDualPresMap_pullback D hproj sys n)
    (Limits.PreservesCokernel.iso (Scheme.Modules.pullback (powerSeriesToTruncImm D n)) (formalDualPresMap D hproj sys))
    (Limits.PreservesCokernel.π_iso_hom _ _) (S.cokernelIso n) (S.p₁ n)
    (cokernel_pi_comp_twistPresentationSeq_cokernelIso D hproj S n)

theorem isCoherent_cokernel_twistAtBiprod {r₂ r₁ : ℕ} {m₂ m₁ : ℤ}
    (f : biproductMod r₂ (twistAt D hproj (PowerSeries k) (-m₂)) ⟶
      biproductMod r₁ (twistAt D hproj (PowerSeries k) (-m₁))) :
    (cokernel f).IsCoherent :=
  have _ : IsLocallyNoetherian (constCurve D (PowerSeries k)).toScheme :=
    isLocallyNoetherian_constCurve_powerSeries D
  have _ : (twistAt D hproj (PowerSeries k) (-m₂)).IsCoherent :=
    isCoherent_twistAt D hproj (PowerSeries k) (-m₂)
  have _ : (twistAt D hproj (PowerSeries k) (-m₁)).IsCoherent :=
    isCoherent_twistAt D hproj (PowerSeries k) (-m₁)
  have _ : (biproductMod r₂ (twistAt D hproj (PowerSeries k) (-m₂))).IsCoherent :=
    isCoherent_biproduct_fin (twistAt D hproj (PowerSeries k) (-m₂))
  have _ : (biproductMod r₁ (twistAt D hproj (PowerSeries k) (-m₁))).IsCoherent :=
    isCoherent_biproduct_fin (twistAt D hproj (PowerSeries k) (-m₁))
  AlgebraicGeometry.CoherentAbelian.isCoherent_cokernel f

theorem isQuasicoherent_cokernel_twistAtBiprod {r₂ r₁ : ℕ} {m₂ m₁ : ℤ}
    (f : biproductMod r₂ (twistAt D hproj (PowerSeries k) (-m₂)) ⟶
      biproductMod r₁ (twistAt D hproj (PowerSeries k) (-m₁))) :
    (cokernel f).IsQuasicoherent :=
  have _ : IsLocallyNoetherian (constCurve D (PowerSeries k)).toScheme :=
    isLocallyNoetherian_constCurve_powerSeries D
  have _ : (cokernel f).IsCoherent := isCoherent_cokernel_twistAtBiprod D hproj f
  (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1

instance isQuasicoherent_formalCokernel :
    (formalCokernel D hproj sys).IsQuasicoherent :=
  isQuasicoherent_cokernel_twistAtBiprod D hproj (formalPresMap D hproj sys)

instance isCoherent_formalCokernel :
    (formalCokernel D hproj sys).IsCoherent :=
  isCoherent_cokernel_twistAtBiprod D hproj (formalPresMap D hproj sys)

instance isQuasicoherent_formalDualCokernel :
    (formalDualCokernel D hproj sys).IsQuasicoherent :=
  isQuasicoherent_cokernel_twistAtBiprod D hproj (formalDualPresMap D hproj sys)

instance isCoherent_formalDualCokernel :
    (formalDualCokernel D hproj sys).IsCoherent :=
  isCoherent_cokernel_twistAtBiprod D hproj (formalDualPresMap D hproj sys)

/-- `formalCokernel` is finite locally free of rank `π.deg` on `D_∞`. -/
theorem isFiniteLocallyFreeOfRank_formalCokernel :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (formalCokernel D hproj sys) π.deg :=
  isFiniteLocallyFreeOfRank_of_forall_pullback D (formalCokernel D hproj sys) π.deg fun n =>
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso (formalCokernelPullbackIso D hproj sys n).symm
      ((coverModuleSeq sys).rank n)

/-- `formalDualCokernel` is finite locally free of rank `π.deg` on `D_∞`. -/
theorem isFiniteLocallyFreeOfRank_formalDualCokernel :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (formalDualCokernel D hproj sys) π.deg :=
  isFiniteLocallyFreeOfRank_of_forall_pullback D (formalDualCokernel D hproj sys) π.deg fun n =>
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
      (formalDualCokernelPullbackIso D hproj sys n).symm ((dualCoverModuleSeq sys).rank n)

/-- The canonical reflexive formal algebraisation module `𝒜_∞_mod := dualMod B̃_pr` on `D_∞`. -/
def formalModule : (constCurve D (PowerSeries k)).toScheme.Modules :=
  dualMod (formalDualCokernel D hproj sys)

/-- `formalModule` is finite locally free of rank `π.deg` on `D_∞`. -/
theorem isFiniteLocallyFreeOfRank_formalModule :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (formalModule D hproj sys) π.deg :=
  isFiniteLocallyFreeOfRank_dualMod _ π.deg (isFiniteLocallyFreeOfRank_formalDualCokernel D hproj sys)

instance isCoherent_formalModule :
    (formalModule D hproj sys).IsCoherent :=
  have _ : IsLocallyNoetherian (constCurve D (PowerSeries k)).toScheme :=
    isLocallyNoetherian_constCurve_powerSeries D
  isCoherent_dualMod _ π.deg (isFiniteLocallyFreeOfRank_formalDualCokernel D hproj sys)

instance isQuasicoherent_formalModule :
    (formalModule D hproj sys).IsQuasicoherent :=
  have _ : IsLocallyNoetherian (constCurve D (PowerSeries k)).toScheme :=
    isLocallyNoetherian_constCurve_powerSeries D
  (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    (formalModule D hproj sys)).1

/-- Exactness of `0 ⟶ 𝒜_∞_mod --dualMapMod (cokernel.π e_∞)--> dualMod G₁_∞ --dualMapMod e_∞--> dualMod G₂_∞`,
expressed as a limit kernel fork. -/
def formalDualForkIsLimit :
    let q₁_inf := cokernel.π (formalDualPresMap D hproj sys)
    IsLimit (KernelFork.ofι (dualMapMod q₁_inf)
      (f := dualMapMod (formalDualPresMap D hproj sys)) (by
        rw [← dualMapMod_comp, cokernel.condition, dualMapMod_zero])) := by
  let e_inf := formalDualPresMap D hproj sys
  let q₁_inf := cokernel.π e_inf
  have he_ex : (ComposableArrows.mk₂ e_inf q₁_inf).Exact :=
    composableArrows_mk₂_exact_of_shortComplex e_inf q₁_inf (cokernel.condition e_inf)
      (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk e_inf q₁_inf (cokernel.condition e_inf))
        (cokernelIsCokernel e_inf))
  have hlex := dualMod_leftExact e_inf q₁_inf he_ex
  have hmono : Mono (dualMapMod q₁_inf) :=
    (hlex.exact 0).mono_g (Limits.IsZero.eq_zero_of_src (Limits.isZero_zero _) _)
  exact @ShortComplex.Exact.fIsKernel _ _ _ _ _ (hlex.exact 1) hmono

/-- Canonical isomorphism `(pullback (powerSeriesToTruncImm D n)).obj (formalModule ...) ≅ (coverModuleSeq sys).atLevel n`. -/
def formalModulePullbackIso (n : ℕ) :
    (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).obj (formalModule D hproj sys) ≅
      (coverModuleSeq sys).atLevel n :=
  pullbackDualIso (powerSeriesToTruncImm D n) (formalDualCokernel D hproj sys) π.deg
      (isFiniteLocallyFreeOfRank_formalDualCokernel D hproj sys) ≪≫
    dualIsoMod (formalDualCokernelPullbackIso D hproj sys n) ≪≫
    (toDoubleDualIso ((coverModuleSeq sys).atLevel n) π.deg ((coverModuleSeq sys).rank n)).symm

/-- Canonical isomorphism identifying `p_B^* (dualMod (biproductMod r (twistBase (-m))))`
with `dualMod (biproductMod r (twistAt B (-m)))`. -/
def pbDualBiprodTwistIso (r : ℕ) (m : ℤ) (B : Type u) [CommRing B] [Algebra k B] :
    (Scheme.Modules.pullback (constCurveToCurve D B)).obj
        (dualMod (biproductMod r (twistBase D hproj (-m)))) ≅
      dualMod (biproductMod r (twistAt D hproj B (-m))) :=
  pullbackDualIso (constCurveToCurve D B) (biproductMod r (twistBase D hproj (-m))) r
      (isFiniteLocallyFreeOfRank_biproduct_rank_one r _
        (isFiniteLocallyFreeOfRank_twistBase D hproj (-m))) ≪≫
    dualIsoMod (pullbackBiprodIso (constCurveToCurve D B) r (twistBase D hproj (-m)))

/-- Composition + congruence naturality for `pullbackDualHom`. -/
theorem pullbackDualHom_comp_congr {S₁ S₂ S₃ : Scheme.{u}}
    (q : S₁ ⟶ S₂) (p' : S₂ ⟶ S₃) (p : S₁ ⟶ S₃) (hcomp : q ≫ p' = p) (G_base : S₃.Modules)
    (r : ℕ) (hG_base : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} G_base r) :
    (Scheme.Modules.pullback q).map (pullbackDualHom p' G_base) ≫ pullbackDualHom q ((Scheme.Modules.pullback p').obj G_base) =
      ((Scheme.Modules.pullbackComp q p').app (dualMod G_base) ≪≫ (Scheme.Modules.pullbackCongr hcomp).app (dualMod G_base)).hom ≫
        pullbackDualHom p G_base ≫
        dualMapMod ((Scheme.Modules.pullbackComp q p').app G_base ≪≫ (Scheme.Modules.pullbackCongr hcomp).app G_base).hom := by
  have hcomp_eq := pullbackDualHom_comp q p' G_base r hG_base; have hcongr := pullbackDualHom_congr hcomp G_base
  let isoG := ((Scheme.Modules.pullbackComp q p').app (dualMod G_base) ≪≫ (Scheme.Modules.pullbackCongr hcomp).app (dualMod G_base)).hom
  have hisoG : isoG ≫ (Scheme.Modules.pullbackCongr hcomp).inv.app (dualMod G_base) = (Scheme.Modules.pullbackComp q p').hom.app (dualMod G_base) := by
    dsimp only [isoG]; rw [Iso.trans_hom, Iso.app_hom, Iso.app_hom, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hcongr'' : (Scheme.Modules.pullbackCongr hcomp).inv.app (dualMod G_base) ≫ pullbackDualHom (q ≫ p') G_base =
      pullbackDualHom p G_base ≫ dualMapMod ((Scheme.Modules.pullbackCongr hcomp).hom.app G_base) := by
    calc (Scheme.Modules.pullbackCongr hcomp).inv.app (dualMod G_base) ≫ pullbackDualHom (q ≫ p') G_base
        = (Scheme.Modules.pullbackCongr hcomp).inv.app (dualMod G_base) ≫
            (pullbackDualHom (q ≫ p') G_base ≫ dualMapMod ((Scheme.Modules.pullbackCongr hcomp).inv.app G_base)) ≫
            dualMapMod ((Scheme.Modules.pullbackCongr hcomp).hom.app G_base) := by
          rw [Category.assoc, ← dualMapMod_comp, Iso.hom_inv_id_app, dualMapMod_id, Category.comp_id]
      _ = (Scheme.Modules.pullbackCongr hcomp).inv.app (dualMod G_base) ≫
            ((Scheme.Modules.pullbackCongr hcomp).hom.app (dualMod G_base) ≫ pullbackDualHom p G_base) ≫
            dualMapMod ((Scheme.Modules.pullbackCongr hcomp).hom.app G_base) := by rw [← hcongr]
      _ = _ := by rw [← Category.assoc, Iso.inv_hom_id_app_assoc]
  have hcomp_dual : dualMapMod ((Scheme.Modules.pullbackCongr hcomp).hom.app G_base) ≫ dualMapMod ((Scheme.Modules.pullbackComp q p').hom.app G_base) =
      dualMapMod ((Scheme.Modules.pullbackComp q p').app G_base ≪≫ (Scheme.Modules.pullbackCongr hcomp).app G_base).hom := by
    rw [Iso.trans_hom, Iso.app_hom, Iso.app_hom, dualMapMod_comp]
  calc (Scheme.Modules.pullback q).map (pullbackDualHom p' G_base) ≫ pullbackDualHom q ((Scheme.Modules.pullback p').obj G_base)
      = (Scheme.Modules.pullbackComp q p').hom.app (dualMod G_base) ≫ (Scheme.Modules.pullbackComp q p').inv.app (dualMod G_base) ≫
          (Scheme.Modules.pullback q).map (pullbackDualHom p' G_base) ≫ pullbackDualHom q ((Scheme.Modules.pullback p').obj G_base) := by rw [Iso.hom_inv_id_app_assoc]
    _ = (Scheme.Modules.pullbackComp q p').hom.app (dualMod G_base) ≫ pullbackDualHom (q ≫ p') G_base ≫
          dualMapMod ((Scheme.Modules.pullbackComp q p').hom.app G_base) := by rw [hcomp_eq]
    _ = isoG ≫ ((Scheme.Modules.pullbackCongr hcomp).inv.app (dualMod G_base) ≫ pullbackDualHom (q ≫ p') G_base) ≫
          dualMapMod ((Scheme.Modules.pullbackComp q p').hom.app G_base) := by rw [← hisoG, Category.assoc, Category.assoc]
    _ = _ := by rw [hcongr'', Category.assoc, hcomp_dual]

private theorem pullbackDualHom_pbIso_naturality {S₁ S₂ S₃ : Scheme.{u}}
    (q : S₁ ⟶ S₂) (p' : S₂ ⟶ S₃) (p : S₁ ⟶ S₃) (hcomp : q ≫ p' = p) (G_base : S₃.Modules) (r : ℕ)
    (hG_base : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} G_base r) {M' : S₂.Modules} {M : S₁.Modules}
    (pb' : M' ⟶ (Scheme.Modules.pullback p').obj G_base) (pb : M ⟶ (Scheme.Modules.pullback p).obj G_base)
    (invTw : M ⟶ (Scheme.Modules.pullback q).obj M')
    (hnat : invTw ≫ (Scheme.Modules.pullback q).map pb' ≫
        ((Scheme.Modules.pullbackComp q p').app G_base ≪≫ (Scheme.Modules.pullbackCongr hcomp).app G_base).hom = pb) :
    (Scheme.Modules.pullback q).map (pullbackDualHom p' G_base ≫ dualMapMod pb') ≫ pullbackDualHom q M' ≫ dualMapMod invTw =
      ((Scheme.Modules.pullbackComp q p').app (dualMod G_base) ≪≫
        (Scheme.Modules.pullbackCongr hcomp).app (dualMod G_base)).hom ≫ pullbackDualHom p G_base ≫ dualMapMod pb := by
  let F := Scheme.Modules.pullback q
  let isoG := ((Scheme.Modules.pullbackComp q p').app (dualMod G_base) ≪≫ (Scheme.Modules.pullbackCongr hcomp).app (dualMod G_base)).hom
  let isoBase := ((Scheme.Modules.pullbackComp q p').app G_base ≪≫ (Scheme.Modules.pullbackCongr hcomp).app G_base).hom
  let lhs1 := F.map (pullbackDualHom p' G_base); let lhs2 := F.map (dualMapMod pb')
  let pbdM := pullbackDualHom q M'; let dInv := dualMapMod invTw; let dpb' := dualMapMod (F.map pb')
  have hdual_pb : dualMapMod isoBase ≫ dpb' ≫ dInv = dualMapMod pb :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dInv) (dualMapMod_comp (F.map pb') isoBase).symm).trans
      ((dualMapMod_comp invTw (F.map pb' ≫ isoBase)).symm.trans (congrArg dualMapMod hnat)))
  have hs1 : F.map (pullbackDualHom p' G_base ≫ dualMapMod pb') ≫ pbdM ≫ dInv = lhs1 ≫ (lhs2 ≫ pbdM) ≫ dInv :=
    (congrArg (· ≫ pbdM ≫ dInv) (Functor.map_comp F _ _)).trans
      ((Category.assoc lhs1 lhs2 _).trans (congrArg (lhs1 ≫ ·) (Category.assoc lhs2 pbdM dInv).symm))
  have hs2 : lhs1 ≫ (lhs2 ≫ pbdM) ≫ dInv = (lhs1 ≫ pullbackDualHom q ((Scheme.Modules.pullback p').obj G_base)) ≫ dpb' ≫ dInv :=
    (congrArg (fun x => lhs1 ≫ x ≫ dInv) (pullbackDualHom_naturality q pb')).trans
      ((congrArg (lhs1 ≫ ·) (Category.assoc _ dpb' dInv)).trans (Category.assoc lhs1 _ _).symm)
  have hs3 : (lhs1 ≫ pullbackDualHom q ((Scheme.Modules.pullback p').obj G_base)) ≫ dpb' ≫ dInv =
      isoG ≫ pullbackDualHom p G_base ≫ dualMapMod isoBase ≫ dpb' ≫ dInv :=
    (congrArg (· ≫ dpb' ≫ dInv) (pullbackDualHom_comp_congr q p' p hcomp G_base r hG_base)).trans
      ((Category.assoc isoG _ _).trans (congrArg (isoG ≫ ·) (Category.assoc _ _ _)))
  exact hs1.trans (hs2.trans (hs3.trans (congrArg (fun x => isoG ≫ pullbackDualHom p G_base ≫ x) hdual_pb)))

/-- Naturality of `pbDualBiprodTwistIso` along `CompatibleFormalSystem.constCurveProj D φ`. -/
theorem pbDualBiprodIso_naturality (r : ℕ) (m : ℤ)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) :
    (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map (pbDualBiprodTwistIso D hproj r m A').hom ≫
        pullbackDualHom (CompatibleFormalSystem.constCurveProj D φ) (biproductMod r (twistAt D hproj A' (-m))) ≫
        dualMapMod (twistAtBiprodPullbackIso D hproj φ r (-m)).inv =
      ((Scheme.Modules.pullbackComp (CompatibleFormalSystem.constCurveProj D φ) (constCurveToCurve D A')).app
          (dualMod (biproductMod r (twistBase D hproj (-m)))) ≪≫
        (Scheme.Modules.pullbackCongr (constCurveProj_comp_toCurve D φ)).app
          (dualMod (biproductMod r (twistBase D hproj (-m))))).hom ≫
        (pbDualBiprodTwistIso D hproj r m A).hom :=
  pullbackDualHom_pbIso_naturality (CompatibleFormalSystem.constCurveProj D φ)
    (constCurveToCurve D A') (constCurveToCurve D A) (constCurveProj_comp_toCurve D φ)
    (biproductMod r (twistBase D hproj (-m))) r
    (isFiniteLocallyFreeOfRank_biproduct_rank_one r _ (isFiniteLocallyFreeOfRank_twistBase D hproj (-m)))
    (pullbackBiprodTwistIso D hproj r m A').inv (pullbackBiprodTwistIso D hproj r m A).inv
    (twistAtBiprodPullbackIso D hproj φ r (-m)).inv (pullbackBiprodTwistIso_naturality D hproj r m φ)

private theorem inv_comp_eq_of_eq_comp_iso_hom {𝒞 : Type*} [Category 𝒞] {A B C D : 𝒞}
    (i : A ⟶ B) (f : B ⟶ C) (e : C ≅ D) (g : A ⟶ D) (h : i ≫ f ≫ e.hom = g) : i ≫ f = g ≫ e.inv :=
  (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) e.hom_inv_id.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) (Category.assoc _ _ _)).trans (congrArg (· ≫ e.inv) h))))

private theorem comp_functor_map_iso_natural {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    {A B C : 𝒞} {X Y W : 𝒟}
    (invT : X ⟶ F.obj A) (f : A ⟶ B) (pb' : B ⟶ C) (isoG : F.obj B ⟶ Y) (pb : Y ⟶ W)
    (tail : F.obj C ⟶ W) (hnat : F.map pb' ≫ tail = isoG ≫ pb) :
    (invT ≫ F.map f ≫ isoG) ≫ pb = invT ≫ F.map (f ≫ pb') ≫ tail :=
  (Category.assoc _ _ _).trans <| congrArg (invT ≫ ·) <|
    (Category.assoc _ _ _).trans <| (congrArg (F.map f ≫ ·) hnat.symm).trans <|
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ tail) (Functor.map_comp F f pb').symm)

private theorem biprodPullbackMap_comp_pbDualBiprodTwistIso_hom (r : ℕ) (m : ℤ) (r' : ℕ) (m' : ℤ)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A)
    (f : biproductMod r (twistAt D hproj A' (-m)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D A')).obj (dualMod (biproductMod r' (twistBase D hproj (-m'))))) :
    biprodPullbackMap D hproj r m (dualMod (biproductMod r' (twistBase D hproj (-m')))) φ f ≫
        (pbDualBiprodTwistIso D hproj r' m' A).hom =
      (twistAtBiprodPullbackIso D hproj φ r (-m)).inv ≫
        (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ)).map (f ≫ (pbDualBiprodTwistIso D hproj r' m' A').hom) ≫
        pullbackDualHom (CompatibleFormalSystem.constCurveProj D φ) (biproductMod r' (twistAt D hproj A' (-m'))) ≫
        dualMapMod (twistAtBiprodPullbackIso D hproj φ r' (-m')).inv :=
  comp_functor_map_iso_natural (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ))
    (twistAtBiprodPullbackIso D hproj φ r (-m)).inv f
    (pbDualBiprodTwistIso D hproj r' m' A').hom _ (pbDualBiprodTwistIso D hproj r' m' A).hom _
    (pbDualBiprodIso_naturality D hproj r' m' φ)

def formalComparison_u_level (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    biproductMod T.r₁ (twistAt D hproj (TruncPoly k n) (-T.m₁)) ⟶
      dualMod (biproductMod S.r₁ (twistAt D hproj (TruncPoly k n) (-S.m₁))) :=
  (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).p₁ n ≫
    toDoubleDualMod ((coverModuleSeq sys).atLevel n) ≫
    dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n)

private theorem doubleDual_pullback_level_compat
    {X Y : Scheme.{u}} (q : X ⟶ Y) (M₁ : Y.Modules) (M₀ : X.Modules) (r : ℕ)
    (hM₁ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M₁ r) (eC : (Scheme.Modules.pullback q).obj M₁ ≅ M₀)
    {T₁ S₁ : Y.Modules} {T₀ S₀ : X.Modules}
    (pT₁ : T₁ ⟶ M₁) (pT₀ : T₀ ⟶ M₀) (pS₁ : S₁ ⟶ dualMod M₁) (pS₀ : S₀ ⟶ dualMod M₀)
    (invT : T₀ ⟶ (Scheme.Modules.pullback q).obj T₁) (invS : S₀ ⟶ (Scheme.Modules.pullback q).obj S₁)
    (hT : invT ≫ (Scheme.Modules.pullback q).map pT₁ ≫ eC.hom = pT₀)
    (hS : invS ≫ (Scheme.Modules.pullback q).map pS₁ ≫ (pullbackDualIso q M₁ r hM₁ ≪≫ dualIsoMod eC).hom = pS₀) :
    invT ≫ (Scheme.Modules.pullback q).map (pT₁ ≫ toDoubleDualMod M₁ ≫ dualMapMod pS₁) ≫
        pullbackDualHom q S₁ ≫ dualMapMod invS = pT₀ ≫ toDoubleDualMod M₀ ≫ dualMapMod pS₀ := by
  let F := Scheme.Modules.pullback q; let ePD := pullbackDualIso q M₁ r hM₁; let eD := ePD ≪≫ dualIsoMod eC
  have hT' := inv_comp_eq_of_eq_comp_iso_hom invT (F.map pT₁) eC pT₀ hT
  have hS'' := inv_comp_eq_of_eq_comp_iso_hom invS (F.map pS₁) eD pS₀ hS
  have hS' : dualMapMod (F.map pS₁) ≫ dualMapMod invS = dualMapMod eD.inv ≫ dualMapMod pS₀ :=
    (dualMapMod_comp invS _).symm.trans ((congrArg dualMapMod hS'').trans (dualMapMod_comp pS₀ eD.inv))
  have hdd_dual : dualMapMod eD.inv = dualMapMod ePD.inv ≫ dualMapMod (dualMapMod eC.hom) :=
    (congrArg dualMapMod (rfl : eD.inv = dualMapMod eC.hom ≫ ePD.inv)).trans (dualMapMod_comp (dualMapMod eC.hom) ePD.inv)
  let m₁ := F.map (toDoubleDualMod M₁); let m₂ := pullbackDualHom q (dualMod M₁)
  let mapT := F.map pT₁; let mapS := F.map (dualMapMod pS₁); let mapS' := dualMapMod (F.map pS₁)
  let tail0 := pullbackDualHom q S₁ ≫ dualMapMod invS
  have hDD : eC.inv ≫ m₁ ≫ m₂ ≫ dualMapMod eD.inv = toDoubleDualMod M₀ :=
    (congrArg (fun k => eC.inv ≫ m₁ ≫ m₂ ≫ k) hdd_dual).trans
      ((congrArg (eC.inv ≫ ·) ((congrArg (m₁ ≫ ·) (Category.assoc m₂ (dualMapMod ePD.inv) (dualMapMod (dualMapMod eC.hom))).symm).trans
        (Category.assoc m₁ (m₂ ≫ dualMapMod ePD.inv) (dualMapMod (dualMapMod eC.hom))).symm)).trans
      ((congrArg (fun k => eC.inv ≫ k ≫ dualMapMod (dualMapMod eC.hom)) (pullback_toDoubleDualMod q M₁ r hM₁)).trans
      ((congrArg (eC.inv ≫ ·) (toDoubleDualMod_naturality eC.hom).symm).trans
        ((Category.assoc eC.inv eC.hom (toDoubleDualMod M₀)).symm.trans ((congrArg (· ≫ toDoubleDualMod M₀) eC.inv_hom_id).trans (Category.id_comp _))))))
  have hs0 : invT ≫ F.map (pT₁ ≫ toDoubleDualMod M₁ ≫ dualMapMod pS₁) ≫ tail0 = invT ≫ mapT ≫ m₁ ≫ mapS ≫ tail0 :=
    congrArg (invT ≫ ·) ((congrArg (· ≫ tail0) ((Functor.map_comp F pT₁ (toDoubleDualMod M₁ ≫ dualMapMod pS₁)).trans
      (congrArg (mapT ≫ ·) (Functor.map_comp F (toDoubleDualMod M₁) (dualMapMod pS₁))))).trans
      ((Category.assoc mapT (m₁ ≫ mapS) tail0).trans (congrArg (mapT ≫ ·) (Category.assoc m₁ mapS tail0))))
  have hs1 : invT ≫ mapT ≫ m₁ ≫ mapS ≫ pullbackDualHom q S₁ ≫ dualMapMod invS = (pT₀ ≫ eC.inv) ≫ m₁ ≫ (m₂ ≫ mapS') ≫ dualMapMod invS :=
    (congrArg (fun k => invT ≫ mapT ≫ m₁ ≫ k) ((Category.assoc mapS (pullbackDualHom q S₁) (dualMapMod invS)).symm.trans
      (congrArg (· ≫ dualMapMod invS) (pullbackDualHom_naturality q pS₁)))).trans ((Category.assoc invT mapT _).symm.trans (congrArg (· ≫ _) hT'))
  have hs2 : (pT₀ ≫ eC.inv) ≫ m₁ ≫ (m₂ ≫ mapS') ≫ dualMapMod invS = pT₀ ≫ (eC.inv ≫ m₁ ≫ m₂ ≫ dualMapMod eD.inv) ≫ dualMapMod pS₀ :=
    (Category.assoc pT₀ eC.inv _).trans (congrArg (pT₀ ≫ ·) ((congrArg (fun k => eC.inv ≫ m₁ ≫ k)
      ((Category.assoc m₂ mapS' (dualMapMod invS)).trans (congrArg (m₂ ≫ ·) hS'))).trans
      ((congrArg (fun k => eC.inv ≫ m₁ ≫ k) (Category.assoc m₂ (dualMapMod eD.inv) (dualMapMod pS₀)).symm).trans
      ((congrArg (eC.inv ≫ ·) (Category.assoc m₁ _ (dualMapMod pS₀)).symm).trans (Category.assoc eC.inv _ _).symm))))
  exact hs0.trans (hs1.trans (hs2.trans (congrArg (fun k => pT₀ ≫ k ≫ dualMapMod pS₀) hDD)))

private theorem formalComparison_u_level_compat (n : ℕ) :
    let q := CompatibleFormalSystem.constCurveProj D (TruncPoly.proj (Nat.le_succ n))
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    let invT := (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) T.r₁ (-T.m₁)).inv
    let invS := (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) S.r₁ (-S.m₁)).inv
    invT ≫ (Scheme.Modules.pullback q).map (formalComparison_u_level D hproj sys (n + 1)) ≫
        pullbackDualHom q (biproductMod S.r₁ (twistAt D hproj (TruncPoly k (n + 1)) (-S.m₁))) ≫
        dualMapMod invS = formalComparison_u_level D hproj sys n := by
  dsimp only [formalComparison_u_level]
  exact doubleDual_pullback_level_compat _ _ _ π.deg ((coverModuleSeq sys).rank (n + 1)) ((coverModuleSeq sys).projIso n)
    ((liftTwistPresentationSeq D hproj (coverModuleSeq sys)).p₁ (n + 1))
    ((liftTwistPresentationSeq D hproj (coverModuleSeq sys)).p₁ n)
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ (n + 1))
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n)
    _ _
    ((liftTwistPresentationSeq D hproj (coverModuleSeq sys)).p₁_compat n)
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁_compat n)

theorem formalComparison_v_compat (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    let dualG₁ := dualMod (biproductMod S.r₁ (twistBase D hproj (-S.m₁)))
    biprodPullbackMap D hproj T.r₁ T.m₁ dualG₁ (TruncPoly.proj (Nat.le_succ n))
        (formalComparison_u_level D hproj sys (n + 1) ≫ (pbDualBiprodTwistIso D hproj S.r₁ S.m₁ (TruncPoly k (n + 1))).inv) =
      formalComparison_u_level D hproj sys n ≫ (pbDualBiprodTwistIso D hproj S.r₁ S.m₁ (TruncPoly k n)).inv := by
  dsimp only
  refine (cancel_mono (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k n)).hom).mp ?_
  have hRHS : (formalComparison_u_level D hproj sys n ≫ (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁ (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k n)).inv) ≫
      (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k n)).hom = formalComparison_u_level D hproj sys n :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pbDualBiprodTwistIso _ _ _ _ _).inv_hom_id).trans (Category.comp_id _))
  have hLHS1 := biprodPullbackMap_comp_pbDualBiprodTwistIso_hom D hproj
    (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).r₁ (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).m₁
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁ (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
    (TruncPoly.proj (Nat.le_succ n)) (formalComparison_u_level D hproj sys (n + 1) ≫
      (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k (n + 1))).inv)
  have h_inv_hom : (formalComparison_u_level D hproj sys (n + 1) ≫ (pbDualBiprodTwistIso D hproj
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁ (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k (n + 1))).inv) ≫
      (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k (n + 1))).hom = formalComparison_u_level D hproj sys (n + 1) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pbDualBiprodTwistIso _ _ _ _ _).inv_hom_id).trans (Category.comp_id _))
  have hLHS2 := congrArg (fun x =>
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n))
      (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).r₁ (-(liftTwistPresentationSeq D hproj (coverModuleSeq sys)).m₁)).inv ≫
    (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D (TruncPoly.proj (Nat.le_succ n)))).map x ≫
    pullbackDualHom (CompatibleFormalSystem.constCurveProj D (TruncPoly.proj (Nat.le_succ n))) (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (twistAt D hproj (TruncPoly k (n + 1)) (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))) ≫
    dualMapMod (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n))
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁ (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)).inv) h_inv_hom
  exact hLHS1.trans (hLHS2.trans ((formalComparison_u_level_compat D hproj sys n).trans hRHS.symm))

theorem isFiniteLocallyFree_dualBiprodTwist (r : ℕ) (m : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (dualMod (biproductMod r (twistBase D hproj (-m)))) :=
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  isFiniteLocallyFree_of_rank _ r (isFiniteLocallyFreeOfRank_dualMod _ r
    (isFiniteLocallyFreeOfRank_biproduct_rank_one r _ (isFiniteLocallyFreeOfRank_twistBase D hproj (-m))))

theorem isQuasicoherent_dualBiprodTwist (r : ℕ) (m : ℤ) :
    (dualMod (biproductMod r (twistBase D hproj (-m)))).IsQuasicoherent :=
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  have _ : (dualMod (biproductMod r (twistBase D hproj (-m)))).IsCoherent :=
    isCoherent_dualMod _ r (isFiniteLocallyFreeOfRank_biproduct_rank_one r _ (isFiniteLocallyFreeOfRank_twistBase D hproj (-m)))
  (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1

def formalComparison_v_data :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    let dualG₁ := dualMod (biproductMod S.r₁ (twistBase D hproj (-S.m₁)))
    { v_inf : biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁)) ⟶
        (Scheme.Modules.pullback (constCurveToCurve D (PowerSeries k))).obj dualG₁ //
      ∀ n : ℕ, biprodPullbackMap D hproj T.r₁ T.m₁ dualG₁ (truncToTruncPoly k n) v_inf =
        formalComparison_u_level D hproj sys n ≫ (pbDualBiprodTwistIso D hproj S.r₁ S.m₁ (TruncPoly k n)).inv } :=
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  let dualG₁ := dualMod (biproductMod S.r₁ (twistBase D hproj (-S.m₁)))
  have _ : dualG₁.IsQuasicoherent := isQuasicoherent_dualBiprodTwist D hproj S.r₁ S.m₁
  liftCompatBiprodHom D hproj T.r₁ T.m₁ dualG₁ (isFiniteLocallyFree_dualBiprodTwist D hproj S.r₁ S.m₁)
    (fun n => formalComparison_u_level D hproj sys n ≫ (pbDualBiprodTwistIso D hproj S.r₁ S.m₁ (TruncPoly k n)).inv)
    (formalComparison_v_compat D hproj sys)

def formalComparison_v_inf :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁)) ⟶
      (Scheme.Modules.pullback (constCurveToCurve D (PowerSeries k))).obj
        (dualMod (biproductMod S.r₁ (twistBase D hproj (-S.m₁)))) :=
  (formalComparison_v_data D hproj sys).1

theorem formalComparison_v_inf_compat (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    biprodPullbackMap D hproj T.r₁ T.m₁ (dualMod (biproductMod S.r₁ (twistBase D hproj (-S.m₁))))
        (truncToTruncPoly k n) (formalComparison_v_inf D hproj sys) =
      formalComparison_u_level D hproj sys n ≫ (pbDualBiprodTwistIso D hproj S.r₁ S.m₁ (TruncPoly k n)).inv :=
  (formalComparison_v_data D hproj sys).2 n

def formalComparison_u_inf :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁)) ⟶
      dualMod (biproductMod S.r₁ (twistAt D hproj (PowerSeries k) (-S.m₁))) :=
  formalComparison_v_inf D hproj sys ≫
    (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (PowerSeries k)).hom

theorem formalComparison_u_inf_compat (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁)).inv ≫
        (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map
          (formalComparison_u_inf D hproj sys) ≫
        pullbackDualHom (powerSeriesToTruncImm D n)
          (biproductMod S.r₁ (twistAt D hproj (PowerSeries k) (-S.m₁))) ≫
        dualMapMod (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁)).inv =
      formalComparison_u_level D hproj sys n := by
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  have hv_n := formalComparison_v_inf_compat D hproj sys n
  dsimp only [biprodPullbackMap] at hv_n
  dsimp only at hv_n ⊢
  dsimp only [formalComparison_u_inf, powerSeriesToTruncImm]
  have hpb := pbDualBiprodIso_naturality D hproj
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
    (truncToTruncPoly k n)
  rw [Functor.map_comp, Category.assoc, hpb,
    ← Category.assoc _ _ ((pbDualBiprodTwistIso D hproj _ _ (TruncPoly k n)).hom),
    ← Category.assoc, hv_n, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem formalComparison_d_comp_u_level (n : ℕ) :
    (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).d n ≫
      formalComparison_u_level D hproj sys n = 0 := by
  have h1 : (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).d n ≫
      (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).p₁ n = 0 := by
    dsimp only [TwistPresentationSeq.d]
    rw [Category.assoc, kernel.condition, comp_zero]
  dsimp only [formalComparison_u_level]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans zero_comp)

private theorem biprodPullbackMap_zero_comp_hom (r : ℕ) (m : ℤ) (r' : ℕ) (m' : ℤ)
    {A' A : Type u} [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] (φ : A' →ₐ[k] A) :
    biprodPullbackMap D hproj r m (dualMod (biproductMod r' (twistBase D hproj (-m')))) φ 0 ≫
        (pbDualBiprodTwistIso D hproj r' m' A).hom = 0 :=
  (congrArg (· ≫ _) (by dsimp only [biprodPullbackMap]; rw [Functor.map_zero, zero_comp, comp_zero])).trans zero_comp

private theorem map_comp_assoc_zero_of_left {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [HasZeroMorphisms 𝒞]
    [HasZeroMorphisms 𝒟] (F : 𝒞 ⥤ 𝒟) {A B C D : 𝒞} {X₀ X₁ Y : 𝒟}
    (invT₂ : X₀ ⟶ F.obj A) (eT₁ : F.obj B ≅ X₁) (d_inf : A ⟶ B) (v_inf : B ⟶ C) (pb_hom : C ⟶ D)
    (tail : F.obj D ⟶ Y) (d_n : X₀ ⟶ X₁) (u_n : X₁ ⟶ Y)
    (hfd : invT₂ ≫ F.map d_inf ≫ eT₁.hom = d_n) (huc : eT₁.inv ≫ F.map (v_inf ≫ pb_hom) ≫ tail = u_n)
    (hdu : d_n ≫ u_n = 0) : invT₂ ≫ F.map ((d_inf ≫ v_inf) ≫ pb_hom) ≫ tail = 0 :=
  (congrArg (fun x => invT₂ ≫ x ≫ tail) ((congrArg F.map (Category.assoc _ _ _)).trans
    (Functor.map_comp F d_inf (v_inf ≫ pb_hom)))).trans <|
  (congrArg (invT₂ ≫ ·) (Category.assoc _ _ _)).trans <|
  (Category.assoc _ _ _).symm.trans <|
  (congrArg (· ≫ (F.map (v_inf ≫ pb_hom) ≫ tail)) (inv_comp_eq_of_eq_comp_iso_hom invT₂ (F.map d_inf) eT₁ d_n hfd)).trans <|
  (Category.assoc _ _ _).trans <| (congrArg (d_n ≫ ·) huc).trans hdu

theorem formalComparison_d_comp_u_inf :
    formalPresMap D hproj sys ≫ formalComparison_u_inf D hproj sys = 0 := by
  have heq_v : formalPresMap D hproj sys ≫ formalComparison_v_inf D hproj sys = 0 := by
    have _ : (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (twistBase D hproj (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)))).IsQuasicoherent :=
      isQuasicoherent_dualBiprodTwist D hproj
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
    refine eq_of_forall_pullback_powerSeriesToTruncImm_eq D hproj
      (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).r₂
      (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).m₂
      (dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (twistBase D hproj (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))))
      (isFiniteLocallyFree_dualBiprodTwist D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁) fun n => ?_
    refine (cancel_mono (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (TruncPoly k n)).hom).mp ?_
    have h1 := biprodPullbackMap_comp_pbDualBiprodTwistIso_hom D hproj
      (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).r₂ (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).m₂
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁ (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁
      (truncToTruncPoly k n) (formalPresMap D hproj sys ≫ formalComparison_v_inf D hproj sys)
    have hfd := formalPresMap_pullback D hproj sys n; have huc := formalComparison_u_inf_compat D hproj sys n
    dsimp only [powerSeriesToTruncImm] at hfd; dsimp only [powerSeriesToTruncImm, formalComparison_u_inf] at huc
    exact h1.trans ((map_comp_assoc_zero_of_left
      (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n)))
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).r₂
        (-(liftTwistPresentationSeq D hproj (coverModuleSeq sys)).m₂)).inv
      (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).r₁
        (-(liftTwistPresentationSeq D hproj (coverModuleSeq sys)).m₁))
      (formalPresMap D hproj sys) (formalComparison_v_inf D hproj sys)
      (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁ (PowerSeries k)).hom
      (pullbackDualHom (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
        (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
          (twistAt D hproj (PowerSeries k) (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))) ≫
        dualMapMod (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n)
          (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁ (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁)).inv)
      ((liftTwistPresentationSeq D hproj (coverModuleSeq sys)).d n)
      (formalComparison_u_level D hproj sys n) hfd huc (formalComparison_d_comp_u_level D hproj sys n)).trans
      (biprodPullbackMap_zero_comp_hom D hproj _ _ _ _ _).symm)
  dsimp only [formalComparison_u_inf]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) heq_v).trans zero_comp)

theorem formalComparison_u_level_comp_e (n : ℕ) :
    formalComparison_u_level D hproj sys n ≫ dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).d n) = 0 := by
  have h0 : dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).p₁ n) ≫
      dualMapMod ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).d n) = 0 := by
    rw [← dualMapMod_comp, TwistPresentationSeq.d, Category.assoc, kernel.condition, comp_zero, dualMapMod_zero]
  dsimp only [formalComparison_u_level]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h0).trans comp_zero))).trans comp_zero)

private theorem pullback_comp_dual_zero_of_right {X Y : Scheme.{u}} (q : X ⟶ Y)
    {T₁ S₁ S₂ C : Y.Modules} {T₀ S₁' S₂' : X.Modules}
    (invT₁ : T₀ ⟶ (Scheme.Modules.pullback q).obj T₁)
    (eS₁ : (Scheme.Modules.pullback q).obj S₁ ≅ S₁') (invS₂ : S₂' ⟶ (Scheme.Modules.pullback q).obj S₂)
    (u_inf : T₁ ⟶ dualMod S₁) (e_inf : S₂ ⟶ S₁) (pb : C ≅ dualMod S₂)
    (d_n : S₂' ⟶ S₁') (u_n : T₀ ⟶ dualMod S₁')
    (hse : invS₂ ≫ (Scheme.Modules.pullback q).map e_inf ≫ eS₁.hom = d_n)
    (huc : invT₁ ≫ (Scheme.Modules.pullback q).map u_inf ≫ pullbackDualHom q S₁ ≫ dualMapMod eS₁.inv = u_n)
    (hue : u_n ≫ dualMapMod d_n = 0) :
    invT₁ ≫ (Scheme.Modules.pullback q).map ((u_inf ≫ dualMapMod e_inf ≫ pb.inv) ≫ pb.hom) ≫
        pullbackDualHom q S₂ ≫ dualMapMod invS₂ = 0 := by
  let F := Scheme.Modules.pullback q; let pbd₁ := pullbackDualHom q S₁; let pbd₂ := pullbackDualHom q S₂
  let tail₁ := pbd₁ ≫ dualMapMod eS₁.inv; let tail₂ := pbd₂ ≫ dualMapMod invS₂
  have h_inv : (u_inf ≫ dualMapMod e_inf ≫ pb.inv) ≫ pb.hom = u_inf ≫ dualMapMod e_inf :=
    (Category.assoc _ _ _).trans (congrArg (u_inf ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (dualMapMod e_inf ≫ ·) pb.inv_hom_id).trans (Category.comp_id _))))
  have hse' := inv_comp_eq_of_eq_comp_iso_hom invS₂ (F.map e_inf) eS₁ d_n hse
  have hse_dual : dualMapMod (F.map e_inf) ≫ dualMapMod invS₂ = dualMapMod eS₁.inv ≫ dualMapMod d_n :=
    (dualMapMod_comp invS₂ (F.map e_inf)).symm.trans ((congrArg dualMapMod hse').trans (dualMapMod_comp d_n eS₁.inv))
  have hnat : F.map (dualMapMod e_inf) ≫ tail₂ = tail₁ ≫ dualMapMod d_n :=
    (Category.assoc (F.map (dualMapMod e_inf)) pbd₂ (dualMapMod invS₂)).symm.trans <|
      (congrArg (· ≫ dualMapMod invS₂) (pullbackDualHom_naturality q e_inf)).trans <|
      (Category.assoc pbd₁ (dualMapMod (F.map e_inf)) (dualMapMod invS₂)).trans <|
      (congrArg (pbd₁ ≫ ·) hse_dual).trans (Category.assoc pbd₁ (dualMapMod eS₁.inv) (dualMapMod d_n)).symm
  exact (congrArg (fun x => invT₁ ≫ F.map x ≫ tail₂) h_inv).trans <|
    (congrArg (fun x => invT₁ ≫ x ≫ tail₂) (Functor.map_comp F u_inf (dualMapMod e_inf))).trans <|
    (congrArg (invT₁ ≫ ·) (Category.assoc (F.map u_inf) (F.map (dualMapMod e_inf)) tail₂)).trans <|
    (congrArg (fun x => invT₁ ≫ F.map u_inf ≫ x) hnat).trans <|
    (congrArg (invT₁ ≫ ·) (Category.assoc (F.map u_inf) tail₁ (dualMapMod d_n)).symm).trans <|
    (Category.assoc invT₁ (F.map u_inf ≫ tail₁) (dualMapMod d_n)).symm.trans <| (congrArg (· ≫ dualMapMod d_n) huc).trans hue

theorem formalComparison_u_inf_comp_e_level (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    let dualG₂ := dualMod (biproductMod S.r₂ (twistBase D hproj (-S.m₂)))
    let pbDual₂ (A : Type u) [CommRing A] [Algebra k A] := pbDualBiprodTwistIso D hproj S.r₂ S.m₂ A
    biprodPullbackMap D hproj T.r₁ T.m₁ dualG₂ (truncToTruncPoly k n)
        (formalComparison_u_inf D hproj sys ≫ dualMapMod (formalDualPresMap D hproj sys) ≫ (pbDual₂ (PowerSeries k)).inv) =
      biprodPullbackMap D hproj T.r₁ T.m₁ dualG₂ (truncToTruncPoly k n) 0 := by
  dsimp only
  refine (cancel_mono (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂ (TruncPoly k n)).hom).mp ?_
  have h1 := biprodPullbackMap_comp_pbDualBiprodTwistIso_hom D hproj
    (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).r₁ (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).m₁
    (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂ (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂
    (truncToTruncPoly k n) (formalComparison_u_inf D hproj sys ≫ dualMapMod (formalDualPresMap D hproj sys) ≫
      (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
        (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂ (PowerSeries k)).inv)
  have hse := formalDualPresMap_pullback D hproj sys n; have huc := formalComparison_u_inf_compat D hproj sys n
  dsimp only [powerSeriesToTruncImm] at hse huc
  exact h1.trans ((pullback_comp_dual_zero_of_right
    (CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k n))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).r₁
      (-(liftTwistPresentationSeq D hproj (coverModuleSeq sys)).m₁)).inv
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
      (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))
    (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
      (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂)).inv
    (formalComparison_u_inf D hproj sys) (formalDualPresMap D hproj sys)
    (pbDualBiprodTwistIso D hproj (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₂
      (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₂ (PowerSeries k))
    ((liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).d n)
    (formalComparison_u_level D hproj sys n) hse huc (formalComparison_u_level_comp_e D hproj sys n)).trans
    (biprodPullbackMap_zero_comp_hom D hproj _ _ _ _ _).symm)

theorem formalComparison_u_inf_comp_e :
    formalComparison_u_inf D hproj sys ≫ dualMapMod (formalDualPresMap D hproj sys) = 0 := by
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  let dualG₂ := dualMod (biproductMod S.r₂ (twistBase D hproj (-S.m₂)))
  have _ : dualG₂.IsQuasicoherent := isQuasicoherent_dualBiprodTwist D hproj S.r₂ S.m₂
  let pbDual₂ (A : Type u) [CommRing A] [Algebra k A] := pbDualBiprodTwistIso D hproj S.r₂ S.m₂ A
  have heq_w : formalComparison_u_inf D hproj sys ≫ dualMapMod (formalDualPresMap D hproj sys) ≫
      (pbDual₂ (PowerSeries k)).inv = 0 :=
    eq_of_forall_pullback_powerSeriesToTruncImm_eq D hproj T.r₁ T.m₁ dualG₂
      (isFiniteLocallyFree_dualBiprodTwist D hproj S.r₂ S.m₂) (formalComparison_u_inf_comp_e_level D hproj sys)
  exact (cancel_mono (pbDual₂ (PowerSeries k)).inv).mp (by rw [Category.assoc, heq_w, zero_comp])

def formalComparison_u'_inf :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    biproductMod T.r₁ (twistAt D hproj (PowerSeries k) (-T.m₁)) ⟶ formalModule D hproj sys :=
  (formalDualForkIsLimit D hproj sys).lift (KernelFork.ofι (formalComparison_u_inf D hproj sys)
    (f := dualMapMod (formalDualPresMap D hproj sys)) (formalComparison_u_inf_comp_e D hproj sys))

theorem formalComparison_u'_inf_fac :
    formalComparison_u'_inf D hproj sys ≫ dualMapMod (cokernel.π (formalDualPresMap D hproj sys)) =
    formalComparison_u_inf D hproj sys :=
  (formalDualForkIsLimit D hproj sys).fac _ WalkingParallelPair.zero

def formalComparisonHom : formalCokernel D hproj sys ⟶ formalModule D hproj sys :=
  let e_inf := formalDualPresMap D hproj sys; let q₁_inf := cokernel.π e_inf
  let dq : formalModule D hproj sys ⟶
      dualMod (biproductMod (liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).r₁
        (twistAt D hproj (PowerSeries k) (-(liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)).m₁))) := dualMapMod q₁_inf
  have hu'_fac : formalComparison_u'_inf D hproj sys ≫ dq = formalComparison_u_inf D hproj sys := formalComparison_u'_inf_fac D hproj sys
  have hmono_q : Mono dq := by
    have he_ex : (ComposableArrows.mk₂ e_inf q₁_inf).Exact :=
      composableArrows_mk₂_exact_of_shortComplex e_inf q₁_inf (cokernel.condition e_inf)
        (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk e_inf q₁_inf (cokernel.condition e_inf)) (cokernelIsCokernel e_inf))
    exact ((dualMod_leftExact e_inf q₁_inf he_ex).exact 0).mono_g (Limits.IsZero.eq_zero_of_src (Limits.isZero_zero _) _)
  have hd_u' : formalPresMap D hproj sys ≫ formalComparison_u'_inf D hproj sys = 0 := by
    rw [← cancel_mono dq, Category.assoc, hu'_fac, formalComparison_d_comp_u_inf D hproj sys, zero_comp]
  cokernel.desc (formalPresMap D hproj sys) (formalComparison_u'_inf D hproj sys) hd_u'

def formalComparison_r_n (n : ℕ) :
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).obj (formalModule D hproj sys) ⟶
      dualMod (biproductMod S.r₁ (twistAt D hproj (TruncPoly k n) (-S.m₁))) :=
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys); let q_n := powerSeriesToTruncImm D n
  (pullbackDualIso q_n (formalDualCokernel D hproj sys) π.deg (isFiniteLocallyFreeOfRank_formalDualCokernel D hproj sys)).hom ≫
    dualMapMod (formalDualCokernelPullbackIso D hproj sys n).inv ≫ dualMapMod (S.p₁ n)

theorem formalComparisonHom_pullback_RHS_eq (n : ℕ) :
    let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
    T.p₁ n ≫ (formalModulePullbackIso D hproj sys n).inv ≫ formalComparison_r_n D hproj sys n =
      formalComparison_u_level D hproj sys n := by
  let q_n := powerSeriesToTruncImm D n; let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  let e₁ := pullbackDualIso q_n (formalDualCokernel D hproj sys) π.deg (isFiniteLocallyFreeOfRank_formalDualCokernel D hproj sys)
  let e_fc := formalDualCokernelPullbackIso D hproj sys n; let ddu := toDoubleDualMod ((coverModuleSeq sys).atLevel n)
  dsimp only [formalModulePullbackIso, formalComparison_r_n, formalComparison_u_level, dualIsoMod]
  change T.p₁ n ≫ ((ddu ≫ dualMapMod e_fc.hom) ≫ e₁.inv) ≫ (e₁.hom ≫ dualMapMod e_fc.inv ≫ dualMapMod (S.p₁ n)) =
    T.p₁ n ≫ ddu ≫ dualMapMod (S.p₁ n)
  have hc1 : e₁.inv ≫ (e₁.hom ≫ dualMapMod e_fc.inv ≫ dualMapMod (S.p₁ n)) = dualMapMod e_fc.inv ≫ dualMapMod (S.p₁ n) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁.inv_hom_id).trans (Category.id_comp _))
  have hc2 : dualMapMod e_fc.hom ≫ (dualMapMod e_fc.inv ≫ dualMapMod (S.p₁ n)) = dualMapMod (S.p₁ n) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dualMapMod (S.p₁ n)) ((dualMapMod_comp e_fc.inv e_fc.hom).symm.trans
      ((congrArg dualMapMod e_fc.inv_hom_id).trans (dualMapMod_id _)))).trans (Category.id_comp _))
  exact congrArg (T.p₁ n ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc1).trans ((Category.assoc _ _ _).trans (congrArg (ddu ≫ ·) hc2))))

theorem formalComparisonHom_pullback_LHS_right (n : ℕ) :
    let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
    let q_n := powerSeriesToTruncImm D n
    (Scheme.Modules.pullback q_n).map (formalComparisonHom D hproj sys) ≫
        formalComparison_r_n D hproj sys n =
      (Scheme.Modules.pullback q_n).map (formalComparisonHom D hproj sys ≫
          dualMapMod (cokernel.π (formalDualPresMap D hproj sys))) ≫
        pullbackDualHom q_n (biproductMod S.r₁ (twistAt D hproj (PowerSeries k) (-S.m₁))) ≫
        dualMapMod (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁)).inv := by
  let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  let q_n := powerSeriesToTruncImm D n
  let Φ_inf_hom := formalComparisonHom D hproj sys
  let invS₁ := (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁)).inv
  let mapπ_dual := (Scheme.Modules.pullback q_n).map (cokernel.π (formalDualPresMap D hproj sys))
  let e_fc := formalDualCokernelPullbackIso D hproj sys n
  let dq : formalModule D hproj sys ⟶ dualMod (biproductMod S.r₁ (twistAt D hproj (PowerSeries k) (-S.m₁))) :=
    dualMapMod (cokernel.π (formalDualPresMap D hproj sys))
  let pbd : (Scheme.Modules.pullback q_n).obj (formalModule D hproj sys) ⟶
      dualMod ((Scheme.Modules.pullback q_n).obj (formalDualCokernel D hproj sys)) := pullbackDualHom q_n (formalDualCokernel D hproj sys)
  have h_dual_lhs : S.p₁ n ≫ e_fc.inv = invS₁ ≫ mapπ_dual :=
    (inv_comp_eq_of_eq_comp_iso_hom invS₁ mapπ_dual e_fc (S.p₁ n) (formalDualCokernelPullbackIso_hom_comp D hproj sys n)).symm
  have h_dual_inv : dualMapMod e_fc.inv ≫ dualMapMod (S.p₁ n) = dualMapMod mapπ_dual ≫ dualMapMod invS₁ :=
    (dualMapMod_comp _ _).symm.trans ((congrArg dualMapMod h_dual_lhs).trans (dualMapMod_comp _ _))
  have hnat : pbd ≫ dualMapMod mapπ_dual = (Scheme.Modules.pullback q_n).map dq ≫ pullbackDualHom q_n _ :=
    (pullbackDualHom_naturality q_n (cokernel.π (formalDualPresMap D hproj sys))).symm
  dsimp only [formalComparison_r_n, pullbackDualIso, asIso_hom]
  calc (Scheme.Modules.pullback q_n).map Φ_inf_hom ≫ pbd ≫ dualMapMod e_fc.inv ≫ dualMapMod (S.p₁ n)
      = (Scheme.Modules.pullback q_n).map Φ_inf_hom ≫ (pbd ≫ dualMapMod mapπ_dual) ≫ dualMapMod invS₁ :=
        congrArg ((Scheme.Modules.pullback q_n).map Φ_inf_hom ≫ ·) ((congrArg (pbd ≫ ·) h_dual_inv).trans (Category.assoc _ _ _).symm)
    _ = (Scheme.Modules.pullback q_n).map Φ_inf_hom ≫ ((Scheme.Modules.pullback q_n).map dq ≫ pullbackDualHom q_n _) ≫ dualMapMod invS₁ :=
        congrArg (fun k => (Scheme.Modules.pullback q_n).map Φ_inf_hom ≫ k ≫ dualMapMod invS₁) hnat
    _ = (Scheme.Modules.pullback q_n).map (Φ_inf_hom ≫ dq) ≫ pullbackDualHom q_n _ ≫ dualMapMod invS₁ :=
        (congrArg ((Scheme.Modules.pullback q_n).map Φ_inf_hom ≫ ·) (Category.assoc _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp (Scheme.Modules.pullback q_n) Φ_inf_hom dq).symm))

theorem formalComparisonHom_pullback (n : ℕ) :
    (formalCokernelPullbackIso D hproj sys n).inv ≫
      (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map (formalComparisonHom D hproj sys) =
      (formalModulePullbackIso D hproj sys n).inv := by
  let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys); let S := liftTwistPresentationSeq D hproj (dualCoverModuleSeq sys)
  let Φ_inf_hom := formalComparisonHom D hproj sys; let q_n := powerSeriesToTruncImm D n
  have _ : Epi (T.p₁ n) := T.epi_p₁ n; have _ : Epi (S.p₁ n) := S.epi_p₁ n
  have hSp1_mono : Mono (dualMapMod (S.p₁ n)) := by
    have he_ex : (ComposableArrows.mk₂ (kernel.ι (S.p₁ n)) (S.p₁ n)).Exact :=
      composableArrows_mk₂_exact_of_shortComplex (kernel.ι (S.p₁ n)) (S.p₁ n) (kernel.condition (S.p₁ n)) (ShortComplex.exact_kernel (S.p₁ n))
    exact ((dualMod_leftExact (kernel.ι (S.p₁ n)) (S.p₁ n) he_ex).exact 0).mono_g (Limits.IsZero.eq_zero_of_src (Limits.isZero_zero _) _)
  let r_n := formalComparison_r_n D hproj sys n
  have hm1 : Mono (pullbackDualIso q_n (formalDualCokernel D hproj sys) π.deg (isFiniteLocallyFreeOfRank_formalDualCokernel D hproj sys)).hom := inferInstance
  have hm2 : Mono (dualMapMod (formalDualCokernelPullbackIso D hproj sys n).inv) :=
    inferInstanceAs (Mono (dualIsoMod (formalDualCokernelPullbackIso D hproj sys n)).hom)
  have hm23 : Mono (dualMapMod (formalDualCokernelPullbackIso D hproj sys n).inv ≫ dualMapMod (S.p₁ n)) :=
    ⟨fun _ _ h => hm2.right_cancellation _ _ (hSp1_mono.right_cancellation _ _ ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)))⟩
  have hr_mono : Mono r_n := by
    dsimp only [r_n, formalComparison_r_n]
    exact ⟨fun _ _ h => hm1.right_cancellation _ _ (hm23.right_cancellation _ _ ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)))⟩
  refine (cancel_epi (T.p₁ n)).mp ((cancel_mono r_n).mp ?_)
  let invT₁ := (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) T.r₁ (-T.m₁)).inv
  let invS₁ := (twistAtBiprodPullbackIso D hproj (truncToTruncPoly k n) S.r₁ (-S.m₁)).inv
  let mapπ := (Scheme.Modules.pullback q_n).map (cokernel.π (formalPresMap D hproj sys)); let e_c := formalCokernelPullbackIso D hproj sys n
  have hLHS_left : T.p₁ n ≫ e_c.inv = invT₁ ≫ mapπ :=
    (inv_comp_eq_of_eq_comp_iso_hom invT₁ mapπ e_c (T.p₁ n) (formalCokernelPullbackIso_hom_comp D hproj sys n)).symm
  let dq : formalModule D hproj sys ⟶ dualMod (biproductMod S.r₁ (twistAt D hproj (PowerSeries k) (-S.m₁))) :=
    dualMapMod (cokernel.π (formalDualPresMap D hproj sys))
  have hfac_u : cokernel.π (formalPresMap D hproj sys) ≫ Φ_inf_hom ≫ dq = formalComparison_u_inf D hproj sys :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dq) (cokernel.π_desc _ _ _)).trans (formalComparison_u'_inf_fac D hproj sys))
  calc (T.p₁ n ≫ e_c.inv ≫ (Scheme.Modules.pullback q_n).map Φ_inf_hom) ≫ r_n
      = (T.p₁ n ≫ e_c.inv) ≫ ((Scheme.Modules.pullback q_n).map Φ_inf_hom ≫ r_n) :=
        (congrArg (· ≫ r_n) (Category.assoc (T.p₁ n) e_c.inv _).symm).trans (Category.assoc (T.p₁ n ≫ e_c.inv) _ r_n)
    _ = (invT₁ ≫ mapπ) ≫ ((Scheme.Modules.pullback q_n).map (Φ_inf_hom ≫ dq) ≫ pullbackDualHom q_n _ ≫ dualMapMod invS₁) :=
        congrArg₂ (· ≫ ·) hLHS_left (formalComparisonHom_pullback_LHS_right D hproj sys n)
    _ = invT₁ ≫ (Scheme.Modules.pullback q_n).map (formalComparison_u_inf D hproj sys) ≫ pullbackDualHom q_n _ ≫ dualMapMod invS₁ :=
        (Category.assoc invT₁ mapπ _).trans (congrArg (invT₁ ≫ ·) ((Category.assoc mapπ ((Scheme.Modules.pullback q_n).map (Φ_inf_hom ≫ dq)) _).symm.trans
          (congrArg (fun x => x ≫ pullbackDualHom q_n _ ≫ dualMapMod invS₁) ((Functor.map_comp (Scheme.Modules.pullback q_n) _ _).symm.trans (congrArg (Scheme.Modules.pullback q_n).map hfac_u)))))
    _ = (T.p₁ n ≫ (formalModulePullbackIso D hproj sys n).inv) ≫ r_n :=
        ((formalComparison_u_inf_compat D hproj sys n).trans (formalComparisonHom_pullback_RHS_eq D hproj sys n).symm).trans (Category.assoc _ _ _).symm

private theorem epi_pullback_powerSeriesAug_of_epi_zero
    {M N : (constCurve D (PowerSeries k)).toScheme.Modules} (f : M ⟶ N)
    (h0 : Epi ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map f)) :
    Epi ((Scheme.Modules.pullback (powerSeriesAugImm D)).map f) := by
  let C_iso := Scheme.Modules.pullbackCongr (truncAugImm_comp_powerSeriesToTruncImm D 0).symm
  let P_iso := Scheme.Modules.pullbackComp (truncAugImm D 0) (powerSeriesToTruncImm D 0)
  have hP := P_iso.hom.naturality_assoc f (C_iso.inv.app N)
  change (Scheme.Modules.pullback (truncAugImm D 0)).map ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map f) ≫
      P_iso.hom.app N ≫ C_iso.inv.app N =
      P_iso.hom.app M ≫ (Scheme.Modules.pullback (truncAugImm D 0 ≫ powerSeriesToTruncImm D 0)).map f ≫ C_iso.inv.app N at hP
  have hnat : (Scheme.Modules.pullback (powerSeriesAugImm D)).map f = C_iso.hom.app M ≫ P_iso.symm.hom.app M ≫
      (Scheme.Modules.pullback (truncAugImm D 0)).map ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map f) ≫
      P_iso.hom.app N ≫ C_iso.inv.app N := by
    calc (Scheme.Modules.pullback (powerSeriesAugImm D)).map f
        = C_iso.hom.app M ≫ C_iso.inv.app M ≫ (Scheme.Modules.pullback (powerSeriesAugImm D)).map f := by rw [Iso.hom_inv_id_app_assoc]
      _ = C_iso.hom.app M ≫ (Scheme.Modules.pullback (truncAugImm D 0 ≫ powerSeriesToTruncImm D 0)).map f ≫ C_iso.inv.app N := by
          rw [← C_iso.inv.naturality f]
      _ = C_iso.hom.app M ≫ P_iso.symm.hom.app M ≫ P_iso.hom.app M ≫
            (Scheme.Modules.pullback (truncAugImm D 0 ≫ powerSeriesToTruncImm D 0)).map f ≫ C_iso.inv.app N := by
          dsimp only [Iso.symm_hom]; rw [Iso.inv_hom_id_app_assoc]
      _ = _ := by rw [← hP]
  have _ : Epi ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map f) := h0
  have h3 : Epi ((Scheme.Modules.pullback (truncAugImm D 0)).map ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map f)) := inferInstance
  rw [hnat]
  exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (NatIso.isIso_app_of_isIso _ M))
    (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (NatIso.isIso_app_of_isIso _ M)) (epi_comp' h3
      (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (NatIso.isIso_app_of_isIso _ N))
        (@IsIso.epi_of_iso _ _ _ _ _ (NatIso.isIso_app_of_isIso _ N)))))

private theorem isIso_of_epi_of_isFiniteLocallyFreeOfRank
    {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) (r : ℕ)
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r)
    (hN : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} N r) [Epi f] : IsIso f := by
  refine (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap
    (O := X.ringCatSheaf) (M := (M : SheafOfModules.{u} X.ringCatSheaf)) (N := N) f).2 fun x => ?_
  have hsurj : Function.Surjective (stalkLinearMap x f) :=
    (AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap (O := X.ringCatSheaf)
      (M := (M : SheafOfModules.{u} X.ringCatSheaf)) (N := N) f).1 (Scheme.Modules.epi_sheafOfModules f) x
  obtain ⟨eMx⟩ := stalkLinearEquivFinOfRank M r hM x
  obtain ⟨eNx⟩ := stalkLinearEquivFinOfRank N r hN x
  have hbij : Function.Bijective ((eNx.toLinearMap.comp (stalkLinearMap x f)).comp eMx.symm.toLinearMap) :=
    OrzechProperty.bijective_of_surjective_endomorphism _ (eNx.surjective.comp (hsurj.comp eMx.symm.surjective))
  exact ⟨fun a b hab => eMx.injective (hbij.1
    ((congrArg (fun u => eNx (stalkLinearMap x f u)) (eMx.symm_apply_apply a)).trans ((congrArg eNx hab).trans
      (congrArg (fun u => eNx (stalkLinearMap x f u)) (eMx.symm_apply_apply b)).symm))), hsurj⟩

theorem formalComparisonHom_isIso : IsIso (formalComparisonHom D hproj sys) := by
  let Φ_inf_hom := formalComparisonHom D hproj sys
  have hEpi_0 : Epi ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map Φ_inf_hom) := by
    have heq : (Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map Φ_inf_hom =
        (formalCokernelPullbackIso D hproj sys 0).hom ≫ (formalModulePullbackIso D hproj sys 0).inv := by
      rw [← formalComparisonHom_pullback D hproj sys 0, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have _ : IsIso ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map Φ_inf_hom) := by rw [heq]; exact IsIso.comp_isIso
    exact IsIso.epi_of_iso _
  have _ : Epi Φ_inf_hom := epi_of_pullback_powerSeriesAug_epi D Φ_inf_hom
    (epi_pullback_powerSeriesAug_of_epi_zero D Φ_inf_hom hEpi_0)
  exact isIso_of_epi_of_isFiniteLocallyFreeOfRank Φ_inf_hom π.deg
    (isFiniteLocallyFreeOfRank_formalCokernel D hproj sys) (isFiniteLocallyFreeOfRank_formalModule D hproj sys)

/-- Lifting the level-`n` maps `T.p₁ n ≫ toDoubleDualMod ≫ dualMapMod (S.p₁ n)` to an
isomorphism `formalComparison : formalCokernel ≅ formalModule`. -/
def formalComparison : formalCokernel D hproj sys ≅ formalModule D hproj sys :=
  @asIso _ _ _ _ (formalComparisonHom D hproj sys) (formalComparisonHom_isIso D hproj sys)

/-- Mod-`t^{n+1}` compatibility of `formalComparison`:
`(formalCokernelPullbackIso n).inv ≫ (pullback (powerSeriesToTruncImm D n)).map (formalComparison).hom = (formalModulePullbackIso n).inv`. -/
theorem formalComparison_pullback (n : ℕ) :
    (formalCokernelPullbackIso D hproj sys n).inv ≫
      (Scheme.Modules.pullback (powerSeriesToTruncImm D n)).map (formalComparison D hproj sys).hom =
      (formalModulePullbackIso D hproj sys n).inv := by
  dsimp only [formalComparison, asIso_hom]; exact formalComparisonHom_pullback D hproj sys n

end FormalModuleConstruction

end SimplyBranched.Deformation
