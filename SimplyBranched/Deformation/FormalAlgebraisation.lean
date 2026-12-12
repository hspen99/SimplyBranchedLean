/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgGlobalSections
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.CohenMacaulayRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.CohenMacaulayRelativeDimensionOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionStrata

/-!
# Spencer Proposition 2.8: formal algebraisation over `k[[t]]`

Given a projective smooth curve `D` (`hprojD : Stacks.HProjective.IsHProjective D.str`),
a finite flat cover `π : CurveCover k C D`, and a compatible formal system
`sys : CompatibleFormalSystem π` over the truncations `k[t]/(t^{n+1})`, this module
constructs an algebraisation `𝒟_inf : DeformationOver π (powerSeriesAug k)` whose
base change to each truncation `TruncPoly k n` is isomorphic to `sys.defAt n`, thereby
proving `proposition_2_8`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.CohenMacaulayFiber CategoryTheory CategoryTheory.Limits
open Opposite TopologicalSpace Stacks.RelativeSpec Stacks.AffineAlgebraEquivalence

universe u

namespace SimplyBranched.Deformation

section FormalLimitScheme

variable {k : Type u} [Field k] {C D : SmoothCurve k}
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

/-- Total space `relativeSpec (formalAlgebraSheaf D hproj sys)` over `D ×_k Spec k[[t]]`. -/
def formalLimitScheme : Scheme.{u} :=
  relativeSpec (formalAlgebraSheaf D hproj sys)

/-- The finite locally free cover `formalLimitScheme ⟶ (constCurve D (PowerSeries k)).toScheme`. -/
def formalLimitCover :
    formalLimitScheme hproj sys ⟶ (constCurve D (PowerSeries k)).toScheme :=
  relativeSpecToBase (formalAlgebraSheaf D hproj sys)

/-- Structure morphism `formalLimitScheme ⟶ Spec (PowerSeries k)`. -/
def formalLimitStr : formalLimitScheme hproj sys ⟶ Spec (.of (PowerSeries k)) :=
  formalLimitCover hproj sys ≫ (constCurve D (PowerSeries k)).str

theorem isFiniteLocallyFreeOfRank_formalLimitCover :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (formalLimitCover hproj sys) π.deg :=
  isFiniteLocallyFreeOfRank_relativeSpecToBase (formalAlgebraSheaf D hproj sys) π.deg
    ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ π.deg).mpr
      (isFiniteLocallyFreeOfRank_formalAlgebraSheaf D hproj sys))

theorem isFinite_formalLimitCover : IsFinite (formalLimitCover hproj sys) :=
  let _ := isFiniteLocallyFreeOfRank_formalLimitCover hproj sys
  have _ := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
    (formalLimitCover hproj sys) π.deg
  ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    (formalLimitCover hproj sys)).mp inferInstance).1

theorem flat_formalLimitCover : Flat (formalLimitCover hproj sys) :=
  let _ := isFiniteLocallyFreeOfRank_formalLimitCover hproj sys
  have _ := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
    (formalLimitCover hproj sys) π.deg
  ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    (formalLimitCover hproj sys)).mp inferInstance).2.1

theorem lfp_formalLimitCover : LocallyOfFinitePresentation (formalLimitCover hproj sys) :=
  let _ := isFiniteLocallyFreeOfRank_formalLimitCover hproj sys
  have _ := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
    (formalLimitCover hproj sys) π.deg
  ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    (formalLimitCover hproj sys)).mp inferInstance).2.2

theorem isProper_formalLimitCover : IsProper (formalLimitCover hproj sys) :=
  have _ := isFinite_formalLimitCover hproj sys
  (AlgebraicGeometry.IsFinite.iff_isProper_and_isAffineHom.mp inferInstance).1

theorem finrank_formalLimitCover (y : (constCurve D (PowerSeries k)).toScheme) :
    (formalLimitCover hproj sys).finrank y = π.deg :=
  have _ := isFinite_formalLimitCover hproj sys
  have _ := flat_formalLimitCover hproj sys
  (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq
    (formalLimitCover hproj sys) π.deg).mp
    (isFiniteLocallyFreeOfRank_formalLimitCover hproj sys) y

theorem isProper_formalLimitStr : IsProper (formalLimitStr hproj sys) :=
  have _ := isProper_formalLimitCover hproj sys
  have _ : IsProper (constCurve D (PowerSeries k)).str := (constCurve D (PowerSeries k)).proper
  MorphismProperty.comp_mem _ (formalLimitCover hproj sys) (constCurve D (PowerSeries k)).str
    inferInstance inferInstance

theorem flat_formalLimitStr : Flat (formalLimitStr hproj sys) :=
  have _ := flat_formalLimitCover hproj sys
  have _ : SmoothOfRelativeDimension 1 (constCurve D (PowerSeries k)).str :=
    (constCurve D (PowerSeries k)).smoothRelDim
  have _ : Smooth (constCurve D (PowerSeries k)).str := SmoothOfRelativeDimension.smooth 1 _
  MorphismProperty.comp_mem _ (formalLimitCover hproj sys) (constCurve D (PowerSeries k)).str
    inferInstance inferInstance

theorem lfp_formalLimitStr : LocallyOfFinitePresentation (formalLimitStr hproj sys) :=
  have _ := lfp_formalLimitCover hproj sys
  have _ : SmoothOfRelativeDimension 1 (constCurve D (PowerSeries k)).str :=
    (constCurve D (PowerSeries k)).smoothRelDim
  have _ : Smooth (constCurve D (PowerSeries k)).str := SmoothOfRelativeDimension.smooth 1 _
  MorphismProperty.comp_mem _ (formalLimitCover hproj sys) (constCurve D (PowerSeries k)).str
    inferInstance inferInstance

end FormalLimitScheme

section LevelPullbacksAndClosedFibre

variable {k : Type u} [Field k] {C D : SmoothCurve k}
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

set_option backward.isDefEq.respectTransparency false in
/-- Chosen isomorphism identifying `(sys.defAt n).C_A.toScheme` with the pullback of
`formalLimitCover hproj sys` along `powerSeriesToTruncImm D n`. -/
def levelPullbackCoverData (n : ℕ) :
    { e : (sys.defAt n).C_A.toScheme ≅
        pullback (formalLimitCover hproj sys) (powerSeriesToTruncImm D n) //
      e.hom ≫ pullback.snd (formalLimitCover hproj sys) (powerSeriesToTruncImm D n) =
        (sys.defAt n).cover.toHom ∧
      e.hom ≫ pullback.fst (formalLimitCover hproj sys) (powerSeriesToTruncImm D n) =
        homToRelativeSpec (formalAlgebraSheaf D hproj sys)
          ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
          (formalAlgebraLevelHom D hproj sys n) } := by
  let A_inf := formalAlgebraSheaf D hproj sys
  let p_n := powerSeriesToTruncImm D n
  let h_n := (sys.defAt n).cover.toHom
  let θ_n := formalAlgebraLevelHom D hproj sys n
  have _ : IsAffineHom h_n :=
    have _ : IsFinite h_n := (sys.defAt n).cover.finite
    inferInstance
  refine isoPullback_relativeSpecToBase_of_isPushout A_inf p_n h_n θ_n fun t => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, htV, -⟩ :=
    (constCurve D (PowerSeries k)).toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (p_n t)) isOpen_univ
  let V' : (constCurve D (PowerSeries k)).toScheme.affineOpens := ⟨V, hV⟩
  let W : (constCurve D (TruncPoly k n)).toScheme.affineOpens :=
    ⟨p_n ⁻¹ᵁ V'.1, hV.preimage p_n⟩
  refine ⟨V', W, htV, le_rfl, ?_⟩
  have hpush := formalAlgebraSheaf_isPushout_level D hproj sys n V'
  have hcomp_pres : θ_n.right.hom.app (.op V'.1) ≫
      (sys.defAt n).C_A.toScheme.presheaf.map
        (homOfLE (le_of_eq (Scheme.Hom.comp_preimage h_n p_n V'.1).symm)).op =
      θ_n.right.hom.app (.op V'.1) := by
    have hid : (homOfLE (le_of_eq (Scheme.Hom.comp_preimage h_n p_n V'.1).symm) :
        h_n ⁻¹ᵁ W.1 ⟶ (h_n ≫ p_n) ⁻¹ᵁ V'.1) = 𝟙 _ := Subsingleton.elim _ _
    rw [hid, op_id]
    exact (congrArg (θ_n.right.hom.app (.op V'.1) ≫ ·)
      ((sys.defAt n).C_A.toScheme.presheaf.map_id (op (h_n ⁻¹ᵁ W.1)))).trans
      (Category.comp_id _)
  dsimp only [W]
  rw [hcomp_pres, ← Scheme.Hom.app_eq_appLE]
  exact hpush

/-- Pullback square identifying `pullback cov_inf p_n` with the fibre of `formalLimitStr`
over `Spec (TruncPoly k n)`. -/
theorem levelPullbackSquare (n : ℕ) :
    IsPullback
      (pullback.snd (formalLimitCover hproj sys) (powerSeriesToTruncImm D n) ≫
        (constCurve D (TruncPoly k n)).str)
      (pullback.fst (formalLimitCover hproj sys) (powerSeriesToTruncImm D n))
      (Spec.map (CommRingCat.ofHom (truncToTruncPoly k n).toRingHom))
      (formalLimitStr hproj sys) :=
  ((IsPullback.of_hasPullback (formalLimitCover hproj sys)
    (powerSeriesToTruncImm D n)).flip).paste_horiz
    ((isPullback_constCurveProj D (truncToTruncPoly k n)).flip)

/-- Isomorphism `(sys.defAt n).C_A.toScheme ≅ pullback (Spec.map (truncToTruncPoly k n)) str_inf`. -/
def levelIso (n : ℕ) :
    (sys.defAt n).C_A.toScheme ≅
      pullback (Spec.map (CommRingCat.ofHom (truncToTruncPoly k n).toRingHom))
        (formalLimitStr hproj sys) :=
  (levelPullbackCoverData hproj sys n).1 ≪≫ (levelPullbackSquare hproj sys n).isoPullback

theorem levelIso_hom_fst (n : ℕ) :
    (levelIso hproj sys n).hom ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (truncToTruncPoly k n).toRingHom))
        (formalLimitStr hproj sys) =
    (sys.defAt n).C_A.str := by
  dsimp only [levelIso, Iso.trans_hom]
  rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← Category.assoc,
    (levelPullbackCoverData hproj sys n).2.1, (sys.defAt n).cover.over]

theorem levelIso_hom_snd (n : ℕ) :
    (levelIso hproj sys n).hom ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (truncToTruncPoly k n).toRingHom))
        (formalLimitStr hproj sys) =
    homToRelativeSpec (formalAlgebraSheaf D hproj sys)
      ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
      (formalAlgebraLevelHom D hproj sys n) := by
  dsimp only [levelIso, Iso.trans_hom]
  rw [Category.assoc, IsPullback.isoPullback_hom_snd, (levelPullbackCoverData hproj sys n).2.2]

set_option backward.isDefEq.respectTransparency false in
theorem levelIso_hom_cover (n : ℕ) :
    let φ := truncToTruncPoly k n
    let s := Spec.map (CommRingCat.ofHom φ.toRingHom)
    (levelIso hproj sys n).hom ≫
      ((pullback.map s (formalLimitStr hproj sys) s (constCurve D (PowerSeries k)).str
        (𝟙 _) (formalLimitCover hproj sys) (𝟙 _) (by simp) (by simp [formalLimitStr])) ≫
        (DeformationOver.constCurveBaseChangeIso D φ).hom) =
    (sys.defAt n).cover.toHom := by
  intro φ s
  apply pullback.hom_ext
  · change ((levelIso hproj sys n).hom ≫ _ ≫ (DeformationOver.constCurveBaseChangeIso D φ).hom) ≫
        (constCurve D (TruncPoly k n)).str =
      (sys.defAt n).cover.toHom ≫ (constCurve D (TruncPoly k n)).str
    rw [Category.assoc, Category.assoc, DeformationOver.constCurveBaseChangeIso_hom_fst]
    dsimp only [RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str, pullback.map, s, φ]
    rw [pullback.lift_fst, Category.comp_id, levelIso_hom_fst, ← (sys.defAt n).cover.over]
  · change (levelIso hproj sys n).hom ≫ _ ≫ (DeformationOver.constCurveBaseChangeIso D φ).hom ≫
        constCurveToCurve D (TruncPoly k n) =
      (sys.defAt n).cover.toHom ≫ constCurveToCurve D (TruncPoly k n)
    have hconst_snd : (DeformationOver.constCurveBaseChangeIso D φ).hom ≫
        constCurveToCurve D (TruncPoly k n) =
        pullback.snd s (constCurve D (PowerSeries k)).str ≫
          constCurveToCurve D (PowerSeries k) := by
      dsimp only [DeformationOver.constCurveBaseChangeIso, constCurveToCurve]
      exact pullback.lift_snd _ _ _
    have hcov_fst : ((levelIso hproj sys n).hom ≫ pullback.snd s (formalLimitStr hproj sys)) ≫
        formalLimitCover hproj sys =
        (sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n := by
      dsimp only [formalLimitCover, formalLimitScheme, s, φ]
      rw [levelIso_hom_snd, homToRelativeSpec_comp_toBase]
    dsimp only [s, φ]
    rw [hconst_snd, ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _),
      pullback_map_snd, ← Category.assoc, ← Category.assoc, hcov_fst, Category.assoc]
    dsimp only [powerSeriesToTruncImm]
    rw [constCurveProj_comp_toCurve D φ]

theorem reductionPoint_zero_comp_trunc :
    reductionPoint (TruncPoly.aug (k := k) 0) ≫
      Spec.map (CommRingCat.ofHom (truncToTruncPoly k 0).toRingHom) =
    reductionPoint (powerSeriesAug k) := by
  rw [reductionPoint, reductionPoint, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext f
  exact RingHom.congr_fun (congrArg AlgHom.toRingHom (aug_comp_truncToTruncPoly k 0)) f

set_option backward.isDefEq.respectTransparency false in
/-- Pullback square comparing the closed fibre `pullback (reductionPoint (powerSeriesAug k)) str_inf`
with `(sys.defAt 0).C_A.fibre (reductionPoint (TruncPoly.aug 0))`. -/
theorem closedFibrePullbackSquare :
    IsPullback
      (pullback.fst (reductionPoint (TruncPoly.aug (k := k) 0)) (sys.defAt 0).C_A.str)
      (pullback.snd (reductionPoint (TruncPoly.aug (k := k) 0)) (sys.defAt 0).C_A.str ≫
        (levelIso hproj sys 0).hom ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (truncToTruncPoly k 0).toRingHom))
          (formalLimitStr hproj sys))
      (reductionPoint (powerSeriesAug k))
      (formalLimitStr hproj sys) := by
  let i₀ := reductionPoint (TruncPoly.aug (k := k) 0)
  let s₀ := Spec.map (CommRingCat.ofHom (truncToTruncPoly k 0).toRingHom)
  have htop : IsPullback (pullback.fst i₀ (sys.defAt 0).C_A.str)
      (pullback.snd i₀ (sys.defAt 0).C_A.str ≫ (levelIso hproj sys 0).hom)
      i₀ (pullback.fst s₀ (formalLimitStr hproj sys)) :=
    (IsPullback.of_hasPullback i₀ (sys.defAt 0).C_A.str).of_iso (Iso.refl _) (Iso.refl _)
      (levelIso hproj sys 0) (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp only [Iso.refl_hom, Category.comp_id]; exact (levelIso_hom_fst hproj sys 0).symm)
  have hpasted := htop.paste_vert (.of_hasPullback s₀ (formalLimitStr hproj sys))
  refine hpasted.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact Category.assoc _ _ _)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact reductionPoint_zero_comp_trunc)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

/-- Reduction isomorphism `pullback (reductionPoint (powerSeriesAug k)) str_inf ≅ C.toScheme`. -/
def closedFibreIsoC :
    pullback (reductionPoint (powerSeriesAug k)) (formalLimitStr hproj sys) ≅ C.toScheme :=
  (closedFibrePullbackSquare hproj sys).isoPullback.symm ≪≫ (sys.defAt 0).redIso

set_option backward.isDefEq.respectTransparency false in
theorem closedFibreIsoC_hom_str :
    (closedFibreIsoC hproj sys).hom ≫ C.str =
      pullback.fst (reductionPoint (powerSeriesAug k)) (formalLimitStr hproj sys) := by
  dsimp only [closedFibreIsoC]
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, (sys.defAt 0).redIso_str]
  change _ ≫ pullback.fst (reductionPoint (TruncPoly.aug (k := k) 0)) (sys.defAt 0).C_A.str = _
  rw [Iso.inv_comp_eq]
  exact ((closedFibrePullbackSquare hproj sys).isoPullback_hom_fst).symm

set_option backward.isDefEq.respectTransparency false in
theorem closedFibreIsoC_inv_snd :
    (closedFibreIsoC hproj sys).inv ≫
      pullback.snd (reductionPoint (powerSeriesAug k)) (formalLimitStr hproj sys) =
    (sys.defAt 0).redIso.inv ≫
      pullback.snd (reductionPoint (TruncPoly.aug (k := k) 0)) (sys.defAt 0).C_A.str ≫
      homToRelativeSpec (formalAlgebraSheaf D hproj sys)
        ((sys.defAt 0).cover.toHom ≫ powerSeriesToTruncImm D 0)
        (formalAlgebraLevelHom D hproj sys 0) := by
  dsimp only [closedFibreIsoC]
  rw [Iso.trans_inv, Iso.symm_inv, Category.assoc, (closedFibrePullbackSquare hproj sys).isoPullback_hom_snd, levelIso_hom_snd]

end LevelPullbacksAndClosedFibre

section SmoothnessAndDimension

variable {k : Type u} [Field k] {C D : SmoothCurve k}
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

theorem isLocalHom_powerSeriesAug : IsLocalHom (powerSeriesAug k).toRingHom :=
  ⟨fun _ ha => PowerSeries.isUnit_iff_constantCoeff.mpr ha⟩

theorem closedPoint_eq_reductionPoint :
    reductionPoint (powerSeriesAug k) (IsLocalRing.closedPoint (CommRingCat.of k)) =
      IsLocalRing.closedPoint (CommRingCat.of (PowerSeries k)) := by
  have _ : IsLocalHom (CommRingCat.ofHom (powerSeriesAug k).toRingHom).hom :=
    isLocalHom_powerSeriesAug (k := k)
  exact AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom (powerSeriesAug k).toRingHom)

theorem smooth_closedFibre_snd :
    Smooth (pullback.snd (formalLimitStr hproj sys) (reductionPoint (powerSeriesAug k))) := by
  let i_inf := reductionPoint (powerSeriesAug k)
  let str_inf := formalLimitStr hproj sys
  let e : (pullback str_inf i_inf) ≅ C.toScheme :=
    pullbackSymmetry str_inf i_inf ≪≫ closedFibreIsoC hproj sys
  have he : e.hom ≫ C.str = pullback.snd str_inf i_inf := by
    dsimp only [e, Iso.trans_hom]
    rw [Category.assoc, closedFibreIsoC_hom_str, pullbackSymmetry_hom_comp_fst]
  have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 C.str
  have _ : MorphismProperty.RespectsIso (@Smooth) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) e.hom C.str).mpr inferInstance

theorem smoothOfRelativeDimension_closedFibre_snd :
    SmoothOfRelativeDimension 1
      (pullback.snd (formalLimitStr hproj sys) (reductionPoint (powerSeriesAug k))) := by
  let i_inf := reductionPoint (powerSeriesAug k)
  let str_inf := formalLimitStr hproj sys
  let e : (pullback str_inf i_inf) ≅ C.toScheme :=
    pullbackSymmetry str_inf i_inf ≪≫ closedFibreIsoC hproj sys
  have he : e.hom ≫ C.str = pullback.snd str_inf i_inf := by
    dsimp only [e, Iso.trans_hom]
    rw [Category.assoc, closedFibreIsoC_hom_str, pullbackSymmetry_hom_comp_fst]
  have _ : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)
    e.hom C.str).mpr C.smoothRelDim

theorem exists_closed_fibre_lift_of_mem_compl (U : (formalLimitScheme hproj sys).Opens)
    (hclosed : IsClosed (U : Set (formalLimitScheme hproj sys))ᶜ)
    {x : formalLimitScheme hproj sys} (hx : x ∉ U) :
    ∃ w : (pullback (formalLimitStr hproj sys) (reductionPoint (powerSeriesAug k)) : Scheme.{u}),
      pullback.fst (formalLimitStr hproj sys) (reductionPoint (powerSeriesAug k)) w ∉ U := by
  let str_inf := formalLimitStr hproj sys
  let i_inf := reductionPoint (powerSeriesAug k)
  have _ : IsProper str_inf := isProper_formalLimitStr hproj sys
  have himg : IsClosed (str_inf '' (U : Set (formalLimitScheme hproj sys))ᶜ) :=
    str_inf.isClosedMap _ hclosed
  have hspec : str_inf x ⤳ IsLocalRing.closedPoint (CommRingCat.of (PowerSeries k)) := by
    let y₀ : PrimeSpectrum (PowerSeries k) := str_inf x
    exact IsLocalRing.specializes_closedPoint y₀
  have hs₀ : IsLocalRing.closedPoint (CommRingCat.of (PowerSeries k)) ∈
      str_inf '' (U : Set (formalLimitScheme hproj sys))ᶜ :=
    hspec.mem_closed himg ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hsz⟩ := hs₀
  have hz_range : z ∈ Set.range (pullback.fst str_inf i_inf) := by
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, hsz, ← closedPoint_eq_reductionPoint (k := k)]
    exact ⟨IsLocalRing.closedPoint (CommRingCat.of k), rfl⟩
  obtain ⟨w, rfl⟩ := hz_range
  exact ⟨w, hz⟩

theorem smooth_formalLimitStr : Smooth (formalLimitStr hproj sys) := by
  let str_inf := formalLimitStr hproj sys
  let i_inf := reductionPoint (powerSeriesAug k)
  have _ : Flat str_inf := flat_formalLimitStr hproj sys
  have _ : LocallyOfFinitePresentation str_inf := lfp_formalLimitStr hproj sys
  have _ : Smooth (pullback.snd str_inf i_inf) := smooth_closedFibre_snd hproj sys
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  rw [← top_le_iff]
  intro x _
  by_contra hx
  obtain ⟨w, hw⟩ := exists_closed_fibre_lift_of_mem_compl hproj sys str_inf.smoothLocus
    str_inf.smoothLocus.2.isClosed_compl hx
  have hpb := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
    (IsPullback.of_hasPullback str_inf i_inf) (Or.inl inferInstance)
  have hw_in : w ∈ (pullback.snd str_inf i_inf).smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]; trivial
  rw [hpb] at hw_in
  exact hw hw_in

theorem smoothOfRelativeDimension_formalLimitStr :
    SmoothOfRelativeDimension 1 (formalLimitStr hproj sys) := by
  let str_inf := formalLimitStr hproj sys
  let i_inf := reductionPoint (powerSeriesAug k)
  have _ : Smooth str_inf := smooth_formalLimitStr hproj sys
  have _ : Flat str_inf := flat_formalLimitStr hproj sys
  have _ : LocallyOfFinitePresentation str_inf := lfp_formalLimitStr hproj sys
  have _ : SmoothOfRelativeDimension 1 (pullback.snd str_inf i_inf) :=
    smoothOfRelativeDimension_closedFibre_snd hproj sys
  let hCM : ∀ s : Spec (.of (PowerSeries k)), IsCohenMacaulay (str_inf.fiber s) :=
    AlgebraicGeometry.isCohenMacaulay_fiber_of_smooth str_inf
  let O₁ := relativeDimensionOpen str_inf hCM 1
  have hO₁_top : ∀ x : formalLimitScheme hproj sys, x ∈ O₁ := fun x => by
    by_contra hx
    obtain ⟨w, hw⟩ := exists_closed_fibre_lift_of_mem_compl hproj sys O₁
      (relativeDimensionOpen_isClopen str_inf hCM 1).isOpen.isClosed_compl hx
    have hdim := (relativeDimensionFunction_apply str_inf hCM
      (pullback.fst str_inf i_inf w)).symm.trans
      ((topologicalKrullDimAt_fiber_eq_of_isPullback
        (IsPullback.of_hasPullback str_inf i_inf) w).symm.trans
        (fiberDimensionAt_eq_of_smoothOfRelativeDimension (pullback.snd str_inf i_inf) 1 w))
    have hdim1 : relativeDimensionFunction str_inf hCM (pullback.fst str_inf i_inf w) = 1 :=
      Nat.cast_injective (WithBot.coe_injective hdim)
    exact hw ((mem_relativeDimensionOpen str_inf hCM 1 _).mpr hdim1)
  have _ : Epi O₁.ι.base := (TopCat.epi_iff_surjective _).mpr fun x => ⟨⟨x, hO₁_top x⟩, rfl⟩
  have _ : IsIso O₁.ι := IsOpenImmersion.isIso O₁.ι
  have _ : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)
    O₁.ι str_inf).mp (smoothOfRelativeDimension_relativeDimensionOpen str_inf 1)

theorem geometricallyConnected_formalLimitStr :
    GeometricallyConnected (formalLimitStr hproj sys) := by
  let str_inf := formalLimitStr hproj sys
  let i_inf := reductionPoint (powerSeriesAug k)
  have _ : IsProper str_inf := isProper_formalLimitStr hproj sys
  have _ : Smooth str_inf := smooth_formalLimitStr hproj sys
  have _ : Smooth (pullback.snd str_inf i_inf) := smooth_closedFibre_snd hproj sys
  have hgc_closed : GeometricallyConnected (pullback.snd str_inf i_inf) := by
    let e : (pullback str_inf i_inf) ≅ C.toScheme :=
      pullbackSymmetry str_inf i_inf ≪≫ closedFibreIsoC hproj sys
    have he : e.hom ≫ C.str = pullback.snd str_inf i_inf := by
      dsimp only [e, Iso.trans_hom]
      rw [Category.assoc, closedFibreIsoC_hom_str, pullbackSymmetry_hom_comp_fst]
    have _ : MorphismProperty.RespectsIso (@GeometricallyConnected) := by
      rw [GeometricallyConnected.eq_geometrically]; infer_instance
    rw [← he]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected)
      e.hom C.str).mpr C.geometricallyConnected
  exact geometricallyConnected_of_isProper_smooth_isIso_appTop str_inf hgc_closed
    (isIso_appTop_formalAlgebra D hproj sys)

end SmoothnessAndDimension

section AlgebraisationAndProp28

variable {k : Type u} [Field k] {C D : SmoothCurve k}
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

set_option backward.isDefEq.respectTransparency false in
/-- The algebraised formal deformation `𝒟_inf : DeformationOver π (powerSeriesAug k)`. -/
def formalDeformation : DeformationOver π (powerSeriesAug k) where
  C_A :=
    { toScheme := formalLimitScheme hproj sys
      str := formalLimitStr hproj sys
      smoothRelDim := smoothOfRelativeDimension_formalLimitStr hproj sys
      proper := isProper_formalLimitStr hproj sys
      geometricallyConnected := geometricallyConnected_formalLimitStr hproj sys }
  cover :=
    { toHom := formalLimitCover hproj sys
      «over» := rfl
      finite := isFinite_formalLimitCover hproj sys
      flat := flat_formalLimitCover hproj sys
      lfp := lfp_formalLimitCover hproj sys
      deg := π.deg
      deg_pos := π.deg_pos
      finrank_eq := finrank_formalLimitCover hproj sys }
  deg_eq := rfl
  redIso := closedFibreIsoC hproj sys
  redIso_str := closedFibreIsoC_hom_str hproj sys
  redIso_cover := by
    let i_inf := reductionPoint (powerSeriesAug k)
    let i₀ := reductionPoint (TruncPoly.aug (k := k) 0)
    let s₀ := Spec.map (CommRingCat.ofHom (truncToTruncPoly k 0).toRingHom)
    let pb := (closedFibrePullbackSquare hproj sys).isoPullback.symm
    have hpb_snd : pb.hom ≫ pullback.snd i₀ (sys.defAt 0).C_A.str ≫
        (sys.defAt 0).cover.toHom ≫ constCurveToCurve D (TruncPoly k 0) =
        pullback.snd i_inf (formalLimitStr hproj sys) ≫ formalLimitCover hproj sys ≫
        constCurveToCurve D (PowerSeries k) := by
      have h1 : (sys.defAt 0).cover.toHom ≫ constCurveToCurve D (TruncPoly k 0) =
          ((levelIso hproj sys 0).hom ≫ pullback.snd s₀ (formalLimitStr hproj sys)) ≫
          formalLimitCover hproj sys ≫ constCurveToCurve D (PowerSeries k) := by
        rw [← (levelPullbackCoverData hproj sys 0).2.1, ← constCurveProj_comp_toCurve D (truncToTruncPoly k 0),
          Category.assoc, ← Category.assoc (pullback.snd (formalLimitCover hproj sys) (powerSeriesToTruncImm D 0))]
        rw [show pullback.snd (formalLimitCover hproj sys) (powerSeriesToTruncImm D 0) ≫
            CompatibleFormalSystem.constCurveProj D (truncToTruncPoly k 0) =
            pullback.fst (formalLimitCover hproj sys) (powerSeriesToTruncImm D 0) ≫
            formalLimitCover hproj sys from pullback.condition.symm]
        rw [Category.assoc, ← Category.assoc ((levelPullbackCoverData hproj sys 0).1.hom),
          (levelPullbackCoverData hproj sys 0).2.2, ← levelIso_hom_snd]
      have h3 : pb.hom ≫ pullback.snd i₀ (sys.defAt 0).C_A.str ≫ (levelIso hproj sys 0).hom ≫
          pullback.snd s₀ (formalLimitStr hproj sys) =
          pullback.snd i_inf (formalLimitStr hproj sys) := by
        rw [← (closedFibrePullbackSquare hproj sys).isoPullback_hom_snd, ← Category.assoc,
          Iso.symm_hom, Iso.inv_hom_id, Category.id_comp]
      calc pb.hom ≫ pullback.snd i₀ (sys.defAt 0).C_A.str ≫
              (sys.defAt 0).cover.toHom ≫ constCurveToCurve D (TruncPoly k 0)
          = (pb.hom ≫ pullback.snd i₀ (sys.defAt 0).C_A.str ≫ (levelIso hproj sys 0).hom ≫
              pullback.snd s₀ (formalLimitStr hproj sys)) ≫
              formalLimitCover hproj sys ≫ constCurveToCurve D (PowerSeries k) := by
            rw [h1]; simp only [Category.assoc]
        _ = pullback.snd i_inf (formalLimitStr hproj sys) ≫ formalLimitCover hproj sys ≫
              constCurveToCurve D (PowerSeries k) := by rw [h3]
    calc (pullback.map i_inf (formalLimitStr hproj sys) i_inf (constCurve D (PowerSeries k)).str
            (𝟙 _) (formalLimitCover hproj sys) (𝟙 _) (by simp) (by simp [formalLimitStr])) ≫
            (constCurveFibreIso D (powerSeriesAug k)).hom
        = pullback.snd i_inf (formalLimitStr hproj sys) ≫ formalLimitCover hproj sys ≫
            constCurveToCurve D (PowerSeries k) := by
          dsimp only [constCurveFibreIso, constCurveToCurve, i_inf]
          rw [← Category.assoc, pullback_map_snd, Category.assoc]; rfl
      _ = pb.hom ≫ pullback.snd i₀ (sys.defAt 0).C_A.str ≫ (sys.defAt 0).cover.toHom ≫
            constCurveToCurve D (TruncPoly k 0) := hpb_snd.symm
      _ = pb.hom ≫ ((sys.defAt 0).cover.fibre i₀).toHom ≫
            (constCurveFibreIso D (TruncPoly.aug (k := k) 0)).hom := by
          dsimp only [RelativeCurveCover.fibre, RelativeCurveCover.baseChange, constCurveFibreIso,
            constCurveToCurve, i₀]
          congr 1; symm
          rw [← Category.assoc, pullback_map_snd, Category.assoc]; rfl
      _ = (closedFibreIsoC hproj sys).hom ≫ π.toHom := by
          dsimp only [i₀]
          rw [(sys.defAt 0).redIso_cover, ← Category.assoc]; rfl

theorem homToRelativeSpec_comp_u (n : ℕ) :
    ((sys.compatIso n).inv ≫ pullback.snd
      (Spec.map (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom))
      (sys.defAt (n + 1)).C_A.str) ≫
      homToRelativeSpec (formalAlgebraSheaf D hproj sys)
        ((sys.defAt (n + 1)).cover.toHom ≫ powerSeriesToTruncImm D (n + 1))
        (formalAlgebraLevelHom D hproj sys (n + 1)) =
    homToRelativeSpec (formalAlgebraSheaf D hproj sys)
      ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
      (formalAlgebraLevelHom D hproj sys n) := by
  let u_n := (sys.compatIso n).inv ≫ pullback.snd
    (Spec.map (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom))
    (sys.defAt (n + 1)).C_A.str
  refine homToRelativeSpec_comp (formalAlgebraSheaf D hproj sys)
    ((sys.defAt (n + 1)).cover.toHom ≫ powerSeriesToTruncImm D (n + 1))
    ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n) u_n
    (by rw [← Category.assoc, (isPullback_cover_truncProj sys n).w, Category.assoc,
      truncProjImm_comp_powerSeriesToTruncImm D n])
    (formalAlgebraLevelHom D hproj sys (n + 1)) (formalAlgebraLevelHom D hproj sys n) fun V => ?_
  apply CommRingCat.hom_ext
  ext a
  exact formalAlgebraLevelHom_comp_u D hproj sys n V.1 a

set_option backward.isDefEq.respectTransparency false in
theorem levelRedEmbedding_eq_zero (n : ℕ) :
    (sys.defAt n).redIso.inv ≫
      pullback.snd (reductionPoint (TruncPoly.aug (k := k) n)) (sys.defAt n).C_A.str ≫
      homToRelativeSpec (formalAlgebraSheaf D hproj sys)
        ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
        (formalAlgebraLevelHom D hproj sys n) =
    (closedFibreIsoC hproj sys).inv ≫
      pullback.snd (reductionPoint (powerSeriesAug k)) (formalLimitStr hproj sys) := by
  induction n with
  | zero => exact (closedFibreIsoC_inv_snd hproj sys).symm
  | @succ n ih =>
    let φ := TruncPoly.proj (k := k) (Nat.le_succ n)
    let g := Spec.map (CommRingCat.ofHom φ.toRingHom)
    let i_n := reductionPoint (TruncPoly.aug (k := k) n)
    let i_n1 := reductionPoint (TruncPoly.aug (k := k) (n + 1))
    let 𝒟' := (sys.defAt (n + 1)).baseChange φ (TruncPoly.comp_aug (Nat.le_succ n))
    obtain ⟨e₀, he₀_snd, he₀_red⟩ := (Classical.choose_spec (sys.compat n).exists_iso).2
    have hred_inv : (sys.defAt n).redIso.inv = 𝒟'.redIso.inv ≫ e₀.hom := by
      rw [Iso.eq_inv_comp, Iso.comp_inv_eq]
      exact he₀_red.symm
    have hlift_inv : 𝒟'.redIso.inv ≫ pullback.snd i_n 𝒟'.C_A.str ≫
        pullback.snd g (sys.defAt (n + 1)).C_A.str =
        (sys.defAt (n + 1)).redIso.inv ≫ pullback.snd i_n1 (sys.defAt (n + 1)).C_A.str := by
      dsimp only [𝒟', DeformationOver.baseChange, RelativeSmoothCurve.fibre,
        RelativeSmoothCurve.baseChange]
      rw [Iso.trans_inv, Category.assoc]
      congr 1
      rw [Iso.inv_comp_eq]
      dsimp only
      rw [pullback.lift_snd]
    have hu : (sys.compatIso n).hom ≫
        homToRelativeSpec (formalAlgebraSheaf D hproj sys)
          ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
          (formalAlgebraLevelHom D hproj sys n) =
        pullback.snd g (sys.defAt (n + 1)).C_A.str ≫
          homToRelativeSpec (formalAlgebraSheaf D hproj sys)
            ((sys.defAt (n + 1)).cover.toHom ≫ powerSeriesToTruncImm D (n + 1))
            (formalAlgebraLevelHom D hproj sys (n + 1)) := by
      have h0 := congrArg ((sys.compatIso n).hom ≫ ·) (homToRelativeSpec_comp_u hproj sys n)
      dsimp only [φ, g]
      simp only [Category.assoc] at h0
      rw [Iso.hom_inv_id_assoc] at h0
      exact h0.symm
    calc (sys.defAt (n + 1)).redIso.inv ≫
          pullback.snd i_n1 (sys.defAt (n + 1)).C_A.str ≫
          homToRelativeSpec (formalAlgebraSheaf D hproj sys)
            ((sys.defAt (n + 1)).cover.toHom ≫ powerSeriesToTruncImm D (n + 1))
            (formalAlgebraLevelHom D hproj sys (n + 1))
        = (𝒟'.redIso.inv ≫ pullback.snd i_n 𝒟'.C_A.str ≫
            pullback.snd g (sys.defAt (n + 1)).C_A.str) ≫
            homToRelativeSpec (formalAlgebraSheaf D hproj sys)
              ((sys.defAt (n + 1)).cover.toHom ≫ powerSeriesToTruncImm D (n + 1))
              (formalAlgebraLevelHom D hproj sys (n + 1)) := by
          rw [← Category.assoc, ← hlift_inv]
      _ = 𝒟'.redIso.inv ≫ pullback.snd i_n 𝒟'.C_A.str ≫ (sys.compatIso n).hom ≫
            homToRelativeSpec (formalAlgebraSheaf D hproj sys)
              ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
              (formalAlgebraLevelHom D hproj sys n) := by
          simp only [Category.assoc, ← hu]
      _ = 𝒟'.redIso.inv ≫ (e₀.hom ≫ pullback.snd i_n (sys.defAt n).C_A.str) ≫
            homToRelativeSpec (formalAlgebraSheaf D hproj sys)
              ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
              (formalAlgebraLevelHom D hproj sys n) := by
          have he₀_snd' : e₀.hom ≫ pullback.snd i_n (sys.defAt n).C_A.str =
              pullback.snd i_n 𝒟'.C_A.str ≫ (sys.compatIso n).hom := he₀_snd
          rw [← Category.assoc (pullback.snd i_n 𝒟'.C_A.str), ← he₀_snd']
      _ = (sys.defAt n).redIso.inv ≫ pullback.snd i_n (sys.defAt n).C_A.str ≫
            homToRelativeSpec (formalAlgebraSheaf D hproj sys)
              ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
              (formalAlgebraLevelHom D hproj sys n) := by
          simp only [Category.assoc, hred_inv]
      _ = (closedFibreIsoC hproj sys).inv ≫
            pullback.snd (reductionPoint (powerSeriesAug k)) (formalLimitStr hproj sys) := ih

set_option backward.isDefEq.respectTransparency false in
theorem isomorphic_baseChange_defAt (n : ℕ) :
    DeformationOver.Isomorphic
      ((formalDeformation hproj sys).baseChange (truncToTruncPoly k n)
        (aug_comp_truncToTruncPoly k n))
      (sys.defAt n) := by
  let φ := truncToTruncPoly k n
  let s := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let 𝒟_inf := formalDeformation hproj sys
  let 𝒟' := 𝒟_inf.baseChange φ (aug_comp_truncToTruncPoly k n)
  let e := (levelIso hproj sys n).symm
  have he_str : e.hom ≫ (sys.defAt n).C_A.str = 𝒟'.C_A.str := by
    dsimp only [e, 𝒟', 𝒟_inf, formalDeformation, φ, DeformationOver.baseChange,
      RelativeSmoothCurve.baseChange, RelativeSmoothCurve.str]
    rw [Iso.symm_hom, Iso.inv_comp_eq, levelIso_hom_fst]
  have he_cover : e.hom ≫ (sys.defAt n).cover.toHom = 𝒟'.cover.toHom := by
    dsimp only [e, 𝒟', 𝒟_inf, formalDeformation, φ, DeformationOver.baseChange,
      RelativeCurveCover.baseChange]
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact (levelIso_hom_cover hproj sys n).symm
  let i_n := reductionPoint (TruncPoly.aug (k := k) n)
  let e₀ : (𝒟'.C_A.fibre i_n).toScheme ≅ ((sys.defAt n).C_A.fibre i_n).toScheme :=
    { hom := pullback.lift (pullback.fst i_n 𝒟'.C_A.str)
        (pullback.snd i_n 𝒟'.C_A.str ≫ e.hom) (by rw [Category.assoc, he_str, ← pullback.condition])
      inv := pullback.lift (pullback.fst i_n (sys.defAt n).C_A.str)
        (pullback.snd i_n (sys.defAt n).C_A.str ≫ e.inv)
        (by rw [Category.assoc, (Iso.inv_comp_eq e).mpr he_str.symm, ← pullback.condition])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have he₀_snd : e₀.hom ≫ pullback.snd i_n (sys.defAt n).C_A.str =
      pullback.snd i_n 𝒟'.C_A.str ≫ e.hom := pullback.lift_snd _ _ _
  let emb₀ := (closedFibreIsoC hproj sys).inv ≫
    pullback.snd (reductionPoint (powerSeriesAug k)) (formalLimitStr hproj sys)
  have _ : IsClosedImmersion (reductionPoint (powerSeriesAug k)) :=
    IsClosedImmersion.spec_of_surjective _ (powerSeriesAug_surjective (k := k))
  have _ : IsClosedImmersion
      (pullback.snd (reductionPoint (powerSeriesAug k)) (formalLimitStr hproj sys)) :=
    inferInstance
  have _ : Mono emb₀ := mono_comp _ _
  have he₀_red : e₀.hom ≫ (sys.defAt n).redIso.hom = 𝒟'.redIso.hom := by
    apply (cancel_mono emb₀).mp
    calc (e₀.hom ≫ (sys.defAt n).redIso.hom) ≫ emb₀
        = e₀.hom ≫ (sys.defAt n).redIso.hom ≫ (sys.defAt n).redIso.inv ≫
            pullback.snd i_n (sys.defAt n).C_A.str ≫
            homToRelativeSpec (formalAlgebraSheaf D hproj sys)
              ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
              (formalAlgebraLevelHom D hproj sys n) := by
          rw [Category.assoc]; dsimp only [emb₀, i_n]
          rw [← levelRedEmbedding_eq_zero hproj sys n]
      _ = (e₀.hom ≫ pullback.snd i_n (sys.defAt n).C_A.str) ≫
            homToRelativeSpec (formalAlgebraSheaf D hproj sys)
              ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
              (formalAlgebraLevelHom D hproj sys n) := by
          rw [Iso.hom_inv_id_assoc, ← Category.assoc]
      _ = pullback.snd i_n 𝒟'.C_A.str ≫ e.hom ≫
            homToRelativeSpec (formalAlgebraSheaf D hproj sys)
              ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n)
              (formalAlgebraLevelHom D hproj sys n) := by
          rw [he₀_snd, Category.assoc]
      _ = pullback.snd i_n 𝒟'.C_A.str ≫ pullback.snd s (formalLimitStr hproj sys) := by
          congr 1; dsimp only [e, s, φ]; rw [Iso.symm_hom, Iso.inv_comp_eq, levelIso_hom_snd]
      _ = 𝒟'.redIso.hom ≫ emb₀ := by
          dsimp only [𝒟', DeformationOver.baseChange, 𝒟_inf, formalDeformation,
            RelativeSmoothCurve.fibre, RelativeSmoothCurve.baseChange, emb₀]
          rw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
          dsimp only; rw [pullback.lift_snd]
  exact ⟨⟨e, he_cover, e₀, he₀_snd, he₀_red⟩⟩

/-- **Spencer Proposition 2.8 (Formal algebraisation):** any compatible formal system of
deformations of a finite flat cover `π : CurveCover k C D` over `k[t]/(t^{n+1})` comes
from a global deformation over `k[[t]]`. -/
theorem proposition_2_8
    {k : Type u} [Field k] {C D : SmoothCurve k}
    (hprojD : Stacks.HProjective.IsHProjective D.str)
    {π : CurveCover k C D} (sys : CompatibleFormalSystem π) :
    ∃ 𝒟_inf : DeformationOver π (powerSeriesAug k),
      ∀ n : ℕ, DeformationOver.Isomorphic
        (𝒟_inf.baseChange (truncToTruncPoly k n) (aug_comp_truncToTruncPoly k n))
        (sys.defAt n) :=
  ⟨formalDeformation hprojD sys, fun n => isomorphic_baseChange_defAt hprojD sys n⟩

end AlgebraisationAndProp28

end SimplyBranched.Deformation
