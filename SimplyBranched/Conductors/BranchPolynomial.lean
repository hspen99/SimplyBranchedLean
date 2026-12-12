/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.PadicTopology
public import SimplyBranched.Conductors.WildConductor
public import SimplyBranched.FixedSource.CurveFoundations
public import SimplyBranched.Deformation.SimplyBranchedOpen
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Localization.Integral
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.FittingIdeals
public import StacksFrontier.AlgebraicGeometry.HProjective.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.DifferentialsAndValuative.EtaleFlatUnramified
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.OpenLocus
public import StacksFrontier.AlgebraicGeometry.ProjectiveCurve.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UnramifiedLocusBaseChange
public import StacksFrontier.RingTheory.Fitting.Basic

/-!
# Openness of Unramified-at-`∞` and the Weighted Branch Polynomial

Provides `infinityPoint`, `infinityGeomPoint`, `isHProjective_projectiveLine`, `baseChangeFibreIso`,
Zariski openness of `unramifiedAtInfinityOpen`, and the weighted branch polynomial `BranchPolyData`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open scoped TensorProduct Polynomial

universe u

namespace SimplyBranched.Conductors

section ProjectiveLineHelpers

attribute [local implicit_reducible] projectiveSpaceAtUniverse

noncomputable def e0 : ULift.{u} (Fin 1) ≃ { j : Fin 2 // j ≠ (0 : Fin 2) } := Equiv.ulift.trans (finSuccAboveEquiv (0 : Fin 2))
noncomputable def e1 : ULift.{u} (Fin 1) ≃ { j : Fin 2 // j ≠ (1 : Fin 2) } := Equiv.ulift.trans (finSuccAboveEquiv (1 : Fin 2))

/-- The standard affine chart `𝔸¹_S ⟶ ℙ¹_S` away from `∞ = V₊(T₀)`. -/
noncomputable def A1Chart (S : Scheme.{u}) : 𝔸(ULift.{u} (Fin 1); S) ⟶ projectiveSpaceOver 1 S :=
  projectiveSpaceOver.affineChart 1 0 e0 S

/-- The second standard affine chart `𝔸¹_S ⟶ ℙ¹_S` around `∞ = [0 : 1]`. -/
noncomputable def InfChart (S : Scheme.{u}) : 𝔸(ULift.{u} (Fin 1); S) ⟶ projectiveSpaceOver 1 S :=
  projectiveSpaceOver.affineChart 1 1 e1 S

instance (S : Scheme.{u}) : IsOpenImmersion (A1Chart S) := by unfold A1Chart; infer_instance
instance (S : Scheme.{u}) : IsOpenImmersion (InfChart S) := by unfold InfChart; infer_instance

/-- The standard open `𝔸¹_S = D₊(T₀) ⊆ ℙ¹_S`. -/
noncomputable def A1Open (S : Scheme.{u}) : (projectiveSpaceOver 1 S).Opens := projectiveSpaceOver.standardChart 1 S 0

theorem A1Chart_opensRange (S : Scheme.{u}) : (A1Chart S).opensRange = A1Open S :=
  projectiveSpaceOver.opensRange_affineChart 1 0 e0 S

theorem InfChart_opensRange (S : Scheme.{u}) : (InfChart S).opensRange = projectiveSpaceOver.standardChart 1 S 1 :=
  projectiveSpaceOver.opensRange_affineChart 1 1 e1 S

theorem A1Open_sup_InfChart_eq_top (S : Scheme.{u}) : A1Open S ⊔ (InfChart S).opensRange = ⊤ := by
  rw [InfChart_opensRange, ← top_le_iff]; intro x _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((projectiveSpaceOver.iSup_standardChart 1 S).ge (Opens.mem_top x))
  fin_cases i
  · exact Opens.mem_sup.mpr (Or.inl hi)
  · exact Opens.mem_sup.mpr (Or.inr hi)

theorem InfChart_preimage_A1Open (S : Scheme.{u}) :
    InfChart S ⁻¹ᵁ A1Open S = 𝔸(ULift.{u} (Fin 1); S).basicOpen (AffineSpace.coord S (ULift.up 0)) := by
  let σ := ULift.{u} (Fin 1)
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) := MvPolynomial.gradedAlgebra
  let 𝒜 := Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1
  let X0 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (0 : Fin 2)
  let X1 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (1 : Fin 2)
  have hX0 : X0 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 0
  have hX1 : X1 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 1
  let t₀₁ : HomogeneousLocalization.Away 𝒜 X1 := HomogeneousLocalization.Away.isLocalizationElem hX1 hX0
  have ht_eq : projectiveSpaceOver.chartRingEquiv 1 1 e1 (MvPolynomial.X (ULift.up (0 : Fin 1))) = t₀₁ := by
    apply HomogeneousLocalization.val_injective
    change (Stacks.AlgebraicGeometry.ProjPolyChart.chartHom (ULift.{u} ℤ) 1 1
      (MvPolynomial.rename e1 (MvPolynomial.X (ULift.up 0)))).val = t₀₁.val
    rw [MvPolynomial.rename_X, Stacks.AlgebraicGeometry.ProjPolyChart.chartHom_X]
    simp only [t₀₁, HomogeneousLocalization.Away.isLocalizationElem,
      Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord, HomogeneousLocalization.Away.val_mk, pow_one]; rfl
  have hhom_eq : projectiveSpaceOver.chartRingHom 1 1 e1 t₀₁ = MvPolynomial.X (ULift.up (0 : Fin 1)) := by
    change (projectiveSpaceOver.chartRingEquiv 1 1 e1).symm t₀₁ = _; rw [← ht_eq, RingEquiv.symm_apply_apply]
  have hpre_at_univ : projectiveSpaceOver.affineChartAtUniverse 1 1 e1 ⁻¹ᵁ Proj.basicOpen 𝒜 X0 =
      PrimeSpectrum.basicOpen (MvPolynomial.X (ULift.up (0 : Fin 1)) : MvPolynomial σ (ULift.{u} ℤ)) := by
    dsimp only [projectiveSpaceOver.affineChartAtUniverse, projectiveSpaceOver.chartIsoBasicOpen, Iso.trans_hom, asIso_hom, Iso.symm_hom]
    rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hX1 one_pos hX0 one_pos]
    ext p; let q : PrimeSpectrum (MvPolynomial σ (ULift.{u} ℤ)) := p
    change PrimeSpectrum.comap (projectiveSpaceOver.chartRingHom 1 1 e1) q ∈ PrimeSpectrum.basicOpen t₀₁ ↔ q ∈ PrimeSpectrum.basicOpen (MvPolynomial.X (ULift.up (0 : Fin 1)))
    rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_basicOpen]; change projectiveSpaceOver.chartRingHom 1 1 e1 t₀₁ ∉ q.asIdeal ↔ _; rw [hhom_eq]
  have hcomp : InfChart S ≫ projectiveSpaceOver.toIntegralAtUniverse 1 S =
      AffineSpace.toSpecMvPoly σ S ≫ projectiveSpaceOver.affineChartAtUniverse 1 1 e1 :=
    projectiveSpaceOver.affineChart_toIntegralAtUniverse 1 1 e1 S
  have hA1 : A1Open S = projectiveSpaceOver.toIntegralAtUniverse 1 S ⁻¹ᵁ Proj.basicOpen 𝒜 X0 := rfl
  have hbo : (PrimeSpectrum.basicOpen (MvPolynomial.X (ULift.up (0 : Fin 1)) : MvPolynomial σ (ULift.{u} ℤ)) : (Spec (.of (MvPolynomial σ (ULift.{u} ℤ)))).Opens) =
      (Spec (.of (MvPolynomial σ (ULift.{u} ℤ)))).basicOpen ((Scheme.ΓSpecIso (.of (MvPolynomial σ (ULift.{u} ℤ)))).inv (MvPolynomial.X (ULift.up 0))) := (basicOpen_eq_of_affine _).symm
  rw [hA1, ← Scheme.Hom.comp_preimage, hcomp, Scheme.Hom.comp_preimage, hpre_at_univ, hbo, Scheme.preimage_basicOpen]; rfl

/-- The `K`-rational point `∞ = [0 : 1]` of `(projectiveLine K).toScheme`. -/
def infinityPoint (K : Type u) [Field K] : SimplyBranched.Padic.KPointOver (projectiveLine K).str :=
  ⟨AffineSpace.homOfVector (𝟙 (Spec (.of K))) (fun _ => 0) ≫ InfChart (Spec (.of K)), by
    dsimp only [InfChart, projectiveLine]
    rw [Category.assoc, projectiveSpaceOver.affineChart_over, AffineSpace.homOfVector_over]⟩

/-- The `AlgebraicClosure K`-geometric point at `∞ ∈ (projectiveLine K).toScheme`. -/
def infinityGeomPoint (K : Type u) [Field K] : GeomPoint (projectiveLine K).toScheme :=
  ⟨AlgebraicClosure K, Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
    (infinityPoint K).1⟩

/-- The projective line `ℙ¹_K` is H-projective over `Spec K`. -/
theorem isHProjective_projectiveLine (K : Type u) [Field K] :
    Stacks.HProjective.IsHProjective (projectiveLine K).str :=
  Stacks.HProjective.isHProjective_over 1 (Spec (.of K))

/-- Canonical isomorphism identifying the fibre at a `K`-point `t` of the base change
`D ×_{Spec K} T` with `D` over `Spec K`. -/
def baseChangeFibreIso {K : Type u} [Field K] (D : SmoothCurve K) {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)} (t : SimplyBranched.Padic.KPointOver strT) :
    ((D.toRelativeSmoothCurve.baseChange strT).fibre t.1).toScheme ≅ D.toScheme where
  hom := pullback.snd t.1 (pullback.fst strT D.str) ≫ pullback.snd strT D.str
  inv := pullback.lift D.str
    (pullback.lift (D.str ≫ t.1) (𝟙 D.toScheme) (by change (D.str ≫ t.1) ≫ strT = 𝟙 D.toScheme ≫ D.str; rw [Category.assoc, t.2, Category.comp_id, Category.id_comp]))
    (by dsimp only [RelativeSmoothCurve.baseChange, SmoothCurve.toRelativeSmoothCurve]; erw [pullback.lift_fst])
  hom_inv_id := by
    dsimp only [RelativeSmoothCurve.baseChange, RelativeSmoothCurve.fibre, SmoothCurve.toRelativeSmoothCurve]; apply pullback.hom_ext
    · rw [Category.assoc]; erw [pullback.lift_fst]; rw [Category.id_comp, Category.assoc]
      have hcomm : pullback.snd t.1 (pullback.fst strT D.str) ≫ pullback.snd strT D.str ≫ D.str =
          pullback.fst t.1 (pullback.fst strT D.str) ≫ t.1 ≫ strT := by
        rw [← pullback.condition, ← Category.assoc, ← pullback.condition, Category.assoc]
      rw [hcomm, t.2, Category.comp_id]
    · rw [Category.assoc]; erw [pullback.lift_snd]; rw [Category.id_comp]; apply pullback.hom_ext
      · rw [Category.assoc]; erw [pullback.lift_fst]; rw [Category.assoc, ← Category.assoc (pullback.snd strT D.str) D.str, ← pullback.condition,
          Category.assoc, ← Category.assoc (pullback.snd t.1 _), ← pullback.condition, Category.assoc, ← Category.assoc t.1 strT, t.2, Category.id_comp, pullback.condition]
      · rw [Category.assoc]; erw [pullback.lift_snd]; rw [Category.comp_id]
  inv_hom_id := by dsimp only [RelativeSmoothCurve.baseChange, RelativeSmoothCurve.fibre, SmoothCurve.toRelativeSmoothCurve]; rw [← Category.assoc]; erw [pullback.lift_snd, pullback.lift_snd]

@[reassoc]
theorem baseChangeFibreIso_hom_over {K : Type u} [Field K] (D : SmoothCurve K) {T : Scheme.{u}}
    {strT : T ⟶ Spec (.of K)} (t : SimplyBranched.Padic.KPointOver strT) :
    (baseChangeFibreIso D t).hom ≫ D.str = ((D.toRelativeSmoothCurve.baseChange strT).fibre t.1).str := by
  change (pullback.snd t.1 (pullback.fst strT D.str) ≫ pullback.snd strT D.str) ≫ D.str = pullback.fst t.1 (pullback.fst strT D.str)
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← pullback.condition, Category.assoc, t.2, Category.comp_id]

@[reassoc]
theorem baseChangeFibreIso_inv_over {K : Type u} [Field K] (D : SmoothCurve K) {T : Scheme.{u}}
    {strT : T ⟶ Spec (.of K)} (t : SimplyBranched.Padic.KPointOver strT) :
    (baseChangeFibreIso D t).inv ≫ ((D.toRelativeSmoothCurve.baseChange strT).fibre t.1).str = D.str := by
  rw [Iso.inv_comp_eq, baseChangeFibreIso_hom_over]

/-- An `Ω`-point of `ℙ¹_K` over `Spec K` avoids `𝔸¹_K` if and only if it is the base change of
`infinityPoint K`. -/
theorem notMem_A1Open_iff_eq_infinity {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    (g : Spec (.of Ω) ⟶ (projectiveLine K).toScheme)
    (hg : g ≫ (projectiveLine K).str = Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :
    g.base (SimplyBranched.Padic.specFieldPoint Ω) ∉ A1Open (Spec (.of K)) ↔
      g = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ (infinityPoint K).1 := by
  constructor
  · intro hnot
    have huniv : g.base (SimplyBranched.Padic.specFieldPoint Ω) ∈ A1Open (Spec (.of K)) ⊔ (InfChart (Spec (.of K))).opensRange := by
      rw [A1Open_sup_InfChart_eq_top]; trivial
    have hinf : g.base (SimplyBranched.Padic.specFieldPoint Ω) ∈ (InfChart (Spec (.of K))).opensRange :=
      (Opens.mem_sup.mp huniv).resolve_left hnot
    have hsub : Set.range g.base ⊆ Set.range (InfChart (Spec (.of K))).base := by
      rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w (SimplyBranched.Padic.specFieldPoint Ω)]; exact hinf
    let j := InfChart (Spec (.of K)); let h : Spec (.of Ω) ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) := IsOpenImmersion.lift j g hsub
    have hjh : h ≫ j = g := IsOpenImmersion.lift_fac j g hsub
    have hcoord0 : h.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0)) = 0 := by
      have hnot_pre : SimplyBranched.Padic.specFieldPoint Ω ∉ h ⁻¹ᵁ (j ⁻¹ᵁ A1Open (Spec (.of K))) := by
        rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hjh]; exact hnot
      dsimp only [j] at hnot_pre; rw [InfChart_preimage_A1Open, Scheme.preimage_basicOpen] at hnot_pre
      change SimplyBranched.Padic.specFieldPoint Ω ∉ (Spec (.of Ω)).basicOpen (h.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0))) at hnot_pre
      let p₀ : PrimeSpectrum Ω := SimplyBranched.Padic.specFieldPoint Ω
      have hnot_p : p₀ ∉ PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso (.of Ω)).hom (h.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0)))) := by rwa [basicOpen_eq_of_affine'] at hnot_pre
      rw [PrimeSpectrum.mem_basicOpen, not_not] at hnot_p; let eΩ := (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv
      have hbot : p₀.asIdeal = ⊥ := (p₀.asIdeal.eq_bot_or_top).resolve_right p₀.isPrime.ne_top
      change eΩ (h.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0))) ∈ p₀.asIdeal at hnot_p
      rw [hbot, Ideal.mem_bot] at hnot_p; exact eΩ.injective (hnot_p.trans (map_zero eΩ).symm)
    have hh_eq : h = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ AffineSpace.homOfVector (𝟙 (Spec (.of K))) (fun _ => 0) := by
      apply AffineSpace.hom_ext
      · calc h ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K) = (h ≫ j) ≫ (projectiveLine K).str := by
              dsimp only [j, InfChart, projectiveLine]; rw [← projectiveSpaceOver.affineChart_over 1 1 e1 (Spec (.of K)), ← Category.assoc]
          _ = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by dsimp only [projectiveLine] at hg ⊢; rw [hjh, hg]
          _ = (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ AffineSpace.homOfVector (𝟙 (Spec (.of K))) (fun _ => 0)) ≫
                𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K) := by rw [Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
      · intro i; obtain ⟨k⟩ := i; fin_cases k; change h.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0)) = _
        rw [hcoord0, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord, map_zero]
    dsimp only [infinityPoint, j] at hh_eq ⊢; rw [← hjh, hh_eq, Category.assoc]; rfl
  · rintro rfl; dsimp only [infinityPoint]
    change (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ AffineSpace.homOfVector (𝟙 (Spec (.of K))) (fun _ => 0) ≫
      InfChart (Spec (.of K))).base (SimplyBranched.Padic.specFieldPoint Ω) ∉ A1Open (Spec (.of K))
    rw [← Category.assoc, ← Scheme.Hom.mem_preimage, Scheme.Hom.comp_preimage, InfChart_preimage_A1Open, Scheme.preimage_basicOpen]
    change SimplyBranched.Padic.specFieldPoint Ω ∉ (Spec (.of Ω)).basicOpen ((Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
      AffineSpace.homOfVector (𝟙 (Spec (.of K))) (fun _ => 0)).appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0)))
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord, map_zero, Scheme.basicOpen_zero]; exact id

end ProjectiveLineHelpers

section UnramifiedAtInfinityOpen

/-- Section `∞` of the base-changed projective line `ℙ¹_K ×_{Spec K} T ⟶ T`. -/
def infinitySection (K : Type u) [Field K] {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) :
    T ⟶ ((projectiveLine K).toRelativeSmoothCurve.baseChange strT).toScheme :=
  pullback.lift (𝟙 T) (strT ≫ (infinityPoint K).1) (by
    dsimp only [SmoothCurve.toRelativeSmoothCurve, RelativeSmoothCurve.baseChange]
    rw [Category.id_comp, Category.assoc, (infinityPoint K).2, Category.comp_id])

/-- For a relative curve cover `covT` of `ℙ¹_T`, the Zariski-open locus in `T` over which `covT`
is unramified along the section `∞`. -/
def unramifiedAtInfinityOpen {K : Type u} [Field K] {T : Scheme.{u}}
    (strT : T ⟶ Spec (.of K)) {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT)) :
    T.Opens := by
  have _ : IsFinite covT.toHom := covT.finite
  let Z : Set qT.toScheme := { x | ¬ UnramifiedAt covT.toHom x }
  have hZ_closed : IsClosed Z := (isOpen_setOf_unramifiedAt covT.toHom).isClosed_compl
  have himg_closed : IsClosed (covT.toHom.base '' Z) := covT.toHom.isClosedMap Z hZ_closed
  exact ⟨((infinitySection K strT).base ⁻¹' (covT.toHom.base '' Z))ᶜ,
    (himg_closed.preimage (infinitySection K strT).continuous).isOpen_compl⟩

theorem mem_unramifiedAtInfinityOpen_iff_forall {K : Type u} [Field K] {T : Scheme.{u}}
    (strT : T ⟶ Spec (.of K)) {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT))
    (t : T) :
    t ∈ unramifiedAtInfinityOpen strT covT ↔
      ∀ x : qT.toScheme, covT.toHom.base x = (infinitySection K strT).base t →
        UnramifiedAt covT.toHom x := by
  dsimp only [unramifiedAtInfinityOpen]
  change t ∈ ((infinitySection K strT).base ⁻¹' (covT.toHom.base '' { x | ¬ UnramifiedAt covT.toHom x }))ᶜ ↔ _
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image]
  exact ⟨fun h x hx => by_contra fun hnu => h ⟨x, hnu, hx⟩, fun h ⟨x, hnu, hx⟩ => hnu (h x hx)⟩

/-- A point in the support of the ramification ideal `ramificationIdealOfHom f` is not unramified
for `f`. -/
theorem not_unramifiedAt_of_mem_ramificationIdeal_supportSet {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X}
    (hx : x ∈ (SimplyBranched.Deformation.ramificationIdealOfHom f).supportSet) :
    ¬ UnramifiedAt f x := by
  intro hur
  obtain ⟨_, ⟨V, hV, rfl⟩, hfxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hfxV (f ⁻¹ᵁ V).isOpen
  let W_aff : X.affineOpens := ⟨W, hW⟩; let p := hW.primeIdealOf ⟨x, hxW⟩
  obtain ⟨U₀, hU₀, hxU₀, V₀, hV₀, hU₀V₀, halg₀⟩ := hur
  have hstalk : (f.stalkMap x).hom.FormallyUnramified := by
    rw [AlgebraicGeometry.formallyUnramified_stalkMap_iff V₀ hV₀ U₀ hU₀ hU₀V₀ hxU₀]
    let _ : Algebra Γ(Y, V₀) Γ(X, U₀) := (f.appLE V₀ U₀ hU₀V₀).hom.toAlgebra
    let _ : Algebra.Unramified Γ(Y, V₀) Γ(X, U₀) := halg₀
    rw [Algebra.unramifiedLocus_eq_univ_iff.mpr Algebra.Unramified.formallyUnramified]; trivial
  let A := Γ(Y, V); let B := Γ(X, W); let _ : Algebra A B := (f.appLE V W hWV).hom.toAlgebra
  have hpu : p ∈ Algebra.unramifiedLocus A B :=
    (AlgebraicGeometry.formallyUnramified_stalkMap_iff V hV W hW hWV hxW).mp hstalk
  have hft : Algebra.FiniteType A B := RingHom.finiteType_algebraMap.mp (f.finiteType_appLE hV hW hWV)
  have _ : Module.Finite B Ω[B ⁄ A] := KaehlerDifferential.finite A B
  rw [Algebra.unramifiedLocus_eq_compl_support, Set.mem_compl_iff] at hpu
  have hideal_eq :
      (SimplyBranched.Deformation.ramificationIdealOfHom f).ideal W_aff =
        fittingIdeal (R := B) (M := Ω[B ⁄ A]) 0 := by
    have _ := SimplyBranched.Deformation.isFiniteType_cotangentSheaf f; have _ := SimplyBranched.Deformation.isQuasicoherent_cotangentSheaf f
    let eSec := SimplyBranched.Deformation.cotangentSheafSectionsEquiv f hV hW hWV
    have _ : Module.Finite Γ(X, W_aff.1) Γ(Stacks.Smooth.cotangentSheaf f, W_aff.1) := Module.Finite.equiv eSec.symm
    dsimp only [SimplyBranched.Deformation.ramificationIdealOfHom]
    rw [AlgebraicGeometry.fittingIdeal_ideal (Stacks.Smooth.cotangentSheaf f) 0 W_aff, fittingIdeal_eq_of_linearEquiv_int eSec 0]
  have hmem_p : (SimplyBranched.Deformation.ramificationIdealOfHom f).ideal W_aff ≤ p.asIdeal := by
    have hz := ((SimplyBranched.Deformation.ramificationIdealOfHom f).mem_supportSet_iff_of_mem (U := W_aff) hxW).mp hx
    rw [Scheme.mem_zeroLocus_iff] at hz
    intro g hg; by_contra hg_nmem
    have hp_mem : p ∈ PrimeSpectrum.basicOpen g := hg_nmem
    rw [← hW.fromSpec_preimage_basicOpen g] at hp_mem
    exact hz g hg (by change (⟨x, hxW⟩ : W).1 ∈ X.basicOpen g; rw [← hW.fromSpec_primeIdealOf ⟨x, hxW⟩]; exact hp_mem)
  have hzero : PrimeSpectrum.zeroLocus ((fittingIdeal (R := B) (M := Ω[B ⁄ A]) 0 : Ideal B) : Set B) = Module.support B Ω[B ⁄ A] :=
    (fittingIdeal_basic_properties.{u, u, u, u} (R := B) (M := Ω[B ⁄ A])).2.2.2.2.2.2.1
  exact hpu (by rw [← hzero, PrimeSpectrum.mem_zeroLocus, ← hideal_eq]; exact hmem_p)

end UnramifiedAtInfinityOpen

section BranchModuleAndPoly

lemma appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) {U : Y.Opens} {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by subst h; rfl

private lemma mvPolySpecIso_over (R : CommRingCat.{u}) :
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) R).hom ≫ (Scheme.Spec.mapIso
      (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom ≫
      Spec.map (CommRingCat.ofHom Polynomial.C) = 𝔸(ULift.{u} (Fin 1); Spec R) ↘ Spec R := by
  have h1 : (Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom ≫
      Spec.map (CommRingCat.ofHom Polynomial.C) = Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
    dsimp only [Functor.mapIso_hom, Iso.op_hom, Quiver.Hom.unop_op, Scheme.Spec_map]; rw [← Spec.map_comp]; congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r => (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).symm.commutes r)
  rw [h1, ← AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin 1)) R, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private lemma affineSpaceCoord_of_mvPoly (R : CommRingCat.{u}) :
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) R).hom.appTop
      ((Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom.appTop
        ((Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X)) = AffineSpace.coord (Spec R) (ULift.up 0) := by
  have hm1 : (Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom.appTop
      ((Scheme.ΓSpecIso (.of R[X])).inv Polynomial.X) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin 1)) R))).inv (MvPolynomial.X (ULift.up 0)) := by
    dsimp only [Functor.mapIso_hom, Iso.op_hom, Quiver.Hom.unop_op, Scheme.Spec_map]
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    dsimp only [RingEquiv.toCommRingCatIso]; congr 1
    exact (MvPolynomial.uniqueAlgEquiv R (ULift.{u} (Fin 1))).injective (by simp)
  rw [hm1, ← AffineSpace.SpecIso_inv_appTop_coord (n := ULift.{u} (Fin 1)) R (ULift.up 0),
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]; rfl

/-- Canonical isomorphism `(A1Open (Spec (.of K))).toScheme ≅ Spec (.of K[X])`. -/
noncomputable def A1SpecIso (K : Type u) [Field K] : (A1Open (Spec (.of K))).toScheme ≅ Spec (.of K[X]) :=
  (projectiveSpaceOver.standardChartIso 1 0 e0 (Spec (.of K))).symm ≪≫ AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K) ≪≫
    Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op

/-- The standard affine coordinate `X` on `𝔸¹_K = A1Open (Spec (.of K)) ⊆ ℙ¹_K`. -/
def A1Coord (K : Type u) [Field K] : Γ((projectiveLine K).toScheme, A1Open (Spec (.of K))) :=
  (A1Open (Spec (.of K))).topIso.hom ((A1SpecIso K).hom.appTop ((Scheme.ΓSpecIso (.of K[X])).inv Polynomial.X))

lemma opens_topIso_hom_appTop_eq {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    {f : X ⟶ Y} (hUV : U ≤ f ⁻¹ᵁ V) (g : U.toScheme ⟶ V.toScheme) (hg : g ≫ V.ι = U.ι ≫ f) :
    g.appTop ≫ U.topIso.hom = V.topIso.hom ≫ f.appLE V U hUV := by
  rw [← cancel_epi V.topIso.inv, ← cancel_mono U.topIso.inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc V.topIso.inv, Iso.inv_hom_id, Category.id_comp]
  have hV : V.topIso.inv = V.ι.appLE V ⊤ V.ι_preimage_self.ge := by
    erw [Scheme.ofRestrict_appLE]; change Y.presheaf.map _ = Y.presheaf.map _; congr 1
  have hU : U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
    erw [Scheme.ofRestrict_appLE]; change X.presheaf.map _ = X.presheaf.map _; congr 1
  have hg_app : g.appTop = g.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) := (Scheme.Hom.appLE_eq_app g (U := ⊤)).symm
  rw [hV, hU, hg_app, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]; exact appLE_eq_of_eq hg _

private noncomputable def affineLineBaseIso {K : Type u} [Field K] {T : Scheme.{u}}
    (strT : T ⟶ Spec (.of K)) (U₀ : T.affineOpens) :
    let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT
    let p_D : D_T.toScheme ⟶ (projectiveLine K).toScheme := pullback.snd strT (projectiveLine K).str
    let V₀ : D_T.toScheme.Opens := D_T.str ⁻¹ᵁ U₀.1 ⊓ p_D ⁻¹ᵁ A1Open (Spec (.of K))
    { eV₀ : V₀.toScheme ≅ Spec (.of Γ(T, U₀.1)[X]) //
      eV₀.hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) =
        IsOpenImmersion.lift U₀.1.ι (V₀.ι ≫ D_T.str) (fun _ ⟨w, hw⟩ => ⟨⟨D_T.str.base w.1, w.2.1⟩, hw ▸ (Scheme.Hom.comp_apply V₀.ι D_T.str w).symm⟩) ≫ U₀.2.isoSpec.hom ∧
      V₀.topIso.hom (eV₀.hom.appTop ((Scheme.ΓSpecIso (.of Γ(T, U₀.1)[X])).inv Polynomial.X)) =
        p_D.appLE (A1Open (Spec (.of K))) V₀ inf_le_right (A1Coord K) } := by
  intro D_T p_D V₀
  let A1 : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K)); let hU₀' : IsAffineOpen U₀.1 := U₀.2
  have hD_cond : p_D ≫ (projectiveLine K).str = D_T.str ≫ strT := pullback.condition.symm
  let hsub_U : Set.range (V₀.ι ≫ D_T.str).base ⊆ Set.range U₀.1.ι.base :=
    fun _ ⟨w, hw⟩ => ⟨⟨D_T.str.base w.1, w.2.1⟩, hw ▸ (Scheme.Hom.comp_apply V₀.ι D_T.str w).symm⟩
  let hsub_A : Set.range (V₀.ι ≫ p_D).base ⊆ Set.range A1.ι.base :=
    fun _ ⟨w, hw⟩ => ⟨⟨p_D.base w.1, w.2.2⟩, hw ▸ (Scheme.Hom.comp_apply V₀.ι p_D w).symm⟩
  let P₁ := pullback (U₀.1.ι ≫ strT) (A1.ι ≫ (projectiveLine K).str)
  let fst1 : P₁ ⟶ U₀.1.toScheme := pullback.fst _ _; let snd1 : P₁ ⟶ A1.toScheme := pullback.snd _ _
  let g₁ : V₀.toScheme ⟶ P₁ := pullback.lift (IsOpenImmersion.lift U₀.1.ι (V₀.ι ≫ D_T.str) hsub_U)
    (IsOpenImmersion.lift A1.ι (V₀.ι ≫ p_D) hsub_A) (by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, hD_cond])
  let pb_D : P₁ ⟶ D_T.toScheme := pullback.lift (fst1 ≫ U₀.1.ι) (snd1 ≫ A1.ι) (by
    change (fst1 ≫ U₀.1.ι) ≫ strT = (snd1 ≫ A1.ι) ≫ (projectiveLine K).str; rw [Category.assoc, pullback.condition]; exact (Category.assoc _ _ _).symm)
  have hpb_fst : pb_D ≫ D_T.str = fst1 ≫ U₀.1.ι := by dsimp only [pb_D]; erw [pullback.lift_fst]
  have hpb_snd : pb_D ≫ p_D = snd1 ≫ A1.ι := by dsimp only [pb_D]; erw [pullback.lift_snd]; rfl
  have hsub_V : Set.range pb_D.base ⊆ Set.range V₀.ι.base := by
    rintro _ ⟨w, rfl⟩; refine ⟨⟨pb_D.base w, ?_, ?_⟩, rfl⟩
    · change (pb_D ≫ D_T.str).base w ∈ U₀.1; rw [hpb_fst]; exact (fst1.base w).2
    · change (pb_D ≫ p_D).base w ∈ A1; rw [hpb_snd]; exact (snd1.base w).2
  let e_V_P₁ : V₀.toScheme ≅ P₁ :=
    { hom := g₁, inv := IsOpenImmersion.lift V₀.ι pb_D hsub_V
      hom_inv_id := by
        rw [← cancel_mono V₀.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]; apply pullback.hom_ext
        · change (g₁ ≫ pb_D) ≫ D_T.str = V₀.ι ≫ D_T.str; rw [Category.assoc, hpb_fst, ← Category.assoc]; dsimp only [g₁, fst1]; rw [pullback.lift_fst, IsOpenImmersion.lift_fac]
        · change (g₁ ≫ pb_D) ≫ p_D = V₀.ι ≫ p_D; rw [Category.assoc, hpb_snd, ← Category.assoc]; dsimp only [g₁, snd1]; rw [pullback.lift_snd, IsOpenImmersion.lift_fac]
      inv_hom_id := by
        dsimp only [g₁]; apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono U₀.1.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, IsOpenImmersion.lift_fac, hpb_fst]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← cancel_mono A1.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc, IsOpenImmersion.lift_fac, hpb_snd] }
  let eA : A1.toScheme ≅ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) := (projectiveSpaceOver.standardChartIso 1 0 e0 (Spec (.of K))).symm
  have heA_over : eA.inv ≫ A1.ι ≫ (projectiveLine K).str = 𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K) :=
    projectiveSpaceOver.standardChartIso_hom_ι_over 1 0 e0 (Spec (.of K))
  let e_P₁_P₂ : P₁ ≅ pullback (U₀.1.ι ≫ strT) (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) :=
    { hom := pullback.map _ _ _ _ (𝟙 _) eA.hom (𝟙 _) (by simp) (by rw [Category.comp_id, ← heA_over, ← Category.assoc, Iso.hom_inv_id, Category.id_comp])
      inv := pullback.map _ _ _ _ (𝟙 _) eA.inv (𝟙 _) (by simp) (by rw [Category.comp_id, heA_over])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · rw [Category.assoc, pullback.map_snd, ← Category.assoc, pullback.map_snd, Category.assoc, eA.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · rw [Category.assoc, pullback.map_snd, ← Category.assoc, pullback.map_snd, Category.assoc, eA.inv_hom_id, Category.comp_id, Category.id_comp] }
  let e_P₂_A := (AffineSpace.isPullback_map (n := ULift.{u} (Fin 1)) (U₀.1.ι ≫ strT)).flip.isoPullback.symm
  let e_A_R : 𝔸(ULift.{u} (Fin 1); U₀.1.toScheme) ≅ 𝔸(ULift.{u} (Fin 1); Spec Γ(T, U₀.1)) := (AffineSpace.functor.obj (Opposite.op (ULift.{u} (Fin 1)))).mapIso hU₀'.isoSpec
  let e_R_Mv := AffineSpace.SpecIso (ULift.{u} (Fin 1)) Γ(T, U₀.1); let e_poly := MvPolynomial.uniqueAlgEquiv Γ(T, U₀.1) (ULift.{u} (Fin 1))
  let e_Mv_Poly := Scheme.Spec.mapIso e_poly.toRingEquiv.symm.toCommRingCatIso.op
  refine ⟨e_V_P₁ ≪≫ e_P₁_P₂ ≪≫ e_P₂_A ≪≫ e_A_R ≪≫ e_R_Mv ≪≫ e_Mv_Poly, ?_, ?_⟩
  · simp only [Iso.trans_hom, Category.assoc]; have h1 := mvPolySpecIso_over Γ(T, U₀.1)
    have h2 : e_A_R.hom ≫ (𝔸(ULift.{u} (Fin 1); Spec Γ(T, U₀.1)) ↘ Spec Γ(T, U₀.1)) = (𝔸(ULift.{u} (Fin 1); U₀.1.toScheme) ↘ U₀.1.toScheme) ≫ hU₀'.isoSpec.hom := AffineSpace.map_over (n := ULift.{u} (Fin 1)) hU₀'.isoSpec.hom
    have h3 : e_P₂_A.hom ≫ (𝔸(ULift.{u} (Fin 1); U₀.1.toScheme) ↘ U₀.1.toScheme) = pullback.fst _ _ := by dsimp [e_P₂_A]; rw [Iso.inv_comp_eq, IsPullback.isoPullback_hom_fst]
    have h4 : e_P₁_P₂.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by dsimp [e_P₁_P₂]; simp
    dsimp only [e_R_Mv, e_Mv_Poly, e_poly] at h1 ⊢; rw [h1, h2, reassoc_of% h3, reassoc_of% h4]; dsimp [e_V_P₁, g₁]; rw [pullback.lift_fst_assoc]
  · let q2 : pullback (U₀.1.ι ≫ strT) (𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) := pullback.snd _ _
    have hP2_over : e_P₂_A.hom ≫ AffineSpace.map (ULift.{u} (Fin 1)) (U₀.1.ι ≫ strT) = q2 := by dsimp [e_P₂_A, q2]; rw [Iso.inv_comp_eq, IsPullback.isoPullback_hom_snd]
    have hP1_snd : e_P₁_P₂.hom ≫ q2 = snd1 ≫ eA.hom := by dsimp only [e_P₁_P₂, q2, snd1]; exact pullback.map_snd _ _ _ _ _ _ _ _ _
    have hV_snd : e_V_P₁.hom ≫ snd1 = IsOpenImmersion.lift A1.ι (V₀.ι ≫ p_D) hsub_A := pullback.lift_snd _ _ _
    have hs0 : e_A_R.hom.appTop (AffineSpace.coord (Spec Γ(T, U₀.1)) (ULift.up 0)) = (AffineSpace.map (ULift.{u} (Fin 1)) (U₀.1.ι ≫ strT)).appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0)) := by
      change (AffineSpace.map (ULift.{u} (Fin 1)) hU₀'.isoSpec.hom).appTop (AffineSpace.coord (Spec Γ(T, U₀.1)) (ULift.up 0)) = _; rw [AffineSpace.map_appTop_coord, AffineSpace.map_appTop_coord]
    have hs1 : e_P₂_A.hom.appTop (e_A_R.hom.appTop (AffineSpace.coord (Spec Γ(T, U₀.1)) (ULift.up 0))) = q2.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0)) := by rw [hs0, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hP2_over]
    have hs2 : e_P₁_P₂.hom.appTop (q2.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0))) = snd1.appTop (eA.hom.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0))) := by rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hP1_snd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    let xA1 : Γ(A1.toScheme, ⊤) := eA.hom.appTop (AffineSpace.coord (Spec (.of K)) (ULift.up 0))
    have hxA1_eq : xA1 = (A1SpecIso K).hom.appTop ((Scheme.ΓSpecIso (.of K[X])).inv Polynomial.X) := by
      have hK := (affineSpaceCoord_of_mvPoly (.of K)).symm
      exact (congrArg eA.hom.appTop hK).trans (by
        change (eA.hom ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).hom ≫ (Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom).appTop _ = _
        rfl)
    have heq_app : (e_V_P₁ ≪≫ e_P₁_P₂ ≪≫ e_P₂_A ≪≫ e_A_R ≪≫ e_R_Mv ≪≫ e_Mv_Poly).hom.appTop ((Scheme.ΓSpecIso (.of Γ(T, U₀.1)[X])).inv Polynomial.X) =
        (IsOpenImmersion.lift A1.ι (V₀.ι ≫ p_D) hsub_A).appTop xA1 := by
      dsimp only [e_R_Mv, e_Mv_Poly, e_poly]; simp only [Iso.trans_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [affineSpaceCoord_of_mvPoly Γ(T, U₀.1), hs1, hs2, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hV_snd]
    rw [heq_app]; have htop := opens_topIso_hom_appTop_eq (V := A1) inf_le_right (IsOpenImmersion.lift A1.ι (V₀.ι ≫ p_D) hsub_A) (IsOpenImmersion.lift_fac _ _ _)
    exact (congrArg (fun φ => φ xA1) htop).trans (congrArg (p_D.appLE A1 V₀ inf_le_right) (congrArg A1.topIso.hom hxA1_eq))

private lemma specMap_algebraMap_eq {K κ : Type u} [Field K] [Field κ] (φ : Spec (.of κ) ⟶ Spec (.of K)) :
    let _ : Algebra K κ := ((Scheme.ΓSpecIso (.of K)).inv ≫ φ.appTop ≫ (Scheme.ΓSpecIso (.of κ)).hom).hom.toAlgebra
    Spec.map (CommRingCat.ofHom (algebraMap K κ)) = φ := by
  intro _; apply AlgebraicGeometry.ext_to_Spec
  change (Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap K κ))).appTop = (Scheme.ΓSpecIso (.of K)).inv ≫ φ.appTop
  rw [← Scheme.ΓSpecIso_inv_naturality]
  change ((Scheme.ΓSpecIso (.of K)).inv ≫ φ.appTop ≫ (Scheme.ΓSpecIso (.of κ)).hom) ≫ (Scheme.ΓSpecIso (.of κ)).inv = (Scheme.ΓSpecIso (.of K)).inv ≫ φ.appTop
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

abbrev branchA1Open {K : Type u} [Field K] {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) (U : T.Opens) :
    ((projectiveLine K).toRelativeSmoothCurve.baseChange strT).toScheme.Opens :=
  ((projectiveLine K).toRelativeSmoothCurve.baseChange strT).str ⁻¹ᵁ U ⊓ (pullback.snd strT (projectiveLine K).str) ⁻¹ᵁ A1Open (Spec (.of K))

lemma branchW_le {K : Type u} [Field K] {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)} {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT))
    (U : T.Opens) : covT.toHom ⁻¹ᵁ branchA1Open strT U ≤ qT.str ⁻¹ᵁ U := fun _ h => by
  change qT.str.base _ ∈ U; rw [← covT.over, Scheme.Hom.comp_apply]; exact h.1

private lemma finite_kaehler_of_unramifiedAtInf {K : Type u} [Field K] [CharZero K]
    {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) [IsLocallyNoetherian T] {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT))
    (U₀ : T.affineOpens) (hUinf : U₀.1 ≤ unramifiedAtInfinityOpen strT covT) :
    let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT; let V₀ := branchA1Open strT U₀.1; let W₀ := covT.toHom ⁻¹ᵁ V₀
    IsAffineOpen V₀ ∧ IsAffineOpen W₀ ∧
      let _ : Algebra Γ(D_T.toScheme, V₀) Γ(qT.toScheme, W₀) := (covT.toHom.appLE V₀ W₀ le_rfl).hom.toAlgebra
      let _ : Algebra Γ(T, U₀.1) Γ(D_T.toScheme, V₀) := (D_T.str.appLE U₀.1 V₀ inf_le_left).hom.toAlgebra
      let _ : Algebra Γ(T, U₀.1) Γ(qT.toScheme, W₀) := (qT.str.appLE U₀.1 W₀ (branchW_le covT U₀.1)).hom.toAlgebra
      Module.Finite Γ(T, U₀.1) Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] ∧
        Module.FinitePresentation Γ(T, U₀.1) Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] := by
  intro D_T V₀ W₀
  let p_D : D_T.toScheme ⟶ (projectiveLine K).toScheme := pullback.snd strT (projectiveLine K).str
  obtain ⟨eV₀, _⟩ := affineLineBaseIso strT U₀
  have hV₀ : IsAffineOpen V₀ := IsAffine.of_isIso eV₀.hom
  have _ : IsFinite covT.toHom := covT.finite; have hW₀ : IsAffineOpen W₀ := hV₀.preimage covT.toHom
  let _ : Algebra Γ(D_T.toScheme, V₀) Γ(qT.toScheme, W₀) := (covT.toHom.appLE V₀ W₀ le_rfl).hom.toAlgebra
  let _ : Algebra Γ(T, U₀.1) Γ(D_T.toScheme, V₀) := (D_T.str.appLE U₀.1 V₀ inf_le_left).hom.toAlgebra
  let _ : Algebra Γ(T, U₀.1) Γ(qT.toScheme, W₀) := (qT.str.appLE U₀.1 W₀ (branchW_le covT U₀.1)).hom.toAlgebra
  have _ : IsScalarTower Γ(T, U₀.1) Γ(D_T.toScheme, V₀) Γ(qT.toScheme, W₀) := IsScalarTower.of_algebraMap_eq fun r => by
    change (qT.str.appLE U₀.1 W₀ _).hom r = (covT.toHom.appLE V₀ W₀ le_rfl).hom ((D_T.str.appLE U₀.1 V₀ inf_le_left).hom r)
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ : Γ(T, U₀.1) ⟶ _ => φ r) (appLE_eq_of_eq covT.over.symm _)
  let I_ram := SimplyBranched.Deformation.ramificationIdeal covT; let p_R := I_ram.subschemeι ≫ qT.str
  have hpre_eq : p_R ⁻¹ᵁ U₀.1 = I_ram.subschemeι ⁻¹ᵁ W₀ := by
    refine le_antisymm (fun z hz => ?_) (fun z hz => branchW_le covT U₀.1 hz)
    let x := I_ram.subschemeι.base z
    have hx_supp : x ∈ I_ram.supportSet := I_ram.mem_supportSet_iff_mem_support.mpr (by show x ∈ (I_ram.support : Set _); rw [← I_ram.range_subschemeι]; exact ⟨z, rfl⟩)
    have hx_U : qT.str.base x ∈ U₀.1 := hz; by_contra hxW
    have hxA1 : p_D.base (covT.toHom.base x) ∉ A1Open (Spec (.of K)) := fun h => hxW ⟨by change D_T.str.base (covT.toHom.base x) ∈ U₀.1; rw [← Scheme.Hom.comp_apply, covT.over]; exact hx_U, h⟩
    have hD_cond : p_D ≫ (projectiveLine K).str = D_T.str ≫ strT := pullback.condition.symm
    let y := covT.toHom.base x; let κ : Type u := D_T.toScheme.residueField y; let φ_κ := D_T.toScheme.fromSpecResidueField y ≫ D_T.str ≫ strT
    let _ : Algebra K κ := ((Scheme.ΓSpecIso (.of K)).inv ≫ φ_κ.appTop ≫ (Scheme.ΓSpecIso (.of κ)).hom).hom.toAlgebra
    have hsp : Spec.map (CommRingCat.ofHom (algebraMap K κ)) = φ_κ := specMap_algebraMap_eq φ_κ
    have hg_str : (D_T.toScheme.fromSpecResidueField y ≫ p_D) ≫ (projectiveLine K).str = Spec.map (CommRingCat.ofHom (algebraMap K κ)) := by rw [Category.assoc, hD_cond]; exact hsp.symm
    have hnotA1 : (D_T.toScheme.fromSpecResidueField y ≫ p_D).base (SimplyBranched.Padic.specFieldPoint κ) ∉ A1Open (Spec (.of K)) := by rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]; exact hxA1
    have heq_inf := (notMem_A1Open_iff_eq_infinity (Ω := κ) _ hg_str).mp hnotA1
    have hinf_fst : infinitySection K strT ≫ D_T.str = 𝟙 T := by dsimp only [infinitySection]; erw [pullback.lift_fst]
    have hinf_snd : infinitySection K strT ≫ p_D = strT ≫ (infinityPoint K).1 := by dsimp only [infinitySection, p_D]; erw [pullback.lift_snd]; rfl
    have hfrom_eq : D_T.toScheme.fromSpecResidueField y = (D_T.toScheme.fromSpecResidueField y ≫ D_T.str) ≫ infinitySection K strT := by
      apply pullback.hom_ext
      · change _ = ((D_T.toScheme.fromSpecResidueField y ≫ D_T.str) ≫ infinitySection K strT) ≫ D_T.str; rw [Category.assoc, hinf_fst, Category.comp_id]; rfl
      · change D_T.toScheme.fromSpecResidueField y ≫ p_D = ((D_T.toScheme.fromSpecResidueField y ≫ D_T.str) ≫ infinitySection K strT) ≫ p_D
        rw [Category.assoc, hinf_snd, heq_inf, hsp]; simp only [φ_κ, Category.assoc]
    have hy_inf : y = (infinitySection K strT).base (qT.str.base x) := by
      let pt : Spec (D_T.toScheme.residueField y) := IsLocalRing.closedPoint (D_T.toScheme.residueField y)
      have h1 := congrArg (fun f : Spec (D_T.toScheme.residueField y) ⟶ D_T.toScheme => f.base pt) hfrom_eq
      rw [Scheme.fromSpecResidueField_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h1
      have hDx : D_T.str.base (covT.toHom.base x) = qT.str.base x := by rw [← Scheme.Hom.comp_apply, covT.over]
      exact h1.trans (congrArg (infinitySection K strT).base hDx)
    exact not_unramifiedAt_of_mem_ramificationIdeal_supportSet covT.toHom hx_supp ((mem_unramifiedAtInfinityOpen_iff_forall strT covT _).mp (hUinf hx_U) x hy_inf)
  have _ : IsFinite p_R := SimplyBranched.Deformation.isFinite_ramificationSubscheme strT covT
  have hfin_sub : (p_R.app U₀.1).hom.Finite := p_R.finite_app U₀.1 U₀.2; have _ : LocallyOfFiniteType covT.toHom := inferInstance
  let W_aff : qT.toScheme.affineOpens := ⟨W₀, hW₀⟩; let e_sub := I_ram.subschemeObjIso W_aff; let Q_ring := Γ(qT.toScheme, W₀) ⧸ I_ram.ideal W_aff
  have hfin_Q : Module.Finite Γ(T, U₀.1) Q_ring := by
    let φ_ring : Γ(I_ram.subscheme, p_R ⁻¹ᵁ U₀.1) ≃+* Q_ring := (I_ram.subscheme.presheaf.mapIso (eqToIso hpre_eq.symm).op ≪≫ e_sub).commRingCatIsoToRingEquiv
    let _ : Algebra Γ(T, U₀.1) Γ(I_ram.subscheme, p_R ⁻¹ᵁ U₀.1) := (p_R.app U₀.1).hom.toAlgebra
    let e_alg : Γ(I_ram.subscheme, p_R ⁻¹ᵁ U₀.1) ≃ₐ[Γ(T, U₀.1)] Q_ring :=
      { φ_ring with
        commutes' := fun r => by
          have happ_le : (p_R.app U₀.1) ≫ I_ram.subscheme.presheaf.map (eqToHom hpre_eq.symm).op = qT.str.appLE U₀.1 W₀ (branchW_le covT U₀.1) ≫ I_ram.subschemeι.app W₀ := by
            dsimp only [p_R]
            have hle : I_ram.subschemeι ⁻¹ᵁ W₀ ≤ (I_ram.subschemeι ≫ qT.str) ⁻¹ᵁ U₀.1 := I_ram.subschemeι.preimage_mono (branchW_le covT U₀.1)
            rw [← Scheme.Hom.appLE_eq_app I_ram.subschemeι (U := W₀), ← Scheme.Hom.appLE_eq_app (I_ram.subschemeι ≫ qT.str) (U := U₀.1),
              Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE]
          have hsub : I_ram.subschemeι.app W₀ ≫ e_sub.hom = CommRingCat.ofHom (Ideal.Quotient.mk (I_ram.ideal W_aff)) := by
            rw [I_ram.subschemeι_app W_aff, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          have happ_eq : (p_R.app U₀.1) ≫ I_ram.subscheme.presheaf.map (eqToHom hpre_eq.symm).op ≫ e_sub.hom =
              qT.str.appLE U₀.1 W₀ (branchW_le covT U₀.1) ≫ CommRingCat.ofHom (Ideal.Quotient.mk (I_ram.ideal W_aff)) := by
            rw [← Category.assoc, happ_le, Category.assoc, hsub]
          change ((p_R.app U₀.1) ≫ I_ram.subscheme.presheaf.map (eqToHom hpre_eq.symm).op ≫ e_sub.hom) r = _
          exact congrArg (fun f => f r) happ_eq }
    have _ : Module.Finite Γ(T, U₀.1) Γ(I_ram.subscheme, p_R ⁻¹ᵁ U₀.1) := RingHom.finite_algebraMap.mp hfin_sub
    exact Module.Finite.equiv e_alg.toLinearEquiv
  have hft_cov : Algebra.FiniteType Γ(D_T.toScheme, V₀) Γ(qT.toScheme, W₀) :=
    RingHom.finiteType_algebraMap.mp (covT.toHom.finiteType_appLE hV₀ hW₀ le_rfl)
  have _ : Module.Finite Γ(qT.toScheme, W₀) Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] := KaehlerDifferential.finite _ _
  have hideal_ann : I_ram.ideal W_aff ≤ Module.annihilator Γ(qT.toScheme, W₀) Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] := by
    rw [show I_ram.ideal W_aff = fittingIdeal (R := Γ(qT.toScheme, W₀)) (M := Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)]) 0 from by
      have _ := SimplyBranched.Deformation.isFiniteType_cotangentSheaf covT.toHom; have _ := SimplyBranched.Deformation.isQuasicoherent_cotangentSheaf covT.toHom
      let eSec := SimplyBranched.Deformation.cotangentSheafSectionsEquiv covT.toHom hV₀ hW₀ le_rfl
      have _ : Module.Finite Γ(qT.toScheme, W_aff.1) Γ(Stacks.Smooth.cotangentSheaf covT.toHom, W_aff.1) := Module.Finite.equiv eSec.symm
      dsimp only [I_ram, SimplyBranched.Deformation.ramificationIdeal, SimplyBranched.Deformation.ramificationIdealOfHom]
      rw [AlgebraicGeometry.fittingIdeal_ideal (Stacks.Smooth.cotangentSheaf covT.toHom) 0 W_aff, fittingIdeal_eq_of_linearEquiv_int eSec 0]]
    exact (fittingIdeal_basic_properties.{u, u, u, u} (R := Γ(qT.toScheme, W₀)) (M := Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)])).2.2.2.2.2.1
  have htor : Module.IsTorsionBySet Γ(qT.toScheme, W₀) Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] (I_ram.ideal W_aff) :=
    (Module.isTorsionBySet_iff_subset_annihilator (R := Γ(qT.toScheme, W₀)) (M := Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)])).mpr hideal_ann
  let _ : Module Q_ring Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] := htor.module
  have _ : IsScalarTower Γ(T, U₀.1) Q_ring Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] :=
    { smul_assoc := fun r q m => by obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q; exact smul_assoc r s m }
  have _ : IsScalarTower Γ(qT.toScheme, W₀) Q_ring Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : Module.Finite Q_ring Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] := Module.Finite.of_restrictScalars_finite Γ(qT.toScheme, W₀) Q_ring _
  have _ : Module.Finite Γ(T, U₀.1) Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)] := Module.Finite.trans Q_ring _
  have _ : IsNoetherianRing Γ(T, U₀.1) := IsLocallyNoetherian.component_noetherian U₀
  exact ⟨hV₀, hW₀, inferInstance, Module.finitePresentation_of_finite _ _⟩

/-- Extract an `R`-algebra equivalence `Γ(X, U) ≃ₐ[R] S` from `e : U.toScheme ≅ Spec (.of S)`. -/
noncomputable def algEquivOfOpensIsoSpec {X : Scheme.{u}} {U : X.Opens} {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra R Γ(X, U)]
    (e : U.toScheme ≅ Spec (.of S)) (hcomm : ∀ r : R, U.topIso.hom (e.hom.appTop ((Scheme.ΓSpecIso (.of S)).inv (algebraMap R S r))) = algebraMap R Γ(X, U) r) :
    Γ(X, U) ≃ₐ[R] S :=
  let eTop : Γ(Spec (.of S), ⊤) ≅ Γ(U.toScheme, ⊤) :=
    { hom := e.hom.appTop, inv := e.inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop] }
  AlgEquiv.symm { ((Scheme.ΓSpecIso (.of S)).symm ≪≫ eTop ≪≫ U.topIso).commRingCatIsoToRingEquiv with commutes' := fun r => hcomm r }

lemma chartAlg_isScalarTower {K : Type u} [Field K] {X Y : Scheme.{u}} {strX : X ⟶ Spec (.of K)} {strY : Y ⟶ Spec (.of K)}
    (f : X ⟶ Y) (hf : f ≫ strY = strX) {V : Y.Opens} {W : X.Opens} (hWV : W ≤ f ⁻¹ᵁ V) :
    let _ : Algebra K Γ(Y, V) := SimplyBranched.Padic.chartAlg strY V; let _ : Algebra K Γ(X, W) := SimplyBranched.Padic.chartAlg strX W
    let _ : Algebra Γ(Y, V) Γ(X, W) := (f.appLE V W hWV).hom.toAlgebra; IsScalarTower K Γ(Y, V) Γ(X, W) := by
  intro _ _ _; refine IsScalarTower.of_algebraMap_eq fun c => ?_
  change ((Scheme.ΓSpecIso (.of K)).inv ≫ strX.appLE ⊤ W (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)).hom c = (f.appLE V W hWV).hom (((Scheme.ΓSpecIso (.of K)).inv ≫ strY.appLE ⊤ V (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)).hom c)
  rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE_comp_appLE]; exact congrArg (fun φ : CommRingCat.of K ⟶ Γ(X, W) => φ c) (congrArg ((Scheme.ΓSpecIso (.of K)).inv ≫ ·) (appLE_eq_of_eq hf.symm _))

private noncomputable def affineLineRingEquiv {K : Type u} [Field K] {T : Scheme.{u}}
    (strT : T ⟶ Spec (.of K)) (U₀ : T.affineOpens) :
    let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT
    let p_D : D_T.toScheme ⟶ (projectiveLine K).toScheme := pullback.snd strT (projectiveLine K).str
    let V₀ : D_T.toScheme.Opens := D_T.str ⁻¹ᵁ U₀.1 ⊓ p_D ⁻¹ᵁ A1Open (Spec (.of K))
    let _ : Algebra Γ(T, U₀.1) Γ(D_T.toScheme, V₀) := (D_T.str.appLE U₀.1 V₀ inf_le_left).hom.toAlgebra
    { eA : Γ(D_T.toScheme, V₀) ≃ₐ[Γ(T, U₀.1)] Γ(T, U₀.1)[X] //
      eA (p_D.appLE (A1Open (Spec (.of K))) V₀ inf_le_right (A1Coord K)) = Polynomial.X } := by
  intro D_T p_D V₀ _
  obtain ⟨eV₀, he_over, he_X⟩ := affineLineBaseIso strT U₀; let R₀ := Γ(T, U₀.1)
  have hcomm : ∀ r : R₀, V₀.topIso.hom (eV₀.hom.appTop
      ((Scheme.ΓSpecIso (.of R₀[X])).inv (Polynomial.C r))) = algebraMap R₀ Γ(D_T.toScheme, V₀) r := fun r => by
    change ((Scheme.ΓSpecIso (.of R₀[X])).inv ≫ eV₀.hom.appTop ≫ V₀.topIso.hom)
      ((CommRingCat.ofHom Polynomial.C) r) = (D_T.str.appLE U₀.1 V₀ inf_le_left).hom r
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop_assoc,
      he_over, Scheme.Hom.comp_appTop_assoc, U₀.2.isoSpec_hom_appTop]; dsimp only [R₀]
    change ((Scheme.ΓSpecIso Γ(T, U₀.1)).inv ≫ (Scheme.ΓSpecIso Γ(T, U₀.1)).hom ≫ U₀.1.topIso.inv ≫ _ ≫ V₀.topIso.hom) r = _
    rw [(Scheme.ΓSpecIso Γ(T, U₀.1)).inv_hom_id_assoc]; erw [opens_topIso_hom_appTop_eq (U := V₀) (V := U₀.1) inf_le_left _ (IsOpenImmersion.lift_fac _ _ _)]; rw [Iso.inv_hom_id_assoc]
  let eA := algEquivOfOpensIsoSpec eV₀ hcomm
  refine ⟨eA, eA.symm.injective (by rw [AlgEquiv.symm_apply_apply]; dsimp only [eA, algEquivOfOpensIsoSpec]; exact he_X.symm)⟩

noncomputable def tensorPolyEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : S ⊗[R] R[X] ≃ₐ[S] S[X] :=
  let f : S ⊗[R] R[X] →ₐ[S] S[X] :=
    Algebra.TensorProduct.liftEquivRight R S R[X] S[X] (Polynomial.mapAlgHom (Algebra.ofId R S))
  let g : S[X] →ₐ[S] S ⊗[R] R[X] := Polynomial.aeval (1 ⊗ₜ[R] Polynomial.X)
  AlgEquiv.ofAlgHom f g (by ext; simp [f, g]) <| AlgHom.restrictScalars_injective R <| Algebra.TensorProduct.ext
    (by ext s; simp [f, g, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.algebraMap_apply]) (by ext; simp [f, g])

section KaehlerPushout
variable (R S A A' B B' : Type u) [CommRing R] [CommRing S] [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra R A'] [Algebra S A']
  [IsScalarTower R S A'] [Algebra A A'] [IsScalarTower R A A'] [Algebra R B'] [Algebra S B'] [IsScalarTower R S B']
  [Algebra A B'] [Algebra A' B'] [Algebra B B'] [IsScalarTower R A B'] [IsScalarTower R A' B'] [IsScalarTower S A' B']
  [IsScalarTower R B B'] [IsScalarTower A B B'] [IsScalarTower A A' B'] [Algebra.IsPushout R S A A'] [Algebra.IsPushout R S B B']

noncomputable def kaehler_baseChange_pushout_equiv : (S ⊗[R] Ω[B ⁄ A]) ≃ₗ[S] Ω[B' ⁄ A'] :=
  have _ : Algebra.IsPushout R A S A' := .symm inferInstance; have _ : Algebra.IsPushout R B S B' := .symm inferInstance
  have _ : Algebra.IsPushout A B A' B' := (Algebra.IsPushout.comp_iff (R := R) (S := A) (T := B) (R' := S) (S' := A') (T' := B')).mp inferInstance
  have _ : Algebra.IsPushout A A' B B' := .symm inferInstance
  (Algebra.IsPushout.cancelBaseChange R S A A' Ω[B ⁄ A]).symm.trans ((KaehlerDifferential.tensorKaehlerEquivBase A A' B B').restrictScalars S)

omit [IsScalarTower R A B'] in
lemma kaehler_baseChange_pushout_equiv_smul (a : A) (z : S ⊗[R] Ω[B ⁄ A]) :
    kaehler_baseChange_pushout_equiv R S A A' B B' ((Algebra.lsmul R R Ω[B ⁄ A] (algebraMap A B a)).baseChange S z) =
      algebraMap A' B' (algebraMap A A' a) • kaehler_baseChange_pushout_equiv R S A A' B B' z := by
  have _ : Algebra.IsPushout R A S A' := .symm inferInstance; have _ : Algebra.IsPushout R B S B' := .symm inferInstance
  have _ : Algebra.IsPushout A B A' B' := (Algebra.IsPushout.comp_iff (R := R) (S := A) (T := B) (R' := S) (S' := A') (T' := B')).mp inferInstance
  have _ : Algebra.IsPushout A A' B B' := .symm inferInstance
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    have hsm : (Algebra.IsPushout.cancelBaseChange R S A A' Ω[B ⁄ A]).symm (s ⊗ₜ[R] (algebraMap A B a • m)) =
        algebraMap A A' a • (Algebra.IsPushout.cancelBaseChange R S A A' Ω[B ⁄ A]).symm (s ⊗ₜ[R] m) := by
      rw [IsScalarTower.algebraMap_smul B a m, Algebra.IsPushout.cancelBaseChange_symm_tmul,
        Algebra.IsPushout.cancelBaseChange_symm_tmul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
    rw [LinearMap.baseChange_tmul]
    show (KaehlerDifferential.tensorKaehlerEquivBase A A' B B')
      ((Algebra.IsPushout.cancelBaseChange R S A A' Ω[B ⁄ A]).symm (s ⊗ₜ[R] (algebraMap A B a • m))) = _
    rw [hsm, LinearEquiv.map_smul, IsScalarTower.algebraMap_smul B' (algebraMap A A' a)]; rfl
  | add _ _ hx hy => rw [map_add, map_add, map_add, smul_add, hx, hy]
end KaehlerPushout

lemma relCover_isScalarTower {T D X : Scheme.{u}} (f : X ⟶ D) (strD : D ⟶ T) (strX : X ⟶ T)
    (hf : f ≫ strD = strX) {U : T.Opens} {V : D.Opens} {W : X.Opens}
    (hVU : V ≤ strD ⁻¹ᵁ U) (hWV : W ≤ f ⁻¹ᵁ V) (hWU : W ≤ strX ⁻¹ᵁ U) :
    let _ : Algebra Γ(T, U) Γ(D, V) := (strD.appLE U V hVU).hom.toAlgebra
    let _ : Algebra Γ(D, V) Γ(X, W) := (f.appLE V W hWV).hom.toAlgebra
    let _ : Algebra Γ(T, U) Γ(X, W) := (strX.appLE U W hWU).hom.toAlgebra
    IsScalarTower Γ(T, U) Γ(D, V) Γ(X, W) := by
  intro _ _ _; refine IsScalarTower.of_algebraMap_eq fun r => ?_
  change (strX.appLE U W hWU).hom r = (f.appLE V W hWV).hom ((strD.appLE U V hVU).hom r)
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]; exact congrArg (fun φ => φ r) (appLE_eq_of_eq hf.symm hWU)

lemma isPushout_of_specPullback {Ω : Type u} [Field Ω] {T X Y : Scheme.{u}} {f : Spec (.of Ω) ⟶ T} {iX : X ⟶ T}
    {iY : Y ⟶ Spec (.of Ω)} {g : Y ⟶ X} (H : IsPullback g iY iX f) {U : T.Opens} (hU : IsAffineOpen U)
    {UX : X.Opens} (hUX : IsAffineOpen UX) (hsub : UX ≤ iX ⁻¹ᵁ U) {UY : Y.Opens} (hUY : UY = g ⁻¹ᵁ UX)
    (htU : f.base (IsLocalRing.closedPoint Ω) ∈ U) :
    let ht : (⊤ : (Spec (.of Ω)).Opens) ≤ f ⁻¹ᵁ U := fun z _ => by rw [Subsingleton.elim z (IsLocalRing.closedPoint Ω)]; exact htU
    CategoryTheory.IsPushout (iX.appLE U UX hsub) (f.appLE U ⊤ ht ≫ (Scheme.ΓSpecIso (.of Ω)).hom)
      (g.appLE UX UY hUY.le) ((Scheme.ΓSpecIso (.of Ω)).inv ≫ iY.appLE ⊤ UY (fun _ _ => trivial)) := by
  intro ht; have hUY' : UY = g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ ⊤ := by rw [hUY, Scheme.Hom.preimage_top, inf_top_eq]
  exact ((AlgebraicGeometry.isIso_pushoutSection_iff H ht hsub hUY').mp
    (AlgebraicGeometry.isIso_pushoutSection_of_isAffineOpen H ht hsub hUY' hU (isAffineOpen_top _) hUX)).of_iso
      (.refl _) (.refl _) (Scheme.ΓSpecIso (.of Ω)) (.refl _) (by simp) (by simp) (by simp) (by simp)

private lemma kaehler_mapBaseChange_inj_of_fibre {K : Type u} [Field K] [CharZero K]
    {C D : SmoothCurve K} (cov : CurveCover K C D) {V : D.toScheme.Opens} (hV : IsAffineOpen V) (hne_V : Nonempty V)
    (eA : let _ : Algebra K Γ(D.toScheme, V) := SimplyBranched.Padic.chartAlg D.str V; Γ(D.toScheme, V) ≃ₐ[K] K[X]) :
    let A_K := Γ(D.toScheme, V); let W_K := cov.toHom ⁻¹ᵁ V; let B_K := Γ(C.toScheme, W_K)
    let _ : Algebra K A_K := SimplyBranched.Padic.chartAlg D.str V; let _ : Algebra K B_K := SimplyBranched.Padic.chartAlg C.str W_K
    let _ : Algebra A_K B_K := (cov.toHom.appLE V W_K le_rfl).hom.toAlgebra
    have _ := chartAlg_isScalarTower cov.toHom cov.over (le_rfl : W_K ≤ cov.toHom ⁻¹ᵁ V)
    Function.Injective fun b : B_K => b • KaehlerDifferential.D K B_K (algebraMap A_K B_K (eA.symm (Polynomial.X : K[X]))) := by
  intro A_K W_K B_K _ _ _ _ b₁ b₂ hbb
  have _ : IsFinite cov.toHom := cov.finite; have _ : Flat cov.toHom := cov.flat; have hWK : IsAffineOpen W_K := hV.preimage cov.toHom
  have hne_WK : Nonempty W_K := by
    obtain ⟨⟨y, hy⟩⟩ := hne_V; obtain ⟨x, hx⟩ := (inferInstance : AlgebraicGeometry.Surjective cov.toHom).surj y
    exact ⟨⟨x, by change cov.toHom.base x ∈ V; rw [hx]; exact hy⟩⟩
  have _ : IsDomain B_K := @IsIntegral.component_integral C.toScheme (SimplyBranched.smoothCurve_isIntegral C) W_K hne_WK
  have _ : IsDomain A_K := @MulEquiv.isDomain A_K K[X] _ _ _ eA.toMulEquiv
  have instFlatAB : Module.Flat A_K B_K := RingHom.flat_algebraMap_iff.mp (cov.toHom.flat_appLE hV hWK le_rfl)
  have hinj_AB : Function.Injective (algebraMap A_K B_K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mp (@Module.Flat.isTorsionFree A_K B_K _ _ _ instFlatAB)
  have _ : Module.Finite A_K B_K := RingHom.finite_algebraMap.mp (by change (cov.toHom.appLE V W_K le_rfl).hom.Finite; rw [Scheme.Hom.appLE_eq_app]; exact cov.toHom.finite_app V hV)
  have _ : Algebra.IsIntegral A_K B_K := Algebra.IsIntegral.of_finite A_K B_K
  let L_A := FractionRing A_K; let L_B := FractionRing B_K
  have _ : IsScalarTower K A_K L_B := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K B_K L_B c, IsScalarTower.algebraMap_apply K A_K B_K c, ← IsScalarTower.algebraMap_apply A_K B_K L_B]
  have _ : FaithfulSMul A_K L_B := (faithfulSMul_iff_algebraMap_injective A_K L_B).mpr ((IsFractionRing.injective B_K L_B).comp hinj_AB)
  let _ : Algebra L_A L_B := FractionRing.liftAlgebra A_K L_B
  have _ : IsScalarTower A_K L_A L_B := FractionRing.isScalarTower_liftAlgebra A_K L_B
  have _ : Algebra.IsAlgebraic L_A L_B := isAlgebraic_of_isFractionRing A_K B_K L_A L_B
  have _ : CharZero A_K := charZero_of_injective_algebraMap (R := K) (A := A_K) fun _ _ h => Polynomial.C_injective (by have := congrArg eA h; rw [AlgEquiv.commutes, AlgEquiv.commutes] at this; exact this)
  have _ : CharZero L_A := charZero_of_injective_algebraMap (IsFractionRing.injective A_K L_A)
  have _ : Algebra.IsIntegral L_A L_B := Algebra.IsAlgebraic.isIntegral; have _ : Algebra.IsSeparable L_A L_B := Algebra.IsSeparable.of_integral L_A L_B
  have _ : Algebra.FormallyEtale L_A L_B := Algebra.FormallyEtale.of_isSeparable L_A L_B
  have _ : Algebra.FormallyEtale A_K L_A := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A_K)
  have _ : Algebra.FormallyEtale A_K L_B := Algebra.FormallyEtale.comp A_K L_A L_B
  let δ : Derivation K A_K A_K :=
    { toLinearMap :=
        { toFun := fun a => eA.symm ((eA a).derivative), map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by rw [map_smul, Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul, ← Polynomial.smul_eq_C_mul, map_smul]; rfl }
      map_one_eq_zero' := by simp, leibniz' := fun _ _ => by simp [Polynomial.derivative_mul, add_comm, mul_comm, smul_eq_mul] }
  have hDx_ne : KaehlerDifferential.D K L_B (algebraMap A_K L_B (eA.symm (Polynomial.X : K[X]))) ≠ 0 := fun h0 => by
    have h1 : (1 : L_B) ⊗ₜ[A_K] KaehlerDifferential.D K A_K (eA.symm (Polynomial.X : K[X])) = 0 := by
      rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K A_K L_B, h0, map_zero]
    have h2 := congrArg (TensorProduct.AlgebraTensorModule.rid A_K L_B L_B) (congrArg (LinearMap.lTensor L_B δ.liftKaehlerDifferential) h1)
    simp only [map_zero, LinearMap.lTensor_tmul, Derivation.liftKaehlerDifferential_comp_D, TensorProduct.AlgebraTensorModule.rid_tmul] at h2
    have hδX : δ (eA.symm (Polynomial.X : K[X])) = 1 := by change eA.symm ((eA (eA.symm (Polynomial.X : K[X]))).derivative) = 1; rw [AlgEquiv.apply_symm_apply, Polynomial.derivative_X, map_one]
    rw [hδX, one_smul] at h2; exact one_ne_zero h2
  have hsub : (b₁ - b₂) • KaehlerDifferential.D K B_K (algebraMap A_K B_K (eA.symm (Polynomial.X : K[X]))) = 0 := by dsimp only at hbb; rw [sub_smul, hbb, sub_self]
  have hmap : algebraMap B_K L_B (b₁ - b₂) • KaehlerDifferential.D K L_B (algebraMap A_K L_B (eA.symm (Polynomial.X : K[X]))) = 0 := by
    have heq := congrArg (KaehlerDifferential.map K K B_K L_B) hsub
    rwa [map_smul, map_zero, ← IsScalarTower.algebraMap_smul L_B, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply A_K B_K L_B] at heq
  exact sub_eq_zero.mp (IsFractionRing.injective B_K L_B (((smul_eq_zero.mp hmap).resolve_right hDx_ne).trans (map_zero _).symm))

private lemma branchModule_exact_mulD {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] (eA : A ≃ₐ[R] R[X]) :
    Function.Exact
      ((LinearMap.toSpanSingleton B Ω[B ⁄ R] (KaehlerDifferential.D R B (algebraMap A B (eA.symm (Polynomial.X : R[X]))))).restrictScalars R : B →ₗ[R] Ω[B ⁄ R])
      ((KaehlerDifferential.map R A B B).restrictScalars R : Ω[B ⁄ R] →ₗ[R] Ω[B ⁄ A]) := by
  let _ : Algebra R[X] A := eA.symm.toRingHom.toAlgebra
  have _ : IsScalarTower R R[X] A := IsScalarTower.of_algebraMap_eq fun c => (eA.symm.commutes c).symm
  have hDA : ∀ ω : Ω[A ⁄ R], ∃ c : A, ω = c • KaehlerDifferential.D R A (eA.symm Polynomial.X) := fun ω => by
    have hmem : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hmem using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, rfl⟩ := hx; refine ⟨eA.symm (eA a).derivative, ?_⟩
      have hp : KaehlerDifferential.D R R[X] (eA a) = (eA a).derivative • KaehlerDifferential.D R R[X] Polynomial.X := by
        rw [← (KaehlerDifferential.polynomialEquiv R).symm_apply_apply (KaehlerDifferential.D R R[X] (eA a)),
          KaehlerDifferential.polynomialEquiv_D, KaehlerDifferential.polynomialEquiv_symm]
      have hmap := congrArg (KaehlerDifferential.map R R R[X] A) hp
      rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_smul A] at hmap
      exact (congrArg (KaehlerDifferential.D R A) (eA.symm_apply_apply a)).symm.trans hmap
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h1 h2 => obtain ⟨c₁, hc₁⟩ := h1; obtain ⟨c₂, hc₂⟩ := h2; exact ⟨c₁ + c₂, by simp [hc₁, hc₂, add_smul]⟩
    | smul a _ _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨a * c, by simp [hc, mul_smul]⟩
  intro m; refine ⟨fun hm => ?_, fun ⟨b, hb⟩ => ?_⟩
  · obtain ⟨z, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map R A B m).mp hm; clear hm
    induction z using TensorProduct.inductionOn with
    | tmul b ω =>
      obtain ⟨c, rfl⟩ := hDA ω; refine ⟨b * algebraMap A B c, ?_⟩
      change (b * algebraMap A B c) • KaehlerDifferential.D R B (algebraMap A B (eA.symm Polynomial.X)) = _
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul, KaehlerDifferential.map_D, mul_smul, IsScalarTower.algebraMap_smul B c]
    | add _ _ h1 h2 =>
      obtain ⟨b₁, hb₁⟩ := h1; obtain ⟨b₂, hb₂⟩ := h2; refine ⟨b₁ + b₂, ?_⟩
      change (b₁ + b₂) • KaehlerDifferential.D R B (algebraMap A B (eA.symm Polynomial.X)) = _
      rw [add_smul, map_add]; exact congrArg₂ (· + ·) hb₁ hb₂
  · rw [← hb]; change KaehlerDifferential.map R A B B (b • KaehlerDifferential.D R B (algebraMap A B (eA.symm Polynomial.X))) = 0
    rw [map_smul, KaehlerDifferential.map_D]; change b • KaehlerDifferential.D A B (algebraMap A B (eA.symm Polynomial.X)) = 0
    rw [(KaehlerDifferential.D A B).map_algebraMap, smul_zero]

private lemma basicOpen_preimage_isPushout {T X : Scheme.{u}} (strX : X ⟶ T) {U₀ : T.affineOpens}
    {V₀ : X.Opens} (hV₀ : IsAffineOpen V₀) (hVU : V₀ ≤ strX ⁻¹ᵁ U₀.1) (r : Γ(T, U₀.1))
    {V : X.Opens} (hV_eq : V = X.basicOpen ((strX.appLE U₀.1 V₀ hVU).hom r)) :
    let U : T.Opens := T.basicOpen r
    have hVU' : V ≤ strX ⁻¹ᵁ U := by rw [hV_eq, Scheme.basicOpen_appLE]; exact inf_le_right
    have hV_le : V ≤ V₀ := by rw [hV_eq]; exact X.basicOpen_le _
    let _ : Algebra Γ(T, U₀.1) Γ(T, U) := (T.presheaf.map (homOfLE (T.basicOpen_le r)).op).hom.toAlgebra
    let _ : Algebra Γ(T, U₀.1) Γ(X, V₀) := (strX.appLE U₀.1 V₀ hVU).hom.toAlgebra
    let _ : Algebra Γ(X, V₀) Γ(X, V) := (X.presheaf.map (homOfLE hV_le).op).hom.toAlgebra
    let _ : Algebra Γ(T, U) Γ(X, V) := (strX.appLE U V hVU').hom.toAlgebra
    let _ : Algebra Γ(T, U₀.1) Γ(X, V) := (strX.appLE U₀.1 V (hV_le.trans hVU)).hom.toAlgebra
    ∃ (_ : IsScalarTower Γ(T, U₀.1) Γ(T, U) Γ(X, V)) (_ : IsScalarTower Γ(T, U₀.1) Γ(X, V₀) Γ(X, V)),
      Algebra.IsPushout Γ(T, U₀.1) Γ(T, U) Γ(X, V₀) Γ(X, V) := by
  intro U hVU' hV_le _ _ _ _ _
  have _ : IsLocalization.Away r Γ(T, U) := U₀.2.isLocalization_basicOpen r
  have _ : IsLocalization.Away (algebraMap Γ(T, U₀.1) Γ(X, V₀) r) Γ(X, V) := hV₀.isLocalization_of_eq_basicOpen _ _ hV_eq
  have _ : IsScalarTower Γ(T, U₀.1) Γ(T, U) Γ(X, V) := IsScalarTower.of_algebraMap_eq fun s => by
    change (strX.appLE U₀.1 V _).hom s = (strX.appLE U V hVU').hom ((T.presheaf.map (homOfLE (T.basicOpen_le r)).op).hom s); rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  have _ : IsScalarTower Γ(T, U₀.1) Γ(X, V₀) Γ(X, V) := IsScalarTower.of_algebraMap_eq fun s => by
    change (strX.appLE U₀.1 V _).hom s = (X.presheaf.map (homOfLE hV_le).op).hom ((strX.appLE U₀.1 V₀ hVU).hom s); rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have _ : IsLocalization (Algebra.algebraMapSubmonoid Γ(X, V₀) (.powers r)) Γ(X, V) := by rwa [Algebra.algebraMapSubmonoid_powers]
  exact ⟨inferInstance, inferInstance, (Algebra.isPushout_of_isLocalization (.powers r) Γ(T, U) Γ(X, V₀) Γ(X, V)).symm⟩

private lemma nonempty_of_isAffineOpen_domain {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) [IsDomain Γ(X, V)] : Nonempty V :=
  ⟨hV.fromSpec ⟨⊥, Ideal.isPrime_bot⟩, by change ⟨⊥, Ideal.isPrime_bot⟩ ∈ hV.fromSpec ⁻¹ᵁ V; rw [hV.fromSpec_preimage_self]; trivial⟩

private lemma branchModule_free_at_prime {K : Type u} [Field K] [CharZero K]
    {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) [IsLocallyNoetherian T] {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT))
    (t₀ : SimplyBranched.Padic.KPointOver strT) (U₀ : T.affineOpens)
    (ht₀ : t₀.1 (SimplyBranched.Padic.specFieldPoint K) ∈ U₀.1)
    (hV₀ : IsAffineOpen (branchA1Open strT U₀.1)) (hW₀ : IsAffineOpen (covT.toHom ⁻¹ᵁ branchA1Open strT U₀.1))
    (hfin₀ : let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT
      let V₀ := branchA1Open strT U₀.1; let W₀ := covT.toHom ⁻¹ᵁ V₀
      let _ : Algebra Γ(D_T.toScheme, V₀) Γ(qT.toScheme, W₀) := (covT.toHom.appLE V₀ W₀ le_rfl).hom.toAlgebra
      let _ : Algebra Γ(T, U₀.1) Γ(D_T.toScheme, V₀) := (D_T.str.appLE U₀.1 V₀ inf_le_left).hom.toAlgebra
      let _ : Algebra Γ(T, U₀.1) Γ(qT.toScheme, W₀) := (qT.str.appLE U₀.1 W₀ (branchW_le covT U₀.1)).hom.toAlgebra
      Module.Finite Γ(T, U₀.1) Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)])
    (hfp₀ : let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT
      let V₀ := branchA1Open strT U₀.1; let W₀ := covT.toHom ⁻¹ᵁ V₀
      let _ : Algebra Γ(D_T.toScheme, V₀) Γ(qT.toScheme, W₀) := (covT.toHom.appLE V₀ W₀ le_rfl).hom.toAlgebra
      let _ : Algebra Γ(T, U₀.1) Γ(D_T.toScheme, V₀) := (D_T.str.appLE U₀.1 V₀ inf_le_left).hom.toAlgebra
      let _ : Algebra Γ(T, U₀.1) Γ(qT.toScheme, W₀) := (qT.str.appLE U₀.1 W₀ (branchW_le covT U₀.1)).hom.toAlgebra
      Module.FinitePresentation Γ(T, U₀.1) Ω[Γ(qT.toScheme, W₀) ⁄ Γ(D_T.toScheme, V₀)]) :
    let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT
    let V₀ := branchA1Open strT U₀.1; let W₀ := covT.toHom ⁻¹ᵁ V₀
    let R₀ := Γ(T, U₀.1); let A₀ := Γ(D_T.toScheme, V₀); let B₀ := Γ(qT.toScheme, W₀)
    let _ : Algebra R₀ A₀ := (D_T.str.appLE U₀.1 V₀ inf_le_left).hom.toAlgebra
    let _ : Algebra A₀ B₀ := (covT.toHom.appLE V₀ W₀ le_rfl).hom.toAlgebra
    let _ : Algebra R₀ B₀ := (qT.str.appLE U₀.1 W₀ (branchW_le covT U₀.1)).hom.toAlgebra
    let _ : Algebra K R₀ := SimplyBranched.Padic.chartAlg strT U₀.1
    let P₀ := RingHom.ker (SimplyBranched.Padic.chartEquiv strT U₀.2 ⟨t₀, ht₀⟩).toRingHom
    have _ : P₀.IsMaximal := RingHom.ker_isMaximal_of_surjective _
      fun c => ⟨algebraMap K R₀ c, (SimplyBranched.Padic.chartEquiv strT U₀.2 ⟨t₀, ht₀⟩).commutes c⟩
    Module.Free (Localization.AtPrime P₀) (Localization.AtPrime P₀ ⊗[R₀] Ω[B₀ ⁄ A₀]) := by
  intro D_T V₀ W₀ R₀ A₀ B₀ _ _ _ _ P₀ _
  have _ := hfin₀; have _ := hfp₀
  have _ := relCover_isScalarTower covT.toHom D_T.str qT.str covT.over inf_le_left le_rfl (branchW_le covT U₀.1)
  obtain ⟨eA₀, _⟩ := affineLineRingEquiv strT U₀
  let φ_alg := SimplyBranched.Padic.chartEquiv strT U₀.2 ⟨t₀, ht₀⟩
  have hsurj_φ : Function.Surjective φ_alg.toRingHom := fun c => ⟨algebraMap K R₀ c, φ_alg.commutes c⟩
  let R_p := Localization.AtPrime P₀; let κ := R_p ⧸ IsLocalRing.maximalIdeal R_p; let _ : Algebra R₀ K := φ_alg.toRingHom.toAlgebra
  let e_κ_K : κ ≃ₐ[R₀] K := ((IsLocalization.AtPrime.equivQuotMaximalIdeal P₀ R_p).symm.trans (Ideal.quotientEquivAlgOfEq R₀ rfl)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R₀ K) hsurj_φ)
  let g₁ : B₀ →ₗ[R₀] Ω[B₀ ⁄ R₀] :=
    (LinearMap.toSpanSingleton B₀ Ω[B₀ ⁄ R₀] (KaehlerDifferential.D R₀ B₀ (algebraMap A₀ B₀ (eA₀.symm (Polynomial.X : R₀[X]))))).restrictScalars R₀
  have _ : Algebra.Smooth R₀ B₀ := RingHom.smooth_algebraMap.mp (qT.str.smooth_appLE U₀.2 hW₀ (branchW_le covT U₀.1))
  have _ : Module.Flat R₀ Ω[B₀ ⁄ R₀] := Module.Flat.trans R₀ B₀ Ω[B₀ ⁄ R₀]
  have hginj : Function.Injective ((IsLocalRing.maximalIdeal R_p).subtype.lTensor (R_p ⊗[R₀] Ω[B₀ ⁄ R₀])) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have ht₀' : t₀.1.base (IsLocalRing.closedPoint K) ∈ U₀.1 := by
    rw [Subsingleton.elim (IsLocalRing.closedPoint K) (SimplyBranched.Padic.specFieldPoint K)]; exact ht₀
  let p_Dt : (D_T.fibre t₀.1).toScheme ⟶ D_T.toScheme := pullback.snd t₀.1 D_T.str; let p_qt : (qT.fibre t₀.1).toScheme ⟶ qT.toScheme := pullback.snd t₀.1 qT.str
  let V_K := p_Dt ⁻¹ᵁ V₀; let W_K := (covT.fibre t₀.1).toHom ⁻¹ᵁ V_K
  have hpb_comm : (covT.fibre t₀.1).toHom ≫ p_Dt = p_qt ≫ covT.toHom := by
    dsimp only [p_Dt, p_qt, RelativeCurveCover.fibre, RelativeCurveCover.baseChange]; exact pullback.lift_snd _ _ _
  have hWK_eq : W_K = p_qt ⁻¹ᵁ W₀ := by
    ext z; change ((covT.fibre t₀.1).toHom ≫ p_Dt).base z ∈ V₀ ↔ (p_qt ≫ covT.toHom).base z ∈ V₀; rw [hpb_comm]
  let A_K := Γ((D_T.fibre t₀.1).toScheme, V_K); let B_K := Γ((qT.fibre t₀.1).toScheme, W_K)
  let _ : Algebra K A_K := SimplyBranched.Padic.chartAlg (D_T.fibre t₀.1).str V_K; let _ : Algebra K B_K := SimplyBranched.Padic.chartAlg (qT.fibre t₀.1).str W_K
  let _ : Algebra A_K B_K := ((covT.fibre t₀.1).toHom.appLE V_K W_K le_rfl).hom.toAlgebra
  have _ := chartAlg_isScalarTower (covT.fibre t₀.1).toHom (covT.fibre t₀.1).over (le_rfl : W_K ≤ _)
  let _ : Algebra A₀ A_K := (p_Dt.appLE V₀ V_K le_rfl).hom.toAlgebra; let _ : Algebra B₀ B_K := (p_qt.appLE W₀ W_K hWK_eq.le).hom.toAlgebra
  let _ : Algebra R₀ A_K := (RingHom.comp (algebraMap K A_K) (algebraMap R₀ K)).toAlgebra; let _ : Algebra R₀ B_K := (RingHom.comp (algebraMap K B_K) (algebraMap R₀ K)).toAlgebra
  have _ : IsScalarTower R₀ K A_K := IsScalarTower.of_algebraMap_eq fun _ => rfl; have _ : IsScalarTower R₀ K B_K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpb_A : IsPullback p_Dt (D_T.fibre t₀.1).str D_T.str t₀.1 := (IsPullback.of_hasPullback t₀.1 D_T.str).flip
  have hpb_B : IsPullback p_qt (qT.fibre t₀.1).str qT.str t₀.1 := (IsPullback.of_hasPullback t₀.1 qT.str).flip
  have hpo_A := isPushout_of_specPullback hpb_A U₀.2 hV₀ inf_le_left rfl ht₀'
  have hpo_B := isPushout_of_specPullback hpb_B U₀.2 hW₀ (branchW_le covT U₀.1) hWK_eq ht₀'
  have _ : IsScalarTower R₀ A₀ A_K := IsScalarTower.of_algebraMap_eq fun s => congrArg (fun φ => φ.hom s) hpo_A.1.1.symm
  have _ : IsScalarTower R₀ B₀ B_K := IsScalarTower.of_algebraMap_eq fun s => congrArg (fun φ => φ.hom s) hpo_B.1.1.symm
  have _ : Algebra.IsPushout R₀ K A₀ A_K := (CommRingCat.isPushout_iff_isPushout.mp hpo_A).symm; have _ : Algebra.IsPushout R₀ K B₀ B_K := (CommRingCat.isPushout_iff_isPushout.mp hpo_B).symm
  let eA_K : A_K ≃ₐ[K] K[X] := (Algebra.IsPushout.equiv R₀ K A₀ A_K).symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eA₀).trans (tensorPolyEquiv R₀ K))
  have hVK_aff : IsAffineOpen V_K := by
    have : IsAffine U₀.1.toScheme := U₀.2; have : IsAffine (⊤ : (Spec (.of K)).Opens).toScheme := isAffineOpen_top _; have : IsAffine V₀.toScheme := hV₀
    have hVK' : V_K = p_Dt ⁻¹ᵁ V₀ ⊓ (D_T.fibre t₀.1).str ⁻¹ᵁ ⊤ := by ext z; exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
    exact IsAffine.of_isIso (Scheme.Hom.isPullback_resLE hpb_A (fun z _ => by rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]; exact ht₀') inf_le_left hVK').isoPullback.hom
  have _ : IsDomain A_K := @MulEquiv.isDomain A_K K[X] _ _ _ eA_K.toMulEquiv; have hVK_ne : Nonempty V_K := nonempty_of_isAffineOpen_domain hVK_aff
  have hfinj : Function.Injective ((g₁.baseChange R_p).lTensor κ) := by
    let ψ (M : Type u) [AddCommGroup M] [Module R₀ M] : κ ⊗[R_p] (R_p ⊗[R₀] M) ≃ₗ[R₀] K ⊗[R₀] M :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ R_p R_p κ M).restrictScalars R₀ ≪≫ₗ TensorProduct.AlgebraTensorModule.congr e_κ_K.toLinearEquiv (.refl R₀ M)
    have hψ : ((ψ Ω[B₀ ⁄ R₀]).toLinearMap ∘ₗ ((g₁.baseChange R_p).lTensor κ).restrictScalars R₀) = ((g₁.baseChange K).restrictScalars R₀ ∘ₗ (ψ B₀).toLinearMap) := by
      refine LinearMap.ext fun z => ?_; induction z using TensorProduct.inductionOn with
      | tmul q w => induction w using TensorProduct.inductionOn with
        | tmul r b => simp [ψ] | add _ _ h1 h2 => simp only [TensorProduct.tmul_add, map_add, h1, h2]
      | add _ _ h1 h2 => simp only [map_add, h1, h2]
    have hgK : Function.Injective (g₁.baseChange K) := by
      let eB := (Algebra.IsPushout.equiv R₀ K B₀ B_K).toLinearEquiv; let eΩ := KaehlerDifferential.tensorKaehlerEquivBase R₀ K B₀ B_K
      have hx_eq : algebraMap B₀ B_K (algebraMap A₀ B₀ (eA₀.symm (Polynomial.X : R₀[X]))) = algebraMap A_K B_K (eA_K.symm (Polynomial.X : K[X])) := by
        have h1 : eA_K.symm (Polynomial.X : K[X]) = algebraMap A₀ A_K (eA₀.symm (Polynomial.X : R₀[X])) := by
          apply eA_K.injective; simp only [eA_K, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, Algebra.IsPushout.equiv_symm_algebraMap_right, Algebra.TensorProduct.congr_apply, tensorPolyEquiv, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.liftEquivRight_apply]
          change Polynomial.X = (Algebra.TensorProduct.lift (Algebra.ofId K K[X]) (Polynomial.mapAlgHom (Algebra.ofId R₀ K)) _) (1 ⊗ₜ[R₀] eA₀ (eA₀.symm Polynomial.X))
          rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]; exact (Polynomial.map_X (Algebra.ofId R₀ K).toRingHom).symm
        rw [h1]; change (p_qt.appLE W₀ W_K hWK_eq.le).hom ((covT.toHom.appLE V₀ W₀ le_rfl).hom _) = ((covT.fibre t₀.1).toHom.appLE V_K W_K le_rfl).hom ((p_Dt.appLE V₀ V_K le_rfl).hom _)
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
        exact congrArg (fun φ : Γ(D_T.toScheme, V₀) ⟶ Γ((qT.fibre t₀.1).toScheme, W_K) => φ.hom (eA₀.symm Polynomial.X)) (appLE_eq_of_eq hpb_comm.symm _)
      have hcomm : eΩ.toLinearMap ∘ₗ g₁.baseChange K = (LinearMap.toSpanSingleton B_K Ω[B_K ⁄ K] (KaehlerDifferential.D K B_K (algebraMap A_K B_K (eA_K.symm (Polynomial.X : K[X]))))).restrictScalars K ∘ₗ eB.toLinearMap := by
        refine LinearMap.ext fun z => ?_; induction z using TensorProduct.inductionOn with
        | tmul c b =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul, eΩ, eB, KaehlerDifferential.tensorKaehlerEquivBase_tmul, g₁, LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, map_smul, KaehlerDifferential.map_D, hx_eq]
          change c • b • _ = (Algebra.IsPushout.equiv R₀ K B₀ B_K (c ⊗ₜ[R₀] b)) • _
          rw [Algebra.IsPushout.equiv_tmul, mul_smul, IsScalarTower.algebraMap_smul B_K c, IsScalarTower.algebraMap_smul B_K b]
        | add _ _ h1 h2 => simp only [map_add, h1, h2]
      refine fun u v huv => eB.injective (kaehler_mapBaseChange_inj_of_fibre (covT.fibre t₀.1) hVK_aff hVK_ne eA_K ?_)
      have huv' := congrArg eΩ huv; change (eΩ.toLinearMap ∘ₗ g₁.baseChange K) u = (eΩ.toLinearMap ∘ₗ g₁.baseChange K) v at huv'; rw [hcomm] at huv'; exact huv'
    refine fun u v huv => (ψ B₀).injective (hgK ?_)
    have huv' := congrArg (ψ Ω[B₀ ⁄ R₀]) huv
    change ((ψ Ω[B₀ ⁄ R₀]).toLinearMap ∘ₗ ((g₁.baseChange R_p).lTensor κ).restrictScalars R₀) u = ((ψ Ω[B₀ ⁄ R₀]).toLinearMap ∘ₗ ((g₁.baseChange R_p).lTensor κ).restrictScalars R₀) v at huv'
    rw [hψ] at huv'; exact huv'
  let g₂ : Ω[B₀ ⁄ R₀] →ₗ[R₀] Ω[B₀ ⁄ A₀] := (KaehlerDifferential.map R₀ A₀ B₀ B₀).restrictScalars R₀
  have hg₂_surj : Function.Surjective g₂ := KaehlerDifferential.map_surjective (R := R₀) (S := A₀) (B := B₀)
  have hex_p : Function.Exact (g₁.baseChange R_p) (g₂.baseChange R_p) := lTensor_exact R_p (branchModule_exact_mulD eA₀) hg₂_surj
  have hsurj_p : Function.Surjective (g₂.baseChange R_p) := LinearMap.lTensor_surjective R_p hg₂_surj
  apply Module.free_of_maximalIdeal_rTensor_injective; rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  exact lTensor_injective_of_exact_of_exact_of_rTensor_injective hex_p hsurj_p (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp hfinj) hginj

private lemma exists_affine_free_branchModule {K : Type u} [Field K] [CharZero K]
    {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) [IsLocallyNoetherian T] {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT))
    (t₀ : SimplyBranched.Padic.KPointOver strT) (ht₀_inf : t₀.1 (SimplyBranched.Padic.specFieldPoint K) ∈ unramifiedAtInfinityOpen strT covT) :
    ∃ (U : T.affineOpens), t₀.1 (SimplyBranched.Padic.specFieldPoint K) ∈ U.1 ∧ U.1 ≤ unramifiedAtInfinityOpen strT covT ∧
      let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT; let V := branchA1Open strT U.1; let W := covT.toHom ⁻¹ᵁ V
      let _ : Algebra Γ(D_T.toScheme, V) Γ(qT.toScheme, W) := (covT.toHom.appLE V W le_rfl).hom.toAlgebra
      let _ : Algebra Γ(T, U.1) Γ(D_T.toScheme, V) := (D_T.str.appLE U.1 V inf_le_left).hom.toAlgebra
      let _ : Algebra Γ(T, U.1) Γ(qT.toScheme, W) := (qT.str.appLE U.1 W (branchW_le covT U.1)).hom.toAlgebra
      IsAffineOpen V ∧ IsAffineOpen W ∧ Module.Finite Γ(T, U.1) Ω[Γ(qT.toScheme, W) ⁄ Γ(D_T.toScheme, V)] ∧
        Module.Free Γ(T, U.1) Ω[Γ(qT.toScheme, W) ⁄ Γ(D_T.toScheme, V)] := by
  obtain ⟨_, ⟨U₀_op, hU₀, rfl⟩, ht₀, hU₀inf⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open ht₀_inf (unramifiedAtInfinityOpen strT covT).2
  let U₀ : T.affineOpens := ⟨U₀_op, hU₀⟩; let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT
  let V₀ := branchA1Open strT U₀.1; let W₀ := covT.toHom ⁻¹ᵁ V₀
  obtain ⟨hV₀, hW₀, hfin₀, hfp₀⟩ := finite_kaehler_of_unramifiedAtInf strT covT U₀ hU₀inf
  have _ := hfin₀; have _ := hfp₀
  let R₀ := Γ(T, U₀.1); let A₀ := Γ(D_T.toScheme, V₀); let B₀ := Γ(qT.toScheme, W₀)
  let _ : Algebra R₀ A₀ := (D_T.str.appLE U₀.1 V₀ inf_le_left).hom.toAlgebra
  let _ : Algebra A₀ B₀ := (covT.toHom.appLE V₀ W₀ le_rfl).hom.toAlgebra; let _ : Algebra R₀ B₀ := (qT.str.appLE U₀.1 W₀ (branchW_le covT U₀.1)).hom.toAlgebra
  have _ := relCover_isScalarTower covT.toHom D_T.str qT.str covT.over inf_le_left le_rfl (branchW_le covT U₀.1)
  let _ : Algebra K R₀ := SimplyBranched.Padic.chartAlg strT U₀.1
  let φ_alg := SimplyBranched.Padic.chartEquiv strT U₀.2 ⟨t₀, ht₀⟩; let P₀ := RingHom.ker φ_alg.toRingHom
  have hsurj_φ : Function.Surjective φ_alg.toRingHom := fun c => ⟨algebraMap K R₀ c, φ_alg.commutes c⟩
  have _ : P₀.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj_φ
  let R_p := Localization.AtPrime P₀
  have _ : Module.Free R_p (R_p ⊗[R₀] Ω[B₀ ⁄ A₀]) := branchModule_free_at_prime strT covT t₀ U₀ ht₀ hV₀ hW₀ hfin₀ hfp₀
  obtain ⟨r, hr, _, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers P₀.primeCompl (TensorProduct.mk R₀ R_p Ω[B₀ ⁄ A₀] 1) R_p
  let U : T.affineOpens := ⟨T.basicOpen r, U₀.2.basicOpen r⟩
  have htU : t₀.1 (SimplyBranched.Padic.specFieldPoint K) ∈ U.1 := by
    have hmem := congrArg (fun x => x.1.1 (SimplyBranched.Padic.specFieldPoint K)) ((SimplyBranched.Padic.chartEquiv strT U₀.2).symm_apply_apply ⟨t₀, ht₀⟩).symm
    change t₀.1 (SimplyBranched.Padic.specFieldPoint K) ∈ T.basicOpen r; rw [hmem]
    exact (SimplyBranched.Padic.chartEquiv_symm_mem_basicOpen strT U₀.2 φ_alg r).mpr (RingHom.mem_ker.not.mp hr)
  let V := branchA1Open strT U.1; let W := covT.toHom ⁻¹ᵁ V
  have hV_eq : V = D_T.toScheme.basicOpen (algebraMap R₀ A₀ r) := by
    change V = D_T.toScheme.basicOpen ((D_T.str.appLE U₀.1 V₀ inf_le_left).hom r); rw [Scheme.basicOpen_appLE]; ext z; exact ⟨fun h => ⟨⟨T.basicOpen_le r h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have hW_eq : W = qT.toScheme.basicOpen (algebraMap R₀ B₀ r) := by
    change W = qT.toScheme.basicOpen ((qT.str.appLE U₀.1 W₀ (branchW_le covT U₀.1)).hom r); rw [Scheme.basicOpen_appLE]; ext z
    have hcov : D_T.str.base (covT.toHom.base z) ∈ U.1 ↔ qT.str.base z ∈ U.1 := by rw [← Scheme.Hom.comp_apply, covT.over]
    exact ⟨fun h => ⟨⟨T.basicOpen_le r h.1, h.2⟩, hcov.mp h.1⟩, fun h => ⟨hcov.mpr h.2, h.1.2⟩⟩
  let R' := Γ(T, U.1); let A' := Γ(D_T.toScheme, V); let B' := Γ(qT.toScheme, W)
  let _ : Algebra R₀ R' := (T.presheaf.map (homOfLE (T.basicOpen_le r)).op).hom.toAlgebra; let _ : Algebra A₀ A' := (D_T.toScheme.presheaf.map (homOfLE (hV_eq ▸ D_T.toScheme.basicOpen_le _)).op).hom.toAlgebra; let _ : Algebra B₀ B' := (qT.toScheme.presheaf.map (homOfLE (hW_eq ▸ qT.toScheme.basicOpen_le _)).op).hom.toAlgebra
  let _ : Algebra R' A' := (D_T.str.appLE U.1 V inf_le_left).hom.toAlgebra; let _ : Algebra A' B' := (covT.toHom.appLE V W le_rfl).hom.toAlgebra; let _ : Algebra R' B' := (qT.str.appLE U.1 W (branchW_le covT U.1)).hom.toAlgebra
  let _ : Algebra R₀ A' := (D_T.str.appLE U₀.1 V (fun _ h => T.basicOpen_le r h.1)).hom.toAlgebra; let _ : Algebra R₀ B' := (qT.str.appLE U₀.1 W (fun _ h => T.basicOpen_le r (branchW_le covT U.1 h))).hom.toAlgebra
  obtain ⟨_, _, _⟩ := basicOpen_preimage_isPushout D_T.str hV₀ inf_le_left r hV_eq; obtain ⟨_, _, _⟩ := basicOpen_preimage_isPushout qT.str hW₀ (branchW_le covT U₀.1) r hW_eq
  let _ : Algebra A₀ B' := (RingHom.comp (algebraMap B₀ B') (algebraMap A₀ B₀)).toAlgebra; have _ : IsScalarTower A₀ B₀ B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R₀ A₀ B' := IsScalarTower.of_algebraMap_eq fun s => by rw [IsScalarTower.algebraMap_apply R₀ B₀ B', IsScalarTower.algebraMap_apply A₀ B₀ B', ← IsScalarTower.algebraMap_apply R₀ A₀ B₀]
  have _ : IsScalarTower A₀ A' B' := IsScalarTower.of_algebraMap_eq fun a => by change (qT.toScheme.presheaf.map _).hom ((covT.toHom.appLE V₀ W₀ le_rfl).hom a) = (covT.toHom.appLE V W le_rfl).hom ((D_T.toScheme.presheaf.map _).hom a); rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have _ := relCover_isScalarTower covT.toHom D_T.str qT.str covT.over inf_le_left le_rfl (branchW_le covT U.1)
  have _ : IsScalarTower R₀ A' B' := IsScalarTower.of_algebraMap_eq fun s => by rw [IsScalarTower.algebraMap_apply R₀ R' B', IsScalarTower.algebraMap_apply R₀ R' A', ← IsScalarTower.algebraMap_apply R' A' B']
  have _ : IsLocalization.Away r R' := U₀.2.isLocalization_basicOpen r
  let L := Localization (.powers r); let _ := Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers r) Ω[B₀ ⁄ A₀]); let _ : Algebra L R' := (IsLocalization.algEquiv (.powers r) L R').toRingHom.toAlgebra
  have _ : IsScalarTower R₀ L R' := IsScalarTower.of_algebraMap_eq fun s => ((IsLocalization.algEquiv (.powers r) L R').commutes s).symm; have _ : Module.Free R' (R' ⊗[R₀] Ω[B₀ ⁄ A₀]) := Module.Free.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ L R' R' Ω[B₀ ⁄ A₀])
  let e_loc := kaehler_baseChange_pushout_equiv R₀ R' A₀ A' B₀ B'
  exact ⟨U, htU, (T.basicOpen_le r).trans hU₀inf, by change IsAffineOpen V; rw [hV_eq]; exact hV₀.basicOpen _, by change IsAffineOpen W; rw [hW_eq]; exact hW₀.basicOpen _, Module.Finite.equiv e_loc, Module.Free.of_equiv e_loc⟩

/-- `Γ(D_T, branchA1Open strT U)`-algebra structure on `Γ(qT, covT⁻¹(branchA1Open strT U))`. -/
abbrev branchCovAlg {K : Type u} [Field K] {T : Scheme.{u}} (strT : T ⟶ Spec (.of K))
    {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT))
    (U : T.Opens) :
    Algebra Γ(((projectiveLine K).toRelativeSmoothCurve.baseChange strT).toScheme, branchA1Open strT U)
      Γ(qT.toScheme, covT.toHom ⁻¹ᵁ branchA1Open strT U) :=
  (covT.toHom.appLE (branchA1Open strT U) (covT.toHom ⁻¹ᵁ branchA1Open strT U) le_rfl).hom.toAlgebra

/-- `Γ(T, U)`-algebra structure on `Γ(D_T, branchA1Open strT U)`. -/
abbrev branchBaseAlg {K : Type u} [Field K] {T : Scheme.{u}} (strT : T ⟶ Spec (.of K))
    (U : T.Opens) :
    Algebra Γ(T, U)
      Γ(((projectiveLine K).toRelativeSmoothCurve.baseChange strT).toScheme, branchA1Open strT U) :=
  (((projectiveLine K).toRelativeSmoothCurve.baseChange strT).str.appLE U (branchA1Open strT U) inf_le_left).hom.toAlgebra

/-- `Γ(T, U)`-algebra structure on `Γ(qT, covT⁻¹(branchA1Open strT U))`. -/
abbrev branchSrcAlg {K : Type u} [Field K] {T : Scheme.{u}} (strT : T ⟶ Spec (.of K))
    {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT))
    (U : T.Opens) :
    Algebra Γ(T, U) Γ(qT.toScheme, covT.toHom ⁻¹ᵁ branchA1Open strT U) :=
  (qT.str.appLE U (covT.toHom ⁻¹ᵁ branchA1Open strT U) (branchW_le covT U)).hom.toAlgebra

/-- Local weighted branch polynomial data around a `K`-point `t₀` unramified at `∞`. -/
structure BranchPolyData {K : Type u} [Field K] {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT)) (t₀ : SimplyBranched.Padic.KPointOver strT) where
  U : T.Opens
  isAffine : IsAffineOpen U
  ht₀ : t₀.1 (SimplyBranched.Padic.specFieldPoint K) ∈ U
  hUinf : U ≤ unramifiedAtInfinityOpen strT covT
  isAffineV : IsAffineOpen (branchA1Open strT U)
  isAffineW : IsAffineOpen (covT.toHom ⁻¹ᵁ branchA1Open strT U)
  finite_branchMod :
    let _ := branchCovAlg strT covT U; let _ := branchBaseAlg strT U; let _ := branchSrcAlg strT covT U
    Module.Finite Γ(T, U) Ω[Γ(qT.toScheme, covT.toHom ⁻¹ᵁ branchA1Open strT U) ⁄
      Γ(((projectiveLine K).toRelativeSmoothCurve.baseChange strT).toScheme, branchA1Open strT U)]
  free_branchMod :
    let _ := branchCovAlg strT covT U; let _ := branchBaseAlg strT U; let _ := branchSrcAlg strT covT U
    Module.Free Γ(T, U) Ω[Γ(qT.toScheme, covT.toHom ⁻¹ᵁ branchA1Open strT U) ⁄
      Γ(((projectiveLine K).toRelativeSmoothCurve.baseChange strT).toScheme, branchA1Open strT U)]
  F_R' : Γ(T, U)[X]
  F_R'_eq :
    let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT; let p_D := pullback.snd strT (projectiveLine K).str
    let _ := branchCovAlg strT covT U; let _ := branchBaseAlg strT U; let _ := branchSrcAlg strT covT U
    have _ := relCover_isScalarTower covT.toHom D_T.str qT.str covT.over inf_le_left le_rfl (branchW_le covT U)
    F_R' = LinearMap.charpoly (Algebra.lsmul Γ(T, U) Γ(T, U)
      Ω[Γ(qT.toScheme, covT.toHom ⁻¹ᵁ branchA1Open strT U) ⁄ Γ(D_T.toScheme, branchA1Open strT U)]
      (algebraMap Γ(D_T.toScheme, branchA1Open strT U) Γ(qT.toScheme, covT.toHom ⁻¹ᵁ branchA1Open strT U)
        (p_D.appLE (A1Open (Spec (.of K))) (branchA1Open strT U) inf_le_right (A1Coord K))))
  F : SimplyBranched.Padic.KPointOver strT → K[X]
  F_def : ∀ (t : SimplyBranched.Padic.KPointOver strT) (ht : t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ U),
    let _ := SimplyBranched.Padic.chartAlg strT U
    F t = F_R'.map (SimplyBranched.Padic.chartEquiv strT isAffine ⟨t, ht⟩).toRingHom
  F_ne_zero : F t₀ ≠ 0
  F_natDegree_eq : ∀ t : SimplyBranched.Padic.KPointOver strT, t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ U → (F t).natDegree = (F t₀).natDegree

theorem BranchPolyData.continuousAt_coeff {K : Type u} [NontriviallyNormedField K] {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)} {qT : RelativeSmoothCurve T}
    {covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT)} {t₀ : SimplyBranched.Padic.KPointOver strT} (data : BranchPolyData strT covT t₀) (i : ℕ) :
    @ContinuousAt _ K (@SimplyBranched.Padic.padicTopology K _ _ T strT) _ (fun t => (data.F t).coeff i) t₀ := by
  let _ := SimplyBranched.Padic.padicTopology strT
  have hcont_sub : Continuous (fun t : { t | t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ data.U } => (data.F t.1).coeff i) := by
    let _ := SimplyBranched.Padic.chartAlg strT data.U; let _ := SimplyBranched.Padic.algHomPadicTopology K Γ(T, data.U)
    rw [show (fun t : { t | t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ data.U } => (data.F t.1).coeff i) =
      fun t => (SimplyBranched.Padic.chartEquiv strT data.isAffine t) (data.F_R'.coeff i) from funext fun t => by rw [data.F_def t.1 t.2, Polynomial.coeff_map]; rfl]
    exact (SimplyBranched.Padic.algHomPadic_continuous_eval (data.F_R'.coeff i)).comp (SimplyBranched.Padic.continuous_chartEval strT data.isAffine)
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt ((SimplyBranched.Padic.isOpen_chartDomain strT data.isAffine).mem_nhds data.ht₀)

theorem exists_branchPolyData {K : Type u} [Field K] [CharZero K] {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) [IsLocallyNoetherian T] {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT)) (t₀ : SimplyBranched.Padic.KPointOver strT)
    (ht₀_inf : t₀.1 (SimplyBranched.Padic.specFieldPoint K) ∈ unramifiedAtInfinityOpen strT covT) : Nonempty (BranchPolyData strT covT t₀) := by
  classical
  obtain ⟨U, ht₀, hUinf, hV, hW, hfin, hfree⟩ := exists_affine_free_branchModule strT covT t₀ ht₀_inf
  let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT; let p_D := pullback.snd strT (projectiveLine K).str
  let _ := branchCovAlg strT covT U.1; let _ := branchBaseAlg strT U.1; let _ := branchSrcAlg strT covT U.1
  have _ := relCover_isScalarTower covT.toHom D_T.str qT.str covT.over inf_le_left le_rfl (branchW_le covT U.1)
  let F_R' := LinearMap.charpoly (Algebra.lsmul Γ(T, U.1) Γ(T, U.1)
    Ω[Γ(qT.toScheme, covT.toHom ⁻¹ᵁ branchA1Open strT U.1) ⁄ Γ(D_T.toScheme, branchA1Open strT U.1)]
    (algebraMap Γ(D_T.toScheme, branchA1Open strT U.1) Γ(qT.toScheme, covT.toHom ⁻¹ᵁ branchA1Open strT U.1)
      (p_D.appLE (A1Open (Spec (.of K))) (branchA1Open strT U.1) inf_le_right (A1Coord K))))
  let _ := SimplyBranched.Padic.chartAlg strT U.1
  have hmo : F_R'.Monic := LinearMap.charpoly_monic _; let F : SimplyBranched.Padic.KPointOver strT → K[X] := fun t => if ht : t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ U.1 then F_R'.map (SimplyBranched.Padic.chartEquiv strT U.2 ⟨t, ht⟩).toRingHom else 0
  have hF_def : ∀ t ht, F t = F_R'.map (SimplyBranched.Padic.chartEquiv strT U.2 ⟨t, ht⟩).toRingHom := fun t ht => by dsimp only [F]; simp only [ht, ↓reduceDIte]
  exact ⟨⟨U.1, U.2, ht₀, hUinf, hV, hW, hfin, hfree, F_R', rfl, F, hF_def, by rw [hF_def t₀ ht₀]; exact (hmo.map _).ne_zero, fun t ht => by rw [hF_def t ht, hF_def t₀ ht₀, hmo.natDegree_map _, hmo.natDegree_map _]⟩⟩

end BranchModuleAndPoly

end SimplyBranched.Conductors
