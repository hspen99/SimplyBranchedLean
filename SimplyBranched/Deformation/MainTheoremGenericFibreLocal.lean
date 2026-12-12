/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.Deformation.Definitions
public import SimplyBranched.Deformation.FormalSplitting
public import SimplyBranched.Deformation.FormalTrunc
public import SimplyBranched.Deformation.GoodLocus
public import SimplyBranched.Deformation.GoodLocusConormal
public import SimplyBranched.Deformation.SimplyBranchedHelpers
public import SimplyBranched.Deformation.SimplyBranchedOpen
public import SimplyBranched.FixedSource.CurveFoundations
public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Local formal-splitting bridge for the generic fibre of a formal deformation

Local formal-completion / `FormalSplitting` bridge producing the `∑ (e_z - 1)` pairwise distinct
ramified points on `𝒟_inf.cover.fibre q_η_geom` (`exists_ramifiedCluster_genericGeomFibre`), ready
to glue with `MainTheoremGenericFibreBase`:
1. `ClusterIdx` (`card_clusterIdx_eq`) and uniformizer-invariant `GoodLocus` nonvanishing / separation.
2. `dvr_taylor_decomp` and `FormalBranchChart` (`liftStalk`, `chosenBranchChart`).
3. `evalJetL` and `evalJetL_dvrLift` (`Ω[[t]][[x]] →+* DualNumber L` + adic chain-rule vanishing).
4. `ramificationIdxAt_ge_two_of_jet` and `eq_special_point_of_generic_eq`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

section GeometricGenericPointAndCluster

theorem powerSeries_map_injectiveLocal {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (hφ : Function.Injective φ) : Function.Injective (PowerSeries.map φ) := fun a b h => by
  ext n; exact hφ (by rw [← PowerSeries.coeff_map (f := φ) n, ← PowerSeries.coeff_map (f := φ) n, h])

/-- Lift an injective ring homomorphism `φ : K →+* L` between fields to `LaurentSeries K →+* LaurentSeries L`. -/
def laurentSeriesMapLocal {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (hφ : Function.Injective φ) : LaurentSeries K →+* LaurentSeries L :=
  IsFractionRing.lift (A := PowerSeries K) (K := LaurentSeries K)
    (g := (algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ))
    (show Function.Injective ((algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ)) from
      (IsFractionRing.injective (PowerSeries L) (LaurentSeries L)).comp (powerSeries_map_injectiveLocal φ hφ))

theorem laurentSeriesMapLocal_comp_algebraMap {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (hφ : Function.Injective φ) :
    (laurentSeriesMapLocal φ hφ).comp (algebraMap (PowerSeries K) (LaurentSeries K)) =
      (algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ) :=
  RingHom.ext fun f => IsFractionRing.lift_algebraMap (A := PowerSeries K) (K := LaurentSeries K)
    (g := (algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ))
    (show Function.Injective ((algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ)) from
      (IsFractionRing.injective (PowerSeries L) (LaurentSeries L)).comp (powerSeries_map_injectiveLocal φ hφ)) f

/-- Canonical embedding `LaurentSeries K →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K))`. -/
def laurentSeriesToAlgClosureLocal (K : Type u) [Field K] :
    LaurentSeries K →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)) :=
  (algebraMap (LaurentSeries (AlgebraicClosure K))
    (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))).comp
    (laurentSeriesMapLocal (algebraMap K (AlgebraicClosure K)) (RingHom.injective _))

theorem charZero_of_ringHom_injectiveLocal {R S : Type*} [Ring R] [Ring S] [CharZero R]
    (f : R →+* S) (hf : Function.Injective f) : CharZero S :=
  ⟨fun _ _ h => Nat.cast_injective <| hf <| by simpa using h⟩

theorem charZero_laurentSeriesLocal (K : Type u) [Field K] [CharZero K] : CharZero (LaurentSeries K) :=
  charZero_of_ringHom_injectiveLocal
    ((algebraMap (PowerSeries K) (LaurentSeries K)).comp (PowerSeries.C (R := K)))
    ((IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp PowerSeries.C_injective)

theorem charZero_laurentSeriesAlgClosureLocal (K : Type u) [Field K] [CharZero K] :
    CharZero (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) :=
  have _ := charZero_of_ringHom_injectiveLocal (algebraMap K (AlgebraicClosure K)) (RingHom.injective _)
  have _ := charZero_laurentSeriesLocal (AlgebraicClosure K)
  charZero_of_ringHom_injectiveLocal (algebraMap (LaurentSeries (AlgebraicClosure K)) _) (RingHom.injective _)

/-- Geometric generic base point `Spec (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) ⟶ Spec K[[t]]`. -/
def geometricGenericBasePoint (K : Type u) [Field K] :
    Spec (.of (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))) ⟶ Spec (.of (PowerSeries K)) :=
  Spec.map (CommRingCat.ofHom
    ((laurentSeriesToAlgClosureLocal K).comp (algebraMap (PowerSeries K) (LaurentSeries K))))

/-- Base point `Spec (AlgebraicClosure (LaurentSeries Ω)) ⟶ Spec Ω[[t]]`. -/
def algClosureLaurentBasePoint (Ω : Type u) [Field Ω] :
    Spec (.of (AlgebraicClosure (LaurentSeries Ω))) ⟶ Spec (.of (PowerSeries Ω)) :=
  Spec.map (CommRingCat.ofHom ((algebraMap (LaurentSeries Ω)
    (AlgebraicClosure (LaurentSeries Ω))).comp (algebraMap (PowerSeries Ω) (LaurentSeries Ω))))

theorem geometricGenericBasePoint_factor (K : Type u) [Field K] :
    algClosureLaurentBasePoint (AlgebraicClosure K) ≫
        Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K (AlgebraicClosure K)))) =
      geometricGenericBasePoint K := by
  rw [algClosureLaurentBasePoint, geometricGenericBasePoint, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; ext f
  change (algebraMap (LaurentSeries (AlgebraicClosure K)) _)
      ((algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))
        (PowerSeries.map (algebraMap K (AlgebraicClosure K)) f)) = _
  rw [← RingHom.comp_apply (algebraMap (PowerSeries (AlgebraicClosure K)) _),
    ← laurentSeriesMapLocal_comp_algebraMap (algebraMap K (AlgebraicClosure K)) (RingHom.injective _)]
  rfl

/-- Cluster index `Σ z : S_Ω, Fin (e_z - 1)` of cardinality `∑ (e_z - 1)`. -/
abbrev ClusterIdx {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {C D : SmoothCurve Ω} (π_Ω : CurveCover Ω C D) :=
  Σ z : ramificationSupportFinset π_Ω,
    Fin (ramificationIdxAt π_Ω z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π_Ω z.2) - 1)

theorem card_clusterIdx_eq {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {C D : SmoothCurve Ω} (π_Ω : CurveCover Ω C D) :
    Fintype.card (ClusterIdx π_Ω) = ∑ z ∈ (ramificationSupportFinset π_Ω).attach,
      (ramificationIdxAt π_Ω z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π_Ω z.2) - 1) := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rfl

/-- Nonvanishing of `muFunctional` for arbitrary uniformizers at a `goodLocus` class (`3 ≤ e_z`). -/
theorem muFunctional_ne_zero_of_goodLocus {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k}
    (π : CurveCover k C D) (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1}
    (hgood : ξ ∈ goodLocus π Ω) (z : ramificationSupportFinset (CurveCover.baseChange Ω π))
    (he3 : 3 ≤ ramificationIdxAt (CurveCover.baseChange Ω π) z.1
      (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2))
    (u : (D.baseChange Ω).toScheme.presheaf.stalk ((CurveCover.baseChange Ω π).toHom.base z.1))
    (hu : Irreducible u) (ϖ : (C.baseChange Ω).toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ) :
    muFunctional (CurveCover.baseChange Ω π) z he3 u hu ϖ hϖ ξ ≠ 0 := by
  let _ := extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
    (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1
  have hker := ker_muFunctional_invariant (CurveCover.baseChange Ω π) z he3 (chosenBranchUniformizer π Ω z) u
    (irreducible_chosenBranchUniformizer π Ω z) hu (chosenLocalUniformizer π Ω z) ϖ (irreducible_chosenLocalUniformizer π Ω z) hϖ
  intro h0; have hmem : ξ ∈ LinearMap.ker (muFunctional (CurveCover.baseChange Ω π) z he3 u hu ϖ hϖ) := h0
  rw [hker, LinearMap.mem_ker] at hmem; exact hgood.1 z he3 hmem

/-- Distinctness of `lamFunctional` across distinct ramification points sharing a branch point. -/
theorem lamFunctional_ne_of_goodLocus {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k}
    (π : CurveCover k C D) (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1}
    (hgood : ξ ∈ goodLocus π Ω) {z₁ z₂ : ramificationSupportFinset (CurveCover.baseChange Ω π)} (hne : z₁ ≠ z₂)
    (hb : (CurveCover.baseChange Ω π).toHom.base z₁.1 = (CurveCover.baseChange Ω π).toHom.base z₂.1)
    (u₁ : (D.baseChange Ω).toScheme.presheaf.stalk ((CurveCover.baseChange Ω π).toHom.base z₁.1))
    (hu₁ : Irreducible u₁) (ϖ₁ : (C.baseChange Ω).toScheme.presheaf.stalk z₁.1) (hϖ₁ : Irreducible ϖ₁)
    (ϖ₂ : (C.baseChange Ω).toScheme.presheaf.stalk z₂.1) (hϖ₂ : Irreducible ϖ₂) :
    lamFunctional (CurveCover.baseChange Ω π) z₁ u₁ hu₁ ϖ₁ hϖ₁ ξ ≠
      lamFunctional (CurveCover.baseChange Ω π) z₂ (hb ▸ u₁) (irreducible_stalk_transport hb hu₁) ϖ₂ hϖ₂ ξ := by
  intro heq
  let u₂ := hb ▸ u₁
  have hu₂ : Irreducible u₂ := irreducible_stalk_transport hb hu₁
  let _ := extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
    (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1
  have hker := ker_lamDiff_invariant (CurveCover.baseChange Ω π) z₁ z₂ hb (chosenBranchUniformizer π Ω z₁) u₁
    (irreducible_chosenBranchUniformizer π Ω z₁) hu₁ (chosenLocalUniformizer π Ω z₁) ϖ₁
    (irreducible_chosenLocalUniformizer π Ω z₁) hϖ₁ (chosenLocalUniformizer π Ω z₂) ϖ₂ (irreducible_chosenLocalUniformizer π Ω z₂) hϖ₂
  have hmem : ξ ∈ LinearMap.ker (lamFunctional (CurveCover.baseChange Ω π) z₁ u₁ hu₁ ϖ₁ hϖ₁ -
      lamFunctional (CurveCover.baseChange Ω π) z₂ u₂ hu₂ ϖ₂ hϖ₂) := by rw [LinearMap.mem_ker, LinearMap.sub_apply]; exact sub_eq_zero.mpr heq
  rw [hker, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hmem
  have hlam2 : lamFunctional (CurveCover.baseChange Ω π) z₂ (hb ▸ chosenBranchUniformizer π Ω z₁)
      (irreducible_stalk_transport hb (irreducible_chosenBranchUniformizer π Ω z₁))
      (chosenLocalUniformizer π Ω z₂) (irreducible_chosenLocalUniformizer π Ω z₂) ξ = goodLam π Ω z₂ ξ := by
    have : ∀ (u' : (D.baseChange Ω).toScheme.presheaf.stalk ((CurveCover.baseChange Ω π).toHom.base z₂.1))
        (hu' : Irreducible u') (h : u' = chosenBranchUniformizer π Ω z₂),
        lamFunctional (CurveCover.baseChange Ω π) z₂ u' hu' (chosenLocalUniformizer π Ω z₂)
          (irreducible_chosenLocalUniformizer π Ω z₂) ξ = goodLam π Ω z₂ ξ := by rintro _ _ rfl; rfl
    exact this _ _ (chosenBranchUniformizer_eq_of_base_eq π Ω z₁ z₂ hb)
  exact hgood.2 z₁ z₂ hne hb (hmem.trans hlam2)

end GeometricGenericPointAndCluster

section DVRTaylorAndBranchCharts

def dvrConst {Ω R : Type u} [Field Ω] [CommRing R] [IsLocalRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R))) (r : R) : Ω :=
  (hres.2 (IsLocalRing.residue R r)).choose

lemma dvrConst_sub_mem {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra Ω R] (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {u : R} (hu : Irreducible u) (r : R) : r - algebraMap Ω R (dvrConst hres r) ∈ Ideal.span {u} := by
  rw [← hu.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff, map_sub,
    ← IsLocalRing.ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply Ω R (IsLocalRing.ResidueField R)]
  have hspec := (hres.2 (IsLocalRing.residue R r)).choose_spec
  change algebraMap Ω (IsLocalRing.ResidueField R) (dvrConst hres r) = IsLocalRing.residue R r at hspec
  rw [hspec, IsLocalRing.ResidueField.algebraMap_eq, sub_self]

def dvrRem {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra Ω R] (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {u : R} (hu : Irreducible u) (r : R) : R :=
  (Ideal.mem_span_singleton.mp (dvrConst_sub_mem hres hu r)).choose

lemma dvrRem_spec {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra Ω R] (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {u : R} (hu : Irreducible u) (r : R) : r = algebraMap Ω R (dvrConst hres r) + u * dvrRem hres hu r :=
  eq_add_of_sub_eq' (Ideal.mem_span_singleton.mp (dvrConst_sub_mem hres hu r)).choose_spec

/-- Canonical `n`-th Taylor coefficient of `r : R` in a DVR with uniformizer `u`. -/
def dvrCoeff {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra Ω R] (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {u : R} (hu : Irreducible u) (n : ℕ) (r : R) : Ω :=
  dvrConst hres ((dvrRem hres hu)^[n] r)

theorem dvr_taylor_decomp {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra Ω R] (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {u : R} (hu : Irreducible u) (n : ℕ) (r : R) :
    r = (∑ k ∈ Finset.range n, algebraMap Ω R (dvrCoeff hres hu k r) * u ^ k) + u ^ n * (dvrRem hres hu)^[n] r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, dvrCoeff, Function.iterate_succ_apply']
    have hstep := dvrRem_spec hres hu ((dvrRem hres hu)^[n] r)
    calc r = (∑ k ∈ Finset.range n, algebraMap Ω R (dvrCoeff hres hu k r) * u ^ k) +
          u ^ n * (dvrRem hres hu)^[n] r := ih
      _ = (∑ k ∈ Finset.range n, algebraMap Ω R (dvrCoeff hres hu k r) * u ^ k) +
          u ^ n * (algebraMap Ω R (dvrConst hres ((dvrRem hres hu)^[n] r)) +
            u * dvrRem hres hu ((dvrRem hres hu)^[n] r)) := by rw [← hstep]
      _ = _ := by ring

/-- A local affine branch chart `(V, u)` around a closed point `b` of a smooth curve `D`. -/
structure FormalBranchChart {Ω : Type u} [Field Ω] (D : SmoothCurve Ω) (b : D.toScheme) where
  V : D.toScheme.Opens
  hV : IsAffineOpen V
  hbV : b ∈ V
  u : Γ(D.toScheme, V)
  hu_irred : Irreducible (D.toScheme.presheaf.germ V b hbV u)

def FormalBranchChart.liftStalk {Ω R : Type u} [Field Ω] [CommRing R] {D : SmoothCurve Ω}
    {b : D.toScheme} (bc : FormalBranchChart D b) (g : Γ(D.toScheme, bc.V) →+* R)
    (hg : ∀ s ∉ (bc.hV.primeIdealOf ⟨b, bc.hbV⟩).asIdeal, IsUnit (g s)) :
    D.toScheme.presheaf.stalk b →+* R :=
  let _ := D.toScheme.presheaf.algebra_section_stalk ⟨b, bc.hbV⟩
  let _ := bc.hV.isLocalization_stalk ⟨b, bc.hbV⟩
  IsLocalization.lift (M := (bc.hV.primeIdealOf ⟨b, bc.hbV⟩).asIdeal.primeCompl) (g := g) fun s => hg s.1 s.2

@[simp]
lemma FormalBranchChart.liftStalk_germ {Ω R : Type u} [Field Ω] [CommRing R] {D : SmoothCurve Ω}
    {b : D.toScheme} (bc : FormalBranchChart D b) (g : Γ(D.toScheme, bc.V) →+* R)
    (hg : ∀ s ∉ (bc.hV.primeIdealOf ⟨b, bc.hbV⟩).asIdeal, IsUnit (g s)) (s : Γ(D.toScheme, bc.V)) :
    bc.liftStalk g hg ((D.toScheme.presheaf.germ bc.V b bc.hbV).hom s) = g s := by
  let _ := D.toScheme.presheaf.algebra_section_stalk ⟨b, bc.hbV⟩
  let _ := bc.hV.isLocalization_stalk ⟨b, bc.hbV⟩
  change IsLocalization.lift (M := (bc.hV.primeIdealOf ⟨b, bc.hbV⟩).asIdeal.primeCompl)
    (S := D.toScheme.presheaf.stalk b) (fun s => hg s.1 s.2) ((algebraMap Γ(D.toScheme, bc.V) _) s) = g s
  exact IsLocalization.lift_eq _ s

theorem nonempty_formalBranchChart {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (D : SmoothCurve Ω) (b : D.toScheme) (hb : b ≠ genericPoint D.toScheme) :
    Nonempty (FormalBranchChart D b) := by
  obtain ⟨V₀, hbV₀, u₀, hu₀⟩ := D.toScheme.presheaf.exists_germ_eq (branchUniformizer D b hb)
  obtain ⟨V, hV, hbV, hVV₀⟩ := exists_isAffineOpen_mem_and_subset hbV₀
  have hVV₀' : V ≤ V₀ := hVV₀
  refine ⟨⟨V, hV, hbV, D.toScheme.presheaf.map (homOfLE hVV₀').op u₀, ?_⟩⟩
  rw [(TopCat.Presheaf.germ_res_apply D.toScheme.presheaf (homOfLE hVV₀') b hbV u₀).trans hu₀]
  exact irreducible_branchUniformizer D b hb

/-- Chosen branch chart at a closed point `b` of a smooth curve `D`. -/
def chosenBranchChart {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (D : SmoothCurve Ω) (b : D.toScheme) (hb : b ≠ genericPoint D.toScheme) :
    FormalBranchChart D b := (nonempty_formalBranchChart D b hb).some

end DVRTaylorAndBranchCharts

section FormalJetsAndChainRule

instance instIsLocalRingDualNumber {L : Type u} [Field L] : IsLocalRing (DualNumber L) :=
  have _ : Nontrivial (DualNumber L) :=
    nontrivial_iff.mpr ⟨1, 0, fun h => zero_ne_one (congrArg TrivSqZeroExt.fst h).symm⟩
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
    by_cases ha : a.fst = 0 <;> simp [ha]

instance instIsLocalHomInlDual {L : Type u} [Field L] : IsLocalHom (TrivSqZeroExt.inlHom L L) where
  map_nonunit a ha := by rwa [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl] at ha

instance instIsLocalHomFstDual {L : Type u} [Field L] : IsLocalHom (TrivSqZeroExt.fstHom L L L).toRingHom where
  map_nonunit _ ha := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ha

lemma not_isUnit_dualEps (L : Type u) [Field L] : ¬ IsUnit (DualNumber.eps : DualNumber L) := by
  rw [DualNumber.eps, TrivSqZeroExt.isUnit_inr_iff]; exact not_subsingleton L

lemma dualEps_ne_zero (L : Type u) [Field L] : (DualNumber.eps : DualNumber L) ≠ 0 := fun h => by
  have := congrArg TrivSqZeroExt.snd h; simp at this

private lemma powerSeries_derivative_mul {A : Type*} [CommRing A] (f g : PowerSeries A) :
    PowerSeries.derivative (f * g) = f * PowerSeries.derivative g + g * PowerSeries.derivative f :=
  ((PowerSeries.derivative (R := A)).leibniz f g).trans (by rw [smul_eq_mul, smul_eq_mul])

/-- First-order formal jet evaluation `Ω[[t]][[x]] →+* DualNumber L` at `x = x₀ + ε`. -/
def evalJetL {Ω L : Type u} [CommRing Ω] [CommRing L]
    (x₀ : PowerSeries Ω) (hx₀ : x₀.constantCoeff = 0)
    (φ₀ : PowerSeries Ω →+* PowerSeries Ω) (toL : PowerSeries Ω →+* L) :
    PowerSeries (PowerSeries Ω) →+* DualNumber L where
  toFun G := TrivSqZeroExt.inl (toL (evalZero x₀ (G.map φ₀))) +
    TrivSqZeroExt.inr (toL (evalZero x₀ ((PowerSeries.derivative G).map φ₀)))
  map_one' := by
    ext <;> simp only [PowerSeries.derivative_one, evalZero_one, evalZero_zero, map_one, map_zero,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one,
      add_zero]
  map_zero' := by
    ext <;> simp only [evalZero_zero, map_zero,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
      add_zero]
  map_add' G₁ G₂ := by
    ext <;> simp only [← coe_evalZeroHom hx₀, map_add,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]
  map_mul' G₁ G₂ := by
    ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
      rw [map_mul, ← coe_evalZeroHom hx₀, map_mul, coe_evalZeroHom, map_mul]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        add_zero, zero_add]
      rw [powerSeries_derivative_mul, map_add, map_mul, map_mul, ← coe_evalZeroHom hx₀,
        map_add, map_mul, map_mul, coe_evalZeroHom, map_add, map_mul, map_mul]; ring

lemma evalJetL_C {Ω L : Type u} [CommRing Ω] [CommRing L]
    (x₀ : PowerSeries Ω) (hx₀ : x₀.constantCoeff = 0) (φ₀ : PowerSeries Ω →+* PowerSeries Ω)
    (toL : PowerSeries Ω →+* L) (f : PowerSeries Ω) :
    evalJetL x₀ hx₀ φ₀ toL (PowerSeries.C f) = TrivSqZeroExt.inlHom L L (toL (φ₀ f)) := by
  ext <;> simp only [evalJetL, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.map_C, PowerSeries.derivative_C, evalZero_C, evalZero_zero,
    map_zero, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    add_zero]

lemma evalJetL_X {Ω L : Type u} [CommRing Ω] [CommRing L]
    (x₀ : PowerSeries Ω) (hx₀ : x₀.constantCoeff = 0) (φ₀ : PowerSeries Ω →+* PowerSeries Ω)
    (toL : PowerSeries Ω →+* L) :
    evalJetL x₀ hx₀ φ₀ toL PowerSeries.X = TrivSqZeroExt.inlHom L L (toL x₀) + DualNumber.eps := by
  ext <;> simp only [evalJetL, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.map_X, PowerSeries.derivative_X, evalZero_X hx₀, evalZero_one,
    map_one, DualNumber.fst_eps, DualNumber.snd_eps, TrivSqZeroExt.inlHom_apply,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]

/-- **Adic chain-rule vanishing**: any `Ω`-algebra lift `R →+* Ω[[t]][[x]]` from a DVR with
`d(cov u)/dx(x₀) = 0` and `(cov u)(x₀).constantCoeff = 0` has vanishing `dx`-derivative at `x₀`. -/
theorem evalZero_dvrLift_deriv_zero {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {u : R} (hu : Irreducible u) (cov : R →+* PowerSeries (PowerSeries Ω))
    (hcov_alg : ∀ c : Ω, cov (algebraMap Ω R c) = PowerSeries.C (PowerSeries.C c))
    {x₀ : PowerSeries Ω} (hx₀ : x₀.constantCoeff = 0) (φ₀ : PowerSeries Ω →+* PowerSeries Ω)
    (hF_cc : (evalZero x₀ ((cov u).map φ₀)).constantCoeff = 0)
    (hF_deriv : evalZero x₀ ((PowerSeries.derivative (cov u)).map φ₀) = 0) (r : R) :
    evalZero x₀ ((PowerSeries.derivative (cov r)).map φ₀) = 0 := by
  let ev := (evalZeroHom hx₀).comp (PowerSeries.map φ₀)
  have hev_pow : ∀ k : ℕ, ev (PowerSeries.derivative (cov u ^ k)) = 0 := fun k => by
    change ev (PowerSeries.derivative (cov u)) = 0 at hF_deriv
    rw [PowerSeries.derivative_pow, map_mul, map_mul, hF_deriv, mul_zero]
  ext n; change (ev (PowerSeries.derivative (cov r))).coeff n = 0
  have hdec := congrArg cov (dvr_taylor_decomp hres hu (n + 1) r)
  rw [map_add, map_sum, map_mul, map_pow] at hdec
  simp_rw [map_mul, map_pow] at hdec
  have hs_zero : ev (PowerSeries.derivative
      (∑ k ∈ Finset.range (n + 1), cov (algebraMap Ω R (dvrCoeff hres hu k r)) * cov u ^ k)) = 0 := by
    rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun k _ => ?_
    rw [hcov_alg, powerSeries_derivative_mul, PowerSeries.derivative_C,
      mul_zero, add_zero, map_mul, hev_pow k, mul_zero]
  have hdiv : PowerSeries.X ^ (n + 1) ∣
      ev (cov u) ^ (n + 1) * ev (PowerSeries.derivative (cov ((dvrRem hres hu)^[n + 1] r))) :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hF_cc) (n + 1)) _
  rw [hdec, map_add, map_add, hs_zero, zero_add, powerSeries_derivative_mul,
    map_add, map_mul, map_mul, hev_pow, mul_zero, add_zero, map_pow]
  exact PowerSeries.X_pow_dvd_iff.mp hdiv n (Nat.lt_succ_self n)

theorem evalJetL_dvrLift {Ω L R : Type u} [Field Ω] [CommRing L] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {u : R} (hu : Irreducible u) (cov : R →+* PowerSeries (PowerSeries Ω))
    (hcov_alg : ∀ c : Ω, cov (algebraMap Ω R c) = PowerSeries.C (PowerSeries.C c))
    {x₀ : PowerSeries Ω} (hx₀ : x₀.constantCoeff = 0)
    (φ₀ : PowerSeries Ω →+* PowerSeries Ω) (toL : PowerSeries Ω →+* L)
    (hF_cc : (evalZero x₀ ((cov u).map φ₀)).constantCoeff = 0)
    (hF_deriv : evalZero x₀ ((PowerSeries.derivative (cov u)).map φ₀) = 0) (r : R) :
    evalJetL x₀ hx₀ φ₀ toL (cov r) = TrivSqZeroExt.inlHom L L (toL (evalZero x₀ ((cov r).map φ₀))) := by
  ext <;> simp only [evalJetL, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    evalZero_dvrLift_deriv_zero hres hu cov hcov_alg hx₀ φ₀ hF_cc hF_deriv r, map_zero,
    TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    add_zero]

end FormalJetsAndChainRule

section SchemeJetAndSeparation

lemma specMap_fromSpec_appLE {X : Scheme.{u}} {R : Type u} [CommRing R] {W : X.Opens}
    (hW : IsAffineOpen W) (φ : Γ(X, W) →+* R) (hle : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec) ⁻¹ᵁ W) :
    (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec).appLE W ⊤ hle =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of R)).inv := by
  have hfrom : hW.fromSpec.appLE W ⊤ hW.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso Γ(X, W)).inv := by
    dsimp only [Scheme.Hom.appLE]
    rw [hW.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    change _ ≫ (Spec Γ(X, W)).presheaf.map (𝟙 _) = _; simp
  have hspec : (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_top = (Spec.map (CommRingCat.ofHom φ)).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [← Scheme.Hom.appLE_comp_appLE _ _ W ⊤ ⊤ hW.fromSpec_preimage_self.ge le_top,
    hfrom, hspec, ← Scheme.ΓSpecIso_inv_naturality]

private lemma appLE_congr {X : Scheme.{u}} {R : Type u} [CommRing R] {W : X.Opens} :
    ∀ {f g : Spec (.of R) ⟶ X} (_heq : f = g) (hf : ⊤ ≤ f ⁻¹ᵁ W) (hg : ⊤ ≤ g ⁻¹ᵁ W),
      f.appLE W ⊤ hf = g.appLE W ⊤ hg := by
  rintro f _ rfl hf hg; rfl

lemma specMap_fromSpec_inj {X : Scheme.{u}} {R : Type u} [CommRing R] {W : X.Opens}
    (hW : IsAffineOpen W) {φ₁ φ₂ : Γ(X, W) →+* R}
    (h : Spec.map (CommRingCat.ofHom φ₁) ≫ hW.fromSpec = Spec.map (CommRingCat.ofHom φ₂) ≫ hW.fromSpec) :
    φ₁ = φ₂ := by
  have h1 : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ₁) ≫ hW.fromSpec) ⁻¹ᵁ W := fun x _ =>
    by change (Spec.map _).base x ∈ hW.fromSpec ⁻¹ᵁ W; rw [hW.fromSpec_preimage_self]; exact Set.mem_univ _
  have happ := appLE_congr h h1 (h ▸ h1)
  rw [specMap_fromSpec_appLE, specMap_fromSpec_appLE] at happ
  exact congrArg CommRingCat.Hom.hom (cancel_mono (Scheme.ΓSpecIso (.of R)).inv |>.mp happ)

lemma germ_stalkClosedPointTo_specMap_fromSpec {X : Scheme.{u}} {R : Type u} [CommRing R] [IsLocalRing R]
    {W : X.Opens} (hW : IsAffineOpen W) (φ : Γ(X, W) →+* R)
    (hfW : (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec).base (IsLocalRing.closedPoint R) ∈ W) (x : Γ(X, W)) :
    (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec)).hom
        (X.presheaf.germ W _ hfW x) = φ x := by
  let f := Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec
  have htop := Scheme.preimage_eq_top_of_closedPoint_mem f hfW
  have hcomp : X.presheaf.germ W (f.base (IsLocalRing.closedPoint R)) hfW ≫ Scheme.stalkClosedPointTo f =
      CommRingCat.ofHom φ := by
    rw [Scheme.germ_stalkClosedPointTo f W hfW, Scheme.Hom.app_eq_appLE, Iso.trans_hom,
      Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, ← Category.assoc]
    change (f.appLE W (f ⁻¹ᵁ W) le_rfl ≫ (Spec _).presheaf.map (eqToHom htop.symm).op) ≫
      (Scheme.ΓSpecIso _).hom = _
    rw [Scheme.Hom.appLE_map' f (le_of_eq htop.symm) htop.symm,
      specMap_fromSpec_appLE hW φ htop.ge, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun g : CommRingCat.of Γ(X, W) ⟶ .of R => g.hom x) hcomp

lemma germ_stalkClosedPointTo_specMap_top {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing S]
    (φ : R →+* S) (x : Γ(Spec (.of R), ⊤)) :
    (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ))).hom
        ((Spec (.of R)).presheaf.germ ⊤ _ (Set.mem_univ _) x) =
      φ ((Scheme.ΓSpecIso (.of R)).hom.hom x) := by
  let f := Spec.map (CommRingCat.ofHom φ)
  have hid : ((Spec (.of S)).presheaf.mapIso
      (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem f (U := ⊤) (Set.mem_univ _)).symm).op ≪≫
      Scheme.ΓSpecIso (.of S)).hom = (Scheme.ΓSpecIso (.of S)).hom := by
    rw [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
    exact (congrArg (fun i : op (⊤ : (Spec (.of S)).Opens) ⟶ op ⊤ =>
        (Spec (.of S)).presheaf.map i ≫ (Scheme.ΓSpecIso (.of S)).hom)
      (Subsingleton.elim _ (𝟙 _))).trans
      ((congrArg (· ≫ (Scheme.ΓSpecIso (.of S)).hom)
        ((Spec (.of S)).presheaf.map_id (op (⊤ : (Spec (.of S)).Opens)))).trans (Category.id_comp _))
  have hcomp : (Spec (.of R)).presheaf.germ ⊤ (f.base (IsLocalRing.closedPoint (CommRingCat.of S)))
      (Set.mem_univ _) ≫ Scheme.stalkClosedPointTo f =
      (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom φ :=
    (Scheme.germ_stalkClosedPointTo f ⊤ (Set.mem_univ _)).trans
      ((congrArg (f.appTop ≫ ·) hid).trans (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)))
  exact congrArg (fun g : CommRingCat.of Γ(Spec (.of R), ⊤) ⟶ .of S => g.hom x) hcomp

lemma stalkClosedPointTo_congr {X : Scheme.{u}} {R : Type u} [CommRing R] [IsLocalRing R]
    {f₁ f₂ : Spec (.of R) ⟶ X} (h : f₁ = f₂)
    (x : X.presheaf.stalk (f₁.base (IsLocalRing.closedPoint (CommRingCat.of R)))) :
    (Scheme.stalkClosedPointTo f₁).hom x = (Scheme.stalkClosedPointTo f₂).hom ((X.presheaf.stalkCongr (.of_eq
      (congrArg (fun f : Spec (.of R) ⟶ X => f.base (IsLocalRing.closedPoint (CommRingCat.of R))) h))).hom x) := by
  subst h; simp

lemma germ_stalkClosedPointTo_comp_congr {X Y : Scheme.{u}} {R : Type u} [CommRing R] [IsLocalRing R]
    (σ : Spec (.of R) ⟶ X) (g : X ⟶ Y) {σ' : Spec (.of R) ⟶ Y} (h : σ ≫ g = σ')
    (U : Y.Opens) (hU : g.base (σ.base (IsLocalRing.closedPoint (CommRingCat.of R))) ∈ U)
    (hU' : σ'.base (IsLocalRing.closedPoint (CommRingCat.of R)) ∈ U) (s : Γ(Y, U)) :
    (Scheme.stalkClosedPointTo σ).hom (X.presheaf.germ (g ⁻¹ᵁ U) _ hU ((g.app U).hom s)) =
      (Scheme.stalkClosedPointTo σ').hom (Y.presheaf.germ U _ hU' s) := by
  subst h
  exact (congrArg (Scheme.stalkClosedPointTo σ).hom (Scheme.Hom.germ_stalkMap_apply g U _ hU s).symm).trans
    (congrArg (fun k : Y.presheaf.stalk _ ⟶ .of R => k.hom (Y.presheaf.germ U _ hU s))
      (Scheme.stalkClosedPointTo_comp σ g).symm)

lemma stalkClosedPointTo_comp_specMap_eq_zero {Y : Scheme.{u}} {L S : Type u} [Field L] [CommRing S] [IsLocalRing S]
    (φ : L →+* S) [IsLocalHom φ] (f : Spec (.of L) ⟶ Y)
    (y : Y.presheaf.stalk ((Spec.map (CommRingCat.ofHom φ) ≫ f).base (IsLocalRing.closedPoint (CommRingCat.of S))))
    (hy : ¬ IsUnit y) :
    (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ f)).hom y = 0 := by
  let p := (Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint (CommRingCat.of S))
  let z := (f.stalkMap p).hom y
  have hz_nu : ¬ IsUnit z := fun hu => hy ((f.prop p).map_nonunit y hu)
  let e := (Spec (.of L)).presheaf.stalkCongr (.of_eq (AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom φ))) ≪≫
    AlgebraicGeometry.stalkClosedPointIso (.of L)
  have hz_zero : z = 0 := by
    by_contra hz
    exact hz_nu (by simpa using RingHom.isUnit_map e.inv.hom (IsUnit.mk0 _ fun h0 =>
      hz (e.commRingCatIsoToRingEquiv.injective (h0.trans (map_zero _).symm))))
  have hz_map : (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ))).hom z = 0 := by
    rw [hz_zero, map_zero]
  exact (congrArg (·.hom y) (Scheme.stalkClosedPointTo_comp (Spec.map (CommRingCat.ofHom φ)) f)).trans hz_map

/-- Any `L`-section of a smooth curve `C'` over `L` avoids the generic point. -/
theorem ne_genericPoint_of_section {L : Type u} [Field L] (C' : SmoothCurve L)
    (s : Spec (.of L) ⟶ C'.toScheme) (hs : s ≫ C'.str = 𝟙 (Spec (.of L))) :
    s.base (IsLocalRing.closedPoint L) ≠ genericPoint C'.toScheme := by
  let _ : IrreducibleSpace C'.toScheme :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral C'.toScheme (smoothCurve_isIntegral C')
  have _ : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id C'.str s hs
  have hcl : IsClosed ({s.base (IsLocalRing.closedPoint L)} : Set C'.toScheme) := by
    have hrange : Set.range s.base = {s.base (IsLocalRing.closedPoint L)} :=
      Set.range_eq_singleton fun x => congrArg s.base (Subsingleton.elim x _)
    exact hrange ▸ s.isClosedEmbedding.isClosed_range
  intro hgen
  have huniv : ({s.base (IsLocalRing.closedPoint L)} : Set C'.toScheme) = Set.univ := by
    rw [← hcl.closure_eq, hgen, genericPoint_closure]
  have _ : Infinite C'.toScheme := infinite_smoothCurve C'
  obtain ⟨w, hw⟩ := exists_ne (s.base (IsLocalRing.closedPoint L))
  exact hw (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ w))

/-- Pure DVR jet criterion: a `DualNumber L`-lift over a `L`-point of `D'` with `ε`-germ
forces `2 ≤ ramificationIdxAt`. -/
theorem ramificationIdxAt_ge_two_of_jet {L : Type u} [Field L] [CharZero L] [IsAlgClosed L]
    {C' D' : SmoothCurve L} (π' : CurveCover L C' D')
    (σ : Spec (.of (DualNumber L)) ⟶ C'.toScheme) (Q : Spec (.of L) ⟶ D'.toScheme)
    (hq : σ.base (IsLocalRing.closedPoint (DualNumber L)) ≠ genericPoint C'.toScheme)
    (hcomm : σ ≫ π'.toHom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom L L)) ≫ Q)
    (y : C'.toScheme.presheaf.stalk (σ.base (IsLocalRing.closedPoint (DualNumber L))))
    (hy : (Scheme.stalkClosedPointTo σ).hom y = DualNumber.eps) :
    2 ≤ ramificationIdxAt π' (σ.base (IsLocalRing.closedPoint (DualNumber L))) hq := by
  let q := σ.base (IsLocalRing.closedPoint (DualNumber L)); let b := π'.toHom.base q
  have hb := curveCover_map_ne_genericPoint π' hq
  let _instDVR_C := isDiscreteValuationRing_stalk_of_ne_genericPoint C' hq; let u_b := branchUniformizer D' b hb
  let ϖ := (@IsDiscreteValuationRing.exists_irreducible (C'.toScheme.presheaf.stalk q) _ _ _instDVR_C).choose
  have hϖ := (@IsDiscreteValuationRing.exists_irreducible (C'.toScheme.presheaf.stalk q) _ _ _instDVR_C).choose_spec
  obtain ⟨w, hw⟩ := associated_pow_ramificationIdxAt π' hq (irreducible_branchUniformizer D' b hb) hϖ
  let φ_C := (Scheme.stalkClosedPointTo σ).hom
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hϖ.maximalIdeal_eq ▸
    (IsLocalRing.mem_maximalIdeal y).mpr (mem_nonunits_iff.mpr fun hu =>
      not_isUnit_dualEps L (hy ▸ RingHom.isUnit_map φ_C hu)))
  have hϖ_ne : φ_C ϖ ≠ 0 := left_ne_zero_of_mul ((by rw [← map_mul, ← hr, hy] :
    φ_C ϖ * φ_C r = DualNumber.eps).symm ▸ dualEps_ne_zero L)
  have hu_b_zero : φ_C ((π'.toHom.stalkMap q).hom u_b) = 0 :=
    (congrArg (fun g : D'.toScheme.presheaf.stalk b ⟶ .of (DualNumber L) => g.hom u_b)
      (Scheme.stalkClosedPointTo_comp σ π'.toHom).symm).trans
      ((stalkClosedPointTo_congr hcomm u_b).trans
        (stalkClosedPointTo_comp_specMap_eq_zero (TrivSqZeroExt.inlHom L L) Q _ fun hu => by
          let e_sc := D'.toScheme.presheaf.stalkCongr (.of_eq (congrArg
            (fun f : Spec (.of (DualNumber L)) ⟶ D'.toScheme =>
              f.base (IsLocalRing.closedPoint (CommRingCat.of (DualNumber L)))) hcomm))
          have hinv : e_sc.inv.hom (e_sc.hom.hom u_b) = u_b :=
            congrArg (fun k : D'.toScheme.presheaf.stalk b ⟶ D'.toScheme.presheaf.stalk b => k.hom u_b)
              e_sc.hom_inv_id
          exact (irreducible_branchUniformizer D' b hb).not_isUnit
            ((congrArg IsUnit hinv).mp (RingHom.isUnit_map e_sc.inv.hom hu))))
  have hpow0 : (φ_C ϖ) ^ ramificationIdxAt π' q hq = 0 := by
    have h := congrArg φ_C hw
    change φ_C ((π'.toHom.stalkMap q).hom u_b * (w : C'.toScheme.presheaf.stalk q)) =
      φ_C (ϖ ^ ramificationIdxAt π' q hq) at h
    rw [map_mul, hu_b_zero, zero_mul, map_pow] at h; exact h.symm
  have hge1 := ramificationIdxAt_ge_one π' q hq
  by_contra hlt
  have hlt' : ¬ 2 ≤ ramificationIdxAt π' q hq := hlt
  have heq1 : ramificationIdxAt π' q hq = 1 := by omega
  rw [heq1, pow_one] at hpow0; exact hϖ_ne hpow0

lemma fromSpecStalk_comp_str {Ω R : Type u} [Field Ω] [CommRing R] (D : SmoothCurve Ω)
    (b : D.toScheme) (ψ : D.toScheme.presheaf.stalk b →+* R) (φ_base : Ω →+* R)
    (hψ : ∀ c : Ω, ψ ((smoothCurveStalkAlgebra D b).algebraMap c) = φ_base c) :
    (Spec.map (CommRingCat.ofHom ψ) ≫ D.toScheme.fromSpecStalk b) ≫ D.str = Spec.map (CommRingCat.ofHom φ_base) := by
  apply ext_of_isAffine
  have hcomp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).appTop = g.appTop ≫ f.appTop :=
    fun f g => by rw [Scheme.Hom.appTop, Scheme.Hom.comp_app]; rfl
  have hid : (Spec (D.toScheme.presheaf.stalk b)).presheaf.map
      (homOfLE (le_top : (D.toScheme.fromSpecStalk b) ⁻¹ᵁ ⊤ ≤ ⊤)).op = 𝟙 _ := by
    change (Spec _).presheaf.map (𝟙 _) = 𝟙 _; simp
  have happ_top : D.str.appLE ⊤ ⊤ le_top = D.str.appTop := by
    dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
    change D.str.app ⊤ ≫ D.toScheme.presheaf.map (𝟙 _) = D.str.app ⊤
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have halg : (Scheme.ΓSpecIso (.of Ω)).inv ≫ D.str.appTop ≫ D.toScheme.presheaf.germ ⊤ b (Set.mem_univ b) =
      CommRingCat.ofHom (smoothCurveStalkAlgebra D b).algebraMap := by
    apply CommRingCat.hom_ext; ext c
    dsimp only [smoothCurveStalkAlgebra, RingHom.algebraMap_toAlgebra,
      ConcreteCategory.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply, TopCat.Presheaf.Γgerm]
    exact congrArg (fun k : Γ(Spec (.of Ω), ⊤) ⟶ D.toScheme.presheaf.stalk b =>
      k.hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))
      (congrArg (· ≫ D.toScheme.presheaf.germ ⊤ b (Set.mem_univ b)) happ_top.symm)
  have hfrom : (D.toScheme.fromSpecStalk b).appTop =
      D.toScheme.presheaf.germ ⊤ b (Set.mem_univ b) ≫ (Scheme.ΓSpecIso (D.toScheme.presheaf.stalk b)).inv :=
    (Scheme.fromSpecStalk_appTop (X := D.toScheme) (x := b)).trans
      (congrArg (D.toScheme.presheaf.germ ⊤ b (Set.mem_univ b) ≫ ·)
        ((congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) hid).trans (Category.comp_id _)))
  apply cancel_epi (Scheme.ΓSpecIso (.of Ω)).inv |>.mp
  rw [hcomp, hcomp, hfrom]
  calc (Scheme.ΓSpecIso (.of Ω)).inv ≫ D.str.appTop ≫
        (D.toScheme.presheaf.germ ⊤ b (Set.mem_univ b) ≫ (Scheme.ΓSpecIso (D.toScheme.presheaf.stalk b)).inv) ≫
        (Spec.map (CommRingCat.ofHom ψ)).appTop
      = ((Scheme.ΓSpecIso (.of Ω)).inv ≫ D.str.appTop ≫ D.toScheme.presheaf.germ ⊤ b (Set.mem_univ b)) ≫
          ((Scheme.ΓSpecIso (D.toScheme.presheaf.stalk b)).inv ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop) := by
          simp only [Category.assoc]
    _ = CommRingCat.ofHom (smoothCurveStalkAlgebra D b).algebraMap ≫ CommRingCat.ofHom ψ ≫
          (Scheme.ΓSpecIso (.of R)).inv := by
          rw [halg, Scheme.ΓSpecIso_inv_naturality]; rfl
    _ = CommRingCat.ofHom φ_base ≫ (Scheme.ΓSpecIso (.of R)).inv := by
          rw [← Category.assoc]; congr 1; apply CommRingCat.hom_ext; ext c; exact hψ c
    _ = (Scheme.ΓSpecIso (.of Ω)).inv ≫ (Spec.map (CommRingCat.ofHom φ_base)).appTop := by
          rw [Scheme.ΓSpecIso_inv_naturality]

/-- Separatedness specialization uniqueness: two `Ω[[s]]`-points of `D` agreeing over `L`
have the same special point at `s = 0`. -/
theorem eq_special_point_of_generic_eq {Ω L : Type u} [Field Ω] [Field L]
    (D : SmoothCurve Ω) (toL : PowerSeries Ω →+* L) (htoL : Function.Injective toL)
    (g₁ g₂ : Spec (.of (PowerSeries Ω)) ⟶ D.toScheme) (hstr : g₁ ≫ D.str = g₂ ≫ D.str)
    (hgen : Spec.map (CommRingCat.ofHom toL) ≫ g₁ = Spec.map (CommRingCat.ofHom toL) ≫ g₂) :
    g₁.base (IsLocalRing.closedPoint (PowerSeries Ω)) = g₂.base (IsLocalRing.closedPoint (PowerSeries Ω)) := by
  have _ : IsReduced (Spec (.of (PowerSeries Ω))) := inferInstance; have _ : IsSeparated D.str := inferInstance
  let ι := Spec.map (CommRingCat.ofHom toL)
  have _ : IsDominant ι := isDominant_of_of_appTop_injective <| by
    have hinj : Function.Injective (ι.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom) := by
      rw [Scheme.ΓSpecIso_naturality (CommRingCat.ofHom toL)]
      exact htoL.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom).1
    exact Function.Injective.of_comp (f := (Scheme.ΓSpecIso (.of L)).hom.hom) hinj
  exact congrArg (fun g : Spec (.of (PowerSeries Ω)) ⟶ D.toScheme =>
    g.base (IsLocalRing.closedPoint (PowerSeries Ω))) (AlgebraicGeometry.ext_of_isDominant_of_isSeparated D.str hstr ι hgen)

end SchemeJetAndSeparation

end SimplyBranched.Deformation
