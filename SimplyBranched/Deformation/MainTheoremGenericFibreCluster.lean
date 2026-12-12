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
public import SimplyBranched.Deformation.MainTheoremGenericFibreLocal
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
# Geometric generic fibre ramified cluster of a formal deformation

Builds the `∑ (e_z - 1)` pairwise distinct ramified points on `𝒟_inf.cover.fibre q_η_geom`
with pairwise distinct branch images (`exists_ramifiedCluster_genericGeomFibre`), factored out of
`MainTheoremGenericFibreLocal`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

section GenericFibreRamifiedCluster

/-- Base change morphism `Spec Ω[[t]] ⟶ Spec K[[t]]` for `Ω = AlgebraicClosure K`. -/
def decompBaseMapKΩ (K : Type u) [Field K] :
    Spec (.of (PowerSeries (AlgebraicClosure K))) ⟶ Spec (.of (PowerSeries K)) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K (AlgebraicClosure K))))

/-- Canonical projection `(constCurve D K[[t]]).baseChange (decompBaseMapKΩ K) ⟶ D ×_K Ω`. -/
def projConstCurveBaseChangeΩ {K : Type u} [Field K] (D : SmoothCurve K) :
    ((constCurve D (PowerSeries K)).baseChange (decompBaseMapKΩ K)).toScheme ⟶
      (D.baseChange (AlgebraicClosure K)).toScheme :=
  let hbase : Spec.map (CommRingCat.ofHom (PowerSeries.C (R := AlgebraicClosure K))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) =
      decompBaseMapKΩ K ≫ baseSpecMap K (PowerSeries K) := by
    dsimp only [decompBaseMapKΩ, baseSpecMap]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    exact RingHom.ext fun c => (PowerSeries.map_C (f := algebraMap K (AlgebraicClosure K)) c).symm
  let hsq : (Limits.pullback.fst (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫
        Spec.map (CommRingCat.ofHom (PowerSeries.C (R := AlgebraicClosure K)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) =
      (Limits.pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫
        Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str) ≫ D.str := by
    have h1 := (Category.assoc (Limits.pullback.fst (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str)
      (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := AlgebraicClosure K))))
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).trans
      (congrArg (Limits.pullback.fst (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫ ·) hbase)
    have h2 := ((Category.assoc _ (decompBaseMapKΩ K) (baseSpecMap K (PowerSeries K))).symm.trans
      (congrArg (· ≫ baseSpecMap K (PowerSeries K))
        (Limits.pullback.condition (f := decompBaseMapKΩ K) (g := (constCurve D (PowerSeries K)).str)))).trans
      (Category.assoc _ _ _)
    have h3 : Limits.pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫
          ((constCurve D (PowerSeries K)).str ≫ baseSpecMap K (PowerSeries K)) =
        (Limits.pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫
          Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str) ≫ D.str :=
      (congrArg (Limits.pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫ ·)
        (Limits.pullback.condition (f := baseSpecMap K (PowerSeries K)) (g := D.str))).trans
        (Category.assoc _ _ _).symm
    exact h1.trans (h2.trans h3)
  Limits.pullback.lift
    (Limits.pullback.fst (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.C (R := AlgebraicClosure K))))
    (Limits.pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫
      Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str)
    hsq

@[reassoc]
lemma projConstCurveBaseChangeΩ_str {K : Type u} [Field K] (D : SmoothCurve K) :
    projConstCurveBaseChangeΩ D ≫ (D.baseChange (AlgebraicClosure K)).str =
      ((constCurve D (PowerSeries K)).baseChange (decompBaseMapKΩ K)).str ≫
        Spec.map (CommRingCat.ofHom (PowerSeries.C (R := AlgebraicClosure K))) := by
  dsimp only [projConstCurveBaseChangeΩ]
  exact Limits.pullback.lift_fst _ _ _

/-- Chosen branch chart on `D ×_K Ω` attached to a ramification point `z ∈ S_Ω`. -/
def ramBranchChart {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (z : ramificationSupportFinset (CurveCover.baseChange (AlgebraicClosure K) π)) :
    FormalBranchChart (D.baseChange (AlgebraicClosure K))
      ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) :=
  chosenBranchChart (D.baseChange (AlgebraicClosure K)) _
    (curveCover_map_ne_genericPoint (CurveCover.baseChange (AlgebraicClosure K) π)
      (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2))

abbrev ramSupport {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    (π : CurveCover K C D) := ramificationSupportFinset (CurveCover.baseChange (AlgebraicClosure K) π)

abbrev ramChartGerm {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (z : ramSupport π) :=
  (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ _ (ramBranchChart π z).hbV (ramBranchChart π z).u

/-- Local formal completion charts around every ramification point `z ∈ S_Ω` of a formal
deformation `𝒟_inf` matching the `deformationSeries` of `FormalSplitting`. -/
structure FormalDeformationCharts {K : Type u} [Field K] [CharZero K]
    {C D : SmoothCurve K} (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1) where
  W : ∀ _z : ramSupport π, (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme.Opens
  hW : ∀ z, IsAffineOpen (W z)
  hWV : ∀ z, W z ≤ ((𝒟_inf.cover.baseChange (decompBaseMapKΩ K)).toHom ≫ projConstCurveBaseChangeΩ D) ⁻¹ᵁ
    (ramBranchChart π z).V
  Φ_C : ∀ z, Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, W z) →+*
    PowerSeries (PowerSeries (AlgebraicClosure K))
  hstr : ∀ z (f : PowerSeries (AlgebraicClosure K)),
    Φ_C z (((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str.appLE ⊤ (W z) le_top).hom
      ((Scheme.ΓSpecIso (.of (PowerSeries (AlgebraicClosure K)))).inv.hom f)) = PowerSeries.C f
  x_sec : ∀ z, Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, W z)
  hx_sec : ∀ z, (PowerSeries.coeff 1 (Φ_C z (x_sec z))).constantCoeff ≠ 0
  varpi : ∀ z : ramSupport π, (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1
  hvarpi : ∀ z, Irreducible (varpi z)
  g₂ : ∀ _z : ramSupport π, PowerSeries (AlgebraicClosure K)
  H : ∀ _z : ramSupport π, PowerSeries (PowerSeries (AlgebraicClosure K))
  mu : ∀ _z : ramSupport π, AlgebraicClosure K
  hmu : ∀ z (he3 : 3 ≤ ramificationIdxAt (CurveCover.baseChange (AlgebraicClosure K) π) z.1
      (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2)),
    mu z = muFunctional (CurveCover.baseChange (AlgebraicClosure K) π) z he3
      (ramChartGerm π z) (ramBranchChart π z).hu_irred (varpi z) (hvarpi z) ξ₀
  hcov_u : ∀ z, Φ_C z ((((𝒟_inf.cover.baseChange (decompBaseMapKΩ K)).toHom ≫
        projConstCurveBaseChangeΩ D).appLE _ (W z) (hWV z)).hom (ramBranchChart π z).u) =
    deformationSeries (ramificationIdxAt (CurveCover.baseChange (AlgebraicClosure K) π) z.1
      (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2))
      (lamFunctional (CurveCover.baseChange (AlgebraicClosure K) π) z
        (ramChartGerm π z) (ramBranchChart π z).hu_irred (varpi z) (hvarpi z) ξ₀) (mu z) (g₂ z) (H z)
  hloc_D : ∀ z (s : Γ((D.baseChange (AlgebraicClosure K)).toScheme, (ramBranchChart π z).V)),
    s ∉ ((ramBranchChart π z).hV.primeIdealOf ⟨_, (ramBranchChart π z).hbV⟩).asIdeal →
    IsUnit (Φ_C z ((((𝒟_inf.cover.baseChange (decompBaseMapKΩ K)).toHom ≫
      projConstCurveBaseChangeΩ D).appLE _ (W z) (hWV z)).hom s))

/-- Ambient cover morphism `C_{Ω[[t]]} ⟶ D ×_K Ω`. -/
def covToBaseDΩ {K : Type u} [Field K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) :
    (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme ⟶ (D.baseChange (AlgebraicClosure K)).toScheme :=
  (𝒟_inf.cover.baseChange (decompBaseMapKΩ K)).toHom ≫ projConstCurveBaseChangeΩ D

/-- Lift of the branch stalk `𝒪_{D_Ω, π(z)} →+* Ω[[t]][[x]]` induced by `charts.Φ_C z`. -/
def covStalkHom {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) :
    (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk
        ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) →+*
      PowerSeries (PowerSeries (AlgebraicClosure K)) :=
  (ramBranchChart π z).liftStalk
    ((charts.Φ_C z).comp ((covToBaseDΩ π 𝒟_inf).appLE (ramBranchChart π z).V (charts.W z) (charts.hWV z)).hom)
    fun s hs => charts.hloc_D z s hs

lemma covStalkHom_germ {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π)
    (s : Γ((D.baseChange (AlgebraicClosure K)).toScheme, (ramBranchChart π z).V)) :
    covStalkHom π 𝒟_inf charts z
        (((D.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ
          (ramBranchChart π z).V _ (ramBranchChart π z).hbV).hom s) =
      charts.Φ_C z (((covToBaseDΩ π 𝒟_inf).appLE (ramBranchChart π z).V (charts.W z) (charts.hWV z)).hom s) :=
  FormalBranchChart.liftStalk_germ (ramBranchChart π z) _ (fun s hs => charts.hloc_D z s hs) s

theorem covStalkHom_alg {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) (c : AlgebraicClosure K) :
    covStalkHom π 𝒟_inf charts z
        ((smoothCurveStalkAlgebra (D.baseChange (AlgebraicClosure K))
          ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1)).algebraMap c) =
      PowerSeries.C (PowerSeries.C c) := by
  let Ω := AlgebraicClosure K
  let D_Ω := D.baseChange Ω
  let C_psΩ := 𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)
  let c_V := (D_Ω.str.appLE ⊤ (ramBranchChart π z).V le_top).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c)
  have happ_top : D_Ω.str.appLE ⊤ ⊤ le_top = D_Ω.str.app ⊤ :=
    (congrArg (D_Ω.str.app ⊤ ≫ ·) (D_Ω.toScheme.presheaf.map_id (op (⊤ : D_Ω.toScheme.Opens)))).trans
      (Category.comp_id _)
  have hres := (TopCat.Presheaf.germ_res_apply D_Ω.toScheme.presheaf
    (homOfLE (le_top : (ramBranchChart π z).V ≤ D_Ω.str ⁻¹ᵁ ⊤)) _ (ramBranchChart π z).hbV
    ((D_Ω.str.app ⊤).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))).symm
  have halg : (smoothCurveStalkAlgebra D_Ω ((CurveCover.baseChange Ω π).toHom.base z.1)).algebraMap c =
      (D_Ω.toScheme.presheaf.germ (ramBranchChart π z).V _ (ramBranchChart π z).hbV).hom c_V :=
    (congrArg (fun k : Γ(Spec (.of Ω), ⊤) ⟶ D_Ω.toScheme.presheaf.stalk _ =>
        k.hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))
      (congrArg (· ≫ D_Ω.toScheme.presheaf.germ ⊤ _ (Set.mem_univ _)) happ_top)).trans hres
  have hcov_str : covToBaseDΩ π 𝒟_inf ≫ D_Ω.str =
      C_psΩ.str ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω))) :=
    (Category.assoc _ (projConstCurveBaseChangeΩ D) D_Ω.str).trans
      ((congrArg (_ ≫ ·) (projConstCurveBaseChangeΩ_str D)).trans
        ((Category.assoc _ ((constCurve D (PowerSeries K)).baseChange (decompBaseMapKΩ K)).str _).symm.trans
          (congrArg (· ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω))))
            (𝒟_inf.cover.baseChange (decompBaseMapKΩ K)).over)))
  have happ : (covToBaseDΩ π 𝒟_inf ≫ D_Ω.str).appLE ⊤ (charts.W z) le_top =
      (C_psΩ.str ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))).appLE ⊤ (charts.W z) le_top :=
    congrArg (fun f : C_psΩ.toScheme ⟶ Spec (.of Ω) => f.appLE ⊤ (charts.W z) le_top) hcov_str
  have happ' : D_Ω.str.appLE ⊤ (ramBranchChart π z).V le_top ≫
        (covToBaseDΩ π 𝒟_inf).appLE (ramBranchChart π z).V (charts.W z) (charts.hWV z) =
      (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))).appLE ⊤ ⊤ le_top ≫
        C_psΩ.str.appLE ⊤ (charts.W z) le_top :=
    (Scheme.Hom.appLE_comp_appLE (covToBaseDΩ π 𝒟_inf) D_Ω.str ⊤
      (ramBranchChart π z).V (charts.W z) le_top (charts.hWV z)).trans
      (happ.trans (Scheme.Hom.appLE_comp_appLE C_psΩ.str
        (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))) ⊤ ⊤ (charts.W z) le_top le_top).symm)
  have hc := congrArg (fun k : CommRingCat.of Γ(Spec (.of Ω), ⊤) ⟶ .of Γ(C_psΩ.toScheme, charts.W z) =>
    charts.Φ_C z (k.hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))) happ'
  have htop : (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))).appTop :=
    Scheme.Hom.appLE_eq_app _
  have hnat_c := congrArg (fun k : CommRingCat.of Ω ⟶ .of Γ(Spec (.of (PowerSeries Ω)), ⊤) => k.hom c)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (PowerSeries.C (R := Ω))))
  have hrhs : charts.Φ_C z (((Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))).appLE ⊤ ⊤ le_top ≫
        C_psΩ.str.appLE ⊤ (charts.W z) le_top).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom c)) =
      PowerSeries.C (PowerSeries.C c) := by
    change charts.Φ_C z ((C_psΩ.str.appLE ⊤ (charts.W z) le_top).hom
      (((Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))).appLE ⊤ ⊤ le_top).hom
        ((Scheme.ΓSpecIso (.of Ω)).inv.hom c))) = _
    rw [htop]
    change charts.Φ_C z ((C_psΩ.str.appLE ⊤ (charts.W z) le_top).hom
      (((Scheme.ΓSpecIso (.of Ω)).inv ≫
        (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))).appTop).hom c)) = _
    rw [← hnat_c]
    exact charts.hstr z (PowerSeries.C c)
  exact (congrArg (covStalkHom π 𝒟_inf charts z) halg).trans
    ((covStalkHom_germ π 𝒟_inf charts z c_V).trans (hc.trans hrhs))

/-- Specialization homomorphism `𝒪_{D_Ω, π(z)} →+* Ω[[s]]` at a branch root `x_pt`. -/
def branchSeriesHom {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π)
    {x_pt : PowerSeries (AlgebraicClosure K)} (hx_cc : x_pt.constantCoeff = 0)
    (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K)) :
    (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk
        ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) →+*
      PowerSeries (AlgebraicClosure K) :=
  ((evalZeroHom hx_cc).comp (PowerSeries.map φ₀)).comp (covStalkHom π 𝒟_inf charts z)

lemma branchSeriesHom_alg {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π)
    {x_pt : PowerSeries (AlgebraicClosure K)} (hx_cc : x_pt.constantCoeff = 0)
    (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hφ₀_C : ∀ c : AlgebraicClosure K, φ₀ (PowerSeries.C c) = PowerSeries.C c)
    (c : AlgebraicClosure K) :
    branchSeriesHom π 𝒟_inf charts z hx_cc φ₀
        ((smoothCurveStalkAlgebra (D.baseChange (AlgebraicClosure K))
          ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1)).algebraMap c) =
      PowerSeries.C c := by
  dsimp only [branchSeriesHom, RingHom.comp_apply]
  rw [covStalkHom_alg π 𝒟_inf charts z c, PowerSeries.map_C, hφ₀_C c, coe_evalZeroHom, evalZero_C]

lemma branchSeriesHom_u_eval {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π)
    {x_pt : PowerSeries (AlgebraicClosure K)} (hx_cc : x_pt.constantCoeff = 0)
    (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K)) :
    branchSeriesHom π 𝒟_inf charts z hx_cc φ₀ (ramChartGerm π z) =
      evalZero x_pt ((deformationSeries
        (ramificationIdxAt (CurveCover.baseChange (AlgebraicClosure K) π) z.1
          (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2))
        (lamFunctional (CurveCover.baseChange (AlgebraicClosure K) π) z
          (ramChartGerm π z) (ramBranchChart π z).hu_irred (charts.varpi z) (charts.hvarpi z) ξ₀)
        (charts.mu z) (charts.g₂ z) (charts.H z)).map φ₀) := by
  dsimp only [branchSeriesHom, RingHom.comp_apply, evalZeroHom, coe_evalZeroHom, ramChartGerm]
  rw [covStalkHom_germ]
  exact congrArg (fun G => evalZero x_pt (G.map φ₀)) (charts.hcov_u z)

lemma branchSeriesHom_u_cc_zero {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π)
    {x_pt : PowerSeries (AlgebraicClosure K)} (hx_cc : x_pt.constantCoeff = 0)
    (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    {M : ℕ} (hM : M ≠ 0) (lam_z : AlgebraicClosure K)
    (hval_mod : evalZero x_pt ((deformationSeries
        (ramificationIdxAt (CurveCover.baseChange (AlgebraicClosure K) π) z.1
          (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2))
        (lamFunctional (CurveCover.baseChange (AlgebraicClosure K) π) z
          (ramChartGerm π z) (ramBranchChart π z).hu_irred (charts.varpi z) (charts.hvarpi z) ξ₀)
        (charts.mu z) (charts.g₂ z) (charts.H z)).map φ₀) -
      PowerSeries.C lam_z * PowerSeries.X ^ M ∈ Ideal.span {(PowerSeries.X : PowerSeries _) ^ (M + 1)}) :
    (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀ (ramChartGerm π z)).constantCoeff = 0 := by
  rw [branchSeriesHom_u_eval]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hval_mod
  have hcc := congrArg PowerSeries.constantCoeff hq
  rw [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    zero_pow hM, mul_zero, sub_zero, map_mul, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (Nat.succ_ne_zero M), zero_mul] at hcc
  exact hcc

lemma branchSeriesHom_isLocalHom {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π)
    {x_pt : PowerSeries (AlgebraicClosure K)} (hx_cc : x_pt.constantCoeff = 0)
    (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hcc : (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀ (ramChartGerm π z)).constantCoeff = 0) :
    IsLocalHom (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀) := ⟨fun r hr => by
  have _ := isDiscreteValuationRing_stalk_of_ne_genericPoint (D.baseChange (AlgebraicClosure K))
    (curveCover_map_ne_genericPoint (CurveCover.baseChange (AlgebraicClosure K) π)
      (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2))
  by_contra hnu
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ((ramBranchChart π z).hu_irred.maximalIdeal_eq ▸
    (IsLocalRing.mem_maximalIdeal r).mpr (mem_nonunits_iff.mpr hnu))
  exact (PowerSeries.isUnit_iff_constantCoeff.mp hr).ne_zero (by rw [map_mul, map_mul, hcc, zero_mul])⟩

/-- Formal `Ω[[s]]`-valued branch point `Spec Ω[[s]] ⟶ D_Ω` attached to `(z, x_pt)`. -/
def branchSpecMap {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π)
    {x_pt : PowerSeries (AlgebraicClosure K)} (hx_cc : x_pt.constantCoeff = 0)
    (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K)) :
    Spec (.of (PowerSeries (AlgebraicClosure K))) ⟶ (D.baseChange (AlgebraicClosure K)).toScheme :=
  Spec.map (CommRingCat.ofHom (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀)) ≫
    (D.baseChange (AlgebraicClosure K)).toScheme.fromSpecStalk
      ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1)

lemma branchSpecMap_closedPoint {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hcc : (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀ (ramChartGerm π z)).constantCoeff = 0) :
    (branchSpecMap π 𝒟_inf charts z hx_cc φ₀).base (IsLocalRing.closedPoint (PowerSeries (AlgebraicClosure K))) =
      (CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1 := by
  have _ := branchSeriesHom_isLocalHom π 𝒟_inf charts z hx_cc φ₀ hcc
  exact (congrArg ((D.baseChange (AlgebraicClosure K)).toScheme.fromSpecStalk
      ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1)).base
    (AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀)))).trans
    (D.baseChange (AlgebraicClosure K)).toScheme.fromSpecStalk_closedPoint

lemma branchSpecMap_str {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hφ₀_C : ∀ c : AlgebraicClosure K, φ₀ (PowerSeries.C c) = PowerSeries.C c) :
    branchSpecMap π 𝒟_inf charts z hx_cc φ₀ ≫ (D.baseChange (AlgebraicClosure K)).str =
      Spec.map (CommRingCat.ofHom (PowerSeries.C (R := AlgebraicClosure K))) :=
  fromSpecStalk_comp_str (D.baseChange (AlgebraicClosure K))
    ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀)
    (PowerSeries.C (R := AlgebraicClosure K)) (branchSeriesHom_alg π 𝒟_inf charts z hx_cc φ₀ hφ₀_C)

/-- Generic `Ω_η`-valued point `Spec Ω_η ⟶ D_Ω` over `branchSpecMap`. -/
def branchPointDΩ {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) :
    Spec (.of (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))) ⟶ (D.baseChange (AlgebraicClosure K)).toScheme :=
  Spec.map (CommRingCat.ofHom toL_s) ≫ branchSpecMap π 𝒟_inf charts z hx_cc φ₀

lemma branchPointDΩ_str {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hφ₀_C : ∀ c : AlgebraicClosure K, φ₀ (PowerSeries.C c) = PowerSeries.C c)
    (toL_s toL_t : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = toL_t) :
    branchPointDΩ π 𝒟_inf charts z hx_cc φ₀ toL_s ≫ (D.baseChange (AlgebraicClosure K)).str =
      Spec.map (CommRingCat.ofHom toL_t) ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := AlgebraicClosure K))) := by
  have h1 := (Category.assoc (Spec.map (CommRingCat.ofHom toL_s)) (branchSpecMap π 𝒟_inf charts z hx_cc φ₀)
    (D.baseChange (AlgebraicClosure K)).str).trans (congrArg (Spec.map (CommRingCat.ofHom toL_s) ≫ ·)
      (branchSpecMap_str π 𝒟_inf charts z hx_cc φ₀ hφ₀_C))
  have hm : Spec.map (CommRingCat.ofHom toL_s) ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := AlgebraicClosure K))) =
      Spec.map (CommRingCat.ofHom toL_t) ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := AlgebraicClosure K))) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun c => ?_
    change toL_s (PowerSeries.C c) = toL_t (PowerSeries.C c)
    exact (congrArg toL_s (hφ₀_C c).symm).trans (RingHom.congr_fun htoL_comp (PowerSeries.C c))
  exact h1.trans hm

lemma branchPointDΩ_fac {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) :
    branchPointDΩ π 𝒟_inf charts z hx_cc φ₀ toL_s =
      Spec.map (CommRingCat.ofHom (toL_s.comp ((branchSeriesHom π 𝒟_inf charts z hx_cc φ₀).comp
        ((D.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ (ramBranchChart π z).V _
          (ramBranchChart π z).hbV).hom))) ≫ (ramBranchChart π z).hV.fromSpec := by
  dsimp only [branchPointDΩ, branchSpecMap]
  rw [← (ramBranchChart π z).hV.fromSpecStalk_eq_fromSpecStalk (ramBranchChart π z).hbV,
    IsAffineOpen.fromSpecStalk, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- Lift of `branchPointDΩ` to the geometric generic fibre `D_η = (constCurve D K[[t]]).fibre q_η_geom`. -/
def branchPointFibre {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hφ₀_C : ∀ c : AlgebraicClosure K, φ₀ (PowerSeries.C c) = PowerSeries.C c)
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    Spec (.of (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))) ⟶
      ((constCurve D (PowerSeries K)).fibre (geometricGenericBasePoint K)).toScheme :=
  let Ω := AlgebraicClosure K; let Ω_η := AlgebraicClosure (LaurentSeries Ω); let q_η_geom := geometricGenericBasePoint K
  let toL_t : PowerSeries Ω →+* Ω_η := (algebraMap (LaurentSeries Ω) Ω_η).comp (algebraMap (PowerSeries Ω) (LaurentSeries Ω))
  let Q_DΩ := branchPointDΩ π 𝒟_inf charts z hx_cc φ₀ toL_s
  let hsq : q_η_geom ≫ baseSpecMap K (PowerSeries K) = (Q_DΩ ≫ Limits.pullback.snd (baseSpecMap K Ω) D.str) ≫ D.str := by
    have hD1 := (Category.assoc Q_DΩ (Limits.pullback.snd (baseSpecMap K Ω) D.str) D.str).trans
      (congrArg (Q_DΩ ≫ ·) (Limits.pullback.condition (f := baseSpecMap K Ω) (g := D.str)).symm)
    have hD2 : Q_DΩ ≫ (Limits.pullback.fst (baseSpecMap K Ω) D.str ≫ baseSpecMap K Ω) =
        (Spec.map (CommRingCat.ofHom toL_t) ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))) ≫ baseSpecMap K Ω :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ baseSpecMap K Ω)
        (branchPointDΩ_str π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s toL_t htoL_comp))
    have hD3 : (Spec.map (CommRingCat.ofHom toL_t) ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω)))) ≫
          baseSpecMap K Ω =
        Spec.map (CommRingCat.ofHom toL_t) ≫ Spec.map (CommRingCat.ofHom ((PowerSeries.C (R := Ω)).comp (algebraMap K Ω))) := by
      rw [Category.assoc, baseSpecMap, ← Spec.map_comp]; rfl
    have hD_rhs := hD1.trans (hD2.trans hD3)
    have hfac : Spec.map (CommRingCat.ofHom toL_t) ≫ Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K Ω))) =
        q_η_geom := geometricGenericBasePoint_factor K
    have hL1 := congrArg (· ≫ baseSpecMap K (PowerSeries K)) hfac.symm
    have hL2 : (Spec.map (CommRingCat.ofHom toL_t) ≫ Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K Ω)))) ≫
          baseSpecMap K (PowerSeries K) =
        Spec.map (CommRingCat.ofHom toL_t) ≫ Spec.map (CommRingCat.ofHom ((PowerSeries.C (R := Ω)).comp (algebraMap K Ω))) := by
      rw [Category.assoc, baseSpecMap, ← Spec.map_comp]
      congr 2; apply CommRingCat.hom_ext; exact RingHom.ext fun c => PowerSeries.map_C (f := algebraMap K Ω) c
    exact (hL1.trans hL2).trans hD_rhs.symm
  Limits.pullback.lift (𝟙 (Spec (.of Ω_η)))
    (Limits.pullback.lift q_η_geom (Q_DΩ ≫ Limits.pullback.snd (baseSpecMap K Ω) D.str) hsq)
    ((Category.id_comp _).trans (Limits.pullback.lift_fst _ _ _).symm)

lemma branchPointFibre_str {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hφ₀_C : ∀ c : AlgebraicClosure K, φ₀ (PowerSeries.C c) = PowerSeries.C c)
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    branchPointFibre π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp ≫
      ((constCurve D (PowerSeries K)).fibre (geometricGenericBasePoint K)).str =
      𝟙 (Spec (.of (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))))) := by
  dsimp only [branchPointFibre, RelativeSmoothCurve.fibre]; exact Limits.pullback.lift_fst _ _ _

lemma branchPointFibre_snd_fst {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hφ₀_C : ∀ c : AlgebraicClosure K, φ₀ (PowerSeries.C c) = PowerSeries.C c)
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    branchPointFibre π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp ≫
      Limits.pullback.snd (geometricGenericBasePoint K) (constCurve D (PowerSeries K)).str ≫
      Limits.pullback.fst (baseSpecMap K (PowerSeries K)) D.str = geometricGenericBasePoint K := by
  dsimp only [branchPointFibre, RelativeSmoothCurve.fibre]
  exact (Limits.pullback.lift_snd_assoc _ _ _ _).trans (Limits.pullback.lift_fst _ _ _)

lemma branchPointFibre_snd_snd {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hφ₀_C : ∀ c : AlgebraicClosure K, φ₀ (PowerSeries.C c) = PowerSeries.C c)
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    branchPointFibre π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp ≫
      Limits.pullback.snd (geometricGenericBasePoint K) (constCurve D (PowerSeries K)).str ≫
      Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str =
      branchPointDΩ π 𝒟_inf charts z hx_cc φ₀ toL_s ≫ Limits.pullback.snd (baseSpecMap K (AlgebraicClosure K)) D.str := by
  dsimp only [branchPointFibre, RelativeSmoothCurve.fibre]
  exact (Limits.pullback.lift_snd_assoc _ _ _ _).trans (Limits.pullback.lift_snd _ _ _)

/-- Canonical projection `C_η ⟶ C_{Ω[[t]]}` over `Spec Ω_η ⟶ Spec Ω[[t]]`. -/
def projCηToBase {K : Type u} [Field K] {C D : SmoothCurve K} {π : CurveCover K C D}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) :
    (𝒟_inf.C_A.fibre (geometricGenericBasePoint K)).toScheme ⟶ (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme :=
  let hfac : algClosureLaurentBasePoint (AlgebraicClosure K) ≫ decompBaseMapKΩ K =
      geometricGenericBasePoint K := geometricGenericBasePoint_factor K
  Limits.pullback.lift
    ((𝒟_inf.C_A.fibre (geometricGenericBasePoint K)).str ≫ algClosureLaurentBasePoint (AlgebraicClosure K))
    (Limits.pullback.snd (geometricGenericBasePoint K) 𝒟_inf.C_A.str)
    ((Category.assoc _ (algClosureLaurentBasePoint (AlgebraicClosure K)) (decompBaseMapKΩ K)).trans
      ((congrArg (Limits.pullback.fst (geometricGenericBasePoint K) 𝒟_inf.C_A.str ≫ ·) hfac).trans
        (Limits.pullback.condition (f := geometricGenericBasePoint K) (g := 𝒟_inf.C_A.str))))

/-- First-order jet morphism `Spec (DualNumber Ω_η) ⟶ C_{Ω[[t]]}` into chart `charts.W z`. -/
def jetWMap {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) :
    Spec (.of (DualNumber (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))))) ⟶
      (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme :=
  Spec.map (CommRingCat.ofHom ((evalJetL x_pt hx_cc φ₀ toL_s).comp (charts.Φ_C z))) ≫ (charts.hW z).fromSpec

lemma jetWMap_str {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K))
      (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    jetWMap π 𝒟_inf charts z hx_cc φ₀ toL_s ≫ (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
        (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))))) ≫ algClosureLaurentBasePoint (AlgebraicClosure K) := by
  let Ω := AlgebraicClosure K; let Ω_η := AlgebraicClosure (LaurentSeries Ω)
  let C_psΩ := 𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)
  have hfrom : (charts.hW z).fromSpec ≫ C_psΩ.str =
      Spec.map (C_psΩ.str.appLE ⊤ (charts.W z) le_top) ≫ Spec.map (Scheme.ΓSpecIso (.of (PowerSeries Ω))).inv :=
    (IsAffineOpen.SpecMap_appLE_fromSpec C_psΩ.str (isAffineOpen_top _) (charts.hW z) le_top).symm.trans
      (congrArg (Spec.map (C_psΩ.str.appLE ⊤ (charts.W z) le_top) ≫ ·)
        (IsAffineOpen.fromSpec_top.trans (Scheme.isoSpec_Spec_inv (.of (PowerSeries Ω)))))
  have hL : jetWMap π 𝒟_inf charts z hx_cc φ₀ toL_s ≫ C_psΩ.str =
      Spec.map ((Scheme.ΓSpecIso (.of (PowerSeries Ω))).inv ≫ (C_psΩ.str.appLE ⊤ (charts.W z) le_top ≫
        CommRingCat.ofHom ((evalJetL x_pt hx_cc φ₀ toL_s).comp (charts.Φ_C z)))) :=
    (Category.assoc _ (charts.hW z).fromSpec C_psΩ.str).trans
      ((congrArg (_ ≫ ·) hfrom).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Spec.map (Scheme.ΓSpecIso (.of (PowerSeries Ω))).inv)
          (Spec.map_comp _ _).symm).trans (Spec.map_comp _ _).symm)))
  have hR : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω_η Ω_η)) ≫ algClosureLaurentBasePoint Ω =
      Spec.map (CommRingCat.ofHom ((algebraMap (LaurentSeries Ω) Ω_η).comp
        (algebraMap (PowerSeries Ω) (LaurentSeries Ω))) ≫ CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω_η Ω_η)) :=
    (Spec.map_comp (CommRingCat.ofHom ((algebraMap (LaurentSeries Ω) Ω_η).comp
      (algebraMap (PowerSeries Ω) (LaurentSeries Ω)))) (CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω_η Ω_η))).symm
  refine hL.trans ((congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun f => ?_))).trans hR.symm)
  exact (congrArg (evalJetL x_pt hx_cc φ₀ toL_s) (charts.hstr z f)).trans
    ((evalJetL_C x_pt hx_cc φ₀ toL_s f).trans (congrArg (TrivSqZeroExt.inlHom Ω_η Ω_η) (RingHom.congr_fun htoL_comp f)))

lemma jetWMap_cov {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (hcc : (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀ (ramChartGerm π z)).constantCoeff = 0)
    (hF_deriv_series : evalZero x_pt ((PowerSeries.derivative (deformationSeries
      (ramificationIdxAt (CurveCover.baseChange (AlgebraicClosure K) π) z.1
        (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2))
      (lamFunctional (CurveCover.baseChange (AlgebraicClosure K) π) z
        (ramChartGerm π z) (ramBranchChart π z).hu_irred (charts.varpi z) (charts.hvarpi z) ξ₀)
      (charts.mu z) (charts.g₂ z) (charts.H z))).map φ₀) = 0) :
    jetWMap π 𝒟_inf charts z hx_cc φ₀ toL_s ≫ covToBaseDΩ π 𝒟_inf =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
        (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))))) ≫ branchPointDΩ π 𝒟_inf charts z hx_cc φ₀ toL_s := by
  let Ω := AlgebraicClosure K; let D_Ω := D.baseChange Ω; let π_Ω := CurveCover.baseChange Ω π
  let j := CommRingCat.ofHom ((evalJetL x_pt hx_cc φ₀ toL_s).comp (charts.Φ_C z))
  let appC := (covToBaseDΩ π 𝒟_inf).appLE (ramBranchChart π z).V (charts.W z) (charts.hWV z)
  let inlΩ := TrivSqZeroExt.inlHom (AlgebraicClosure (LaurentSeries Ω)) (AlgebraicClosure (LaurentSeries Ω))
  let bGerm := CommRingCat.ofHom (toL_s.comp ((branchSeriesHom π 𝒟_inf charts z hx_cc φ₀).comp
    ((D_Ω.toScheme.presheaf.germ (ramBranchChart π z).V _ (ramBranchChart π z).hbV).hom)))
  have hfrom : (charts.hW z).fromSpec ≫ covToBaseDΩ π 𝒟_inf = Spec.map appC ≫ (ramBranchChart π z).hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec (covToBaseDΩ π 𝒟_inf)
      (ramBranchChart π z).hV (charts.hW z) (charts.hWV z)).symm
  have hL := (Category.assoc (Spec.map j) (charts.hW z).fromSpec (covToBaseDΩ π 𝒟_inf)).trans
    ((congrArg (Spec.map j ≫ ·) hfrom).trans ((Category.assoc (Spec.map j) (Spec.map appC)
      (ramBranchChart π z).hV.fromSpec).symm.trans
      (congrArg (· ≫ (ramBranchChart π z).hV.fromSpec) (Spec.map_comp appC j).symm)))
  have hR := (congrArg (Spec.map (CommRingCat.ofHom inlΩ) ≫ ·)
      (branchPointDΩ_fac π 𝒟_inf charts z hx_cc φ₀ toL_s)).trans
    ((Category.assoc (Spec.map (CommRingCat.ofHom inlΩ)) (Spec.map bGerm)
      (ramBranchChart π z).hV.fromSpec).symm.trans
      (congrArg (· ≫ (ramBranchChart π z).hV.fromSpec) (Spec.map_comp bGerm (CommRingCat.ofHom inlΩ)).symm))
  let _ : Algebra Ω (D_Ω.toScheme.presheaf.stalk (π_Ω.toHom.base z.1)) := smoothCurveStalkAlgebra D_Ω (π_Ω.toHom.base z.1)
  have hres := smoothCurve_residueFieldBijective_of_stalkAlgebra D_Ω
    (curveCover_map_ne_genericPoint π_Ω (ne_genericPoint_of_mem_ramificationSupportFinset π_Ω z.2))
  have _ := isDiscreteValuationRing_stalk_of_ne_genericPoint D_Ω
    (curveCover_map_ne_genericPoint π_Ω (ne_genericPoint_of_mem_ramificationSupportFinset π_Ω z.2))
  have hF_deriv : evalZero x_pt ((PowerSeries.derivative (covStalkHom π 𝒟_inf charts z
      ((D_Ω.toScheme.presheaf.germ (ramBranchChart π z).V _ (ramBranchChart π z).hbV).hom
        (ramBranchChart π z).u))).map φ₀) = 0 :=
    (congrArg (fun p => evalZero x_pt ((PowerSeries.derivative p).map φ₀))
      ((covStalkHom_germ π 𝒟_inf charts z (ramBranchChart π z).u).trans (charts.hcov_u z))).trans hF_deriv_series
  refine hL.trans ((congrArg (· ≫ (ramBranchChart π z).hV.fromSpec)
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun s => ?_)))).trans hR.symm)
  exact (congrArg (evalJetL x_pt hx_cc φ₀ toL_s) (covStalkHom_germ π 𝒟_inf charts z s).symm).trans
    (evalJetL_dvrLift hres (ramBranchChart π z).hu_irred (covStalkHom π 𝒟_inf charts z)
      (covStalkHom_alg π 𝒟_inf charts z) hx_cc φ₀ toL_s hcc hF_deriv _)

/-- First-order jet morphism `Spec (DualNumber Ω_η) ⟶ C_η` on the geometric generic fibre. -/
def jetFibreMap {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K))
      (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    Spec (.of (DualNumber (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))))) ⟶
      (𝒟_inf.C_A.fibre (geometricGenericBasePoint K)).toScheme :=
  let Ω_η := AlgebraicClosure (LaurentSeries (AlgebraicClosure K)); let inlΩ := TrivSqZeroExt.inlHom Ω_η Ω_η
  let hfac : algClosureLaurentBasePoint (AlgebraicClosure K) ≫ decompBaseMapKΩ K =
      geometricGenericBasePoint K := geometricGenericBasePoint_factor K
  Limits.pullback.lift (Spec.map (CommRingCat.ofHom inlΩ))
    (jetWMap π 𝒟_inf charts z hx_cc φ₀ toL_s ≫ Limits.pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str)
    (by
      have h := congrArg (· ≫ decompBaseMapKΩ K) (jetWMap_str π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp)
      have hR := (Category.assoc _ _ _).trans (congrArg (Spec.map (CommRingCat.ofHom inlΩ) ≫ ·) hfac)
      have hL := (Category.assoc _ _ _).trans ((congrArg (jetWMap π 𝒟_inf charts z hx_cc φ₀ toL_s ≫ ·)
        (Limits.pullback.condition (f := decompBaseMapKΩ K) (g := 𝒟_inf.C_A.str)).symm).trans
        (Category.assoc _ _ _).symm)
      exact hR.symm.trans (h.symm.trans hL.symm))

lemma jetFibreMap_str {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    jetFibreMap π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp ≫ (𝒟_inf.C_A.fibre (geometricGenericBasePoint K)).str =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) _)) := by
  dsimp only [jetFibreMap, RelativeSmoothCurve.fibre]; exact Limits.pullback.lift_fst _ _ _

lemma jetFibreMap_snd {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    jetFibreMap π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp ≫ Limits.pullback.snd (geometricGenericBasePoint K) 𝒟_inf.C_A.str =
      jetWMap π 𝒟_inf charts z hx_cc φ₀ toL_s ≫ Limits.pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str := by
  dsimp only [jetFibreMap]; exact Limits.pullback.lift_snd _ _ _

lemma jetFibreMap_proj {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    jetFibreMap π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp ≫ projCηToBase 𝒟_inf =
      jetWMap π 𝒟_inf charts z hx_cc φ₀ toL_s := by
  dsimp only [projCηToBase]; apply Limits.pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ algClosureLaurentBasePoint (AlgebraicClosure K))
        (jetFibreMap_str π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp)).trans
        (jetWMap_str π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp).symm)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
      (jetFibreMap_snd π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp))

lemma jetFibreMap_comm {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hφ₀_C : ∀ c : AlgebraicClosure K, φ₀ (PowerSeries.C c) = PowerSeries.C c)
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K))))
    (hcc : (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀ (ramChartGerm π z)).constantCoeff = 0)
    (hF_deriv_series : evalZero x_pt ((PowerSeries.derivative (deformationSeries
      (ramificationIdxAt (CurveCover.baseChange (AlgebraicClosure K) π) z.1
        (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2))
      (lamFunctional (CurveCover.baseChange (AlgebraicClosure K) π) z
        (ramChartGerm π z) (ramBranchChart π z).hu_irred (charts.varpi z) (charts.hvarpi z) ξ₀)
      (charts.mu z) (charts.g₂ z) (charts.H z))).map φ₀) = 0) :
    jetFibreMap π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp ≫ (𝒟_inf.cover.fibre (geometricGenericBasePoint K)).toHom =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) _)) ≫
        branchPointFibre π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp := by
  let Ω := AlgebraicClosure K; let Ω_η := AlgebraicClosure (LaurentSeries Ω)
  let q_η_geom := geometricGenericBasePoint K; let π_η := 𝒟_inf.cover.fibre q_η_geom
  let D_η := (constCurve D (PowerSeries K)).fibre q_η_geom
  let σ_η := jetFibreMap π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp
  let Q_η := branchPointFibre π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp
  let σ_W := jetWMap π 𝒟_inf charts z hx_cc φ₀ toL_s; let inlΩ := TrivSqZeroExt.inlHom Ω_η Ω_η
  apply Limits.pullback.hom_ext
  · have hL := (Category.assoc σ_η π_η.toHom D_η.str).trans ((congrArg (σ_η ≫ ·) π_η.over).trans
      (jetFibreMap_str π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp))
    have hR := (Category.assoc (Spec.map (CommRingCat.ofHom inlΩ)) Q_η D_η.str).trans ((congrArg
      (Spec.map (CommRingCat.ofHom inlΩ) ≫ ·) (branchPointFibre_str π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp)).trans
      (Category.comp_id _))
    exact hL.trans hR.symm
  · have hπ_snd : π_η.toHom ≫ Limits.pullback.snd q_η_geom (constCurve D (PowerSeries K)).str =
        Limits.pullback.snd q_η_geom 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom :=
      Limits.pullback.map_snd q_η_geom 𝒟_inf.C_A.str q_η_geom (constCurve D (PowerSeries K)).str
        (𝟙 _) 𝒟_inf.cover.toHom (𝟙 _) (by simp) (by simp [𝒟_inf.cover.over])
    have h_eq : σ_η ≫ Limits.pullback.snd q_η_geom 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom =
        Spec.map (CommRingCat.ofHom inlΩ) ≫ (Q_η ≫ Limits.pullback.snd q_η_geom (constCurve D (PowerSeries K)).str) := by
      apply Limits.pullback.hom_ext
      · let hfac : algClosureLaurentBasePoint Ω ≫ decompBaseMapKΩ K = q_η_geom := geometricGenericBasePoint_factor K
        have hs_L1 := (Category.assoc σ_η _ _).trans ((congrArg (σ_η ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (Limits.pullback.snd q_η_geom 𝒟_inf.C_A.str ≫ ·) 𝒟_inf.cover.over))).trans
          (Category.assoc _ _ _).symm)
        have hs_L2 := congrArg (· ≫ 𝒟_inf.C_A.str) (jetFibreMap_snd π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp)
        have hs_L3 := (Category.assoc _ _ _).trans ((congrArg (σ_W ≫ ·)
          (Limits.pullback.condition (f := decompBaseMapKΩ K) (g := 𝒟_inf.C_A.str)).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ decompBaseMapKΩ K)
            (jetWMap_str π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp))))
        have hs_L4 := (Category.assoc (Spec.map (CommRingCat.ofHom inlΩ)) _ _).trans
          (congrArg (Spec.map (CommRingCat.ofHom inlΩ) ≫ ·) hfac)
        have hs_R := (Category.assoc (Spec.map (CommRingCat.ofHom inlΩ)) _ _).trans
          (congrArg (Spec.map (CommRingCat.ofHom inlΩ) ≫ ·) ((Category.assoc _ _ _).trans
            (branchPointFibre_snd_fst π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp)))
        exact hs_L1.trans (hs_L2.trans (hs_L3.trans (hs_L4.trans hs_R.symm)))
      · have h_projD : projConstCurveBaseChangeΩ D ≫ Limits.pullback.snd (baseSpecMap K Ω) D.str =
            Limits.pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫ Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str :=
          Limits.pullback.lift_snd _ _ _
        have hc : (𝒟_inf.cover.baseChange (decompBaseMapKΩ K)).toHom ≫ Limits.pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str =
            Limits.pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom :=
          Limits.pullback.map_snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str
            (𝟙 _) 𝒟_inf.cover.toHom (𝟙 _) (by simp) (by simp [𝒟_inf.cover.over])
        have h_projC : projCηToBase 𝒟_inf ≫ Limits.pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str = Limits.pullback.snd q_η_geom 𝒟_inf.C_A.str :=
          Limits.pullback.lift_snd _ _ _
        have hD_rel : (Limits.pullback.snd q_η_geom 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom) ≫ Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str =
            projCηToBase 𝒟_inf ≫ covToBaseDΩ π 𝒟_inf ≫ Limits.pullback.snd (baseSpecMap K Ω) D.str :=
          (Category.assoc _ _ _).trans ((congrArg (· ≫ (𝒟_inf.cover.toHom ≫ Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str)) h_projC.symm).trans
            ((Category.assoc _ _ _).trans (congrArg (projCηToBase 𝒟_inf ≫ ·) ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str) hc.symm).trans
                ((Category.assoc _ _ _).trans ((congrArg ((𝒟_inf.cover.baseChange (decompBaseMapKΩ K)).toHom ≫ ·) h_projD.symm).trans (Category.assoc _ _ _).symm)))))))
        have hS1 := (Category.assoc σ_η _ _).trans (congrArg (σ_η ≫ ·) hD_rel)
        have hS2 := (Category.assoc σ_η (projCηToBase 𝒟_inf) _).symm.trans
          (congrArg (· ≫ covToBaseDΩ π 𝒟_inf ≫ Limits.pullback.snd (baseSpecMap K Ω) D.str)
            (jetFibreMap_proj π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp))
        have hS3 := (Category.assoc σ_W _ _).symm.trans (congrArg (· ≫ Limits.pullback.snd (baseSpecMap K Ω) D.str)
          (jetWMap_cov π 𝒟_inf charts z hx_cc φ₀ toL_s hcc hF_deriv_series))
        have hS4 := (Category.assoc _ _ _).trans (congrArg (Spec.map (CommRingCat.ofHom inlΩ) ≫ ·)
          (branchPointFibre_snd_snd π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp).symm)
        have hS5 := congrArg (Spec.map (CommRingCat.ofHom inlΩ) ≫ ·)
          (Category.assoc Q_η (Limits.pullback.snd q_η_geom (constCurve D (PowerSeries K)).str)
            (Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str)).symm
        exact hS1.trans (hS2.trans (hS3.trans (hS4.trans (hS5.trans (Category.assoc _ _ _).symm))))
    exact ((Category.assoc σ_η π_η.toHom _).trans (congrArg (σ_η ≫ ·) hπ_snd)).trans
      (h_eq.trans (Category.assoc _ _ _).symm)

lemma jetFibreMap_ne_genericPoint {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K)))) :
    (jetFibreMap π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp).base
        (IsLocalRing.closedPoint (DualNumber (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))))) ≠
      genericPoint (𝒟_inf.C_A.fibre (geometricGenericBasePoint K)).toScheme := by
  let Ω_η := AlgebraicClosure (LaurentSeries (AlgebraicClosure K))
  let C_η := 𝒟_inf.C_A.fibre (geometricGenericBasePoint K); let σ_η := jetFibreMap π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp
  let σ_0 := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom Ω_η Ω_η Ω_η).toRingHom) ≫ σ_η
  have hid : CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω_η Ω_η) ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom Ω_η Ω_η Ω_η).toRingHom = 𝟙 (CommRingCat.of Ω_η) :=
    CommRingCat.hom_ext (RingHom.ext fun c => TrivSqZeroExt.fst_inl Ω_η c)
  have hσ0_str : σ_0 ≫ C_η.str = 𝟙 (Spec (.of Ω_η)) :=
    (Category.assoc _ _ _).trans ((congrArg (Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom Ω_η Ω_η Ω_η).toRingHom) ≫ ·) (jetFibreMap_str π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp)).trans
      ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map hid).trans (Spec.map_id (CommRingCat.of Ω_η)))))
  have _ : IsLocalHom (TrivSqZeroExt.fstHom Ω_η Ω_η Ω_η).toRingHom :=
    ⟨fun _ hx => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hx⟩
  have hsp : (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom Ω_η Ω_η Ω_η).toRingHom)).base
        (IsLocalRing.closedPoint Ω_η) = IsLocalRing.closedPoint (DualNumber Ω_η) :=
    AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom (TrivSqZeroExt.fstHom Ω_η Ω_η Ω_η).toRingHom)
  exact (congrArg (· ≠ genericPoint C_η.toScheme) (congrArg σ_η.base hsp).symm).mpr
    (ne_genericPoint_of_section C_η σ_0 hσ0_str)

lemma jetFibreMap_ramification_ge_two {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1}
    (charts : FormalDeformationCharts π 𝒟_inf ξ₀) (z : ramSupport π) {x_pt : PowerSeries (AlgebraicClosure K)}
    (hx_cc : x_pt.constantCoeff = 0) (φ₀ : PowerSeries (AlgebraicClosure K) →+* PowerSeries (AlgebraicClosure K))
    (hφ₀_C : ∀ c : AlgebraicClosure K, φ₀ (PowerSeries.C c) = PowerSeries.C c)
    (toL_s : PowerSeries (AlgebraicClosure K) →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (htoL_comp : toL_s.comp φ₀ = (algebraMap (LaurentSeries (AlgebraicClosure K)) _).comp
      (algebraMap (PowerSeries (AlgebraicClosure K)) (LaurentSeries (AlgebraicClosure K))))
    (hφ₀_cc : ∀ f : PowerSeries (AlgebraicClosure K), (φ₀ f).constantCoeff = f.constantCoeff)
    (htoL_inj : Function.Injective toL_s)
    (hcc : (branchSeriesHom π 𝒟_inf charts z hx_cc φ₀ (ramChartGerm π z)).constantCoeff = 0)
    (hF_deriv_series : evalZero x_pt ((PowerSeries.derivative (deformationSeries
      (ramificationIdxAt (CurveCover.baseChange (AlgebraicClosure K) π) z.1
        (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2))
      (lamFunctional (CurveCover.baseChange (AlgebraicClosure K) π) z
        (ramChartGerm π z) (ramBranchChart π z).hu_irred (charts.varpi z) (charts.hvarpi z) ξ₀)
      (charts.mu z) (charts.g₂ z) (charts.H z))).map φ₀) = 0) :
    2 ≤ @ramificationIdxAt (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) _
      (charZero_laurentSeriesAlgClosureLocal K) _ _ _ (𝒟_inf.cover.fibre (geometricGenericBasePoint K))
      ((jetFibreMap π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp).base
        (IsLocalRing.closedPoint (DualNumber (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))))))
      (jetFibreMap_ne_genericPoint π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp) := by
  let Ω_η := AlgebraicClosure (LaurentSeries (AlgebraicClosure K)); have _ : CharZero Ω_η := charZero_laurentSeriesAlgClosureLocal K
  let C_η := 𝒟_inf.C_A.fibre (geometricGenericBasePoint K); let π_η := 𝒟_inf.cover.fibre (geometricGenericBasePoint K)
  let σ_η := jetFibreMap π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp
  let Q_η := branchPointFibre π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp
  let σ_W := jetWMap π 𝒟_inf charts z hx_cc φ₀ toL_s; let proj_Cη := projCηToBase 𝒟_inf
  let p := σ_η.base (IsLocalRing.closedPoint (DualNumber Ω_η))
  let hp_ne := jetFibreMap_ne_genericPoint π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp; let W_η := proj_Cη ⁻¹ᵁ charts.W z
  have hfW : σ_W.base (IsLocalRing.closedPoint (DualNumber Ω_η)) ∈ charts.W z :=
    (congrArg (((Spec.map (CommRingCat.ofHom ((evalJetL x_pt hx_cc φ₀ toL_s).comp (charts.Φ_C z)))).base
      (IsLocalRing.closedPoint (DualNumber Ω_η))) ∈ ·) (charts.hW z).fromSpec_preimage_self).mpr (Set.mem_univ _)
  have hpW : proj_Cη.base p ∈ charts.W z :=
    (congrArg (fun f : Spec (.of (DualNumber Ω_η)) ⟶ (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme =>
      f.base (IsLocalRing.closedPoint (DualNumber Ω_η)) ∈ charts.W z)
      (jetFibreMap_proj π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp)).mpr hfW
  let G := charts.Φ_C z (charts.x_sec z); let a : Ω_η := toL_s (evalZero x_pt (G.map φ₀))
  let b : Ω_η := toL_s (evalZero x_pt ((PowerSeries.derivative G).map φ₀))
  have hd0 : PowerSeries.coeff 0 (PowerSeries.derivative G) = PowerSeries.coeff 1 G := by
    rw [PowerSeries.coeff_derivative]; simp
  have hb_cc : (evalZero x_pt ((PowerSeries.derivative G).map φ₀)).constantCoeff ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalZero, Finset.sum_range_one, pow_zero, mul_one,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ₀_cc, hd0]
    exact charts.hx_sec z
  have hb_ne : b ≠ 0 := fun h0 => hb_cc (by rw [htoL_inj (h0.trans (map_zero toL_s).symm), map_zero])
  let sc : Ω_η → Γ(C_η.toScheme, W_η) := fun c => (C_η.str.appLE ⊤ W_η le_top).hom ((Scheme.ΓSpecIso (.of Ω_η)).inv.hom c)
  let x_Wη : Γ(C_η.toScheme, W_η) := sc b⁻¹ * ((proj_Cη.app (charts.W z)).hom (charts.x_sec z) - sc a)
  refine ramificationIdxAt_ge_two_of_jet π_η σ_η Q_η hp_ne
    (jetFibreMap_comm π 𝒟_inf charts z hx_cc φ₀ hφ₀_C toL_s htoL_comp hcc hF_deriv_series)
    (C_η.toScheme.presheaf.germ W_η p hpW x_Wη) ?_
  have hy1 : (Scheme.stalkClosedPointTo σ_η).hom (C_η.toScheme.presheaf.germ W_η p hpW
      ((proj_Cη.app (charts.W z)).hom (charts.x_sec z))) = TrivSqZeroExt.inl a + TrivSqZeroExt.inr b :=
    (germ_stalkClosedPointTo_comp_congr σ_η proj_Cη (jetFibreMap_proj π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp)
      (charts.W z) hpW hfW (charts.x_sec z)).trans (germ_stalkClosedPointTo_specMap_fromSpec (charts.hW z) _ hfW (charts.x_sec z))
  have hσ_str : σ_η ≫ C_η.str = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω_η Ω_η)) :=
    jetFibreMap_str π 𝒟_inf charts z hx_cc φ₀ toL_s htoL_comp
  have hy2 : ∀ c : Ω_η, (Scheme.stalkClosedPointTo σ_η).hom (C_η.toScheme.presheaf.germ W_η p hpW (sc c)) = TrivSqZeroExt.inl c :=
    fun c => (congrArg (Scheme.stalkClosedPointTo σ_η).hom (TopCat.Presheaf.germ_res_apply C_η.toScheme.presheaf
      (homOfLE (le_top : W_η ≤ C_η.str ⁻¹ᵁ ⊤)) p hpW ((C_η.str.app ⊤).hom ((Scheme.ΓSpecIso (.of Ω_η)).inv.hom c)))).trans
      ((germ_stalkClosedPointTo_comp_congr σ_η C_η.str hσ_str ⊤ (Set.mem_univ _) (Set.mem_univ _) _).trans
        ((germ_stalkClosedPointTo_specMap_top (TrivSqZeroExt.inlHom Ω_η Ω_η) _).trans
          (congrArg (TrivSqZeroExt.inlHom Ω_η Ω_η) (congrArg (fun g : CommRingCat.of Ω_η ⟶ .of Ω_η => g.hom c)
            (Scheme.ΓSpecIso (.of Ω_η)).inv_hom_id))))
  let f := (Scheme.stalkClosedPointTo σ_η).hom.comp (C_η.toScheme.presheaf.germ W_η p hpW).hom
  have hm : f x_Wη = TrivSqZeroExt.inl b⁻¹ * (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b - TrivSqZeroExt.inl a) :=
    (map_mul f _ _).trans (congrArg₂ (· * ·) (hy2 b⁻¹) ((map_sub f _ _).trans (congrArg₂ (· - ·) hy1 (hy2 a))))
  exact hm.trans ((congrArg (TrivSqZeroExt.inl b⁻¹ * ·) (add_sub_cancel_left _ _)).trans
    ((TrivSqZeroExt.inl_mul_inr b⁻¹ b).trans (congrArg TrivSqZeroExt.inr ((smul_eq_mul b⁻¹ b).trans (inv_mul_cancel₀ hb_ne)))))

private lemma chosenBranchChart_germ_eq_of_eq {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (D_Ω : SmoothCurve Ω) {b₁ b₂ : D_Ω.toScheme} (h : b₁ = b₂)
    (hb₁ : b₁ ≠ genericPoint D_Ω.toScheme) (hb₂ : b₂ ≠ genericPoint D_Ω.toScheme) :
    h ▸ (D_Ω.toScheme.presheaf.germ (chosenBranchChart D_Ω b₁ hb₁).V _ (chosenBranchChart D_Ω b₁ hb₁).hbV
      (chosenBranchChart D_Ω b₁ hb₁).u) =
      D_Ω.toScheme.presheaf.germ (chosenBranchChart D_Ω b₂ hb₂).V _ (chosenBranchChart D_Ω b₂ hb₂).hbV
        (chosenBranchChart D_Ω b₂ hb₂).u := by
  subst h; rfl

/-- Build the `∑ (e_z - 1)` pairwise distinct ramified points on the geometric generic fibre
`𝒟_inf.cover.fibre q_η_geom` with pairwise distinct branch images. -/
theorem exists_ramifiedCluster_genericGeomFibre {K : Type u} [Field K] [CharZero K]
    {C D : SmoothCurve K} (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange (AlgebraicClosure K) π))
      (SheafOfModules.unit (C.baseChange (AlgebraicClosure K)).toScheme.ringCatSheaf) 1)
    (hgood : ξ₀ ∈ goodLocus π (AlgebraicClosure K)) (charts : FormalDeformationCharts π 𝒟_inf ξ₀) :
    ∃ (p : ClusterIdx (CurveCover.baseChange (AlgebraicClosure K) π) →
        (𝒟_inf.C_A.fibre (geometricGenericBasePoint K)).toScheme)
      (hp_ne : ∀ i, p i ≠ genericPoint (𝒟_inf.C_A.fibre (geometricGenericBasePoint K)).toScheme),
      Function.Injective p ∧
      (∀ i, 2 ≤ @ramificationIdxAt (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) _
        (charZero_laurentSeriesAlgClosureLocal K) _ _ _
        (𝒟_inf.cover.fibre (geometricGenericBasePoint K)) (p i) (hp_ne i)) ∧
      Function.Injective (fun i => (𝒟_inf.cover.fibre (geometricGenericBasePoint K)).toHom.base (p i)) := by
  classical
  let Ω := AlgebraicClosure K; let Ω_η := AlgebraicClosure (LaurentSeries Ω)
  have _ : CharZero Ω := charZero_of_ringHom_injectiveLocal (algebraMap K Ω) (RingHom.injective _)
  have _ : CharZero Ω_η := charZero_laurentSeriesAlgClosureLocal K
  let q_η_geom := geometricGenericBasePoint K; let π_η := 𝒟_inf.cover.fibre q_η_geom
  let C_η := 𝒟_inf.C_A.fibre q_η_geom; let D_η := (constCurve D (PowerSeries K)).fibre q_η_geom
  let D_Ω := D.baseChange Ω; let π_Ω := CurveCover.baseChange Ω π
  let S_Ω := ramificationSupportFinset π_Ω; let bc := ramBranchChart π
  let e_fn : S_Ω → ℕ := fun z => ramificationIdxAt π_Ω z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π_Ω z.2)
  let lam_fn : S_Ω → Ω := fun z => lamFunctional π_Ω z (ramChartGerm π z)
    (bc z).hu_irred (charts.varpi z) (charts.hvarpi z) ξ₀
  have hsep : ∀ z₁ z₂ : S_Ω, z₁ ≠ z₂ → π_Ω.toHom.base z₁.1 = π_Ω.toHom.base z₂.1 → lam_fn z₁ ≠ lam_fn z₂ :=
    fun z₁ z₂ hne hb heq => by
      have htr : hb ▸ ramChartGerm π z₁ = ramChartGerm π z₂ := chosenBranchChart_germ_eq_of_eq D_Ω hb _ _
      refine lamFunctional_ne_of_goodLocus π Ω hgood hne hb _ (bc z₁).hu_irred
        (charts.varpi z₁) (charts.hvarpi z₁) (charts.varpi z₂) (charts.hvarpi z₂) (heq.trans ?_)
      have hgen : ∀ (u' : D_Ω.toScheme.presheaf.stalk (π_Ω.toHom.base z₂.1)) (hu' : Irreducible u')
          (_ : u' = ramChartGerm π z₂),
          lamFunctional π_Ω z₂ u' hu' (charts.varpi z₂) (charts.hvarpi z₂) ξ₀ = lam_fn z₂ := by
        rintro _ _ rfl; rfl
      exact (hgen _ _ htr).symm
  obtain ⟨U, P, x₀, emb, hM_pos, hemb_comp, -, hx₀_cc, -, -, hderiv1, -, hval_mod, -, hval_ne_emb⟩ :=
    formalSplitting_cluster_values_pairwise_distinct e_fn (fun z => ramificationIdxAt_ge_two_of_mem π_Ω z)
      lam_fn charts.mu charts.g₂ charts.H (fun z he3 => (congrArg (· ≠ 0) (charts.hmu z he3)).mpr
        (muFunctional_ne_zero_of_goodLocus π Ω hgood z he3 _ (bc z).hu_irred _ (charts.hvarpi z)))
      (fun z₁ z₂ => π_Ω.toHom.base z₁.1 = π_Ω.toHom.base z₂.1) hsep
  let M := Finset.univ.lcm (fun z : S_Ω => e_fn z - 1); have hM_ne : M ≠ 0 := Nat.pos_iff_ne_zero.mp hM_pos
  let φ₀ := puiseuxPowerSeriesSubst Ω (M - 1)
  have hφ₀_C : ∀ c : Ω, φ₀ (PowerSeries.C c) = PowerSeries.C c := fun c => puiseuxPowerSeriesSubst_C (M - 1) c
  let toL_s : PowerSeries Ω →+* Ω_η := emb.comp (algebraMap (PowerSeries Ω) (LaurentSeries Ω))
  let toL_t : PowerSeries Ω →+* Ω_η := (algebraMap (LaurentSeries Ω) Ω_η).comp (algebraMap (PowerSeries Ω) (LaurentSeries Ω))
  have htoL_comp : toL_s.comp φ₀ = toL_t := RingHom.ext fun f => by
    change emb (algebraMap _ _ (puiseuxPowerSeriesSubst Ω (M - 1) f)) = _
    rw [← puiseuxLaurentSubst_algebraMap, ← RingHom.comp_apply emb, hemb_comp]; rfl
  have htoL_inj : Function.Injective toL_s :=
    (RingHom.injective emb).comp (IsFractionRing.injective (PowerSeries Ω) (LaurentSeries Ω))
  have hcc : ∀ i : ClusterIdx π_Ω, (branchSeriesHom π 𝒟_inf charts i.1 (hx₀_cc i.1 i.2) φ₀ (ramChartGerm π i.1)).constantCoeff = 0 :=
    fun i => branchSeriesHom_u_cc_zero π 𝒟_inf charts i.1 (hx₀_cc i.1 i.2) φ₀ hM_ne (lam_fn i.1) (hval_mod i.1 i.2)
  let σ_η : ∀ i : ClusterIdx π_Ω, Spec (.of (DualNumber Ω_η)) ⟶ C_η.toScheme := fun i => jetFibreMap π 𝒟_inf charts i.1 (hx₀_cc i.1 i.2) φ₀ toL_s htoL_comp
  let p : ClusterIdx π_Ω → C_η.toScheme := fun i => (σ_η i).base (IsLocalRing.closedPoint (DualNumber Ω_η))
  have hp_ne : ∀ i, p i ≠ genericPoint C_η.toScheme := fun i => jetFibreMap_ne_genericPoint π 𝒟_inf charts i.1 (hx₀_cc i.1 i.2) φ₀ toL_s htoL_comp
  have hp_ram : ∀ i, 2 ≤ @ramificationIdxAt Ω_η _ (charZero_laurentSeriesAlgClosureLocal K) _ _ _ π_η (p i) (hp_ne i) :=
    fun i => jetFibreMap_ramification_ge_two π 𝒟_inf charts i.1 (hx₀_cc i.1 i.2) φ₀ hφ₀_C
      toL_s htoL_comp (constantCoeff_puiseuxPowerSeriesSubst (M - 1)) htoL_inj (hcc i) (hderiv1 i.1 i.2)
  have hp_branch_inj : Function.Injective (fun i => π_η.toHom.base (p i)) := by
    intro i₁ i₂ hbr; by_cases hi_eq : i₁ = i₂; · exact hi_eq
    have hb1 := curveCover_map_ne_genericPoint π_η (hp_ne i₁)
    let Q_η : ∀ i : ClusterIdx π_Ω, Spec (.of Ω_η) ⟶ D_η.toScheme := fun i => branchPointFibre π 𝒟_inf charts i.1 (hx₀_cc i.1 i.2) φ₀ hφ₀_C toL_s htoL_comp
    let Q_DΩ : ∀ i : ClusterIdx π_Ω, Spec (.of Ω_η) ⟶ D_Ω.toScheme := fun i => branchPointDΩ π 𝒟_inf charts i.1 (hx₀_cc i.1 i.2) φ₀ toL_s
    let g_DΩ : ∀ i : ClusterIdx π_Ω, Spec (.of (PowerSeries Ω)) ⟶ D_Ω.toScheme := fun i => branchSpecMap π 𝒟_inf charts i.1 (hx₀_cc i.1 i.2) φ₀
    have hcomm : ∀ i, σ_η i ≫ π_η.toHom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω_η Ω_η)) ≫ Q_η i :=
      fun i => jetFibreMap_comm π 𝒟_inf charts i.1 (hx₀_cc i.1 i.2) φ₀ hφ₀_C toL_s htoL_comp (hcc i) (hderiv1 i.1 i.2)
    have hsp : (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω_η Ω_η))).base (IsLocalRing.closedPoint (DualNumber Ω_η)) = IsLocalRing.closedPoint Ω_η :=
      AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom (TrivSqZeroExt.inlHom Ω_η Ω_η))
    have hQ_pt : ∀ i, (Q_η i).base (IsLocalRing.closedPoint Ω_η) = π_η.toHom.base (p i) := fun i =>
      (congrArg (Q_η i).base hsp.symm).trans
        ((congrArg (fun f : Spec (.of (DualNumber Ω_η)) ⟶ D_η.toScheme => f.base (IsLocalRing.closedPoint (DualNumber Ω_η))) (hcomm i)).symm)
    have hQ_η_eq := (eq_canonicalClosedGeomPoint_of_comp_str D_η hb1 (Q_η i₁)
        (branchPointFibre_str π 𝒟_inf charts i₁.1 (hx₀_cc i₁.1 i₁.2) φ₀ hφ₀_C toL_s htoL_comp) (hQ_pt i₁)).trans
      (eq_canonicalClosedGeomPoint_of_comp_str D_η hb1 (Q_η i₂)
        (branchPointFibre_str π 𝒟_inf charts i₂.1 (hx₀_cc i₂.1 i₂.2) φ₀ hφ₀_C toL_s htoL_comp) ((hQ_pt i₂).trans hbr.symm)).symm
    have hQ_DΩ_eq : Q_DΩ i₁ = Q_DΩ i₂ := by
      apply Limits.pullback.hom_ext
      · exact (branchPointDΩ_str π 𝒟_inf charts i₁.1 (hx₀_cc i₁.1 i₁.2) φ₀ hφ₀_C toL_s toL_t htoL_comp).trans
          (branchPointDΩ_str π 𝒟_inf charts i₂.1 (hx₀_cc i₂.1 i₂.2) φ₀ hφ₀_C toL_s toL_t htoL_comp).symm
      · have h := congrArg (fun q : Spec (.of Ω_η) ⟶ D_η.toScheme =>
          q ≫ Limits.pullback.snd q_η_geom (constCurve D (PowerSeries K)).str ≫ Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str) hQ_η_eq
        exact (branchPointFibre_snd_snd π 𝒟_inf charts i₁.1 (hx₀_cc i₁.1 i₁.2) φ₀ hφ₀_C toL_s htoL_comp).symm.trans
          (h.trans (branchPointFibre_snd_snd π 𝒟_inf charts i₂.1 (hx₀_cc i₂.1 i₂.2) φ₀ hφ₀_C toL_s htoL_comp))
    by_cases hb_eq : π_Ω.toHom.base i₁.1.1 = π_Ω.toHom.base i₂.1.1
    · exfalso
      have htr_u : ∀ (b₁ b₂ : D_Ω.toScheme) (hb₁ : b₁ ≠ genericPoint D_Ω.toScheme) (hb₂ : b₂ ≠ genericPoint D_Ω.toScheme)
          (_ : b₁ = b₂) (φ₁ : Γ(D_Ω.toScheme, (chosenBranchChart D_Ω b₁ hb₁).V) →+* Ω_η)
          (φ₂ : Γ(D_Ω.toScheme, (chosenBranchChart D_Ω b₂ hb₂).V) →+* Ω_η),
          Spec.map (CommRingCat.ofHom φ₁) ≫ (chosenBranchChart D_Ω b₁ hb₁).hV.fromSpec =
            Spec.map (CommRingCat.ofHom φ₂) ≫ (chosenBranchChart D_Ω b₂ hb₂).hV.fromSpec →
          φ₁ (chosenBranchChart D_Ω b₁ hb₁).u = φ₂ (chosenBranchChart D_Ω b₂ hb₂).u := by
        rintro b₁ _ hb₁ hb₂ rfl φ₁ φ₂ hspec
        exact congrArg (fun (g : Γ(D_Ω.toScheme, (chosenBranchChart D_Ω b₁ hb₁).V) →+* Ω_η) =>
          g (chosenBranchChart D_Ω b₁ hb₁).u) (specMap_fromSpec_inj _ hspec)
      have h_val_eq := htr_u _ _ _ _ hb_eq _ _
        ((branchPointDΩ_fac π 𝒟_inf charts i₁.1 (hx₀_cc i₁.1 i₁.2) φ₀ toL_s).symm.trans
          (hQ_DΩ_eq.trans (branchPointDΩ_fac π 𝒟_inf charts i₂.1 (hx₀_cc i₂.1 i₂.2) φ₀ toL_s)))
      have hv1 := congrArg (fun x => emb (algebraMap (PowerSeries Ω) (LaurentSeries Ω) x)) (branchSeriesHom_u_eval π 𝒟_inf charts i₁.1 (hx₀_cc i₁.1 i₁.2) φ₀)
      have hv2 := congrArg (fun x => emb (algebraMap (PowerSeries Ω) (LaurentSeries Ω) x)) (branchSeriesHom_u_eval π 𝒟_inf charts i₂.1 (hx₀_cc i₂.1 i₂.2) φ₀)
      exact hval_ne_emb i₁.1 i₂.1 i₁.2 i₂.2
        (fun hsame => by rcases i₁ with ⟨z₁, a₁⟩; rcases i₂ with ⟨z₂, a₂⟩; exact hi_eq (Sigma.ext hsame.1 hsame.2))
        (Or.inr hb_eq) (hv1.symm.trans (h_val_eq.trans hv2))
    · exact absurd ((branchSpecMap_closedPoint π 𝒟_inf charts i₁.1 (hx₀_cc i₁.1 i₁.2) φ₀ (hcc i₁)).symm.trans
        ((eq_special_point_of_generic_eq D_Ω toL_s htoL_inj (g_DΩ i₁) (g_DΩ i₂)
          ((branchSpecMap_str π 𝒟_inf charts i₁.1 (hx₀_cc i₁.1 i₁.2) φ₀ hφ₀_C).trans
            (branchSpecMap_str π 𝒟_inf charts i₂.1 (hx₀_cc i₂.1 i₂.2) φ₀ hφ₀_C).symm)
          hQ_DΩ_eq).trans (branchSpecMap_closedPoint π 𝒟_inf charts i₂.1 (hx₀_cc i₂.1 i₂.2) φ₀ (hcc i₂)))) hb_eq
  exact ⟨p, hp_ne, fun i₁ i₂ h => hp_branch_inj (congrArg π_η.toHom.base h), hp_ram, hp_branch_inj⟩

end GenericFibreRamifiedCluster

end SimplyBranched.Deformation
