/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import SimplyBranched.Basic
public import SimplyBranched.PadicTopology
public import SimplyBranched.Conductors.WildConductor
public import SimplyBranched.Conductors.BranchPolynomial
public import SimplyBranched.Conductors.BranchPolyEquality
public import SimplyBranched.Conductors.ElladicInvariance
public import SimplyBranched.FixedSource.CurveFoundations
public import SimplyBranched.Deformation.SimplyBranchedOpen
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UnramifiedLocusBaseChange

/-!
# Main Application: Spencer §1.2 Corollary 1.3 (`w_K(π) = sw_K(H¹(C_{K̄}, ℚ_ℓ))`)

Establishes helper lemmas for Corollary 1.3 decoupled from `Deformation/MainTheorem.lean` via the
explicit interfaces `Theorem1_1` and `SimplyBranchedDegreeTwoReduction`, used with the proved DDMM
Theorem 11.3 (`DDMM.ddmm_theorem_11_3`) and Kisin's local constancy (`Kisin.kisin_local_constancy`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open scoped ContinuousMap Classical IntermediateField TensorProduct

universe u

namespace SimplyBranched.Conductors

open SimplyBranched.WildConductor

section PadicTopologyHelpers

/-- Every Zariski-open subset of a `K`-scheme determines a `p`-adic open set of `KPointOver strT`. -/
lemma isOpen_padic_zariskiOpen {K : Type u} [Field K] [TopologicalSpace K]
    {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) (U : T.Opens) :
    @IsOpen _ (SimplyBranched.Padic.padicTopology strT)
      { t : SimplyBranched.Padic.KPointOver strT | t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ U } := by
  let _ := SimplyBranched.Padic.padicTopology strT
  rw [@isOpen_iff_mem_nhds _ (SimplyBranched.Padic.padicTopology strT)]; intro t ht
  obtain ⟨_, ⟨_, hV, rfl⟩, htV, hVU⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open ht U.2
  exact Filter.mem_of_superset ((SimplyBranched.Padic.isOpen_chartDomain strT hV).mem_nhds htV) fun _ hs => hVU hs

end PadicTopologyHelpers

section BranchCharpolyEval

/-- `A1SpecIso K` is a morphism over `Spec K`. -/
lemma A1SpecIso_hom_over (K : Type u) [Field K] :
    (A1SpecIso K).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) =
      (A1Open (Spec (.of K))).ι ≫ (projectiveLine K).str := by
  let e_mv := (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso
  refine ((Iso.inv_comp_eq (A1SpecIso K)).mp ?_).symm
  dsimp only [A1SpecIso, A1Open, projectiveLine]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.op_inv, Category.assoc]
  change Spec.map e_mv.inv ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).inv ≫ (projectiveSpaceOver.standardChartIso 1 0 e0 (Spec (.of K))).hom ≫
      (projectiveSpaceOver.standardChart 1 (Spec (.of K)) 0).ι ≫ (projectiveSpaceOver 1 (Spec (.of K))) ↘ (Spec (.of K)) = _
  rw [projectiveSpaceOver.standardChartIso_hom_ι_over, AffineSpace.SpecIso_inv_over,
    ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; ext1 c
  exact (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).commutes c

/-- Finiteness of the Kähler differentials on the `𝔸¹`-chart over a `K`-fibre `t ∈ data.U`. -/
lemma finite_kaehler_fibre {K : Type u} [Field K] {T : Scheme.{u}}
    {strT : T ⟶ Spec (.of K)} {qT : RelativeSmoothCurve T}
    {covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT)}
    {t₀ : SimplyBranched.Padic.KPointOver strT} (data : BranchPolyData strT covT t₀)
    (t : SimplyBranched.Padic.KPointOver strT) (ht : t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ data.U) :
    let D_t := ((projectiveLine K).toRelativeSmoothCurve.baseChange strT).fibre t.1
    let C_t := qT.fibre t.1; let π_t := covT.fibre t.1; let eD := baseChangeFibreIso (projectiveLine K) t
    let V_t := eD.hom ⁻¹ᵁ A1Open (Spec (.of K)); let W_t := π_t.toHom ⁻¹ᵁ V_t
    let _ : Algebra K Γ(D_t.toScheme, V_t) := SimplyBranched.Padic.chartAlg D_t.str V_t; let _ : Algebra K Γ(C_t.toScheme, W_t) := SimplyBranched.Padic.chartAlg C_t.str W_t
    let _ : Algebra Γ(D_t.toScheme, V_t) Γ(C_t.toScheme, W_t) := (π_t.toHom.appLE V_t W_t le_rfl).hom.toAlgebra
    have _ := chartAlg_isScalarTower π_t.toHom π_t.over (le_rfl : W_t ≤ π_t.toHom ⁻¹ᵁ V_t)
    Module.Finite K Ω[Γ(C_t.toScheme, W_t) ⁄ Γ(D_t.toScheme, V_t)] := by
  intro D_t C_t π_t eD V_t W_t _ _ _ _
  let U := data.U; let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT
  let V := branchA1Open strT U; let W := covT.toHom ⁻¹ᵁ V
  let R' := Γ(T, U); let A' := Γ(D_T.toScheme, V); let B' := Γ(qT.toScheme, W)
  let _ : Algebra A' B' := (covT.toHom.appLE V W le_rfl).hom.toAlgebra; let _ : Algebra R' A' := (D_T.str.appLE U V inf_le_left).hom.toAlgebra
  let _ : Algebra R' B' := (qT.str.appLE U W (branchW_le covT U)).hom.toAlgebra
  have _ := relCover_isScalarTower covT.toHom D_T.str qT.str covT.over inf_le_left le_rfl (branchW_le covT U)
  have _ := data.finite_branchMod; have _ := data.free_branchMod
  let p_Dt : D_t.toScheme ⟶ D_T.toScheme := pullback.snd t.1 D_T.str; let p_qt : C_t.toScheme ⟶ qT.toScheme := pullback.snd t.1 qT.str
  have hVt_eq : V_t = p_Dt ⁻¹ᵁ V := by
    ext z
    have hD_pt : D_T.str.base (p_Dt.base z) ∈ U := by
      have hc := congrArg (fun f : D_t.toScheme ⟶ T => f.base z) (pullback.condition (f := t.1) (g := D_T.str))
      change t.1.base ((pullback.fst t.1 D_T.str).base z) = D_T.str.base (p_Dt.base z) at hc
      rw [Subsingleton.elim ((pullback.fst t.1 D_T.str).base z) (SimplyBranched.Padic.specFieldPoint K)] at hc; exact hc ▸ ht
    exact ⟨fun h => ⟨hD_pt, h⟩, fun h => h.2⟩
  have hpb_comm : π_t.toHom ≫ p_Dt = p_qt ≫ covT.toHom := pullback.lift_snd _ _ _
  have hWt_eq : W_t = p_qt ⁻¹ᵁ W := by
    ext z; change π_t.toHom.base z ∈ V_t ↔ covT.toHom.base (p_qt.base z) ∈ V; rw [hVt_eq]
    change (π_t.toHom ≫ p_Dt).base z ∈ V ↔ (p_qt ≫ covT.toHom).base z ∈ V; rw [hpb_comm]
  let A_t := Γ(D_t.toScheme, V_t); let B_t := Γ(C_t.toScheme, W_t)
  let _ : Algebra K R' := SimplyBranched.Padic.chartAlg strT U; let _ : Algebra R' K := (SimplyBranched.Padic.chartEquiv strT data.isAffine ⟨t, ht⟩).toRingHom.toAlgebra
  let _ : Algebra A' A_t := (p_Dt.appLE V V_t hVt_eq.le).hom.toAlgebra; let _ : Algebra B' B_t := (p_qt.appLE W W_t hWt_eq.le).hom.toAlgebra
  let _ : Algebra A' B_t := ((algebraMap A_t B_t).comp (algebraMap A' A_t)).toAlgebra
  let _ : Algebra R' A_t := (RingHom.comp (algebraMap K A_t) (algebraMap R' K)).toAlgebra; let _ : Algebra R' B_t := (RingHom.comp (algebraMap K B_t) (algebraMap R' K)).toAlgebra
  have _ : IsScalarTower R' K A_t := IsScalarTower.of_algebraMap_eq fun _ => rfl; have _ : IsScalarTower R' K B_t := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower A' A_t B_t := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht' : t.1.base (IsLocalRing.closedPoint K) ∈ U := by rw [Subsingleton.elim (IsLocalRing.closedPoint K) (SimplyBranched.Padic.specFieldPoint K)]; exact ht
  have hpo_A := isPushout_of_specPullback (IsPullback.of_hasPullback t.1 D_T.str).flip data.isAffine data.isAffineV inf_le_left hVt_eq ht'
  have hpo_B := isPushout_of_specPullback (IsPullback.of_hasPullback t.1 qT.str).flip data.isAffine data.isAffineW (branchW_le covT U) hWt_eq ht'
  have _ : IsScalarTower R' A' A_t := IsScalarTower.of_algebraMap_eq fun s => congrArg (fun ψ : CommRingCat.of R' ⟶ CommRingCat.of A_t => ψ.hom s) hpo_A.w.symm
  have _ : IsScalarTower R' B' B_t := IsScalarTower.of_algebraMap_eq fun s => congrArg (fun ψ : CommRingCat.of R' ⟶ CommRingCat.of B_t => ψ.hom s) hpo_B.w.symm
  have _ : IsScalarTower A' B' B_t := IsScalarTower.of_algebraMap_eq fun a => by
    change (π_t.toHom.appLE V_t W_t le_rfl).hom ((p_Dt.appLE V V_t hVt_eq.le).hom a) = (p_qt.appLE W W_t hWt_eq.le).hom ((covT.toHom.appLE V W le_rfl).hom a)
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun ψ : CommRingCat.of A' ⟶ CommRingCat.of B_t => ψ.hom a) (appLE_eq_of_eq hpb_comm _)
  have _ : IsScalarTower R' A' B_t := IsScalarTower.of_algebraMap_eq fun _ => by rw [IsScalarTower.algebraMap_apply R' B' B_t, IsScalarTower.algebraMap_apply R' A' B', ← IsScalarTower.algebraMap_apply A' B' B_t]
  have _ : IsScalarTower R' A_t B_t := IsScalarTower.of_algebraMap_eq fun _ => by rw [IsScalarTower.algebraMap_apply R' K B_t, IsScalarTower.algebraMap_apply R' K A_t, ← IsScalarTower.algebraMap_apply K A_t B_t]
  have _ : Algebra.IsPushout R' K A' A_t := (CommRingCat.isPushout_iff_isPushout.mp hpo_A).symm; have _ : Algebra.IsPushout R' K B' B_t := (CommRingCat.isPushout_iff_isPushout.mp hpo_B).symm
  exact Module.Finite.equiv (kaehler_baseChange_pushout_equiv R' K A' A_t B' B_t)

/-- Evaluating `data.F t` at `t ∈ data.U` recovers the charpoly of `x_t` on `Ω¹_{B_t/A_t}`. -/
lemma branchPoly_eval_eq_charpoly {K : Type u} [Field K] {T : Scheme.{u}}
    {strT : T ⟶ Spec (.of K)} {qT : RelativeSmoothCurve T}
    {covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT)}
    {t₀ : SimplyBranched.Padic.KPointOver strT} (data : BranchPolyData strT covT t₀)
    (t : SimplyBranched.Padic.KPointOver strT) (ht : t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ data.U) :
    let D_t := ((projectiveLine K).toRelativeSmoothCurve.baseChange strT).fibre t.1
    let C_t := qT.fibre t.1; let π_t := covT.fibre t.1; let eD := baseChangeFibreIso (projectiveLine K) t
    let V_t := eD.hom ⁻¹ᵁ A1Open (Spec (.of K)); let W_t := π_t.toHom ⁻¹ᵁ V_t
    let _ : Algebra K Γ(D_t.toScheme, V_t) := SimplyBranched.Padic.chartAlg D_t.str V_t
    let _ : Algebra K Γ(C_t.toScheme, W_t) := SimplyBranched.Padic.chartAlg C_t.str W_t
    let _ : Algebra Γ(D_t.toScheme, V_t) Γ(C_t.toScheme, W_t) := (π_t.toHom.appLE V_t W_t le_rfl).hom.toAlgebra
    have _ := chartAlg_isScalarTower π_t.toHom π_t.over (le_rfl : W_t ≤ π_t.toHom ⁻¹ᵁ V_t)
    have _ := finite_kaehler_fibre data t ht
    let x_t := eD.hom.appLE (A1Open (Spec (.of K))) V_t le_rfl (A1Coord K)
    data.F t = LinearMap.charpoly (Algebra.lsmul K K Ω[Γ(C_t.toScheme, W_t) ⁄ Γ(D_t.toScheme, V_t)]
      (algebraMap Γ(D_t.toScheme, V_t) Γ(C_t.toScheme, W_t) x_t)) := by
  intro D_t C_t π_t eD V_t W_t _ _ _ _ _ x_t
  let U := data.U; let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT
  let p_D : D_T.toScheme ⟶ (projectiveLine K).toScheme := pullback.snd strT (projectiveLine K).str; let V := branchA1Open strT U; let W := covT.toHom ⁻¹ᵁ V
  let R' := Γ(T, U); let A' := Γ(D_T.toScheme, V); let B' := Γ(qT.toScheme, W)
  let _ : Algebra A' B' := (covT.toHom.appLE V W le_rfl).hom.toAlgebra; let _ : Algebra R' A' := (D_T.str.appLE U V inf_le_left).hom.toAlgebra
  let _ : Algebra R' B' := (qT.str.appLE U W (branchW_le covT U)).hom.toAlgebra
  have _ := relCover_isScalarTower covT.toHom D_T.str qT.str covT.over inf_le_left le_rfl (branchW_le covT U)
  have _ := data.finite_branchMod; have _ := data.free_branchMod
  let p_Dt : D_t.toScheme ⟶ D_T.toScheme := pullback.snd t.1 D_T.str; let p_qt : C_t.toScheme ⟶ qT.toScheme := pullback.snd t.1 qT.str
  have hVt_eq : V_t = p_Dt ⁻¹ᵁ V := by
    ext z
    have hD_pt : D_T.str.base (p_Dt.base z) ∈ U := by
      have hc := congrArg (fun f : D_t.toScheme ⟶ T => f.base z) (pullback.condition (f := t.1) (g := D_T.str))
      change t.1.base ((pullback.fst t.1 D_T.str).base z) = D_T.str.base (p_Dt.base z) at hc
      rw [Subsingleton.elim ((pullback.fst t.1 D_T.str).base z) (SimplyBranched.Padic.specFieldPoint K)] at hc; exact hc ▸ ht
    exact ⟨fun h => ⟨hD_pt, h⟩, fun h => h.2⟩
  have hpb_comm : π_t.toHom ≫ p_Dt = p_qt ≫ covT.toHom := pullback.lift_snd _ _ _
  have hWt_eq : W_t = p_qt ⁻¹ᵁ W := by
    ext z; change π_t.toHom.base z ∈ V_t ↔ covT.toHom.base (p_qt.base z) ∈ V; rw [hVt_eq]
    change (π_t.toHom ≫ p_Dt).base z ∈ V ↔ (p_qt ≫ covT.toHom).base z ∈ V; rw [hpb_comm]
  let A_t := Γ(D_t.toScheme, V_t); let B_t := Γ(C_t.toScheme, W_t)
  let _ : Algebra K R' := SimplyBranched.Padic.chartAlg strT U; let _ : Algebra R' K := (SimplyBranched.Padic.chartEquiv strT data.isAffine ⟨t, ht⟩).toRingHom.toAlgebra
  let _ : Algebra A' A_t := (p_Dt.appLE V V_t hVt_eq.le).hom.toAlgebra; let _ : Algebra B' B_t := (p_qt.appLE W W_t hWt_eq.le).hom.toAlgebra
  let _ : Algebra A' B_t := ((algebraMap A_t B_t).comp (algebraMap A' A_t)).toAlgebra
  let _ : Algebra R' A_t := (RingHom.comp (algebraMap K A_t) (algebraMap R' K)).toAlgebra; let _ : Algebra R' B_t := (RingHom.comp (algebraMap K B_t) (algebraMap R' K)).toAlgebra
  have _ : IsScalarTower R' K A_t := IsScalarTower.of_algebraMap_eq fun _ => rfl; have _ : IsScalarTower R' K B_t := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower A' A_t B_t := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht' : t.1.base (IsLocalRing.closedPoint K) ∈ U := by rw [Subsingleton.elim (IsLocalRing.closedPoint K) (SimplyBranched.Padic.specFieldPoint K)]; exact ht
  have hpo_A := isPushout_of_specPullback (IsPullback.of_hasPullback t.1 D_T.str).flip data.isAffine data.isAffineV inf_le_left hVt_eq ht'
  have hpo_B := isPushout_of_specPullback (IsPullback.of_hasPullback t.1 qT.str).flip data.isAffine data.isAffineW (branchW_le covT U) hWt_eq ht'
  have _ : IsScalarTower R' A' A_t := IsScalarTower.of_algebraMap_eq fun s => congrArg (fun ψ : CommRingCat.of R' ⟶ CommRingCat.of A_t => ψ.hom s) hpo_A.w.symm
  have _ : IsScalarTower R' B' B_t := IsScalarTower.of_algebraMap_eq fun s => congrArg (fun ψ : CommRingCat.of R' ⟶ CommRingCat.of B_t => ψ.hom s) hpo_B.w.symm
  have _ : IsScalarTower A' B' B_t := IsScalarTower.of_algebraMap_eq fun a => by
    change (π_t.toHom.appLE V_t W_t le_rfl).hom ((p_Dt.appLE V V_t hVt_eq.le).hom a) = (p_qt.appLE W W_t hWt_eq.le).hom ((covT.toHom.appLE V W le_rfl).hom a)
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun ψ : CommRingCat.of A' ⟶ CommRingCat.of B_t => ψ.hom a) (appLE_eq_of_eq hpb_comm _)
  have _ : IsScalarTower R' A' B_t := IsScalarTower.of_algebraMap_eq fun _ => by rw [IsScalarTower.algebraMap_apply R' B' B_t, IsScalarTower.algebraMap_apply R' A' B', ← IsScalarTower.algebraMap_apply A' B' B_t]
  have _ : IsScalarTower R' A_t B_t := IsScalarTower.of_algebraMap_eq fun _ => by rw [IsScalarTower.algebraMap_apply R' K B_t, IsScalarTower.algebraMap_apply R' K A_t, ← IsScalarTower.algebraMap_apply K A_t B_t]
  have _ : Algebra.IsPushout R' K A' A_t := (CommRingCat.isPushout_iff_isPushout.mp hpo_A).symm; have _ : Algebra.IsPushout R' K B' B_t := (CommRingCat.isPushout_iff_isPushout.mp hpo_B).symm
  let eΩ : (K ⊗[R'] Ω[B' ⁄ A']) ≃ₗ[K] Ω[B_t ⁄ A_t] := kaehler_baseChange_pushout_equiv R' K A' A_t B' B_t
  let A1 : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K))
  let x_R' := p_D.appLE A1 V inf_le_right (A1Coord K)
  let μ_R' := Algebra.lsmul R' R' Ω[B' ⁄ A'] (algebraMap A' B' x_R'); let μ_t := Algebra.lsmul K K Ω[B_t ⁄ A_t] (algebraMap A_t B_t x_t)
  have hx_eq : algebraMap A' A_t x_R' = x_t := by
    change (p_Dt.appLE V V_t hVt_eq.le).hom ((p_D.appLE A1 V inf_le_right).hom (A1Coord K)) =
      (eD.hom.appLE A1 V_t le_rfl).hom (A1Coord K)
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]; rfl
  have hconj : eΩ.conj (μ_R'.baseChange K) = μ_t := by
    apply LinearMap.ext; intro y; obtain ⟨z, rfl⟩ := eΩ.surjective y
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    simpa [μ_R', μ_t, hx_eq] using kaehler_baseChange_pushout_equiv_smul R' K A' A_t B' B_t x_R' z
  rw [data.F_def t ht, data.F_R'_eq]; change (μ_R'.charpoly).map (algebraMap R' K) = μ_t.charpoly; rw [← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]

end BranchCharpolyEval

section CoverTransportAndInfinity

/-- Canonical isomorphism of geometric fibres induced by a cover isomorphism `(eC, eD)`. -/
def geomFibreIsoOfIso {k : Type u} [Field k] {C₁ D₁ C₂ D₂ : SmoothCurve k} (π₁ : CurveCover k C₁ D₁) (π₂ : CurveCover k C₂ D₂)
    (eC : C₁.toScheme ≅ C₂.toScheme) (eD : D₁.toScheme ≅ D₂.toScheme) (hcomm : π₁.toHom ≫ eD.hom = eC.hom ≫ π₂.toHom) (y : GeomPoint D₁.toScheme) :
    { eF : geomFibre π₁.toHom y ≅ geomFibre π₂.toHom ⟨y.field, y.toHom ≫ eD.hom⟩ // eF.hom ≫ pullback.snd π₂.toHom (y.toHom ≫ eD.hom) = pullback.snd π₁.toHom y.toHom } :=
  ⟨pullbackMapIso' eC (Iso.refl _) eD hcomm (by simp), by
    dsimp only [pullbackMapIso', geomFibre, asIso_hom]
    exact (pullback.map_snd π₁.toHom y.toHom π₂.toHom (y.toHom ≫ eD.hom) eC.hom (Iso.refl (Spec (.of y.field))).hom eD.hom hcomm (by simp)).trans (Category.comp_id _)⟩

/-- Isomorphic curve covers have the same degree. -/
lemma deg_eq_of_isoCover {k : Type u} [Field k] {C₁ D₁ C₂ D₂ : SmoothCurve k} (π₁ : CurveCover k C₁ D₁) (π₂ : CurveCover k C₂ D₂)
    (eC : C₁.toScheme ≅ C₂.toScheme) (eD : D₁.toScheme ≅ D₂.toScheme) (hcomm : π₁.toHom ≫ eD.hom = eC.hom ≫ π₂.toHom) : π₁.deg = π₂.deg := by
  let b := genericPoint D₁.toScheme; let y₁ : GeomPoint D₁.toScheme := ⟨AlgebraicClosure (D₁.toScheme.residueField b),
    Spec.map (CommRingCat.ofHom (algebraMap (D₁.toScheme.residueField b) (AlgebraicClosure (D₁.toScheme.residueField b)))) ≫ D₁.toScheme.fromSpecResidueField b⟩
  obtain ⟨eF, heF⟩ := geomFibreIsoOfIso π₁ π₂ eC eD hcomm y₁
  let _ : Fintype (π₁.fibrePts y₁) := Fintype.ofFinite _; let _ : Fintype (π₂.fibrePts ⟨y₁.field, y₁.toHom ≫ eD.hom⟩) := Fintype.ofFinite _
  have hprops := (CurveCover.fibre_properties_of_isoOver π₁ π₂ y₁.toHom (y₁.toHom ≫ eD.hom) eF heF).1
  rw [← π₁.sum_ramificationIdx_eq_deg y₁, ← π₂.sum_ramificationIdx_eq_deg ⟨y₁.field, y₁.toHom ≫ eD.hom⟩]
  exact Finset.sum_equiv eF.hom.homeomorph.toEquiv (by simp) fun x _ => (hprops x).symm

/-- View `covT.fibre t.1` as a `CurveCover` over `projectiveLine K`. -/
def coverToProjectiveLine {K : Type u} [Field K] {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)} {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT)) (t : SimplyBranched.Padic.KPointOver strT) :
    CurveCover K (qT.fibre t.1) (projectiveLine K) where
  toHom := (covT.fibre t.1).toHom ≫ (baseChangeFibreIso (projectiveLine K) t).hom
  «over» := by rw [Category.assoc, baseChangeFibreIso_hom_over, (covT.fibre t.1).over]
  finite := inferInstance
  flat := inferInstance
  lfp := inferInstance
  deg := (covT.fibre t.1).deg
  deg_pos := (covT.fibre t.1).deg_pos
  finrank_eq y := by
    let eD := baseChangeFibreIso (projectiveLine K) t
    have hpb : IsPullback (𝟙 (qT.fibre t.1).toScheme) ((covT.fibre t.1).toHom ≫ eD.hom) (covT.fibre t.1).toHom eD.inv :=
      IsPullback.of_horiz_isIso ⟨by simp [Category.assoc]⟩
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb y, (covT.fibre t.1).finrank_eq]

private lemma formallyUnramified_iff_finrank_eq_one_of_local_isAlgClosed {k₀ S : Type u}
    [Field k₀] [IsAlgClosed k₀] [CommRing S] [IsLocalRing S] [Algebra k₀ S] (hfin : Module.Finite k₀ S) :
    Algebra.FormallyUnramified k₀ S ↔ Module.finrank k₀ S = 1 := by
  let m := IsLocalRing.maximalIdeal S; let κ := S ⧸ m
  have _ : Module.Finite k₀ κ := Module.Finite.of_surjective (Ideal.Quotient.mkₐ k₀ m).toLinearMap Ideal.Quotient.mk_surjective
  have _ : Algebra.IsIntegral k₀ κ := Algebra.IsIntegral.of_finite k₀ κ
  let e_res : k₀ ≃ₐ[k₀] κ := AlgEquiv.ofBijective (Algebra.ofId k₀ κ) (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k₀) (K := κ))
  constructor
  · intro _; let B := S ⧸ m ^ 2; let J : Ideal B := m.map (Ideal.Quotient.mk (m ^ 2))
    have hJ2 : J ^ 2 = ⊥ := by
      rw [← Ideal.map_pow (Ideal.Quotient.mk (m ^ 2)) m 2]; exact (Ideal.map_eq_bot_iff_le_ker _).mpr (by rw [Ideal.mk_ker])
    let f₁ : S →ₐ[k₀] B := Ideal.Quotient.mkₐ k₀ (m ^ 2)
    let f₂ : S →ₐ[k₀] B := (Algebra.ofId k₀ B).comp (e_res.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k₀ m))
    have heq : f₁ = f₂ := Algebra.FormallyUnramified.ext (I := J) ⟨2, hJ2⟩ fun x => by
      obtain ⟨c, hc⟩ := e_res.surjective (Ideal.Quotient.mk m x)
      have hs : x - algebraMap k₀ S c ∈ m := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        change Ideal.Quotient.mkₐ k₀ m x - Ideal.Quotient.mkₐ k₀ m (algebraMap k₀ S c) = 0
        rw [AlgHom.commutes]; exact sub_eq_zero.mpr (by change Ideal.Quotient.mk m x = algebraMap k₀ (S ⧸ m) c; rw [← hc]; rfl)
      have h2 : f₂ x = algebraMap k₀ B c := by
        dsimp only [f₂, AlgHom.comp_apply]; rw [Ideal.Quotient.mkₐ_eq_mk, ← hc]
        change algebraMap k₀ B (e_res.symm (e_res c)) = algebraMap k₀ B c; rw [AlgEquiv.symm_apply_apply]
      rw [Ideal.Quotient.eq, show f₁ x - f₂ x = f₁ (x - algebraMap k₀ S c) by rw [h2, map_sub, AlgHom.commutes]]
      exact Ideal.mem_map_of_mem _ hs
    have hm_le : m ≤ m • m := fun s hs => by
      have hf := congrArg (fun g : S →ₐ[k₀] B => g s) heq
      have hf2 : f₂ s = 0 := by dsimp only [f₂, AlgHom.comp_apply]; rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero, map_zero]
      rw [hf2] at hf; rw [smul_eq_mul, ← pow_two]; exact Ideal.Quotient.eq_zero_iff_mem.mp hf
    have _ : IsNoetherianRing S := IsNoetherianRing.of_finite k₀ S
    have hm_bot : m = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m (IsNoetherian.noetherian m) hm_le (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    exact ((AlgEquiv.ofBijective (Ideal.Quotient.mkₐ k₀ m) ⟨fun _ _ hab => by
      rw [← sub_eq_zero, ← Ideal.mem_bot, ← hm_bot]; exact Ideal.Quotient.eq.mp hab, Ideal.Quotient.mk_surjective⟩).trans e_res.symm).toLinearEquiv.finrank_eq.trans (Module.finrank_self k₀)
  · intro h1; have hinj := RingHom.injective (algebraMap k₀ S)
    have hsurj : Function.Surjective (Algebra.ofId k₀ S) := by
      change Function.Surjective (Algebra.ofId k₀ S).toLinearMap
      rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq; rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, h1]
    exact Algebra.FormallyUnramified.of_equiv (AlgEquiv.ofBijective (Algebra.ofId k₀ S) ⟨hinj, hsurj⟩)

/-- A `CurveCover` is étale at `y` iff `π.toHom` is unramified at all fibre points above `y`. -/
lemma isEtaleAtGeomPoint_iff_unramifiedAt {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) {y : GeomPoint D.toScheme} (hclosed : IsAlgClosed y.field) :
    π.isEtaleAtGeomPoint y ↔ ∀ r : π.fibrePts y, UnramifiedAt π.toHom ((pullback.fst π.toHom y.toHom).base r) := by
  have _ : IsAlgClosed y.field := hclosed; let _ : Finite (π.fibrePts y) := π.finite_fibrePts y
  have heq_r (r : π.fibrePts y) : UnramifiedAt π.toHom ((pullback.fst π.toHom y.toHom).base r) ↔ π.ramificationIdx y r = 1 := by
    let r' : (geomFibre π.toHom y : Scheme) := r
    have hpb := IsPullback.of_hasPullback π.toHom y.toHom
    let p : (geomFibre π.toHom y : Scheme) ⟶ Spec (.of y.field) := pullback.snd π.toHom y.toHom; have _ : IsFinite π.toHom := π.finite
    let S_r := (geomFibre π.toHom y).presheaf.stalk r'; let R_0 := (Spec (.of y.field)).presheaf.stalk (p.base r')
    let _ : Algebra Γ(Spec (.of y.field), ⊤) R_0 := ((Spec (.of y.field)).presheaf.germ ⊤ (p.base r') (Set.mem_univ _)).hom.toAlgebra
    let φ₀ : y.field →+* R_0 := ((Scheme.ΓSpecIso (.of y.field)).inv ≫ (Spec (.of y.field)).presheaf.germ ⊤ (p.base r') (Set.mem_univ _)).hom
    have hbij₀ : Function.Bijective φ₀ := by
      let haff := isAffineOpen_top (Spec (.of y.field))
      have _ : IsLocalization.AtPrime R_0 (haff.primeIdealOf ⟨p.base r', Set.mem_univ _⟩).asIdeal := haff.isLocalization_stalk ⟨p.base r', Set.mem_univ _⟩
      let eγ := (Scheme.ΓSpecIso (.of y.field)).commRingCatIsoToRingEquiv
      have hp_bot : (haff.primeIdealOf ⟨p.base r', Set.mem_univ _⟩).asIdeal = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro x hx; by_contra hx0
        have hx_ne : eγ x ≠ 0 := fun h => hx0 (eγ.injective (by simpa using h))
        exact (haff.primeIdealOf ⟨p.base r', Set.mem_univ _⟩).isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_exists_inv.mpr ⟨eγ.symm (eγ x)⁻¹, eγ.injective (by rw [map_mul, eγ.apply_symm_apply, mul_inv_cancel₀ hx_ne, map_one])⟩))
      refine ⟨RingHom.injective φ₀, fun z => ?_⟩
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective (haff.primeIdealOf ⟨p.base r', Set.mem_univ _⟩).asIdeal.primeCompl z
      let s_k : y.field := (Scheme.ΓSpecIso (.of y.field)).hom s.1
      have hs0 : s_k ≠ 0 := fun h0 => by
        have hs0' : s.1 = 0 := eγ.injective (show eγ s.1 = eγ 0 from h0.trans eγ.map_zero.symm)
        have hmem : s.1 ∈ (⊥ : Ideal Γ(Spec (.of y.field), ⊤)) := Ideal.mem_bot.mpr hs0'
        rw [← hp_bot] at hmem; exact s.2 hmem
      refine ⟨(Scheme.ΓSpecIso (.of y.field)).hom a * s_k⁻¹, ?_⟩
      dsimp only at hs; rw [← hs]; symm; rw [IsLocalization.mk'_eq_iff_eq_mul]
      change ((Spec (.of y.field)).presheaf.germ ⊤ (p.base r') (Set.mem_univ _)).hom a =
        φ₀ ((Scheme.ΓSpecIso (.of y.field)).hom a * s_k⁻¹) * ((Spec (.of y.field)).presheaf.germ ⊤ (p.base r') (Set.mem_univ _)).hom s.1
      have hgk : ∀ w : Γ(Spec (.of y.field), ⊤),
          φ₀ ((Scheme.ΓSpecIso (.of y.field)).hom w) = ((Spec (.of y.field)).presheaf.germ ⊤ (p.base r') (Set.mem_univ _)).hom w := fun w => by
        change ((Scheme.ΓSpecIso (.of y.field)).hom ≫ (Scheme.ΓSpecIso (.of y.field)).inv ≫
          (Spec (.of y.field)).presheaf.germ ⊤ (p.base r') (Set.mem_univ _)).hom w = _
        rw [Iso.hom_inv_id_assoc]
      rw [map_mul, mul_assoc, ← hgk s.1, ← map_mul, inv_mul_cancel₀ hs0, map_one, mul_one, hgk a]
    let e₀ := RingEquiv.ofBijective φ₀ hbij₀; let _ := geomFibreStalkAlgebra π.toHom y r'
    have hcomp_alg : (p.stalkMap r').hom.comp e₀.toRingHom = algebraMap y.field S_r := by
      ext c; change (p.stalkMap r').hom (((Spec (.of y.field)).presheaf.germ ⊤ (p.base r') (Set.mem_univ _)).hom ((Scheme.ΓSpecIso (.of y.field)).inv c)) = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.germ_stalkMap p ⊤ r' (Set.mem_univ _)]; rfl
    have hfu_iff : (p.stalkMap r').hom.FormallyUnramified ↔ Algebra.FormallyUnramified y.field S_r := by
      refine ⟨fun hp => ?_, fun ha => ?_⟩
      · have h1 := RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.of_surjective (f := e₀.toRingHom) e₀.surjective) hp
        rw [hcomp_alg, RingHom.formallyUnramified_algebraMap] at h1; exact h1
      · have h1 : ((p.stalkMap r').hom.comp e₀.toRingHom).FormallyUnramified := by rw [hcomp_alg, RingHom.formallyUnramified_algebraMap]; exact ha
        have h2 := RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.of_surjective (f := e₀.symm.toRingHom) e₀.symm.surjective) h1
        have hEq : ((p.stalkMap r').hom.comp e₀.toRingHom).comp e₀.symm.toRingHom = (p.stalkMap r').hom := by
          ext x; exact congrArg (p.stalkMap r').hom (e₀.apply_symm_apply x)
        rw [hEq] at h2; exact h2
    have hfin_r : Module.Finite y.field S_r := Module.finite_of_finrank_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (π.one_le_ramificationIdx y r'))
    exact (AlgebraicGeometry.unramifiedAt_isPullback_iff hpb r').symm.trans ((AlgebraicGeometry.unramifiedAt_iff_formallyUnramified_stalkMap p r').trans
      (hfu_iff.trans (formallyUnramified_iff_finrank_eq_one_of_local_isAlgClosed hfin_r)))
  exact ⟨fun het r => (heq_r r).mpr (het r), fun hur r => (heq_r r).mp (hur r)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A `K`-point `t` lies in `unramifiedAtInfinityOpen strT covT` iff `coverToProjectiveLine covT t` is étale at `∞`. -/
lemma unramifiedAtInfinityOpen_iff_isEtaleAtInfinity {K : Type u} [Field K]
    {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) {qT : RelativeSmoothCurve T}
    (covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT))
    (t : SimplyBranched.Padic.KPointOver strT) :
    t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ unramifiedAtInfinityOpen strT covT ↔
      (coverToProjectiveLine covT t).isEtaleAtGeomPoint (infinityGeomPoint K) := by
  let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT
  let π₀ := covT.fibre t.1; let π_t := coverToProjectiveLine covT t; let eD := baseChangeFibreIso (projectiveLine K) t
  let p_Dt : (D_T.fibre t.1).toScheme ⟶ D_T.toScheme := pullback.snd t.1 D_T.str; let p_qt : (qT.fibre t.1).toScheme ⟶ qT.toScheme := pullback.snd t.1 qT.str
  have _ : IsFinite covT.toHom := covT.finite; have _ : IsFinite π_t.toHom := π_t.finite
  have hpb_t : IsPullback p_qt π₀.toHom covT.toHom p_Dt := RelativeCurveCover.isPullback_baseChangeRelCover t.1 covT
  have hpb_iso : IsPullback (𝟙 (qT.fibre t.1).toScheme) π₀.toHom π_t.toHom eD.hom := IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩
  have hinf_snd : infinitySection K strT ≫ pullback.snd strT (projectiveLine K).toRelativeSmoothCurve.str =
      strT ≫ (infinityPoint K).1 := pullback.lift_snd _ _ _
  have hinf_pt : ((infinityPoint K).1 ≫ eD.inv ≫ p_Dt) = t.1 ≫ infinitySection K strT := by
    apply pullback.hom_ext
    · change ((infinityPoint K).1 ≫ eD.inv ≫ p_Dt) ≫ D_T.str = (t.1 ≫ infinitySection K strT) ≫ D_T.str
      rw [Category.assoc, Category.assoc, Category.assoc, show p_Dt ≫ D_T.str = (D_T.fibre t.1).str ≫ t.1 from pullback.condition.symm,
        ← Category.assoc eD.inv, baseChangeFibreIso_inv_over]
      dsimp only [infinitySection]; erw [pullback.lift_fst]; rw [Category.comp_id, ← Category.assoc (infinityPoint K).1, (infinityPoint K).2, Category.id_comp]
    · change ((infinityPoint K).1 ≫ eD.inv ≫ p_Dt) ≫ pullback.snd strT (projectiveLine K).toRelativeSmoothCurve.str =
        (t.1 ≫ infinitySection K strT) ≫ pullback.snd strT (projectiveLine K).toRelativeSmoothCurve.str
      rw [Category.assoc t.1, hinf_snd, ← Category.assoc t.1 strT, t.2, Category.id_comp]
      change (infinityPoint K).1 ≫ eD.inv ≫ eD.hom = _; simp
  rw [mem_unramifiedAtInfinityOpen_iff_forall, isEtaleAtGeomPoint_iff_unramifiedAt π_t inferInstance]
  constructor
  · intro h r
    let a0 := (pullback.fst π_t.toHom (infinityGeomPoint K).toHom).base r
    have ha0 : (π₀.toHom ≫ eD.hom).base a0 =
        (infinityGeomPoint K).toHom.base (SimplyBranched.Padic.specFieldPoint (infinityGeomPoint K).field) := by
      have hc := congrArg (fun f : (Limits.pullback π_t.toHom (infinityGeomPoint K).toHom : Scheme) ⟶ (projectiveLine K).toScheme => f.base r)
        (pullback.condition (f := π_t.toHom) (g := (infinityGeomPoint K).toHom))
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        Subsingleton.elim ((pullback.snd π_t.toHom (infinityGeomPoint K).toHom).base r)
          (SimplyBranched.Padic.specFieldPoint (infinityGeomPoint K).field)] at hc
      exact hc
    have ha_eq : π₀.toHom.base a0 = eD.inv.base ((infinityPoint K).1.base (SimplyBranched.Padic.specFieldPoint K)) := by
      have h1 := congrArg eD.inv.base ha0; rw [← Scheme.Hom.comp_apply, Category.assoc, eD.hom_inv_id, Category.comp_id] at h1
      have hpt : (infinityGeomPoint K).toHom.base (SimplyBranched.Padic.specFieldPoint (infinityGeomPoint K).field) =
          (infinityPoint K).1.base (SimplyBranched.Padic.specFieldPoint K) := by
        change (infinityPoint K).1.base ((Spec.map _).base _) = _; congr 1; exact Subsingleton.elim _ _
      rw [h1, hpt]
    have hcov : covT.toHom.base (p_qt.base a0) = (infinitySection K strT).base (t.1 (SimplyBranched.Padic.specFieldPoint K)) := by
      have hc := congrArg (fun f : (qT.fibre t.1).toScheme ⟶ D_T.toScheme => f.base a0) hpb_t.w
      change covT.toHom.base (p_qt.base a0) = p_Dt.base (π₀.toHom.base a0) at hc
      rw [hc, ha_eq, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hinf_pt, Scheme.Hom.comp_apply]
    exact (AlgebraicGeometry.unramifiedAt_isPullback_iff hpb_iso a0).mp ((AlgebraicGeometry.unramifiedAt_isPullback_iff hpb_t a0).mpr (h (p_qt.base a0) hcov))
  · intro h x hx
    have hqx : qT.str.base x = t.1.base (SimplyBranched.Padic.specFieldPoint K) := by
      rw [show qT.str.base x = D_T.str.base (covT.toHom.base x) by rw [← Scheme.Hom.comp_apply, covT.over], hx, ← Scheme.Hom.comp_apply]
      dsimp only [infinitySection]; erw [pullback.lift_fst]; rfl
    obtain ⟨a0, -, ha0_snd⟩ := Scheme.Pullback.exists_preimage_pullback (SimplyBranched.Padic.specFieldPoint K) x hqx.symm
    have ha0_pt : π_t.toHom.base a0 =
        (infinityGeomPoint K).toHom.base (SimplyBranched.Padic.specFieldPoint (infinityGeomPoint K).field) := by
      change (pullback.snd strT (projectiveLine K).toRelativeSmoothCurve.str).base (p_Dt.base (π₀.toHom.base a0)) = _
      have hc := congrArg (fun f : (qT.fibre t.1).toScheme ⟶ D_T.toScheme => f.base a0) hpb_t.w
      change covT.toHom.base (p_qt.base a0) = p_Dt.base (π₀.toHom.base a0) at hc
      rw [← hc, show p_qt.base a0 = x from ha0_snd, hx]
      have hcomp : (t.1 ≫ infinitySection K strT) ≫ pullback.snd strT (projectiveLine K).toRelativeSmoothCurve.str = (infinityPoint K).1 := by
        rw [Category.assoc, hinf_snd, ← Category.assoc, t.2, Category.id_comp]
      have hval := congrArg (fun f : Spec (.of K) ⟶ (projectiveLine K).toScheme => f.base (SimplyBranched.Padic.specFieldPoint K)) hcomp
      change (pullback.snd strT (projectiveLine K).toRelativeSmoothCurve.str).base ((infinitySection K strT).base (t.1.base (SimplyBranched.Padic.specFieldPoint K))) = _ at hval
      exact hval.trans (by dsimp only [infinityGeomPoint]; rw [Scheme.Hom.comp_apply]; congr 1; exact Subsingleton.elim _ _)
    obtain ⟨r, hr_fst, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback a0 (SimplyBranched.Padic.specFieldPoint (infinityGeomPoint K).field) ha0_pt
    exact ha0_snd ▸ (AlgebraicGeometry.unramifiedAt_isPullback_iff hpb_t a0).mp ((AlgebraicGeometry.unramifiedAt_isPullback_iff hpb_iso a0).mpr (hr_fst ▸ h r))

end CoverTransportAndInfinity

section WildWeightInvariance

private def fieldOfKBarPoint_smulEquiv {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {D : SmoothCurve K} (σ : NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (x : KBarPoint D) :
    fieldOfKBarPoint x ≃ₐ[K] fieldOfKBarPoint (σ • x) where
  toFun y := ⟨σ y.1, fun τ => by
    have hc : σ⁻¹ * τ.1 * σ ∈ MulAction.stabilizer (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp τ.2, ← mul_smul, inv_mul_cancel, one_smul]
    change τ.1 (σ y.1) = σ y.1; calc τ.1 (σ y.1) = σ ((σ⁻¹ * τ.1 * σ) y.1) := by simp [AlgEquiv.mul_apply]
      _ = σ y.1 := congrArg σ (y.2 ⟨_, hc⟩)⟩
  invFun y := ⟨σ⁻¹ y.1, fun τ => by
    have hc : σ * τ.1 * σ⁻¹ ∈ MulAction.stabilizer (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (σ • x) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← mul_smul σ⁻¹ σ x, inv_mul_cancel, one_smul, MulAction.mem_stabilizer_iff.mp τ.2]
    change τ.1 (σ⁻¹ y.1) = σ⁻¹ y.1; calc τ.1 (σ⁻¹ y.1) = σ⁻¹ ((σ * τ.1 * σ⁻¹) y.1) := by simp [AlgEquiv.mul_apply]
      _ = σ⁻¹ y.1 := by
        have hy := y.2 ⟨σ * τ.1 * σ⁻¹, hc⟩; change (σ * τ.1 * σ⁻¹) y.1 = y.1 at hy; exact congrArg (fun z => σ⁻¹ z) hy⟩
  left_inv y := Subtype.ext (σ.symm_apply_apply y.1)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_add' _ _ := Subtype.ext (map_add σ _ _)
  commutes' c := Subtype.ext (σ.commutes c)

private lemma fibre_ramificationIdx_smul {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {C D : SmoothCurve K} (π : CurveCover K C D) (σ : NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (x : KBarPoint D) :
    let _ : Fintype (π.fibrePts (geomPointOfKBarPoint (σ • x))) := Fintype.ofFinite _
    let _ : Fintype (π.fibrePts (geomPointOfKBarPoint x)) := Fintype.ofFinite _
    ∃ e : π.fibrePts (geomPointOfKBarPoint (σ • x)) ≃ π.fibrePts (geomPointOfKBarPoint x),
      ∀ r, π.ramificationIdx (geomPointOfKBarPoint x) (e r) = π.ramificationIdx (geomPointOfKBarPoint (σ • x)) r := by
  intro _ _; let eSpec := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  let y₁ : GeomPoint D.toScheme := ⟨NormedAlgCl K, (σ • x).1⟩
  let y₂ : GeomPoint D.toScheme := ⟨NormedAlgCl K, x.1⟩
  let F₁ := geomFibre π.toHom y₁; let F₂ := geomFibre π.toHom y₂
  let p₁ : F₁ ⟶ Spec (.of (NormedAlgCl K)) := pullback.snd π.toHom y₁.toHom
  let p₂ : F₂ ⟶ Spec (.of (NormedAlgCl K)) := pullback.snd π.toHom y₂.toHom
  let eF : F₁ ≅ F₂ := pullbackMapIso' (Iso.refl _) eSpec (Iso.refl _) (by simp) (by dsimp [y₁, y₂]; rw [Category.comp_id]; rfl)
  have heF : eF.hom ≫ p₂ = p₁ ≫ eSpec.hom := pullback.lift_snd _ _ _
  refine ⟨eF.hom.homeomorph.toEquiv, fun r => ?_⟩
  let r' : (F₁ : Scheme) := r
  let _ : Algebra (NormedAlgCl K) (F₁.presheaf.stalk r') := geomFibreStalkAlgebra π.toHom y₁ r'
  let _ : Algebra (NormedAlgCl K) (F₂.presheaf.stalk (eF.hom.base r')) := geomFibreStalkAlgebra π.toHom y₂ (eF.hom.base r')
  let j : F₂.presheaf.stalk (eF.hom.base r') ≃+* F₁.presheaf.stalk r' := (asIso (eF.hom.stalkMap r')).commRingCatIsoToRingEquiv
  have hj_comm : (algebraMap (NormedAlgCl K) (F₁.presheaf.stalk r')).comp σ.toRingHom =
      j.toRingHom.comp (algebraMap (NormedAlgCl K) (F₂.presheaf.stalk (eF.hom.base r'))) := by
    ext c
    have hmor : CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫ (Scheme.ΓSpecIso (.of (NormedAlgCl K))).inv ≫
          p₁.appTop ≫ F₁.presheaf.germ ⊤ r' (Set.mem_univ _) =
        (Scheme.ΓSpecIso (.of (NormedAlgCl K))).inv ≫ p₂.appTop ≫
          F₂.presheaf.germ ⊤ (eF.hom.base r') (Set.mem_univ _) ≫ eF.hom.stalkMap r' := by
      have happ : p₂.appTop ≫ eF.hom.appTop = eSpec.hom.appTop ≫ p₁.appTop := by rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, heF]
      have hnat : (Scheme.ΓSpecIso (.of (NormedAlgCl K))).inv ≫ eSpec.hom.appTop = CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫ (Scheme.ΓSpecIso (.of (NormedAlgCl K))).inv :=
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ.toRingEquiv.toRingHom)).symm
      have hgerm : F₂.presheaf.germ ⊤ (eF.hom.base r') (Set.mem_univ _) ≫ eF.hom.stalkMap r' = eF.hom.appTop ≫ F₁.presheaf.germ ⊤ r' (Set.mem_univ _) :=
        Scheme.Hom.germ_stalkMap eF.hom ⊤ r' (Set.mem_univ _)
      rw [hgerm, ← Category.assoc _ p₂.appTop, ← Category.assoc _ eF.hom.appTop,
        Category.assoc (Scheme.ΓSpecIso _).inv, happ, ← Category.assoc (Scheme.ΓSpecIso _).inv eSpec.hom.appTop, hnat, Category.assoc, Category.assoc]
    exact congrArg (fun φ : CommRingCat.of (NormedAlgCl K) ⟶ F₁.presheaf.stalk r' => φ.hom c) hmor
  change Module.finrank (NormedAlgCl K) (F₂.presheaf.stalk (eF.hom.base r')) = Module.finrank (NormedAlgCl K) (F₁.presheaf.stalk r')
  exact Algebra.finrank_eq_of_equiv_equiv σ.toRingEquiv j hj_comm

/-- Orbit-independence of each term in `WildConductor.w_K`. -/
lemma w_K_term_eq_of_smul (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C D : SmoothCurve K} (π : CurveCover K C D) (σ : NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (x : KBarPoint D) :
    (if hfin : FiniteDimensional K (fieldOfKBarPoint (σ • x)) then
      let _ : Fintype (π.fibrePts (geomPointOfKBarPoint (σ • x))) := Fintype.ofFinite _
      ∑ r : π.fibrePts (geomPointOfKBarPoint (σ • x)), ((π.ramificationIdx (geomPointOfKBarPoint (σ • x)) r : ℤ) - 1) *
        @localWildTerm p _ K (fieldOfKBarPoint (σ • x)) _ _ _ _ _ _ _ hfin
    else 0) =
    (if hfin : FiniteDimensional K (fieldOfKBarPoint x) then
      let _ : Fintype (π.fibrePts (geomPointOfKBarPoint x)) := Fintype.ofFinite _
      ∑ r : π.fibrePts (geomPointOfKBarPoint x), ((π.ramificationIdx (geomPointOfKBarPoint x) r : ℤ) - 1) *
        @localWildTerm p _ K (fieldOfKBarPoint x) _ _ _ _ _ _ _ hfin
    else 0) := by
  let e_field := fieldOfKBarPoint_smulEquiv σ x
  have hfin_iff : FiniteDimensional K (fieldOfKBarPoint (σ • x)) ↔ FiniteDimensional K (fieldOfKBarPoint x) :=
    ⟨fun _ => Module.Finite.equiv e_field.symm.toLinearEquiv, fun _ => Module.Finite.equiv e_field.toLinearEquiv⟩
  by_cases hfin : FiniteDimensional K (fieldOfKBarPoint x)
  · have hfin' : FiniteDimensional K (fieldOfKBarPoint (σ • x)) := hfin_iff.mpr hfin
    rw [dite_eq_left hfin', dite_eq_left hfin, localWildTerm_congr p K e_field.symm]
    obtain ⟨e, he⟩ := fibre_ramificationIdx_smul π σ x; exact Finset.sum_equiv e (by simp) fun r _ => by rw [he r]
  · rw [dite_eq_right (mt hfin_iff.mp hfin), dite_eq_right hfin]

/-- Invariance of `WildConductor.w_K` under curve-cover isomorphisms `(eC, eD)`. -/
lemma w_K_eq_of_iso (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C₁ D₁ C₂ D₂ : SmoothCurve K} (π₁ : CurveCover K C₁ D₁) (π₂ : CurveCover K C₂ D₂)
    (eC : C₁.toScheme ≅ C₂.toScheme) (eD : D₁.toScheme ≅ D₂.toScheme)
    (heD : eD.hom ≫ D₂.str = D₁.str) (hcomm : π₁.toHom ≫ eD.hom = eC.hom ≫ π₂.toHom) : w_K p π₁ = w_K p π₂ := by
  let e_pt : KBarPoint D₁ ≃ KBarPoint D₂ :=
    { toFun := fun x => ⟨x.1 ≫ eD.hom, by rw [Category.assoc, heD, x.2]⟩
      invFun := fun y => ⟨y.1 ≫ eD.inv, by rw [Category.assoc, (Iso.inv_comp_eq eD).mpr heD.symm, y.2]⟩
      left_inv := fun _ => Subtype.ext (by simp)
      right_inv := fun _ => Subtype.ext (by simp) }
  have hsmul : ∀ (σ : NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (x : KBarPoint D₁), e_pt (σ • x) = σ • e_pt x := fun _ _ => Subtype.ext (Category.assoc _ _ _)
  let e_quot : Quotient (MulAction.orbitRel (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (KBarPoint D₁)) ≃
      Quotient (MulAction.orbitRel (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (KBarPoint D₂)) :=
    { toFun := Quotient.map' e_pt fun _ _ ⟨σ, h⟩ => ⟨σ, by dsimp only at h ⊢; rw [← hsmul, h]⟩
      invFun := Quotient.map' e_pt.symm fun _ _ ⟨σ, h⟩ => ⟨σ, by
        dsimp only at h ⊢; exact e_pt.injective (by rw [hsmul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h])⟩
      left_inv := fun q => Quotient.inductionOn' q fun x => congrArg Quotient.mk'' (e_pt.symm_apply_apply x)
      right_inv := fun q => Quotient.inductionOn' q fun y => congrArg Quotient.mk'' (e_pt.apply_symm_apply y) }
  dsimp only [w_K]; rw [← finsum_comp_equiv e_quot]; refine finsum_congr fun b => ?_
  let x₁ := Quotient.out b; let x₂ := Quotient.out (e_quot b)
  obtain ⟨σ, hσ⟩ := Quotient.exact ((Quotient.out_eq (e_quot b)).trans (congrArg e_quot (Quotient.out_eq b)).symm : (⟦x₂⟧ : _root_.Quotient _) = ⟦e_pt x₁⟧)
  dsimp only at hσ
  have h_out := w_K_term_eq_of_smul p π₂ σ (e_pt x₁); change _ = _ at h_out; rw [hσ] at h_out; rw [h_out]
  have hfield_eq : fieldOfKBarPoint (e_pt x₁) = fieldOfKBarPoint x₁ := by
    dsimp only [fieldOfKBarPoint]; congr 1; ext τ; simp only [MulAction.mem_stabilizer_iff, ← hsmul]; exact e_pt.injective.eq_iff
  obtain ⟨eF, heF⟩ := geomFibreIsoOfIso π₁ π₂ eC eD hcomm (geomPointOfKBarPoint x₁)
  let _ : Fintype (π₁.fibrePts (geomPointOfKBarPoint x₁)) := Fintype.ofFinite _
  let _ : Fintype (π₂.fibrePts (geomPointOfKBarPoint (e_pt x₁))) := Fintype.ofFinite _
  have hprops := (CurveCover.fibre_properties_of_isoOver π₁ π₂ x₁.1 (x₁.1 ≫ eD.hom) eF heF).1
  by_cases hfin : FiniteDimensional K (fieldOfKBarPoint x₁)
  · have hfin' : FiniteDimensional K (fieldOfKBarPoint (e_pt x₁)) := hfield_eq ▸ hfin
    rw [dite_eq_left hfin, dite_eq_left hfin']
    have hlwt : @localWildTerm p _ K (fieldOfKBarPoint (e_pt x₁)) _ _ _ _ _ _ _ hfin' =
        @localWildTerm p _ K (fieldOfKBarPoint x₁) _ _ _ _ _ _ _ hfin := localWildTerm_congr p K (IntermediateField.equivOfEq hfield_eq)
    rw [hlwt]; refine Finset.sum_equiv eF.hom.homeomorph.toEquiv (by simp) fun r _ => ?_
    exact congrArg (fun n : ℕ => ((n : ℤ) - 1) * (@localWildTerm p _ K (fieldOfKBarPoint x₁) _ _ _ _ _ _ _ hfin : ℤ)) (hprops r).symm
  · have hfin' : ¬ FiniteDimensional K (fieldOfKBarPoint (e_pt x₁)) := hfield_eq ▸ hfin
    rw [dite_eq_right hfin, dite_eq_right hfin']

/-- Every degree-1 cover has `WildConductor.w_K p π = 0`. -/
lemma w_K_deg_one (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {C D : SmoothCurve K} (π : CurveCover K C D) (hdeg : π.deg = 1) : w_K p π = 0 := by
  dsimp only [w_K]; apply finsum_eq_zero_of_forall_eq_zero; intro b; split_ifs with hfin
  · refine Finset.sum_eq_zero fun r _ => ?_; let _ : Fintype (π.fibrePts (geomPointOfKBarPoint (Quotient.out b))) := Fintype.ofFinite _
    have hsum := π.sum_ramificationIdx_eq_deg (geomPointOfKBarPoint (Quotient.out b)); rw [hdeg] at hsum
    have h1 := π.one_le_ramificationIdx (geomPointOfKBarPoint (Quotient.out b)) r
    have hle := Finset.single_le_sum (fun x _ => Nat.zero_le (π.ramificationIdx _ x)) (Finset.mem_univ r)
    rw [show π.ramificationIdx (geomPointOfKBarPoint (Quotient.out b)) r = 1 by omega]; simp
  · rfl

/-- If `π` is simply branched, `π_H` has degree 2, and both share the same branch locus, `w_K p π = w_K p π_H`. -/
lemma w_K_eq_of_same_branch_locus (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {C H D : SmoothCurve K} (π : CurveCover K C D)
    (π_H : CurveCover K H D) (hsb : π.IsSimplyBranched) (hdegH : π_H.deg = 2)
    (hsame : ∀ y : GeomPoint D.toScheme, π.isEtaleAtGeomPoint y ↔ π_H.isEtaleAtGeomPoint y) : w_K p π = w_K p π_H := by
  dsimp only [w_K]; congr 1; funext b; split_ifs with hfin
  · let y := geomPointOfKBarPoint (Quotient.out b); let _ : Fintype (π.fibrePts y) := Fintype.ofFinite _; let _ : Fintype (π_H.fibrePts y) := Fintype.ofFinite _
    rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 1
    by_cases het : π.isEtaleAtGeomPoint y
    · rw [Finset.sum_eq_zero (fun r _ => by rw [het r]; simp), Finset.sum_eq_zero (fun r _ => by rw [(hsame y).mp het r]; simp)]
    · have hetH : ¬ π_H.isEtaleAtGeomPoint y := fun h => het ((hsame y).mpr h)
      obtain ⟨⟨r₀, hr₀, hr₀_u⟩, hother⟩ := (hsb.fibre_dichotomy y).resolve_left het
      have hsum1 : ∑ r : π.fibrePts y, ((π.ramificationIdx y r : ℤ) - 1) = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hr₀, Finset.sum_eq_zero (fun r hr => by
          rcases hother r with h1 | h2; · rw [h1]; simp
          · exact absurd (hr₀_u r h2) (Finset.mem_erase.mp hr).1)]; norm_num
      have hsum2 : ∑ r : π_H.fibrePts y, ((π_H.ramificationIdx y r : ℤ) - 1) = 1 := by
        obtain ⟨r₁, hr₁⟩ : ∃ r₁ : π_H.fibrePts y, π_H.ramificationIdx y r₁ ≠ 1 := by by_contra hall; push Not at hall; exact hetH hall
        have := Nat.lt_of_le_of_ne (π_H.one_le_ramificationIdx y r₁) hr₁.symm
        have hsumH := π_H.sum_ramificationIdx_eq_deg y; rw [hdegH, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₁)] at hsumH
        have herase : Finset.univ.erase r₁ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro r hr; have := π_H.one_le_ramificationIdx y r
          have := Finset.single_le_sum (fun x _ => Nat.zero_le (π_H.ramificationIdx y x)) hr; omega
        rw [herase, Finset.sum_empty, add_zero] at hsumH; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁), herase, Finset.sum_empty, add_zero, hsumH]; norm_num
      rw [hsum1, hsum2]
  · rfl

end WildWeightInvariance

section BranchPolyWKEquality

/-- The canonical `K̄`-point at `∞` of `ℙ¹_K`. -/
def infinityKBarPoint (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] : KBarPoint (projectiveLine K) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap K (NormedAlgCl K))) ≫ (infinityPoint K).1, by rw [Category.assoc, (infinityPoint K).2, Category.comp_id]⟩

/-- The `K̄`-point of `𝔸¹(K̄) ⊆ ℙ¹(K̄)` with affine coordinate `α : NormedAlgCl K`. -/
def kBarPointOfAffineCoord (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] (α : NormedAlgCl K) : KBarPoint (projectiveLine K) :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) α).toRingHom) ≫ (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι, by
    have h_over : (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι ≫ (projectiveLine K).str = Spec.map (CommRingCat.ofHom (algebraMap K K[X])) :=
      (Iso.inv_comp_eq (A1SpecIso K)).mpr (A1SpecIso_hom_over K).symm
    dsimp only [projectiveLine] at h_over ⊢
    rw [Category.assoc, Category.assoc, h_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext c; exact (Polynomial.aeval (R := K) α).commutes c⟩

lemma kBarPointOfAffineCoord_smul {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (σ : NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (α : NormedAlgCl K) : σ • kBarPointOfAffineCoord K α = kBarPointOfAffineCoord K (σ α) := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) α).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) (σ α)).toRingHom) ≫ _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
  exact congrArg CommRingCat.ofHom (RingHom.ext fun p => by
    change (σ.toAlgHom.comp (Polynomial.aeval (R := K) α)) p = Polynomial.aeval (R := K) (σ α) p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n c => simp [map_mul])

lemma kBarPointOfAffineCoord_inj {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    Function.Injective (kBarPointOfAffineCoord K) := fun α β h => by
  have h1 := congrArg Subtype.val h; dsimp only [kBarPointOfAffineCoord, projectiveLine] at h1; rw [← Category.assoc, ← Category.assoc] at h1
  have h2 := (cancel_mono (A1Open (Spec (.of K))).ι).mp h1
  have h3 := congrArg (fun f : Spec (.of (NormedAlgCl K)) ⟶ (A1Open (Spec (.of K))).toScheme =>
    ((Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom).hom ((f ≫ (A1SpecIso K).hom).appTop ((Scheme.ΓSpecIso (.of K[X])).inv Polynomial.X))) h2
  have hev : ∀ γ : NormedAlgCl K, ((Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom).hom
      (((Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) γ).toRingHom) ≫ (A1SpecIso K).inv) ≫ (A1SpecIso K).hom).appTop
        ((Scheme.ΓSpecIso (.of K[X])).inv Polynomial.X)) = γ := fun γ => by
    have hm : (Scheme.ΓSpecIso (.of K[X])).inv ≫ (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) γ).toRingHom)).appTop ≫
        (Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom = CommRingCat.ofHom (Polynomial.aeval (R := K) γ).toRingHom := by
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (congrArg (fun φ : CommRingCat.of K[X] ⟶ CommRingCat.of (NormedAlgCl K) => φ.hom Polynomial.X) hm).trans (Polynomial.aeval_X γ)
  rw [hev α, hev β] at h3; exact h3

lemma kBarPoint_dichotomy {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] (x : KBarPoint (projectiveLine K)) :
    x = infinityKBarPoint K ∨ ∃ α : NormedAlgCl K, x = kBarPointOfAffineCoord K α := by
  by_cases hx : x.1.base (SimplyBranched.Padic.specFieldPoint (NormedAlgCl K)) ∈ A1Open (Spec (.of K))
  · right
    let g := IsOpenImmersion.lift (A1Open (Spec (.of K))).ι x.1 (by
      rintro _ ⟨z, rfl⟩; exact ⟨⟨x.1.base z, by rw [Subsingleton.elim z (SimplyBranched.Padic.specFieldPoint (NormedAlgCl K))]; exact hx⟩, rfl⟩)
    have hg : g ≫ (A1Open (Spec (.of K))).ι = x.1 := IsOpenImmersion.lift_fac _ _ _
    let Φ : CommRingCat.of K[X] ⟶ CommRingCat.of (NormedAlgCl K) :=
      (Scheme.ΓSpecIso (.of K[X])).inv ≫ (g ≫ (A1SpecIso K).hom).appTop ≫ (Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom
    let φ : K[X] →+* NormedAlgCl K := Φ.hom
    have hg_spec : g ≫ (A1SpecIso K).hom = Spec.map (CommRingCat.ofHom φ) := by
      apply AlgebraicGeometry.ext_of_isAffine
      rw [← cancel_mono (Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom, Scheme.ΓSpecIso_naturality]
      change _ = (Scheme.ΓSpecIso (.of K[X])).hom ≫ Φ; simp only [Φ, Iso.hom_inv_id_assoc]
    have hstr : Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) =
        Spec.map (CommRingCat.ofHom (algebraMap K (NormedAlgCl K))) := by
      have hA1 := A1SpecIso_hom_over K
      dsimp only [projectiveLine] at hA1 ⊢
      rw [← hg_spec, Category.assoc, hA1, ← Category.assoc, hg]
      exact x.2
    have hcomm : ∀ c : K, φ (algebraMap K K[X] c) = algebraMap K (NormedAlgCl K) c := fun c => by
      have h1 := congrArg (fun f : Spec (.of (NormedAlgCl K)) ⟶ Spec (.of K) =>
        ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso (.of (NormedAlgCl K))).hom).hom c) hstr
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h1
      simpa only [← Category.assoc _ (Spec.map _).appTop, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc _ (Scheme.ΓSpecIso _).inv, Iso.inv_hom_id, Category.comp_id,
        CommRingCat.hom_ofHom, RingHom.comp_apply] using h1
    let φ_alg : K[X] →ₐ[K] NormedAlgCl K := { toRingHom := φ, commutes' := hcomm }
    have hφ_eq : φ = (Polynomial.aeval (R := K) (φ Polynomial.X)).toRingHom :=
      congrArg AlgHom.toRingHom (Polynomial.algHom_ext
        (show φ_alg Polynomial.X = Polynomial.aeval (φ Polynomial.X) Polynomial.X from (Polynomial.aeval_X (φ Polynomial.X)).symm))
    refine ⟨φ Polynomial.X, Subtype.ext ?_⟩
    rw [← hg, ← Iso.hom_inv_id_assoc (A1SpecIso K) (A1Open (Spec (.of K))).ι, ← Category.assoc g (A1SpecIso K).hom, hg_spec]
    conv_lhs => rw [hφ_eq]
    rfl
  · left; exact Subtype.ext ((notMem_A1Open_iff_eq_infinity x.1 x.2).mp hx)

private lemma isGalois_normedAlgCl (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] :
    IsGalois K (NormedAlgCl K) := by
  have _ : Algebra.IsAlgebraic K (NormedAlgCl K) := inferInstance
  have _ : Algebra.IsIntegral K (NormedAlgCl K) := Algebra.IsAlgebraic.isIntegral
  have _ : Algebra.IsSeparable K (NormedAlgCl K) := Algebra.IsSeparable.of_integral K (NormedAlgCl K)
  have _ : Normal K (NormedAlgCl K) := ⟨fun _ => IsAlgClosed.splits _⟩
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

lemma fieldOfKBarPoint_kBarPointOfAffineCoord {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (α : NormedAlgCl K) : fieldOfKBarPoint (kBarPointOfAffineCoord K α) = K⟮α⟯ := by
  have _ := isGalois_normedAlgCl K
  have hstab : MulAction.stabilizer (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (kBarPointOfAffineCoord K α) = K⟮α⟯.fixingSubgroup := by
    ext σ; rw [MulAction.mem_stabilizer_iff, kBarPointOfAffineCoord_smul, kBarPointOfAffineCoord_inj.eq_iff, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h y hy => ?_, fun h => h α (IntermediateField.mem_adjoin_simple_self K α)⟩
    have hadj : K⟮α⟯ ≤ IntermediateField.fixedField (Subgroup.closure {σ}) :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        rintro ⟨τ, hτ⟩
        change τ α = α
        induction hτ using Subgroup.closure_induction with
        | mem _ hg => rw [Set.mem_singleton_iff.mp hg]; exact h
        | one => rfl
        | mul _ _ _ _ hx hy => simp [AlgEquiv.mul_apply, hx, hy]
        | inv g _ hx => exact ((Equiv.eq_symm_apply g.toEquiv).mpr hx).symm
    exact hadj hy ⟨σ, Subgroup.subset_closure rfl⟩
  dsimp only [fieldOfKBarPoint]; rw [hstab, InfiniteGalois.fixedField_fixingSubgroup]

private lemma specPullback_fieldIsPushout {K Kbar : Type u} [Field K] [Field Kbar]
    [Algebra K Kbar] {X Y : Scheme.{u}} {iX : X ⟶ Spec (.of K)} {iY : Y ⟶ Spec (.of Kbar)}
    {g : Y ⟶ X} (H : IsPullback g iY iX (Spec.map (CommRingCat.ofHom (algebraMap K Kbar))))
    {UX : X.Opens} (hUX : IsAffineOpen UX) {UY : Y.Opens} (hUY : UY = g ⁻¹ᵁ UX) :
    let _ : Algebra K Γ(X, UX) := SimplyBranched.Padic.chartAlg iX UX; let _ : Algebra Kbar Γ(Y, UY) := SimplyBranched.Padic.chartAlg iY UY
    let _ : Algebra Γ(X, UX) Γ(Y, UY) := (g.appLE UX UY hUY.le).hom.toAlgebra
    CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap K Γ(X, UX))) (CommRingCat.ofHom (algebraMap K Kbar))
      (CommRingCat.ofHom (algebraMap Γ(X, UX) Γ(Y, UY))) (CommRingCat.ofHom (algebraMap Kbar Γ(Y, UY))) := by
  intro _ _ _
  let φ_bar := Spec.map (CommRingCat.ofHom (algebraMap K Kbar))
  have hpo := isPushout_of_specPullback H (isAffineOpen_top _) hUX (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) hUY trivial
  have htop : φ_bar.appTop = φ_bar.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) := (Scheme.Hom.appLE_eq_app φ_bar (U := ⊤)).symm
  refine hpo.of_iso (Scheme.ΓSpecIso (.of K)) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by rfl) (by rfl)
  · rw [Iso.refl_hom, Category.comp_id]; change _ = (Scheme.ΓSpecIso (.of K)).hom ≫ ((Scheme.ΓSpecIso (.of K)).inv ≫ iX.appLE ⊤ UX _); rw [Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, ← htop]; exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K Kbar))

private lemma charpoly_conj_baseChange_eq {K Kbar M₁ M₂ : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁] [AddCommGroup M₂] [Module Kbar M₂] [Module.Finite Kbar M₂]
    (μ₁ : Module.End K M₁) (μ₂ : Module.End Kbar M₂) (e : (Kbar ⊗[K] M₁) ≃ₗ[Kbar] M₂) (he : e.conj (μ₁.baseChange Kbar) = μ₂) :
    μ₁.charpoly.map (algebraMap K Kbar) = μ₂.charpoly :=
  (LinearMap.charpoly_baseChange μ₁ Kbar).symm.trans <| (e.charpoly_conj (μ₁.baseChange Kbar)).symm.trans (congrArg LinearMap.charpoly he)

/-- Multiplicity of `α ∈ NormedAlgCl K` as a root of `data.F t` equals `∑_{r ↦ α} (e_r - 1)`. -/
lemma branchPoly_aroots_count_eq {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)} {qT : RelativeSmoothCurve T}
    {covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT)}
    {t₀ : SimplyBranched.Padic.KPointOver strT} (data : BranchPolyData strT covT t₀)
    (t : SimplyBranched.Padic.KPointOver strT) (ht : t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ data.U) (α : NormedAlgCl K) :
    let π_t := coverToProjectiveLine covT t; let gp_α := geomPointOfKBarPoint (kBarPointOfAffineCoord K α)
    let _ : Fintype (π_t.fibrePts gp_α) := Fintype.ofFinite _
    ((data.F t).aroots (NormedAlgCl K)).count α = ∑ r : π_t.fibrePts gp_α, (π_t.ramificationIdx gp_α r - 1) := by
  intro π_t gp_α _; let Kbar := NormedAlgCl K
  let D_t := ((projectiveLine K).toRelativeSmoothCurve.baseChange strT).fibre t.1; let C_t := qT.fibre t.1
  let eD := baseChangeFibreIso (projectiveLine K) t; let V₁ : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K))
  let V_t := eD.hom ⁻¹ᵁ V₁; let W_t := (covT.fibre t.1).toHom ⁻¹ᵁ V_t
  let _ : Algebra K Γ(D_t.toScheme, V_t) := SimplyBranched.Padic.chartAlg D_t.str V_t; let _ : Algebra K Γ(C_t.toScheme, W_t) := SimplyBranched.Padic.chartAlg C_t.str W_t
  let _ : Algebra Γ(D_t.toScheme, V_t) Γ(C_t.toScheme, W_t) := ((covT.fibre t.1).toHom.appLE V_t W_t le_rfl).hom.toAlgebra
  have _ := chartAlg_isScalarTower (covT.fibre t.1).toHom (covT.fibre t.1).over (le_rfl : W_t ≤ _); have _ := finite_kaehler_fibre data t ht; have hFt_char := branchPoly_eval_eq_charpoly data t ht
  let x_t := eD.hom.appLE V₁ V_t le_rfl (A1Coord K); let μ_t := Algebra.lsmul K K Ω[Γ(C_t.toScheme, W_t) ⁄ Γ(D_t.toScheme, V_t)] (algebraMap Γ(D_t.toScheme, V_t) Γ(C_t.toScheme, W_t) x_t)
  let P1_Kbar := (projectiveLine K).baseChange Kbar; let C_Kbar := C_t.baseChange Kbar; let π_Kbar := π_t.baseChange Kbar; let φ_bar := Spec.map (CommRingCat.ofHom (algebraMap K Kbar))
  let p_Dbar : P1_Kbar.toScheme ⟶ (projectiveLine K).toScheme := pullback.snd φ_bar (projectiveLine K).str
  let p_Cbar : C_Kbar.toScheme ⟶ C_t.toScheme := pullback.snd φ_bar C_t.str; let V_Kbar := p_Dbar ⁻¹ᵁ V₁; let W_Kbar := π_Kbar.toHom ⁻¹ᵁ V_Kbar
  have hpb_C : IsPullback p_Cbar C_Kbar.str C_t.str φ_bar := (IsPullback.of_hasPullback φ_bar C_t.str).flip; have hpb_P1 : IsPullback p_Dbar P1_Kbar.str (projectiveLine K).str φ_bar := (IsPullback.of_hasPullback φ_bar (projectiveLine K).str).flip
  have hpb_D : IsPullback (p_Dbar ≫ eD.inv) P1_Kbar.str D_t.str φ_bar :=
    hpb_P1.of_iso (Iso.refl _) eD.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]; exact (baseChangeFibreIso_inv_over _ _).symm) (by simp)
  have hV_pre : V_Kbar = (p_Dbar ≫ eD.inv) ⁻¹ᵁ V_t := by
    ext z; change p_Dbar.base z ∈ V₁ ↔ eD.hom.base (eD.inv.base (p_Dbar.base z)) ∈ V₁
    exact eq_iff_iff.mp (congrArg (· ∈ V₁) (congrArg (fun f : (projectiveLine K).toScheme ⟶ _ => f.base (p_Dbar.base z)) eD.inv_hom_id)).symm
  have hπ_bar_comm : π_Kbar.toHom ≫ p_Dbar = p_Cbar ≫ π_t.toHom := (CurveCover.isPullback_baseChangeCover Kbar π_t).w.symm
  have hW_pre : W_Kbar = p_Cbar ⁻¹ᵁ W_t := by
    ext z; change (π_Kbar.toHom ≫ p_Dbar).base z ∈ V₁ ↔ (p_Cbar ≫ (covT.fibre t.1).toHom ≫ eD.hom).base z ∈ V₁; rw [hπ_bar_comm]; rfl
  have hV1_aff : IsAffineOpen V₁ := by change IsAffine (A1Open (Spec (.of K))).toScheme; exact IsAffine.of_isIso (A1SpecIso K).hom
  have hVt_aff : IsAffineOpen V_t := hV1_aff.preimage eD.hom; have _ : IsFinite (covT.fibre t.1).toHom := (covT.fibre t.1).finite; have hW_aff : IsAffineOpen W_t := hVt_aff.preimage (covT.fibre t.1).toHom
  let A_t := Γ(D_t.toScheme, V_t); let B_t := Γ(C_t.toScheme, W_t); let A_Kbar := Γ(P1_Kbar.toScheme, V_Kbar); let B_Kbar := Γ(C_Kbar.toScheme, W_Kbar)
  let _ : Algebra Kbar A_Kbar := SimplyBranched.Padic.chartAlg P1_Kbar.str V_Kbar; let _ : Algebra Kbar B_Kbar := SimplyBranched.Padic.chartAlg C_Kbar.str W_Kbar
  let _ : Algebra A_Kbar B_Kbar := (π_Kbar.toHom.appLE V_Kbar W_Kbar le_rfl).hom.toAlgebra; have _ := chartAlg_isScalarTower π_Kbar.toHom π_Kbar.over (le_rfl : W_Kbar ≤ _)
  let _ : Algebra A_t A_Kbar := ((p_Dbar ≫ eD.inv).appLE V_t V_Kbar hV_pre.le).hom.toAlgebra; let _ : Algebra B_t B_Kbar := (p_Cbar.appLE W_t W_Kbar hW_pre.le).hom.toAlgebra
  let _ : Algebra A_t B_Kbar := ((algebraMap A_Kbar B_Kbar).comp (algebraMap A_t A_Kbar)).toAlgebra
  let _ : Algebra K A_Kbar := (RingHom.comp (algebraMap Kbar A_Kbar) (algebraMap K Kbar)).toAlgebra; let _ : Algebra K B_Kbar := (RingHom.comp (algebraMap Kbar B_Kbar) (algebraMap K Kbar)).toAlgebra
  have _ : IsScalarTower K Kbar A_Kbar := IsScalarTower.of_algebraMap_eq fun _ => rfl; have _ : IsScalarTower K Kbar B_Kbar := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower A_t A_Kbar B_Kbar := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpo_A := specPullback_fieldIsPushout hpb_D hVt_aff hV_pre; have hpo_B := specPullback_fieldIsPushout hpb_C hW_aff hW_pre
  have _ : IsScalarTower K A_t A_Kbar := IsScalarTower.of_algebraMap_eq fun s => congrArg (fun ψ : CommRingCat.of K ⟶ CommRingCat.of A_Kbar => ψ.hom s) hpo_A.w.symm
  have _ : IsScalarTower K B_t B_Kbar := IsScalarTower.of_algebraMap_eq fun s => congrArg (fun ψ : CommRingCat.of K ⟶ CommRingCat.of B_Kbar => ψ.hom s) hpo_B.w.symm
  have _ : IsScalarTower A_t B_t B_Kbar := IsScalarTower.of_algebraMap_eq fun a => by
    change (π_Kbar.toHom.appLE V_Kbar W_Kbar le_rfl).hom (((p_Dbar ≫ eD.inv).appLE V_t V_Kbar hV_pre.le).hom a) = (p_Cbar.appLE W_t W_Kbar hW_pre.le).hom (((covT.fibre t.1).toHom.appLE V_t W_t le_rfl).hom a)
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun ψ : CommRingCat.of A_t ⟶ CommRingCat.of B_Kbar => ψ.hom a) (appLE_eq_of_eq (by rw [← Category.assoc, hπ_bar_comm]; simp [π_t, coverToProjectiveLine, Category.assoc]) _)
  have _ : IsScalarTower K A_t B_Kbar := IsScalarTower.of_algebraMap_eq fun _ => by rw [IsScalarTower.algebraMap_apply K B_t B_Kbar, IsScalarTower.algebraMap_apply K A_t B_t, ← IsScalarTower.algebraMap_apply A_t B_t B_Kbar]
  have _ : IsScalarTower K A_Kbar B_Kbar := IsScalarTower.of_algebraMap_eq fun _ => by rw [IsScalarTower.algebraMap_apply K Kbar B_Kbar, IsScalarTower.algebraMap_apply K Kbar A_Kbar, ← IsScalarTower.algebraMap_apply Kbar A_Kbar B_Kbar]
  have _ : Algebra.IsPushout K Kbar A_t A_Kbar := (CommRingCat.isPushout_iff_isPushout.mp hpo_A).symm; have _ : Algebra.IsPushout K Kbar B_t B_Kbar := (CommRingCat.isPushout_iff_isPushout.mp hpo_B).symm
  let eΩ : (Kbar ⊗[K] Ω[B_t ⁄ A_t]) ≃ₗ[Kbar] Ω[B_Kbar ⁄ A_Kbar] := kaehler_baseChange_pushout_equiv K Kbar A_t A_Kbar B_t B_Kbar; have hfin_Kbar : Module.Finite Kbar Ω[B_Kbar ⁄ A_Kbar] := Module.Finite.equiv eΩ
  let eA1 : V₁.toScheme ≅ Spec (.of K[X]) := A1SpecIso K
  have heA1_over : eA1.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = V₁.ι ≫ (projectiveLine K).str := A1SpecIso_hom_over K
  let hres_V := Scheme.Hom.isPullback_resLE hpb_P1 (US := (⊤ : (Spec (.of K)).Opens)) (UT := (⊤ : (Spec (.of Kbar)).Opens))
    (UX := V₁) (UY := V_Kbar) (le_top.trans_eq (Scheme.Hom.preimage_top _).symm) (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)
    (by rw [Scheme.Hom.preimage_top, inf_top_eq])
  let topK := IsOpenImmersion.isoOfRangeEq (⊤ : (Spec (.of K)).Opens).ι (𝟙 _) (by simp); let topKbar := IsOpenImmersion.isoOfRangeEq (⊤ : (Spec (.of Kbar)).Opens).ι (𝟙 _) (by simp)
  have htopK : topK.hom = (⊤ : (Spec (.of K)).Opens).ι := by simpa using IsOpenImmersion.isoOfRangeEq_hom_fac _ (𝟙 _) (by simp)
  have htopKbar : topKbar.hom = (⊤ : (Spec (.of Kbar)).Opens).ι := by simpa using IsOpenImmersion.isoOfRangeEq_hom_fac _ (𝟙 _) (by simp)
  let hpb_Vspec : IsPullback (V_Kbar.ι ≫ P1_Kbar.str) (p_Dbar.resLE V₁ V_Kbar le_rfl ≫ eA1.hom) φ_bar (Spec.map (CommRingCat.ofHom (algebraMap K K[X]))) :=
    hres_V.flip.of_iso (Iso.refl _) topKbar eA1 topK (by rw [Iso.refl_hom, Category.id_comp, htopKbar, Scheme.Hom.resLE_comp_ι])
      (by rw [Iso.refl_hom, Category.id_comp]) (by rw [htopKbar, htopK, Scheme.Hom.resLE_comp_ι]) (by rw [htopK, Scheme.Hom.resLE_comp_ι, heA1_over])
  let e_poly := (tensorPolyEquiv K Kbar).symm.toRingEquiv.toCommRingCatIso
  let eV_Kbar : V_Kbar.toScheme ≅ Spec (.of Kbar[X]) := hpb_Vspec.isoPullback ≪≫ pullbackSpecIso K Kbar K[X] ≪≫ Scheme.Spec.mapIso e_poly.op
  have heV_Kbar_over : eV_Kbar.hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = V_Kbar.ι ≫ P1_Kbar.str := by
    dsimp only [eV_Kbar]; rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc]
    have hsp : (Scheme.Spec.mapIso e_poly.op).hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) = Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
      change Spec.map e_poly.hom ≫ Spec.map _ = _; rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext1 c; exact (tensorPolyEquiv K Kbar).symm.commutes c
    rw [hsp, pullbackSpecIso_hom_fst, hpb_Vspec.isoPullback_hom_fst]
  let eA_Kbar := algEquivOfOpensIsoSpecOver P1_Kbar.str V_Kbar eV_Kbar heV_Kbar_over; let x_Kbar := p_Dbar.appLE V₁ V_Kbar le_rfl (A1Coord K)
  have hx_symm : eA_Kbar.symm Polynomial.X = x_Kbar := by
    change V_Kbar.topIso.hom (eV_Kbar.hom.appTop ((Scheme.ΓSpecIso (.of Kbar[X])).inv Polynomial.X)) = _
    dsimp only [eV_Kbar]; rw [Iso.trans_hom, Iso.trans_hom, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply]
    change V_Kbar.topIso.hom (hpb_Vspec.isoPullback.hom.appTop ((pullbackSpecIso K Kbar K[X]).hom.appTop ((Spec.map e_poly.hom).appTop ((Scheme.ΓSpecIso (.of Kbar[X])).inv Polynomial.X)))) = _
    rw [← CommRingCat.comp_apply _ (Spec.map e_poly.hom).appTop, ← Scheme.ΓSpecIso_inv_naturality e_poly.hom, CommRingCat.comp_apply,
      show e_poly.hom Polynomial.X = (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight (R := K) (A := Kbar) (B := K[X]) : K[X] →+* Kbar ⊗[K] K[X]))) Polynomial.X from by simp [e_poly, tensorPolyEquiv],
      ← CommRingCat.comp_apply _ (Scheme.ΓSpecIso (.of (Kbar ⊗[K] K[X]))).inv, Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight (R := K) (A := Kbar) (B := K[X]) : K[X] →+* Kbar ⊗[K] K[X]))), CommRingCat.comp_apply,
      ← CommRingCat.comp_apply _ (pullbackSpecIso K Kbar K[X]).hom.appTop, ← Scheme.Hom.comp_appTop, pullbackSpecIso_hom_snd,
      ← CommRingCat.comp_apply _ hpb_Vspec.isoPullback.hom.appTop, ← Scheme.Hom.comp_appTop, hpb_Vspec.isoPullback_hom_snd,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply _ V_Kbar.topIso.hom,
      opens_topIso_hom_appTop_eq le_rfl (p_Dbar.resLE V₁ V_Kbar le_rfl) (Scheme.Hom.resLE_comp_ι p_Dbar le_rfl)]; rfl
  have hx_push : algebraMap A_t A_Kbar x_t = x_Kbar := by
    change ((p_Dbar ≫ eD.inv).appLE V_t V_Kbar hV_pre.le).hom ((eD.hom.appLE V₁ V_t le_rfl).hom (A1Coord K)) = (p_Dbar.appLE V₁ V_Kbar le_rfl).hom (A1Coord K)
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun ψ : CommRingCat.of Γ((projectiveLine K).toScheme, V₁) ⟶ CommRingCat.of A_Kbar => ψ.hom (A1Coord K)) (appLE_eq_of_eq (by rw [Category.assoc, eD.inv_hom_id, Category.comp_id]) _)
  let μ_Kbar := Algebra.lsmul Kbar Kbar Ω[B_Kbar ⁄ A_Kbar] (algebraMap A_Kbar B_Kbar (eA_Kbar.symm Polynomial.X))
  have hconj : eΩ.conj (μ_t.baseChange Kbar) = μ_Kbar := by
    rw [show μ_Kbar = Algebra.lsmul Kbar Kbar Ω[B_Kbar ⁄ A_Kbar] (algebraMap A_Kbar B_Kbar x_Kbar) by dsimp only [μ_Kbar]; rw [hx_symm]]
    apply LinearMap.ext; intro y; obtain ⟨z, rfl⟩ := eΩ.surjective y
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]; simpa [μ_t, hx_push] using kaehler_baseChange_pushout_equiv_smul K Kbar A_t A_Kbar B_t B_Kbar x_t z
  have hcount : ((data.F t).aroots Kbar).count α = Module.finrank Kbar (μ_Kbar.maxGenEigenspace α) := by
    have _ := hfin_Kbar
    have hchar : (data.F t).map (algebraMap K Kbar) = μ_Kbar.charpoly :=
      (congrArg (Polynomial.map (algebraMap K Kbar)) hFt_char).trans (charpoly_conj_baseChange_eq μ_t μ_Kbar eΩ hconj)
    rw [Polynomial.aroots, Polynomial.count_roots, hchar, LinearMap.finrank_maxGenEigenspace_eq]
  have _ : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap K Kbar).injective
  obtain ⟨e_eig, _, _, _⟩ := maxGenEigenspace_equiv_loc eA_Kbar hfin_Kbar α
  rw [hcount, e_eig.finrank_eq, loc_kaehler_finrank_eq_sum_ramificationIdx_sub_one π_Kbar (IsAffine.of_isIso eV_Kbar.hom) eV_Kbar heV_Kbar_over hfin_Kbar α]
  let y_α : GeomPoint P1_Kbar.toScheme := ⟨Kbar, Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := Kbar) α).toRingHom) ≫ eV_Kbar.inv ≫ V_Kbar.ι⟩
  have heV_snd : (eV_Kbar.inv ≫ V_Kbar.ι) ≫ p_Dbar = Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K Kbar))) ≫ eA1.inv ≫ V₁.ι := by
    rw [Category.assoc _ V_Kbar.ι p_Dbar, Iso.inv_comp_eq]; dsimp only [eV_Kbar]
    have hpoly_map : (Scheme.Spec.mapIso e_poly.op).hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K Kbar))) =
        Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight (R := K) (A := Kbar) (B := K[X]) : K[X] →+* Kbar ⊗[K] K[X]))) := by
      change Spec.map e_poly.hom ≫ Spec.map _ = _; rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply Polynomial.ringHom_ext (fun c => by
        change (tensorPolyEquiv K Kbar).symm ((Polynomial.C c).map (algebraMap K Kbar)) = (Algebra.TensorProduct.includeRight (R := K) (A := Kbar) (B := K[X])) (Polynomial.C c); rw [Polynomial.map_C]
        exact ((tensorPolyEquiv K Kbar).symm.commutes (algebraMap K Kbar c)).trans ((Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := Kbar) (B := K[X])).commutes c |>.trans (Algebra.TensorProduct.includeRight.commutes c).symm)) (by simp [e_poly, tensorPolyEquiv])
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, ← Category.assoc (Scheme.Spec.mapIso e_poly.op).hom, hpoly_map, pullbackSpecIso_hom_snd_assoc,
      hpb_Vspec.isoPullback_hom_snd_assoc, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]
  have hy_fac : y_α.toHom ≫ p_Dbar = gp_α.toHom := by
    change _ = Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) α).toRingHom) ≫ eA1.inv ≫ V₁.ι
    rw [Category.assoc, heV_snd, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => Spec.map φ ≫ eA1.inv ≫ V₁.ι) (congrArg CommRingCat.ofHom (RingHom.ext fun p => by change Polynomial.aeval (R := Kbar) α (p.map (algebraMap K Kbar)) = Polynomial.aeval (R := K) α p; rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl))
  have hpb_fib : IsPullback (pullback.fst π_Kbar.toHom y_α.toHom ≫ p_Cbar) (pullback.snd π_Kbar.toHom y_α.toHom) π_t.toHom gp_α.toHom := by rw [← hy_fac]; exact (IsPullback.of_hasPullback π_Kbar.toHom y_α.toHom).paste_horiz (CurveCover.isPullback_baseChangeCover Kbar π_t)
  let eF := hpb_fib.isoPullback; let _ : Fintype (π_Kbar.fibrePts y_α) := Fintype.ofFinite _
  have hprops := (CurveCover.fibre_properties_of_isoOver π_Kbar π_t y_α.toHom gp_α.toHom eF hpb_fib.isoPullback_hom_snd).1
  exact Finset.sum_equiv eF.hom.homeomorph.toEquiv (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) fun r _ => congrArg (· - 1) (hprops r).symm

/-- For `t ∈ data.U`, `w_K p (coverToProjectiveLine covT t) = w_K_poly p K (data.F t)`. -/
lemma w_K_eq_w_K_poly_of_coverToProjectiveLine (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {T : Scheme.{u}} {strT : T ⟶ Spec (.of K)}
    {qT : RelativeSmoothCurve T} {covT : RelativeCurveCover T qT ((projectiveLine K).toRelativeSmoothCurve.baseChange strT)}
    {t₀ : SimplyBranched.Padic.KPointOver strT} (data : BranchPolyData strT covT t₀) (t : SimplyBranched.Padic.KPointOver strT)
    (ht : t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ data.U) : w_K p (coverToProjectiveLine covT t) = w_K_poly p K (data.F t) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ := isGalois_normedAlgCl K; let Kbar := NormedAlgCl K; let π_t := coverToProjectiveLine covT t
  have hinf : π_t.isEtaleAtGeomPoint (infinityGeomPoint K) := (unramifiedAtInfinityOpen_iff_isEtaleAtInfinity strT covT t).mp (data.hUinf ht)
  have hFt_monic : (data.F t).Monic := by
    rw [data.F_def t ht, data.F_R'_eq]
    let R' := Γ(T, data.U); let D_T := (projectiveLine K).toRelativeSmoothCurve.baseChange strT; let V := branchA1Open strT data.U; let W := covT.toHom ⁻¹ᵁ V
    let _ : Algebra Γ(D_T.toScheme, V) Γ(qT.toScheme, W) := (covT.toHom.appLE V W le_rfl).hom.toAlgebra
    let _ : Algebra R' Γ(D_T.toScheme, V) := (D_T.str.appLE data.U V inf_le_left).hom.toAlgebra
    let _ : Algebra R' Γ(qT.toScheme, W) := (qT.str.appLE data.U W (branchW_le covT data.U)).hom.toAlgebra
    have _ := relCover_isScalarTower covT.toHom D_T.str qT.str covT.over inf_le_left le_rfl (branchW_le covT data.U)
    have _ := data.finite_branchMod; have _ := data.free_branchMod; exact (LinearMap.charpoly_monic _).map _
  apply Int.cast_injective (α := ℚ)
  let s_roots : Finset Kbar := ((data.F t).aroots Kbar).toFinset
  let π_orb : Kbar → Quotient (MulAction.orbitRel (Kbar ≃ₐ[K] Kbar) (KBarPoint (projectiveLine K))) := fun α => ⟦kBarPointOfAffineCoord K α⟧
  let B_fin := s_roots.image π_orb
  let term : Quotient (MulAction.orbitRel (Kbar ≃ₐ[K] Kbar) (KBarPoint (projectiveLine K))) → ℤ := fun b =>
    let x := Quotient.out b
    if hfin : FiniteDimensional K (fieldOfKBarPoint x) then
      let _ : Fintype (π_t.fibrePts (geomPointOfKBarPoint x)) := Fintype.ofFinite _
      ∑ r : π_t.fibrePts (geomPointOfKBarPoint x), ((π_t.ramificationIdx (geomPointOfKBarPoint x) r : ℤ) - 1) * @localWildTerm p _ K (fieldOfKBarPoint x) _ _ _ _ _ _ _ hfin
    else 0
  have hsupp : Function.support term ⊆ (B_fin : Set _) := by
    intro b hb
    generalize hx_def : Quotient.out b = x
    rcases kBarPoint_dichotomy x with hinf_eq | ⟨α, hα_eq⟩
    · subst hinf_eq; exfalso; apply hb; dsimp only [term]; rw [hx_def]; split_ifs with hfin
      · exact Finset.sum_eq_zero fun r _ => by change ((π_t.ramificationIdx (infinityGeomPoint K) r : ℤ) - 1) * _ = 0; rw [hinf r]; simp
      · rfl
    · subst hα_eq; rw [(Quotient.out_eq b).symm.trans (congrArg Quotient.mk'' hx_def)]
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr ?_, rfl⟩)
      by_contra hnot; have hsum0 := branchPoly_aroots_count_eq data t ht α; rw [Multiset.count_eq_zero.mpr hnot] at hsum0
      apply hb; dsimp only [term]; rw [hx_def]; split_ifs with hfin
      · let _ : Fintype (π_t.fibrePts (geomPointOfKBarPoint (kBarPointOfAffineCoord K α))) := Fintype.ofFinite _
        rw [← Finset.sum_mul, show (∑ r : π_t.fibrePts (geomPointOfKBarPoint (kBarPointOfAffineCoord K α)),
          ((π_t.ramificationIdx (geomPointOfKBarPoint (kBarPointOfAffineCoord K α)) r : ℤ) - 1)) = 0 from Finset.sum_eq_zero fun r _ => by
            have h0 := (Finset.sum_eq_zero_iff.mp hsum0.symm) r (Finset.mem_univ r)
            have h1 := π_t.one_le_ramificationIdx _ r
            change π_t.ramificationIdx (geomPointOfKBarPoint (kBarPointOfAffineCoord K α)) r - 1 = 0 at h0
            rw [show π_t.ramificationIdx (geomPointOfKBarPoint (kBarPointOfAffineCoord K α)) r = 1 by omega]; simp, zero_mul]
      · rfl
  rw [show w_K p π_t = ∑ b ∈ B_fin, term b from finsum_eq_sum_of_support_subset _ hsupp, Int.cast_sum,
    w_K_poly_eq_sum_aroots p K hFt_monic.ne_zero, Finset.sum_multiset_map_count,
    ← Finset.sum_fiberwise_of_maps_to (s := s_roots) (t := B_fin) (g := π_orb) (fun _ hα => Finset.mem_image_of_mem _ hα)]
  refine Finset.sum_congr rfl fun b hb => ?_; obtain ⟨α₀, hα₀, rfl⟩ := Finset.mem_image.mp hb
  have hfin_α₀ : FiniteDimensional K K⟮α₀⟯ := IntermediateField.adjoin.finiteDimensional (IsGalois.integral K α₀)
  have hfin_x : FiniteDimensional K (fieldOfKBarPoint (kBarPointOfAffineCoord K α₀)) := by rw [fieldOfKBarPoint_kBarPointOfAffineCoord]; exact hfin_α₀
  let _ : Fintype (K⟮α₀⟯ →ₐ[K] Kbar) := IntermediateField.fintypeOfAlgHomAdjoinIntegral K (IsGalois.integral K α₀)
  let eval_α : (K⟮α₀⟯ →ₐ[K] Kbar) → Kbar := fun φ => φ ⟨α₀, IntermediateField.mem_adjoin_simple_self K α₀⟩
  have hcard_eq : (s_roots.filter (fun α => π_orb α = π_orb α₀)).card = Fintype.card (K⟮α₀⟯ →ₐ[K] Kbar) := by
    symm; rw [← Finset.card_univ]; refine Finset.card_nbij eval_α ?_ ?_ ?_
    · intro φ _; simp only [Finset.mem_coe, Finset.mem_filter, s_roots, Multiset.mem_toFinset, Polynomial.mem_aroots]
      let σ : Kbar ≃ₐ[K] Kbar := AlgEquiv.ofBijective (φ.liftNormal Kbar) (AlgHom.normal_bijective K Kbar Kbar _)
      have hσα : σ α₀ = eval_α φ := by simpa [σ, eval_α] using AlgHom.liftNormal_commutes φ Kbar ⟨α₀, _⟩
      have hrt0 : Polynomial.aeval α₀ (data.F t) = 0 := (Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp hα₀)).2
      refine ⟨⟨hFt_monic.ne_zero, ?_⟩, Quotient.sound ⟨σ, by dsimp only; rw [kBarPointOfAffineCoord_smul, hσα]⟩⟩
      change Polynomial.aeval (eval_α φ) (data.F t) = 0; rw [← hσα, Polynomial.aeval_algHom_apply σ α₀ (data.F t), hrt0, map_zero]
    · intro φ₁ _ φ₂ _ h12; exact IntermediateField.adjoin_algHom_ext K fun z hz => by obtain rfl := Set.mem_singleton_iff.mp hz; exact h12
    · intro α hα; rw [Finset.mem_coe, Finset.mem_filter] at hα; obtain ⟨σ, hσ⟩ := Quotient.exact hα.2
      dsimp only at hσ
      exact ⟨σ.toAlgHom.comp (IsScalarTower.toAlgHom K K⟮α₀⟯ Kbar), by simp,
        kBarPointOfAffineCoord_inj (by dsimp only [eval_α, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom]; rw [IntermediateField.algebraMap_apply, ← kBarPointOfAffineCoord_smul]; exact hσ)⟩
  have hfin_card : (Fintype.card (K⟮α₀⟯ →ₐ[K] Kbar) : ℚ) = (Module.finrank K K⟮α₀⟯ : ℚ) := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.card_algHom_adjoin_integral K (IsGalois.integral K α₀) (IsGalois.separable K α₀) (IsGalois.splits K α₀),
      IntermediateField.adjoin.finrank (IsGalois.integral K α₀)]
  have hterm_const : ∀ α ∈ s_roots.filter (fun α => π_orb α = π_orb α₀),
      (((data.F t).aroots Kbar).count α) • ((localWildTerm p K K⟮α⟯ : ℚ) / (Module.finrank K K⟮α⟯ : ℚ)) =
      (((data.F t).aroots Kbar).count α₀ : ℚ) * ((localWildTerm p K K⟮α₀⟯ : ℚ) / (Module.finrank K K⟮α₀⟯ : ℚ)) := fun α hα => by
    obtain ⟨σ, hσ⟩ := Quotient.exact (Finset.mem_filter.mp hα).2; have hσα : σ α₀ = α := kBarPointOfAffineCoord_inj (by rw [← kBarPointOfAffineCoord_smul]; exact hσ)
    have hcnt_eq : ((data.F t).aroots Kbar).count α = ((data.F t).aroots Kbar).count α₀ := by
      rw [branchPoly_aroots_count_eq data t ht α, branchPoly_aroots_count_eq data t ht α₀, ← hσα, ← kBarPointOfAffineCoord_smul]
      obtain ⟨e, he⟩ := fibre_ramificationIdx_smul π_t σ (kBarPointOfAffineCoord K α₀); exact Finset.sum_equiv e (by simp) fun r _ => by rw [he r]
    have _ : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional (IsGalois.integral K α)
    let e_f : K⟮α₀⟯ ≃ₐ[K] K⟮α⟯ := (IntermediateField.equivOfEq (fieldOfKBarPoint_kBarPointOfAffineCoord α₀).symm).trans
      ((fieldOfKBarPoint_smulEquiv σ (kBarPointOfAffineCoord K α₀)).trans (IntermediateField.equivOfEq (by rw [kBarPointOfAffineCoord_smul, hσα, fieldOfKBarPoint_kBarPointOfAffineCoord])))
    rw [nsmul_eq_mul, hcnt_eq, localWildTerm_congr p K e_f.symm, e_f.toLinearEquiv.finrank_eq]
  rw [Finset.sum_congr rfl hterm_const, Finset.sum_const, nsmul_eq_mul, hcard_eq, hfin_card, mul_left_comm, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  obtain ⟨σ₀, hσ₀⟩ := Quotient.exact (Quotient.out_eq (π_orb α₀))
  have hterm₀ : term (π_orb α₀) =
      let gp := geomPointOfKBarPoint (kBarPointOfAffineCoord K α₀); let _ : Fintype (π_t.fibrePts gp) := Fintype.ofFinite _
      ∑ r : π_t.fibrePts gp, ((π_t.ramificationIdx gp r : ℤ) - 1) * @localWildTerm p _ K (fieldOfKBarPoint (kBarPointOfAffineCoord K α₀)) _ _ _ _ _ _ _ hfin_x := by
    have hsm := w_K_term_eq_of_smul p π_t σ₀ (kBarPointOfAffineCoord K α₀)
    dsimp only at hσ₀; rw [hσ₀] at hsm; exact hsm.trans (dite_eq_left hfin_x)
  let _ : Fintype (π_t.fibrePts (geomPointOfKBarPoint (kBarPointOfAffineCoord K α₀))) := Fintype.ofFinite _
  have hsum_int : (∑ r : π_t.fibrePts (geomPointOfKBarPoint (kBarPointOfAffineCoord K α₀)),
      ((π_t.ramificationIdx (geomPointOfKBarPoint (kBarPointOfAffineCoord K α₀)) r : ℤ) - 1)) = (((data.F t).aroots Kbar).count α₀ : ℤ) := by
    rw [branchPoly_aroots_count_eq data t ht α₀, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_; have h1 := π_t.one_le_ramificationIdx (geomPointOfKBarPoint (kBarPointOfAffineCoord K α₀)) r
    change ((π_t.ramificationIdx (geomPointOfKBarPoint (kBarPointOfAffineCoord K α₀)) r : ℤ) - 1) = ↑(π_t.ramificationIdx (geomPointOfKBarPoint (kBarPointOfAffineCoord K α₀)) r - 1); omega
  have _ := hfin_x
  rw [hterm₀, ← Finset.sum_mul, localWildTerm_congr p K (IntermediateField.equivOfEq (fieldOfKBarPoint_kBarPointOfAffineCoord α₀)).symm, hsum_int, Int.cast_mul, Int.cast_natCast]

end BranchPolyWKEquality

end SimplyBranched.Conductors
