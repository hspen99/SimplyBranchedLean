/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.GoodLocusBridge
public import SimplyBranched.Deformation.MainTheoremGenericFibreBase
public import SimplyBranched.Deformation.MainTheoremGenericFibreCharts
public import SimplyBranched.Deformation.MainTheoremGenericFibreCluster
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderBridge
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderStalk
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderJets
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderHelpers

/-! # First-order compatibility for formal deformation charts -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SimplyBranched.Deformation SimplyBranched.CurveCover
open AlgebraicGeometry.RingedSpaceThickening (inverseImageBaseRing structureRingMap)
open AlgebraicGeometry.SheafOfModules (germ_hom_smul)
open Stacks.Sites.Conormal (conormalClass kernelIdeal tensorDifferential tensorDifferential_add tensorDifferential_mul tensorDifferential_coefficient)
open Stacks.Sites.FreeAlgebra (underlyingPresheaf freeAlgebraSheafVariable freeAlgebraSheafVariable_comp_desc freeAlgebraSheafCoefficientMap_comp_desc)
open TopCat.Presheaf (exists_germ_eq germ_res_apply stalkCongr_hom germ_stalkSpecializes_apply)
open scoped TensorProduct

universe u
namespace SimplyBranched.Deformation
attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] CategoryTheory.sheafCompose

/-! ### Section 4: Local chart derivation and comparison with `lamFunctional` / `muFunctional` -/
section LocalChartDerivation
section
variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}

omit [CharZero K] in
set_option backward.isDefEq.respectTransparency false in
private lemma bcProj_stalkMap_algebraMap (X : SmoothCurve K)
    (x' : (X.baseChange (AlgebraicClosure K)).toScheme) (cc : K) :
    ((bcProj X).stalkMap x').hom ((smoothCurveStalkAlgebra X ((bcProj X).base x')).algebraMap cc) =
      (smoothCurveStalkAlgebra (X.baseChange (AlgebraicClosure K)) x').algebraMap
        (algebraMap K (AlgebraicClosure K) cc) := by
  let Ω := AlgebraicClosure K
  dsimp only [smoothCurveStalkAlgebra, RingHom.algebraMap_toAlgebra]
  rw [smoothCurve_appLE_top_germ (X.baseChange Ω) (W := ⊤) (Set.mem_univ x'),
    smoothCurve_appLE_top_germ X (W := ⊤) (Set.mem_univ ((bcProj X).base x')),
    ← schemeSectionScalarHom_eq_appLE, ← schemeSectionScalarHom_eq_appLE]
  exact (Scheme.Hom.germ_stalkMap_apply (bcProj X) ⊤ x' (Set.mem_univ x')
      ((schemeSectionScalarHom X.str (op ⊤)) cc)).trans
    (congrArg ((X.baseChange Ω).toScheme.presheaf.germ ⊤ x' (Set.mem_univ x')).hom
      (schemeSectionScalarHom_baseChangeProj X Ω ⊤ cc))

set_option backward.isDefEq.respectTransparency false in
private lemma firstOrder_C_derivation_extend (π : CurveCover K C D) (z : ramSupport π)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (η_K : C.toScheme.presheaf.stalk (ptZ_K C π z) → PowerSeries (AlgebraicClosure K))
    (hηK_add : ∀ x₁ x₂, η_K (x₁ + x₂) = η_K x₁ + η_K x₂)
    (hηK_mul : ∀ x₁ x₂, η_K (x₁ * x₂) = Φ₀ (((bcProj C).stalkMap z.1).hom x₁) * η_K x₂ + Φ₀ (((bcProj C).stalkMap z.1).hom x₂) * η_K x₁)
    (hηK_k : ∀ a : K, η_K ((smoothCurveStalkAlgebra C (ptZ_K C π z)).algebraMap a) = 0) :
    let Ω := AlgebraicClosure K
    let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1
    let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
    ∃ d_Ω : @Derivation Ω R_z (PowerSeries Ω) _ _ _ _ Φ₀.toAlgebra.toModule _,
      ∀ x_c, d_Ω (((bcProj C).stalkMap z.1).hom x_c) = η_K x_c := by
  intro Ω R_z _
  let _ : Algebra R_z (PowerSeries Ω) := Φ₀.toAlgebra
  let _ : IsScalarTower Ω R_z (PowerSeries Ω) := IsScalarTower.of_algebraMap_eq fun cc => (hΦ₀_alg cc).symm
  let C_K := C.toScheme.presheaf.stalk (ptZ_K C π z); let p_C : C_K →+* R_z := ((bcProj C).stalkMap z.1).hom
  let _ : Algebra K C_K := smoothCurveStalkAlgebra C (ptZ_K C π z)
  let _ : Algebra C_K (PowerSeries Ω) := (Φ₀.comp p_C).toAlgebra
  let _ : Algebra C_K R_z := p_C.toAlgebra
  let _ : IsScalarTower C_K R_z (PowerSeries Ω) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_pC_alg : ∀ cc : K, p_C ((smoothCurveStalkAlgebra C (ptZ_K C π z)).algebraMap cc) = algebraMap Ω R_z (algebraMap K Ω cc) :=
    bcProj_stalkMap_algebraMap C z.1
  let _ : IsScalarTower K C_K (PowerSeries Ω) := IsScalarTower.of_algebraMap_eq fun cc => by
    change algebraMap K (PowerSeries Ω) cc = Φ₀ (p_C ((smoothCurveStalkAlgebra C (ptZ_K C π z)).algebraMap cc))
    rw [h_pC_alg, hΦ₀_alg, IsScalarTower.algebraMap_apply K Ω (PowerSeries Ω) cc, PowerSeries.algebraMap_eq]
  let d_K : Derivation K C_K (PowerSeries Ω) :=
    { toFun := η_K, map_add' := hηK_add
      map_smul' := fun k x => by
        rw [Algebra.smul_def, hηK_mul, hηK_k k, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def]
        congr 1; exact (IsScalarTower.algebraMap_apply K C_K (PowerSeries Ω) k).symm
      map_one_eq_zero' := by
        change η_K 1 = 0
        rw [← (smoothCurveStalkAlgebra C (ptZ_K C π z)).algebraMap.map_one]
        exact hηK_k 1
      leibniz' := hηK_mul }
  let _ : Algebra K R_z := ((algebraMap Ω R_z).comp (algebraMap K Ω)).toAlgebra
  let _ : IsScalarTower K Ω R_z := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower K C_K R_z := IsScalarTower.of_algebraMap_eq fun cc => by
    change ((algebraMap Ω R_z).comp (algebraMap K Ω)) cc = p_C ((smoothCurveStalkAlgebra C (ptZ_K C π z)).algebraMap cc)
    exact (h_pC_alg cc).symm
  let e_base : R_z ⊗[C_K] Ω[C_K ⁄ K] ≃ₗ[R_z] Ω[R_z ⁄ Ω] := LinearEquiv.ofBijective _ (kaehler_baseChange_bijective_at C z.1)
  let Ψ_C : Ω[R_z ⁄ Ω] →ₗ[R_z] PowerSeries Ω := (d_K.liftKaehlerDifferential.liftBaseChange R_z).comp e_base.symm.toLinearMap
  refine ⟨Ψ_C.compDer (KaehlerDifferential.D Ω R_z), fun x_c => ?_⟩
  change Ψ_C (KaehlerDifferential.D Ω R_z (algebraMap C_K R_z x_c)) = η_K x_c
  rw [← KaehlerDifferential.map_D K Ω C_K R_z x_c,
    show (KaehlerDifferential.map K Ω C_K R_z) (KaehlerDifferential.D K C_K x_c) = e_base (1 ⊗ₜ KaehlerDifferential.D K C_K x_c) from
      (LinearMap.liftBaseChange_one_tmul R_z (KaehlerDifferential.map K Ω C_K R_z) (KaehlerDifferential.D K C_K x_c)).symm]
  dsimp only [Ψ_C]; rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e_base.symm_apply_apply, LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]; rfl

set_option backward.isDefEq.respectTransparency false in
private lemma firstOrder_d_B_RHS_smul (π : CurveCover K C D) (z : ramSupport π)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)
    (Φ_D_1 : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) →+* PowerSeries (TruncPoly (AlgebraicClosure K) 1))
    (h_Φ_D_1_alg :
      let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
      let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
      let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
      ∀ cc : Ω, Φ_D_1 (algebraMap Ω B_b cc) = PowerSeries.C (algebraMap Ω (TruncPoly Ω 1) cc))
    (u_d : ((D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1))ˣ)
    (deriv_u : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) → (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1))
    (hderiv_u_def :
      let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
      let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
      let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
      let e_KD := (smoothCurve_stalk_kaehlerEquivSelf (D.baseChange Ω) (πΩ.toHom.base z.1)).some
      ∀ b, deriv_u b = ((u_d⁻¹ : B_bˣ) : B_b) * e_KD (KaehlerDifferential.D Ω B_b b))
    (cc : AlgebraicClosure K)
    (b : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1)) :
    let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
    let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1; let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
    let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
    let p_π : B_b →+* R_z := (πΩ.toHom.stalkMap z.1).hom
    let δ_D (x : B_b) : PowerSeries Ω := Φ₀ (r_ext * p_π (deriv_u x)) + psCoeffT₁ Ω (Φ_D_1 x)
    δ_D (cc • b) = cc • δ_D b := by
  intro Ω πΩ R_z B_b _ p_π δ_D
  let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  let _ := schemeStalkAlgebra πΩ.toHom z.1; let _ := smoothCurve_stalkScalarTower πΩ z.1
  have hc1 : psCoeffT₁ Ω (PowerSeries.C (algebraMap Ω (TruncPoly Ω 1) cc)) = 0 := by
    rw [← PowerSeries.map_C (f := algebraMap Ω (TruncPoly Ω 1)) cc]; exact psCoeffT₁_map_algebraMap _
  have hc2 : (PowerSeries.C (algebraMap Ω (TruncPoly Ω 1) cc)).map (TruncPoly.aug (k := Ω) 1).toRingHom = PowerSeries.C cc := by
    rw [PowerSeries.map_C]; exact congrArg PowerSeries.C ((TruncPoly.aug (k := Ω) 1).commutes cc)
  dsimp only [δ_D]
  rw [hderiv_u_def (cc • b), hderiv_u_def b,
    (KaehlerDifferential.D _ _).map_smul cc b,
    ← IsScalarTower.algebraMap_smul B_b cc, LinearEquiv.map_smul, smul_eq_mul,
    map_mul p_π, map_mul p_π,
    show p_π (algebraMap Ω B_b cc) = algebraMap Ω R_z cc from (IsScalarTower.algebraMap_apply Ω B_b R_z cc).symm,
    map_mul Φ₀, map_mul Φ₀, map_mul Φ₀, hΦ₀_alg cc,
    Algebra.smul_def (R := Ω) cc b, map_mul Φ_D_1, h_Φ_D_1_alg cc, psCoeffT₁_mul, hc1, mul_zero, add_zero, hc2,
    Algebra.smul_def (R := Ω) cc,
    show (algebraMap Ω (PowerSeries Ω)) cc = PowerSeries.C cc from RingHom.congr_fun PowerSeries.algebraMap_eq cc]
  simp only [map_mul]; ring

set_option backward.isDefEq.respectTransparency false in
private lemma firstOrder_d_B_RHS_leibniz (π : CurveCover K C D) (z : ramSupport π)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)
    (Φ_D_1 : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) →+* PowerSeries (TruncPoly (AlgebraicClosure K) 1))
    (aug_Φ_D_1 : ∀ b, PowerSeries.map (TruncPoly.aug (k := AlgebraicClosure K) 1).toRingHom (Φ_D_1 b) = Φ₀ (((CurveCover.baseChange (AlgebraicClosure K) π).toHom.stalkMap z.1).hom b))
    (u_d : ((D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1))ˣ)
    (deriv_u : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) → (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1))
    (hderiv_u_def :
      let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
      let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
      let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
      let e_KD := (smoothCurve_stalk_kaehlerEquivSelf (D.baseChange Ω) (πΩ.toHom.base z.1)).some
      ∀ b, deriv_u b = ((u_d⁻¹ : B_bˣ) : B_b) * e_KD (KaehlerDifferential.D Ω B_b b))
    (b₁ b₂ : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1)) :
    let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
    let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1; let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
    let p_π : B_b →+* R_z := (πΩ.toHom.stalkMap z.1).hom
    let δ_D (x : B_b) : PowerSeries Ω := Φ₀ (r_ext * p_π (deriv_u x)) + psCoeffT₁ Ω (Φ_D_1 x)
    δ_D (b₁ * b₂) = Φ₀ (p_π b₁) * δ_D b₂ + Φ₀ (p_π b₂) * δ_D b₁ := by
  intro Ω πΩ R_z B_b p_π δ_D
  let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
  dsimp only [δ_D]
  rw [hderiv_u_def (b₁ * b₂), hderiv_u_def b₁, hderiv_u_def b₂, (KaehlerDifferential.D Ω B_b).leibniz b₁ b₂,
    map_add, LinearEquiv.map_smul, LinearEquiv.map_smul, smul_eq_mul, smul_eq_mul,
    map_mul Φ_D_1, psCoeffT₁_mul, aug_Φ_D_1, aug_Φ_D_1]
  rw [mul_add_comm_left]; simp only [map_add, map_mul]; ring

set_option backward.isDefEq.respectTransparency false in
private lemma firstOrder_stalk_derivation_finish (π : CurveCover K C D) (z : ramSupport π)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K))
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1)
    {e : ℕ} {lam mu : AlgebraicClosure K} {g₂ : PowerSeries (AlgebraicClosure K)} {H : PowerSeries (PowerSeries (AlgebraicClosure K))}
    (Φ_D_1 : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) →+* PowerSeries (TruncPoly (AlgebraicClosure K) 1))
    (aug_Φ_D_1 : ∀ b, PowerSeries.map (TruncPoly.aug (k := AlgebraicClosure K) 1).toRingHom (Φ_D_1 b) = Φ₀ (((CurveCover.baseChange (AlgebraicClosure K) π).toHom.stalkMap z.1).hom b))
    (hΦ_D_1_u : Φ_D_1 (ramChartGerm π z) = (deformationSeries e lam mu g₂ H).map (truncToTruncPoly (AlgebraicClosure K) 1).toRingHom)
    (h_Φ_D_1_alg :
      let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
      let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
      let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
      ∀ cc : Ω, Φ_D_1 (algebraMap Ω B_b cc) = PowerSeries.C (algebraMap Ω (TruncPoly Ω 1) cc))
    (u_d : ((D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1))ˣ)
    (deriv_u : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) → (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1))
    (hderiv_u_def :
      let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
      let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
      let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
      let e_KD := (smoothCurve_stalk_kaehlerEquivSelf (D.baseChange Ω) (πΩ.toHom.base z.1)).some
      ∀ b, deriv_u b = ((u_d⁻¹ : B_bˣ) : B_b) * e_KD (KaehlerDifferential.D Ω B_b b))
    (hderiv_u_chart : deriv_u (ramChartGerm π z) = 1)
    (η_K : C.toScheme.presheaf.stalk (ptZ_K C π z) → PowerSeries (AlgebraicClosure K))
    (hηK_add : ∀ x₁ x₂, η_K (x₁ + x₂) = η_K x₁ + η_K x₂)
    (hηK_mul : ∀ x₁ x₂, η_K (x₁ * x₂) = Φ₀ (((bcProj C).stalkMap z.1).hom x₁) * η_K x₂ + Φ₀ (((bcProj C).stalkMap z.1).hom x₂) * η_K x₁)
    (h_DK_raw :
      let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
      let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
      let p_π : B_b →+* (C.baseChange Ω).toScheme.presheaf.stalk z.1 := (πΩ.toHom.stalkMap z.1).hom
      let D_K := D.toScheme.presheaf.stalk ((bcProj D).base (πΩ.toHom.base z.1)); let p_D : D_K →+* B_b := ((bcProj D).stalkMap (πΩ.toHom.base z.1)).hom
      let δ_D (b : B_b) : PowerSeries Ω := Φ₀ (r_ext * p_π (deriv_u b)) + psCoeffT₁ Ω (Φ_D_1 b)
      let hb_eq : π.toHom.base (ptZ_K C π z) = (bcProj D).base (πΩ.toHom.base z.1) := congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base z.1) (isPullback_baseChangeCover Ω π).w
      ∀ (V_D : D.toScheme.Opens) (hy_D : (bcProj D).base (πΩ.toHom.base z.1) ∈ V_D) (d : Γ(D.toScheme, V_D)),
        let d_C : C.toScheme.presheaf.stalk (ptZ_K C π z) := (π.toHom.stalkMap (ptZ_K C π z)).hom ((D.toScheme.presheaf.germ V_D (π.toHom.base (ptZ_K C π z)) (hb_eq.symm ▸ hy_D)).hom d)
        η_K d_C = δ_D (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d))) :
    let Ω := AlgebraicClosure K
    let πΩ := CurveCover.baseChange Ω π
    ∃ (d : (C.baseChange Ω).toScheme.presheaf.stalk z.1 →+ PowerSeries Ω),
      (∀ x y, d (x * y) = Φ₀ x * d y + Φ₀ y * d x) ∧
      (∀ x (n : ℕ), d (x ^ n) = (n : PowerSeries Ω) * (Φ₀ x ^ (n - 1) * d x)) ∧
      d ((πΩ.toHom.stalkMap z.1).hom (ramChartGerm π z)) =
        Φ₀ r_ext + psCoeffT₁ Ω ((deformationSeries e lam mu g₂ H).map (truncToTruncPoly Ω 1).toRingHom) := by
  intro Ω πΩ
  let hzΩ := ne_genericPoint_of_mem_ramificationSupportFinset πΩ z.2
  have hyΩ := curveCover_map_ne_genericPoint πΩ hzΩ
  let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1; let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
  let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1; let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
  let _ := schemeStalkAlgebra πΩ.toHom z.1; let _ := smoothCurve_stalkScalarTower πΩ z.1
  let C_K := C.toScheme.presheaf.stalk (ptZ_K C π z); let p_C : C_K →+* R_z := ((bcProj C).stalkMap z.1).hom
  let p_π : B_b →+* R_z := (πΩ.toHom.stalkMap z.1).hom
  let δ_D (b : B_b) : PowerSeries Ω := Φ₀ (r_ext * p_π (deriv_u b)) + psCoeffT₁ Ω (Φ_D_1 b)
  let D_K := D.toScheme.presheaf.stalk ((bcProj D).base (πΩ.toHom.base z.1)); let p_D : D_K →+* B_b := ((bcProj D).stalkMap (πΩ.toHom.base z.1)).hom
  have hb_eq : π.toHom.base (ptZ_K C π z) = (bcProj D).base (πΩ.toHom.base z.1) := congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base z.1) (isPullback_baseChangeCover Ω π).w
  let _ : Algebra B_b (PowerSeries Ω) := (Φ₀.comp p_π).toAlgebra
  let _ : IsScalarTower Ω B_b (PowerSeries Ω) := IsScalarTower.of_algebraMap_eq fun cc => by
    change algebraMap Ω (PowerSeries Ω) cc = Φ₀ (p_π (algebraMap Ω B_b cc))
    rw [show p_π (algebraMap Ω B_b cc) = algebraMap Ω R_z cc from (IsScalarTower.algebraMap_apply Ω B_b R_z cc).symm, hΦ₀_alg]; rfl
  let _ : Algebra K D_K := smoothCurveStalkAlgebra D ((bcProj D).base (πΩ.toHom.base z.1)); let _ : Algebra D_K B_b := p_D.toAlgebra; let _ : Algebra D_K (PowerSeries Ω) := ((Φ₀.comp p_π).comp p_D).toAlgebra; let _ : IsScalarTower D_K B_b (PowerSeries Ω) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra K B_b := ((algebraMap Ω B_b).comp (algebraMap K Ω)).toAlgebra; let _ : IsScalarTower K Ω B_b := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower K D_K B_b := IsScalarTower.of_algebraMap_eq fun cc => by
    change ((algebraMap Ω B_b).comp (algebraMap K Ω)) cc = p_D ((smoothCurveStalkAlgebra D _).algebraMap cc)
    exact (bcProj_stalkMap_algebraMap D (πΩ.toHom.base z.1) cc).symm
  let _ : IsScalarTower K D_K (PowerSeries Ω) := IsScalarTower.of_algebraMap_eq fun cc => by
    change algebraMap K (PowerSeries Ω) cc = Φ₀ (p_π (p_D ((smoothCurveStalkAlgebra D _).algebraMap cc)))
    rw [bcProj_stalkMap_algebraMap D (πΩ.toHom.base z.1) cc,
      show p_π (algebraMap Ω B_b (algebraMap K Ω cc)) = algebraMap Ω R_z (algebraMap K Ω cc) from (IsScalarTower.algebraMap_apply Ω B_b R_z _).symm,
      hΦ₀_alg, IsScalarTower.algebraMap_apply K Ω (PowerSeries Ω) cc, PowerSeries.algebraMap_eq]
  let _ : Algebra R_z (PowerSeries Ω) := Φ₀.toAlgebra; let _ : IsScalarTower Ω R_z (PowerSeries Ω) := IsScalarTower.of_algebraMap_eq fun cc => (hΦ₀_alg cc).symm; let _ : IsScalarTower B_b R_z (PowerSeries Ω) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let d_B_RHS : Derivation Ω B_b (PowerSeries Ω) :=
    { toFun := δ_D
      map_add' := fun b₁ b₂ => by dsimp only [δ_D]; rw [hderiv_u_def, hderiv_u_def, hderiv_u_def, map_add, map_add, mul_add, map_add, mul_add, map_add, map_add, map_add]; ring
      map_smul' := fun cc b => by
        rw [RingHom.id_apply]
        exact firstOrder_d_B_RHS_smul π z Φ₀ hΦ₀_alg r_ext Φ_D_1 h_Φ_D_1_alg u_d deriv_u hderiv_u_def cc b
      map_one_eq_zero' := by
        change Φ₀ (r_ext * p_π (deriv_u 1)) + psCoeffT₁ Ω (Φ_D_1 1) = 0
        rw [hderiv_u_def, (KaehlerDifferential.D Ω B_b).map_one_eq_zero, map_zero, mul_zero, map_zero, mul_zero, map_zero, map_one,
          show (1 : PowerSeries (TruncPoly Ω 1)) = PowerSeries.map (algebraMap Ω (TruncPoly Ω 1)) 1 from (map_one _).symm, psCoeffT₁_map_algebraMap, add_zero]
      leibniz' := fun b₁ b₂ => by
        change δ_D (b₁ * b₂) = Φ₀ (p_π b₁) * δ_D b₂ + Φ₀ (p_π b₂) * δ_D b₁
        exact firstOrder_d_B_RHS_leibniz π z Φ₀ r_ext Φ_D_1 aug_Φ_D_1 u_d deriv_u hderiv_u_def b₁ b₂ }
  have hηK_k : ∀ a : K, η_K ((smoothCurveStalkAlgebra C (ptZ_K C π z)).algebraMap a) = 0 := fun a => by
    let d_top : Γ(D.toScheme, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ D.str.appLE ⊤ ⊤ le_top).hom a
    have h_c : (π.toHom.stalkMap (ptZ_K C π z)).hom ((D.toScheme.presheaf.germ ⊤ _ (hb_eq.symm ▸ Set.mem_univ _)).hom d_top) = (smoothCurveStalkAlgebra C (ptZ_K C π z)).algebraMap a := by
      let _ : Algebra K (D.toScheme.presheaf.stalk (π.toHom.base (ptZ_K C π z))) := smoothCurveStalkAlgebra D (π.toHom.base (ptZ_K C π z)); let _ := schemeStalkAlgebra π.toHom (ptZ_K C π z); let _ := smoothCurve_stalkScalarTower π (ptZ_K C π z); let _ : Algebra K C_K := smoothCurveStalkAlgebra C (ptZ_K C π z)
      have hd : (D.toScheme.presheaf.germ ⊤ (π.toHom.base (ptZ_K C π z)) (hb_eq.symm ▸ Set.mem_univ _)).hom d_top = (smoothCurveStalkAlgebra D (π.toHom.base (ptZ_K C π z))).algebraMap a :=
        (by change _ = ((Scheme.ΓSpecIso (.of K)).inv ≫ D.str.appLE ⊤ ⊤ le_top ≫ D.toScheme.presheaf.Γgerm _).hom a; exact (smoothCurve_appLE_top_germ D (Set.mem_univ _) a).symm)
      rw [hd]; exact (IsScalarTower.algebraMap_apply K (D.toScheme.presheaf.stalk (π.toHom.base (ptZ_K C π z))) C_K a).symm
    have h_b : p_D ((D.toScheme.presheaf.germ ⊤ _ (Set.mem_univ _)).hom d_top) = algebraMap Ω B_b (algebraMap K Ω a) := by
      have hd : (D.toScheme.presheaf.germ ⊤ ((bcProj D).base (πΩ.toHom.base z.1)) (Set.mem_univ _)).hom d_top = (smoothCurveStalkAlgebra D _).algebraMap a :=
        (by change _ = ((Scheme.ΓSpecIso (.of K)).inv ≫ D.str.appLE ⊤ ⊤ le_top ≫ D.toScheme.presheaf.Γgerm _).hom a; exact (smoothCurve_appLE_top_germ D (Set.mem_univ _) a).symm)
      rw [hd]; exact bcProj_stalkMap_algebraMap D (πΩ.toHom.base z.1) a
    have hraw := h_DK_raw ⊤ (Set.mem_univ _) d_top; dsimp only at hraw; rw [h_c, h_b] at hraw; exact hraw.trans (d_B_RHS.map_algebraMap (algebraMap K Ω a))
  have h_ext_C := firstOrder_C_derivation_extend π z Φ₀ hΦ₀_alg η_K hηK_add hηK_mul hηK_k
  obtain ⟨d_Ω, hd_Ω⟩ := h_ext_C
  let d_B_LHS : Derivation Ω B_b (PowerSeries Ω) :=
    { toFun := fun b => d_Ω (p_π b), map_add' := fun b₁ b₂ => by rw [map_add, map_add]
      map_smul' := fun cc b => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul,
          show p_π (algebraMap Ω B_b cc) = algebraMap Ω R_z cc from (IsScalarTower.algebraMap_apply Ω B_b R_z cc).symm,
          ← Algebra.smul_def]
        exact d_Ω.map_smul cc (p_π b)
      map_one_eq_zero' := by change d_Ω (p_π 1) = 0; rw [map_one, d_Ω.map_one_eq_zero]
      leibniz' := fun b₁ b₂ => by
        change d_Ω (p_π (b₁ * b₂)) = Φ₀ (p_π b₁) * d_Ω (p_π b₂) + Φ₀ (p_π b₂) * d_Ω (p_π b₁)
        rw [map_mul, d_Ω.leibniz]; simp only [Algebra.smul_def]; rfl }
  have h_eq_B : ∀ b : B_b, d_Ω (p_π b) = δ_D b :=
    derivation_eq_of_baseChange_bijective (kaehler_baseChange_bijective_at D (πΩ.toHom.base z.1)) d_B_LHS d_B_RHS fun d_K => by
      obtain ⟨V_D, hy_D, d, rfl⟩ := exists_germ_eq D.toScheme.presheaf d_K
      have hraw := h_DK_raw V_D hy_D d; dsimp only at hraw
      change d_Ω (p_π (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d))) = δ_D (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d))
      dsimp only [δ_D]; rw [← hraw, baseChange_cover_stalkMap_germ π z V_D hy_D d]; exact hd_Ω _
  have hmain := h_eq_B (ramChartGerm π z); dsimp only [δ_D] at hmain; rw [hderiv_u_chart, map_one, mul_one, hΦ_D_1_u] at hmain
  have hsmul : ∀ (r : R_z) (m : PowerSeries Ω), r • m = Φ₀ r * m := fun r m => Algebra.smul_def r m
  exact ⟨d_Ω.toAddMonoidHom, fun x y => by change d_Ω (x * y) = _; rw [d_Ω.leibniz, hsmul, hsmul]; rfl,
    fun x n => by change d_Ω (x ^ n) = _; rw [d_Ω.leibniz_pow x n, nsmul_eq_mul, hsmul, map_pow]; rfl, hmain⟩

set_option backward.isDefEq.respectTransparency false in
private lemma firstOrder_hf_iso (π : CurveCover K C D) (z : ramSupport π)
    (h_inv_pt : (trivIso π).inv.base (ptX_K π z) = ptZ_K C π z)
    (x : C.toScheme.presheaf.stalk (ptZ_K C π z)) :
    let Ω := AlgebraicClosure K
    let f_XtoRz : ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z)) →+*
        (C.baseChange Ω).toScheme.presheaf.stalk z.1 :=
      ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    let iso_CtoX : C.toScheme.presheaf.stalk (ptZ_K C π z) →+*
        ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z)) :=
      ((C.toScheme.presheaf.stalkCongr (.of_eq h_inv_pt.symm)).hom ≫ (trivIso π).inv.stalkMap (ptX_K π z)).hom
    f_XtoRz (iso_CtoX x) = ((bcProj C).stalkMap z.1).hom x := by
  intro Ω f_XtoRz iso_CtoX
  exact congrArg ((bcProj C).stalkMap z.1).hom (iso_stalkMap_inv_hom_apply (trivIso π) (ptZ_K C π z) h_inv_pt x)

set_option backward.isDefEq.respectTransparency false in
private lemma firstOrder_h_DK_raw (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    (z : ramSupport π) (c : LocalFormalChart π 𝒟_inf z) (hzW : (redToBaseCΩ π 𝒟_inf).base z.1 ∈ c.W)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (hΦ₀_comp : ∀ s : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, c.W),
      Φ₀ (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hzW).hom (((redToBaseCΩ π 𝒟_inf).appLE c.W ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ c.W) le_rfl).hom s)) =
        (c.Φ_C s).map (powerSeriesAug (AlgebraicClosure K)).toRingHom)
    {r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1}
    (θ : (stalkTotXΩ π z).obj (trivSeqComp π).X₂ ⟶ ModuleCat.of ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1) ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1))
    (hθ : conormalδ π z (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution.toAlgebraExtension - conormalδ π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))).toSolution.toAlgebraExtension =
      r_ext • ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z) + (stalkTotXΩ π z).map (trivSeqComp π).f ≫ θ)
    (hinj_f : Function.Injective (ramShortComplex π z).f.hom)
    (htau_pt : (tauInf π 𝒟_inf z c).base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) = (redToBaseCΩ π 𝒟_inf).base z.1)
    (hb_cov_pt : (covToBaseDΩ π 𝒟_inf).base ((redToBaseCΩ π 𝒟_inf).base z.1) = (CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1)
    (Φ_D_1 : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) →+* PowerSeries (TruncPoly (AlgebraicClosure K) 1))
    (hΦ_D_1_cov :
      let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π; let C_psΩ := (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme; let D_Ω := (D.baseChange Ω).toScheme; let τ_inf := tauInf π 𝒟_inf z c
      ∀ (V : D_Ω.Opens) (hxV : πΩ.toHom.base z.1 ∈ V) (s : Γ(D_Ω, V)),
        Φ_D_1 ((D_Ω.presheaf.germ V (πΩ.toHom.base z.1) hxV).hom s) = (Scheme.stalkClosedPointTo τ_inf).hom ((C_psΩ.presheaf.germ (covToBaseDΩ π 𝒟_inf ⁻¹ᵁ V) (τ_inf.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly Ω 1))))
          (by change (covToBaseDΩ π 𝒟_inf).base (τ_inf.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly Ω 1)))) ∈ V; rw [htau_pt, hb_cov_pt]; exact hxV)).hom (((covToBaseDΩ π 𝒟_inf).app V).hom s)))
    (deriv_u : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) → (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1))
    (hderiv_u_spec :
      let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π; let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
      let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
      ∀ b : B_b, KaehlerDifferential.D Ω B_b b = deriv_u b • KaehlerDifferential.D Ω B_b (ramChartGerm π z)) :
    let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
    let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1; let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
    let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf; let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z))
    let C_K := C.toScheme.presheaf.stalk (ptZ_K C π z)
    let j₁ := mkFirstOrderTestJet₁ π z 𝒟_inf hcompat1 c hzW Φ₀ hΦ₀_alg hΦ₀_comp
    let j₀ := mkFirstOrderTestJet₀ π z Φ₀ hΦ₀_alg
    let h_inv_pt : (trivIso π).inv.base (ptX_K π z) = ptZ_K C π z := congrArg (fun f : C.toScheme ⟶ C.toScheme => f.base (ptZ_K C π z)) (Iso.hom_inv_id (trivIso π))
    let iso_CtoX : C_K →+* B_X := ((C.toScheme.presheaf.stalkCongr (.of_eq h_inv_pt.symm)).hom ≫ (trivIso π).inv.stalkMap (ptX_K π z)).hom
    let η_K (x : C_K) : PowerSeries Ω := psCoeffT₁ Ω (liftValB π z j₁.σ j₁.hpt (iso_CtoX x)) - psCoeffT₁ Ω (liftValB π z j₀.σ j₀.hpt (iso_CtoX x)) - Φ₀ (θ.hom (tdX₂B π z (iso_CtoX x)))
    let p_π : B_b →+* R_z := (πΩ.toHom.stalkMap z.1).hom
    let D_K := D.toScheme.presheaf.stalk ((bcProj D).base (πΩ.toHom.base z.1)); let p_D : D_K →+* B_b := ((bcProj D).stalkMap (πΩ.toHom.base z.1)).hom
    let δ_D (b : B_b) : PowerSeries Ω := Φ₀ (r_ext * p_π (deriv_u b)) + psCoeffT₁ Ω (Φ_D_1 b)
    let hb_eq : π.toHom.base (ptZ_K C π z) = (bcProj D).base (πΩ.toHom.base z.1) := congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base z.1) (isPullback_baseChangeCover Ω π).w
    ∀ (V_D : D.toScheme.Opens) (hy_D : (bcProj D).base (πΩ.toHom.base z.1) ∈ V_D) (d : Γ(D.toScheme, V_D)),
      let d_C : C_K := (π.toHom.stalkMap (ptZ_K C π z)).hom ((D.toScheme.presheaf.germ V_D (π.toHom.base (ptZ_K C π z)) (hb_eq.symm ▸ hy_D)).hom d)
      η_K d_C = δ_D (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d)) := by
  intro Ω πΩ R_z B_b B_tot B_X C_K j₁ j₀ h_inv_pt iso_CtoX η_K p_π D_K p_D δ_D hb_eq V_D hy_D d d_C
  let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1; let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
  let _ := schemeStalkAlgebra πΩ.toHom z.1; let _ := smoothCurve_stalkScalarTower πΩ z.1
  let PS_Ω1 := PowerSeries (TruncPoly Ω 1)
  let _ : IsLocalHom (TruncPoly.aug (k := Ω) 1).toRingHom := ⟨fun _ h => TruncPoly.isUnit_of_aug_ne_zero 1 _ h.ne_zero⟩
  let _ : IsLocalHom (algebraMap Ω (TruncPoly Ω 1)) := inferInstance
  let _ : IsLocalHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1))) := isLocalHom_powerSeriesMap_of_isLocalHom _
  let _ : IsLocalHom (CommRingCat.ofHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1)))).hom := isLocalHom_powerSeriesMap_of_isLocalHom _
  let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds (ptX_K π z))) := Classical.decEq _
  let L₁ := liftFromCompat₁ π 𝒟_inf hcompat1; let L₀ := zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))
  let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
  let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
  let f_XtoRz : B_X →+* R_z := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  let p_C : C_K →+* R_z := ((bcProj C).stalkMap z.1).hom
  let τ_inf := tauInf π 𝒟_inf z c
  have hpv : ∀ (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (s : B_tot.obj.obj (op U)),
      (P_can.hom.app (op U)).hom ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s) = s := fun U s =>
    presMap_var_apply R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _) U s
  have hf_iso : ∀ x : C_K, f_XtoRz (iso_CtoX x) = p_C x := firstOrder_hf_iso π z h_inv_pt
  let pD1 := Deformation.constCurveToCurve D (TruncPoly K 1); let g := trivH₀ π ≫ trivJ₀ K D
  let V₁ := pD1 ⁻¹ᵁ V_D; let U₁ : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier := (Opens.map g.hom.base).obj V₁; let s₁ : Γ((constCurve D (TruncPoly K 1)).toScheme, V₁) := (pD1.app V_D).hom d
  let u₁ : R₂.obj.obj (op U₁) := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).unit.app (constCurve D (TruncPoly K 1)).toScheme.sheaf |>.hom.app (op V₁)).hom s₁
  obtain ⟨hx_pt, h_b_eq⟩ := firstOrder_h_DK_b_eq π z V_D hy_D d
  have h_sigma0 := firstOrder_h_DK_sigma0 π z Φ₀ hΦ₀_alg V_D hy_D d hx_pt
  have h_sigma1 := firstOrder_h_DK_sigma1 π 𝒟_inf hcompat1 z c hzW Φ₀ hΦ₀_alg hΦ₀_comp htau_pt hb_cov_pt Φ_D_1 hΦ_D_1_cov V_D hy_D d hx_pt
  let s_P : kernelIdeal P_can.hom (op U₁) := ⟨(freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U₁) ((a₂.hom.app (op U₁)).hom u₁) - ((presCoeff R₂ (underlyingPresheaf J B_tot)).hom.app (op U₁)).hom u₁,
    by have hcd : (P_can.hom.app (op U₁)).hom (((presCoeff R₂ (underlyingPresheaf J B_tot)).hom.app (op U₁)).hom u₁) = (a₂.hom.app (op U₁)).hom u₁ :=
         presMap_coeff_apply R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _) U₁ u₁
       change (P_can.hom.app (op U₁)).hom _ = 0; rw [map_sub, hpv, hcd, sub_self]⟩
  obtain ⟨hev, hlu⟩ := eval_conormal_diff_sec π z 𝒟_inf hcompat1 θ hθ Φ₀ j₁ j₀ U₁ hx_pt s_P
  have hm_sp : (modGerm (trivSeqComp π).X₂ U₁ (ptX_K π z) hx_pt).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U₁) s_P.1) =
      (modGerm (trivSeqComp π).X₂ U₁ (ptX_K π z) hx_pt).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U₁) ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U₁) ((a₂.hom.app (op U₁)).hom u₁))) :=
    presSeq_modGerm_td_var_sub_coeff R₂ B_tot a₂ (ptX_K π z) U₁ hx_pt u₁
  have hp_pi : p_π (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d)) = p_C d_C :=
    baseChange_cover_stalkMap_germ π z V_D hy_D d
  have hl_eq : ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z).hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₁ U₁ (ptX_K π z) hx_pt).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U₁) s_P))) =
      p_π (deriv_u (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d))) := by
    apply hinj_f
    have hstep1 : (ramShortComplex π z).f.hom (((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z).hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₁ U₁ (ptX_K π z) hx_pt).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U₁) s_P)))) =
        KaehlerDifferential.D Ω R_z (p_π (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d))) :=
      hlu.trans <| (congrArg (L_u_comp π z).hom (congrArg (unitXΩ π z _) hm_sp)).trans <|
        (L_u_comp_td_var π z U₁ hx_pt _).trans <|
          congrArg (KaehlerDifferential.D Ω R_z) ((congrArg f_XtoRz h_b_eq).trans ((hf_iso d_C).trans hp_pi.symm))
    have hmap := congrArg (KaehlerDifferential.map Ω Ω B_b R_z) (hderiv_u_spec (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d)))
    rw [KaehlerDifferential.map_D, (KaehlerDifferential.map Ω Ω B_b R_z).map_smul, ← IsScalarTower.algebraMap_smul R_z, KaehlerDifferential.map_D] at hmap
    have hf_ram : (ramShortComplex π z).f.hom (p_π (deriv_u (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d)))) =
        algebraMap B_b R_z (deriv_u (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d))) • KaehlerDifferential.D Ω R_z (algebraMap B_b R_z (ramChartGerm π z)) := rfl
    exact hstep1.trans (hmap.trans hf_ram.symm)
  have h_lhs1 : psCoeffT₁ Ω (freeLiftPhi j₁.σ j₁.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U₁ (ptX_K π z) hx_pt).hom s_P.1)) =
      psCoeffT₁ Ω (liftValB π z j₁.σ j₁.hpt (iso_CtoX d_C)) - psCoeffT₁ Ω (Φ_D_1 (p_D ((D.toScheme.presheaf.germ V_D _ hy_D).hom d))) :=
    firstOrder_h_DK_freeLift_sub π z Φ₀ j₁ U₁ hx_pt u₁ h_b_eq (congrArg (psCoeffT₁ Ω) h_sigma1)
  have h_lhs0 : psCoeffT₁ Ω (freeLiftPhi j₀.σ j₀.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U₁ (ptX_K π z) hx_pt).hom s_P.1)) =
      psCoeffT₁ Ω (liftValB π z j₀.σ j₀.hpt (iso_CtoX d_C)) :=
    (firstOrder_h_DK_freeLift_sub π z Φ₀ j₀ U₁ hx_pt u₁ h_b_eq h_sigma0).trans (sub_zero _)
  have h_rhs : Φ₀ (θ.hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U₁ (ptX_K π z) hx_pt).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U₁) s_P.1)))) =
      Φ₀ (θ.hom (tdX₂B π z (iso_CtoX d_C))) :=
    congrArg (fun x => Φ₀ (θ.hom x)) ((congrArg (unitXΩ π z _) hm_sp).trans ((tdX₂_germ_eq π z U₁ hx_pt _).trans (congrArg (tdX₂B π z) h_b_eq)))
  have hev' := eval_lu_eq_sub Φ₀ hev h_lhs1 h_lhs0 hl_eq h_rhs
  dsimp only [η_K, δ_D]; exact ring_dk_raw hev'

set_option backward.isDefEq.respectTransparency false in
/-- Derivation `Ω_{R_z/Ω} → PowerSeries Ω` extracting first-order formal chart data from `hθ`. -/
lemma firstOrder_stalk_derivation (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    (z : ramSupport π) (c : LocalFormalChart π 𝒟_inf z) (hzW : (redToBaseCΩ π 𝒟_inf).base z.1 ∈ c.W)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (hΦ₀_comp : ∀ s : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, c.W),
      Φ₀ (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hzW).hom (((redToBaseCΩ π 𝒟_inf).appLE c.W ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ c.W) le_rfl).hom s)) =
        (c.Φ_C s).map (powerSeriesAug (AlgebraicClosure K)).toRingHom)
    {r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1}
    (θ : (stalkTotXΩ π z).obj (trivSeqComp π).X₂ ⟶ ModuleCat.of ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1) ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1))
    (hθ : conormalδ π z (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution.toAlgebraExtension - conormalδ π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))).toSolution.toAlgebraExtension =
      r_ext • ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z) + (stalkTotXΩ π z).map (trivSeqComp π).f ≫ θ) :
    let Ω := AlgebraicClosure K
    let πΩ := CurveCover.baseChange Ω π
    let e := ramificationIdxAt πΩ z.1 (ne_genericPoint_of_mem_ramificationSupportFinset πΩ z.2)
    ∃ (d : (C.baseChange Ω).toScheme.presheaf.stalk z.1 →+ PowerSeries Ω),
      (∀ x y, d (x * y) = Φ₀ x * d y + Φ₀ y * d x) ∧
      (∀ x (n : ℕ), d (x ^ n) = (n : PowerSeries Ω) * (Φ₀ x ^ (n - 1) * d x)) ∧
      d ((πΩ.toHom.stalkMap z.1).hom (ramChartGerm π z)) =
        Φ₀ r_ext + psCoeffT₁ Ω ((deformationSeries e c.lam_val c.mu_val c.g₂ c.H).map (truncToTruncPoly Ω 1).toRingHom) := by
  intro Ω πΩ e
  let hzΩ := ne_genericPoint_of_mem_ramificationSupportFinset πΩ z.2
  have hyΩ := curveCover_map_ne_genericPoint πΩ hzΩ
  have hresD := smoothCurve_residueFieldBijective_of_stalkAlgebra (D.baseChange Ω) hyΩ
  let _ : IsDiscreteValuationRing ((C.baseChange Ω).toScheme.presheaf.stalk z.1) := isDiscreteValuationRing_stalk_of_ne_genericPoint (C.baseChange Ω) hzΩ
  let _ : IsDiscreteValuationRing ((D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)) := isDiscreteValuationRing_stalk_of_ne_genericPoint (D.baseChange Ω) hyΩ
  let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1; let B_b := (D.baseChange Ω).toScheme.presheaf.stalk (πΩ.toHom.base z.1)
  let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1; let _ := smoothCurveStalkAlgebra (D.baseChange Ω) (πΩ.toHom.base z.1)
  let _ := schemeStalkAlgebra πΩ.toHom z.1; let _ := smoothCurve_stalkScalarTower πΩ z.1
  let PS_Ω1 := PowerSeries (TruncPoly Ω 1); let aug_ps_hom := PowerSeries.map (TruncPoly.aug (k := Ω) 1).toRingHom
  let _ : IsLocalHom (TruncPoly.aug (k := Ω) 1).toRingHom := ⟨fun _ h => TruncPoly.isUnit_of_aug_ne_zero 1 _ h.ne_zero⟩
  let _ : IsLocalHom (algebraMap Ω (TruncPoly Ω 1)) := inferInstance
  let _ : IsLocalHom aug_ps_hom := isLocalHom_powerSeriesMap_of_isLocalHom _
  let _ : IsLocalHom (CommRingCat.ofHom aug_ps_hom).hom := isLocalHom_powerSeriesMap_of_isLocalHom _
  let _ : IsLocalHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1))) := isLocalHom_powerSeriesMap_of_isLocalHom _
  let _ : IsLocalHom (CommRingCat.ofHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1)))).hom := isLocalHom_powerSeriesMap_of_isLocalHom _
  let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds (ptX_K π z))) := Classical.decEq _
  let aug_ps : Spec (.of (PowerSeries Ω)) ⟶ Spec (.of PS_Ω1) := Spec.map (CommRingCat.ofHom aug_ps_hom)
  let j₁ := mkFirstOrderTestJet₁ π z 𝒟_inf hcompat1 c hzW Φ₀ hΦ₀_alg hΦ₀_comp
  let j₀ := mkFirstOrderTestJet₀ π z Φ₀ hΦ₀_alg
  let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
  let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z))
  let f_XtoRz : B_X →+* R_z := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  have hinj_f := ramShortComplex_f_inj π z c.varpi c.hvarpi
  let η_X (b : B_X) : PowerSeries Ω := psCoeffT₁ Ω (liftValB π z j₁.σ j₁.hpt b) - psCoeffT₁ Ω (liftValB π z j₀.σ j₀.hpt b) - Φ₀ (θ.hom (tdX₂B π z b))
  let C_K := C.toScheme.presheaf.stalk (ptZ_K C π z); let p_C : C_K →+* R_z := ((bcProj C).stalkMap z.1).hom
  have h_inv_pt : (trivIso π).inv.base (ptX_K π z) = ptZ_K C π z := congrArg (fun f : C.toScheme ⟶ C.toScheme => f.base (ptZ_K C π z)) (Iso.hom_inv_id (trivIso π))
  let iso_CtoX : C_K →+* B_X := ((C.toScheme.presheaf.stalkCongr (.of_eq h_inv_pt.symm)).hom ≫ (trivIso π).inv.stalkMap (ptX_K π z)).hom
  have hf_iso : ∀ x : C_K, f_XtoRz (iso_CtoX x) = p_C x := firstOrder_hf_iso π z h_inv_pt
  let η_K (x : C_K) : PowerSeries Ω := η_X (iso_CtoX x)
  have hηK_add : ∀ x₁ x₂ : C_K, η_K (x₁ + x₂) = η_K x₁ + η_K x₂ := fun x₁ x₂ => by
    dsimp only [η_K]; rw [map_add]; exact firstOrder_eta_add π z 𝒟_inf hcompat1 θ hθ Φ₀ j₁ j₀ hinj_f (iso_CtoX x₁) (iso_CtoX x₂)
  have hηK_mul : ∀ x₁ x₂ : C_K, η_K (x₁ * x₂) = Φ₀ (p_C x₁) * η_K x₂ + Φ₀ (p_C x₂) * η_K x₁ := fun x₁ x₂ => by
    dsimp only [η_K]; rw [map_mul]
    exact (firstOrder_eta_mul π z 𝒟_inf hcompat1 θ hθ Φ₀ j₁ j₀ hinj_f (iso_CtoX x₁) (iso_CtoX x₂)).trans (by rw [hf_iso, hf_iso])
  let C_psΩ := (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme; let D_Ω := (D.baseChange Ω).toScheme; let x_ps := (redToBaseCΩ π 𝒟_inf).base z.1
  let τ_inf := tauInf π 𝒟_inf z c; let Φ_C_1 : Γ(C_psΩ, c.W) →+* PS_Ω1 := (PowerSeries.map (truncToTruncPoly Ω 1).toRingHom).comp c.Φ_C
  have haug_τ := tauInf_haug π 𝒟_inf z c hzW Φ₀ hΦ₀_comp
  have htau_pt : τ_inf.base (IsLocalRing.closedPoint PS_Ω1) = x_ps := by
    have h1 : τ_inf.base (IsLocalRing.closedPoint PS_Ω1) = (aug_ps ≫ τ_inf).base (IsLocalRing.closedPoint (PowerSeries Ω)) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply, AlgebraicGeometry.Spec_closedPoint]
    rw [h1, haug_τ]; simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply]
    exact congrArg (redToBaseCΩ π 𝒟_inf).base
      ((congrArg ((C.baseChange Ω).toScheme.fromSpecStalk z.1).base
        (AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom Φ₀))).trans
        (C.baseChange Ω).toScheme.fromSpecStalk_closedPoint)
  have hzW_τ : τ_inf.base (IsLocalRing.closedPoint PS_Ω1) ∈ c.W := htau_pt.symm ▸ hzW
  let Φ_ps_1 : C_psΩ.presheaf.stalk x_ps →+* PS_Ω1 := ((C_psΩ.presheaf.stalkCongr (.of_eq htau_pt.symm)).hom ≫ Scheme.stalkClosedPointTo τ_inf).hom
  have hb_cov_pt : (covToBaseDΩ π 𝒟_inf).base x_ps = πΩ.toHom.base z.1 := congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D_Ω => f.base z.1) (redToBaseCΩ_cov π 𝒟_inf)
  let Φ_D_1 : B_b →+* PS_Ω1 := Φ_ps_1.comp ((D_Ω.presheaf.stalkCongr (.of_eq hb_cov_pt.symm)).hom ≫ (covToBaseDΩ π 𝒟_inf).stalkMap x_ps).hom
  have hΦ_D_1_cov : ∀ (V : D_Ω.Opens) (hxV : πΩ.toHom.base z.1 ∈ V) (s : Γ(D_Ω, V)),
      Φ_D_1 ((D_Ω.presheaf.germ V (πΩ.toHom.base z.1) hxV).hom s) = (Scheme.stalkClosedPointTo τ_inf).hom ((C_psΩ.presheaf.germ (covToBaseDΩ π 𝒟_inf ⁻¹ᵁ V) (τ_inf.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly Ω 1))))
        (by change (covToBaseDΩ π 𝒟_inf).base (τ_inf.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly Ω 1)))) ∈ V; rw [htau_pt, hb_cov_pt]; exact hxV)).hom (((covToBaseDΩ π 𝒟_inf).app V).hom s)) := fun V hxV s => by
    have h1 : ((D_Ω.presheaf.stalkCongr (.of_eq hb_cov_pt.symm)).hom ≫ (covToBaseDΩ π 𝒟_inf).stalkMap x_ps).hom ((D_Ω.presheaf.germ V (πΩ.toHom.base z.1) hxV).hom s) =
        (C_psΩ.presheaf.germ (covToBaseDΩ π 𝒟_inf ⁻¹ᵁ V) x_ps (by change (covToBaseDΩ π 𝒟_inf).base x_ps ∈ V; rw [hb_cov_pt]; exact hxV)).hom (((covToBaseDΩ π 𝒟_inf).app V).hom s) :=
      (congrArg ((covToBaseDΩ π 𝒟_inf).stalkMap x_ps).hom (by rw [stalkCongr_hom]; exact germ_stalkSpecializes_apply D_Ω.presheaf hxV _ s)).trans
        (Scheme.Hom.germ_stalkMap_apply (covToBaseDΩ π 𝒟_inf) V x_ps _ s)
    exact (congrArg Φ_ps_1 h1).trans (congrArg (Scheme.stalkClosedPointTo τ_inf).hom (by rw [stalkCongr_hom]; exact germ_stalkSpecializes_apply C_psΩ.presheaf _ _ (((covToBaseDΩ π 𝒟_inf).app V).hom s)))
  have aug_Φ_D_1 : ∀ b : B_b, aug_ps_hom (Φ_D_1 b) = Φ₀ ((πΩ.toHom.stalkMap z.1).hom b) := fun b => by
    obtain ⟨V, hxV, s, rfl⟩ := exists_germ_eq D_Ω.presheaf b
    have haug_τ' : aug_ps ≫ τ_inf =
        (Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1) ≫ redToBaseCΩ π 𝒟_inf :=
      haug_τ.trans (Category.assoc _ _ _).symm
    have hcongr_app : ∀ {f₁ f₂ : (C.baseChange Ω).toScheme ⟶ D_Ω} (h : f₁ = f₂) (hx : f₂.base z.1 ∈ V),
        ((C.baseChange Ω).toScheme.presheaf.germ (f₁ ⁻¹ᵁ V) z.1 (h ▸ hx)).hom ((f₁.app V).hom s) = ((C.baseChange Ω).toScheme.presheaf.germ (f₂ ⁻¹ᵁ V) z.1 hx).hom ((f₂.app V).hom s) := fun h hx => by subst h; rfl
    have hstep : ((C.baseChange Ω).toScheme.presheaf.germ ((redToBaseCΩ π 𝒟_inf ≫ covToBaseDΩ π 𝒟_inf) ⁻¹ᵁ V) z.1
          (by change (redToBaseCΩ π 𝒟_inf ≫ covToBaseDΩ π 𝒟_inf).base z.1 ∈ V; rw [redToBaseCΩ_cov π 𝒟_inf]; exact hxV)).hom
          (((redToBaseCΩ π 𝒟_inf ≫ covToBaseDΩ π 𝒟_inf).app V).hom s) =
        (πΩ.toHom.stalkMap z.1).hom ((D_Ω.presheaf.germ V (πΩ.toHom.base z.1) hxV).hom s) :=
      (hcongr_app (redToBaseCΩ_cov π 𝒟_inf) hxV).trans (Scheme.Hom.germ_stalkMap_apply πΩ.toHom V z.1 hxV s).symm
    have hx_aug : (Spec.map (CommRingCat.ofHom aug_ps_hom) ≫ τ_inf).base (IsLocalRing.closedPoint (PowerSeries Ω)) ∈ covToBaseDΩ π 𝒟_inf ⁻¹ᵁ V := by
      change (covToBaseDΩ π 𝒟_inf).base (τ_inf.base (aug_ps.base (IsLocalRing.closedPoint (PowerSeries Ω)))) ∈ V
      rw [AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom aug_ps_hom), htau_pt, hb_cov_pt]; exact hxV
    have hx_red : (redToBaseCΩ π 𝒟_inf).base ((Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1).base (IsLocalRing.closedPoint (PowerSeries Ω))) ∈ covToBaseDΩ π 𝒟_inf ⁻¹ᵁ V := by
      change ((Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1) ≫ redToBaseCΩ π 𝒟_inf).base (IsLocalRing.closedPoint (PowerSeries Ω)) ∈ covToBaseDΩ π 𝒟_inf ⁻¹ᵁ V
      rw [← haug_τ']; exact hx_aug
    rw [hΦ_D_1_cov V hxV s, ← stalkClosedPointTo_specMap_comp aug_ps_hom τ_inf, stalkClosedPointTo_congr haug_τ', stalkCongr_hom, germ_stalkSpecializes_apply,
      ← germ_stalkClosedPointTo_comp_congr (Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1) (redToBaseCΩ π 𝒟_inf) rfl (covToBaseDΩ π 𝒟_inf ⁻¹ᵁ V) hx_red _ _,
      ← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk]
    · exact congrArg Φ₀ hstep
    · exact hx_aug
  have hΦ_D_1_u : Φ_D_1 (ramChartGerm π z) = (deformationSeries e c.lam_val c.mu_val c.g₂ c.H).map (truncToTruncPoly Ω 1).toRingHom := by
    dsimp only [ramChartGerm]; rw [hΦ_D_1_cov (ramBranchChart π z).V (ramBranchChart π z).hbV (ramBranchChart π z).u]
    have hres : (C_psΩ.presheaf.germ (covToBaseDΩ π 𝒟_inf ⁻¹ᵁ (ramBranchChart π z).V) (τ_inf.base (IsLocalRing.closedPoint PS_Ω1)) _).hom
          (((covToBaseDΩ π 𝒟_inf).app (ramBranchChart π z).V).hom (ramBranchChart π z).u) =
        (C_psΩ.presheaf.germ c.W (τ_inf.base (IsLocalRing.closedPoint PS_Ω1)) hzW_τ).hom
          (((covToBaseDΩ π 𝒟_inf).appLE _ c.W c.hWV).hom (ramBranchChart π z).u) :=
      (germ_res_apply _ (homOfLE c.hWV) _ hzW_τ _).symm
    rw [hres]; dsimp only [τ_inf, tauInf]; rw [germ_stalkClosedPointTo_specMap_fromSpec c.hW Φ_C_1]; dsimp only [Φ_C_1]; rw [RingHom.comp_apply, c.hcov_u]
  let e_KD := (smoothCurve_stalk_kaehlerEquivSelf (D.baseChange Ω) (πΩ.toHom.base z.1)).some; obtain ⟨u_d, hu_d⟩ := Deformation.isUnit_kaehlerEquiv_irreducible hresD e_KD (ramBranchChart π z).hu_irred
  let deriv_u (b : B_b) : B_b := ((u_d⁻¹ : B_bˣ) : B_b) * e_KD (KaehlerDifferential.D Ω B_b b)
  have hderiv_u_spec : ∀ b : B_b, KaehlerDifferential.D Ω B_b b = deriv_u b • KaehlerDifferential.D Ω B_b (ramChartGerm π z) := fun b =>
    e_KD.injective (by rw [e_KD.map_smul, ← hu_d, smul_eq_mul]; dsimp only [deriv_u]; rw [mul_right_comm, Units.inv_mul, one_mul])
  have hderiv_u_chart : deriv_u (ramChartGerm π z) = 1 := by dsimp only [deriv_u]; rw [← hu_d, Units.inv_mul]
  let p_π : B_b →+* R_z := (πΩ.toHom.stalkMap z.1).hom
  have h_Φ_D_1_alg : ∀ cc : Ω, Φ_D_1 (algebraMap Ω B_b cc) = PowerSeries.C (algebraMap Ω (TruncPoly Ω 1) cc) := fun cc => by
    have ha : algebraMap Ω B_b cc = (D_Ω.presheaf.germ ⊤ (πΩ.toHom.base z.1) (Set.mem_univ _)).hom
        (((D.baseChange Ω).str.appTop).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom cc)) := by
      dsimp only [smoothCurveStalkAlgebra, RingHom.algebraMap_toAlgebra]
      rw [smoothCurve_appLE_top_germ (D.baseChange Ω) (W := ⊤) (Set.mem_univ _)]
      change (D_Ω.presheaf.germ ⊤ _ (Set.mem_univ _)).hom
          ((D_Ω.presheaf.map (homOfLE le_top).op).hom (((D.baseChange Ω).str.app ⊤).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom cc))) = _
      rw [germ_res_apply]; rfl
    rw [ha, hΦ_D_1_cov ⊤ (Set.mem_univ _)]
    have hcov_str : covToBaseDΩ π 𝒟_inf ≫ (D.baseChange Ω).str = (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω))) := by
      dsimp only [covToBaseDΩ]; rw [Category.assoc, projConstCurveBaseChangeΩ_str, ← Category.assoc, (𝒟_inf.cover.baseChange _).over]
    have hcomp_app : ((covToBaseDΩ π 𝒟_inf).app ⊤).hom (((D.baseChange Ω).str.appTop).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom cc)) =
        ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str.app ⊤).hom ((Scheme.ΓSpecIso (.of (PowerSeries Ω))).inv.hom (PowerSeries.C cc)) := by
      change ((covToBaseDΩ π 𝒟_inf).appTop).hom (((D.baseChange Ω).str.appTop).hom _) = _
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, hcov_str, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]; congr 1; rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.ΓSpecIso_inv_naturality]; rfl
    have hres_top : (C_psΩ.presheaf.germ (covToBaseDΩ π 𝒟_inf ⁻¹ᵁ ⊤) (τ_inf.base (IsLocalRing.closedPoint PS_Ω1)) (Set.mem_univ _)).hom
          (((covToBaseDΩ π 𝒟_inf).app ⊤).hom (((D.baseChange Ω).str.appTop).hom ((Scheme.ΓSpecIso (.of Ω)).inv.hom cc))) =
        (C_psΩ.presheaf.germ c.W (τ_inf.base (IsLocalRing.closedPoint PS_Ω1)) hzW_τ).hom
          (((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str.appLE ⊤ c.W le_top).hom ((Scheme.ΓSpecIso (.of (PowerSeries Ω))).inv.hom (PowerSeries.C cc))) :=
      (germ_res_apply C_psΩ.presheaf (homOfLE (fun _ _ => Set.mem_univ _ : c.W ≤ covToBaseDΩ π 𝒟_inf ⁻¹ᵁ ⊤)) (τ_inf.base (IsLocalRing.closedPoint PS_Ω1)) hzW_τ _).symm.trans
        (congrArg (C_psΩ.presheaf.germ c.W (τ_inf.base (IsLocalRing.closedPoint PS_Ω1)) hzW_τ).hom (congrArg (C_psΩ.presheaf.map (homOfLE _).op).hom hcomp_app))
    exact (congrArg (Scheme.stalkClosedPointTo τ_inf).hom hres_top).trans <| by
      dsimp only [τ_inf, tauInf]; rw [germ_stalkClosedPointTo_specMap_fromSpec c.hW Φ_C_1]; dsimp only [Φ_C_1]
      rw [RingHom.comp_apply, c.hstr (PowerSeries.C cc), PowerSeries.map_C]
      exact congrArg PowerSeries.C ((truncToTruncPoly Ω 1).commutes cc)
  have h_DK_raw := firstOrder_h_DK_raw π 𝒟_inf hcompat1 z c hzW Φ₀ hΦ₀_alg hΦ₀_comp θ hθ hinj_f htau_pt hb_cov_pt Φ_D_1 hΦ_D_1_cov deriv_u hderiv_u_spec
  exact firstOrder_stalk_derivation_finish π z Φ₀ hΦ₀_alg r_ext Φ_D_1 aug_Φ_D_1 hΦ_D_1_u h_Φ_D_1_alg u_d deriv_u (fun _ => rfl) hderiv_u_chart η_K hηK_add hηK_mul h_DK_raw

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_stalk_coeffs (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    (z : ramSupport π) (c : LocalFormalChart π 𝒟_inf z) :
    let Ω := AlgebraicClosure K; let e := ramificationIdxAt (CurveCover.baseChange Ω π) z.1 (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2)
    c.lam_val = - lamFunctional (CurveCover.baseChange Ω π) z (ramChartGerm π z) (ramBranchChart π z).hu_irred c.varpi c.hvarpi (extPullbackMap π Ω ξ₀) ∧
      (∀ he3 : 3 ≤ e, c.mu_val = - muFunctional (CurveCover.baseChange Ω π) z he3 (ramChartGerm π z) (ramBranchChart π z).hu_irred c.varpi c.hvarpi (extPullbackMap π Ω ξ₀)) := by
  intro Ω e; let πΩ := CurveCover.baseChange Ω π; let hzΩ := ne_genericPoint_of_mem_ramificationSupportFinset πΩ z.2
  have hresC := smoothCurve_residueFieldBijective_of_stalkAlgebra (C.baseChange Ω) hzΩ
  let _ : IsDiscreteValuationRing ((C.baseChange Ω).toScheme.presheaf.stalk z.1) := isDiscreteValuationRing_stalk_of_ne_genericPoint (C.baseChange Ω) hzΩ
  obtain ⟨hzW, Φ₀, hΦ₀_alg, hΦ₀_comp, hΦ₀_0, hΦ₀_1⟩ := c.hphi0_varpi
  let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let _ : Algebra Ω R_z := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  let _ : IsLocalHom Φ₀ := ⟨fun r hr => by by_contra hnu; have hm := (IsLocalRing.mem_maximalIdeal r).mpr hnu; rw [c.hvarpi.maximalIdeal_eq, Ideal.mem_span_singleton] at hm; obtain ⟨q, rfl⟩ := hm; exact (PowerSeries.isUnit_iff_constantCoeff.mp hr).ne_zero (by rw [map_mul, map_mul, hΦ₀_0, zero_mul])⟩
  let q_ext := extOneStalkEquivQuot πΩ hzΩ (ramChartGerm π z) (ramBranchChart π z).hu_irred c.varpi c.hvarpi (stalkExtDecomp πΩ (extPullbackMap π Ω ξ₀) z)
  obtain ⟨r_ext, hr_ext⟩ := Ideal.Quotient.mk_surjective q_ext
  have h_ext : (localConormalShortComplex_shortExact πΩ hzΩ (ramChartGerm π z) (ramBranchChart π z).hu_irred).extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul _ _ r_ext))) (add_zero 1) =
      stalkExtDecomp πΩ (extPullbackMap π Ω ξ₀) z := by rw [← extOneStalkEquivQuot_symm_mk πΩ hzΩ (ramChartGerm π z) (ramBranchChart π z).hu_irred c.varpi c.hvarpi r_ext, hr_ext, LinearEquiv.symm_apply_apply]
  obtain ⟨θ, hθ⟩ := firstOrder_conormal_diff_eq π z 𝒟_inf hcompat1 h_ext
  obtain ⟨d, hd_mul, hd_pow, hd_main⟩ := firstOrder_stalk_derivation π 𝒟_inf hcompat1 z c hzW Φ₀ hΦ₀_alg hΦ₀_comp θ hθ
  obtain ⟨w, hute⟩ := associated_pow_ramificationIdxAt πΩ hzΩ (ramBranchChart π z).hu_irred c.hvarpi
  have hu_eq : (πΩ.toHom.stalkMap z.1).hom (ramChartGerm π z) = (w⁻¹ : R_zˣ).1 * c.varpi ^ e := by
    calc (πΩ.toHom.stalkMap z.1).hom (ramChartGerm π z)
        = ((πΩ.toHom.stalkMap z.1).hom (ramChartGerm π z) * (w : R_z)) * (w⁻¹ : R_zˣ).1 := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = c.varpi ^ e * (w⁻¹ : R_zˣ).1 := by rw [← hute]; rfl
      _ = (w⁻¹ : R_zˣ).1 * c.varpi ^ e := mul_comm _ _
  have h2 : 2 ≤ e := ramificationIdxAt_ge_two_of_mem πΩ z; rw [hu_eq] at hd_main
  have hpow := coeff_pow_of_constantCoeff_eq_zero hΦ₀_0; have hX2 := coeff_pow_of_constantCoeff_eq_zero (PowerSeries.constantCoeff_X (R := Ω))
  have hd_prod : d ((w⁻¹ : R_zˣ).1 * c.varpi ^ e) = Φ₀ c.varpi ^ e * d (w⁻¹ : R_zˣ).1 + Φ₀ c.varpi ^ (e - 1) * (Φ₀ (w⁻¹ : R_zˣ).1 * ((e : PowerSeries Ω) * d c.varpi)) := by
    rw [hd_mul, hd_pow, map_pow]; ring
  have h_coeff0 : PowerSeries.constantCoeff (d ((w⁻¹ : R_zˣ).1 * c.varpi ^ e)) = 0 := by
    rw [hd_prod, map_add, map_mul, map_mul, hpow.1 e (by omega), hpow.1 (e - 1) (by omega), zero_mul, zero_mul, add_zero]
  have h_lhs0 : PowerSeries.constantCoeff (Φ₀ r_ext + psCoeffT₁ Ω ((deformationSeries e c.lam_val c.mu_val c.g₂ c.H).map (truncToTruncPoly Ω 1).toRingHom)) = 0 := by
    rw [← hd_main]; exact h_coeff0
  rw [map_add, psCoeffT₁_truncToTruncPoly_deformationSeries, map_add, map_add, PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, add_zero, map_mul, hX2.1 2 (by omega), zero_mul, add_zero] at h_lhs0
  have hdvr := dvr_powerSeries_coeffs hresC c.hvarpi Φ₀ hΦ₀_alg hΦ₀_0 hΦ₀_1 r_ext; have hdvrQ := dvrQuot_powerSeries_coeff_zero_and_one hresC c.hvarpi e r_ext
  have hlam_eq : PowerSeries.constantCoeff (Φ₀ r_ext) = lamFunctional πΩ z (ramChartGerm π z) (ramBranchChart π z).hu_irred c.varpi c.hvarpi (extPullbackMap π Ω ξ₀) := by
    rw [hdvr.1]
    exact (hdvrQ.1 (by omega)).symm.trans (congrArg (fun q => powerSeriesQuotCoeff Ω (by omega : 0 < e - 1) (dvrQuotEquivPowerSeriesQuot c.varpi c.hvarpi hresC (e - 1) q)) hr_ext)
  refine ⟨eq_neg_of_add_eq_zero_right (by rw [← hlam_eq]; exact h_lhs0), fun he3 => ?_⟩
  have h_coeff1 : PowerSeries.coeff 1 (d ((w⁻¹ : R_zˣ).1 * c.varpi ^ e)) = 0 := by
    rw [hd_prod, map_add, coeff_one_mul_eq_zero (hpow.1 e (by omega)) (hpow.2 e (by omega)), zero_add, coeff_one_mul_eq_zero (hpow.1 (e - 1) (by omega)) (hpow.2 (e - 1) (by omega))]
  have h_lhs1 : PowerSeries.coeff 1 (Φ₀ r_ext + psCoeffT₁ Ω ((deformationSeries e c.lam_val c.mu_val c.g₂ c.H).map (truncToTruncPoly Ω 1).toRingHom)) = 0 := by
    rw [← hd_main]; exact h_coeff1
  rw [map_add, psCoeffT₁_truncToTruncPoly_deformationSeries, map_add, map_add, PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h one_ne_zero), zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one, coeff_one_mul_eq_zero (hX2.1 2 (by omega)) (hX2.2 2 le_rfl), add_zero] at h_lhs1
  have hmu_eq : PowerSeries.coeff 1 (Φ₀ r_ext) = muFunctional πΩ z he3 (ramChartGerm π z) (ramBranchChart π z).hu_irred c.varpi c.hvarpi (extPullbackMap π Ω ξ₀) := by
    rw [hdvr.2]
    exact (hdvrQ.2 (by omega)).symm.trans (congrArg (fun q => powerSeriesQuotCoeff Ω (by omega : 1 < e - 1) (dvrQuotEquivPowerSeriesQuot c.varpi c.hvarpi hresC (e - 1) q)) hr_ext)
  exact eq_neg_of_add_eq_zero_right (by rw [← hmu_eq]; exact h_lhs1)
end
end LocalChartDerivation

/-! ### Section 5: Sign compatibility, `goodLocus` stability under scaling, and chart assembly -/
section MainTheoremAndGoodLocusSign
section
variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
/-- The linear coefficient `c.lam_val` of a local formal chart equals `-lamFunctional` on `ξ₀`. -/
lemma localFormalChart_lam_eq (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    (z : ramSupport π) (c : LocalFormalChart π 𝒟_inf z) :
    c.lam_val = - lamFunctional (CurveCover.baseChange (AlgebraicClosure K) π) z (ramChartGerm π z) (ramBranchChart π z).hu_irred c.varpi c.hvarpi (extPullbackMap π (AlgebraicClosure K) ξ₀) :=
  (firstOrder_stalk_coeffs π 𝒟_inf hcompat1 z c).1
/-- The quadratic coefficient `c.mu_val` of a local formal chart equals `-muFunctional` on `ξ₀`. -/
lemma localFormalChart_mu_eq (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    (z : ramSupport π) (c : LocalFormalChart π 𝒟_inf z) (he3 : 3 ≤ ramificationIdxAt (CurveCover.baseChange (AlgebraicClosure K) π) z.1 (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange (AlgebraicClosure K) π) z.2)) :
    c.mu_val = - muFunctional (CurveCover.baseChange (AlgebraicClosure K) π) z he3 (ramChartGerm π z) (ramBranchChart π z).hu_irred c.varpi c.hvarpi (extPullbackMap π (AlgebraicClosure K) ξ₀) :=
  (firstOrder_stalk_coeffs π 𝒟_inf hcompat1 z c).2 he3
omit [CharZero K] in
lemma smul_mem_goodLocus (π : CurveCover K C D) (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] {c : Ω} (hc : c ≠ 0)
    {ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1} (hξ : ξ ∈ goodLocus π Ω) :
    let _ := extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str) (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1
    c • ξ ∈ goodLocus π Ω := by
  intro _instExt; let _ := _instExt; rw [mem_goodLocus_iff_forall_functional_ne_zero] at hξ ⊢; intro φ hφ; rw [φ.map_smul, smul_eq_mul]; exact mul_ne_zero hc (hξ φ hφ)
omit [CharZero K] in
lemma neg_mem_goodLocus (π : CurveCover K C D) (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω]
    {ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π)) (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1} (hξ : ξ ∈ goodLocus π Ω) : -ξ ∈ goodLocus π Ω := by
  rw [mem_goodLocus_iff_forall_functional_ne_zero] at hξ ⊢; intro φ hφ; rw [φ.map_neg, neg_ne_zero]; exact hξ φ hφ
/-- Assemble local formal deformation charts matching `- extPullbackMap π K̄ ξ₀` from a first-order
compatibility witness with `firstOrderDeformationOfExtClass π ξ₀`. -/
lemma firstOrderDeformationOfExtClass_smul_compat (π : CurveCover K C D) (ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
    (𝒟_inf : DeformationOver π (powerSeriesAug K)) (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀)) :
    Nonempty (FormalDeformationCharts π 𝒟_inf (- extPullbackMap π (AlgebraicClosure K) ξ₀)) := by
  let ch (z : ramSupport π) := Classical.choice (exists_localFormalChart π 𝒟_inf z)
  refine ⟨
    { W := fun z => (ch z).W, hW := fun z => (ch z).hW, hWV := fun z => (ch z).hWV,
      Φ_C := fun z => (ch z).Φ_C, hstr := fun z => (ch z).hstr, x_sec := fun z => (ch z).x_sec, hx_sec := fun z => (ch z).hx_sec,
      varpi := fun z => (ch z).varpi, hvarpi := fun z => (ch z).hvarpi, g₂ := fun z => (ch z).g₂, H := fun z => (ch z).H, mu := fun z => (ch z).mu_val,
      hmu := fun z he3 => by
        rw [LinearMap.map_neg]
        exact localFormalChart_mu_eq π 𝒟_inf hcompat1 z (ch z) he3
      hcov_u := fun z => by
        rw [LinearMap.map_neg, ← localFormalChart_lam_eq π 𝒟_inf hcompat1 z (ch z)]
        exact (ch z).hcov_u,
      hloc_D := fun z => (ch z).hloc_D }⟩
end
end MainTheoremAndGoodLocusSign
end SimplyBranched.Deformation
