/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.GoodLocusConormal
public import SimplyBranched.Deformation.FormalSplitting
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Spencer Lemma 2.9: The Good Locus `Ũ ⊂ Ω ⊗_k Ext¹(Ω_{C/D}, 𝒪_C)`

This module establishes:
1. Taylor functionals `SimplyBranched.lamFunctional`, `SimplyBranched.muFunctional`, and
   remainder extraction `SimplyBranched.g₂Series` (`PowerSeries.mk` above degree `1`), together with
   their exact scaling laws under uniformizer changes `u' = r • u + O(u²)` and
   `x' = s • x + O(x²)` (in particular `r = s^{e_z}`).
2. `SimplyBranched.goodLocus`: the Zariski-open locus avoiding the finite collection of proper
   hyperplanes `ker(μ_z)` (`3 ≤ e_z`) and `ker(λ_{z₁} - λ_{z₂})` (`z₁ ≠ z₂`, same branch point),
   characterized by a nonzero `MvPolynomial` and inhabited by a `k`-rational cohomology class
   (`SimplyBranched.lemma_2_9`), realized as a first-order deformation via
   `SimplyBranched.firstOrderDeformationOfExtClass`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

open SimplyBranched.Deformation SimplyBranched.CurveCover

namespace SimplyBranched

attribute [local instance] HasDerivedCategory.standard

/-! ### Section 2: Functionals `λ_z`, `μ_z`, `g₂`, and coordinate-change invariance -/

section TaylorFunctionals

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  {C D : SmoothCurve Ω} (π : CurveCover Ω C D)

/-- Lift a truncated series in `Ω[[X]] / (X^m)` to `PowerSeries Ω` preserving coefficients `< m`. -/
def liftQuotPowerSeries (m : ℕ) :
    (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m}) →ₗ[Ω] PowerSeries Ω :=
  { toFun := fun q => PowerSeries.mk fun n =>
      if h : n < m then Deformation.powerSeriesQuotCoeff Ω h q else 0
    map_add' := fun q₁ q₂ => by
      ext n
      by_cases hn : n < m <;> simp [hn, map_add]
    map_smul' := fun c q => by
      ext n
      by_cases hn : n < m <;> simp [hn, map_smul] }

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem coeff_liftQuotPowerSeries (m n : ℕ) (q) :
    PowerSeries.coeff n (liftQuotPowerSeries m q) =
      if h : n < m then Deformation.powerSeriesQuotCoeff Ω h q else 0 := by
  dsimp only [liftQuotPowerSeries, LinearMap.coe_mk, AddHom.coe_mk]
  exact PowerSeries.coeff_mk n _

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem liftQuotPowerSeries_mk_eq (m : ℕ)
    (q : PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m}) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m}) (liftQuotPowerSeries m q) = q := by
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro d hd
  rw [map_sub, coeff_liftQuotPowerSeries, dite_eq_left hd, Deformation.powerSeriesQuotCoeff_mk,
    sub_self]

omit [CharZero Ω] [IsAlgClosed Ω] in
/-- Helper: if `x ∈ R` maps under `dvrQuotEquivPowerSeriesQuot ϖ ... m` to `[F]` (`m ≥ 2`),
then `x - (b₀ • 1 + b₁ • ϖ) ∈ Ideal.span {ϖ ^ 2}`. -/
theorem dvrQuot_sub_linear_mem_sq {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {ϖ : R} (hϖ : Irreducible ϖ) {m : ℕ} (hm : 2 ≤ m) (x : R) :
    let e := Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres m
    let b₀ := Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < m) (e (Ideal.Quotient.mk _ x))
    let b₁ := Deformation.powerSeriesQuotCoeff Ω (by omega : 1 < m) (e (Ideal.Quotient.mk _ x))
    x - (b₀ • (1 : R) + b₁ • ϖ) ∈ Ideal.span {ϖ ^ 2} := by
  intro e b₀ b₁
  obtain ⟨F, hF⟩ := Ideal.Quotient.mk_surjective (e (Ideal.Quotient.mk _ x))
  have hb0 : b₀ = PowerSeries.coeff 0 F := by
    dsimp only [b₀]; rw [← hF, Deformation.powerSeriesQuotCoeff_mk]
  have hb1 : b₁ = PowerSeries.coeff 1 F := by
    dsimp only [b₁]; rw [← hF, Deformation.powerSeriesQuotCoeff_mk]
  let G := F - (PowerSeries.C b₀ + PowerSeries.C b₁ * PowerSeries.X)
  have hdvd : PowerSeries.X ^ 2 ∣ G := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    dsimp only [G]
    rw [map_sub, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    interval_cases d
    · simp [hb0]
    · simp [hb1]
  obtain ⟨g₂, hg₂⟩ := hdvd
  have hq : Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (x - (b₀ • (1 : R) + b₁ • ϖ)) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (ϖ ^ 2) * e.symm (Ideal.Quotient.mk _ g₂) := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, map_sub (Ideal.Quotient.mk _), map_add (Ideal.Quotient.mk _),
      map_sub e, map_add e, ← hF,
      show e (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (b₀ • (1 : R))) =
        Ideal.Quotient.mk _ (PowerSeries.C b₀) by
        rw [Algebra.smul_def, mul_one,
          show Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (algebraMap Ω R b₀) =
            algebraMap Ω (R ⧸ Ideal.span {ϖ ^ m}) b₀ from rfl, AlgEquiv.commutes]; rfl,
      show e (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (b₁ • ϖ)) =
        Ideal.Quotient.mk _ (PowerSeries.C b₁ * PowerSeries.X) by
        rw [Algebra.smul_def, map_mul (Ideal.Quotient.mk _), map_mul e,
          show Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (algebraMap Ω R b₁) =
            algebraMap Ω (R ⧸ Ideal.span {ϖ ^ m}) b₁ from rfl, AlgEquiv.commutes,
          Deformation.dvrQuotEquivPowerSeriesQuot_mk_uniformizer]; rfl,
      show e (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (ϖ ^ 2)) =
        Ideal.Quotient.mk _ (PowerSeries.X ^ 2) by
        rw [map_pow (Ideal.Quotient.mk _), map_pow e,
          Deformation.dvrQuotEquivPowerSeriesQuot_mk_uniformizer, ← map_pow (Ideal.Quotient.mk _)],
      ← map_mul, ← map_add, ← map_sub, ← hg₂]
  obtain ⟨r₂, hr₂⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ g₂))
  rw [← hr₂, ← map_mul, Ideal.Quotient.eq] at hq
  have hle : Ideal.span {ϖ ^ m} ≤ Ideal.span {ϖ ^ 2} := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact pow_dvd_pow ϖ hm
  have hsub2 := hle hq
  rw [sub_sub] at hsub2
  have hmem : x - (b₀ • (1 : R) + b₁ • ϖ) =
      (x - (b₀ • (1 : R) + b₁ • ϖ + ϖ ^ 2 * r₂)) + ϖ ^ 2 * r₂ := by ring
  rw [hmem]
  exact Ideal.add_mem _ hsub2 (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

omit [CharZero Ω] [IsAlgClosed Ω] in
/-- Analogous degree-`0` congruence: `x - b₀ • 1 ∈ Ideal.span {ϖ}` for `m ≥ 1`. -/
theorem dvrQuot_sub_const_mem {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {ϖ : R} (hϖ : Irreducible ϖ) {m : ℕ} (hm : 1 ≤ m) (x : R) :
    let e := Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres m
    let b₀ := Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < m) (e (Ideal.Quotient.mk _ x))
    x - b₀ • (1 : R) ∈ Ideal.span {ϖ} := by
  intro e b₀
  obtain ⟨F, hF⟩ := Ideal.Quotient.mk_surjective (e (Ideal.Quotient.mk _ x))
  have hb0 : b₀ = PowerSeries.coeff 0 F := by
    dsimp only [b₀]; rw [← hF, Deformation.powerSeriesQuotCoeff_mk]
  have hdvd : PowerSeries.X ^ 1 ∣ (F - PowerSeries.C b₀) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [Nat.lt_one_iff] at hd
    subst hd
    simp [hb0]
  obtain ⟨g₁, hg₁⟩ := hdvd
  have hq : Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (x - b₀ • (1 : R)) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) ϖ * e.symm (Ideal.Quotient.mk _ g₁) := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, map_sub (Ideal.Quotient.mk _), map_sub e, ← hF,
      show e (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (b₀ • (1 : R))) =
        Ideal.Quotient.mk _ (PowerSeries.C b₀) by
        rw [Algebra.smul_def, mul_one,
          show Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (algebraMap Ω R b₀) =
            algebraMap Ω (R ⧸ Ideal.span {ϖ ^ m}) b₀ from rfl, AlgEquiv.commutes]; rfl,
      Deformation.dvrQuotEquivPowerSeriesQuot_mk_uniformizer, ← map_mul, ← map_sub,
      show PowerSeries.X * g₁ = PowerSeries.X ^ 1 * g₁ by rw [pow_one], ← hg₁]
  obtain ⟨r₁, hr₁⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ g₁))
  rw [← hr₁, ← map_mul, Ideal.Quotient.eq] at hq
  have hle : Ideal.span {ϖ ^ m} ≤ Ideal.span {ϖ} := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    simpa using pow_dvd_pow ϖ hm
  have hsub1 := hle hq
  have hmem : x - b₀ • (1 : R) = (x - b₀ • (1 : R) - ϖ * r₁) + ϖ * r₁ := by ring
  rw [hmem]
  exact Ideal.add_mem _ hsub1 (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

omit [CharZero Ω] [IsAlgClosed Ω] in
/-- `powerSeriesQuotCoeff` at degree `0` is invariant under changing DVR uniformizer `ϖ → ϖ'`. -/
theorem dvrQuot_change_uniformizer_coeff_zero {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {ϖ ϖ' : R} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') {m : ℕ} (hm : 1 ≤ m) (x : R) :
    Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < m)
        (Deformation.dvrQuotEquivPowerSeriesQuot ϖ' hϖ' hres m (Ideal.Quotient.mk _ x)) =
      Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < m)
        (Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres m (Ideal.Quotient.mk _ x)) := by
  let a₀ := Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < m)
    (Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres m (Ideal.Quotient.mk _ x))
  let b₀ := Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < m)
    (Deformation.dvrQuotEquivPowerSeriesQuot ϖ' hϖ' hres m (Ideal.Quotient.mk _ x))
  have ha := dvrQuot_sub_const_mem hres hϖ hm x
  have hb := dvrQuot_sub_const_mem hres hϖ' hm x
  change x - a₀ • 1 ∈ Ideal.span {ϖ} at ha
  change x - b₀ • 1 ∈ Ideal.span {ϖ'} at hb
  rw [← hϖ.maximalIdeal_eq] at ha
  rw [← hϖ'.maximalIdeal_eq] at hb
  have hdiff : algebraMap Ω R (b₀ - a₀) ∈ IsLocalRing.maximalIdeal R := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hsub := (IsLocalRing.maximalIdeal R).sub_mem ha hb
    have h_eq : (x - a₀ • (1 : R)) - (x - b₀ • (1 : R)) = b₀ • (1 : R) - a₀ • (1 : R) := by abel
    rw [h_eq] at hsub
    exact hsub
  have hr : algebraMap Ω (IsLocalRing.ResidueField R) (b₀ - a₀) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hdiff
  exact sub_eq_zero.mp (hres.1 (hr.trans (map_zero _).symm))

omit [CharZero Ω] [IsAlgClosed Ω] in
/-- `powerSeriesQuotCoeff` at degree `1` scales by `s⁻¹` when `ϖ' = (s : Ω) • ϖ + c * ϖ ^ 2`. -/
theorem dvrQuot_change_uniformizer_coeff_one {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {ϖ ϖ' : R} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ')
    (s : Ωˣ) (c_x : R) (hϖϖ' : ϖ' = (s : Ω) • ϖ + c_x * ϖ ^ 2)
    {m : ℕ} (hm : 2 ≤ m) (x : R) :
    Deformation.powerSeriesQuotCoeff Ω (by omega : 1 < m)
        (Deformation.dvrQuotEquivPowerSeriesQuot ϖ' hϖ' hres m (Ideal.Quotient.mk _ x)) =
      (s⁻¹ : Ωˣ) * Deformation.powerSeriesQuotCoeff Ω (by omega : 1 < m)
        (Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres m (Ideal.Quotient.mk _ x)) := by
  let a₀ := Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < m)
    (Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres m (Ideal.Quotient.mk _ x))
  let a₁ := Deformation.powerSeriesQuotCoeff Ω (by omega : 1 < m)
    (Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres m (Ideal.Quotient.mk _ x))
  let b₀ := Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < m)
    (Deformation.dvrQuotEquivPowerSeriesQuot ϖ' hϖ' hres m (Ideal.Quotient.mk _ x))
  let b₁ := Deformation.powerSeriesQuotCoeff Ω (by omega : 1 < m)
    (Deformation.dvrQuotEquivPowerSeriesQuot ϖ' hϖ' hres m (Ideal.Quotient.mk _ x))
  have hb0_eq : b₀ = a₀ := dvrQuot_change_uniformizer_coeff_zero hres hϖ hϖ' (by omega) x
  have ha := dvrQuot_sub_linear_mem_sq hres hϖ hm x
  have hb := dvrQuot_sub_linear_mem_sq hres hϖ' hm x
  have hsp : Ideal.span {ϖ' ^ 2} = Ideal.span {ϖ ^ 2} := by
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ hϖ'
    exact Ideal.span_singleton_eq_span_singleton.mpr (by
      refine ⟨u⁻¹ ^ 2, ?_⟩
      change ϖ' ^ 2 * ((u⁻¹ : Rˣ) ^ 2 : R) = ϖ ^ 2
      rw [← hu, mul_pow, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one])
  rw [hsp] at hb
  have hdiff : ((a₁ - b₁ * (s : Ω)) • ϖ) ∈ Ideal.span {ϖ ^ 2} := by
    have hsub := (Ideal.span {ϖ ^ 2}).sub_mem hb ha
    have h_eq : (x - (b₀ • (1 : R) + b₁ • ϖ')) - (x - (a₀ • (1 : R) + a₁ • ϖ)) =
        (a₁ - b₁ * (s : Ω)) • ϖ - (b₁ • c_x) * ϖ ^ 2 := by
      rw [hb0_eq, hϖϖ', smul_add, smul_smul]
      simp only [Algebra.smul_def, map_sub, map_mul]
      ring
    rw [h_eq] at hsub
    have hmem2 : (b₁ • c_x) * ϖ ^ 2 ∈ Ideal.span {ϖ ^ 2} :=
      Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    simpa using (Ideal.span {ϖ ^ 2}).add_mem hsub hmem2
  rw [Ideal.mem_span_singleton] at hdiff
  obtain ⟨t, ht⟩ := hdiff
  have hd : ((a₁ - b₁ * (s : Ω)) • (1 : R) - t * ϖ) * ϖ = 0 := by
    calc ((a₁ - b₁ * (s : Ω)) • (1 : R) - t * ϖ) * ϖ
        = (a₁ - b₁ * (s : Ω)) • ϖ - t * ϖ ^ 2 := by
            rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc, ← sq]
      _ = 0 := sub_eq_zero.mpr (ht.trans (mul_comm _ _))
  have hd0 : (a₁ - b₁ * (s : Ω)) • (1 : R) - t * ϖ = 0 :=
    (mul_eq_zero.mp hd).resolve_right hϖ.ne_zero
  have hmem_max : algebraMap Ω R (a₁ - b₁ * (s : Ω)) ∈ IsLocalRing.maximalIdeal R := by
    rw [Algebra.algebraMap_eq_smul_one, sub_eq_zero.mp hd0, hϖ.maximalIdeal_eq,
      Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  have hzero : a₁ - b₁ * (s : Ω) = 0 :=
    hres.1 ((Ideal.Quotient.eq_zero_iff_mem.mpr hmem_max).trans (map_zero _).symm)
  have ha1 : a₁ = b₁ * (s : Ω) := sub_eq_zero.mp hzero
  calc b₁ = (b₁ * (s : Ω)) * (s⁻¹ : Ωˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (s⁻¹ : Ωˣ) * a₁ := by rw [ha1, mul_comm]

/-- Helper: `dvrQuotEquivPowerSeriesQuot` with explicit `[IsDiscreteValuationRing]` and `[Algebra]` instances. -/
def dvrQuotEquivPS_of {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R]
    [instDVR : IsDiscreteValuationRing R] [instAlg : Algebra Ω R]
    (ϖ : R) (hϖ : Irreducible ϖ)
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R))) (m : ℕ) :
    @AlgEquiv Ω (R ⧸ Ideal.span {ϖ ^ m})
      (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m})
      _ _ _ (idealQuotientAlgebraOf instAlg _) inferInstance :=
  Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres m

/-- The local truncated power-series projection `E_Ω →ₗ[Ω] Ω[[X]] ⧸ (X^{e_z - 1})` at `z : S_Ω`
for a branch uniformizer `u` and local uniformizer `ϖ`. -/
def localQuotSeries (z : ramificationSupportFinset π)
    (u : D.toScheme.presheaf.stalk (π.toHom.base z.1)) (hu : Irreducible u)
    (ϖ : C.toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ) :
    let hz := ne_genericPoint_of_mem_ramificationSupportFinset π z.2
    let e := ramificationIdxAt π z.1 hz
    @LinearMap Ω Ω _ _ (RingHom.id Ω)
      (Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ (e - 1)})
      inferInstance inferInstance
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      inferInstance := by
  intro hz e
  let e_dec := stalkExtDecomp π
  let e_loc := extOneStalkEquivQuot π hz u hu ϖ hϖ
  have hresC := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra C hz
  let _instDVR_C : IsDiscreteValuationRing (C.toScheme.presheaf.stalk z.1) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
  let e_ps := @dvrQuotEquivPS_of Ω (C.toScheme.presheaf.stalk z.1) _ _ _ _instDVR_C
    (Deformation.smoothCurveStalkAlgebra C z.1) ϖ hϖ hresC (e - 1)
  let mExt := extModuleOfLinear (schemeSectionLinear.{u} C.str)
    (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
  let mFiber := fun w : ramificationSupportFinset π =>
    moduleCatExtModuleOfAlgebra (Deformation.smoothCurveStalkAlgebra C w.1)
      (ModuleCat.of (C.toScheme.presheaf.stalk w.1)
        (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base w.1))
          (C.toScheme.presheaf.stalk w.1) _ _ (Deformation.schemeStalkAlgebra π.toHom w.1)))
      (ModuleCat.of (C.toScheme.presheaf.stalk w.1) (C.toScheme.presheaf.stalk w.1)) 1
  let mPi := piModuleOf mFiber
  let mQuot := idealQuotientModuleOf (Deformation.smoothCurveStalkAlgebra C z.1)
    (Ideal.span {ϖ ^ (e - 1)})
  let proj_z := projLinearMapOf mFiber z
  exact linearCompOf mExt mQuot inferInstance
    (@AlgEquiv.toLinearEquiv Ω _ _ _ _ _
      (idealQuotientAlgebraOf (Deformation.smoothCurveStalkAlgebra C z.1) (Ideal.span {ϖ ^ (e - 1)}))
      inferInstance e_ps).toLinearMap
    (linearCompOf mExt (mFiber z) mQuot e_loc.toLinearMap
      (linearCompOf mExt mPi (mFiber z) proj_z e_dec.toLinearMap))

theorem surjective_localQuotSeries (z : ramificationSupportFinset π)
    (u : D.toScheme.presheaf.stalk (π.toHom.base z.1)) (hu : Irreducible u)
    (ϖ : C.toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ) :
    Function.Surjective (localQuotSeries π z u hu ϖ hϖ) := by
  classical
  intro y
  let hz := ne_genericPoint_of_mem_ramificationSupportFinset π z.2
  let e := ramificationIdxAt π z.1 hz
  have hresC := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra C hz
  let _instDVR_C : IsDiscreteValuationRing (C.toScheme.presheaf.stalk z.1) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
  let e_ps := @dvrQuotEquivPS_of Ω (C.toScheme.presheaf.stalk z.1) _ _ _ _instDVR_C
    (Deformation.smoothCurveStalkAlgebra C z.1) ϖ hϖ hresC (e - 1)
  let _ := idealQuotientAlgebraOf (Deformation.smoothCurveStalkAlgebra C z.1) (Ideal.span {ϖ ^ (e - 1)})
  obtain ⟨q, hq⟩ := e_ps.toEquiv.surjective y
  obtain ⟨α, hα⟩ := (extOneStalkEquivQuot π hz u hu ϖ hϖ).surjective q
  let v : (w : ramificationSupportFinset π) →
      Abelian.Ext.{u} (StalkCotMod π w.1) (StalkUnitMod C w.1) 1 :=
    fun w => if h : w = z then h ▸ α else 0
  have hv : v z = α := by simp [v]
  obtain ⟨ξ, hξ⟩ := (stalkExtDecomp π).surjective v
  refine ⟨ξ, ?_⟩
  change e_ps (extOneStalkEquivQuot π hz u hu ϖ hϖ (stalkExtDecomp π ξ z)) = y
  rw [hξ, hv, hα]; exact hq

/-- The `X⁰`-coefficient `Ω`-linear functional `λ_z : E_Ω →ₗ[Ω] Ω`. -/
def lamFunctional (z : ramificationSupportFinset π)
    (u : D.toScheme.presheaf.stalk (π.toHom.base z.1)) (hu : Irreducible u)
    (ϖ : C.toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ) :
    @LinearMap Ω Ω _ _ (RingHom.id Ω)
      (Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      Ω inferInstance inferInstance
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      inferInstance :=
  have he2 : 2 ≤ ramificationIdxAt π z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π z.2) :=
    ramificationIdxAt_ge_two_of_mem π z
  (Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < ramificationIdxAt π z.1 _ - 1)).comp
    (localQuotSeries π z u hu ϖ hϖ)

/-- The `X¹`-coefficient `Ω`-linear functional `μ_z : E_Ω →ₗ[Ω] Ω` when `3 ≤ e_z`. -/
def muFunctional (z : ramificationSupportFinset π)
    (he3 : 3 ≤ ramificationIdxAt π z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π z.2))
    (u : D.toScheme.presheaf.stalk (π.toHom.base z.1)) (hu : Irreducible u)
    (ϖ : C.toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ) :
    @LinearMap Ω Ω _ _ (RingHom.id Ω)
      (Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      Ω inferInstance inferInstance
      (extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1)
      inferInstance :=
  (Deformation.powerSeriesQuotCoeff Ω (by omega : 1 < ramificationIdxAt π z.1 _ - 1)).comp
    (localQuotSeries π z u hu ϖ hϖ)

/-- Remainder series `g₂(X)` extracted from `localQuotSeries` at terms of degree `≥ 2`. -/
def g₂Series (z : ramificationSupportFinset π)
    (u : D.toScheme.presheaf.stalk (π.toHom.base z.1)) (hu : Irreducible u)
    (ϖ : C.toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ)
    (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) : PowerSeries Ω :=
  let e := ramificationIdxAt π z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π z.2)
  PowerSeries.mk fun n =>
    if h : n + 2 < e - 1 then Deformation.powerSeriesQuotCoeff Ω h (localQuotSeries π z u hu ϖ hϖ ξ)
    else 0

theorem localQuotSeries_eq_deformation_slice (z : ramificationSupportFinset π)
    (he3 : 3 ≤ ramificationIdxAt π z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π z.2))
    (u : D.toScheme.presheaf.stalk (π.toHom.base z.1)) (hu : Irreducible u)
    (ϖ : C.toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ)
    (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    let e := ramificationIdxAt π z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π z.2)
    localQuotSeries π z u hu ϖ hϖ ξ =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ (e - 1)})
        (PowerSeries.C (lamFunctional π z u hu ϖ hϖ ξ) +
          PowerSeries.C (muFunctional π z he3 u hu ϖ hϖ ξ) * PowerSeries.X +
          PowerSeries.X ^ 2 * g₂Series π z u hu ϖ hϖ ξ) := by
  intro e
  let L := liftQuotPowerSeries (e - 1) (localQuotSeries π z u hu ϖ hϖ ξ)
  have hL : L = PowerSeries.C (lamFunctional π z u hu ϖ hϖ ξ) +
      PowerSeries.C (muFunctional π z he3 u hu ϖ hϖ ξ) * PowerSeries.X +
      PowerSeries.X ^ 2 * g₂Series π z u hu ϖ hϖ ξ := by
    ext n
    rcases n with _ | _ | n
    · dsimp only [L, lamFunctional]
      rw [coeff_liftQuotPowerSeries, dite_eq_left (by omega : 0 < e - 1), LinearMap.comp_apply,
        map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow_mul']
      simp
    · dsimp only [L, muFunctional]
      rw [coeff_liftQuotPowerSeries, dite_eq_left (by omega : 1 < e - 1), LinearMap.comp_apply,
        map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow_mul']
      simp
    · dsimp only [L, g₂Series]
      rw [coeff_liftQuotPowerSeries, map_add, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_mk]
      simp; rfl
  rw [← hL]
  exact (liftQuotPowerSeries_mk_eq (e - 1) (localQuotSeries π z u hu ϖ hϖ ξ)).symm

/-- Helper: `dvrQuotEquivPowerSeriesQuot` scaling invariance at degree `0` with explicit TC instances. -/
theorem dvrQuot_change_coords_deg0_aux {Ω R_z : Type u} [Field Ω] [CommRing R_z] [IsDomain R_z]
    [instDVR : IsDiscreteValuationRing R_z] [instAlg : Algebra Ω R_z]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R_z)))
    {ϖ ϖ' : R_z} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') {e : ℕ} (he : 2 ≤ e)
    (r : Ωˣ) (q₁ : R_z ⧸ Ideal.span {ϖ' ^ (e - 1)}) (q₂ q₃ : R_z ⧸ Ideal.span {ϖ ^ (e - 1)})
    (hq₁₂ : ∃ x : R_z, Ideal.Quotient.mk (Ideal.span {ϖ' ^ (e - 1)}) x = q₁ ∧
      Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) x = q₂)
    (hq₂₃ : q₂ = (r : Ω) • q₃) :
    Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < e - 1)
        (Deformation.dvrQuotEquivPowerSeriesQuot ϖ' hϖ' hres (e - 1) q₁) =
      (r : Ω) * Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < e - 1)
        (Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres (e - 1) q₃) := by
  obtain ⟨x, rfl, hq₂⟩ := hq₁₂
  rw [dvrQuot_change_uniformizer_coeff_zero hres hϖ hϖ' (by omega) x, hq₂, hq₂₃,
    map_smul, map_smul, smul_eq_mul]

/-- Helper: `dvrQuotEquivPowerSeriesQuot` scaling law at degree `1` with explicit TC instances. -/
theorem dvrQuot_change_coords_deg1_aux {Ω R_z : Type u} [Field Ω] [CommRing R_z] [IsDomain R_z]
    [instDVR : IsDiscreteValuationRing R_z] [instAlg : Algebra Ω R_z]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R_z)))
    {ϖ ϖ' : R_z} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ')
    (s : Ωˣ) (c_x : R_z) (hϖϖ' : ϖ' = (s : Ω) • ϖ + c_x * ϖ ^ 2) {e : ℕ} (he : 3 ≤ e)
    (r : Ωˣ) (q₁ : R_z ⧸ Ideal.span {ϖ' ^ (e - 1)}) (q₂ q₃ : R_z ⧸ Ideal.span {ϖ ^ (e - 1)})
    (hq₁₂ : ∃ x : R_z, Ideal.Quotient.mk (Ideal.span {ϖ' ^ (e - 1)}) x = q₁ ∧
      Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) x = q₂)
    (hq₂₃ : q₂ = (r : Ω) • q₃) :
    Deformation.powerSeriesQuotCoeff Ω (by omega : 1 < e - 1)
        (Deformation.dvrQuotEquivPowerSeriesQuot ϖ' hϖ' hres (e - 1) q₁) =
      (r : Ω) * (s⁻¹ : Ωˣ) * Deformation.powerSeriesQuotCoeff Ω (by omega : 1 < e - 1)
        (Deformation.dvrQuotEquivPowerSeriesQuot ϖ hϖ hres (e - 1) q₃) := by
  obtain ⟨x, rfl, hq₂⟩ := hq₁₂
  rw [dvrQuot_change_uniformizer_coeff_one hres hϖ hϖ' s c_x hϖϖ' (by omega) x, hq₂, hq₂₃,
    map_smul, map_smul, smul_eq_mul]
  ring

theorem lamFunctional_change_coords (z : ramificationSupportFinset π)
    (u u' : D.toScheme.presheaf.stalk (π.toHom.base z.1)) (hu : Irreducible u) (hu' : Irreducible u')
    (r : Ωˣ) (c_u : D.toScheme.presheaf.stalk (π.toHom.base z.1))
    (huu' : u' = @HSMul.hSMul Ω _ _
      (@instHSMul _ _ (Deformation.smoothCurveStalkAlgebra D (π.toHom.base z.1)).toSMul) (r : Ω) u +
      c_u * u ^ 2)
    (ϖ ϖ' : C.toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ')
    (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    lamFunctional π z u' hu' ϖ' hϖ' ξ = (r : Ω) * lamFunctional π z u hu ϖ hϖ ξ := by
  let hz := ne_genericPoint_of_mem_ramificationSupportFinset π z.2
  let he2 := ramificationIdxAt_ge_two_of_mem π z
  let e := ramificationIdxAt π z.1 hz
  have hresC := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra C hz
  let _instDVR_C : IsDiscreteValuationRing (C.toScheme.presheaf.stalk z.1) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
  let ξ_z := stalkExtDecomp π ξ z
  let q := extOneStalkEquivQuot π hz u' hu' ϖ' hϖ' ξ_z
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective q
  have hq0 : extOneStalkEquivQuot π hz u' hu' ϖ hϖ ξ_z = Ideal.Quotient.mk _ x := by
    have hinv : (extOneStalkEquivQuot π hz u' hu' ϖ' hϖ').symm (Ideal.Quotient.mk _ x) = ξ_z := by
      rw [hx]
      exact (extOneStalkEquivQuot π hz u' hu' ϖ' hϖ').symm_apply_apply ξ_z
    have hid_symm : (extOneStalkEquivQuot π hz u' hu' ϖ hϖ).symm (Ideal.Quotient.mk _ x) = ξ_z := by
      rw [extOneStalkEquivQuot_symm_mk]
      rw [← hinv, extOneStalkEquivQuot_symm_mk]
    rw [← hid_symm, LinearEquiv.apply_symm_apply]
  have h2 := extOneStalkEquivQuot_change_branchUniformizer π hz he2 u u' hu hu' r c_u huu' ϖ hϖ ξ_z
  dsimp only [lamFunctional, localQuotSeries, linearCompOf, projLinearMapOf, dvrQuotEquivPS_of,
    LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap,
    AlgEquiv.coe_toLinearMap]
  exact @dvrQuot_change_coords_deg0_aux Ω (C.toScheme.presheaf.stalk z.1) _ _ _ _instDVR_C
    (Deformation.smoothCurveStalkAlgebra C z.1) hresC ϖ ϖ' hϖ hϖ' e he2 r q _ _
    ⟨x, hx, hq0.symm⟩ h2

theorem muFunctional_change_coords (z : ramificationSupportFinset π)
    (he3 : 3 ≤ ramificationIdxAt π z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π z.2))
    (u u' : D.toScheme.presheaf.stalk (π.toHom.base z.1)) (hu : Irreducible u) (hu' : Irreducible u')
    (r : Ωˣ) (c_u : D.toScheme.presheaf.stalk (π.toHom.base z.1))
    (huu' : u' = @HSMul.hSMul Ω _ _
      (@instHSMul _ _ (Deformation.smoothCurveStalkAlgebra D (π.toHom.base z.1)).toSMul) (r : Ω) u +
      c_u * u ^ 2)
    (ϖ ϖ' : C.toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ')
    (s : Ωˣ) (c_x : C.toScheme.presheaf.stalk z.1)
    (hϖϖ' : ϖ' = @HSMul.hSMul Ω _ _
      (@instHSMul _ _ (Deformation.smoothCurveStalkAlgebra C z.1).toSMul) (s : Ω) ϖ +
      c_x * ϖ ^ 2)
    (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :
    muFunctional π z he3 u' hu' ϖ' hϖ' ξ =
      (r : Ω) * (s⁻¹ : Ωˣ) * muFunctional π z he3 u hu ϖ hϖ ξ := by
  let hz := ne_genericPoint_of_mem_ramificationSupportFinset π z.2
  let e := ramificationIdxAt π z.1 hz
  have hresC := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra C hz
  let _instDVR_C : IsDiscreteValuationRing (C.toScheme.presheaf.stalk z.1) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
  let ξ_z := stalkExtDecomp π ξ z
  let q := extOneStalkEquivQuot π hz u' hu' ϖ' hϖ' ξ_z
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective q
  have hq0 : extOneStalkEquivQuot π hz u' hu' ϖ hϖ ξ_z = Ideal.Quotient.mk _ x := by
    have hinv : (extOneStalkEquivQuot π hz u' hu' ϖ' hϖ').symm (Ideal.Quotient.mk _ x) = ξ_z := by
      rw [hx]
      exact (extOneStalkEquivQuot π hz u' hu' ϖ' hϖ').symm_apply_apply ξ_z
    have hid_symm : (extOneStalkEquivQuot π hz u' hu' ϖ hϖ).symm (Ideal.Quotient.mk _ x) = ξ_z := by
      rw [extOneStalkEquivQuot_symm_mk]
      rw [← hinv, extOneStalkEquivQuot_symm_mk]
    rw [← hid_symm, LinearEquiv.apply_symm_apply]
  have h2 := extOneStalkEquivQuot_change_branchUniformizer π hz (by omega) u u' hu hu' r c_u huu' ϖ hϖ ξ_z
  dsimp only [muFunctional, localQuotSeries, linearCompOf, projLinearMapOf, dvrQuotEquivPS_of,
    LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap,
    AlgEquiv.coe_toLinearMap]
  exact @dvrQuot_change_coords_deg1_aux Ω (C.toScheme.presheaf.stalk z.1) _ _ _ _instDVR_C
    (Deformation.smoothCurveStalkAlgebra C z.1) hresC ϖ ϖ' hϖ hϖ' s c_x hϖϖ' e he3 r q _ _
    ⟨x, hx, hq0.symm⟩ h2

theorem ker_muFunctional_invariant (z : ramificationSupportFinset π)
    (he3 : 3 ≤ ramificationIdxAt π z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π z.2))
    (u u' : D.toScheme.presheaf.stalk (π.toHom.base z.1)) (hu : Irreducible u) (hu' : Irreducible u')
    (ϖ ϖ' : C.toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') :
    let _ : Module Ω (Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :=
      extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
    LinearMap.ker (muFunctional π z he3 u' hu' ϖ' hϖ') =
      LinearMap.ker (muFunctional π z he3 u hu ϖ hϖ) := by
  intro _
  let hz := ne_genericPoint_of_mem_ramificationSupportFinset π z.2
  let hy := Deformation.curveCover_map_ne_genericPoint π hz
  let _instDVR_D : IsDiscreteValuationRing (D.toScheme.presheaf.stalk (π.toHom.base z.1)) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint D hy
  let _instDVR_C : IsDiscreteValuationRing (C.toScheme.presheaf.stalk z.1) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
  have hresD := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra D hy
  have hresC := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra C hz
  obtain ⟨r, c_u, huu'⟩ := @dvr_uniformizer_change_decomp Ω _ _ _ _ _instDVR_D
    (Deformation.smoothCurveStalkAlgebra D (π.toHom.base z.1)) hresD _ _ hu hu'
  obtain ⟨s, c_x, hϖϖ'⟩ := @dvr_uniformizer_change_decomp Ω _ _ _ _ _instDVR_C
    (Deformation.smoothCurveStalkAlgebra C z.1) hresC _ _ hϖ hϖ'
  ext ξ
  simp only [LinearMap.mem_ker, muFunctional_change_coords π z he3 u u' hu hu' r c_u huu' ϖ ϖ' hϖ hϖ' s c_x hϖϖ']
  simp [r.ne_zero]

/-- Transport `Irreducible` along an equality of points in a scheme. -/
theorem irreducible_stalk_transport {X : Scheme.{u}} :
    ∀ {b₁ b₂ : X} (h : b₁ = b₂) {u : X.presheaf.stalk b₁}, Irreducible u → Irreducible (h ▸ u) := by
  rintro _ _ rfl _ hu
  exact hu

omit [CharZero Ω] [IsAlgClosed Ω] in
/-- Transport `u' = r • u + c * u ^ 2` along an equality of base points `b₁ = b₂`. -/
theorem stalk_quad_eq_transport {D : SmoothCurve Ω} :
    ∀ {b₁ b₂ : D.toScheme} (h : b₁ = b₂)
      {u u' c : D.toScheme.presheaf.stalk b₁} (r : Ωˣ),
      u' = @HSMul.hSMul Ω _ _ (@instHSMul _ _ (Deformation.smoothCurveStalkAlgebra D b₁).toSMul)
        (r : Ω) u + c * u ^ 2 →
      (h ▸ u') = @HSMul.hSMul Ω _ _
        (@instHSMul _ _ (Deformation.smoothCurveStalkAlgebra D b₂).toSMul)
        (r : Ω) (h ▸ u) + (h ▸ c) * (h ▸ u) ^ 2 := by
  rintro _ _ rfl _ _ _ _ huu'
  exact huu'

theorem ker_lamDiff_invariant (z₁ z₂ : ramificationSupportFinset π)
    (hb : π.toHom.base z₁.1 = π.toHom.base z₂.1)
    (u u' : D.toScheme.presheaf.stalk (π.toHom.base z₁.1)) (hu : Irreducible u) (hu' : Irreducible u')
    (ϖ₁ ϖ₁' : C.toScheme.presheaf.stalk z₁.1) (hϖ₁ : Irreducible ϖ₁) (hϖ₁' : Irreducible ϖ₁')
    (ϖ₂ ϖ₂' : C.toScheme.presheaf.stalk z₂.1) (hϖ₂ : Irreducible ϖ₂) (hϖ₂' : Irreducible ϖ₂') :
    let u₂ : D.toScheme.presheaf.stalk (π.toHom.base z₂.1) := hb ▸ u
    let u₂' : D.toScheme.presheaf.stalk (π.toHom.base z₂.1) := hb ▸ u'
    have hu₂ : Irreducible u₂ := irreducible_stalk_transport hb hu
    have hu₂' : Irreducible u₂' := irreducible_stalk_transport hb hu'
    let _ : Module Ω (Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) :=
      extModuleOfLinear (schemeSectionLinear.{u} C.str)
        (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
    LinearMap.ker (lamFunctional π z₁ u' hu' ϖ₁' hϖ₁' - lamFunctional π z₂ u₂' hu₂' ϖ₂' hϖ₂') =
      LinearMap.ker (lamFunctional π z₁ u hu ϖ₁ hϖ₁ - lamFunctional π z₂ u₂ hu₂ ϖ₂ hϖ₂) := by
  intro u₂ u₂' hu₂ hu₂' _
  let hz₁ := ne_genericPoint_of_mem_ramificationSupportFinset π z₁.2
  let hy₁ := Deformation.curveCover_map_ne_genericPoint π hz₁
  let _instDVR_D : IsDiscreteValuationRing (D.toScheme.presheaf.stalk (π.toHom.base z₁.1)) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint D hy₁
  have hresD := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra D hy₁
  obtain ⟨r, c_u, huu'⟩ := @dvr_uniformizer_change_decomp Ω _ _ _ _ _instDVR_D
    (Deformation.smoothCurveStalkAlgebra D (π.toHom.base z₁.1)) hresD _ _ hu hu'
  have huu₂' : u₂' = @HSMul.hSMul Ω _ _
      (@instHSMul _ _ (Deformation.smoothCurveStalkAlgebra D (π.toHom.base z₂.1)).toSMul) (r : Ω) u₂ +
      (hb ▸ c_u) * u₂ ^ 2 :=
    stalk_quad_eq_transport hb r huu'
  ext ξ
  simp only [LinearMap.mem_ker, LinearMap.sub_apply]
  rw [lamFunctional_change_coords π z₁ u u' hu hu' r c_u huu' ϖ₁ ϖ₁' hϖ₁ hϖ₁' ξ,
    lamFunctional_change_coords π z₂ u₂ u₂' hu₂ hu₂' r (hb ▸ c_u) huu₂' ϖ₂ ϖ₂' hϖ₂ hϖ₂' ξ,
    ← mul_sub, mul_eq_zero]
  simp [r.ne_zero]

end TaylorFunctionals

/-! ### Section 3: The good locus `Ũ`, Zariski openness, and Spencer Lemma 2.9 -/

section GoodLocusAndLemma29

variable {k : Type u} [Field k] [CharZero k] {C D : SmoothCurve k} (π : CurveCover k C D)
  (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]

/-- Transport `branchUniformizer` along an equality of points `b₁ = b₂`. -/
theorem branchUniformizer_eq_of_eq {Ω₀ : Type u} [Field Ω₀] (D₀ : SmoothCurve Ω₀) :
    ∀ {b₁ b₂ : D₀.toScheme} (h : b₁ = b₂)
      (hb₁ : b₁ ≠ genericPoint D₀.toScheme) (hb₂ : b₂ ≠ genericPoint D₀.toScheme),
      h ▸ branchUniformizer D₀ b₁ hb₁ = branchUniformizer D₀ b₂ hb₂ := by
  rintro _ _ rfl _ _
  rfl

/-- Canonical branch uniformizer at `π_Ω(z)` for `z : ramificationSupportFinset (π.baseChange Ω)`,
shared identically across any fibre `π_Ω(z₁) = π_Ω(z₂)` via `branchUniformizer`. -/
def chosenBranchUniformizer (z : ramificationSupportFinset (CurveCover.baseChange Ω π)) :
    (D.baseChange Ω).toScheme.presheaf.stalk ((CurveCover.baseChange Ω π).toHom.base z.1) :=
  branchUniformizer (D.baseChange Ω) ((CurveCover.baseChange Ω π).toHom.base z.1)
    (Deformation.curveCover_map_ne_genericPoint (CurveCover.baseChange Ω π)
      (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2))

omit [CharZero k] [IsAlgClosed Ω] in
theorem irreducible_chosenBranchUniformizer (z : ramificationSupportFinset (CurveCover.baseChange Ω π)) :
    Irreducible (chosenBranchUniformizer π Ω z) :=
  irreducible_branchUniformizer (D.baseChange Ω) ((CurveCover.baseChange Ω π).toHom.base z.1) _

omit [CharZero k] [IsAlgClosed Ω] in
theorem chosenBranchUniformizer_eq_of_base_eq
    (z₁ z₂ : ramificationSupportFinset (CurveCover.baseChange Ω π))
    (hb : (CurveCover.baseChange Ω π).toHom.base z₁.1 = (CurveCover.baseChange Ω π).toHom.base z₂.1) :
    hb ▸ chosenBranchUniformizer π Ω z₁ = chosenBranchUniformizer π Ω z₂ :=
  branchUniformizer_eq_of_eq (D.baseChange Ω) hb _ _

/-- Canonical local uniformizer `ϖ_z` in `𝒪_{C_Ω, z}` for `z : ramificationSupportFinset (π.baseChange Ω)`. -/
def chosenLocalUniformizer (z : ramificationSupportFinset (CurveCover.baseChange Ω π)) :
    (C.baseChange Ω).toScheme.presheaf.stalk z.1 :=
  let hz := ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2
  let _instDVR : IsDiscreteValuationRing ((C.baseChange Ω).toScheme.presheaf.stalk z.1) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint (C.baseChange Ω) hz
  (@IsDiscreteValuationRing.exists_irreducible
    ((C.baseChange Ω).toScheme.presheaf.stalk z.1) _ _ _instDVR).choose

omit [CharZero k] [IsAlgClosed Ω] in
theorem irreducible_chosenLocalUniformizer (z : ramificationSupportFinset (CurveCover.baseChange Ω π)) :
    Irreducible (chosenLocalUniformizer π Ω z) :=
  let hz := ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2
  let _instDVR : IsDiscreteValuationRing ((C.baseChange Ω).toScheme.presheaf.stalk z.1) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint (C.baseChange Ω) hz
  (@IsDiscreteValuationRing.exists_irreducible
    ((C.baseChange Ω).toScheme.presheaf.stalk z.1) _ _ _instDVR).choose_spec

/-- Canonical `λ_z : E_Ω →ₗ[Ω] Ω`. -/
def goodLam (z : ramificationSupportFinset (CurveCover.baseChange Ω π)) :=
  lamFunctional (CurveCover.baseChange Ω π) z (chosenBranchUniformizer π Ω z)
    (irreducible_chosenBranchUniformizer π Ω z) (chosenLocalUniformizer π Ω z)
    (irreducible_chosenLocalUniformizer π Ω z)

/-- Canonical `μ_z : E_Ω →ₗ[Ω] Ω` when `3 ≤ ramificationIdxAt (π.baseChange Ω) z.1 _`. -/
def goodMu (z : ramificationSupportFinset (CurveCover.baseChange Ω π))
    (he3 : 3 ≤ ramificationIdxAt (CurveCover.baseChange Ω π) z.1
      (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2)) :=
  muFunctional (CurveCover.baseChange Ω π) z he3 (chosenBranchUniformizer π Ω z)
    (irreducible_chosenBranchUniformizer π Ω z) (chosenLocalUniformizer π Ω z)
    (irreducible_chosenLocalUniformizer π Ω z)

/-- Canonical `g₂(X)` Taylor remainder at `z`. -/
def goodG₂ (z : ramificationSupportFinset (CurveCover.baseChange Ω π))
    (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) : PowerSeries Ω :=
  g₂Series (CurveCover.baseChange Ω π) z (chosenBranchUniformizer π Ω z)
    (irreducible_chosenBranchUniformizer π Ω z) (chosenLocalUniformizer π Ω z)
    (irreducible_chosenLocalUniformizer π Ω z) ξ

omit [CharZero k] in
theorem ne_zero_goodMu (z : ramificationSupportFinset (CurveCover.baseChange Ω π))
    (he3 : 3 ≤ ramificationIdxAt (CurveCover.baseChange Ω π) z.1
      (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2)) :
    let _ : Module Ω (Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) :=
      extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
        (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
        (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1
    goodMu π Ω z he3 ≠ 0 := by
  intro _
  dsimp only [goodMu, muFunctional]
  exact Deformation.linearMap_comp_ne_zero_of_surjective
    (Deformation.powerSeriesQuotCoeff_ne_zero Ω (by omega))
    (surjective_localQuotSeries (CurveCover.baseChange Ω π) z _ _ _ _)

omit [CharZero k] in
theorem ne_zero_goodLam_sub (z₁ z₂ : ramificationSupportFinset (CurveCover.baseChange Ω π)) (hne : z₁ ≠ z₂) :
    let _ : Module Ω (Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) :=
      extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
        (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
        (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1
    goodLam π Ω z₁ - goodLam π Ω z₂ ≠ 0 := by
  classical
  intro _ h0
  let hz₁ := ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z₁.2
  let e₁ := ramificationIdxAt (CurveCover.baseChange Ω π) z₁.1 hz₁
  have h2 : 2 ≤ e₁ := ramificationIdxAt_ge_two_of_mem (CurveCover.baseChange Ω π) z₁
  let α₁ := (extOneStalkEquivQuot (CurveCover.baseChange Ω π) hz₁ (chosenBranchUniformizer π Ω z₁)
    (irreducible_chosenBranchUniformizer π Ω z₁) (chosenLocalUniformizer π Ω z₁)
    (irreducible_chosenLocalUniformizer π Ω z₁)).symm 1
  let ξ := (stalkExtDecomp (CurveCover.baseChange Ω π)).symm (Pi.single z₁ α₁)
  have hdec : stalkExtDecomp (CurveCover.baseChange Ω π) ξ = Pi.single z₁ α₁ :=
    LinearEquiv.apply_symm_apply _ _
  have hv := LinearMap.congr_fun h0 ξ
  rw [LinearMap.zero_apply, LinearMap.sub_apply] at hv
  have hlam1 : goodLam π Ω z₁ ξ = 1 := by
    dsimp only [goodLam, lamFunctional, localQuotSeries, linearCompOf, projLinearMapOf, dvrQuotEquivPS_of]
    let _ : IsDiscreteValuationRing ((C.baseChange Ω).toScheme.presheaf.stalk z₁.1) :=
      Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint (C.baseChange Ω) hz₁
    let _ : Algebra Ω ((C.baseChange Ω).toScheme.presheaf.stalk z₁.1) :=
      Deformation.smoothCurveStalkAlgebra (C.baseChange Ω) z₁.1
    change Deformation.powerSeriesQuotCoeff Ω (by omega : 0 < e₁ - 1)
      (Deformation.dvrQuotEquivPowerSeriesQuot (chosenLocalUniformizer π Ω z₁)
        (irreducible_chosenLocalUniformizer π Ω z₁) _ (e₁ - 1)
        (extOneStalkEquivQuot (CurveCover.baseChange Ω π) hz₁ (chosenBranchUniformizer π Ω z₁)
          (irreducible_chosenBranchUniformizer π Ω z₁) (chosenLocalUniformizer π Ω z₁)
          (irreducible_chosenLocalUniformizer π Ω z₁) (stalkExtDecomp (CurveCover.baseChange Ω π) ξ z₁))) = 1
    rw [hdec, Pi.single_eq_same]
    dsimp only [α₁]
    rw [LinearEquiv.apply_symm_apply, map_one, show (1 : PowerSeries Ω ⧸
        Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ (e₁ - 1)}) = Ideal.Quotient.mk _ 1 from rfl,
      Deformation.powerSeriesQuotCoeff_mk, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
  have hlam2 : goodLam π Ω z₂ ξ = 0 := by
    dsimp only [goodLam, lamFunctional, localQuotSeries, linearCompOf, projLinearMapOf, dvrQuotEquivPS_of]
    let hz₂ := ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z₂.2
    have h2₂ : 2 ≤ ramificationIdxAt (CurveCover.baseChange Ω π) z₂.1 hz₂ :=
      ramificationIdxAt_ge_two_of_mem (CurveCover.baseChange Ω π) z₂
    let _ : IsDiscreteValuationRing ((C.baseChange Ω).toScheme.presheaf.stalk z₂.1) :=
      Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint (C.baseChange Ω) hz₂
    let _ : Algebra Ω ((C.baseChange Ω).toScheme.presheaf.stalk z₂.1) :=
      Deformation.smoothCurveStalkAlgebra (C.baseChange Ω) z₂.1
    change Deformation.powerSeriesQuotCoeff Ω
        (by omega : 0 < ramificationIdxAt (CurveCover.baseChange Ω π) z₂.1 hz₂ - 1)
      (Deformation.dvrQuotEquivPowerSeriesQuot (chosenLocalUniformizer π Ω z₂)
        (irreducible_chosenLocalUniformizer π Ω z₂) _ _
        (extOneStalkEquivQuot (CurveCover.baseChange Ω π) hz₂ (chosenBranchUniformizer π Ω z₂)
          (irreducible_chosenBranchUniformizer π Ω z₂) (chosenLocalUniformizer π Ω z₂)
          (irreducible_chosenLocalUniformizer π Ω z₂) (stalkExtDecomp (CurveCover.baseChange Ω π) ξ z₂))) = 0
    rw [hdec, Pi.single_eq_of_ne hne.symm, map_zero, map_zero, map_zero]
  rw [hlam1, hlam2, sub_zero] at hv
  exact one_ne_zero hv

/-- **The good locus `Ũ ⊂ E_Ω`**: classes avoiding all `ker(μ_z)` (`3 ≤ e_z`) and
`ker(λ_{z₁} - λ_{z₂})` (`z₁ ≠ z₂`, same branch point in `D_Ω`). -/
def goodLocus : Set (Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) :=
  { ξ | (∀ (z : ramificationSupportFinset (CurveCover.baseChange Ω π))
      (he3 : 3 ≤ ramificationIdxAt (CurveCover.baseChange Ω π) z.1
        (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2)),
      goodMu π Ω z he3 ξ ≠ 0) ∧
    (∀ z₁ z₂ : ramificationSupportFinset (CurveCover.baseChange Ω π), z₁ ≠ z₂ →
      (CurveCover.baseChange Ω π).toHom.base z₁.1 = (CurveCover.baseChange Ω π).toHom.base z₂.1 →
      goodLam π Ω z₁ ξ ≠ goodLam π Ω z₂ ξ) }

/-- Finite list of all defining nonzero `Ω`-linear functionals on `E_Ω` cutting out `goodLocus`. -/
def goodLocusFunctionals :
    Finset (@LinearMap Ω Ω _ _ (RingHom.id Ω)
      (Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
        (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) Ω inferInstance inferInstance
      (extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
        (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
        (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) inferInstance) := by
  classical
  let sMu := (Finset.univ : Finset (ramificationSupportFinset (CurveCover.baseChange Ω π))).biUnion fun z =>
    if h : 3 ≤ ramificationIdxAt (CurveCover.baseChange Ω π) z.1
      (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2)
    then {goodMu π Ω z h} else ∅
  let sDiff := (Finset.univ : Finset (ramificationSupportFinset (CurveCover.baseChange Ω π) ×
      ramificationSupportFinset (CurveCover.baseChange Ω π))).biUnion fun p =>
    if _ : p.1 ≠ p.2 ∧ (CurveCover.baseChange Ω π).toHom.base p.1.1 = (CurveCover.baseChange Ω π).toHom.base p.2.1
    then {goodLam π Ω p.1 - goodLam π Ω p.2} else ∅
  exact sMu ∪ sDiff

omit [CharZero k] in
theorem mem_goodLocus_iff_forall_functional_ne_zero
    (ξ : Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) :
    ξ ∈ goodLocus π Ω ↔ ∀ φ ∈ goodLocusFunctionals π Ω, φ ξ ≠ 0 := by
  classical
  dsimp only [goodLocus, Set.mem_ofPred_eq, goodLocusFunctionals]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hmu, hdiff⟩ φ (⟨z, hz⟩ | ⟨p, hp⟩)
    · split_ifs at hz with h3
      · rw [Finset.mem_singleton] at hz; subst hz; exact hmu z h3
      · simp at hz
    · split_ifs at hp with hpd
      · rw [Finset.mem_singleton] at hp; subst hp
        exact sub_ne_zero.mpr (hdiff p.1 p.2 hpd.1 hpd.2)
      · simp at hp
  · intro h
    refine ⟨fun z h3 => h _ (Or.inl ⟨z, by rw [dite_eq_left h3]; exact Finset.mem_singleton_self _⟩),
      fun z₁ z₂ hne hb => sub_ne_zero.mp (h _ (Or.inr ⟨(z₁, z₂), by
        rw [dite_eq_left ⟨hne, hb⟩]; exact Finset.mem_singleton_self _⟩))⟩

omit [CharZero k] in
theorem ne_zero_of_mem_goodLocusFunctionals
    {φ} (hφ : φ ∈ goodLocusFunctionals π Ω) : φ ≠ 0 := by
  classical
  dsimp only [goodLocusFunctionals] at hφ
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hφ
  rcases hφ with ⟨z, hz⟩ | ⟨p, hp⟩
  · split_ifs at hz with h3
    · rw [Finset.mem_singleton] at hz; subst hz; exact ne_zero_goodMu π Ω z h3
    · simp at hz
  · split_ifs at hp with hpd
    · rw [Finset.mem_singleton] at hp; subst hp; exact ne_zero_goodLam_sub π Ω p.1 p.2 hpd.1
    · simp at hp

/-- Helper: Zariski openness for any non-vanishing locus of finitely many nonzero linear
functionals with explicit `[Module]` and `[Module.Finite]` instances. -/
theorem exists_mvPolynomial_of_functionals
    {Ω : Type u} [Field Ω] {E_k E_Ω : Type*} [AddCommMonoid E_k] [AddCommMonoid E_Ω]
    {k : Type u} [Field k] [Algebra k Ω]
    [instModk : Module k E_k] [Module.Finite k E_k] [instModΩ : Module Ω E_Ω]
    (B_EΩ : Module.Basis (Fin (Module.finrank k E_k)) Ω E_Ω)
    (S : Finset (E_Ω →ₗ[Ω] Ω)) (U : Set E_Ω)
    (hS_ne0 : ∀ φ ∈ S, φ ≠ 0) (hiff : ∀ ξ, ξ ∈ U ↔ ∀ φ ∈ S, φ ξ ≠ 0) :
    ∃ P : MvPolynomial (Fin (Module.finrank k E_k)) Ω,
      P ≠ 0 ∧ ∀ ξ, ξ ∈ U ↔ MvPolynomial.eval (fun i => B_EΩ.repr ξ i) P ≠ 0 := by
  classical
  let polyOf := fun φ : E_Ω →ₗ[Ω] Ω => ∑ i, MvPolynomial.C (φ (B_EΩ i)) * MvPolynomial.X i
  let P := ∏ φ ∈ S, polyOf φ
  have hpoly_eval : ∀ φ ξ, MvPolynomial.eval (fun i => B_EΩ.repr ξ i) (polyOf φ) = φ ξ := by
    intro φ ξ
    dsimp only [polyOf]
    rw [map_sum]
    conv_rhs => rw [← B_EΩ.sum_repr ξ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm, ← smul_eq_mul, ← φ.map_smul]
  have hpoly_ne0 : ∀ φ ∈ S, polyOf φ ≠ 0 := fun φ hφ h0 => by
    have hcoeff : ∀ i, φ (B_EΩ i) = 0 := fun i => by
      have hc := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single i 1)) h0
      rw [map_zero, map_sum, Finset.sum_eq_single i] at hc
      · rw [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one] at hc
        exact hc
      · intro j _ hji
        rw [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right (fun h => by
            have hj := DFunLike.congr_fun h j
            rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at hj
            exact one_ne_zero hj), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hS_ne0 φ hφ (B_EΩ.ext hcoeff)
  refine ⟨P, Finset.prod_ne_zero_iff.mpr hpoly_ne0, fun ξ => ?_⟩
  rw [hiff]
  dsimp only [P]
  rw [map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun φ _ => by rw [hpoly_eval]

/-- Helper: existence of a `k`-rational vector avoiding the kernels of finitely many nonzero
`Ω`-linear functionals under `e_Ω : Ω ⊗[k] E_k ≃ₗ[Ω] E_Ω`. -/
theorem exists_kRational_avoid_of
    {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [Infinite k]
    {E_k E_Ω : Type u} [AddCommGroup E_k] [AddCommGroup E_Ω]
    [instModk : Module k E_k] [instFin : Module.Finite k E_k] [instModΩ : Module Ω E_Ω]
    (e_Ω : (Ω ⊗[k] E_k) ≃ₗ[Ω] E_Ω)
    (S : Finset (E_Ω →ₗ[Ω] Ω)) (U : Set E_Ω) (f_pb : E_k → E_Ω)
    (hS_ne0 : ∀ φ ∈ S, φ ≠ 0) (he_one : ∀ v, e_Ω ((1 : Ω) ⊗ₜ[k] v) = f_pb v)
    (hiff : ∀ ξ, ξ ∈ U ↔ ∀ φ ∈ S, φ ξ ≠ 0) :
    ∃ ξ₀ : E_k, f_pb ξ₀ ∈ U := by
  classical
  let S_hyp : Finset (Submodule Ω (Ω ⊗[k] E_k)) :=
    S.image fun φ => LinearMap.ker (φ.comp e_Ω.toLinearMap)
  have hproper : ∀ H ∈ S_hyp, H ≠ ⊤ := fun H hH => by
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hH
    intro htop
    have hcomp0 : φ.comp e_Ω.toLinearMap = 0 := LinearMap.ker_eq_top.mp htop
    have hφ0 : φ = 0 := by
      ext x
      have h := LinearMap.congr_fun hcomp0 (e_Ω.symm x)
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e_Ω.apply_symm_apply, LinearMap.zero_apply] at h
      exact h
    exact hS_ne0 φ hφ hφ0
  obtain ⟨ξ₀, hξ₀⟩ := Deformation.exists_avoid_finite_subspaces_baseChange S_hyp hproper
  refine ⟨ξ₀, (hiff _).mpr fun φ hφ => ?_⟩
  have hmem : LinearMap.ker (φ.comp e_Ω.toLinearMap) ∈ S_hyp := Finset.mem_image_of_mem _ hφ
  have hnot := hξ₀ _ hmem
  rwa [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he_one] at hnot

/-- Helper: Zariski openness for finitely many nonzero linear functionals using an `Ω`-linear
base-change equivalence `e_Ω : Ω ⊗[k] E_k ≃ₗ[Ω] E_Ω`. -/
theorem exists_mvPolynomial_avoid_of
    {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {E_k E_Ω : Type u} [AddCommGroup E_k] [AddCommGroup E_Ω]
    [Module k E_k] [Module.Finite k E_k] [Module Ω E_Ω]
    (e_Ω : (Ω ⊗[k] E_k) ≃ₗ[Ω] E_Ω)
    (S : Finset (E_Ω →ₗ[Ω] Ω)) (U : Set E_Ω)
    (hS_ne0 : ∀ φ ∈ S, φ ≠ 0) (hiff : ∀ ξ, ξ ∈ U ↔ ∀ φ ∈ S, φ ξ ≠ 0) :
    ∃ (d : ℕ) (coord : E_Ω ≃ₗ[Ω] (Fin d → Ω)) (P : MvPolynomial (Fin d) Ω),
      P ≠ 0 ∧ ∀ ξ, ξ ∈ U ↔ MvPolynomial.eval (coord ξ) P ≠ 0 := by
  let B_EΩ := ((Module.finBasis k E_k).baseChange Ω).map e_Ω
  obtain ⟨P, hP_ne0, hP_iff⟩ := exists_mvPolynomial_of_functionals B_EΩ S U hS_ne0 hiff
  exact ⟨Module.finrank k E_k, B_EΩ.equivFun, P, hP_ne0, hP_iff⟩

/-- **Zariski openness**: `goodLocus π Ω` is the non-vanishing locus `D(P)` of a nonzero
polynomial `P : MvPolynomial _ Ω` in the coordinates of `(Module.finBasis k E_k).baseChange Ω`
transported along `extBaseChangeEquiv π Ω`. -/
theorem exists_mvPolynomial_goodLocus :
    ∃ (d : ℕ) (coord : LinearEquivOn Ω
        (extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
          (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
          (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1)
        (inferInstance : Module Ω (Fin d → Ω)))
      (P : MvPolynomial (Fin d) Ω),
      P ≠ 0 ∧ ∀ ξ, ξ ∈ goodLocus π Ω ↔ MvPolynomial.eval (coord ξ) P ≠ 0 := by
  let _instModk : Module k (Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) := extModuleOfLinear (schemeSectionLinear.{u} C.str)
    (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
  let _instFin : Module.Finite k (Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) := finiteDimensional_extOne_cotangent π
  let _instModΩ : Module Ω (Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) :=
    extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str) (curveCoverCotangentSheaf
      (CurveCover.baseChange Ω π)) (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1
  exact exists_mvPolynomial_avoid_of (extBaseChangeEquiv π Ω) (goodLocusFunctionals π Ω) (goodLocus π Ω)
    (fun _ hφ => ne_zero_of_mem_goodLocusFunctionals π Ω hφ) (mem_goodLocus_iff_forall_functional_ne_zero π Ω)

/-- Existence of a **`k`-rational cohomology class `ξ₀ : Ext¹_C(Ω_{C/D}, 𝒪_C)`** whose base change
`extPullbackMap π Ω ξ₀` lies in `goodLocus π Ω` (`exists_avoid_finite_subspaces_baseChange`). -/
theorem exists_kRational_goodLocus :
    ∃ ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1,
      extPullbackMap π Ω ξ₀ ∈ goodLocus π Ω := by
  let _instModk : Module k (Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) := extModuleOfLinear (schemeSectionLinear.{u} C.str)
    (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1
  let _instFin : Module.Finite k (Abelian.Ext.{u} (curveCoverCotangentSheaf π)
      (SheafOfModules.unit C.toScheme.ringCatSheaf) 1) := finiteDimensional_extOne_cotangent π
  let _instModΩ : Module Ω (Abelian.Ext.{u} (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
      (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1) :=
    extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str) (curveCoverCotangentSheaf
      (CurveCover.baseChange Ω π)) (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1
  exact exists_kRational_avoid_of (extBaseChangeEquiv π Ω) (goodLocusFunctionals π Ω) (goodLocus π Ω)
    (extPullbackMap π Ω) (fun _ hφ => ne_zero_of_mem_goodLocusFunctionals π Ω hφ)
    (extBaseChangeEquiv_tmul_one π Ω) (mem_goodLocus_iff_forall_functional_ne_zero π Ω)

/-- **Spencer Lemma 2.9**: over a field `k` of characteristic zero and an algebraically closed
extension `Ω / k`:
1. `goodLocus π Ω` is a nonempty Zariski-open subset of `Ext¹_{𝒪_{C_Ω}}(Ω_{C_Ω/D_Ω}, 𝒪_{C_Ω})`
   cut out by a nonzero multivariate polynomial;
2. there exists a `k`-rational class `ξ₀ : Ext¹_C(Ω_{C/D}, 𝒪_C)` whose base change `ξ_Ω` lies in
   `goodLocus π Ω` and therefore satisfies the nonvanishing (`goodMu ≠ 0` for `e_z ≥ 3`) and
   separation (`goodLam z₁ ≠ goodLam z₂` for distinct ramification points over the same branch
   point) conditions needed for simple branching on the generic fibre. -/
theorem lemma_2_9 :
    (∃ (d : ℕ) (coord : LinearEquivOn Ω
        (extModuleOfLinear (schemeSectionLinear.{u} (C.baseChange Ω).str)
          (curveCoverCotangentSheaf (CurveCover.baseChange Ω π))
          (SheafOfModules.unit (C.baseChange Ω).toScheme.ringCatSheaf) 1)
        (inferInstance : Module Ω (Fin d → Ω)))
      (P : MvPolynomial (Fin d) Ω),
      P ≠ 0 ∧ ∀ ξ, ξ ∈ goodLocus π Ω ↔ MvPolynomial.eval (coord ξ) P ≠ 0) ∧
    (∃ ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1,
      let ξ_Ω := extPullbackMap π Ω ξ₀
      ξ_Ω ∈ goodLocus π Ω ∧
      (∀ z : ramificationSupportFinset (CurveCover.baseChange Ω π),
        2 ≤ ramificationIdxAt (CurveCover.baseChange Ω π) z.1
          (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2)) ∧
      (∀ (z : ramificationSupportFinset (CurveCover.baseChange Ω π))
        (he3 : 3 ≤ ramificationIdxAt (CurveCover.baseChange Ω π) z.1
          (ne_genericPoint_of_mem_ramificationSupportFinset (CurveCover.baseChange Ω π) z.2)),
        goodMu π Ω z he3 ξ_Ω ≠ 0) ∧
      (∀ z₁ z₂ : ramificationSupportFinset (CurveCover.baseChange Ω π), z₁ ≠ z₂ →
        (CurveCover.baseChange Ω π).toHom.base z₁.1 = (CurveCover.baseChange Ω π).toHom.base z₂.1 →
        goodLam π Ω z₁ ξ_Ω ≠ goodLam π Ω z₂ ξ_Ω)) := by
  refine ⟨exists_mvPolynomial_goodLocus π Ω, ?_⟩
  obtain ⟨ξ₀, hgood⟩ := exists_kRational_goodLocus π Ω
  refine ⟨ξ₀, hgood, fun z => ramificationIdxAt_ge_two_of_mem (CurveCover.baseChange Ω π) z, hgood.1, hgood.2⟩

end GoodLocusAndLemma29

end SimplyBranched
