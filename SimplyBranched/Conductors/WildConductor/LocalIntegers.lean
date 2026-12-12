/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import Mathlib.Algebra.CharP.LocalRing
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Perfect
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Ultrametric Local Fields over `ℚ_[p]` and Valuation Rings

Valuation subrings `normRingOfIntegers`, discrete valuation ring data for finite extensions of
`ℚ_[p]`, and normed algebraic closure wrappers `NormedAlgCl` and `PadicAlgClExt`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.WildConductor

open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped TensorProduct IntermediateField NNReal Polynomial nonZeroDivisors

universe u

/-! ## Section 1: Ultrametric local fields over `ℚ_[p]` and valuation rings -/

section LocalIntegers

/-- The multiplicative valuation `x ↦ ‖x‖₊` on an ultrametric normed field. -/
def normValuation (L : Type*) [NontriviallyNormedField L] [IsUltrametricDist L] :
    Valuation L ℝ≥0 where
  toFun x := ‖x‖₊
  map_zero' := nnnorm_zero
  map_one' := nnnorm_one
  map_mul' := nnnorm_mul
  map_add_le_max' x y := by
    change (‖x + y‖ : ℝ) ≤ max ‖x‖ ‖y‖
    exact IsUltrametricDist.norm_add_le_max x y

/-- The valuation subring `{ x : L | ‖x‖ ≤ 1 }` of an ultrametric normed field `L`. -/
def normRingOfIntegers (L : Type*) [NontriviallyNormedField L]
    [IsUltrametricDist L] : ValuationSubring L :=
  (normValuation L).valuationSubring

lemma mem_normRingOfIntegers_iff {L : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] {x : L} :
    x ∈ normRingOfIntegers L ↔ ‖x‖ ≤ 1 := by
  change (‖x‖₊ : ℝ≥0) ≤ 1 ↔ ‖x‖ ≤ 1
  exact NNReal.coe_le_coe

lemma mem_maximalIdeal_normRingOfIntegers_iff {L : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] {x : normRingOfIntegers L} :
    x ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ↔ ‖(x : L)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists_inv]
  constructor
  · intro hnot
    by_contra! hle
    have hx1 : ‖(x : L)‖ = 1 := le_antisymm (mem_normRingOfIntegers_iff.mp x.2) hle
    have hx0 : (x : L) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx1
      exact zero_ne_one hx1
    have hinv : ‖(x : L)⁻¹‖ ≤ 1 := by rw [norm_inv, hx1, inv_one]
    exact hnot ⟨⟨(x : L)⁻¹, mem_normRingOfIntegers_iff.mpr hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · rintro hlt ⟨y, hy⟩
    have hmul : (x : L) * (y : L) = 1 := congrArg Subtype.val hy
    have hy1 : ‖(y : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp y.2
    have h1 : (1 : ℝ) = ‖(x : L)‖ * ‖(y : L)‖ := by rw [← norm_mul, hmul, norm_one]
    have hlt1 : ‖(x : L)‖ * ‖(y : L)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hy1) hlt
    linarith

/-- Ring homomorphism from `normRingOfIntegers M` to `normRingOfIntegers L` for a normed algebra. -/
def normRingOfIntegersMap {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra M L] :
    normRingOfIntegers M →+* normRingOfIntegers L where
  toFun x := ⟨algebraMap M L (x : M), mem_normRingOfIntegers_iff.mpr <| by
    rw [norm_algebraMap']
    exact mem_normRingOfIntegers_iff.mp x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

instance instAlgebraNormRingOfIntegers {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    Algebra (normRingOfIntegers M) (normRingOfIntegers L) :=
  (normRingOfIntegersMap (M := M) (L := L)).toAlgebra

lemma algebraMap_normRingOfIntegers_apply {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] (x : normRingOfIntegers M) :
    ((algebraMap (normRingOfIntegers M) (normRingOfIntegers L) x : normRingOfIntegers L) : L) =
      algebraMap M L (x : M) :=
  rfl

instance instIsScalarTowerNormRingOfIntegers {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra M L] :
    IsScalarTower (normRingOfIntegers M) (normRingOfIntegers L) L where
  smul_assoc x y z := by
    change ((x • y : normRingOfIntegers L) : L) * z = (x : M) • ((y : L) * z)
    rw [Algebra.smul_def, Algebra.smul_def]
    change algebraMap M L (x : M) * (y : L) * z = algebraMap M L (x : M) * ((y : L) * z)
    rw [mul_assoc]

instance instIsScalarTowerBaseNormRing {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra M L] :
    IsScalarTower (normRingOfIntegers M) M L where
  smul_assoc x y z := by
    change ((x : M) • y) • z = (x : M) • (y • z)
    rw [smul_assoc]

instance instIsScalarTowerNormRingTower {B M L : Type*} [NontriviallyNormedField B]
    [IsUltrametricDist B] [NontriviallyNormedField M] [IsUltrametricDist M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra B M] [NormedAlgebra M L] [NormedAlgebra B L] [IsScalarTower B M L] :
    IsScalarTower (normRingOfIntegers B) (normRingOfIntegers M) (normRingOfIntegers L) where
  smul_assoc x y z := by
    ext1
    change algebraMap M L (algebraMap B M (x : B) * (y : M)) * (z : L) =
      algebraMap B L (x : B) * (algebraMap M L (y : M) * (z : L))
    rw [map_mul, ← IsScalarTower.algebraMap_apply B M L, mul_assoc]

lemma algebraMap_normRingOfIntegers_injective {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra M L] :
    Function.Injective (algebraMap (normRingOfIntegers M) (normRingOfIntegers L)) := by
  intro x y hxy
  ext1
  apply (algebraMap M L).injective
  exact congrArg Subtype.val hxy

instance instFaithfulSMulNormRing {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    FaithfulSMul (normRingOfIntegers M) (normRingOfIntegers L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr algebraMap_normRingOfIntegers_injective

instance instIsTorsionFreeNormRing {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    Module.IsTorsionFree (normRingOfIntegers M) (normRingOfIntegers L) where
  isSMulRegular r hr x y hxy := by
    have hr0 : r ≠ 0 := hr.ne_zero
    have hmul : algebraMap (normRingOfIntegers M) (normRingOfIntegers L) r * x =
        algebraMap (normRingOfIntegers M) (normRingOfIntegers L) r * y := by
      simpa only [Algebra.smul_def] using hxy
    have hr_ne : algebraMap (normRingOfIntegers M) (normRingOfIntegers L) r ≠ 0 := by
      simpa only [map_zero] using
        (algebraMap_normRingOfIntegers_injective (M := M) (L := L)).ne hr0
    exact mul_left_cancel₀ hr_ne hmul

instance instLiesOverNormRing {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    (IsLocalRing.maximalIdeal (normRingOfIntegers L)).LiesOver
      (IsLocalRing.maximalIdeal (normRingOfIntegers M)) where
  over := by
    ext x
    rw [Ideal.mem_comap, mem_maximalIdeal_normRingOfIntegers_iff,
      mem_maximalIdeal_normRingOfIntegers_iff]
    change ‖(x : M)‖ < 1 ↔ ‖algebraMap M L (x : M)‖ < 1
    rw [norm_algebraMap']

instance instIsLocalHomNormRingOfIntegers {M L : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] :
    IsLocalHom (algebraMap (normRingOfIntegers M) (normRingOfIntegers L)) where
  map_nonunit x hx := by
    rw [isUnit_iff_exists_inv] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    have hxy : (x : M) ≠ 0 := by
      intro hx0
      have hsub : (algebraMap (normRingOfIntegers M) (normRingOfIntegers L) x : L) * (y : L) = 1 :=
        congrArg Subtype.val hy
      rw [algebraMap_normRingOfIntegers_apply, hx0, map_zero, zero_mul] at hsub
      exact zero_ne_one hsub
    have hnorm1 : ‖(x : M)‖ = 1 := by
      apply le_antisymm (mem_normRingOfIntegers_iff.mp x.2)
      have hy1 : ‖(y : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp y.2
      have hmul : algebraMap M L (x : M) * (y : L) = 1 := congrArg Subtype.val hy
      have h1 : ‖algebraMap M L (x : M)‖ * ‖(y : L)‖ = 1 := by
        rw [← norm_mul, hmul, norm_one]
      rw [norm_algebraMap'] at h1
      nlinarith [norm_pos_iff.mpr hxy]
    have hinv : ‖(x : M)⁻¹‖ ≤ 1 := by rw [norm_inv, hnorm1, inv_one]
    exact ⟨⟨(x : M)⁻¹, mem_normRingOfIntegers_iff.mpr hinv⟩, Subtype.ext (mul_inv_cancel₀ hxy)⟩

instance instIsFractionRingNormRingOfIntegers {M : Type*} [NontriviallyNormedField M]
    [IsUltrametricDist M] :
    IsFractionRing (normRingOfIntegers M) M := by
  refine IsFractionRing.of_field (normRingOfIntegers M) M fun z => ?_
  by_cases hz : ‖z‖ ≤ 1
  · exact ⟨⟨z, mem_normRingOfIntegers_iff.mpr hz⟩, 1, by simp⟩
  · have hz1 : 1 < ‖z‖ := lt_of_not_ge hz
    have hzinv : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz1.le
    exact ⟨1, ⟨z⁻¹, mem_normRingOfIntegers_iff.mpr hzinv⟩, by simp⟩

/-- Equivalence between `normRingOfIntegers ℚ_[p]` and `ℤ_[p]`. -/
def normRingOfIntegersPadicEquiv (p : ℕ) [Fact p.Prime] :
    normRingOfIntegers ℚ_[p] ≃+* ℤ_[p] where
  toFun x := ⟨(x : ℚ_[p]), mem_normRingOfIntegers_iff.mp x.2⟩
  invFun z := ⟨(z : ℚ_[p]), mem_normRingOfIntegers_iff.mpr z.norm_le_one⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

lemma isDiscreteValuationRing_normRingOfIntegers_padic (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing (normRingOfIntegers ℚ_[p]) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (normRingOfIntegersPadicEquiv p).symm

lemma finite_residueField_normRingOfIntegers_padic (p : ℕ) [Fact p.Prime] :
    Finite (IsLocalRing.ResidueField (normRingOfIntegers ℚ_[p])) := by
  have e : IsLocalRing.ResidueField (normRingOfIntegers ℚ_[p]) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv (normRingOfIntegersPadicEquiv p)).trans
      PadicInt.residueField
  exact Finite.of_equiv (ZMod p) e.symm.toEquiv

lemma charP_residueField_normRingOfIntegers_padic (p : ℕ) [Fact p.Prime] :
    CharP (IsLocalRing.ResidueField (normRingOfIntegers ℚ_[p])) p := by
  have e : ZMod p ≃+* IsLocalRing.ResidueField (normRingOfIntegers ℚ_[p]) :=
    PadicInt.residueField.symm.trans
      (IsLocalRing.ResidueField.mapEquiv (normRingOfIntegersPadicEquiv p)).symm
  exact charP_of_injective_ringHom e.toRingHom.injective p

/-- Norm-induced multiplicative algebra norm for any normed field extension `L / M`. -/
def normedAlgebraToMulAlgebraNorm (M L : Type*) [NontriviallyNormedField M]
    [NontriviallyNormedField L] [NormedAlgebra M L] :
    MulAlgebraNorm M L where
  toFun x := ‖x‖
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  map_one' := norm_one
  map_mul' := norm_mul
  smul' r x := norm_smul r x
  eq_zero_of_map_eq_zero' _x hx := norm_eq_zero.mp hx

lemma normRingOfIntegers_isIntegralClosure {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L] :
    IsIntegralClosure (normRingOfIntegers L) (normRingOfIntegers M) L where
  algebraMap_injective := Subtype.coe_injective
  isIntegral_iff {x} := by
    constructor
    · rintro ⟨q, hqm, hqe⟩
      have hx_le : ‖x‖ ≤ 1 := by
        let f : M[X] := q.map (algebraMap (normRingOfIntegers M) M)
        have hfm : f.Monic := hqm.map _
        have hfe : Polynomial.aeval x f = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have hc : (algebraMap M L).comp (algebraMap (normRingOfIntegers M) M) =
              algebraMap (normRingOfIntegers M) L :=
            IsScalarTower.algebraMap_eq (normRingOfIntegers M) M L
          simpa only [hc, ← Polynomial.aeval_def] using hqe
        let fn := normedAlgebraToMulAlgebraNorm M L
        have hpm : IsPowMul fn.toAlgebraNorm := fun a n _ => by
          change ‖a ^ n‖ = ‖a‖ ^ n
          exact norm_pow a n
        have hna : IsNonarchimedean fn.toAlgebraNorm := fun a b =>
          IsUltrametricDist.norm_add_le_max a b
        have hroot : fn.toAlgebraNorm x ≤ spectralValue f :=
          norm_root_le_spectralValue hpm hna hfm hfe
        have hsp : spectralValue f ≤ 1 := (spectralValue_le_one_iff hfm).mpr fun n => by
          rw [Polynomial.coeff_map]
          exact mem_normRingOfIntegers_iff.mp (q.coeff n).2
        exact le_trans hroot hsp
      exact ⟨⟨x, mem_normRingOfIntegers_iff.mpr hx_le⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      have hx : ‖(a : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp a.2
      have halg : IsIntegral M (a : L) := Algebra.IsIntegral.isIntegral (a : L)
      let f : M[X] := minpoly M (a : L)
      have hspec : spectralValue f ≤ 1 := by
        rw [NormedAlgebra.norm_eq_spectralNorm M] at hx
        exact hx
      have hcoeff : ∀ n, f.coeff n ∈ normRingOfIntegers M := fun n =>
        mem_normRingOfIntegers_iff.mpr ((spectralValue_le_one_iff (minpoly.monic halg)).mp hspec n)
      have hsub : (↑f.coeffs : Set M) ⊆ (normRingOfIntegers M).toSubring := by
        intro c hc
        obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
        exact hcoeff n
      let q : (normRingOfIntegers M)[X] := f.toSubring (normRingOfIntegers M).toSubring hsub
      refine ⟨q, (Polynomial.monic_toSubring _ _ _).mpr (minpoly.monic halg), ?_⟩
      rw [Polynomial.eval₂_eq_eval_map]
      have hmap : q.map (algebraMap (normRingOfIntegers M) L) =
          f.map (algebraMap M L) := by
        have hsub' : algebraMap (normRingOfIntegers M) L =
            (algebraMap M L).comp (Subring.subtype (normRingOfIntegers M).toSubring) := rfl
        rw [hsub', ← Polynomial.map_map, Polynomial.map_toSubring]
      rw [hmap, Polynomial.eval_map_algebraMap]
      exact minpoly.aeval M (a : L)

lemma integralClosure_isDedekindDomain_aux (A K L C : Type*) [CommRing A]
    [IsDedekindDomain A] [Field K] [Field L] [CommRing C] [IsDomain C]
    [Algebra A K] [Algebra K L] [Algebra A L] [Algebra A C] [Algebra C L]
    [IsScalarTower A K L] [IsScalarTower A C L] [IsFractionRing A K]
    [Algebra.IsSeparable K L] [FiniteDimensional K L] [IsIntegralClosure C A L] :
    IsDedekindDomain C :=
  IsIntegralClosure.isDedekindDomain A K L C

lemma integralClosure_finite_aux (A K L C : Type*) [CommRing A]
    [IsDedekindDomain A] [Field K] [Field L] [CommRing C] [IsDomain C]
    [Algebra A K] [Algebra K L] [Algebra A L] [Algebra A C] [Algebra C L]
    [IsScalarTower A K L] [IsScalarTower A C L] [IsFractionRing A K]
    [Algebra.IsSeparable K L] [FiniteDimensional K L] [IsIntegralClosure C A L] :
    Module.Finite A C :=
  IsIntegralClosure.finite A K L C

lemma isDedekindDomain_of_isDiscreteValuationRing_aux (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    IsDedekindDomain R :=
  inferInstance

lemma isDiscreteValuationRing_of_dedekind_not_field_aux (R : Type*) [CommRing R]
    [IsDedekindDomain R] [IsLocalRing R] (hnotF : ¬ IsField R) :
    IsDiscreteValuationRing R where
  not_a_field' := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq] at hnotF
    exact hnotF

lemma normRingOfIntegers_isDedekindDomain {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharZero M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L]
    (hD : IsDedekindDomain (normRingOfIntegers M)) :
    IsDedekindDomain (normRingOfIntegers L) :=
  @integralClosure_isDedekindDomain_aux (normRingOfIntegers M) M L (normRingOfIntegers L)
    _ hD _ _ _ _ _ _ _ _ _ _ _ _ _ _ (normRingOfIntegers_isIntegralClosure)

lemma normRingOfIntegers_module_finite {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharZero M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L]
    (hD : IsDedekindDomain (normRingOfIntegers M)) :
    Module.Finite (normRingOfIntegers M) (normRingOfIntegers L) :=
  @integralClosure_finite_aux (normRingOfIntegers M) M L (normRingOfIntegers L)
    _ hD _ _ _ _ _ _ _ _ _ _ _ _ _ _ (normRingOfIntegers_isIntegralClosure)

lemma normRingOfIntegers_not_isField {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] (hM : ¬ IsField (normRingOfIntegers M)) :
    ¬ IsField (normRingOfIntegers L) := by
  intro hL
  apply hM
  rw [IsLocalRing.isField_iff_maximalIdeal_eq] at hL ⊢
  ext x
  constructor
  · intro hx
    have hx' : algebraMap (normRingOfIntegers M) (normRingOfIntegers L) x ∈
        IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
      rw [mem_maximalIdeal_normRingOfIntegers_iff (L := L), algebraMap_normRingOfIntegers_apply,
        norm_algebraMap']
      exact mem_maximalIdeal_normRingOfIntegers_iff.mp hx
    rw [hL, Ideal.mem_bot] at hx'
    exact (algebraMap_normRingOfIntegers_injective (M := M) (L := L)) (by simpa using hx')
  · intro hx
    rw [Ideal.mem_bot] at hx
    rw [hx]
    exact zero_mem _

lemma normRingOfIntegers_isDiscreteValuationRing {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M] [CharZero M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L]
    (hDVR : IsDiscreteValuationRing (normRingOfIntegers M)) :
    IsDiscreteValuationRing (normRingOfIntegers L) := by
  have hDed_M : IsDedekindDomain (normRingOfIntegers M) :=
    @isDedekindDomain_of_isDiscreteValuationRing_aux (normRingOfIntegers M) _ _ hDVR
  have hD : IsDedekindDomain (normRingOfIntegers L) :=
    normRingOfIntegers_isDedekindDomain hDed_M
  have hnotF : ¬ IsField (normRingOfIntegers L) :=
    normRingOfIntegers_not_isField hDVR.not_isField
  exact @isDiscreteValuationRing_of_dedekind_not_field_aux (normRingOfIntegers L) _ hD
    inferInstance hnotF

lemma normRingOfIntegers_compactSpace {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [ProperSpace M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L] :
    CompactSpace (normRingOfIntegers L) := by
  have hP : ProperSpace L := FiniteDimensional.proper M L
  have hC : IsCompact (Metric.closedBall (0 : L) 1) := hP.isCompact_closedBall 0 1
  have hset : (normRingOfIntegers L : Set L) = Metric.closedBall (0 : L) 1 := by
    ext x
    simp [SetLike.mem_coe, mem_normRingOfIntegers_iff, Metric.mem_closedBall, dist_zero_right]
  rw [← isCompact_univ_iff, Subtype.isCompact_iff, Set.image_univ, Subtype.range_coe_subtype]
  rw [show {x : L | x ∈ normRingOfIntegers L} = Metric.closedBall 0 1 from hset]
  exact hC

lemma normRingOfIntegers_finite_residueField {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [ProperSpace M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L] :
    Finite (IsLocalRing.ResidueField (normRingOfIntegers L)) := by
  have hComp : CompactSpace (normRingOfIntegers L) :=
    normRingOfIntegers_compactSpace (M := M) (L := L)
  let π := IsLocalRing.residue (normRingOfIntegers L)
  have hOpenFiber : ∀ q : IsLocalRing.ResidueField (normRingOfIntegers L),
      IsOpen (π ⁻¹' {q}) := by
    intro q
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective q
    rw [isOpen_iff_mem_nhds]
    intro b hb
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hb
    have hball : Metric.ball b 1 ⊆ π ⁻¹' {π a} := by
      intro c hc
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hc
      have hsub : c - b ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) :=
        mem_maximalIdeal_normRingOfIntegers_iff.mpr hc
      have h0 : π (c - b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsub
      rw [map_sub, sub_eq_zero] at h0
      simpa [Set.mem_preimage, Set.mem_singleton_iff, hb] using h0
    exact Filter.mem_of_superset (Metric.ball_mem_nhds b zero_lt_one) hball
  obtain ⟨s, hs⟩ := (isCompact_univ_iff.mpr hComp).elim_finite_subcover
    (fun q => ⇑π ⁻¹' {q}) hOpenFiber (fun x _ => Set.mem_iUnion.mpr ⟨π x, rfl⟩)
  have hsurj : (s : Set (IsLocalRing.ResidueField (normRingOfIntegers L))) = Set.univ := by
    ext q
    simp only [Finset.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective q
    have ha := hs (Set.mem_univ a)
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop] at ha
    obtain ⟨q', hq', hqq⟩ := ha
    change π a ∈ s
    rw [hqq]
    exact hq'
  have hfin : Fintype (IsLocalRing.ResidueField (normRingOfIntegers L)) :=
    ⟨s, fun q => by rw [← Finset.mem_coe, hsurj]; exact Set.mem_univ q⟩
  exact @Finite.of_fintype _ hfin

lemma normRingOfIntegers_charP_residueField {M L : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra M L]
    (q : ℕ) [hC : CharP (IsLocalRing.ResidueField (normRingOfIntegers M)) q] :
    CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) q := by
  let f : IsLocalRing.ResidueField (normRingOfIntegers M) →+*
      IsLocalRing.ResidueField (normRingOfIntegers L) :=
    IsLocalRing.ResidueField.map (algebraMap (normRingOfIntegers M) (normRingOfIntegers L))
  exact charP_of_injective_ringHom f.injective q

/-- For any finite extension `K / ℚ_[p]`, `normRingOfIntegers K` is a DVR with finite
residue field of characteristic `p`. -/
lemma localFieldData_of_padicExt (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] :
    IsDiscreteValuationRing (normRingOfIntegers K) ∧
      CompleteSpace K ∧
      ProperSpace K ∧
      Finite (IsLocalRing.ResidueField (normRingOfIntegers K)) ∧
      CharP (IsLocalRing.ResidueField (normRingOfIntegers K)) p := by
  exact
    ⟨normRingOfIntegers_isDiscreteValuationRing (M := ℚ_[p]) (L := K)
       (isDiscreteValuationRing_normRingOfIntegers_padic p),
     FiniteDimensional.complete ℚ_[p] K,
     FiniteDimensional.proper ℚ_[p] K,
     normRingOfIntegers_finite_residueField (M := ℚ_[p]) (L := K),
     @normRingOfIntegers_charP_residueField ℚ_[p] K _ _ _ _ _ p
       (charP_residueField_normRingOfIntegers_padic p)⟩

/-- Wrapper around `AlgebraicClosure K` equipped with the unique spectral norm extending `K`.
Using a distinct `def` avoids any typeclass collision with `PadicAlgCl p` when `K = ℚ_[p]`. -/
def NormedAlgCl (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : Type _ :=
  AlgebraicClosure K

namespace NormedAlgCl

section Instances

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

instance instNontriviallyNormedField : NontriviallyNormedField (NormedAlgCl K) :=
  spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)

instance instNormedAlgebra : NormedAlgebra K (NormedAlgCl K) :=
  spectralNorm.normedAlgebra K (AlgebraicClosure K)

instance instIsAlgClosed : IsAlgClosed (NormedAlgCl K) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure K))

instance instIsAlgebraic : Algebra.IsAlgebraic K (NormedAlgCl K) :=
  inferInstanceAs (Algebra.IsAlgebraic K (AlgebraicClosure K))

instance instIsUltrametricDist : IsUltrametricDist (NormedAlgCl K) :=
  IsUltrametricDist.of_normedAlgebra K

instance instIsKrasner : IsKrasner K (NormedAlgCl K) :=
  IsKrasner.of_completeSpace K (NormedAlgCl K)

instance instNormedAlgebraIntermediateField (F : IntermediateField K (NormedAlgCl K)) :
    NormedAlgebra F (NormedAlgCl K) where
  norm_smul_le r x := by
    change ‖(r : NormedAlgCl K) * x‖ ≤ ‖r‖ * ‖x‖
    exact (norm_mul _ _).le

instance instIsUltrametricDistIntermediateField (F : IntermediateField K (NormedAlgCl K)) :
    IsUltrametricDist F where
  dist_triangle_max x y z :=
    IsUltrametricDist.dist_triangle_max (x : NormedAlgCl K) y z

instance instCompleteSpaceIntermediateField (F : IntermediateField K (NormedAlgCl K))
    [FiniteDimensional K F] :
    CompleteSpace F :=
  FiniteDimensional.complete K F

instance instIsKrasnerIntermediateField (F : IntermediateField K (NormedAlgCl K))
    [FiniteDimensional K F] :
    IsKrasner F (NormedAlgCl K) :=
  IsKrasner.of_completeSpace F (NormedAlgCl K)

end Instances

end NormedAlgCl


/-- Wrapper around `AlgebraicClosure K` for finite extensions `K / ℚ_[p]`, carrying spectral
norm and Krasner instances without requiring `[CompleteSpace K]` in signatures. -/
def PadicAlgClExt (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : Type _ :=
  AlgebraicClosure K

namespace PadicAlgClExt

section Instances

variable (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
  [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

instance instNontriviallyNormedField : NontriviallyNormedField (PadicAlgClExt p K) :=
  let _ : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)

instance instNormedAlgebra : NormedAlgebra K (PadicAlgClExt p K) :=
  let _ : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  spectralNorm.normedAlgebra K (AlgebraicClosure K)

instance instIsAlgClosed : IsAlgClosed (PadicAlgClExt p K) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure K))

instance instIsAlgebraic : Algebra.IsAlgebraic K (PadicAlgClExt p K) :=
  inferInstanceAs (Algebra.IsAlgebraic K (AlgebraicClosure K))

instance instIsUltrametricDist : IsUltrametricDist (PadicAlgClExt p K) :=
  IsUltrametricDist.of_normedAlgebra K

instance instNormedAlgebraIntermediateField (F : IntermediateField K (PadicAlgClExt p K)) :
    NormedAlgebra F (PadicAlgClExt p K) where
  norm_smul_le r x := by
    change ‖(r : PadicAlgClExt p K) * x‖ ≤ ‖r‖ * ‖x‖
    exact (norm_mul _ _).le

instance instIsUltrametricDistIntermediateField (F : IntermediateField K (PadicAlgClExt p K)) :
    IsUltrametricDist F where
  dist_triangle_max x y z :=
    IsUltrametricDist.dist_triangle_max (x : PadicAlgClExt p K) y z

end Instances

set_option backward.isDefEq.respectTransparency false in
/-- Canonical identification `Gal(K̄/K) ≃* (PadicAlgClExt p K ≃ₐ[K] PadicAlgClExt p K)`. -/
def absGalEquiv (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    Field.absoluteGaloisGroup K ≃* (PadicAlgClExt p K ≃ₐ[K] PadicAlgClExt p K) where
  toFun σ := { toRingEquiv := σ.toRingEquiv, commutes' := σ.commutes }
  invFun τ := { toRingEquiv := τ.toRingEquiv, commutes' := τ.commutes }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Restriction of `Field.absoluteGaloisGroup K` to a normal intermediate field
`L : IntermediateField K (PadicAlgClExt p K)`. -/
def absGalRestrictHom (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (PadicAlgClExt p K)) [Normal K L] :
    Field.absoluteGaloisGroup K →* (L ≃ₐ[K] L) :=
  (AlgEquiv.restrictNormalHom L).comp (absGalEquiv p K).toMonoidHom

end PadicAlgClExt

end LocalIntegers

end SimplyBranched.WildConductor
