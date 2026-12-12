/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.LocalMonogenicity
public import SimplyBranched.Conductors.DDMM.SemistableModelDef
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
public import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE
public import StacksFrontier.RingTheory.Etale.LiftSmoothMap
public import StacksFrontier.RingTheory.Henselian.EtaleLifting.HenselianRetraction
public import StacksFrontier.RingTheory.Henselian.HenselizationUniversalProperty
public import StacksFrontier.RingTheory.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import StacksFrontier.RingTheory.Henselian.StrictHenselization.OfHenselization
public import StacksFrontier.RingTheory.Smooth.RegularLocalRing.ClosedPointRegularity
public import StacksFrontier.RingTheory.Smooth.SmoothAt

/-!
# Strictly Henselian DVR Base `Rsh`, Fraction Field `Lnr`, and Smooth Point Lifting

For a finite extension `L : IntermediateField K (NormedAlgCl K)` of a `ℚ_[p]`-local field `K`:
1. `isAdicComplete_normRingOfIntegers`, `henselianLocalRing_normRingOfIntegers`, and
   `isHenselization_normRingOfIntegers`: `𝒪_L` is `𝔪_L`-adically complete, hence a
   `HenselianLocalRing` and its own henselization.
2. `StrictHenselizationDVR p L`, `strictHenselizationDVR p L`, `Lnr`, `embedAlgCl`, and
   `units_divisible_of_coprime`: strictly henselian DVR `Rsh` over `𝒪_L` (Stacks 0BSL + 0AP3)
   with residue field `≃+* residueAlgCl L`, algebraic fraction field `Lnr ↪ NormedAlgCl K`, and
   coprime-to-`p` unit divisibility.
3. `exists_algHom_of_smooth_of_henselian`, `exists_section_of_smooth_of_henselian`,
   `exists_algHom_of_flat_of_isRegularLocalRing_closedFibre`, `exists_kBarPoint_of_isClosed`,
   `exists_section_of_smoothKBarPoint`, and `exists_section_of_smoothPoint`: smooth-point lifting
   to `Spec Rsh`-sections of `ℋ ×_{Spec 𝒪_L} Spec Rsh`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor
open scoped Polynomial TensorProduct IntermediateField

universe u

/-! ## Section 1: Adic Completeness and Henselianness of `normRingOfIntegers L` -/

private lemma mem_maximalIdeal_pow_normRingOfIntegers_iff {L : Type*}
    [NontriviallyNormedField L] [IsUltrametricDist L] {ϖ : normRingOfIntegers L}
    (hϖ_max : IsLocalRing.maximalIdeal (normRingOfIntegers L) = Ideal.span {ϖ})
    (hϖ0 : (ϖ : L) ≠ 0) (x : normRingOfIntegers L) (n : ℕ) :
    x ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ n ↔ ‖(x : L)‖ ≤ ‖(ϖ : L)‖ ^ n := by
  rw [hϖ_max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨fun ⟨y, hy⟩ => ?_, fun hle => ?_⟩
  · subst hy
    change ‖(ϖ : L) ^ n * (y : L)‖ ≤ ‖(ϖ : L)‖ ^ n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n)
      (mem_normRingOfIntegers_iff.mp y.2)
  · have hy : ‖(x : L) / (ϖ : L) ^ n‖ ≤ 1 := by
      rw [norm_div, norm_pow]
      exact (div_le_one (pow_pos (norm_pos_iff.mpr hϖ0) n)).mpr hle
    exact ⟨⟨(x : L) / (ϖ : L) ^ n, mem_normRingOfIntegers_iff.mpr hy⟩,
      Subtype.ext (mul_div_cancel₀ (x : L) (pow_ne_zero n hϖ0)).symm⟩

/-- Any complete ultrametric field `L` whose valuation ring `𝒪_L` is a DVR is `𝔪_L`-adically
complete. -/
theorem isAdicComplete_normRingOfIntegers (L : Type*) [NontriviallyNormedField L]
    [IsUltrametricDist L] [CompleteSpace L] [IsDiscreteValuationRing (normRingOfIntegers L)] :
    IsAdicComplete (IsLocalRing.maximalIdeal (normRingOfIntegers L)) (normRingOfIntegers L) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := normRingOfIntegers L)
  have hϖ_max : IsLocalRing.maximalIdeal (normRingOfIntegers L) = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hϖ_lt : ‖(ϖ : L)‖ < 1 :=
    mem_maximalIdeal_normRingOfIntegers_iff.mp (hϖ_max ▸ Ideal.subset_span (Set.mem_singleton ϖ))
  have htend : Filter.Tendsto (fun n : ℕ => ‖(ϖ : L)‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hϖ_lt
  have hsmul_top : ∀ n : ℕ,
      (IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ n •
        (⊤ : Submodule (normRingOfIntegers L) (normRingOfIntegers L))) =
      IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ n := fun n => by
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · have h0 : ‖(x : L)‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend <|
      Filter.Eventually.of_forall fun n =>
        (mem_maximalIdeal_pow_normRingOfIntegers_iff hϖ_max hϖ_ne x n).mp
          (by simpa only [hsmul_top n, SModEq.zero] using hx n)
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  · have hdist : ∀ {m n : ℕ}, m ≤ n → dist (f m : L) (f n : L) ≤ ‖(ϖ : L)‖ ^ m := fun hmn => by
      rw [dist_eq_norm]
      exact (mem_maximalIdeal_pow_normRingOfIntegers_iff hϖ_max hϖ_ne (f _ - f _) _).mp
        (by simpa only [hsmul_top _, SModEq.sub_mem] using hf hmn)
    have hcauchy : CauchySeq (fun n : ℕ => (f n : L)) := Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      have hlt : ‖(ϖ : L)‖ ^ N < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (norm_nonneg _) N)] using hN N le_rfl
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases le_total m n with hmn | hnm
      · exact (hdist hmn).trans_lt ((pow_le_pow_of_le_one (norm_nonneg _) hϖ_lt.le hm).trans_lt hlt)
      · rw [dist_comm]
        exact (hdist hnm).trans_lt ((pow_le_pow_of_le_one (norm_nonneg _) hϖ_lt.le hn).trans_lt hlt)
    obtain ⟨ℓ, hℓ_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨⟨ℓ, mem_normRingOfIntegers_iff.mpr <| le_of_tendsto ((continuous_norm.tendsto ℓ).comp
      hℓ_tend) (Filter.Eventually.of_forall fun n => mem_normRingOfIntegers_iff.mp (f n).2)⟩,
      fun n => ?_⟩
    rw [hsmul_top n, SModEq.sub_mem, mem_maximalIdeal_pow_normRingOfIntegers_iff hϖ_max hϖ_ne]
    exact le_of_tendsto ((tendsto_const_nhds.sub hℓ_tend).norm)
      (Filter.eventually_atTop.mpr ⟨n, fun k hnk => by simpa only [dist_eq_norm] using hdist hnk⟩)

/-- A local ring complete with respect to its maximal ideal is a `HenselianLocalRing`. -/
theorem henselianLocalRing_of_isAdicComplete (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] : HenselianLocalRing R where
  is_henselian f hf a₀ hmem hderiv :=
    HenselianRing.is_henselian f hf a₀ hmem (hderiv.map (Ideal.Quotient.mk _))

/-- The valuation ring of any complete ultrametric DVR is a `HenselianLocalRing`. -/
theorem henselianLocalRing_normRingOfIntegers_of_dvr (L : Type*) [NontriviallyNormedField L]
    [IsUltrametricDist L] [CompleteSpace L] [IsDiscreteValuationRing (normRingOfIntegers L)] :
    HenselianLocalRing (normRingOfIntegers L) := by
  have _ := isAdicComplete_normRingOfIntegers L
  exact henselianLocalRing_of_isAdicComplete (normRingOfIntegers L)

/-- Any `HenselianLocalRing` is its own henselization. -/
theorem isHenselization_self (R : Type u) [CommRing R] [HenselianLocalRing R] :
    IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) R :=
  IsLocalRing.IsHenselization.of_ind_etale inferInstance
    ((CommAlgCat.etale.{u} R).le_ind _ (show Algebra.Etale R R from inferInstance))
    ⟨RingEquiv.refl _, fun _ => rfl⟩

/-- In any henselian local ring with algebraically closed residue field, every unit is an
`m`-th power whenever `m` is invertible in the residue field. -/
theorem henselian_units_divisible_of_isUnit_nat {R : Type*} [CommRing R]
    [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]
    {m : ℕ} (hm : IsUnit (m : IsLocalRing.ResidueField R)) (u : Rˣ) :
    ∃ v : Rˣ, v ^ m = u := by
  have hm0 : m ≠ 0 := fun h0 => hm.ne_zero (by simp [h0])
  let f : R[X] := Polynomial.X ^ m - Polynomial.C (u : R)
  have hubar_ne : IsLocalRing.residue R (u : R) ≠ 0 := (u.isUnit.map (IsLocalRing.residue R)).ne_zero
  obtain ⟨vbar, hvbar⟩ := IsAlgClosed.exists_pow_nat_eq (IsLocalRing.residue R (u : R))
    (Nat.pos_of_ne_zero hm0)
  have hvbar_ne : vbar ≠ 0 := fun h0 => hubar_ne (by rw [← hvbar, h0, zero_pow hm0])
  obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective vbar
  have hmem : f.eval a₀ ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      map_sub, map_pow, ha₀, hvbar, sub_self]
  have hderiv : IsUnit (f.derivative.eval a₀) := by
    by_contra hnu
    have h0 : IsLocalRing.residue R (f.derivative.eval a₀) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hcalc : f.derivative.eval a₀ = (m : R) * a₀ ^ (m - 1) := by
      simp [f, Polynomial.derivative_X_pow]
    rw [hcalc, map_mul, map_natCast, map_pow, ha₀] at h0
    exact (mul_eq_zero.mp h0).elim hm.ne_zero (pow_ne_zero (m - 1) hvbar_ne)
  obtain ⟨a, ha_root, _⟩ :=
    HenselianLocalRing.is_henselian f (Polynomial.monic_X_pow_sub_C (u : R) hm0) a₀ hmem hderiv
  have ha_pow : a ^ m = (u : R) := by
    simpa [f, Polynomial.IsRoot.def, sub_eq_zero] using ha_root
  have ha_unit : IsUnit a := (isUnit_pow_iff hm0).mp (ha_pow ▸ u.isUnit)
  exact ⟨ha_unit.unit, Units.ext (by simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec])⟩

lemma isTorsionFree_of_field (F M : Type*) [Field F] [AddCommMonoid M] [Module F M] :
    Module.IsTorsionFree F M :=
  ⟨fun r hr _ _ hxy => by
    have hr0 : r ≠ 0 := fun h0 => zero_ne_one (hr.1 (by dsimp only; rw [h0, zero_mul, zero_mul]))
    simpa only [inv_smul_smul₀ hr0] using congrArg (r⁻¹ • ·) hxy⟩

/-- `normRingOfIntegers L` is a DVR for any finite extension `L ≤ NormedAlgCl K`. -/
theorem isDiscreteValuationRing_normRingOfIntegers (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] :
    IsDiscreteValuationRing (normRingOfIntegers L) := by
  have hCharK : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact @normRingOfIntegers_isDiscreteValuationRing K L _ _ inferInstance hCharK _ _ _ _
    (localFieldData_of_padicExt p K).1

/-- `normRingOfIntegers L` is a `HenselianLocalRing`. -/
theorem henselianLocalRing_normRingOfIntegers (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] :
    HenselianLocalRing (normRingOfIntegers L) := by
  have _ := isDiscreteValuationRing_normRingOfIntegers p L
  exact henselianLocalRing_normRingOfIntegers_of_dvr L

/-- `normRingOfIntegers L` is its own henselization. -/
theorem isHenselization_normRingOfIntegers (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] :
    IsLocalRing.IsHenselization (normRingOfIntegers L)
      (IsLocalRing.ResidueField (normRingOfIntegers L)) (normRingOfIntegers L) := by
  have _ := henselianLocalRing_normRingOfIntegers p L
  exact isHenselization_self (normRingOfIntegers L)

/-- The algebraically closed residue field `residueAlgCl L` has characteristic `p`. -/
theorem charP_residueAlgCl (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) :
    CharP (residueAlgCl L) p := by
  have _ : CharP (IsLocalRing.ResidueField (normRingOfIntegers K)) p :=
    (localFieldData_of_padicExt p K).2.2.2.2
  have _ : CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p :=
    normRingOfIntegers_charP_residueField (M := K) (L := L) p
  exact charP_of_injective_algebraMap
    (algebraMap (IsLocalRing.ResidueField (normRingOfIntegers L)) (residueAlgCl L)).injective p

/-! ## Section 2: `StrictHenselizationDVR` Package, `Lnr`, and Coprime Unit Divisibility -/

/-- Packaged strict henselization `Rsh` of `𝒪_L = normRingOfIntegers L` with residue field
`residueAlgCl L`, carrying its strictly henselian DVR structure and residue compatibility. -/
structure StrictHenselizationDVR (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] where
  Rsh : Type u
  [commRing : CommRing Rsh]
  [isLocalRing : IsLocalRing Rsh]
  [henselian : HenselianLocalRing Rsh]
  [algebra : Algebra (normRingOfIntegers L) Rsh]
  [isLocalHom : IsLocalHom (algebraMap (normRingOfIntegers L) Rsh)]
  [isDomain : IsDomain Rsh]
  [isDVR : IsDiscreteValuationRing Rsh]
  [isHenselization : IsLocalRing.IsHenselization (normRingOfIntegers L) (residueAlgCl L) Rsh]
  [isIntegral : Algebra.IsIntegral (normRingOfIntegers L) Rsh]
  resEquiv : IsLocalRing.ResidueField Rsh ≃+* residueAlgCl L
  resEquiv_compat : ∀ x : normRingOfIntegers L,
    resEquiv (IsLocalRing.residue Rsh (algebraMap (normRingOfIntegers L) Rsh x)) =
      algebraMap (IsLocalRing.ResidueField (normRingOfIntegers L)) (residueAlgCl L)
        (IsLocalRing.residue (normRingOfIntegers L) x)

attribute [instance] StrictHenselizationDVR.commRing StrictHenselizationDVR.isLocalRing
  StrictHenselizationDVR.henselian StrictHenselizationDVR.algebra
  StrictHenselizationDVR.isLocalHom StrictHenselizationDVR.isDomain
  StrictHenselizationDVR.isDVR StrictHenselizationDVR.isHenselization
  StrictHenselizationDVR.isIntegral

/-- Existence of `StrictHenselizationDVR p L` via Stacks 0BSL and Stacks 0AP3. -/
theorem exists_strictHenselizationDVR (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] :
    Nonempty (StrictHenselizationDVR p L) := by
  let 𝒪 := normRingOfIntegers L
  have hProperK : ProperSpace K := (localFieldData_of_padicExt p K).2.2.1
  have _ : IsDiscreteValuationRing 𝒪 := isDiscreteValuationRing_normRingOfIntegers p L
  have hFinRes : Finite (IsLocalRing.ResidueField 𝒪) :=
    @normRingOfIntegers_finite_residueField K L _ _ hProperK _ _ _ _
  have _ : PerfectField (IsLocalRing.ResidueField 𝒪) := @PerfectField.ofFinite _ _ hFinRes
  have _ : HenselianLocalRing 𝒪 := henselianLocalRing_normRingOfIntegers p L
  have _ : IsLocalRing.IsHenselization 𝒪 (IsLocalRing.ResidueField 𝒪) 𝒪 :=
    isHenselization_normRingOfIntegers p L
  obtain ⟨_, _, _, Rsh, hComm, hLoc, hAlgR, hAlgRh, hTower, A, _, ι,
    _, _, _, _, _, _, hSurj, hHens, _, _, hIsHensR⟩ :=
    IsLocalRing.IsHenselization.exists_strictHenselization_iUnion_finiteEtale.{u, u}
      𝒪 𝒪 (residueAlgCl L)
  let _ : CommRing Rsh := hComm; let _ : IsLocalRing Rsh := hLoc
  let _ : HenselianLocalRing Rsh := hHens
  let ιRing : ∀ κ', A κ' →+* Rsh := fun κ' =>
    let _ : Algebra 𝒪 Rsh := hAlgRh
    (ι κ').toRingHom
  have hι_comm : ∀ κ' (r : 𝒪), ιRing κ' (algebraMap 𝒪 (A κ') r) = @algebraMap 𝒪 Rsh _ _ hAlgRh r :=
    fun κ' r =>
      let _ : Algebra 𝒪 Rsh := hAlgRh
      (ι κ').commutes r
  let _ : Algebra 𝒪 Rsh := hAlgR
  have _ : IsLocalRing.IsHenselization 𝒪 (residueAlgCl L) Rsh := hIsHensR
  have _ : IsLocalHom (algebraMap 𝒪 Rsh) :=
    IsLocalRing.IsHenselization.isLocalHom (L := residueAlgCl L)
  obtain ⟨hDom, hDVR⟩ := (isDiscreteValuationRing_iff_henselizations 𝒪 𝒪 Rsh (residueAlgCl L)).2.mp
    ⟨inferInstance, inferInstance⟩
  obtain ⟨e_res, he_res⟩ :=
    IsLocalRing.IsHenselization.exists_residueFieldEquiv (R := 𝒪) (L := residueAlgCl L) (Rh := Rsh)
  have halg_eq : ∀ r : 𝒪, @algebraMap 𝒪 Rsh _ _ hAlgR r = @algebraMap 𝒪 Rsh _ _ hAlgRh r :=
    fun r => by
      have h := hTower.smul_assoc r (1 : 𝒪) (1 : Rsh)
      rw [smul_eq_mul, mul_one, hAlgRh.smul_def' r 1, hAlgRh.smul_def' 1 1, map_one, mul_one,
        mul_one, hAlgR.smul_def' r 1, mul_one] at h
      exact h.symm
  have hInt : Algebra.IsIntegral 𝒪 Rsh := ⟨fun x => by
    obtain ⟨κ', a, rfl⟩ := hSurj x
    have _ : Algebra.IsIntegral 𝒪 (A κ') := Algebra.IsIntegral.of_finite 𝒪 (A κ')
    obtain ⟨q, hq_monic, hq_eval⟩ := Algebra.IsIntegral.isIntegral (R := 𝒪) a
    refine ⟨q, hq_monic, ?_⟩
    have hcomp : (ιRing κ').comp (algebraMap 𝒪 (A κ')) = @algebraMap 𝒪 Rsh _ _ hAlgR := by
      ext r; exact (hι_comm κ' r).trans (halg_eq r).symm
    have h0 : ιRing κ' (Polynomial.eval₂ (algebraMap 𝒪 (A κ')) a q) = 0 := by
      rw [hq_eval, map_zero]
    rwa [Polynomial.hom_eval₂, hcomp] at h0⟩
  exact ⟨{
    Rsh := Rsh, commRing := hComm, isLocalRing := hLoc, henselian := hHens,
    algebra := hAlgR, isLocalHom := inferInstance, isDomain := hDom, isDVR := hDVR,
    isHenselization := hIsHensR, isIntegral := hInt, resEquiv := e_res.symm,
    resEquiv_compat := fun x => by rw [← he_res x, RingEquiv.symm_apply_apply] }⟩

/-- Chosen strict henselization DVR `Rsh` of `normRingOfIntegers L`. -/
def strictHenselizationDVR (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] :
    StrictHenselizationDVR p L :=
  Classical.choice (exists_strictHenselizationDVR p L)

namespace StrictHenselizationDVR

variable {p : ℕ} [Fact p.Prime] {K : Type u}
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  (S : StrictHenselizationDVR p L)

/-- The maximal ideal of `Rsh` is extended from `𝒪_L`. -/
theorem map_maximalIdeal :
    (IsLocalRing.maximalIdeal (normRingOfIntegers L)).map
        (algebraMap (normRingOfIntegers L) S.Rsh) = IsLocalRing.maximalIdeal S.Rsh :=
  IsLocalRing.IsHenselization.map_maximalIdeal (L := residueAlgCl L)

/-- Any uniformizer `ϖ` of `𝒪_L` generates `IsLocalRing.maximalIdeal S.Rsh`. -/
theorem maximalIdeal_eq_span_uniformizer {ϖ : normRingOfIntegers L} (hϖ : Irreducible ϖ) :
    IsLocalRing.maximalIdeal S.Rsh = Ideal.span {algebraMap (normRingOfIntegers L) S.Rsh ϖ} := by
  have _ := isDiscreteValuationRing_normRingOfIntegers p L
  rw [← S.map_maximalIdeal, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
    Ideal.map_span, Set.image_singleton]

/-- The residue field of `Rsh` is algebraically closed. -/
instance instIsAlgClosedResidueField : IsAlgClosed (IsLocalRing.ResidueField S.Rsh) :=
  IsAlgClosed.of_ringEquiv (residueAlgCl L) (IsLocalRing.ResidueField S.Rsh) S.resEquiv.symm

/-- The structure homomorphism `𝒪_L → Rsh` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap (normRingOfIntegers L) S.Rsh) := by
  have _ : Module.FaithfullyFlat (normRingOfIntegers L) S.Rsh :=
    IsLocalRing.IsHenselization.faithfullyFlat (L := residueAlgCl L)
  exact (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).injective

/-- The fraction field `Lnr := FractionRing Rsh` (maximal unramified extension of `L`). -/
abbrev Lnr : Type u := FractionRing S.Rsh

lemma algebraMap_to_Lnr_injective :
    Function.Injective ((algebraMap S.Rsh S.Lnr).comp (algebraMap (normRingOfIntegers L) S.Rsh)) :=
  (IsFractionRing.injective S.Rsh S.Lnr).comp S.algebraMap_injective

instance instAlgebraLLnr : Algebra L S.Lnr :=
  (IsFractionRing.lift (A := normRingOfIntegers L) (K := L) S.algebraMap_to_Lnr_injective).toAlgebra

instance instAlgebraKLnr : Algebra K S.Lnr :=
  ((algebraMap L S.Lnr).comp (algebraMap K L)).toAlgebra

instance instIsScalarTowerKLLnr : IsScalarTower K L S.Lnr :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsScalarTowerOLLLnr : IsScalarTower (normRingOfIntegers L) L S.Lnr :=
  IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply (normRingOfIntegers L) S.Rsh S.Lnr]
    change algebraMap S.Rsh S.Lnr (algebraMap (normRingOfIntegers L) S.Rsh r) =
      IsFractionRing.lift (A := normRingOfIntegers L) (K := L)
        S.algebraMap_to_Lnr_injective (algebraMap (normRingOfIntegers L) L r)
    rw [IsFractionRing.lift_algebraMap]; rfl

/-- `Lnr = FractionRing Rsh` is algebraic over `L`. -/
instance instIsAlgebraicLLnr : Algebra.IsAlgebraic L S.Lnr := by
  have _ : Module.IsTorsionFree (normRingOfIntegers L) S.Lnr :=
    ⟨fun r hr x y hxy => by
      have hr0 : algebraMap (normRingOfIntegers L) S.Lnr r ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply (normRingOfIntegers L) S.Rsh S.Lnr]
        intro h
        have hr_eq : r = 0 := S.algebraMap_to_Lnr_injective <| h.trans
          (map_zero ((algebraMap S.Rsh S.Lnr).comp (algebraMap (normRingOfIntegers L) S.Rsh))).symm
        exact zero_ne_one (hr.1 (by dsimp only; rw [hr_eq, zero_mul, zero_mul]))
      exact mul_left_cancel₀ hr0 (by simpa only [Algebra.smul_def] using hxy)⟩
  have _ : Algebra.IsAlgebraic (normRingOfIntegers L) S.Lnr :=
    (IsFractionRing.isAlgebraic_iff' (normRingOfIntegers L) S.Rsh S.Lnr).mp inferInstance
  exact (IsFractionRing.comap_isAlgebraic_iff (A := normRingOfIntegers L) (K := L)
    (C := S.Lnr)).mp inferInstance

/-- An `L`-algebra embedding `Lnr →ₐ[L] NormedAlgCl K` extending `L ↪ NormedAlgCl K`. -/
def embedAlgCl : S.Lnr →ₐ[L] NormedAlgCl K := by
  have _ : Module.IsTorsionFree L S.Lnr := isTorsionFree_of_field L S.Lnr
  have _ : Module.IsTorsionFree L (NormedAlgCl K) := isTorsionFree_of_field L (NormedAlgCl K)
  exact IsAlgClosed.lift

theorem embedAlgCl_injective : Function.Injective S.embedAlgCl := S.embedAlgCl.toRingHom.injective

/-- The `K`-algebra embedding `Lnr →ₐ[K] NormedAlgCl K` extending `L ↪ NormedAlgCl K`. -/
def embedAlgClK : S.Lnr →ₐ[K] NormedAlgCl K := S.embedAlgCl.restrictScalars K

theorem embedAlgCl_algebraMap_L (x : L) :
    S.embedAlgCl (algebraMap L S.Lnr x) = (x : NormedAlgCl K) := S.embedAlgCl.commutes x

/-- If `m : ℕ` is a unit in `residueAlgCl L`, then every unit of `S.Rsh` is an `m`-th power. -/
theorem units_divisible_of_coprime {m : ℕ} (hm : IsUnit (m : residueAlgCl L)) (u : S.Rshˣ) :
    ∃ v : S.Rshˣ, v ^ m = u :=
  henselian_units_divisible_of_isUnit_nat
    (by simpa only [map_natCast] using hm.map S.resEquiv.symm.toRingHom) u

/-- If `p ∤ m`, then every unit of `S.Rsh` is an `m`-th power. -/
theorem units_divisible_of_not_dvd {m : ℕ} (hm : ¬ p ∣ m) (u : S.Rshˣ) :
    ∃ v : S.Rshˣ, v ^ m = u := by
  have _ : CharP (residueAlgCl L) p := charP_residueAlgCl p L
  exact S.units_divisible_of_coprime
    (isUnit_iff_ne_zero.mpr (mt (CharP.cast_eq_zero_iff (residueAlgCl L) p m).mp hm)) u

/-- For any prime `ℓ ≠ p` and `n : ℕ`, every unit of `S.Rsh` is an `ℓ ^ n`-th power. -/
theorem units_divisible_of_prime_pow {ℓ : ℕ} [Fact ℓ.Prime] (hpl : p ≠ ℓ) (n : ℕ)
    (u : S.Rshˣ) : ∃ v : S.Rshˣ, v ^ (ℓ ^ n) = u :=
  S.units_divisible_of_not_dvd
    (fun h => hpl ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
      (Fact.out : ℓ.Prime)).mp ((Fact.out : p.Prime).dvd_of_dvd_pow h))) u

end StrictHenselizationDVR

/-! ## Section 3: Smooth & Flat-Regular-Fibre Lifting over Henselian Local Rings -/

private lemma isRegularLocalRing_localization_of_eq_comap {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {p : Ideal B} [p.IsPrime] {q : Ideal A} [q.IsPrime]
    (hq : q = p.comap e) [IsRegularLocalRing (Localization.AtPrime p)] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  subst hq
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (p.comap e))
      (Localization.AtPrime p) e (e.map_primeCompl_comap_eq p)).symm

/-- **Affine smooth lifting over a henselian local ring** (Stacks 07M7 + 08HQ). -/
theorem exists_algHom_of_smooth_of_henselian (R : Type u) [CommRing R] [HenselianLocalRing R]
    {B : Type u} [CommRing B] [Algebra R B] [Algebra.Smooth R B]
    (f : B →ₐ[R] IsLocalRing.ResidueField R) :
    ∃ g : B →ₐ[R] R, (IsLocalRing.residue R).comp g.toRingHom = f.toRingHom := by
  let f₀ : B →ₐ[R] R ⧸ IsLocalRing.maximalIdeal R :=
    { toRingHom := f.toRingHom, commutes' := f.commutes }
  obtain ⟨A', hA'ring, hA'alg, hA'et, hq, f', hf'⟩ :=
    exists_etale_lift_of_smooth (IsLocalRing.maximalIdeal R) f₀
  let _ : CommRing A' := hA'ring; let _ : Algebra R A' := hA'alg
  have _ : Algebra.Etale R A' := hA'et
  let J : Ideal A' := (IsLocalRing.maximalIdeal R).map (algebraMap R A')
  let q : (R ⧸ IsLocalRing.maximalIdeal R) →+* (A' ⧸ J) :=
    Ideal.quotientMap J (algebraMap R A') Ideal.le_comap_map
  have hJmax : J.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mpr <|
    MulEquiv.isField (Ideal.Quotient.field (IsLocalRing.maximalIdeal R)).toIsField
      (RingEquiv.ofBijective q hq).symm.toMulEquiv
  have _ : J.IsPrime := hJmax.isPrime
  have hlo : J.comap (algebraMap R A') = IsLocalRing.maximalIdeal R :=
    ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le
      (Ideal.comap_isPrime (algebraMap R A') J).ne_top Ideal.le_comap_map).symm
  have hbij : Function.Bijective
      (Ideal.ResidueField.map (IsLocalRing.maximalIdeal R) J (algebraMap R A') hlo.symm) :=
    ⟨RingHom.injective _, fun w => by
      obtain ⟨a, rfl⟩ := Ideal.algebraMap_residueField_surjective J w
      obtain ⟨b, hb⟩ := hq.2 (Ideal.Quotient.mk J a)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨algebraMap R (IsLocalRing.maximalIdeal R).ResidueField r, ?_⟩
      rw [Ideal.ResidueField.map_algebraMap, ← sub_eq_zero, ← map_sub,
        Ideal.algebraMap_residueField_eq_zero]
      exact Ideal.Quotient.eq.mp (Ideal.quotientMap_mk.symm.trans hb)⟩
  obtain ⟨σ₀, hσ₀⟩ := henselian_etale_retraction R A' J hlo hbij
  refine ⟨σ₀.comp f', RingHom.ext fun b => ?_⟩
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (σ₀ (f' b)) = f₀ b
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f₀ b)
  have hmemJ : f' b - algebraMap R A' r ∈ J := Ideal.Quotient.eq.mp <|
    (RingHom.congr_fun hf' b).symm.trans
      (by rw [RingHom.comp_apply, show f₀.toRingHom b = f₀ b from rfl, ← hr]
          exact Ideal.quotientMap_mk)
  refine hr ▸ Ideal.Quotient.eq.mpr ?_
  simpa only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using
    (show f' b - algebraMap R A' r ∈ (IsLocalRing.maximalIdeal R).comap σ₀.toRingHom from
      hσ₀.symm ▸ hmemJ)

/-- **Scheme smooth lifting over a henselian local ring**: a residue-field point `y` of a
smooth `Spec R`-scheme `Y ⟶ Spec R` extends to a section `σ : Spec R ⟶ Y` lifting `y`. -/
theorem exists_section_of_smooth_of_henselian (R : Type u) [CommRing R] [HenselianLocalRing R]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of R)) [Smooth p]
    (y : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Y)
    (hy : y ≫ p = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :
    ∃ σ : Spec (.of R) ⟶ Y,
      σ ≫ p = 𝟙 _ ∧ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ σ = y := by
  let pt : Spec (.of (IsLocalRing.ResidueField R)) := IsLocalRing.closedPoint _
  obtain ⟨V, hV, hpt, -⟩ := exists_isAffineOpen_mem_and_subset (x := y pt) (U := ⊤) trivial
  have hrange : Set.range y ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]; rintro _ ⟨q, rfl⟩; exact (Subsingleton.elim q pt).symm ▸ hpt
  let z := IsOpenImmersion.lift hV.fromSpec y hrange
  have e : V ≤ p ⁻¹ᵁ ⊤ := by simp
  let φ : CommRingCat.of R ⟶ Γ(Y, V) := (Scheme.ΓSpecIso (.of R)).inv ≫ p.appLE ⊤ V e
  let _ : Algebra R Γ(Y, V) := φ.hom.toAlgebra
  have _ : Algebra.Smooth R Γ(Y, V) :=
    (RingHom.Smooth.comp
      (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv))
      (HasRingHomProperty.appLE (P := @Smooth) p inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩
        e)).toAlgebra
  let ψ : Γ(Y, V) ⟶ CommRingCat.of (IsLocalRing.ResidueField R) := Spec.preimage z
  have htop : (isAffineOpen_top (Spec (.of R))).fromSpec =
      Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hsq := IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top (Spec (.of R))) hV e
  have hψ : ψ.hom.comp φ.hom = IsLocalRing.residue R :=
    congrArg CommRingCat.Hom.hom <| Spec.map_injective <|
      show Spec.map (φ ≫ ψ) = Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) from by
        dsimp only [φ, ψ, z]
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_comp, ← htop, hsq, ← Category.assoc,
          IsOpenImmersion.lift_fac, hy]
  obtain ⟨g, hg⟩ := exists_algHom_of_smooth_of_henselian R
    ({ toRingHom := ψ.hom, commutes' := DFunLike.congr_fun hψ } : Γ(Y, V) →ₐ[R] _)
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, ← hsq, ← Spec.map_comp_assoc]
    have hcomp : p.appLE ⊤ V e ≫ CommRingCat.ofHom g.toRingHom = (Scheme.ΓSpecIso (.of R)).hom := by
      have hg' : φ ≫ CommRingCat.ofHom g.toRingHom = 𝟙 _ := by ext r; exact g.commutes r
      rw [← Iso.hom_inv_id_assoc (Scheme.ΓSpecIso (.of R)) (p.appLE ⊤ V e), Category.assoc]
      change (Scheme.ΓSpecIso (.of R)).hom ≫ φ ≫ _ = _; rw [hg', Category.comp_id]
    rw [hcomp, htop, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  · rw [← Category.assoc, ← Spec.map_comp,
      show CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (IsLocalRing.residue R) = ψ from by
        ext b; exact RingHom.congr_fun hg b]
    dsimp only [ψ, z]; rw [Spec.map_preimage, IsOpenImmersion.lift_fac]

/-- **Affine flat + finite-presentation regular-closed-fibre lifting over a henselian local ring
with algebraically closed residue field** (Stacks 00TS + 00TF + 07M7 + 08HQ). -/
theorem exists_algHom_of_flat_of_isRegularLocalRing_closedFibre
    (R : Type u) [CommRing R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {B : Type u} [CommRing B] [Algebra R B] [Module.Flat R B]
    [Algebra.FinitePresentation R B]
    (ψ : B →ₐ[R] IsLocalRing.ResidueField R)
    (Q : Ideal (IsLocalRing.ResidueField R ⊗[R] B)) [Q.IsPrime]
    (hQ : Q = RingHom.ker (Algebra.TensorProduct.lift (AlgHom.id (IsLocalRing.ResidueField R) _) ψ
      (fun _ _ => Commute.all _ _)).toRingHom)
    (hreg : IsRegularLocalRing (Localization.AtPrime Q)) :
    ∃ g : B →ₐ[R] R, (IsLocalRing.residue R).comp g.toRingHom = ψ.toRingHom := by
  let k := IsLocalRing.ResidueField R; let k' := (IsLocalRing.maximalIdeal R).ResidueField
  let χ : (k ⊗[R] B) →ₐ[k] k :=
    Algebra.TensorProduct.lift (AlgHom.id k k) ψ (fun _ _ => Commute.all _ _)
  have hχ_surj : Function.Surjective χ.toRingHom := fun c => ⟨c ⊗ₜ[R] (1 : B), by simp [χ]⟩
  have _ : Q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr <| by
    rw [hQ]
    exact MulEquiv.isField (Field.toIsField k) (RingHom.quotientKerEquivOfSurjective hχ_surj).toMulEquiv
  have _ : IsRegularLocalRing (Localization.AtPrime Q) := hreg
  let e_k_ring : k ≃+* k' := RingEquiv.ofBijective (algebraMap (R ⧸ IsLocalRing.maximalIdeal R) k')
    (IsLocalRing.maximalIdeal R).bijective_algebraMap_quotient_residueField
  have _ : IsAlgClosed k' := IsAlgClosed.of_ringEquiv k k' e_k_ring
  let e_fib : (k ⊗[R] B) ≃ₐ[R] ((IsLocalRing.maximalIdeal R).Fiber B) :=
    Algebra.TensorProduct.congr (AlgEquiv.ofRingEquiv (f := e_k_ring) fun _ => rfl)
      (AlgEquiv.refl (R := R) (A₁ := B))
  let Q' : Ideal ((IsLocalRing.maximalIdeal R).Fiber B) := Q.comap e_fib.symm.toRingEquiv
  have _ : Q'.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective e_fib.symm.toRingEquiv e_fib.symm.surjective
  have _ : Algebra.IsSmoothAt k' Q' :=
    ((Algebra.isSmoothAt_tfae_of_isAlgClosed Q' (Localization.AtPrime Q')).out 1 5).mp
      (isRegularLocalRing_localization_of_eq_comap e_fib.symm.toRingEquiv rfl)
  let q : Ideal B := RingHom.ker ψ.toRingHom
  have _ : q.IsPrime := RingHom.ker_isPrime ψ.toRingHom
  have hq : Q'.comap
      (Algebra.TensorProduct.includeRight : B →ₐ[R] (IsLocalRing.maximalIdeal R).Fiber B) = q := by
    ext b; simp only [Ideal.mem_comap, Q', hQ, RingHom.mem_ker,
      Algebra.TensorProduct.includeRight_apply]
    change χ (e_fib.symm ((1 : k') ⊗ₜ[R] b)) = 0 ↔ ψ b = 0
    have he : e_fib.symm ((1 : k') ⊗ₜ[R] b) = (1 : k) ⊗ₜ[R] b := by simp [e_fib]
    rw [he]; simp [χ]
  have _ : Module.Flat R (Localization.AtPrime q) := Module.Flat.trans R B (Localization.AtPrime q)
  have hfp : ∃ g ∉ q, Algebra.FinitePresentation R (Localization.Away g) :=
    ⟨1, fun h1 => (inferInstance : q.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem q h1 isUnit_one),
      let _ : Algebra.FinitePresentation B (Localization.Away (1 : B)) :=
        IsLocalization.Away.finitePresentation (1 : B)
      Algebra.FinitePresentation.trans R B (Localization.Away (1 : B))⟩
  obtain ⟨s, hsq, hsm⟩ := Algebra.exists_notMem_smooth_of_isSmoothAt_fiber
    (IsLocalRing.maximalIdeal R) Q' q hq hfp
  have _ : Algebra.Smooth R (Localization.Away s) := hsm
  have hs_unit : IsUnit (ψ s) := isUnit_iff_ne_zero.mpr (by simpa [q] using hsq)
  obtain ⟨gs, hgs⟩ := exists_algHom_of_smooth_of_henselian R
    (IsLocalization.Away.liftAlgHom (S := Localization.Away s) s hs_unit)
  refine ⟨gs.comp (IsScalarTower.toAlgHom R B (Localization.Away s)), RingHom.ext fun b => ?_⟩
  exact (RingHom.congr_fun hgs (algebraMap B (Localization.Away s) b)).trans
    (IsLocalization.Away.lift_eq (g := ψ.toRingHom) s hs_unit b)

/-! ## Section 4: Lifting Smooth Points of `X₀` to `Spec Rsh`-Sections -/

/-- Canonical `𝒪_L`-algebra structure on `residueAlgCl L` via `𝒪_L → k_L ↪ k̄`. -/
@[instance_reducible]
private def residueAlgClAlgebraOL {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K)) :
    Algebra (normRingOfIntegers L) (residueAlgCl L) :=
  ((algebraMap (IsLocalRing.ResidueField (normRingOfIntegers L)) (residueAlgCl L)).comp
    (IsLocalRing.residue (normRingOfIntegers L))).toAlgebra

section SpecialFibreCharts

attribute [local instance] residueAlgClAlgebraOL

/-- An affine chart `Spec (k̄ ⊗[𝒪_L] B) ↪ X₀` around `x : specialFibreOf L str`. -/
private structure SpecialFibreChart {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K))
    {ℋ : Scheme.{u}} (str : ℋ ⟶ Spec (.of (normRingOfIntegers L)))
    (x : specialFibreOf L str) where
  V : ℋ.Opens
  hV : IsAffineOpen V
  [algB : Algebra (normRingOfIntegers L) Γ(ℋ, V)]
  fromSpec_comp : hV.fromSpec ≫ str =
    Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) Γ(ℋ, V)))
  ι₀ : Spec (.of (residueAlgCl L ⊗[normRingOfIntegers L] Γ(ℋ, V))) ⟶ specialFibreOf L str
  [isOpen : IsOpenImmersion ι₀]
  ι₀_fst : ι₀ ≫ Limits.pullback.fst str (closedPointMorph L) =
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := normRingOfIntegers L)
        (A := residueAlgCl L) (B := Γ(ℋ, V))).toRingHom) ≫ hV.fromSpec
  ι₀_snd : ι₀ ≫ Limits.pullback.snd str (closedPointMorph L) =
    Spec.map (CommRingCat.ofHom
      (algebraMap (residueAlgCl L) (residueAlgCl L ⊗[normRingOfIntegers L] Γ(ℋ, V))))
  z₀ : PrimeSpectrum (residueAlgCl L ⊗[normRingOfIntegers L] Γ(ℋ, V))
  ι₀_z₀ : ι₀ z₀ = x
  flatB : Flat str → Module.Flat (normRingOfIntegers L) Γ(ℋ, V)
  fpB : LocallyOfFinitePresentation str → Algebra.FinitePresentation (normRingOfIntegers L) Γ(ℋ, V)

attribute [local instance] SpecialFibreChart.algB SpecialFibreChart.isOpen

private theorem exists_specialFibreChart {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K))
    {ℋ : Scheme.{u}} (str : ℋ ⟶ Spec (.of (normRingOfIntegers L)))
    (x : specialFibreOf L str) : Nonempty (SpecialFibreChart L str x) := by
  let 𝒪 := normRingOfIntegers L; let kbar := residueAlgCl L
  let p₁ := Limits.pullback.fst str (closedPointMorph L)
  let p₂ := Limits.pullback.snd str (closedPointMorph L)
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := p₁ x) (U := ⊤) trivial
  have hle : V ≤ str ⁻¹ᵁ ⊤ := by simp
  let φB : CommRingCat.of 𝒪 ⟶ Γ(ℋ, V) := (Scheme.ΓSpecIso (.of 𝒪)).inv ≫ str.appLE ⊤ V hle
  let _ : Algebra 𝒪 Γ(ℋ, V) := φB.hom.toAlgebra
  have hsq : hV.fromSpec ≫ str = Spec.map (CommRingCat.ofHom (algebraMap 𝒪 Γ(ℋ, V))) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec str (isAffineOpen_top (Spec (.of 𝒪))) hV hle,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]; rfl
  let fB : Spec Γ(ℋ, V) ⟶ Spec (.of 𝒪) := Spec.map (CommRingCat.ofHom (algebraMap 𝒪 Γ(ℋ, V)))
  let P_V : Scheme.{u} := Limits.pullback fB (closedPointMorph L)
  let jV : P_V ⟶ specialFibreOf L str :=
    Limits.pullback.map fB (closedPointMorph L) str (closedPointMorph L)
      hV.fromSpec (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact hsq.symm) (by simp)
  have hjV_fst : jV ≫ p₁ = Limits.pullback.fst fB (closedPointMorph L) ≫ hV.fromSpec :=
    Limits.pullback.map_fst _ _ _ _ _ _ _ _ _
  have hjV_snd : jV ≫ p₂ = Limits.pullback.snd fB (closedPointMorph L) := by
    simpa only [Category.comp_id] using Limits.pullback.map_snd fB (closedPointMorph L) str
      (closedPointMorph L) hV.fromSpec (𝟙 _) (𝟙 _) _ _
  have hsq_pull : IsPullback jV (Limits.pullback.fst fB (closedPointMorph L)) p₁ hV.fromSpec :=
    IsPullback.of_right (by rw [hjV_snd, hsq]; exact (IsPullback.of_hasPullback fB _).flip)
      hjV_fst (IsPullback.of_hasPullback str (closedPointMorph L)).flip
  have _ : IsOpenImmersion jV := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsOpenImmersion) hsq_pull.flip (inferInstance : IsOpenImmersion hV.fromSpec)
  obtain ⟨u, hu⟩ : ∃ u : Spec Γ(ℋ, V), hV.fromSpec u = p₁ x := by
    rwa [← Set.mem_range, hV.range_fromSpec]
  obtain ⟨w₀, hw₀, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := p₁) (g := hV.fromSpec) x u hu.symm
  let w : P_V := hsq_pull.isoPullback.inv w₀
  have hw : jV w = x := (congrArg (fun m : _ ⟶ specialFibreOf L str => m w₀)
    hsq_pull.isoPullback_inv_fst).trans hw₀
  let e_comm : (Γ(ℋ, V) ⊗[𝒪] kbar) ≃ₐ[𝒪] (kbar ⊗[𝒪] Γ(ℋ, V)) :=
    Algebra.TensorProduct.comm 𝒪 Γ(ℋ, V) kbar
  let e_comm_spec := Scheme.Spec.mapIso e_comm.toRingEquiv.toCommRingCatIso.op
  let pbIso : P_V ≅ Spec (.of (Γ(ℋ, V) ⊗[𝒪] kbar)) := pullbackSpecIso 𝒪 Γ(ℋ, V) kbar
  let ι₀ : Spec (.of (kbar ⊗[𝒪] Γ(ℋ, V))) ⟶ specialFibreOf L str :=
    e_comm_spec.hom ≫ pbIso.inv ≫ jV
  let z₀ : PrimeSpectrum (kbar ⊗[𝒪] Γ(ℋ, V)) := e_comm_spec.inv (pbIso.hom w)
  refine ⟨{
    V := V, hV := hV, fromSpec_comp := hsq, ι₀ := ι₀, z₀ := z₀,
    ι₀_z₀ := by
      change jV (pbIso.inv ((e_comm_spec.inv ≫ e_comm_spec.hom) (pbIso.hom w))) = x
      rw [Iso.inv_hom_id]; change jV ((pbIso.hom ≫ pbIso.inv) w) = x; rw [Iso.hom_inv_id]; exact hw,
    ι₀_fst := by
      change ι₀ ≫ p₁ = _; dsimp only [ι₀]
      rw [Category.assoc, Category.assoc, hjV_fst]
      change e_comm_spec.hom ≫ (pullbackSpecIso 𝒪 Γ(ℋ, V) kbar).inv ≫
        Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 Γ(ℋ, V))))
          (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 kbar))) ≫ hV.fromSpec = _
      rw [pullbackSpecIso_inv_fst_assoc]
      change Spec.map (CommRingCat.ofHom e_comm.toRingEquiv.toRingHom) ≫ _ = _
      rw [← Spec.map_comp_assoc]; congr 2,
    ι₀_snd := by
      change ι₀ ≫ p₂ = _; dsimp only [ι₀]
      rw [Category.assoc, Category.assoc, hjV_snd]
      change e_comm_spec.hom ≫ (pullbackSpecIso 𝒪 Γ(ℋ, V) kbar).inv ≫
        Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 Γ(ℋ, V))))
          (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 kbar))) = _
      rw [pullbackSpecIso_inv_snd]
      change Spec.map (CommRingCat.ofHom e_comm.toRingEquiv.toRingHom) ≫ _ = _
      rw [← Spec.map_comp]; congr 1,
    flatB := fun hFlat => RingHom.flat_algebraMap_iff.mp <| RingHom.Flat.comp
      (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of 𝒪)).inv))
      (HasRingHomProperty.appLE (P := @Flat) str hFlat ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ hle),
    fpB := fun hFP => RingHom.finitePresentation_algebraMap.mp <| RingHom.FinitePresentation.comp
      (HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) str hFP
        ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ hle)
      (RingHom.FinitePresentation.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of 𝒪)).inv)) }⟩

/-- Every closed point of `specialFibreOf L str` is supported by a `k̄`-point (Zariski's Lemma). -/
theorem exists_kBarPoint_of_isClosed {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K))
    {ℋ : Scheme.{u}} (str : ℋ ⟶ Spec (.of (normRingOfIntegers L)))
    [LocallyOfFinitePresentation str]
    (x : specialFibreOf L str) (hx_closed : IsClosed ({x} : Set (specialFibreOf L str))) :
    ∃ xpt : Spec (.of (residueAlgCl L)) ⟶ specialFibreOf L str,
      xpt ≫ Limits.pullback.snd str (closedPointMorph L) = 𝟙 (Spec (.of (residueAlgCl L))) ∧
      xpt.base (IsLocalRing.closedPoint (residueAlgCl L)) = x := by
  let 𝒪 := normRingOfIntegers L; let kbar := residueAlgCl L
  obtain ⟨c⟩ := exists_specialFibreChart L str x
  have _ : Algebra.FinitePresentation 𝒪 Γ(ℋ, c.V) := c.fpB inferInstance
  have hpre : c.ι₀ ⁻¹' {x} = {c.z₀} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, ← c.ι₀_z₀]
    exact c.ι₀.isOpenEmbedding.injective.eq_iff
  let Q : Ideal (kbar ⊗[𝒪] Γ(ℋ, c.V)) := c.z₀.asIdeal
  have _ : Q.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal c.z₀).mp
    (hpre ▸ hx_closed.preimage c.ι₀.isOpenEmbedding.continuous)
  let _ : Field ((kbar ⊗[𝒪] Γ(ℋ, c.V)) ⧸ Q) := Ideal.Quotient.field Q
  have _ : Module.Finite kbar ((kbar ⊗[𝒪] Γ(ℋ, c.V)) ⧸ Q) :=
    finite_of_finite_type_of_isJacobsonRing kbar _
  have _ : Algebra.IsAlgebraic kbar ((kbar ⊗[𝒪] Γ(ℋ, c.V)) ⧸ Q) :=
    Algebra.IsAlgebraic.of_finite kbar _
  have _ : Module.IsTorsionFree kbar ((kbar ⊗[𝒪] Γ(ℋ, c.V)) ⧸ Q) :=
    isTorsionFree_of_field kbar _
  let φ : ((kbar ⊗[𝒪] Γ(ℋ, c.V)) ⧸ Q) →ₐ[kbar] kbar := IsAlgClosed.lift
  let χ : (kbar ⊗[𝒪] Γ(ℋ, c.V)) →ₐ[kbar] kbar := φ.comp (Ideal.Quotient.mkₐ kbar Q)
  refine ⟨Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ c.ι₀, ?_, ?_⟩
  · rw [Category.assoc, c.ι₀_snd, ← Spec.map_comp,
      show CommRingCat.ofHom (algebraMap kbar (kbar ⊗[𝒪] Γ(ℋ, c.V))) ≫
        CommRingCat.ofHom χ.toRingHom = 𝟙 (CommRingCat.of kbar) from by ext r; exact χ.commutes r,
      Spec.map_id]
  · change c.ι₀ ((Spec.map (CommRingCat.ofHom χ.toRingHom)) (IsLocalRing.closedPoint kbar)) = x
    suffices hpt : (Spec.map (CommRingCat.ofHom χ.toRingHom)) (IsLocalRing.closedPoint kbar) =
        c.z₀ by rw [hpt, c.ι₀_z₀]
    refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
    change a ∈ (IsLocalRing.maximalIdeal kbar).comap χ.toRingHom ↔ a ∈ Q
    rw [Ideal.mem_comap, (IsLocalRing.maximalIdeal kbar).eq_bot_of_prime, Ideal.mem_bot]
    change φ (Ideal.Quotient.mk Q a) = 0 ↔ a ∈ Q
    rw [map_eq_zero_iff φ φ.toRingHom.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Pure ring-level base-change lifting over a strictly henselian ring `Rsh` whose residue field
is identified with `kbar` compatibly over `𝒪`. -/
private theorem exists_algHom_baseChange_Rsh_of_regular_closedFibre
    {𝒪 Rsh kbar B : Type u} [CommRing 𝒪] [CommRing Rsh] [HenselianLocalRing Rsh]
    [Algebra 𝒪 Rsh] [Field kbar] [IsAlgClosed kbar] [Algebra 𝒪 kbar]
    [CommRing B] [Algebra 𝒪 B] [Module.Flat 𝒪 B] [Algebra.FinitePresentation 𝒪 B]
    (resEquiv : IsLocalRing.ResidueField Rsh ≃+* kbar)
    (resEquiv_compat : ∀ x : 𝒪,
      resEquiv (IsLocalRing.residue Rsh (algebraMap 𝒪 Rsh x)) = algebraMap 𝒪 kbar x)
    (χ : (kbar ⊗[𝒪] B) →ₐ[kbar] kbar)
    (Q : Ideal (kbar ⊗[𝒪] B)) [Q.IsPrime] (hker : RingHom.ker χ.toRingHom = Q)
    [IsRegularLocalRing (Localization.AtPrime Q)] :
    ∃ g : B →ₐ[𝒪] Rsh,
      ∀ b : B, resEquiv (IsLocalRing.residue Rsh (g b)) = χ ((1 : kbar) ⊗ₜ[𝒪] b) := by
  let B_sh := Rsh ⊗[𝒪] B; let ksh := IsLocalRing.ResidueField Rsh
  have _ : IsAlgClosed ksh := IsAlgClosed.of_ringEquiv kbar ksh resEquiv.symm
  let χB : B →ₐ[𝒪] ksh :=
    { toRingHom := resEquiv.symm.toRingHom.comp (χ.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := 𝒪) (A := kbar) (B := B)).toRingHom)
      commutes' := fun r => by
        change resEquiv.symm (χ ((1 : kbar) ⊗ₜ[𝒪] algebraMap 𝒪 B r)) = algebraMap 𝒪 ksh r
        rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul (A := kbar) (B := B) r,
          IsScalarTower.algebraMap_apply 𝒪 Rsh ksh, IsLocalRing.ResidueField.algebraMap_eq]
        change resEquiv.symm (χ (algebraMap kbar (kbar ⊗[𝒪] B) (algebraMap 𝒪 kbar r))) = _
        rw [χ.commutes, Algebra.algebraMap_self, RingHom.id_apply, ← resEquiv_compat r,
          RingEquiv.symm_apply_apply] }
  let ψ_sh : B_sh →ₐ[Rsh] ksh :=
    Algebra.TensorProduct.lift (Algebra.ofId Rsh ksh) χB (fun _ _ => Commute.all _ _)
  let χ_sh : (ksh ⊗[Rsh] B_sh) →ₐ[ksh] ksh :=
    Algebra.TensorProduct.lift (AlgHom.id ksh ksh) ψ_sh (fun _ _ => Commute.all _ _)
  have hψ_tmul : ∀ s b,
      ψ_sh (s ⊗ₜ[𝒪] b) = IsLocalRing.residue Rsh s * resEquiv.symm (χ ((1 : kbar) ⊗ₜ[𝒪] b)) :=
    fun _ _ => rfl
  have hχ_tmul : ∀ a tb, χ_sh (a ⊗ₜ[Rsh] tb) = a * ψ_sh tb := fun _ _ => rfl
  let e_res_alg : ksh ≃ₐ[𝒪] kbar := AlgEquiv.ofRingEquiv (f := resEquiv) fun r => by
    rw [IsScalarTower.algebraMap_apply 𝒪 Rsh ksh, IsLocalRing.ResidueField.algebraMap_eq]
    exact resEquiv_compat r
  let e_fib : (ksh ⊗[Rsh] B_sh) ≃+* (kbar ⊗[𝒪] B) :=
    ((Algebra.TensorProduct.cancelBaseChange 𝒪 Rsh Rsh ksh B).toRingEquiv).trans
      ((Algebra.TensorProduct.congr e_res_alg (AlgEquiv.refl (R := 𝒪) (A₁ := B))).toRingEquiv)
  have he_fib_compat : resEquiv.toRingHom.comp χ_sh.toRingHom =
      χ.toRingHom.comp e_fib.toRingHom := by
    refine RingHom.ext fun t => ?_
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, RingHom.comp_apply] at hu hv ⊢; rw [hu, hv]
    | tmul a tb =>
      induction tb using TensorProduct.inductionOn with
      | add u v hu hv =>
        rw [TensorProduct.tmul_add]; simp only [map_add, RingHom.comp_apply] at hu hv ⊢; rw [hu, hv]
      | tmul s b =>
        change resEquiv (χ_sh (a ⊗ₜ[Rsh] (s ⊗ₜ[𝒪] b))) =
          χ (Algebra.TensorProduct.congr e_res_alg (AlgEquiv.refl (R := 𝒪) (A₁ := B))
            (Algebra.TensorProduct.cancelBaseChange 𝒪 Rsh Rsh ksh B (a ⊗ₜ[Rsh] (s ⊗ₜ[𝒪] b))))
        rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.map_tmul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq]
        change resEquiv (χ_sh (a ⊗ₜ[Rsh] (s ⊗ₜ[𝒪] b))) =
          χ (resEquiv (IsLocalRing.residue Rsh s * a) ⊗ₜ[𝒪] b)
        have htmul : resEquiv (IsLocalRing.residue Rsh s * a) ⊗ₜ[𝒪] b =
            algebraMap kbar (kbar ⊗[𝒪] B) (resEquiv (IsLocalRing.residue Rsh s * a)) *
              ((1 : kbar) ⊗ₜ[𝒪] b) := by
          simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [htmul, map_mul, χ.commutes, Algebra.algebraMap_self, RingHom.id_apply,
          hχ_tmul, hψ_tmul, map_mul, map_mul, map_mul, RingEquiv.apply_symm_apply]
        ring
  let Q_sh : Ideal (ksh ⊗[Rsh] B_sh) := RingHom.ker χ_sh.toRingHom
  have _ : Q_sh.IsPrime := RingHom.ker_isPrime χ_sh.toRingHom
  have hQ_sh : Q_sh = Q.comap e_fib := by
    ext t; rw [Ideal.mem_comap, ← hker]; change χ_sh t = 0 ↔ χ (e_fib t) = 0
    rw [← map_eq_zero_iff resEquiv resEquiv.injective]
    exact (congrArg (· = 0) (RingHom.congr_fun he_fib_compat t)).to_iff
  obtain ⟨g_sh, hg_sh⟩ := exists_algHom_of_flat_of_isRegularLocalRing_closedFibre Rsh ψ_sh
    Q_sh rfl (isRegularLocalRing_localization_of_eq_comap e_fib hQ_sh)
  refine ⟨(g_sh.restrictScalars 𝒪).comp Algebra.TensorProduct.includeRight, fun b => ?_⟩
  change resEquiv (IsLocalRing.residue Rsh (g_sh ((1 : Rsh) ⊗ₜ[𝒪] b))) = χ ((1 : kbar) ⊗ₜ[𝒪] b)
  have h1 : IsLocalRing.residue Rsh (g_sh ((1 : Rsh) ⊗ₜ[𝒪] b)) = ψ_sh ((1 : Rsh) ⊗ₜ[𝒪] b) :=
    RingHom.congr_fun hg_sh ((1 : Rsh) ⊗ₜ[𝒪] b)
  rw [h1, hψ_tmul, map_one, one_mul, RingEquiv.apply_symm_apply]

namespace StrictHenselizationDVR

variable {p : ℕ} [Fact p.Prime] {K : Type u}
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  (S : StrictHenselizationDVR p L)

/-- Base-change morphism `Spec Rsh ⟶ Spec 𝒪_L`. -/
def baseMorph : Spec (.of S.Rsh) ⟶ Spec (.of (normRingOfIntegers L)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) S.Rsh))

/-- Geometric closed point `Spec k̄ ⟶ Spec Rsh` induced by `resEquiv ∘ residue`. -/
def closedPointToRsh : Spec (.of (residueAlgCl L)) ⟶ Spec (.of S.Rsh) :=
  Spec.map (CommRingCat.ofHom (S.resEquiv.toRingHom.comp (IsLocalRing.residue S.Rsh)))

/-- The closed point `Spec k̄ ⟶ Spec Rsh ⟶ Spec 𝒪_L` agrees with `closedPointMorph L`. -/
theorem closedPointToRsh_comp_baseMorph :
    S.closedPointToRsh ≫ S.baseMorph = closedPointMorph L := by
  rw [closedPointToRsh, baseMorph, closedPointMorph, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext x; exact S.resEquiv_compat x

/-- Base change `ℋ ×_{Spec 𝒪_L} Spec Rsh` of a model `str : ℋ ⟶ Spec 𝒪_L`. -/
abbrev modelBaseChange {ℋ : Scheme.{u}} (str : ℋ ⟶ Spec (.of (normRingOfIntegers L))) :
    Scheme.{u} :=
  Limits.pullback str S.baseMorph

/-- Canonical closed-fibre inclusion `specialFibreOf L str ⟶ ℋ ×_{Spec 𝒪_L} Spec Rsh`. -/
def specialFibreToBaseChange {ℋ : Scheme.{u}} (str : ℋ ⟶ Spec (.of (normRingOfIntegers L))) :
    specialFibreOf L str ⟶ S.modelBaseChange str :=
  Limits.pullback.lift
    (Limits.pullback.fst str (closedPointMorph L))
    (Limits.pullback.snd str (closedPointMorph L) ≫ S.closedPointToRsh)
    (by rw [Category.assoc, S.closedPointToRsh_comp_baseMorph, Limits.pullback.condition])

/-- **Lifting a smooth `k̄`-point of the special fibre to a `Spec Rsh`-section.** -/
theorem exists_section_of_smoothKBarPoint {ℋ : Scheme.{u}}
    (str : ℋ ⟶ Spec (.of (normRingOfIntegers L)))
    [Flat str] [LocallyOfFinitePresentation str]
    (xpt : Spec (.of (residueAlgCl L)) ⟶ specialFibreOf L str)
    (hxpt : xpt ≫ Limits.pullback.snd str (closedPointMorph L) = 𝟙 (Spec (.of (residueAlgCl L))))
    (hsm : IsSmoothPoint (residueAlgCl L) (specialFibreOf L str)
      (xpt.base (IsLocalRing.closedPoint (residueAlgCl L)))) :
    ∃ σ : Spec (.of S.Rsh) ⟶ S.modelBaseChange str,
      σ ≫ Limits.pullback.snd str S.baseMorph = 𝟙 (Spec (.of S.Rsh)) ∧
      S.closedPointToRsh ≫ σ = xpt ≫ S.specialFibreToBaseChange str := by
  let 𝒪 := normRingOfIntegers L; let kbar := residueAlgCl L
  let x : specialFibreOf L str := xpt (IsLocalRing.closedPoint kbar)
  obtain ⟨c⟩ := exists_specialFibreChart L str x
  let B := Γ(ℋ, c.V)
  have _ : Module.Flat 𝒪 B := c.flatB inferInstance
  have _ : Algebra.FinitePresentation 𝒪 B := c.fpB inferInstance
  have _ : IsNoetherianRing (kbar ⊗[𝒪] B) := Algebra.FiniteType.isNoetherianRing kbar _
  have hrange : Set.range xpt ⊆ Set.range c.ι₀ := fun _ ⟨q, hq⟩ =>
    hq ▸ (Subsingleton.elim q (IsLocalRing.closedPoint kbar)).symm ▸ ⟨c.z₀, c.ι₀_z₀⟩
  let xpt_aff : Spec (.of kbar) ⟶ Spec (.of (kbar ⊗[𝒪] B)) := IsOpenImmersion.lift c.ι₀ xpt hrange
  let χ_hom : CommRingCat.of (kbar ⊗[𝒪] B) ⟶ CommRingCat.of kbar := Spec.preimage xpt_aff
  let χ : (kbar ⊗[𝒪] B) →ₐ[kbar] kbar :=
    { toRingHom := χ_hom.hom
      commutes' := fun a => congrArg (fun f : CommRingCat.of kbar ⟶ _ => f.hom a) <|
        Spec.map_injective <|
          show Spec.map (CommRingCat.ofHom (algebraMap kbar (kbar ⊗[𝒪] B)) ≫ χ_hom) =
              Spec.map (𝟙 (CommRingCat.of kbar)) from by
            dsimp only [χ_hom, xpt_aff]
            rw [Spec.map_comp, Spec.map_preimage, ← c.ι₀_snd, ← Category.assoc,
              IsOpenImmersion.lift_fac, hxpt, Spec.map_id] }
  have hz₀_eq : c.z₀ = xpt_aff (IsLocalRing.closedPoint kbar) :=
    c.ι₀.isOpenEmbedding.injective <| c.ι₀_z₀.trans
      (congrArg (fun m : _ ⟶ specialFibreOf L str => m (IsLocalRing.closedPoint kbar))
        (IsOpenImmersion.lift_fac c.ι₀ xpt hrange)).symm
  have hker_χ : RingHom.ker χ.toRingHom = c.z₀.asIdeal := by
    rw [hz₀_eq, show xpt_aff = Spec.map χ_hom from (Spec.map_preimage xpt_aff).symm]
    ext a; change χ a = 0 ↔ a ∈ (IsLocalRing.maximalIdeal kbar).comap χ_hom.hom
    rw [Ideal.mem_comap, (IsLocalRing.maximalIdeal kbar).eq_bot_of_prime, Ideal.mem_bot]; rfl
  have _ : IsIso (c.ι₀.stalkMap c.z₀) := (IsOpenImmersion.iff_isIso_stalkMap.mp c.isOpen).2 c.z₀
  let e_stalk : (specialFibreOf L str).presheaf.stalk x ≃+* Localization.AtPrime c.z₀.asIdeal :=
    (eqToIso (congrArg (specialFibreOf L str).presheaf.stalk c.ι₀_z₀.symm) ≪≫
      asIso (c.ι₀.stalkMap c.z₀) ≪≫ Spec.stalkIso (.of (kbar ⊗[𝒪] B)) c.z₀).commRingCatIsoToRingEquiv
  have _ : IsNoetherianRing ((specialFibreOf L str).presheaf.stalk x) :=
    isNoetherianRing_of_ringEquiv (Localization.AtPrime c.z₀.asIdeal) e_stalk.symm
  obtain ⟨e_comp⟩ := hsm
  have htfae := (isDiscreteValuationRing_tfae (PowerSeries kbar)).out 1 3
  have _ : IsRegularLocalRing (PowerSeries kbar) := (htfae.mp ⟨inferInstance, inferInstance⟩).1
  have _ : IsRegularLocalRing ((specialFibreOf L str).presheaf.stalk x) :=
    isRegularLocalRing_iff_adicCompletion_maximalIdeal.mpr (IsRegularLocalRing.of_ringEquiv e_comp.symm)
  have _ : IsRegularLocalRing (Localization.AtPrime c.z₀.asIdeal) :=
    IsRegularLocalRing.of_ringEquiv e_stalk
  obtain ⟨g_B, hg_B⟩ := exists_algHom_baseChange_Rsh_of_regular_closedFibre
    S.resEquiv S.resEquiv_compat χ c.z₀.asIdeal hker_χ
  let σ_ℋ : Spec (.of S.Rsh) ⟶ ℋ := Spec.map (CommRingCat.ofHom g_B.toRingHom) ≫ c.hV.fromSpec
  have hσ_ℋ : σ_ℋ ≫ str = S.baseMorph := by
    dsimp only [σ_ℋ, baseMorph]; rw [Category.assoc, c.fromSpec_comp, ← Spec.map_comp]
    congr 1; ext r; exact g_B.commutes r
  refine ⟨Limits.pullback.lift σ_ℋ (𝟙 (Spec (.of S.Rsh))) (by rw [Category.id_comp]; exact hσ_ℋ),
    Limits.pullback.lift_snd _ _ _, Limits.pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc,
      specialFibreToBaseChange, Limits.pullback.lift_fst]
    have hxpt_fac : xpt ≫ Limits.pullback.fst str (closedPointMorph L) =
        Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := 𝒪) (A := kbar) (B := B)).toRingHom) ≫
          c.hV.fromSpec := by
      rw [← IsOpenImmersion.lift_fac c.ι₀ xpt hrange, Category.assoc, c.ι₀_fst]
      change xpt_aff ≫ _ = _; rw [← Spec.map_preimage xpt_aff]; rfl
    rw [hxpt_fac]; dsimp only [σ_ℋ, closedPointToRsh]
    rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
    congr 2; ext b; exact hg_B b
  · rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id, Category.assoc,
      specialFibreToBaseChange, Limits.pullback.lift_snd, ← Category.assoc, hxpt, Category.id_comp]

/-- **Lifting a smooth closed point of `X₀` to a `Spec Rsh`-section.** -/
theorem exists_section_of_smoothPoint {ℋ : Scheme.{u}}
    (str : ℋ ⟶ Spec (.of (normRingOfIntegers L)))
    [Flat str] [LocallyOfFinitePresentation str]
    (x : specialFibreOf L str) (hx_closed : IsClosed ({x} : Set (specialFibreOf L str)))
    (hx_smooth : IsSmoothPoint (residueAlgCl L) (specialFibreOf L str) x) :
    ∃ (σ : Spec (.of S.Rsh) ⟶ S.modelBaseChange str)
      (xpt : Spec (.of (residueAlgCl L)) ⟶ specialFibreOf L str),
      σ ≫ Limits.pullback.snd str S.baseMorph = 𝟙 (Spec (.of S.Rsh)) ∧
      xpt ≫ Limits.pullback.snd str (closedPointMorph L) = 𝟙 (Spec (.of (residueAlgCl L))) ∧
      xpt.base (IsLocalRing.closedPoint (residueAlgCl L)) = x ∧
      S.closedPointToRsh ≫ σ = xpt ≫ S.specialFibreToBaseChange str := by
  obtain ⟨xpt, hxpt_snd, hxpt_base⟩ := exists_kBarPoint_of_isClosed L str x hx_closed
  obtain ⟨σ, hσ_snd, hσ_closed⟩ :=
    S.exists_section_of_smoothKBarPoint str xpt hxpt_snd (by rwa [hxpt_base])
  exact ⟨σ, xpt, hσ_snd, hxpt_snd, hxpt_base, hσ_closed⟩

end StrictHenselizationDVR

end SpecialFibreCharts

end SimplyBranched.Conductors.DDMM
