/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.WildConductor.LocalIntegers
public import SimplyBranched.Conductors.WildConductor.ElladicCohomology
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
public import Mathlib.RepresentationTheory.Basic

/-!
# Ramification Filtrations, Swan Conductors, and `wildConductorExponent`

Defines lower and upper ramification subgroups (`lowerRamificationGroup`, `padicLowerRamificationGroup`,
`herbrandPhi`, `herbrandPsi`, `upperRamificationGroup`, `absUpperRamificationGroup`),
finite and infinite Swan conductors (`swanConductorFinite`, `swanConductor`), and
`wildConductorExponent`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.WildConductor

open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped TensorProduct IntermediateField NNReal Polynomial nonZeroDivisors

universe u

section RamificationFiltration

/-- Ring automorphism of `normRingOfIntegers L` induced by `σ : L ≃ₐ[K] L` when `K` is
complete ultrametric and `L/K` is algebraic. -/
def galRingEquiv {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) :
    normRingOfIntegers L ≃+* normRingOfIntegers L where
  toFun x := ⟨σ (x : L), mem_normRingOfIntegers_iff.mpr <| by
    have hnorm : ‖σ (x : L)‖ = ‖(x : L)‖ := by
      have hspec := spectralNorm_eq_of_equiv (K := K) (L := L) σ (x : L)
      simpa only [NormedAlgebra.norm_eq_spectralNorm K] using hspec.symm
    rw [hnorm]
    exact mem_normRingOfIntegers_iff.mp x.2⟩
  invFun x := ⟨σ⁻¹ (x : L), mem_normRingOfIntegers_iff.mpr <| by
    have hnorm : ‖σ⁻¹ (x : L)‖ = ‖(x : L)‖ := by
      have hspec := spectralNorm_eq_of_equiv (K := K) (L := L) σ⁻¹ (x : L)
      simpa only [NormedAlgebra.norm_eq_spectralNorm K] using hspec.symm
    rw [hnorm]
    exact mem_normRingOfIntegers_iff.mp x.2⟩
  left_inv x := Subtype.ext (AlgEquiv.symm_apply_apply σ _)
  right_inv x := Subtype.ext (AlgEquiv.apply_symm_apply σ _)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_add' _ _ := Subtype.ext (map_add σ _ _)

lemma galRingEquiv_mem_maximalIdeal_pow_iff {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) (k : ℕ)
    (y : normRingOfIntegers L) :
    galRingEquiv σ y ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k ↔
      y ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k := by
  let φ := galRingEquiv σ
  have hmax : (IsLocalRing.maximalIdeal (normRingOfIntegers L)).map φ.toRingHom =
      IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, mem_maximalIdeal_normRingOfIntegers_iff]
      change ‖σ (z : L)‖ < 1
      have hspec := spectralNorm_eq_of_equiv (K := K) (L := L) σ (z : L)
      have hnorm : ‖σ (z : L)‖ = ‖(z : L)‖ := by
        simpa only [NormedAlgebra.norm_eq_spectralNorm K] using hspec.symm
      rw [hnorm]
      exact mem_maximalIdeal_normRingOfIntegers_iff.mp hz
    · intro z hz
      have hmem : φ.symm z ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
        rw [mem_maximalIdeal_normRingOfIntegers_iff]
        change ‖σ⁻¹ (z : L)‖ < 1
        have hspec := spectralNorm_eq_of_equiv (K := K) (L := L) σ⁻¹ (z : L)
        have hnorm : ‖σ⁻¹ (z : L)‖ = ‖(z : L)‖ := by
          simpa only [NormedAlgebra.norm_eq_spectralNorm K] using hspec.symm
        rw [hnorm]
        exact mem_maximalIdeal_normRingOfIntegers_iff.mp hz
      simpa [φ.apply_symm_apply] using Ideal.mem_map_of_mem φ.toRingHom hmem
  have hpow : (IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k).map φ.toRingHom =
      IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k := by
    rw [Ideal.map_pow, hmax]
  constructor
  · intro hy
    have hy' : φ.symm (φ y) ∈ (IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k).map
        φ.symm.toRingHom := Ideal.mem_map_of_mem _ hy
    have hpow' : (IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k).map
        φ.symm.toRingHom = IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ k := by
      have h1 : φ.symm = galRingEquiv σ⁻¹ := by ext; simp [φ, galRingEquiv]
      rw [h1, Ideal.map_pow]
      congr 1
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro z hz
        rw [Ideal.mem_comap, mem_maximalIdeal_normRingOfIntegers_iff]
        change ‖σ⁻¹ (z : L)‖ < 1
        have hspec := spectralNorm_eq_of_equiv (K := K) (L := L) σ⁻¹ (z : L)
        have hnorm : ‖σ⁻¹ (z : L)‖ = ‖(z : L)‖ := by
          simpa only [NormedAlgebra.norm_eq_spectralNorm K] using hspec.symm
        rw [hnorm]
        exact mem_maximalIdeal_normRingOfIntegers_iff.mp hz
      · intro z hz
        have : z = (galRingEquiv σ⁻¹) ((galRingEquiv σ) z) := by
          ext; change (z : L) = σ⁻¹ (σ (z : L)); exact (AlgEquiv.symm_apply_apply σ (z : L)).symm
        rw [this]
        apply Ideal.mem_map_of_mem
        rw [mem_maximalIdeal_normRingOfIntegers_iff]
        change ‖σ (z : L)‖ < 1
        have hspec := spectralNorm_eq_of_equiv (K := K) (L := L) σ (z : L)
        have hnorm : ‖σ (z : L)‖ = ‖(z : L)‖ := by
          simpa only [NormedAlgebra.norm_eq_spectralNorm K] using hspec.symm
        rw [hnorm]
        exact mem_maximalIdeal_normRingOfIntegers_iff.mp hz
    rwa [hpow', φ.symm_apply_apply] at hy'
  · intro hy
    rw [← hpow]
    exact Ideal.mem_map_of_mem _ hy

/-- Lower ramification subgroup `G_i` (`i : ℕ`) of `Gal(L/K)` (`σ ∈ G_i` iff
`σ(x) - x ∈ 𝓂_L^(i+1)` for every `x ∈ 𝒪_L`). -/
def lowerRamificationGroup (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L] (i : ℕ) :
    Subgroup (L ≃ₐ[K] L) where
  carrier := { σ | ∀ x : normRingOfIntegers L,
    galRingEquiv σ x - x ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ (i + 1) }
  one_mem' x := by
    have : galRingEquiv (1 : L ≃ₐ[K] L) x = x := by ext; rfl
    rw [this, sub_self]
    exact zero_mem _
  mul_mem' {σ τ} hσ hτ x := by
    have hsplit : galRingEquiv (σ * τ) x - x =
        galRingEquiv σ (galRingEquiv τ x - x) + (galRingEquiv σ x - x) := by
      ext1
      change σ (τ (x : L)) - (x : L) = σ (τ (x : L) - (x : L)) + (σ (x : L) - (x : L))
      rw [map_sub]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ ((galRingEquiv_mem_maximalIdeal_pow_iff σ (i + 1) _).mpr (hτ x)) (hσ x)
  inv_mem' {σ} hσ x := by
    have hsplit : galRingEquiv σ⁻¹ x - x =
        -(galRingEquiv σ (galRingEquiv σ⁻¹ x) - galRingEquiv σ⁻¹ x) := by
      ext1
      change σ⁻¹ (x : L) - (x : L) = -(σ (σ.symm (x : L)) - σ⁻¹ (x : L))
      rw [AlgEquiv.apply_symm_apply]
      ring
    rw [hsplit]
    exact neg_mem (hσ _)

instance instNormalLowerRamificationGroup (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L] (i : ℕ) :
    (lowerRamificationGroup K L i).Normal where
  conj_mem σ hσ τ x := by
    have hsplit : galRingEquiv (τ * σ * τ⁻¹) x - x =
        galRingEquiv τ (galRingEquiv σ (galRingEquiv τ⁻¹ x) - galRingEquiv τ⁻¹ x) := by
      ext1
      change τ (σ (τ⁻¹ (x : L))) - (x : L) = τ (σ (τ⁻¹ (x : L)) - τ⁻¹ (x : L))
      have hinv : τ (τ⁻¹ (x : L)) = (x : L) := AlgEquiv.apply_symm_apply τ (x : L)
      rw [map_sub, hinv]
    rw [hsplit]
    exact (galRingEquiv_mem_maximalIdeal_pow_iff τ (i + 1) _).mpr (hσ _)

lemma lowerRamificationGroup_antitone {K L : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    Antitone (lowerRamificationGroup K L) := by
  intro i j hij σ hσ x
  exact Ideal.pow_le_pow_right (Nat.add_le_add_right hij 1) (hσ x)

lemma mem_lowerRamificationGroup_zero_iff {K L : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) :
    σ ∈ lowerRamificationGroup K L 0 ↔
      ∀ x : normRingOfIntegers L,
        IsLocalRing.residue (normRingOfIntegers L) (galRingEquiv σ x) =
          IsLocalRing.residue (normRingOfIntegers L) x := by
  simp only [lowerRamificationGroup, Subgroup.mem_mk, zero_add, pow_one,
    ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  rfl

/-- `MulSemiringAction` of `Gal(L/K)` on `normRingOfIntegers L`. -/
@[instance_reducible]
def galRingMulSemiringAction (K L : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L] :
    MulSemiringAction (L ≃ₐ[K] L) (normRingOfIntegers L) where
  smul σ x := galRingEquiv σ x
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ _ _ := Subtype.ext (map_add _ _ _)
  smul_one _ := Subtype.ext (map_one _)
  smul_mul _ _ _ := Subtype.ext (map_mul _ _ _)

/-- Lower ramification subgroup `G_i` for a finite extension `L / K` over `ℚ_[p]`,
supplying completeness of `K` and algebraicity of `L / K` from finite-dimensionality. -/
abbrev padicLowerRamificationGroup (p : ℕ) [Fact p.Prime] (K L : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] (i : ℕ) :
    Subgroup (L ≃ₐ[K] L) :=
  @lowerRamificationGroup K L _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
    (Algebra.IsAlgebraic.of_finite K L) i

lemma padicLowerRamificationGroup_antitone (p : ℕ) [Fact p.Prime] (K L : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] :
    Antitone (padicLowerRamificationGroup p K L) :=
  @lowerRamificationGroup_antitone K L _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
    (Algebra.IsAlgebraic.of_finite K L)

lemma exists_lowerRamificationGroup_eq_bot (p : ℕ) [Fact p.Prime]
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] :
    ∃ N : ℕ, ∀ i ≥ N, padicLowerRamificationGroup p K L i = ⊥ := by
  have hCompK : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hDVR_K : IsDiscreteValuationRing (normRingOfIntegers K) :=
    (localFieldData_of_padicExt p K).1
  have hDVR_L : IsDiscreteValuationRing (normRingOfIntegers L) :=
    @normRingOfIntegers_isDiscreteValuationRing K L _ _ hCompK
      (charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective) _ _ _ _ hDVR_K
  obtain ⟨ϖ, hϖ⟩ := @IsDiscreteValuationRing.exists_irreducible (normRingOfIntegers L) _ _ hDVR_L
  have hϖ_max : IsLocalRing.maximalIdeal (normRingOfIntegers L) = Ideal.span {ϖ} :=
    (@IsDiscreteValuationRing.irreducible_iff_uniformizer (normRingOfIntegers L) _ _ hDVR_L ϖ).mp hϖ
  have hϖ_lt : ‖(ϖ : L)‖ < 1 :=
    mem_maximalIdeal_normRingOfIntegers_iff.mp (hϖ_max ▸ Ideal.subset_span (Set.mem_singleton ϖ))
  have hϖ_pos : 0 < ‖(ϖ : L)‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hϖ.ne_zero)
  have hsingle : ∀ σ : L ≃ₐ[K] L, σ ≠ 1 → ∃ n : ℕ, σ ∉ lowerRamificationGroup K L n := by
    intro σ hσ
    have hex : ∃ z : L, σ z ≠ z := by
      by_contra! hall
      exact hσ (AlgEquiv.ext hall)
    obtain ⟨z, hz⟩ := hex
    obtain ⟨a, b, hb0, hab⟩ := IsFractionRing.div_surjective (A := normRingOfIntegers L) z
    have hor : galRingEquiv σ a ≠ a ∨ galRingEquiv σ b ≠ b := by
      by_contra! hboth
      apply hz
      rw [← hab]
      change σ ((a : L) / (b : L)) = (a : L) / (b : L)
      have ha' : σ (a : L) = (a : L) := congrArg Subtype.val hboth.1
      have hb' : σ (b : L) = (b : L) := congrArg Subtype.val hboth.2
      rw [map_div₀, ha', hb']
    rcases hor with hne | hne
    · have hpos : 0 < ‖((galRingEquiv σ a - a : normRingOfIntegers L) : L)‖ :=
        norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr (sub_ne_zero.mpr hne))
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hϖ_lt
      refine ⟨n, fun hmem => ?_⟩
      have hm := hmem a
      rw [hϖ_max, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
      obtain ⟨q, hq⟩ := hm
      have hnorm_le : ‖((galRingEquiv σ a - a : normRingOfIntegers L) : L)‖ ≤
          ‖(ϖ : L)‖ ^ (n + 1) := by
        rw [congrArg Subtype.val hq]
        change ‖(ϖ : L) ^ (n + 1) * (q : L)‖ ≤ _
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
          (mem_normRingOfIntegers_iff.mp q.2)
      have hpow_le : ‖(ϖ : L)‖ ^ (n + 1) ≤ ‖(ϖ : L)‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg _) hϖ_lt.le (Nat.le_succ n)
      linarith
    · have hpos : 0 < ‖((galRingEquiv σ b - b : normRingOfIntegers L) : L)‖ :=
        norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr (sub_ne_zero.mpr hne))
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hϖ_lt
      refine ⟨n, fun hmem => ?_⟩
      have hm := hmem b
      rw [hϖ_max, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
      obtain ⟨q, hq⟩ := hm
      have hnorm_le : ‖((galRingEquiv σ b - b : normRingOfIntegers L) : L)‖ ≤
          ‖(ϖ : L)‖ ^ (n + 1) := by
        rw [congrArg Subtype.val hq]
        change ‖(ϖ : L) ^ (n + 1) * (q : L)‖ ≤ _
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
          (mem_normRingOfIntegers_iff.mp q.2)
      have hpow_le : ‖(ϖ : L)‖ ^ (n + 1) ≤ ‖(ϖ : L)‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg _) hϖ_lt.le (Nat.le_succ n)
      linarith
  classical
  have hfin : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  choose n hn using fun σ : { s : L ≃ₐ[K] L // s ≠ 1 } => hsingle σ.1 σ.2
  refine ⟨Finset.univ.sup (fun σ => n σ) + 1, fun i hi => ?_⟩
  rw [eq_bot_iff]
  intro σ hσ
  by_contra hne
  have hle : n ⟨σ, hne⟩ ≤ i := le_trans (Finset.le_sup (Finset.mem_univ _)) (Nat.le_of_succ_le hi)
  have hanti := @lowerRamificationGroup_antitone K L _ _ hCompK _ _ _
    (Algebra.IsAlgebraic.of_finite K L) _ _ hle
  exact hn ⟨σ, hne⟩ (hanti hσ)

/-- Explicit upper bound `N` above which `lowerRamificationGroup K L i = ⊥` for all `i ≥ N`. -/
def ramificationBound (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] : ℕ :=
  @Nat.find (fun N => ∀ i ≥ N,
    padicLowerRamificationGroup p K L i = ⊥)
    (Classical.decPred _) (exists_lowerRamificationGroup_eq_bot p K L)

lemma lowerRamificationGroup_eq_bot_of_ge (p : ℕ) [Fact p.Prime]
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    {i : ℕ} (hi : ramificationBound p K L ≤ i) :
    padicLowerRamificationGroup p K L i = ⊥ :=
  @Nat.find_spec (fun N => ∀ j ≥ N,
    padicLowerRamificationGroup p K L j = ⊥)
    (Classical.decPred _) (exists_lowerRamificationGroup_eq_bot p K L) i hi

/-- The Herbrand function `φ_{L/K} : ℝ → ℝ` (Serre, *Local Fields*, Ch. IV §3):
`φ(t) = ∫_0^t (|G_{⌈x⌉}| / |G_0|) dx` for `t ≥ 0`, and `φ(t) = t` for `t ≤ 0`. -/
def herbrandPhi (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] (t : ℝ) : ℝ :=
  if t ≤ 0 then t
  else
    let m := Nat.ceil t
    let g := fun i =>
      (Nat.card (padicLowerRamificationGroup p K L i) : ℝ) /
      (Nat.card (padicLowerRamificationGroup p K L 0) : ℝ)
    (∑ i ∈ Finset.Ico 1 m, g i) + (t - (m - 1 : ℕ)) * g m

lemma herbrandPhi_zero (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] :
    herbrandPhi p K L 0 = 0 := by
  simp [herbrandPhi]

lemma herbrandPhi_nat (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] (n : ℕ) :
    herbrandPhi p K L n =
      ∑ i ∈ Finset.Ico 1 (n + 1),
        (Nat.card (padicLowerRamificationGroup p K L i) : ℝ) /
        (Nat.card (padicLowerRamificationGroup p K L 0) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [herbrandPhi]
  · have hpos : ¬ ((n : ℝ) ≤ 0) := not_le_of_gt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have h1n : 1 ≤ n := Nat.pos_of_ne_zero hn
    simp only [herbrandPhi, ite_eq_right hpos, Nat.ceil_natCast]
    rw [Finset.sum_Ico_succ_top h1n]
    have hsub : ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) = 1 := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub h1n, Nat.cast_one]
      linarith
    rw [hsub, one_mul]

lemma herbrandPhi_succ_sub (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] (n : ℕ) :
    herbrandPhi p K L (n + 1 : ℕ) - herbrandPhi p K L n =
      (Nat.card (padicLowerRamificationGroup p K L (n + 1)) : ℝ) /
      (Nat.card (padicLowerRamificationGroup p K L 0) : ℝ) := by
  rw [herbrandPhi_nat, herbrandPhi_nat, Finset.sum_Ico_succ_top (by omega), add_sub_cancel_left]

lemma herbrandPhi_strictMono (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] :
    StrictMono (herbrandPhi p K L) := by
  let g : ℕ → ℝ := fun i =>
    (Nat.card (padicLowerRamificationGroup p K L i) : ℝ) /
    (Nat.card (padicLowerRamificationGroup p K L 0) : ℝ)
  have hg_pos : ∀ i, 0 < g i := fun i => by
    apply div_pos
    · exact Nat.cast_pos.mpr Nat.card_pos
    · exact Nat.cast_pos.mpr Nat.card_pos
  have hinterval : ∀ {m : ℕ} {x : ℝ}, 1 ≤ m → ((m - 1 : ℕ) : ℝ) < x → x ≤ m →
      herbrandPhi p K L x = (∑ i ∈ Finset.Ico 1 m, g i) + (x - (m - 1 : ℕ)) * g m := by
    intro m x hm hlo hhi
    have hx_pos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hlo
    have hceil : Nat.ceil x = m := Nat.ceil_eq_iff (Nat.pos_of_ne_zero (by omega)).ne' |>.mpr
      ⟨by exact_mod_cast hlo, hhi⟩
    simp [herbrandPhi, not_le.mpr hx_pos, hceil, g]
  have hstep_pos : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      herbrandPhi p K L a < herbrandPhi p K L b := by
    intro a b ha hab
    have hb_pos : 0 < b := lt_of_le_of_lt ha hab
    let mb := Nat.ceil b
    have hmb_ge1 : 1 ≤ mb := Nat.ceil_pos.mpr hb_pos
    have hmb_lo : ((mb - 1 : ℕ) : ℝ) < b := by
      have : (mb - 1 : ℝ) < b := Nat.ceil_lt_add_one hb_pos.le |> fun h => by linarith
      rwa [Nat.cast_sub hmb_ge1, Nat.cast_one]
    have hmb_hi : b ≤ mb := Nat.le_ceil b
    by_cases ha0 : a = 0
    · subst ha0
      rw [herbrandPhi_zero, hinterval hmb_ge1 hmb_lo hmb_hi]
      have h1 : 0 ≤ ∑ i ∈ Finset.Ico 1 mb, g i :=
        Finset.sum_nonneg fun i _ => (hg_pos i).le
      have h2 : 0 < (b - (mb - 1 : ℕ)) * g mb :=
        mul_pos (sub_pos.mpr hmb_lo) (hg_pos mb)
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      let ma := Nat.ceil a
      have hma_ge1 : 1 ≤ ma := Nat.ceil_pos.mpr ha_pos
      have hma_lo : ((ma - 1 : ℕ) : ℝ) < a := by
        have : (ma - 1 : ℝ) < a := Nat.ceil_lt_add_one ha_pos.le |> fun h => by linarith
        rwa [Nat.cast_sub hma_ge1, Nat.cast_one]
      have hma_hi : a ≤ ma := Nat.le_ceil a
      have hma_le : ma ≤ mb := Nat.ceil_mono hab.le
      rcases eq_or_lt_of_le hma_le with hmeq | hmlt
      · rw [hinterval hma_ge1 hma_lo hma_hi, hinterval hmb_ge1 hmb_lo hmb_hi, hmeq]
        nlinarith [hg_pos mb]
      · have hchain : ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → m₁ < m₂ →
            (∑ i ∈ Finset.Ico 1 m₁, g i) + g m₁ ≤ ∑ i ∈ Finset.Ico 1 m₂, g i := by
          intro m₁ m₂ hm1 hm12
          rw [← Finset.sum_Ico_succ_top hm1]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt hm12))
            (fun i _ _ => (hg_pos i).le)
        have ha_le : herbrandPhi p K L a ≤ (∑ i ∈ Finset.Ico 1 ma, g i) + g ma := by
          rw [hinterval hma_ge1 hma_lo hma_hi]
          have hsub_le : a - (ma - 1 : ℕ) ≤ 1 := by
            have : ((ma - 1 : ℕ) : ℝ) = (ma : ℝ) - 1 := by rw [Nat.cast_sub hma_ge1, Nat.cast_one]
            linarith
          nlinarith [hg_pos ma]
        have hb_gt : ∑ i ∈ Finset.Ico 1 mb, g i < herbrandPhi p K L b := by
          rw [hinterval hmb_ge1 hmb_lo hmb_hi]
          have : 0 < (b - (mb - 1 : ℕ)) * g mb := mul_pos (sub_pos.mpr hmb_lo) (hg_pos mb)
          linarith
        exact lt_of_le_of_lt (ha_le.trans (hchain hma_ge1 hmlt)) hb_gt
  intro a b hab
  by_cases ha0 : 0 ≤ a
  · exact hstep_pos ha0 hab
  · by_cases hb0 : b ≤ 0
    · simp [herbrandPhi, (lt_of_not_ge ha0).le, hb0, hab]
    · have ha_neg : a < 0 := lt_of_not_ge ha0
      have hb_pos : 0 < b := lt_of_not_ge hb0
      have hphi_a : herbrandPhi p K L a = a := by simp [herbrandPhi, ha_neg.le]
      have hphi_0 : herbrandPhi p K L 0 < herbrandPhi p K L b := hstep_pos le_rfl hb_pos
      rw [herbrandPhi_zero] at hphi_0
      linarith

lemma herbrandPhi_bddBelow_set (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] (u : ℝ) :
    BddBelow { t : ℝ | u ≤ herbrandPhi p K L t } := by
  refine ⟨min u 0 - 1, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have hle : t ≤ 0 := le_trans hlt.le (by linarith [min_le_right u 0])
  have hphi : herbrandPhi p K L t = t := by simp [herbrandPhi, hle]
  change u ≤ herbrandPhi p K L t at ht
  rw [hphi] at ht
  linarith [min_le_left u 0]

lemma herbrandPhi_nonempty_set (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] (u : ℝ) :
    { t : ℝ | u ≤ herbrandPhi p K L t }.Nonempty := by
  let g0 : ℝ := (Nat.card (padicLowerRamificationGroup p K L 0) : ℝ)
  have hg0_pos : 0 < g0 := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (u * g0))
  refine ⟨m, ?_⟩
  change u ≤ herbrandPhi p K L m
  rw [herbrandPhi_nat]
  have hterm : ∀ i ∈ Finset.Ico 1 (m + 1), (1 / g0 : ℝ) ≤
      (Nat.card (padicLowerRamificationGroup p K L i) : ℝ) / g0 := by
    intro i _
    apply div_le_div_of_nonneg_right _ hg0_pos.le
    exact_mod_cast Nat.succ_le_of_lt (Nat.card_pos (α := padicLowerRamificationGroup p K L i))
  have hsum : (m : ℝ) / g0 ≤ ∑ i ∈ Finset.Ico 1 (m + 1),
      (Nat.card (padicLowerRamificationGroup p K L i) : ℝ) / g0 := by
    calc (m : ℝ) / g0 = ∑ _ ∈ Finset.Ico 1 (m + 1), (1 / g0 : ℝ) := by
          simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hu : u ≤ (m : ℝ) / g0 := (le_div_iff₀ hg0_pos).mpr ((le_max_right 0 _).trans hm.le)
  exact hu.trans hsum

/-- Inverse Herbrand function `ψ_{L/K}(u) = inf { t | u ≤ φ_{L/K}(t) }`. -/
def herbrandPsi (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] (u : ℝ) : ℝ :=
  sInf { t : ℝ | u ≤ herbrandPhi p K L t }

/-- Upper ramification subgroup `G^u = G_{⌈ψ(u)⌉}` for `u ≥ 0` (and `⊤` for `u < 0`). -/
def upperRamificationGroup (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] (u : ℝ) :
    Subgroup (L ≃ₐ[K] L) :=
  if u < 0 then ⊤
  else padicLowerRamificationGroup p K L (Nat.ceil (herbrandPsi p K L u))

lemma nat_le_ceil_herbrandPsi_of_lt (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] {i : ℕ} {u : ℝ} (hi : 1 ≤ i)
    (hu : herbrandPhi p K L (i - 1 : ℕ) < u) :
    i ≤ Nat.ceil (herbrandPsi p K L u) := by
  have hle : (i - 1 : ℕ) ≤ herbrandPsi p K L u := by
    apply le_csInf (herbrandPhi_nonempty_set p K L u)
    intro t ht
    by_contra hlt
    push Not at hlt
    change u ≤ herbrandPhi p K L t at ht
    have hphi := herbrandPhi_strictMono p K L hlt
    linarith
  have hlt : ((i - 1 : ℕ) : ℝ) < herbrandPsi p K L u := by
    by_contra! hge
    have hmem : ∀ ε : ℝ, 0 < ε → u ≤ herbrandPhi p K L (((i - 1 : ℕ) : ℝ) + ε) := by
      intro ε hε
      have hex : ∃ t ∈ { t : ℝ | u ≤ herbrandPhi p K L t },
          t < ((i - 1 : ℕ) : ℝ) + ε := by
        have hlt_sInf : herbrandPsi p K L u < ((i - 1 : ℕ) : ℝ) + ε := by linarith
        dsimp only [herbrandPsi] at hlt_sInf
        exact (csInf_lt_iff (herbrandPhi_bddBelow_set p K L u)
          (herbrandPhi_nonempty_set p K L u)).mp hlt_sInf
      obtain ⟨t, ht, hlt'⟩ := hex
      change u ≤ herbrandPhi p K L t at ht
      exact ht.trans (herbrandPhi_strictMono p K L hlt').le
    let g0 : ℝ := (Nat.card (padicLowerRamificationGroup p K L 0) : ℝ)
    let gi : ℝ := (Nat.card (padicLowerRamificationGroup p K L i) : ℝ) / g0
    have hgi_pos : 0 < gi :=
      div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
    let ε := min (1 / 2) ((u - herbrandPhi p K L (i - 1 : ℕ)) / (2 * gi))
    have hε_pos : 0 < ε := by
      apply lt_min (by norm_num)
      exact div_pos (sub_pos.mpr hu) (by positivity)
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hphi_eps : herbrandPhi p K L (((i - 1 : ℕ) : ℝ) + ε) =
        herbrandPhi p K L (i - 1 : ℕ) + ε * gi := by
      have hpos : ¬ (((i - 1 : ℕ) : ℝ) + ε ≤ 0) := by
        have : (0 : ℝ) ≤ (i - 1 : ℕ) := Nat.cast_nonneg _
        linarith
      have hceil : Nat.ceil (((i - 1 : ℕ) : ℝ) + ε) = i := by
        have hi_eq : ((i - 1 : ℕ) : ℝ) + 1 = i := by exact_mod_cast Nat.sub_add_cancel hi
        rw [Nat.ceil_eq_iff (Nat.pos_of_ne_zero (by omega)).ne']
        exact ⟨by linarith, by linarith⟩
      rw [herbrandPhi, ite_eq_right hpos, hceil, herbrandPhi_nat]
      have hsub1 : ((i - 1 : ℕ) + 1 : ℕ) = i := Nat.sub_add_cancel hi
      rw [hsub1]
      simp [gi, g0]
    have hbound := hmem ε hε_pos
    rw [hphi_eps] at hbound
    have : ε * gi ≤ (u - herbrandPhi p K L (i - 1 : ℕ)) / 2 := by
      calc ε * gi ≤ ((u - herbrandPhi p K L (i - 1 : ℕ)) / (2 * gi)) * gi :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hgi_pos.le
        _ = (u - herbrandPhi p K L (i - 1 : ℕ)) / 2 := by
            field_simp [hgi_pos.ne']
    linarith
  have hi_eq : (i - 1 : ℕ) + 1 = i := Nat.sub_add_cancel hi
  rw [← hi_eq]
  exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hlt))

lemma upperRamificationGroup_le_of_lt (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] {i : ℕ} {u : ℝ} (hi : 1 ≤ i)
    (hu : herbrandPhi p K L (i - 1 : ℕ) < u) :
    upperRamificationGroup p K L u ≤
      padicLowerRamificationGroup p K L i := by
  have hu_pos : ¬ u < 0 := by
    have : (0 : ℝ) ≤ herbrandPhi p K L (i - 1 : ℕ) := by
      rw [← herbrandPhi_zero p K L]
      exact (herbrandPhi_strictMono p K L).monotone (Nat.cast_nonneg _)
    linarith
  rw [upperRamificationGroup, ite_eq_right hu_pos]
  exact padicLowerRamificationGroup_antitone p K L (nat_le_ceil_herbrandPsi_of_lt p K L hi hu)

lemma le_upperRamificationGroup_of_le (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] {i : ℕ} {u : ℝ}
    (hu : u ≤ herbrandPhi p K L i) :
    padicLowerRamificationGroup p K L i ≤
      upperRamificationGroup p K L u := by
  by_cases hu0 : u < 0
  · simp [upperRamificationGroup, hu0]
  · rw [upperRamificationGroup, ite_eq_right hu0]
    have hpsi : herbrandPsi p K L u ≤ i := csInf_le (herbrandPhi_bddBelow_set p K L u) hu
    have hceil : Nat.ceil (herbrandPsi p K L u) ≤ i := Nat.ceil_le.mpr hpsi
    exact padicLowerRamificationGroup_antitone p K L hceil

/-- Submodule `V^H` of vectors fixed by a subgroup `H ≤ G` under a representation `ρ`. -/
def fixedBySubgroup {k G V : Type*} [Ring k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) : Submodule k V where
  carrier := { v : V | ∀ h ∈ H, ρ h v = v }
  zero_mem' h _ := map_zero (ρ h)
  add_mem' hx hy h hh := by rw [map_add, hx h hh, hy h hh]
  smul_mem' c x hx h hh := by rw [LinearMap.map_smul, hx h hh]

lemma fixedBySubgroup_antitone {k G V : Type*} [Ring k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    fixedBySubgroup ρ H₂ ≤ fixedBySubgroup ρ H₁ :=
  fun _ hv g hg => hv g (h hg)

lemma finrank_quotient_top_eq_zero {k V : Type*} [Field k] [AddCommGroup V] [Module k V] :
    Module.finrank k (V ⧸ (⊤ : Submodule k V)) = 0 := by
  have hsub : Subsingleton (V ⧸ (⊤ : Submodule k V)) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact @Module.finrank_zero_of_subsingleton k (V ⧸ (⊤ : Submodule k V)) _ _ _ _ hsub

lemma finrank_quotient_anti {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] {M N : Submodule k V} (h : M ≤ N) :
    Module.finrank k (V ⧸ N) ≤ Module.finrank k (V ⧸ M) := by
  have hM := M.finrank_quotient_add_finrank
  have hN := N.finrank_quotient_add_finrank
  have hle : Module.finrank k M ≤ Module.finrank k N := Submodule.finrank_mono h
  omega

/-- Swan conductor `Sw(ρ) = ∑_{i=1}^∞ (|G_i| / |G_0|) * dim(V / V^{G_i})` of a finite Galois
representation `ρ : Gal(L/K) →* End(V)`. -/
def swanConductorFinite (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V) : ℚ :=
  ∑ i ∈ Finset.Ico 1 (ramificationBound p K L),
    ((Nat.card (padicLowerRamificationGroup p K L i) : ℚ) /
     (Nat.card (padicLowerRamificationGroup p K L 0) : ℚ)) *
      (Module.finrank ℚ_[ℓ]
        (V ⧸ fixedBySubgroup ρ (padicLowerRamificationGroup p K L i)) : ℚ)

lemma swanConductorFinite_nonneg (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V) :
    0 ≤ swanConductorFinite p K L ρ := by
  apply Finset.sum_nonneg
  intro i _
  positivity

lemma swanConductorFinite_eq_sum_of_le (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V) {M : ℕ} (hM : ramificationBound p K L ≤ M) :
    swanConductorFinite p K L ρ =
      ∑ i ∈ Finset.Ico 1 M,
        ((Nat.card (padicLowerRamificationGroup p K L i) : ℚ) /
         (Nat.card (padicLowerRamificationGroup p K L 0) : ℚ)) *
          (Module.finrank ℚ_[ℓ]
            (V ⧸ fixedBySubgroup ρ (padicLowerRamificationGroup p K L i)) : ℚ) := by
  by_cases hB : ramificationBound p K L = 0
  · simp only [swanConductorFinite, hB, Finset.Ico_eq_empty_of_le zero_le_one, Finset.sum_empty]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hbot : padicLowerRamificationGroup p K L i = ⊥ :=
      lowerRamificationGroup_eq_bot_of_ge p K L (by omega)
    have htop : fixedBySubgroup ρ ⊥ = ⊤ := by
      ext v; simp [fixedBySubgroup]
    rw [hbot, htop]
    simp [finrank_quotient_top_eq_zero]
  · have h1B : 1 ≤ ramificationBound p K L := Nat.pos_of_ne_zero hB
    rw [swanConductorFinite, ← Finset.sum_Ico_consecutive _ h1B hM, eq_comm, add_eq_left]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : ramificationBound p K L ≤ i := (Finset.mem_Ico.mp hi).1
    have hbot := lowerRamificationGroup_eq_bot_of_ge p K L hi'
    have htop : fixedBySubgroup ρ ⊥ = ⊤ := by
      ext v; simp [fixedBySubgroup]
    rw [hbot, htop]
    simp [finrank_quotient_top_eq_zero]

lemma swanConductorFinite_eq_zero_of_wild_eq_bot (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V)
    (hbot : padicLowerRamificationGroup p K L 1 = ⊥) :
    swanConductorFinite p K L ρ = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have hle : padicLowerRamificationGroup p K L i ≤ ⊥ :=
    (padicLowerRamificationGroup_antitone p K L hi1).trans hbot.le
  rw [eq_bot_iff.mpr hle]
  have htop : fixedBySubgroup ρ ⊥ = ⊤ := by ext v; simp [fixedBySubgroup]
  rw [htop]
  simp [finrank_quotient_top_eq_zero]

lemma swanConductorFinite_eq_sum_jumps (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module.Finite ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V) :
    let G := fun i => padicLowerRamificationGroup p K L i
    let N := max 1 (ramificationBound p K L)
    let codim := fun i => (Module.finrank ℚ_[ℓ] (V ⧸ fixedBySubgroup ρ (G i)) : ℚ)
    swanConductorFinite p K L ρ =
      ∑ j ∈ Finset.Ico 1 N,
        (∑ i ∈ Finset.Ico 1 (j + 1), (Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)) *
          (codim j - codim (j + 1)) := by
  intro G N codim
  rw [swanConductorFinite_eq_sum_of_le p K L ρ (le_max_right 1 (ramificationBound p K L))]
  have hN_bot : G N = ⊥ := lowerRamificationGroup_eq_bot_of_ge p K L (le_max_right 1 _)
  have hcodim_N : codim N = 0 := by
    have htop : fixedBySubgroup ρ (G N) = ⊤ := by
      rw [hN_bot]; ext v; simp [fixedBySubgroup]
    dsimp [codim]
    rw [htop, finrank_quotient_top_eq_zero]
    simp
  have htele_gen : ∀ (d a : ℕ),
      ∑ j ∈ Finset.Ico a (a + d), (codim j - codim (j + 1)) = codim a - codim (a + d) := by
    intro d
    induction d with
    | zero => intro a; simp
    | succ d ih =>
      intro a
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih a]
      ring
  have htele : ∀ i ∈ Finset.Ico 1 N,
      codim i = ∑ j ∈ Finset.Ico i N, (codim j - codim (j + 1)) := by
    intro i hi
    have hiN : i ≤ N := (Finset.mem_Ico.mp hi).2.le
    rw [← Nat.add_sub_cancel' hiN, htele_gen (N - i) i, Nat.add_sub_cancel' hiN, hcodim_N, sub_zero]
  calc
    ∑ i ∈ Finset.Ico 1 N, ((Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)) * codim i
      = ∑ i ∈ Finset.Ico 1 N,
          ∑ j ∈ Finset.Ico i N,
            ((Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)) * (codim j - codim (j + 1)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [htele i hi, Finset.mul_sum]
    _ = ∑ i ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Ico 1 N,
          (if i ≤ j then ((Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)) * (codim j - codim (j + 1))
           else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_Ico, Finset.mem_filter]
        omega
    _ = ∑ j ∈ Finset.Ico 1 N, ∑ i ∈ Finset.Ico 1 N,
          (if i ≤ j then ((Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)) * (codim j - codim (j + 1))
           else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.Ico 1 N,
          ∑ i ∈ Finset.Ico 1 (j + 1),
            ((Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)) * (codim j - codim (j + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjN : j < N := (Finset.mem_Ico.mp hj).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [Finset.mem_Ico, Finset.mem_filter]
        omega
    _ = ∑ j ∈ Finset.Ico 1 N,
          (∑ i ∈ Finset.Ico 1 (j + 1), (Nat.card (G i) : ℚ) / (Nat.card (G 0) : ℚ)) *
            (codim j - codim (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]

/-- Absolute upper ramification subgroup `G_K^u ≤ Gal(K̄/K)` for `u : ℝ`. -/
def absUpperRamificationGroup (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (u : ℝ) :
    Subgroup (Field.absoluteGaloisGroup K) where
  carrier := { σ | ∀ (L : IntermediateField K (PadicAlgClExt p K))
    [FiniteDimensional K L] [Normal K L],
    PadicAlgClExt.absGalRestrictHom p K L σ ∈ upperRamificationGroup p K L u }
  one_mem' L _ _ := by
    rw [map_one]
    exact Subgroup.one_mem _
  mul_mem' {σ τ} hσ hτ L _ _ := by
    rw [map_mul]
    exact Subgroup.mul_mem _ (hσ L) (hτ L)
  inv_mem' {σ} hσ L _ _ := by
    rw [map_inv]
    exact Subgroup.inv_mem _ (hσ L)

/-- Swan conductor `sw_K(ρ)` of an arbitrary `ℚ_[ℓ]`-representation `ρ` of `Gal(K̄/K)`,
defined as the supremum of rational lower Riemann sums of `u ↦ codim(V^{G_K^u})` over `u > 0`
(matching `∫_0^∞ dim(V / V^{G_K^u}) du`).

Note: `Real.sSup` returns `0` if the set of Riemann sums is not bounded above; for
`ρ = elladicH1Rep C ℓ` of any smooth proper curve `C / K` (with `p ≠ ℓ`), boundedness is
established unconditionally in `SimplyBranched.Conductors.Kisin.bddAbove_swanConductor_elladicH1Rep`. -/
def swanConductor (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*}
    [AddCommGroup V] [Module ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) V) : ℝ :=
  sSup { s : ℝ | ∃ (n : ℕ) (q : Fin (n + 1) → ℚ),
    q 0 = 0 ∧ StrictMono q ∧
    s = ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
      (Module.finrank ℚ_[ℓ]
        (V ⧸ fixedBySubgroup ρ (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) }

/-- Two representations with identical codimension of `G_K^u`-invariants for every `u > 0`
have equal Swan conductors. -/
lemma swanConductor_congr_codim (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ℓ₁ ℓ₂ : ℕ} [Fact ℓ₁.Prime] [Fact ℓ₂.Prime]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ_[ℓ₁] V₁] [AddCommGroup V₂] [Module ℚ_[ℓ₂] V₂]
    (ρ₁ : Representation ℚ_[ℓ₁] (Field.absoluteGaloisGroup K) V₁)
    (ρ₂ : Representation ℚ_[ℓ₂] (Field.absoluteGaloisGroup K) V₂)
    (hcodim : ∀ u : ℝ, 0 < u →
      Module.finrank ℚ_[ℓ₁] (V₁ ⧸ fixedBySubgroup ρ₁ (absUpperRamificationGroup p K u)) =
        Module.finrank ℚ_[ℓ₂] (V₂ ⧸ fixedBySubgroup ρ₂ (absUpperRamificationGroup p K u))) :
    swanConductor p K ρ₁ = swanConductor p K ρ₂ := by
  unfold swanConductor
  congr 1
  ext s
  constructor <;> rintro ⟨n, q, hq0, hqm, rfl⟩ <;>
    refine ⟨n, q, hq0, hqm, Finset.sum_congr rfl fun k _ => ?_⟩
  · have hpos : (0 : ℝ) < (q k.succ : ℝ) := by
      have h0 : q 0 < q k.succ := hqm (Fin.succ_pos k)
      rw [hq0] at h0
      exact_mod_cast h0
    rw [hcodim (q k.succ : ℝ) hpos]
  · have hpos : (0 : ℝ) < (q k.succ : ℝ) := by
      have h0 : q 0 < q k.succ := hqm (Fin.succ_pos k)
      rw [hq0] at h0
      exact_mod_cast h0
    rw [hcodim (q k.succ : ℝ) hpos]

lemma swanConductor_nonneg (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*}
    [AddCommGroup V] [Module ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) V) :
    0 ≤ swanConductor p K ρ := by
  by_cases hbd : BddAbove { s : ℝ | ∃ (n : ℕ) (q : Fin (n + 1) → ℚ),
      q 0 = 0 ∧ StrictMono q ∧
      s = ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
        (Module.finrank ℚ_[ℓ]
          (V ⧸ fixedBySubgroup ρ (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) }
  · refine le_csSup hbd ⟨0, fun _ => 0, rfl, fun a b hab => absurd hab (by omega), by simp⟩
  · exact (Real.sSup_of_not_bddAbove hbd).ge

lemma swanConductor_trivial (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*}
    [AddCommGroup V] [Module ℚ_[ℓ] V] :
    swanConductor p K (Representation.trivial ℚ_[ℓ] (Field.absoluteGaloisGroup K) V) = 0 := by
  have hset : { s : ℝ | ∃ (n : ℕ) (q : Fin (n + 1) → ℚ),
      q 0 = 0 ∧ StrictMono q ∧
      s = ∑ k : Fin n, ((q k.succ : ℝ) - (q k.castSucc : ℝ)) *
        (Module.finrank ℚ_[ℓ]
          (V ⧸ fixedBySubgroup (Representation.trivial ℚ_[ℓ] _ V)
            (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) } = {0} := by
    ext s
    constructor
    · rintro ⟨n, q, _, _, rfl⟩
      simp only [Set.mem_singleton_iff]
      apply Finset.sum_eq_zero
      intro k _
      have htop : fixedBySubgroup (Representation.trivial ℚ_[ℓ] (Field.absoluteGaloisGroup K) V)
          (absUpperRamificationGroup p K (q k.succ : ℝ)) = ⊤ := by
        ext v; simp [fixedBySubgroup, Representation.trivial]
      rw [htop, finrank_quotient_top_eq_zero]
      simp
    · intro hs
      rw [Set.mem_singleton_iff.mp hs]
      exact ⟨0, fun _ => 0, rfl, fun a b hab => absurd hab (by omega), by simp⟩
  simp [swanConductor, hset]

lemma swanConductor_eq_zero_of_wildInertia_trivial (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*}
    [AddCommGroup V] [Module ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) V)
    (htame : ∀ u : ℝ, 0 < u →
      absUpperRamificationGroup p K u ≤ MonoidHom.ker ρ) :
    swanConductor p K ρ = 0 := by
  have hset : { s : ℝ | ∃ (n : ℕ) (q : Fin (n + 1) → ℚ),
      q 0 = 0 ∧ StrictMono q ∧
      s = ∑ k : Fin n, ((q k.succ : ℝ) - (q k.castSucc : ℝ)) *
        (Module.finrank ℚ_[ℓ]
          (V ⧸ fixedBySubgroup ρ (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) } = {0} := by
    ext s
    constructor
    · rintro ⟨n, q, hq0, hqs, rfl⟩
      simp only [Set.mem_singleton_iff]
      apply Finset.sum_eq_zero
      intro k _
      have hkpos : (0 : ℝ) < (q k.succ : ℝ) := by
        have hq_pos : 0 < q k.succ := hq0 ▸ hqs (Fin.succ_pos k)
        exact_mod_cast hq_pos
      have htop : fixedBySubgroup ρ (absUpperRamificationGroup p K (q k.succ : ℝ)) = ⊤ := by
        ext v
        simp only [Submodule.mem_top, iff_true]
        intro g hg
        have hker : g ∈ MonoidHom.ker ρ := htame _ hkpos hg
        rw [MonoidHom.mem_ker] at hker
        rw [hker]
        rfl
      rw [htop, finrank_quotient_top_eq_zero]
      simp
    · intro hs
      rw [Set.mem_singleton_iff.mp hs]
      exact ⟨0, fun _ => 0, rfl, fun a b hab => absurd hab (by omega), by simp⟩
  simp [swanConductor, hset]

lemma swanConductor_le_swanConductorFinite (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*}
    [AddCommGroup V] [Module ℚ_[ℓ] V] [Module.Finite ℚ_[ℓ] V]
    (L : IntermediateField K (PadicAlgClExt p K)) [FiniteDimensional K L] [Normal K L]
    (ρL : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V)
    (ρ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) V)
    (hfac : ρ = ρL.comp (PadicAlgClExt.absGalRestrictHom p K L)) :
    swanConductor p K ρ ≤ (swanConductorFinite p K L ρL : ℝ) := by
  refine csSup_le ⟨0, 0, fun _ => 0, rfl, fun a b hab => absurd hab (by omega), by simp⟩ ?_
  rintro s ⟨n, q, hq0, hqs, rfl⟩
  let G := fun i => padicLowerRamificationGroup p K L i
  let N := max 1 (ramificationBound p K L)
  let c : ℕ → ℝ := fun i => (Module.finrank ℚ_[ℓ] (V ⧸ fixedBySubgroup ρL (G i)) : ℝ)
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i => Nat.cast_nonneg _
  have hc_anti : Antitone c := by
    intro i j hij
    exact Nat.cast_le.mpr (finrank_quotient_anti
      (fixedBySubgroup_antitone ρL (padicLowerRamificationGroup_antitone p K L hij)))
  have hcN : ∀ i, N ≤ i → c i = 0 := by
    intro i hi
    have hbot := lowerRamificationGroup_eq_bot_of_ge p K L ((le_max_right 1 _).trans hi)
    have htop : fixedBySubgroup ρL (G i) = ⊤ := by
      dsimp [G]
      rw [hbot]; ext v; simp [fixedBySubgroup]
    dsimp [c]
    rw [htop, finrank_quotient_top_eq_zero]
    simp
  have hsub : ∀ u : ℝ,
      fixedBySubgroup ρL (upperRamificationGroup p K L u) ≤
        fixedBySubgroup ρ (absUpperRamificationGroup p K u) := by
    intro u v hv σ hσ
    rw [hfac, MonoidHom.comp_apply]
    exact hv _ (hσ L)
  have hdim_le : ∀ u : ℝ,
      (Module.finrank ℚ_[ℓ]
        (V ⧸ fixedBySubgroup ρ (absUpperRamificationGroup p K u)) : ℝ) ≤
      (Module.finrank ℚ_[ℓ]
        (V ⧸ fixedBySubgroup ρL (upperRamificationGroup p K L u)) : ℝ) :=
    fun u => Nat.cast_le.mpr (finrank_quotient_anti (hsub u))
  let ov : ℝ → ℝ → ℕ → ℝ := fun a b i =>
    max 0 (min b (herbrandPhi p K L i) - max a (herbrandPhi p K L (i - 1)))
  have hstep_le : ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b),
      (b - a) * (Module.finrank ℚ_[ℓ]
        (V ⧸ fixedBySubgroup ρL (upperRamificationGroup p K L b)) : ℝ) ≤
      ∑ i ∈ Finset.Ico 1 N, ov a b i * c i := by
    intro a b ha hab
    have hpos_b : 0 < b := lt_of_le_of_lt ha hab
    by_cases hgt : herbrandPhi p K L (N - 1 : ℕ) < b
    · have hupper_bot : upperRamificationGroup p K L b ≤ G N :=
        upperRamificationGroup_le_of_lt p K L (le_max_left 1 _) hgt
      have hNbot : G N = ⊥ := lowerRamificationGroup_eq_bot_of_ge p K L (le_max_right 1 _)
      have htop : fixedBySubgroup ρL (upperRamificationGroup p K L b) = ⊤ := by
        rw [eq_bot_iff.mpr (hupper_bot.trans hNbot.le)]
        ext v; simp [fixedBySubgroup]
      rw [htop, finrank_quotient_top_eq_zero]
      simp only [Nat.cast_zero, mul_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_left _ _) (hc_nonneg i)
    · have hb_le_phi : b ≤ herbrandPhi p K L (N - 1 : ℕ) := le_of_not_gt hgt
      let S := (Finset.Ico 1 N).filter (fun i : ℕ => b ≤ herbrandPhi p K L i)
      have hN_gt : 1 ≤ N := le_max_left 1 _
      have hS_ne : S.Nonempty := by
        by_cases hN1 : N = 1
        · exfalso
          have : b ≤ herbrandPhi p K L 0 := by simpa [hN1] using hb_le_phi
          rw [herbrandPhi_zero] at this
          linarith
        · have hlt_N : N - 1 < N := Nat.sub_lt hN_gt Nat.one_pos
          have h1_le : 1 ≤ N - 1 := by omega
          exact ⟨N - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1_le, hlt_N⟩, hb_le_phi⟩⟩
      let i0 := S.min' hS_ne
      have hi0_mem : i0 ∈ S := Finset.min'_mem S hS_ne
      have hi0_Ico : i0 ∈ Finset.Ico 1 N := (Finset.mem_filter.mp hi0_mem).1
      have hi0_ge1 : 1 ≤ i0 := (Finset.mem_Ico.mp hi0_Ico).1
      have hi0_ltN : i0 < N := (Finset.mem_Ico.mp hi0_Ico).2
      have hbi0 : b ≤ herbrandPhi p K L i0 := (Finset.mem_filter.mp hi0_mem).2
      have hi0_prev : herbrandPhi p K L (i0 - 1 : ℕ) < b := by
        by_cases hi01 : i0 = 1
        · simpa [hi01, herbrandPhi_zero] using hpos_b
        · have hprev_mem : i0 - 1 ∈ Finset.Ico 1 N :=
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          by_contra! hle
          have hprev_S : i0 - 1 ∈ S := Finset.mem_filter.mpr ⟨hprev_mem, hle⟩
          have := Finset.min'_le S (i0 - 1) hprev_S
          omega
      have hupper_le : upperRamificationGroup p K L b ≤ G i0 :=
        upperRamificationGroup_le_of_lt p K L hi0_ge1 hi0_prev
      have hdim_i0 : (Module.finrank ℚ_[ℓ]
          (V ⧸ fixedBySubgroup ρL (upperRamificationGroup p K L b)) : ℝ) ≤ c i0 :=
        Nat.cast_le.mpr (finrank_quotient_anti (fixedBySubgroup_antitone ρL hupper_le))
      have hlen_cov : b - a ≤ ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i := by
        have hsub_len : ∀ {m : ℕ} {x y : ℝ}, 0 ≤ x → x ≤ y →
            y ≤ herbrandPhi p K L m →
            y - x ≤ ∑ i ∈ Finset.Ico 1 (m + 1), ov x y i := by
          intro m
          induction m with
          | zero =>
            intro x y hx hxy hy0
            simp [herbrandPhi_zero] at hy0
            have : x = y := by linarith
            simp [this]
          | succ m ih =>
            intro x y hx hxy hym
            by_cases hym' : y ≤ herbrandPhi p K L m
            · calc y - x ≤ ∑ i ∈ Finset.Ico 1 (m + 1), ov x y i := ih hx hxy hym'
                _ ≤ ∑ i ∈ Finset.Ico 1 (m + 2), ov x y i := by
                  conv_rhs => rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 _)]
                  exact le_add_of_nonneg_right (le_max_left _ _)
            · have hy_gt : herbrandPhi p K L m < y := lt_of_not_ge hym'
              rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 _)]
              by_cases hxm : x ≤ herbrandPhi p K L m
              · have h1 : herbrandPhi p K L m - x ≤
                    ∑ i ∈ Finset.Ico 1 (m + 1), ov x (herbrandPhi p K L m) i :=
                  ih hx hxm le_rfl
                have hmon : ∀ i ∈ Finset.Ico 1 (m + 1),
                    ov x (herbrandPhi p K L m) i ≤ ov x y i := by
                  intro i _
                  dsimp [ov]
                  exact max_le_max le_rfl (sub_le_sub_right (min_le_min_right _ hy_gt.le) _)
                have h1' : herbrandPhi p K L m - x ≤ ∑ i ∈ Finset.Ico 1 (m + 1), ov x y i :=
                  h1.trans (Finset.sum_le_sum hmon)
                have hlast : y - herbrandPhi p K L m ≤ ov x y (m + 1) := by
                  dsimp [ov]
                  have hphi_sub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
                  rw [hphi_sub, min_eq_left hym, max_eq_right hxm]
                  exact le_max_right _ _
                linarith
              · have hx_gt : herbrandPhi p K L m < x := lt_of_not_ge hxm
                have hlast : y - x ≤ ov x y (m + 1) := by
                  dsimp [ov]
                  have hphi_sub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
                  rw [hphi_sub, min_eq_left hym, max_eq_left hx_gt.le]
                  exact le_max_right _ _
                have h0 : 0 ≤ ∑ i ∈ Finset.Ico 1 (m + 1), ov x y i :=
                  Finset.sum_nonneg fun i _ => le_max_left _ _
                linarith
        exact hsub_len ha hab.le hbi0
      have hterm_mono : ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i * c i0 ≤
          ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i * c i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi_le : i ≤ i0 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
        exact mul_le_mul_of_nonneg_left (hc_anti hi_le) (le_max_left _ _)
      have hsum_sub : ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i * c i ≤
          ∑ i ∈ Finset.Ico 1 N, ov a b i * c i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt hi0_ltN))
          (fun i _ _ => mul_nonneg (le_max_left _ _) (hc_nonneg i))
      calc (b - a) * (Module.finrank ℚ_[ℓ]
              (V ⧸ fixedBySubgroup ρL (upperRamificationGroup p K L b)) : ℝ)
          ≤ (b - a) * c i0 := mul_le_mul_of_nonneg_left hdim_i0 (sub_nonneg.mpr hab.le)
        _ ≤ (∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i) * c i0 :=
            mul_le_mul_of_nonneg_right hlen_cov (hc_nonneg i0)
        _ = ∑ i ∈ Finset.Ico 1 (i0 + 1), ov a b i * c i0 := Finset.sum_mul _ _ _
        _ ≤ ∑ i ∈ Finset.Ico 1 N, ov a b i * c i := hterm_mono.trans hsum_sub
  have hsum_ov : ∀ i ∈ Finset.Ico 1 N,
      ∑ k : Fin n, ov (q k.castSucc : ℝ) (q k.succ : ℝ) i ≤
        herbrandPhi p K L i - herbrandPhi p K L (i - 1 : ℕ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hdisj : ∀ (m : ℕ) (r : Fin (m + 1) → ℚ), r 0 = 0 → StrictMono r →
        ∑ k : Fin m, ov (r k.castSucc : ℝ) (r k.succ : ℝ) i ≤
          herbrandPhi p K L i - herbrandPhi p K L (i - 1 : ℕ) := by
      intro m
      induction m with
      | zero =>
        intro r _ _
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        exact sub_nonneg.mpr ((herbrandPhi_strictMono p K L).monotone (by exact_mod_cast Nat.sub_le i 1))
      | succ m ih =>
        intro r hr0 hrs
        let r' : Fin (m + 1) → ℚ := fun j => r j.castSucc
        have hr0' : r' 0 = 0 := hr0
        have hrs' : StrictMono r' := fun a b hab => hrs (Fin.castSucc_lt_castSucc_iff.mpr hab)
        have hih := ih r' hr0' hrs'
        have hsplit : ∑ k : Fin (m + 1), ov (r k.castSucc : ℝ) (r k.succ : ℝ) i =
            (∑ k : Fin m, ov (r' k.castSucc : ℝ) (r' k.succ : ℝ) i) +
              ov (r (Fin.last m).castSucc : ℝ) (r (Fin.last m).succ : ℝ) i := by
          rw [Fin.sum_univ_castSucc]
          rfl
        have hbound_end : ∀ (k : ℕ) (p_fn : Fin (k + 1) → ℚ), p_fn 0 = 0 → StrictMono p_fn →
            ∑ j : Fin k, ov (p_fn j.castSucc : ℝ) (p_fn j.succ : ℝ) i ≤
              max 0 (min (p_fn (Fin.last k) : ℝ) (herbrandPhi p K L i) -
                herbrandPhi p K L (i - 1 : ℕ)) := by
          intro k
          induction k with
          | zero =>
            intro _ _ _
            simp
          | succ k ihk =>
            intro p_fn hp0 hps
            let p' : Fin (k + 1) → ℚ := fun j => p_fn j.castSucc
            have h1 := ihk p' hp0 (fun a b hab => hps (Fin.castSucc_lt_castSucc_iff.mpr hab))
            rw [Fin.sum_univ_castSucc]
            dsimp [p'] at h1
            have hp_mono : (p_fn (Fin.last k).castSucc : ℝ) ≤ (p_fn (Fin.last (k + 1)) : ℝ) := by
              exact_mod_cast (hps.monotone (Fin.le_last (Fin.last k).castSucc))
            change ∑ j : Fin k, ov (p_fn j.castSucc.castSucc : ℝ) (p_fn j.succ.castSucc : ℝ) i +
                ov (p_fn (Fin.last k).castSucc : ℝ) (p_fn (Fin.last (k + 1)) : ℝ) i ≤ _
            have hle_last : ∀ (x y α β : ℝ), α ≤ β → x ≤ y →
                max 0 (min x β - α) + max 0 (min y β - max x α) ≤ max 0 (min y β - α) := by
              intro x y α β hαβ hxy
              by_cases hxα : x ≤ α
              · have hm1 : min x β - α ≤ 0 := by linarith [min_le_left x β]
                rw [max_eq_left hm1, zero_add, max_eq_right hxα]
              · have hαx : α < x := lt_of_not_ge hxα
                rw [max_eq_left hαx.le]
                by_cases hβy : β ≤ y
                · by_cases hβx : β ≤ x
                  · have hm2 : min y β - x ≤ 0 := by linarith [min_le_right y β]
                    rw [max_eq_left hm2, add_zero, min_eq_right hβx, min_eq_right hβy]
                  · have hxβ : x < β := lt_of_not_ge hβx
                    rw [min_eq_left hxβ.le, min_eq_right hβy]
                    rw [max_eq_right (sub_nonneg.mpr hαx.le),
                        max_eq_right (sub_nonneg.mpr hxβ.le),
                        max_eq_right (sub_nonneg.mpr (hαx.le.trans hxβ.le))]
                    linarith
                · have hyβ : y < β := lt_of_not_ge hβy
                  have hxβ : x < β := hxy.trans_lt hyβ
                  rw [min_eq_left hxβ.le, min_eq_left hyβ.le]
                  rw [max_eq_right (sub_nonneg.mpr hαx.le),
                      max_eq_right (sub_nonneg.mpr hxy),
                      max_eq_right (sub_nonneg.mpr (hαx.le.trans hxy))]
                  linarith
            have htr := hle_last (p_fn (Fin.last k).castSucc : ℝ)
              (p_fn (Fin.last (k + 1)) : ℝ) (herbrandPhi p K L (i - 1 : ℕ))
              (herbrandPhi p K L i)
              ((herbrandPhi_strictMono p K L).monotone (by exact_mod_cast Nat.sub_le i 1))
              hp_mono
            have h1' : ∑ j : Fin k, ov (p_fn j.castSucc.castSucc : ℝ) (p_fn j.succ.castSucc : ℝ) i ≤
                max 0 (min (p_fn (Fin.last k).castSucc : ℝ) (herbrandPhi p K L i) -
                  herbrandPhi p K L (i - 1 : ℕ)) := by
              convert h1 using 2
              simp
            have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
            have hphi : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
              rw [Nat.cast_sub hi1, Nat.cast_one]
            dsimp [ov] at htr h1' ⊢
            rw [hphi] at htr h1' ⊢
            linarith
        have hb := hbound_end (m + 1) r hr0 hrs
        calc ∑ k : Fin (m + 1), ov (r k.castSucc : ℝ) (r k.succ : ℝ) i
            ≤ max 0 (min (r (Fin.last (m + 1)) : ℝ) (herbrandPhi p K L i) -
                herbrandPhi p K L (i - 1 : ℕ)) := hb
          _ ≤ herbrandPhi p K L i - herbrandPhi p K L (i - 1 : ℕ) := by
            rw [max_le_iff]
            exact ⟨sub_nonneg.mpr ((herbrandPhi_strictMono p K L).monotone
                (by exact_mod_cast Nat.sub_le i 1)),
              sub_le_sub_right (min_le_right _ _) _⟩
    exact hdisj n q hq0 hqs
  have hmain : ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
      (Module.finrank ℚ_[ℓ]
        (V ⧸ fixedBySubgroup ρ (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ) ≤
      ∑ i ∈ Finset.Ico 1 N,
        (herbrandPhi p K L i - herbrandPhi p K L (i - 1 : ℕ)) * c i := by
    calc ∑ k : Fin n, ((q k.succ - q k.castSucc : ℚ) : ℝ) *
            (Module.finrank ℚ_[ℓ]
              (V ⧸ fixedBySubgroup ρ (absUpperRamificationGroup p K (q k.succ : ℝ))) : ℝ)
        ≤ ∑ k : Fin n, ((q k.succ : ℝ) - (q k.castSucc : ℝ)) *
            (Module.finrank ℚ_[ℓ]
              (V ⧸ fixedBySubgroup ρL (upperRamificationGroup p K L (q k.succ : ℝ))) : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          push_cast
          exact mul_le_mul_of_nonneg_left (hdim_le _)
            (sub_nonneg.mpr (by exact_mod_cast (hqs.monotone k.castSucc_le_succ)))
      _ ≤ ∑ k : Fin n, ∑ i ∈ Finset.Ico 1 N,
            ov (q k.castSucc : ℝ) (q k.succ : ℝ) i * c i := by
          apply Finset.sum_le_sum
          intro k _
          have hk0 : (0 : ℝ) ≤ (q k.castSucc : ℝ) := by
            exact_mod_cast hq0 ▸ hqs.monotone (Fin.zero_le k.castSucc)
          have hk_lt : (q k.castSucc : ℝ) < (q k.succ : ℝ) := by
            exact_mod_cast hqs k.castSucc_lt_succ
          exact hstep_le _ _ hk0 hk_lt
      _ = ∑ i ∈ Finset.Ico 1 N,
            (∑ k : Fin n, ov (q k.castSucc : ℝ) (q k.succ : ℝ) i) * c i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.Ico 1 N,
            (herbrandPhi p K L i - herbrandPhi p K L (i - 1 : ℕ)) * c i := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hsum_ov i hi) (hc_nonneg i)
  refine hmain.trans_eq ?_
  rw [swanConductorFinite_eq_sum_of_le p K L ρL (le_max_right 1 _)]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have hii : i - 1 + 1 = i := Nat.sub_add_cancel hi1
  have hdiff := herbrandPhi_succ_sub p K L (i - 1)
  rw [hii] at hdiff
  rw [hdiff]

/-- Helper: in any finite Galois local extension `L/K` over `ℚ_[p]`, `G_1` is a `p`-group.
Consequently, if `L/K` is tamely ramified (`¬ p ∣ e(L/K)`), then `G_1 = ⊥` and `Sw(ρ) = 0`. -/
lemma lowerRamificationGroup_one_isPGroup (p : ℕ) [Fact p.Prime] (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L] :
    IsPGroup p (padicLowerRamificationGroup p K L 1) := by
  have hCompK : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hDVR_K : IsDiscreteValuationRing (normRingOfIntegers K) :=
    (localFieldData_of_padicExt p K).1
  have hDVR_L : IsDiscreteValuationRing (normRingOfIntegers L) :=
    @normRingOfIntegers_isDiscreteValuationRing K L _ _ hCompK
      (charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective) _ _ _ _ hDVR_K
  have hCharP_K : CharP (IsLocalRing.ResidueField (normRingOfIntegers K)) p :=
    (localFieldData_of_padicExt p K).2.2.2.2
  have hCharP_L : CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p :=
    @normRingOfIntegers_charP_residueField K L _ _ _ _ _ p hCharP_K
  let G := fun i => @lowerRamificationGroup K L _ _ hCompK _ _ _
    (Algebra.IsAlgebraic.of_finite K L) i
  obtain ⟨ϖL, hϖL⟩ :=
    @IsDiscreteValuationRing.exists_irreducible (normRingOfIntegers L) _ _ hDVR_L
  have hϖL_max : IsLocalRing.maximalIdeal (normRingOfIntegers L) = Ideal.span {ϖL} :=
    (@IsDiscreteValuationRing.irreducible_iff_uniformizer
      (normRingOfIntegers L) _ _ hDVR_L ϖL).mp hϖL
  have hp_mem : (p : normRingOfIntegers L) ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact @CharP.cast_eq_zero _ _ p hCharP_L
  have hstep : ∀ i : ℕ, 1 ≤ i → ∀ τ ∈ G i, τ ^ p ∈ G (i + 1) := by
    intro i hi1 τ hτ
    let φ := @galRingEquiv K L _ _ hCompK _ _ _ (Algebra.IsAlgebraic.of_finite K L) τ
    have h_ideal_step : ∀ u ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ (i + 1),
        φ u - u ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ (i + 2) := by
      intro u hu
      have hu_span : u ∈ Ideal.span {ϖL ^ (i + 1)} := by
        simpa [hϖL_max, Ideal.span_singleton_pow] using hu
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hu_span
      have hu_eq : u = (ϖL * c) * ϖL ^ i := by
        rw [hc, pow_succ]
        ring
      let a : normRingOfIntegers L := ϖL * c
      let b : normRingOfIntegers L := ϖL ^ i
      have hϖL_mem : ϖL ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
        rw [hϖL_max]
        exact Ideal.subset_span (Set.mem_singleton ϖL)
      have ha : a ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) :=
        Ideal.mul_mem_right c _ hϖL_mem
      have hb_pow : b ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ i :=
        Ideal.pow_mem_pow hϖL_mem i
      have hb : b ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
        rw [← pow_one (IsLocalRing.maximalIdeal (normRingOfIntegers L))]
        exact Ideal.pow_le_pow_right hi1 hb_pow
      have hφb : φ b ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
        rw [← pow_one (IsLocalRing.maximalIdeal (normRingOfIntegers L))]
        exact (@galRingEquiv_mem_maximalIdeal_pow_iff K L _ _ hCompK _ _ _
          (Algebra.IsAlgebraic.of_finite K L) τ 1 b).mpr (by rwa [pow_one])
      have hsplit : φ u - u = (φ a - a) * φ b + a * (φ b - b) := by
        rw [hu_eq, map_mul]
        ring
      rw [hsplit]
      refine Ideal.add_mem _ ?_ ?_
      · rw [show i + 2 = (i + 1) + 1 by omega, pow_succ]
        exact Ideal.mul_mem_mul (hτ a) hφb
      · rw [show i + 2 = 1 + (i + 1) by omega, pow_add, pow_one]
        exact Ideal.mul_mem_mul ha (hτ b)
    have hpow_n : ∀ (n : ℕ) (x : normRingOfIntegers L),
        @galRingEquiv K L _ _ hCompK _ _ _ (Algebra.IsAlgebraic.of_finite K L) (τ ^ n) x -
          (x + (n : normRingOfIntegers L) * (φ x - x)) ∈
          IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ (i + 2) := by
      intro n x
      induction n with
      | zero =>
        have h1 : @galRingEquiv K L _ _ hCompK _ _ _ (Algebra.IsAlgebraic.of_finite K L)
            (τ ^ 0) x = x := by
          ext1; rfl
        rw [h1, Nat.cast_zero, zero_mul, add_zero, sub_self]
        exact zero_mem _
      | succ n ih =>
        have hmul : @galRingEquiv K L _ _ hCompK _ _ _ (Algebra.IsAlgebraic.of_finite K L)
            (τ ^ (n + 1)) x =
            φ (@galRingEquiv K L _ _ hCompK _ _ _ (Algebra.IsAlgebraic.of_finite K L)
              (τ ^ n) x) := by
          ext1
          change (τ ^ (n + 1)) (x : L) = τ ((τ ^ n) (x : L))
          rw [pow_succ', AlgEquiv.mul_apply]
        let y := @galRingEquiv K L _ _ hCompK _ _ _ (Algebra.IsAlgebraic.of_finite K L)
          (τ ^ n) x
        let u := φ x - x
        let e := y - (x + (n : normRingOfIntegers L) * u)
        have hdecomp : φ y - (x + ((n + 1 : ℕ) : normRingOfIntegers L) * u) =
            (n : normRingOfIntegers L) * (φ u - u) + φ e := by
          have hy_eq : y = x + (n : normRingOfIntegers L) * u + e := by
            dsimp [e]; ring
          rw [hy_eq, map_add, map_add, map_mul, map_natCast, Nat.cast_succ]
          dsimp [u]
          ring
        rw [hmul, hdecomp]
        refine Ideal.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_left _ _ (h_ideal_step u (hτ x))
        · exact (@galRingEquiv_mem_maximalIdeal_pow_iff K L _ _ hCompK _ _ _
            (Algebra.IsAlgebraic.of_finite K L) τ (i + 2) e).mpr ih
    intro x
    have hsplit : @galRingEquiv K L _ _ hCompK _ _ _ (Algebra.IsAlgebraic.of_finite K L)
        (τ ^ p) x - x =
        (@galRingEquiv K L _ _ hCompK _ _ _ (Algebra.IsAlgebraic.of_finite K L)
          (τ ^ p) x - (x + (p : normRingOfIntegers L) * (φ x - x))) +
          (p : normRingOfIntegers L) * (φ x - x) := by ring
    change @galRingEquiv K L _ _ hCompK _ _ _ (Algebra.IsAlgebraic.of_finite K L)
        (τ ^ p) x - x ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ ((i + 1) + 1)
    rw [show (i + 1) + 1 = i + 2 by omega, hsplit]
    refine Ideal.add_mem _ (hpow_n p x) ?_
    rw [show i + 2 = 1 + (i + 1) by omega, pow_add, pow_one]
    exact Ideal.mul_mem_mul hp_mem (hτ x)
  intro σ
  have hpow_k : ∀ k : ℕ, (σ : L ≃ₐ[K] L) ^ (p ^ k) ∈ G (1 + k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_one, add_zero]
      exact σ.2
    | succ k ih =>
      rw [pow_succ, pow_mul, ← add_assoc]
      exact hstep (1 + k) (Nat.le_add_right 1 k) _ ih
  refine ⟨ramificationBound p K L, ?_⟩
  have hmem := hpow_k (ramificationBound p K L)
  have hbot : G (1 + ramificationBound p K L) = ⊥ :=
    lowerRamificationGroup_eq_bot_of_ge p K L (Nat.le_add_left _ 1)
  rw [hbot, Subgroup.mem_bot] at hmem
  ext1
  simpa using hmem

/-- For a tamely ramified finite Galois extension `L/K` (`¬ p ∣ e(L/K)`), the wild inertia
subgroup `G_1 = ⊥` and hence `swanConductorFinite p K L ρ = 0`. -/
lemma swanConductorFinite_eq_zero_of_tamelyRamified (p : ℕ) [Fact p.Prime]
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    [FiniteDimensional K L] [IsGalois K L] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*}
    [AddCommGroup V] [Module ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V)
    (htame : ¬ p ∣ Nat.card (padicLowerRamificationGroup p K L 0)) :
    swanConductorFinite p K L ρ = 0 := by
  have hpG := lowerRamificationGroup_one_isPGroup p K L
  have hdvd : Nat.card (padicLowerRamificationGroup p K L 1) ∣
      Nat.card (padicLowerRamificationGroup p K L 0) :=
    Subgroup.card_dvd_of_le (padicLowerRamificationGroup_antitone p K L (Nat.zero_le 1))
  have h1 : Nat.card (padicLowerRamificationGroup p K L 1) = 1 := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpG
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hk
    · exfalso
      apply htame
      have hp_dvd : p ∣ p ^ k := dvd_pow_self p hk0
      rw [← hk] at hp_dvd
      exact hp_dvd.trans hdvd
  have hbot : padicLowerRamificationGroup p K L 1 = ⊥ :=
    Subgroup.card_eq_one.mp h1
  exact swanConductorFinite_eq_zero_of_wild_eq_bot p K L ρ hbot

/-- Concrete wild conductor exponent `sw_K(H¹_ét(C_{K̄}, ℚ_ℓ))` of a smooth proper curve `C`
over a finite extension `K / ℚ_[p]`. -/
def wildConductorExponent (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (C : SmoothCurve K) (ℓ : ℕ) [Fact ℓ.Prime] : ℝ :=
  swanConductor p K (elladicH1Rep C ℓ)

end RamificationFiltration

end SimplyBranched.WildConductor
