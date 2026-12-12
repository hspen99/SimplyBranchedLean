/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterFieldExt

/-!
# Wild Inertia Ratios, Cluster Depths, and Scaling Structure

Provides:
- `wildInertia_div_sub_one_lt_one`, `inertia_residue_eq`,
- `valOfNonzero`, `norm_eq_norm_varpi_zpow`, `clusterDiam`, `clusterDepth`,
  `norm_sub_eq_clusterDiam_of_diff_child`, `norm_sub_lt_clusterDiam_of_same_child`,
- `finsetCenter`, `uberChildRatio`, `ClusterScaling`, and ultrametric `1 + 𝔪`-unit helpers.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

/-! ## Section 3: Wild Inertia Ratio Lemma, Cluster Depths, and Scaling Data -/

section ClusterGeometryData

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]

/-- For every `σ ∈ G₁(L/K)` and every nonzero `x ∈ L`, `‖σ(x)/x - 1‖ < 1` (i.e. `σ(x)/x ∈ 1 + 𝔪_L`). -/
theorem wildInertia_div_sub_one_lt_one (σ : wildInertiaSubgroup p K L) {x : L} (hx : x ≠ 0) :
    ‖σ.1 x / x - 1‖ < 1 := by
  let _ : NormedAlgebra ℚ_[p] L := NormedAlgebra.restrictScalars ℚ_[p] K L
  have _ : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K L
  have _ : IsDiscreteValuationRing (normRingOfIntegers L) := (localFieldData_of_padicExt p L).1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (normRingOfIntegers L)
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hϖ_lt : ‖(ϖ : L)‖ < 1 := by
    rw [← mem_maximalIdeal_normRingOfIntegers_iff, hϖ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton ϖ)
  have hσ_elem : ∀ a : normRingOfIntegers L,
      galRingEquiv σ.1 a - a ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ 2 := σ.2
  have hϖ_ratio : ‖σ.1 (ϖ : L) / (ϖ : L) - 1‖ < 1 := by
    have h2 : galRingEquiv σ.1 ϖ - ϖ ∈ Ideal.span {ϖ ^ 2} := by
      rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]; exact hσ_elem ϖ
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h2
    have hq_val : σ.1 (ϖ : L) - (ϖ : L) = (ϖ : L) ^ 2 * (q : L) := by
      have h1 := congrArg (normRingOfIntegers L).subtype hq
      rw [map_sub, map_mul, map_pow] at h1
      exact h1
    have hdiv : σ.1 (ϖ : L) / (ϖ : L) - 1 = (ϖ : L) * (q : L) := by
      rw [show σ.1 (ϖ : L) / (ϖ : L) - 1 = (σ.1 (ϖ : L) - (ϖ : L)) / (ϖ : L) by
        field_simp [hϖ_ne], hq_val, sq, mul_assoc, mul_div_cancel_left₀ _ hϖ_ne]
    rw [hdiv, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (mem_normRingOfIntegers_iff.mp q.2)) hϖ_lt
  have hunit_ratio : ∀ u : (normRingOfIntegers L)ˣ, ‖σ.1 (u.1 : L) / (u.1 : L) - 1‖ < 1 := fun u => by
    have h2 : galRingEquiv σ.1 u.1 - u.1 ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) :=
      Ideal.pow_le_self (by norm_num) (hσ_elem u.1)
    have hlt : ‖σ.1 (u.1 : L) - (u.1 : L)‖ < 1 :=
      mem_maximalIdeal_normRingOfIntegers_iff.mp h2
    have hu_norm : ‖(u.1 : L)‖ = 1 := norm_unit_normRingOfIntegers u
    have hu_ne : (u.1 : L) ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
    rw [show σ.1 (u.1 : L) / (u.1 : L) - 1 = (σ.1 (u.1 : L) - (u.1 : L)) / (u.1 : L) by
      field_simp [hu_ne], norm_div, hu_norm, div_one]
    exact hlt
  have hmul_one : ∀ a b : L, ‖a - 1‖ < 1 → ‖b - 1‖ < 1 → ‖a * b - 1‖ < 1 := fun a b ha hb => by
    have ha_norm : ‖a‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one ha
    rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rw [norm_mul, ha_norm, one_mul]; exact hb) ha)
  have hinv_one : ∀ a : L, ‖a - 1‖ < 1 → ‖a⁻¹ - 1‖ < 1 := fun a ha => by
    have ha_norm : ‖a‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one ha
    have ha_ne : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha_norm; exact zero_ne_one ha_norm
    rw [show a⁻¹ - 1 = -(a - 1) / a by field_simp [ha_ne]; ring, norm_div, norm_neg, ha_norm, div_one]
    exact ha
  have hzpow_one : ∀ a : L, ‖a - 1‖ < 1 → ∀ n : ℤ, ‖a ^ n - 1‖ < 1 := fun a ha n => by
    have hnat : ∀ k : ℕ, ‖a ^ k - 1‖ < 1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; exact hmul_one _ _ ih ha
    cases n with
    | ofNat k => simpa using hnat k
    | negSucc k => rw [zpow_negSucc]; exact hinv_one _ (hnat (k + 1))
  have hfac_nat : ∀ y : normRingOfIntegers L, y ≠ 0 →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℕ), (y : L) = (u.1 : L) * (ϖ : L) ^ n := fun y hy => by
    obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq (R := normRingOfIntegers L)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
    have hspan : Ideal.span {ϖ ^ n} = Ideal.span {y} := by
      rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq, hn]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
    exact ⟨u, n, by simpa [mul_comm] using congrArg (Subtype.val : normRingOfIntegers L → L) hu.symm⟩
  have hfac : ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), x = (u.1 : L) * (ϖ : L) ^ n := by
    by_cases hle : ‖x‖ ≤ 1
    · obtain ⟨u, n, hn⟩ := hfac_nat ⟨x, mem_normRingOfIntegers_iff.mpr hle⟩
        (fun h0 => hx (congrArg Subtype.val h0))
      exact ⟨u, (n : ℤ), by simpa using hn⟩
    · have hinv_le : ‖x⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hle))
      obtain ⟨u, n, hn⟩ := hfac_nat ⟨x⁻¹, mem_normRingOfIntegers_iff.mpr hinv_le⟩
        (fun h0 => inv_ne_zero hx (congrArg Subtype.val h0))
      refine ⟨u⁻¹, -(n : ℤ), ?_⟩
      have hu_mul : ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) * (u.1 : L) = 1 :=
        congrArg (Subtype.val : normRingOfIntegers L → L) u.inv_mul
      have hu_inv : ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) = (u.1 : L)⁻¹ := by
        calc ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L)
            = ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) * (u.1 : L) * (u.1 : L)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul_eq_one hu_mul), mul_one]
          _ = (u.1 : L)⁻¹ := by rw [hu_mul, one_mul]
      have h2 := congrArg Inv.inv (show x⁻¹ = (u.1 : L) * (ϖ : L) ^ n from hn)
      rw [inv_inv, mul_inv, ← hu_inv] at h2
      rw [zpow_neg, zpow_natCast]
      exact h2
  obtain ⟨u, n, rfl⟩ := hfac
  rw [map_mul, map_zpow₀, mul_div_mul_comm, ← div_zpow]
  exact hmul_one _ _ (hunit_ratio u) (hzpow_one _ hϖ_ratio n)

/-- For `σ ∈ G₀(L/K)`, `galRingEquiv σ` acts trivially on the residue field `k_L`. -/
lemma inertia_residue_eq (σ : inertiaSubgroup p K L) (a : normRingOfIntegers L) :
    IsLocalRing.residue (normRingOfIntegers L) (galRingEquiv σ.1 a) =
      IsLocalRing.residue (normRingOfIntegers L) a :=
  (mem_lowerRamificationGroup_zero_iff σ.1).mp σ.2 a

/-- Valuation exponent `valOfNonzero ϖ x : ℤ` of a nonzero `x ∈ L` with respect to uniformizer `ϖ`. -/
def valOfNonzero [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (_hϖ : Irreducible ϖ) (x : L) (hx : x ≠ 0) : ℤ :=
  if hle : ‖x‖ ≤ 1 then
    (idealValDVR (normRingOfIntegers L) (Ideal.span {(⟨x, mem_normRingOfIntegers_iff.mpr hle⟩ : normRingOfIntegers L)})
      (Ideal.span_singleton_eq_bot.not.mpr fun h0 => hx (congrArg Subtype.val h0)) : ℤ)
  else
    -(idealValDVR (normRingOfIntegers L) (Ideal.span {(⟨x⁻¹, mem_normRingOfIntegers_iff.mpr
        (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hle)))⟩ : normRingOfIntegers L)})
      (Ideal.span_singleton_eq_bot.not.mpr fun h0 => inv_ne_zero hx (congrArg Subtype.val h0)) : ℤ)

omit [FiniteDimensional K L] in
lemma norm_eq_norm_varpi_zpow [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) {x : L} (hx : x ≠ 0) :
    ‖x‖ = ‖(ϖ : L)‖ ^ (valOfNonzero ϖ hϖ x hx) := by
  have hnat : ∀ y : normRingOfIntegers L, ∀ hy : y ≠ 0,
      ‖(y : L)‖ = ‖(ϖ : L)‖ ^ (idealValDVR (normRingOfIntegers L) (Ideal.span {y})
        (Ideal.span_singleton_eq_bot.not.mpr hy)) := fun y hy => by
    let m := idealValDVR (normRingOfIntegers L) (Ideal.span {y}) (Ideal.span_singleton_eq_bot.not.mpr hy)
    have hspan : Ideal.span {ϖ ^ m} = Ideal.span {y} := by
      rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq,
        maximalIdeal_pow_idealValDVR (Ideal.span {y}) (Ideal.span_singleton_eq_bot.not.mpr hy)]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
    have hy_eq : (y : L) = (ϖ : L) ^ m * (u.1 : L) :=
      congrArg (Subtype.val : normRingOfIntegers L → L) hu.symm
    rw [hy_eq, norm_mul, norm_pow, norm_unit_normRingOfIntegers u, mul_one]
  dsimp only [valOfNonzero]
  by_cases hle : ‖x‖ ≤ 1
  · rw [dite_eq_left hle, zpow_natCast]
    exact hnat ⟨x, mem_normRingOfIntegers_iff.mpr hle⟩ (fun h0 => hx (congrArg Subtype.val h0))
  · rw [dite_eq_right hle, zpow_neg, zpow_natCast]
    have hinv_le : ‖x⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hle))
    have h1 : ‖x⁻¹‖ = ‖(ϖ : L)‖ ^ idealValDVR (normRingOfIntegers L)
        (Ideal.span {(⟨x⁻¹, mem_normRingOfIntegers_iff.mpr hinv_le⟩ : normRingOfIntegers L)})
        (Ideal.span_singleton_eq_bot.not.mpr fun h0 => inv_ne_zero hx (congrArg Subtype.val h0)) :=
      hnat ⟨x⁻¹, mem_normRingOfIntegers_iff.mpr hinv_le⟩
        (fun h0 => inv_ne_zero hx (congrArg Subtype.val h0))
    apply inv_injective
    rw [← norm_inv, inv_inv]
    exact h1

omit [FiniteDimensional K L] in
lemma norm_varpi_lt_one [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) : ‖(ϖ : L)‖ < 1 := by
  rw [← mem_maximalIdeal_normRingOfIntegers_iff, hϖ.maximalIdeal_eq]
  exact Ideal.subset_span (Set.mem_singleton ϖ)

omit [FiniteDimensional K L] in
lemma norm_varpi_pos [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) : 0 < ‖(ϖ : L)‖ :=
  norm_pos_iff.mpr (fun h0 => hϖ.ne_zero (Subtype.ext h0))

omit [FiniteDimensional K L] in
lemma zpow_norm_varpi_inj [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) {a b : ℤ}
    (h : ‖(ϖ : L)‖ ^ a = ‖(ϖ : L)‖ ^ b) : a = b := by
  have hpos := norm_varpi_pos ϖ hϖ
  have hlt := norm_varpi_lt_one ϖ hϖ
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd h (ne_of_gt (zpow_lt_zpow_right_of_lt_one₀ hpos hlt hab))
  · rfl
  · exact absurd h (ne_of_lt (zpow_lt_zpow_right_of_lt_one₀ hpos hlt hba))

/-- The **cluster diameter** `clusterDiam s = max_{r₁, r₂ ∈ s} ‖r₁ - r₂‖ > 0` for a proper cluster `s`. -/
def clusterDiam (f : K[X]) (s : ProperCluster L f) : ℝ :=
  ((s.1 ×ˢ s.1).image (fun ab => ‖ab.1 - ab.2‖)).max' <| by
    obtain ⟨r, hr⟩ := s.2.1.2.1
    exact ⟨‖r - r‖, Finset.mem_image.mpr ⟨(r, r), Finset.mem_product.mpr ⟨hr, hr⟩, rfl⟩⟩

omit [FiniteDimensional K L] in
lemma clusterDiam_pos (f : K[X]) (s : ProperCluster L f) : 0 < clusterDiam f s := by
  obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) s.2.2)
  dsimp only [clusterDiam]
  exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (Finset.le_max' ((s.1 ×ˢ s.1).image (fun ab : L × L => ‖ab.1 - ab.2‖)) ‖r₁ - r₂‖
      (Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_product.mpr ⟨hr₁, hr₂⟩, rfl⟩))

omit [FiniteDimensional K L] in
lemma exists_pair_norm_eq_clusterDiam (f : K[X]) (s : ProperCluster L f) :
    ∃ r₁ ∈ s.1, ∃ r₂ ∈ s.1, r₁ ≠ r₂ ∧ ‖r₁ - r₂‖ = clusterDiam f s := by
  have hne : ((s.1 ×ˢ s.1).image (fun ab : L × L => ‖ab.1 - ab.2‖)).Nonempty := by
    obtain ⟨r, hr⟩ := s.2.1.2.1
    exact ⟨‖r - r‖, Finset.mem_image.mpr ⟨(r, r), Finset.mem_product.mpr ⟨hr, hr⟩, rfl⟩⟩
  have hmem : clusterDiam f s ∈ (s.1 ×ˢ s.1).image (fun ab : L × L => ‖ab.1 - ab.2‖) :=
    Finset.max'_mem ((s.1 ×ˢ s.1).image (fun ab : L × L => ‖ab.1 - ab.2‖)) hne
  obtain ⟨⟨r₁, r₂⟩, hprod, hEq⟩ := Finset.mem_image.mp hmem
  obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
  refine ⟨r₁, hr₁, r₂, hr₂, ?_, hEq⟩
  intro heq; subst heq; rw [sub_self, norm_zero] at hEq
  exact ne_of_gt (clusterDiam_pos f s) hEq.symm

omit [FiniteDimensional K L] in
lemma norm_sub_le_clusterDiam (f : K[X]) (s : ProperCluster L f) {r₁ r₂ : L}
    (hr₁ : r₁ ∈ s.1) (hr₂ : r₂ ∈ s.1) : ‖r₁ - r₂‖ ≤ clusterDiam f s := by
  dsimp only [clusterDiam]
  exact Finset.le_max' ((s.1 ×ˢ s.1).image (fun ab : L × L => ‖ab.1 - ab.2‖)) ‖r₁ - r₂‖
    (Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_product.mpr ⟨hr₁, hr₂⟩, rfl⟩)

omit [FiniteDimensional K L] in
lemma clusterDiam_lt_norm_sub_ext (f : K[X]) (s : ProperCluster L f) {r₁ r₃ : L}
    (hr₁ : r₁ ∈ s.1) (hr₃ : r₃ ∈ polyRootSetIn L f) (hnot : r₃ ∉ s.1) :
    clusterDiam f s < ‖r₁ - r₃‖ := by
  obtain ⟨a, ha, b, hb, _, hab⟩ := exists_pair_norm_eq_clusterDiam f s
  rw [← hab]
  have h1 : ‖a - b‖ < ‖a - r₃‖ := s.2.1.2.2 a ha b hb r₃ hr₃ hnot
  have h2 : ‖a - r₁‖ < ‖a - r₃‖ := s.2.1.2.2 a ha r₁ hr₁ r₃ hr₃ hnot
  have heq : ‖r₁ - r₃‖ = ‖a - r₃‖ := by
    rw [show r₁ - r₃ = (a - r₃) - (a - r₁) by ring, sub_eq_add_neg]
    have hne : ‖a - r₃‖ ≠ ‖-(a - r₁)‖ := by rw [norm_neg]; exact ne_of_gt h2
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, max_eq_left h2.le]
  rwa [heq]

lemma clusterDiam_galois (f : K[X]) (σ : L ≃ₐ[K] L) (s : ProperCluster L f) :
    clusterDiam f (properClusterAction σ s) = clusterDiam f s := by
  dsimp only [clusterDiam, properClusterAction]
  congr 1; ext d
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, (galois_isometry L σ a b).symm⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨σ a, σ b, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, galois_isometry L σ a b⟩

omit [FiniteDimensional K L] in
/-- **Ultrametric child distance theorem**: two roots in *distinct* child clusters of `s` have
distance equal to `clusterDiam f s`, while two roots in the *same* child cluster have distance
strictly less than `clusterDiam f s`. -/
theorem norm_sub_eq_clusterDiam_of_diff_child (f : K[X]) (s : ProperCluster L f)
    {t₁ t₂ : Finset L} (ht₁ : IsChildCluster (polyRootSetIn L f) s.1 t₁)
    (ht₂ : IsChildCluster (polyRootSetIn L f) s.1 t₂) (hne : t₁ ≠ t₂)
    {r₁ r₂ : L} (hr₁ : r₁ ∈ t₁) (hr₂ : r₂ ∈ t₂) :
    ‖r₁ - r₂‖ = clusterDiam f s := by
  have hr₁s : r₁ ∈ s.1 := (Finset.ssubset_iff_subset_ne.mp ht₁.2.2.1).1 hr₁
  have hr₂s : r₂ ∈ s.1 := (Finset.ssubset_iff_subset_ne.mp ht₂.2.2.1).1 hr₂
  refine le_antisymm (norm_sub_le_clusterDiam f s hr₁s hr₂s) ?_
  by_contra hlt; push Not at hlt
  let u : Finset L := (polyRootSetIn L f).filter (fun r => ‖r - r₁‖ ≤ ‖r₁ - r₂‖)
  have hu_cl : IsCluster (polyRootSetIn L f) u := by
    refine ⟨Finset.filter_subset _ _, ⟨r₁, Finset.mem_filter.mpr ⟨s.2.1.1 hr₁s, by simp⟩⟩, ?_⟩
    intro a ha b hb c hc hnot
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hc' : ‖r₁ - r₂‖ < ‖c - r₁‖ := lt_of_not_ge fun hle => hnot (Finset.mem_filter.mpr ⟨hc, hle⟩)
    have hab : ‖a - b‖ ≤ ‖r₁ - r₂‖ := by
      rw [show a - b = (a - r₁) - (b - r₁) by ring, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' (by rwa [norm_neg]))
    have hac : ‖a - c‖ = ‖c - r₁‖ := by
      rw [show a - c = (a - r₁) - (c - r₁) by ring, sub_eq_add_neg]
      have hne' : ‖a - r₁‖ ≠ ‖-(c - r₁)‖ := by rw [norm_neg]; exact ne_of_lt (lt_of_le_of_lt ha' hc')
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne', norm_neg,
        max_eq_right (le_of_lt (lt_of_le_of_lt ha' hc'))]
    rw [hac]; exact lt_of_le_of_lt hab hc'
  have hr₂_not_t₁ : r₂ ∉ t₁ := by
    have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s.1
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht₁.2.1.1, ht₁⟩))
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht₂.2.1.1, ht₂⟩)) hne
    exact Finset.disjoint_right.mp hdisj hr₂
  have ht₁_sub : t₁ ⊆ u := fun r hr => Finset.mem_filter.mpr ⟨ht₁.2.1.1 hr,
    le_of_lt (by rw [norm_sub_rev]; exact ht₁.2.1.2.2 r₁ hr₁ r hr r₂ (s.2.1.1 hr₂s) hr₂_not_t₁)⟩
  have hu_sub_s : u ⊆ s.1 := fun r hr => by
    by_contra hnot
    have h1 := (Finset.mem_filter.mp hr).2
    have h2 := clusterDiam_lt_norm_sub_ext f s hr₁s (Finset.mem_filter.mp hr).1 hnot
    rw [norm_sub_rev] at h1; linarith
  have hu_ssub_s : u ⊂ s.1 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hu_sub_s, fun heq => ?_⟩
    obtain ⟨a, ha, b, hb, _, hab⟩ := exists_pair_norm_eq_clusterDiam f s
    rw [← heq] at ha hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have : ‖a - b‖ ≤ ‖r₁ - r₂‖ := by
      rw [show a - b = (a - r₁) - (b - r₁) by ring, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' (by rwa [norm_neg]))
    linarith
  have hu_eq : u = t₁ := ht₁.2.2.2 u hu_cl ht₁_sub hu_ssub_s
  have hr₂_u : r₂ ∈ u := Finset.mem_filter.mpr ⟨s.2.1.1 hr₂s, by rw [norm_sub_rev]⟩
  rw [hu_eq] at hr₂_u; exact hr₂_not_t₁ hr₂_u

omit [FiniteDimensional K L] in
theorem norm_sub_lt_clusterDiam_of_same_child (f : K[X]) (s : ProperCluster L f)
    {t : Finset L} (ht : IsChildCluster (polyRootSetIn L f) s.1 t)
    {r₁ r₂ : L} (hr₁ : r₁ ∈ t) (hr₂ : r₂ ∈ t) :
    ‖r₁ - r₂‖ < clusterDiam f s := by
  obtain ⟨r₃, hr₃s, hr₃t⟩ := Finset.exists_of_ssubset ht.2.2.1
  exact lt_of_lt_of_le (ht.2.1.2.2 r₁ hr₁ r₂ hr₂ r₃ (s.2.1.1 hr₃s) hr₃t)
    (norm_sub_le_clusterDiam f s ((Finset.ssubset_iff_subset_ne.mp ht.2.2.1).1 hr₁) hr₃s)

/-- **Cluster depth** `clusterDepth ϖ s : ℤ` defined so `‖(ϖ : L)‖ ^ (clusterDepth ϖ s) = clusterDiam f s`. -/
def clusterDepth [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X]) (s : ProperCluster L f) : ℤ :=
  let pair := exists_pair_norm_eq_clusterDiam f s
  valOfNonzero ϖ hϖ (pair.choose - pair.choose_spec.2.choose)
    (sub_ne_zero.mpr pair.choose_spec.2.choose_spec.2.1)

omit [FiniteDimensional K L] in
lemma norm_varpi_zpow_clusterDepth [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X]) (s : ProperCluster L f) :
    ‖(ϖ : L)‖ ^ (clusterDepth ϖ hϖ f s) = clusterDiam f s := by
  let pair := exists_pair_norm_eq_clusterDiam f s
  change ‖(ϖ : L)‖ ^ valOfNonzero ϖ hϖ (pair.choose - pair.choose_spec.2.choose)
      (sub_ne_zero.mpr pair.choose_spec.2.choose_spec.2.1) = clusterDiam f s
  rw [← norm_eq_norm_varpi_zpow ϖ hϖ (sub_ne_zero.mpr pair.choose_spec.2.choose_spec.2.1)]
  exact pair.choose_spec.2.choose_spec.2.2

lemma clusterDepth_galois [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])
    (σ : L ≃ₐ[K] L) (s : ProperCluster L f) :
    clusterDepth ϖ hϖ f (properClusterAction σ s) = clusterDepth ϖ hϖ f s :=
  zpow_norm_varpi_inj ϖ hϖ (by
    rw [norm_varpi_zpow_clusterDepth, norm_varpi_zpow_clusterDepth, clusterDiam_galois])

omit [FiniteDimensional K L] in
lemma clusterDepth_lt_of_ssubset [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])
    {s t : ProperCluster L f} (hst : t.1 ⊂ s.1) :
    clusterDepth ϖ hϖ f s < clusterDepth ϖ hϖ f t := by
  have hdiam_lt : clusterDiam f t < clusterDiam f s := by
    obtain ⟨r₁, hr₁, r₂, hr₂, _, h12⟩ := exists_pair_norm_eq_clusterDiam f t
    obtain ⟨r₃, hr₃s, hr₃t⟩ := Finset.exists_of_ssubset hst
    rw [← h12]
    exact lt_of_lt_of_le (t.2.1.2.2 r₁ hr₁ r₂ hr₂ r₃ (s.2.1.1 hr₃s) hr₃t)
      (norm_sub_le_clusterDiam f s ((Finset.ssubset_iff_subset_ne.mp hst).1 hr₁) hr₃s)
  rw [← norm_varpi_zpow_clusterDepth ϖ hϖ f t, ← norm_varpi_zpow_clusterDepth ϖ hϖ f s] at hdiam_lt
  by_contra hge; push Not at hge
  exact not_le_of_gt hdiam_lt
    (zpow_le_zpow_right_of_le_one₀ (norm_varpi_pos ϖ hϖ) (norm_varpi_lt_one ϖ hϖ).le hge)

omit [FiniteDimensional K L] in
lemma clusterDepth_even [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (s : ProperCluster L f) :
    Even (clusterDepth ϖ hϖ f s) := by
  obtain ⟨r₁, hr₁, r₂, hr₂, hne, h12⟩ := exists_pair_norm_eq_clusterDiam f s
  obtain ⟨u, n, hun⟩ := heven r₁ (s.2.1.1 hr₁) r₂ (s.2.1.1 hr₂) hne
  have heq : ‖(ϖ : L)‖ ^ clusterDepth ϖ hϖ f s = ‖(ϖ : L)‖ ^ (2 * n) := by
    rw [norm_varpi_zpow_clusterDepth, ← h12, hun, norm_mul, norm_unit_normRingOfIntegers u,
      one_mul, norm_zpow]
  have hd := zpow_norm_varpi_inj ϖ hϖ heq
  exact ⟨n, by omega⟩

/-- Clean chosen representative of a nonempty finset of roots. -/
def finsetCenter {α : Type*} [Nonempty α] (s : Finset α) : α :=
  if h : s.Nonempty then h.choose else Classical.arbitrary α

lemma finsetCenter_mem {α : Type*} [Nonempty α] {s : Finset α} (h : s.Nonempty) :
    finsetCenter s ∈ s := by
  dsimp only [finsetCenter]; rw [dite_eq_left h]; exact h.choose_spec

/-- Explicit ratio `Q(s, t)` comparing `β_s` and `β_t` across an über-even parent `s` and child `t`. -/
def uberChildRatio [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])
    (βs βt : L) (s t : ProperCluster L f) : L :=
  let ds := clusterDepth ϖ hϖ f s
  let dt := clusterDepth ϖ hϖ f t
  (βs * ∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1,
      ((finsetCenter t.1 - finsetCenter w) / (ϖ : L) ^ ds) ^ (w.card / 2)) /
    (βt * (ϖ : L) ^ (-((dt - ds) / 2) * (t.1.card : ℤ)))

/-- Clean scaling data `ClusterScaling` for all proper clusters of `f` over `L`. -/
structure ClusterScaling [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X]) where
  β : ProperCluster L f → L
  β_ne : ∀ s, β s ≠ 0
  β_sq : ∀ s, β s ^ 2 = algebraMap K L c *
    (∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter s.1 - r)) *
    (ϖ : L) ^ (clusterDepth ϖ hϖ f s * (s.1.card : ℤ))
  β_wild : ∀ (σ : wildInertiaSubgroup p K L) (s : ProperCluster L f),
    ‖β s / σ⁻¹.1 (β (properClusterAction σ.1 s)) - 1‖ < 1
  β_uber : ∀ (t : ProperCluster L f) (htne : t.1 ≠ polyRootSetIn L f),
    let s : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1,
      (isChildCluster_clusterParent t.2.1 htne).1, clusterParent_card_ge_two t.2.1 htne⟩
    IsUberEven (polyRootSetIn L f) s.1 →
    ‖uberChildRatio ϖ hϖ f (β s) (β t) s t - 1‖ < 1

lemma norm_mul_one_add_lt_one {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    {a b : E} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  have ha1 : ‖a‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one ha
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (by rw [norm_mul, ha1, one_mul]; exact hb) ha)

lemma norm_inv_one_add_lt_one {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    {a : E} (ha : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have ha1 : ‖a‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one ha
  have hne : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha1; exact zero_ne_one ha1
  rw [show a⁻¹ - 1 = -(a - 1) / a by field_simp [hne]; ring, norm_div, norm_neg, ha1, div_one]
  exact ha

lemma norm_div_one_add_lt_one {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    {a b : E} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a / b - 1‖ < 1 := by
  rw [div_eq_mul_inv]; exact norm_mul_one_add_lt_one ha (norm_inv_one_add_lt_one hb)

lemma norm_prod_one_add_lt_one {ι E : Type*} [NontriviallyNormedField E]
    [IsUltrametricDist E] (S : Finset ι) (g : ι → E) (hg : ∀ i ∈ S, ‖g i - 1‖ < 1) :
    ‖(∏ i ∈ S, g i) - 1‖ < 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact norm_mul_one_add_lt_one (hg a (Finset.mem_insert_self a S))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma norm_pow_one_add_lt_one {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    {a : E} (ha : ‖a - 1‖ < 1) (n : ℕ) : ‖a ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact norm_mul_one_add_lt_one ih ha

lemma norm_zpow_one_add_lt_one {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    {a : E} (ha : ‖a - 1‖ < 1) (n : ℤ) : ‖a ^ n - 1‖ < 1 := by
  cases n with
  | ofNat k => simpa using norm_pow_one_add_lt_one ha k
  | negSucc k => rw [zpow_negSucc]; exact norm_inv_one_add_lt_one (norm_pow_one_add_lt_one ha (k + 1))

lemma norm_sub_one_or_add_one_of_sq_lt_one {E : Type*} [NontriviallyNormedField E]
    [IsUltrametricDist E] (_h2 : ‖(2 : E)‖ = 1) {a : E} (hsq : ‖a ^ 2 - 1‖ < 1) :
    ‖a - 1‖ < 1 ∨ ‖a + 1‖ < 1 := by
  have hprod : ‖a - 1‖ * ‖a + 1‖ < 1 := by
    rw [← norm_mul, show (a - 1) * (a + 1) = a ^ 2 - 1 by ring]; exact hsq
  by_contra h; push Not at h
  have : 1 ≤ ‖a - 1‖ * ‖a + 1‖ := one_le_mul_of_one_le_of_one_le h.1 h.2
  linarith

lemma not_both_sub_one_add_one {E : Type*} [NontriviallyNormedField E]
    [IsUltrametricDist E] (h2 : ‖(2 : E)‖ = 1) {a : E} (h1 : ‖a - 1‖ < 1) (h2' : ‖a + 1‖ < 1) :
    False := by
  have hle : ‖(2 : E)‖ ≤ max ‖a + 1‖ ‖-(a - 1)‖ := by
    rw [show (2 : E) = (a + 1) + -(a - 1) by ring]
    exact IsUltrametricDist.norm_add_le_max _ _
  rw [h2, norm_neg] at hle
  exact not_lt_of_ge hle (max_lt h2' h1)

omit [FiniteDimensional K L] in
lemma cluster_ext_diff_ratio_lt_one (f : K[X]) (s : ProperCluster L f)
    {a b r : L} (ha : a ∈ s.1) (hb : b ∈ s.1) (hr : r ∈ polyRootSetIn L f) (hnot : r ∉ s.1) :
    ‖(a - r) / (b - r) - 1‖ < 1 := by
  have hbr_ne : b - r ≠ 0 := sub_ne_zero.mpr (fun heq => hnot (heq ▸ hb))
  rw [show (a - r) / (b - r) - 1 = (a - b) / (b - r) by field_simp [hbr_ne]; ring, norm_div]
  have h1 : ‖a - b‖ ≤ clusterDiam f s := norm_sub_le_clusterDiam f s ha hb
  have h2 : clusterDiam f s < ‖b - r‖ := clusterDiam_lt_norm_sub_ext f s hb hr hnot
  exact (div_lt_one (lt_of_lt_of_le (clusterDiam_pos f s) h2.le)).mpr (lt_of_le_of_lt h1 h2)

omit [FiniteDimensional K L] in
lemma cluster_child_diff_ratio_lt_one (f : K[X]) (s : ProperCluster L f)
    {t₁ t₂ : Finset L} (ht₁ : IsChildCluster (polyRootSetIn L f) s.1 t₁)
    (ht₂ : IsChildCluster (polyRootSetIn L f) s.1 t₂) (hne : t₁ ≠ t₂)
    {a₁ b₁ a₂ b₂ : L} (ha₁ : a₁ ∈ t₁) (hb₁ : b₁ ∈ t₁) (ha₂ : a₂ ∈ t₂) (hb₂ : b₂ ∈ t₂) :
    ‖(a₁ - a₂) / (b₁ - b₂) - 1‖ < 1 := by
  have hdenom : ‖b₁ - b₂‖ = clusterDiam f s :=
    norm_sub_eq_clusterDiam_of_diff_child f s ht₁ ht₂ hne hb₁ hb₂
  have hne_d : b₁ - b₂ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hdenom; exact ne_of_gt (clusterDiam_pos f s) hdenom.symm
  rw [show (a₁ - a₂) / (b₁ - b₂) - 1 = ((a₁ - b₁) + -(a₂ - b₂)) / (b₁ - b₂) by
    field_simp [hne_d]; ring, norm_div, hdenom]
  have h1 := norm_sub_lt_clusterDiam_of_same_child f s ht₁ ha₁ hb₁
  have h2 := norm_sub_lt_clusterDiam_of_same_child f s ht₂ ha₂ hb₂
  have hnum : ‖(a₁ - b₁) + -(a₂ - b₂)‖ < clusterDiam f s :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (by rwa [norm_neg]))
  exact (div_lt_one (clusterDiam_pos f s)).mpr hnum


end ClusterGeometryData

end SimplyBranched.Conductors.DDMM
