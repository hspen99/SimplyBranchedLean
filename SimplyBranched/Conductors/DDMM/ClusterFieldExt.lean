/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterCombinatorics
public import SimplyBranched.Conductors.DDMM.SemistableModelDef
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.IntegralDomain

/-!
# Ultrametric Hensel Lemma and Extended All-Squares Galois Field

1. Ultrametric Newton square-root Hensel lemma (`exists_sq_eq_of_norm_sq_sub_lt_one`,
   `exists_unit_sq_of_residue_isSquare`, `exists_sq_one_add_maxIdeal`) for `p > 2`.
2. Extended Galois field `exists_even_depth_all_squares_galois_ext` in which `f` splits, `c` is a
   square, `e(L/L₀)` is even and coprime to `p`, and every nonzero `x ∈ L₀` is a square in `L`
   with even valuation.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

/-! ## Section 1: Ultrametric Newton Square-Root Hensel Lemma -/

section UltrametricHensel

lemma norm_two_eq_one_of_residue_charP {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p] :
    ‖(2 : L)‖ = 1 := by
  have h2val : ((2 : normRingOfIntegers L) : L) = (2 : L) :=
    map_ofNat (normRingOfIntegers L).subtype 2
  have hle : ‖(2 : L)‖ ≤ 1 := by
    rw [← h2val]
    exact mem_normRingOfIntegers_iff.mp (2 : normRingOfIntegers L).2
  have hnotlt : ¬ ‖(2 : L)‖ < 1 := by
    intro hlt
    have hmem : (2 : normRingOfIntegers L) ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) :=
      mem_maximalIdeal_normRingOfIntegers_iff.mpr (by rw [h2val]; exact hlt)
    have h0 : IsLocalRing.residue (normRingOfIntegers L) (2 : normRingOfIntegers L) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    have h20 : (2 : IsLocalRing.ResidueField (normRingOfIntegers L)) = 0 := by
      simpa [map_ofNat] using h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff
      (IsLocalRing.ResidueField (normRingOfIntegers L)) p 2).mp (by simpa using h20)
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) hp hdvd
  exact le_antisymm hle (not_lt.mp hnotlt)

lemma norm_unit_normRingOfIntegers {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    (u : (normRingOfIntegers L)ˣ) : ‖(u.1 : L)‖ = 1 := by
  have h1 : ‖(u.1 : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp u.1.2
  have h2 : ‖((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L)‖ ≤ 1 :=
    mem_normRingOfIntegers_iff.mp (u⁻¹ : (normRingOfIntegers L)ˣ).1.2
  have hmul : ‖(u.1 : L)‖ * ‖((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L)‖ = 1 := by
    rw [← norm_mul, show (u.1 : L) * ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) = 1 from
      congrArg (Subtype.val : normRingOfIntegers L → L) u.mul_inv, norm_one]
  nlinarith [norm_nonneg (u.1 : L), norm_nonneg ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L)]

lemma norm_eq_one_of_norm_sub_lt_one {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    {a b : L} (hb : ‖b‖ = 1) (hsub : ‖a - b‖ < 1) : ‖a‖ = 1 := by
  have hne : ‖b‖ ≠ ‖a - b‖ := by rw [hb]; exact ne_of_gt hsub
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [show b + (a - b) = a by ring, hb, max_eq_left hsub.le] at h
  exact h

/-- **Ultrametric Newton square-root Hensel lemma**: if `‖2‖ = 1`, `‖u‖ = 1`, and
`‖y₀ ^ 2 - u‖ < 1`, then there exists `z : L` with `z ^ 2 = u`, `‖z‖ = 1`, and
`‖z - y₀‖ ≤ ‖y₀ ^ 2 - u‖ < 1`. -/
theorem exists_sq_eq_of_norm_sq_sub_lt_one {L : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] [CompleteSpace L] (h2 : ‖(2 : L)‖ = 1)
    {u y₀ : L} (hu : ‖u‖ = 1) (hinit : ‖y₀ ^ 2 - u‖ < 1) :
    ∃ z : L, z ^ 2 = u ∧ ‖z‖ = 1 ∧ ‖z - y₀‖ < 1 := by
  have h2ne : (2 : L) ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; exact zero_ne_one h2
  have hy₀_sq : ‖y₀ ^ 2‖ = 1 := norm_eq_one_of_norm_sub_lt_one hu hinit
  have hy₀ : ‖y₀‖ = 1 := by
    rw [norm_pow] at hy₀_sq
    nlinarith [norm_nonneg y₀]
  set r : ℝ := ‖y₀ ^ 2 - u‖
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hr_lt : r < 1 := hinit
  let step : L → L := fun y => (y + u * y⁻¹) / 2
  let seq : ℕ → L := fun n => Nat.rec y₀ (fun _ y => step y) n
  have hstep_sub : ∀ y : L, y ≠ 0 → step y - y = -(y ^ 2 - u) / (2 * y) := fun y hy => by
    dsimp only [step]
    field_simp [h2ne, hy]
    ring
  have hstep_sq : ∀ y : L, y ≠ 0 → step y ^ 2 - u = (y ^ 2 - u) ^ 2 / (4 * y ^ 2) := fun y hy => by
    dsimp only [step]
    have h4 : (4 : L) ≠ 0 := by
      have : (4 : L) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2ne h2ne
    field_simp [h2ne, hy, h4]
    ring
  have hinv : ∀ n : ℕ, ‖seq n‖ = 1 ∧ ‖seq n ^ 2 - u‖ ≤ r ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hy₀, by simp [seq, r]⟩
    | succ n ih =>
      have hyn_ne : seq n ≠ 0 := by intro h0; rw [h0, norm_zero] at ih; exact zero_ne_one ih.1
      have hrn_lt : r ^ (n + 1) < 1 := pow_lt_one₀ hr_nonneg hr_lt (Nat.succ_ne_zero n)
      have hdiff : ‖seq (n + 1) - seq n‖ ≤ r ^ (n + 1) := by
        change ‖step (seq n) - seq n‖ ≤ r ^ (n + 1)
        rw [hstep_sub (seq n) hyn_ne, norm_div, norm_neg, norm_mul, h2, ih.1, mul_one, div_one]
        exact ih.2
      have hnorm_succ : ‖seq (n + 1)‖ = 1 :=
        norm_eq_one_of_norm_sub_lt_one ih.1 (lt_of_le_of_lt hdiff hrn_lt)
      have hsq_succ : ‖seq (n + 1) ^ 2 - u‖ ≤ r ^ (n + 2) := by
        change ‖step (seq n) ^ 2 - u‖ ≤ r ^ (n + 2)
        have h4 : ‖(4 : L)‖ = 1 := by
          rw [show (4 : L) = 2 * 2 by norm_num, norm_mul, h2, mul_one]
        rw [hstep_sq (seq n) hyn_ne, norm_div, norm_pow, norm_mul, h4, norm_pow, ih.1, one_pow,
          mul_one, div_one]
        have hle1 : ‖seq n ^ 2 - u‖ ^ 2 ≤ (r ^ (n + 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ih.2 2
        have hle2 : (r ^ (n + 1)) ^ 2 ≤ r ^ (n + 2) := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hr_nonneg hr_lt.le (by omega)
        exact hle1.trans hle2
      exact ⟨hnorm_succ, hsq_succ⟩
  have hdiff_geom : ∀ n : ℕ, ‖seq n - seq (n + 1)‖ ≤ r * r ^ n := fun n => by
    have hyn_ne : seq n ≠ 0 := by
      intro h0; have := (hinv n).1; rw [h0, norm_zero] at this; exact zero_ne_one this
    rw [norm_sub_rev]
    change ‖step (seq n) - seq n‖ ≤ r * r ^ n
    rw [hstep_sub (seq n) hyn_ne, norm_div, norm_neg, norm_mul, h2, (hinv n).1, mul_one, div_one,
      ← pow_succ']
    exact (hinv n).2
  have hcauchy : CauchySeq seq :=
    SeminormedAddCommGroup.cauchySeq_of_le_geometric hr_lt hdiff_geom
  obtain ⟨z, hz⟩ := CompleteSpace.complete hcauchy
  have hsq_tendsto : Filter.Tendsto (fun n => seq n ^ 2 - u) Filter.atTop (nhds (z ^ 2 - u)) :=
    ((continuous_pow 2).sub continuous_const).continuousAt.tendsto.comp hz
  have hnorm_tendsto : Filter.Tendsto (fun n => ‖seq n ^ 2 - u‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (hinv n).2)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).comp (Filter.tendsto_add_atTop_nat 1))
  have hsq_zero : z ^ 2 - u = 0 := by
    have h1 := hsq_tendsto.norm
    have h0 : ‖z ^ 2 - u‖ = 0 := tendsto_nhds_unique h1 hnorm_tendsto
    exact norm_eq_zero.mp h0
  have hdist_le : ∀ n : ℕ, ‖seq n - y₀‖ ≤ r := by
    intro n
    induction n with
    | zero => simpa [seq] using hr_nonneg
    | succ n ih =>
      have hyn_ne : seq n ≠ 0 := by
        intro h0; have := (hinv n).1; rw [h0, norm_zero] at this; exact zero_ne_one this
      have hstep_le : ‖seq (n + 1) - seq n‖ ≤ r := by
        change ‖step (seq n) - seq n‖ ≤ r
        rw [hstep_sub (seq n) hyn_ne, norm_div, norm_neg, norm_mul, h2, (hinv n).1, mul_one, div_one]
        exact (hinv n).2.trans (pow_le_of_le_one hr_nonneg hr_lt.le (Nat.succ_ne_zero n))
      rw [show seq (n + 1) - y₀ = (seq (n + 1) - seq n) + (seq n - y₀) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hstep_le ih)
  have hz_sub_le : ‖z - y₀‖ ≤ r :=
    le_of_tendsto ((continuous_id.sub continuous_const).norm.continuousAt.tendsto.comp hz)
      (Filter.Eventually.of_forall hdist_le)
  have hz_lt : ‖z - y₀‖ < 1 := lt_of_le_of_lt hz_sub_le hr_lt
  exact ⟨z, sub_eq_zero.mp hsq_zero, norm_eq_one_of_norm_sub_lt_one hy₀ hz_lt, hz_lt⟩

/-- Every unit `u ∈ 𝒪_Lˣ` whose residue is a square in `k_L` is a square in `𝒪_Lˣ` (for `p > 2`). -/
theorem exists_unit_sq_of_residue_isSquare {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (u : (normRingOfIntegers L)ˣ)
    (hsq : IsSquare (IsLocalRing.residue (normRingOfIntegers L) u.1)) :
    ∃ v : (normRingOfIntegers L)ˣ, v ^ 2 = u := by
  obtain ⟨a, ha⟩ := hsq
  obtain ⟨y₀, hy₀⟩ := IsLocalRing.residue_surjective a
  have hmem : y₀ ^ 2 - u.1 ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue (normRingOfIntegers L) (y₀ ^ 2 - u.1) = 0
    rw [map_sub, map_pow, hy₀, sq, ha, sub_self]
  have hlt : ‖(y₀ : L) ^ 2 - (u.1 : L)‖ < 1 :=
    mem_maximalIdeal_normRingOfIntegers_iff.mp hmem
  obtain ⟨z, hz_sq, hz_norm, _⟩ := exists_sq_eq_of_norm_sq_sub_lt_one
    (norm_two_eq_one_of_residue_charP hp) (norm_unit_normRingOfIntegers u) hlt
  have hz_mem : z ∈ normRingOfIntegers L := mem_normRingOfIntegers_iff.mpr hz_norm.le
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; exact zero_ne_one hz_norm
  have hz_inv_mem : z⁻¹ ∈ normRingOfIntegers L :=
    mem_normRingOfIntegers_iff.mpr (by rw [norm_inv, hz_norm, inv_one])
  let v : (normRingOfIntegers L)ˣ :=
    ⟨⟨z, hz_mem⟩, ⟨z⁻¹, hz_inv_mem⟩, Subtype.ext (mul_inv_cancel₀ hz_ne),
      Subtype.ext (inv_mul_cancel₀ hz_ne)⟩
  exact ⟨v, Units.ext (Subtype.ext hz_sq)⟩

/-- Any `u ∈ L` with `‖u - 1‖ < 1` has a square root `z ∈ L` with `‖z - 1‖ < 1` (for `p > 2`). -/
theorem exists_sq_one_add_maxIdeal {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    {u : L} (hu : ‖u - 1‖ < 1) :
    ∃ z : L, z ^ 2 = u ∧ ‖z - 1‖ < 1 := by
  have hu1 : ‖u‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one hu
  have hinit : ‖(1 : L) ^ 2 - u‖ < 1 := by
    rw [one_pow, norm_sub_rev]; exact hu
  obtain ⟨z, hz_sq, _, hz_sub⟩ :=
    exists_sq_eq_of_norm_sq_sub_lt_one (norm_two_eq_one_of_residue_charP hp) hu1 hinit
  exact ⟨z, hz_sq, hz_sub⟩

end UltrametricHensel

/-! ## Section 2: Extended Galois Field with All `L₀ˣ` Elements Squares -/

section ExtendedField

private lemma finrank_adjoin_sq_mem_eq_two_pow' {F E : Type*} [Field F] [Field E] [Algebra F E]
    (S : Finset E) (hS : ∀ a ∈ S, ∃ b : F, a ^ 2 = algebraMap F E b) :
    ∃ k : ℕ, Module.finrank F (IntermediateField.adjoin F (S : Set E)) = 2 ^ k := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by rw [Finset.coe_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, pow_zero]⟩
  | @insert a S _ ih =>
    obtain ⟨k, hk⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    let M : IntermediateField F E := IntermediateField.adjoin F (S : Set E)
    let M' : IntermediateField F E := IntermediateField.adjoin F ((insert a S : Finset E) : Set E)
    let Ma : IntermediateField M E := M⟮a⟯
    have hMM' : M ≤ M' := IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin F _
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    have hMeq : Ma.restrictScalars F = M' := le_antisymm
      (by
        rw [← IntermediateField.le_extendScalars_iff hMM' Ma, IntermediateField.adjoin_le_iff]
        intro x hx; rw [Set.mem_singleton_iff.mp hx]
        exact IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr (Finset.mem_insert_self a S)))
      (IntermediateField.adjoin_le_iff.mpr fun x hx => by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS
        · exact IntermediateField.mem_adjoin_simple_self M x
        · exact Ma.algebraMap_mem ⟨x, IntermediateField.subset_adjoin F _ (Finset.mem_coe.mp hxS)⟩)
    obtain ⟨b, hb⟩ := hS a (Finset.mem_insert_self a S)
    let q : M[X] := Polynomial.X ^ 2 - Polynomial.C (algebraMap F M b)
    have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
    have hq_eval : Polynomial.aeval a q = 0 := by
      dsimp only [q]
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        ← IsScalarTower.algebraMap_apply F M E, hb, sub_self]
    have hInt : IsIntegral M a := ⟨q, hq_monic, hq_eval⟩
    have hdeg_le : (minpoly M a).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd (minpoly.dvd M a hq_eval) hq_monic.ne_zero).trans
        Polynomial.natDegree_X_pow_sub_C.le
    have hdeg_pos : 0 < (minpoly M a).natDegree := minpoly.natDegree_pos hInt
    let e : M' ≃ₗ[F] Ma :=
      { toFun := fun x => ⟨x.1, (IntermediateField.mem_restrictScalars F).mp (hMeq.symm ▸ x.2)⟩,
        invFun := fun x => ⟨x.1, hMeq ▸ (IntermediateField.mem_restrictScalars F).mpr x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have _ : Module.Free F M := Module.Free.of_divisionRing F M
    have _ : Module.Free M Ma := Module.Free.of_divisionRing M Ma
    have hfin : Module.finrank F M' = 2 ^ k * (minpoly M a).natDegree := by
      rw [e.finrank_eq, ← Module.finrank_mul_finrank F M Ma, hk, IntermediateField.adjoin.finrank hInt]
    rcases (show (minpoly M a).natDegree = 1 ∨ (minpoly M a).natDegree = 2 by omega) with h1 | h2
    · exact ⟨k, by rw [hfin, h1, mul_one]⟩
    · exact ⟨k + 1, by rw [hfin, h2, pow_succ]⟩

private lemma exists_nonsquare_unit_finite_odd_field {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (k : Type*) [Field k] [Finite k] [CharP k p] :
    ∃ a : kˣ, ¬ IsSquare a ∧ ∀ z : kˣ, IsSquare z ∨ ∃ b : kˣ, z = a * b ^ 2 := by
  let sqHom : kˣ →* kˣ :=
    { toFun := fun x => x ^ 2, map_one' := one_pow 2, map_mul' := fun x y => mul_pow x y 2 }
  have h2ne : (2 : k) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h0)
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) hp hdvd
  have hneg_ne : (-1 : kˣ) ≠ 1 := fun h => h2ne <| by
    have h1 : (-1 : k) = 1 := congrArg Units.val h
    linear_combination -h1
  have hnot_inj : ¬ Function.Injective sqHom := fun hinj =>
    hneg_ne (hinj (by simp [sqHom]))
  have hnot_surj : ¬ Function.Surjective sqHom := fun hsurj =>
    hnot_inj ((Finite.injective_iff_surjective).mpr hsurj)
  have ⟨a, ha_not⟩ : ∃ a : kˣ, ∀ b : kˣ, b ^ 2 ≠ a := by
    by_contra hall; push Not at hall; exact hnot_surj hall
  have ha_nsq : ¬ IsSquare a := fun ⟨b, hb⟩ => ha_not b (by rw [sq]; exact hb.symm)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
  have hm_odd : Odd m := by
    rcases Int.even_or_odd m with ⟨j, rfl⟩ | hodd
    · exfalso; exact ha_not (g ^ j) (by rw [← hm, zpow_add, sq])
    · exact hodd
  refine ⟨a, ha_nsq, fun z => ?_⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg z)
  rcases Int.even_or_odd n with ⟨j, rfl⟩ | hn_odd
  · exact Or.inl ⟨g ^ j, by rw [← hn, zpow_add]⟩
  · have hdiff_even : Even (n - m) := by
      obtain ⟨r, rfl⟩ := hm_odd; obtain ⟨s, rfl⟩ := hn_odd; exact ⟨s - r, by omega⟩
    obtain ⟨j, hj⟩ := hdiff_even
    refine Or.inr ⟨g ^ j, ?_⟩
    rw [← hm, ← hn, sq, ← zpow_add, ← zpow_add]
    congr 1; omega

private lemma exists_sq_of_uniformizer_and_nonsquare_unit_sq {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {L₀ L : IntermediateField K (NormedAlgCl K)} (hL₀L : L₀ ≤ L)
    [IsDiscreteValuationRing (normRingOfIntegers L₀)]
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    [CompleteSpace L]
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (ϖ₀ : normRingOfIntegers L₀) (hϖ₀ : Irreducible ϖ₀)
    (a₀ : (IsLocalRing.ResidueField (normRingOfIntegers L₀))ˣ)
    (ha₀_gen : ∀ z : (IsLocalRing.ResidueField (normRingOfIntegers L₀))ˣ,
      IsSquare z ∨ ∃ b, z = a₀ * b ^ 2)
    (u₀ : (normRingOfIntegers L₀)ˣ)
    (hu₀_res : IsLocalRing.residue (normRingOfIntegers L₀) u₀.1 = a₀.1)
    (hγ : ∃ γ : L, γ ^ 2 = IntermediateField.inclusion hL₀L ϖ₀.1)
    (hγu : ∃ γ : L, γ ^ 2 = IntermediateField.inclusion hL₀L u₀.1.1) :
    ∀ x : L₀, x ≠ 0 → ∃ y : L, y ^ 2 = IntermediateField.inclusion hL₀L x := by
  let φO : normRingOfIntegers L₀ →+* normRingOfIntegers L :=
    { toFun := fun z => ⟨IntermediateField.inclusion hL₀L z.1,
        mem_normRingOfIntegers_iff.mpr (by
          change ‖(z.1 : NormedAlgCl K)‖ ≤ 1
          exact mem_normRingOfIntegers_iff.mp z.2)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hφO_val : ∀ z : normRingOfIntegers L₀, (φO z : L) = IntermediateField.inclusion hL₀L z.1 :=
    fun _ => rfl
  have hφO_local : IsLocalHom φO := by
    constructor
    intro z hz
    have hnz : ‖(φO z : L)‖ = 1 := norm_unit_normRingOfIntegers hz.unit
    have hnz0 : ‖(z : L₀)‖ = 1 := by
      have h1 : ‖(φO z : L)‖ = ‖(z : L₀)‖ := by rw [hφO_val]; rfl
      rw [← h1]; exact hnz
    have hz0 : (z : L₀) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnz0; exact zero_ne_one hnz0
    exact isUnit_iff_exists_inv.mpr ⟨⟨(z : L₀)⁻¹, mem_normRingOfIntegers_iff.mpr
      (by rw [norm_inv, hnz0, inv_one])⟩, Subtype.ext (mul_inv_cancel₀ hz0)⟩
  have _ : IsLocalHom φO := hφO_local
  let resMap : IsLocalRing.ResidueField (normRingOfIntegers L₀) →+*
      IsLocalRing.ResidueField (normRingOfIntegers L) :=
    IsLocalRing.ResidueField.map φO
  have hunit_sq : ∀ v : (normRingOfIntegers L₀)ˣ,
      ∃ w : L, w ^ 2 = IntermediateField.inclusion hL₀L v.1.1 := fun v => by
    have hres_sq : IsSquare (IsLocalRing.residue (normRingOfIntegers L) (φO v.1)) := by
      have hres_eq : IsLocalRing.residue (normRingOfIntegers L) (φO v.1) =
          resMap (IsLocalRing.residue (normRingOfIntegers L₀) v.1) := rfl
      rw [hres_eq]
      let zv : (IsLocalRing.ResidueField (normRingOfIntegers L₀))ˣ :=
        Units.map (IsLocalRing.residue (normRingOfIntegers L₀)).toMonoidHom v
      rcases ha₀_gen zv with ⟨b, hb⟩ | ⟨b, hb⟩
      · refine ⟨resMap b.1, ?_⟩
        have hbv : IsLocalRing.residue (normRingOfIntegers L₀) v.1 = b.1 * b.1 :=
          congrArg Units.val hb
        rw [hbv, map_mul]
      · obtain ⟨γu, hγu_sq⟩ := hγu
        have hγu_le : ‖γu‖ ≤ 1 := by
          have hnorm_u₀ : ‖(IntermediateField.inclusion hL₀L u₀.1.1 : L)‖ = 1 := by
            change ‖(u₀.1.1 : L₀)‖ = 1; exact norm_unit_normRingOfIntegers u₀
          have : ‖γu‖ ^ 2 = 1 := by rw [← norm_pow, hγu_sq, hnorm_u₀]
          nlinarith [norm_nonneg γu]
        let γuO : normRingOfIntegers L := ⟨γu, mem_normRingOfIntegers_iff.mpr hγu_le⟩
        have hγuO_sq : γuO ^ 2 = φO u₀.1 := Subtype.ext hγu_sq
        have ha₀_sq : resMap a₀.1 = (IsLocalRing.residue (normRingOfIntegers L) γuO) ^ 2 := by
          rw [← hu₀_res, ← map_pow, hγuO_sq]; rfl
        refine ⟨IsLocalRing.residue (normRingOfIntegers L) γuO * resMap b.1, ?_⟩
        have hbv : IsLocalRing.residue (normRingOfIntegers L₀) v.1 = a₀.1 * b.1 ^ 2 :=
          congrArg Units.val hb
        rw [hbv, map_mul, map_pow, ha₀_sq]; ring
    obtain ⟨wO, hwO⟩ := exists_unit_sq_of_residue_isSquare hp
      (Units.map φO.toMonoidHom v) hres_sq
    exact ⟨wO.1.1, congrArg (fun t : normRingOfIntegers L => (t : L)) (congrArg Units.val hwO)⟩
  obtain ⟨γ, hγ_sq⟩ := hγ
  have hint_sq : ∀ z : normRingOfIntegers L₀, z ≠ 0 →
      ∃ y : L, y ^ 2 = IntermediateField.inclusion hL₀L z.1 := fun z hz => by
    obtain ⟨m, hm⟩ := exists_maximalIdeal_pow_eq (R := normRingOfIntegers L₀)
      (Ideal.span_singleton_eq_bot.not.mpr hz)
    have hspan : Ideal.span {ϖ₀ ^ m} = Ideal.span {z} := by
      rw [← Ideal.span_singleton_pow, ← hϖ₀.maximalIdeal_eq, hm]
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
    obtain ⟨w, hw_sq⟩ := hunit_sq v
    refine ⟨w * γ ^ m, ?_⟩
    have hz_eq : z = v.1 * ϖ₀ ^ m := by rw [← hv, mul_comm]
    have hz_val : (IntermediateField.inclusion hL₀L z.1 : L) =
        IntermediateField.inclusion hL₀L v.1.1 * (IntermediateField.inclusion hL₀L ϖ₀.1) ^ m := by
      have h1 := congrArg (fun t : normRingOfIntegers L₀ => IntermediateField.inclusion hL₀L t.1) hz_eq
      rw [Subring.coe_mul, Subring.coe_pow, map_mul, map_pow] at h1
      exact h1
    rw [hz_val, ← hw_sq, ← hγ_sq]; ring
  intro x hx
  by_cases hle : ‖x‖ ≤ 1
  · exact hint_sq ⟨x, mem_normRingOfIntegers_iff.mpr hle⟩ (fun h0 => hx (congrArg Subtype.val h0))
  · have hinv_le : ‖x⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hle))
    obtain ⟨y, hy⟩ := hint_sq ⟨x⁻¹, mem_normRingOfIntegers_iff.mpr hinv_le⟩
      (fun h0 => inv_ne_zero hx (congrArg Subtype.val h0))
    refine ⟨y⁻¹, ?_⟩
    rw [inv_pow, hy, map_inv₀, inv_inv]

private lemma exists_even_val_of_even_ramification
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {L₀ L : IntermediateField K (NormedAlgCl K)} (hL₀L : L₀ ≤ L)
    [IsDiscreteValuationRing (normRingOfIntegers L₀)]
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    [IsDiscreteValuationRing (normRingOfIntegers (TowerTop L₀ L hL₀L))]
    (eIdx k_γ : ℕ) (hk_γ : eIdx = 2 * k_γ)
    (hm_map : Ideal.map (algebraMap (normRingOfIntegers L₀)
        (normRingOfIntegers (TowerTop L₀ L hL₀L)))
      (IsLocalRing.maximalIdeal (normRingOfIntegers L₀)) =
      IsLocalRing.maximalIdeal (normRingOfIntegers (TowerTop L₀ L hL₀L)) ^ eIdx) :
    ∀ (ϖL : normRingOfIntegers L), Irreducible ϖL → ∀ x : L₀, x ≠ 0 →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ),
        (IntermediateField.inclusion hL₀L x : L) = (u.1 : L) * (ϖL : L) ^ (2 * n) := by
  let LT := TowerTop L₀ L hL₀L
  let eRing : normRingOfIntegers LT ≃+* normRingOfIntegers L :=
    { toFun := fun y => ⟨(TowerTop.equiv L₀ L hL₀L).symm y.1, y.2⟩,
      invFun := fun y => ⟨TowerTop.equiv L₀ L hL₀L y.1, y.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  intro ϖL hϖL
  let ϖLT : normRingOfIntegers LT := eRing.symm ϖL
  have hϖLT : Irreducible ϖLT :=
    ⟨fun hu => hϖL.not_isUnit (by simpa [ϖLT] using hu.map eRing.toMonoidHom),
      fun a b hab => (hϖL.isUnit_or_isUnit (by simpa [ϖLT, map_mul] using congrArg eRing hab)).imp
        (fun ha => by simpa using ha.map eRing.symm.toMonoidHom)
        (fun hb => by simpa using hb.map eRing.symm.toMonoidHom)⟩
  have hint_case : ∀ y : normRingOfIntegers L₀, y ≠ 0 → ∃ (u : (normRingOfIntegers L)ˣ) (m : ℕ),
      (IntermediateField.inclusion hL₀L y.1 : L) = (u.1 : L) * (ϖL : L) ^ (2 * (m : ℤ)) := fun y hy => by
    obtain ⟨m, hm⟩ := exists_maximalIdeal_pow_eq (R := normRingOfIntegers L₀)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
    have hspan : Ideal.span {ϖLT ^ (eIdx * m)} =
        Ideal.span {algebraMap (normRingOfIntegers L₀) (normRingOfIntegers LT) y} := by
      rw [← Ideal.span_singleton_pow, ← hϖLT.maximalIdeal_eq, pow_mul, ← hm_map, ← Ideal.map_pow,
        hm, Ideal.map_span, Set.image_singleton]
    obtain ⟨uT, huT⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
    let u : (normRingOfIntegers L)ˣ := Units.map eRing.toMonoidHom uT
    refine ⟨u, k_γ * m, ?_⟩
    have heq_ring : eRing (algebraMap (normRingOfIntegers L₀) (normRingOfIntegers LT) y) =
        u.1 * ϖL ^ (2 * (k_γ * m)) := by
      rw [← huT, map_mul, map_pow, mul_comm, show eIdx * m = 2 * (k_γ * m) by rw [hk_γ]; ring,
        eRing.apply_symm_apply]; rfl
    rw [show (2 * ((k_γ * m : ℕ) : ℤ)) = ((2 * (k_γ * m) : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    exact congrArg (Subtype.val : normRingOfIntegers L → L) heq_ring
  intro x hx
  by_cases hle : ‖x‖ ≤ 1
  · obtain ⟨u, m, hm⟩ := hint_case ⟨x, mem_normRingOfIntegers_iff.mpr hle⟩
      (fun h0 => hx (congrArg Subtype.val h0))
    exact ⟨u, (m : ℤ), hm⟩
  · have hinv_le : ‖x⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hle))
    obtain ⟨u, m, hm⟩ := hint_case ⟨x⁻¹, mem_normRingOfIntegers_iff.mpr hinv_le⟩
      (fun h0 => inv_ne_zero hx (congrArg Subtype.val h0))
    refine ⟨u⁻¹, -(m : ℤ), ?_⟩
    have h2 := congrArg Inv.inv
      (show (IntermediateField.inclusion hL₀L x : L)⁻¹ = (u.1 : L) * (ϖL : L) ^ (2 * (m : ℤ)) by
        simpa [map_inv₀] using hm)
    rw [inv_inv, mul_inv, ← zpow_neg] at h2
    have hu_mul : ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) * (u.1 : L) = 1 :=
      congrArg (Subtype.val : normRingOfIntegers L → L) u.inv_mul
    have hu_inv : ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) = (u.1 : L)⁻¹ := by
      calc ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L)
          = ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) * (u.1 : L) * (u.1 : L)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul_eq_one hu_mul), mul_one]
        _ = (u.1 : L)⁻¹ := by rw [hu_mul, one_mul]
    rw [h2, hu_inv, mul_neg]

/-- **Extended Galois field for cluster models**: extends `L₀ = rootSplittingField f` to a finite
Galois `L / K` inside `NormedAlgCl K` in which `f` splits, `c` is a square, `[L : L₀] = 2^k`,
`e(L/L₀)` is even and coprime to `p`, AND every nonzero `x ∈ L₀` is simultaneously:
- a square in `L`, and
- a unit in `𝒪_Lˣ` times an even power of any uniformizer `ϖL` of `𝒪_L`. -/
theorem exists_even_depth_all_squares_galois_ext (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (c : K) (f : K[X]) (hf_monic : f.Monic) (_hf_sep : f.Separable) (_hdeg : 2 ≤ f.natDegree) :
    ∃ (L : IntermediateField K (NormedAlgCl K)) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      (f.map (algebraMap K L)).Splits ∧ (∃ w : L, w ^ 2 = algebraMap K L c) ∧
      (∃ (hL₀L : rootSplittingField f ≤ L),
        (∃ k : ℕ, Module.finrank (rootSplittingField f) (TowerTop (rootSplittingField f) L hL₀L) = 2 ^ k) ∧
        Even (Ideal.ramificationIdx
          (IsLocalRing.maximalIdeal (normRingOfIntegers (TowerTop (rootSplittingField f) L hL₀L)))
          (normRingOfIntegers (rootSplittingField f))) ∧
        Nat.Coprime p (Ideal.ramificationIdx
          (IsLocalRing.maximalIdeal (normRingOfIntegers (TowerTop (rootSplittingField f) L hL₀L)))
          (normRingOfIntegers (rootSplittingField f))) ∧
        (∀ x : rootSplittingField f, x ≠ 0 →
          ∃ y : L, y ^ 2 = IntermediateField.inclusion hL₀L x) ∧
        (∀ (ϖL : normRingOfIntegers L), Irreducible ϖL → ∀ x : rootSplittingField f, x ≠ 0 →
          ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ),
            (IntermediateField.inclusion hL₀L x : L) = (u.1 : L) * (ϖL : L) ^ (2 * n))) ∧
      (∀ (ϖL : normRingOfIntegers L), Irreducible ϖL →
        ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
          (∃ y : L, y ^ 2 = r₁ - r₂) ∧
          (∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖL : L) ^ (2 * n))) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hDVR_K : IsDiscreteValuationRing (normRingOfIntegers K) := (localFieldData_of_padicExt p K).1
  let L₀ := rootSplittingField f
  have _ : Polynomial.IsSplittingField K L₀ f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have _ : FiniteDimensional K L₀ := Polynomial.IsSplittingField.finiteDimensional L₀ f
  have hNormL₀ : Normal K L₀ := Normal.of_isSplittingField f
  have _ : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap K L₀).injective
  let _ : NormedAlgebra ℚ_[p] L₀ := NormedAlgebra.restrictScalars ℚ_[p] K L₀
  have _ : IsScalarTower ℚ_[p] K L₀ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FiniteDimensional ℚ_[p] L₀ := Module.Finite.trans K L₀
  have hlocL₀ := localFieldData_of_padicExt p L₀
  have _ : IsDiscreteValuationRing (normRingOfIntegers L₀) := hlocL₀.1
  have _ : CompleteSpace L₀ := hlocL₀.2.1
  have _ : Finite (IsLocalRing.ResidueField (normRingOfIntegers L₀)) := hlocL₀.2.2.2.1
  have _ : CharP (IsLocalRing.ResidueField (normRingOfIntegers L₀)) p := hlocL₀.2.2.2.2
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible (normRingOfIntegers L₀)
  obtain ⟨a₀, _, ha₀_gen⟩ :=
    exists_nonsquare_unit_finite_odd_field hp (IsLocalRing.ResidueField (normRingOfIntegers L₀))
  obtain ⟨u₀', hu₀'⟩ := IsLocalRing.residue_surjective a₀.1
  have hu₀'_unit : IsUnit u₀' := by
    by_contra hnu
    have h0 : IsLocalRing.residue (normRingOfIntegers L₀) u₀' = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    rw [hu₀'] at h0; exact a₀.ne_zero h0
  let u₀ : (normRingOfIntegers L₀)ˣ := hu₀'_unit.unit
  have hu₀_res : IsLocalRing.residue (normRingOfIntegers L₀) u₀.1 = a₀.1 := hu₀'
  let P₀ : K[X] := minpoly K (ϖ₀.1 : L₀)
  let P₁ : K[X] := minpoly K (u₀.1.1 : L₀)
  have hP₀_monic : P₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hP₁_monic : P₁.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  let Q : K[X] :=
    f * (Polynomial.X ^ 2 - Polynomial.C c) * P₀.comp (Polynomial.X ^ 2) * P₁.comp (Polynomial.X ^ 2)
  have hQ_monic : Q.Monic :=
    ((hf_monic.mul (Polynomial.monic_X_pow_sub_C c (by norm_num))).mul
      (hP₀_monic.comp (Polynomial.monic_X_pow 2) (by rw [Polynomial.natDegree_X_pow]; norm_num))).mul
      (hP₁_monic.comp (Polynomial.monic_X_pow 2) (by rw [Polynomial.natDegree_X_pow]; norm_num))
  let L : IntermediateField K (NormedAlgCl K) :=
    IntermediateField.adjoin K (Q.rootSet (NormedAlgCl K))
  have hsf_L : Polynomial.IsSplittingField K L Q :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfin_L : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L Q
  have _ : Normal K L := Normal.of_isSplittingField Q
  have _ : Algebra.IsSeparable K L := inferInstance
  have hgal_L : IsGalois K L := ⟨⟩
  let _ : NormedAlgebra ℚ_[p] L := NormedAlgebra.restrictScalars ℚ_[p] K L
  have _ : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K L
  have hlocL := localFieldData_of_padicExt p L
  have _ : IsDiscreteValuationRing (normRingOfIntegers L) := hlocL.1
  have _ : CompleteSpace L := hlocL.2.1
  have _ : CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p := hlocL.2.2.2.2
  have hf_splits_L : (f.map (algebraMap K L)).Splits :=
    hsf_L.splits'.of_dvd (hQ_monic.map (algebraMap K L)).ne_zero
      (Polynomial.map_dvd (algebraMap K L)
        ⟨(Polynomial.X ^ 2 - Polynomial.C c) * P₀.comp (Polynomial.X ^ 2) * P₁.comp (Polynomial.X ^ 2),
          by dsimp [Q]; ring⟩)
  have hL₀L : L₀ ≤ L := IntermediateField.adjoin_le_iff.mpr fun r hr =>
    IntermediateField.subset_adjoin K _
      ((Polynomial.mem_rootSet_of_ne hQ_monic.ne_zero).mpr
        (by simp [Q, (Polynomial.mem_rootSet.mp hr).2]))
  have hw : ∃ w : L, w ^ 2 = algebraMap K L c := by
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (NormedAlgCl K) c) (by norm_num : 0 < 2)
    exact ⟨⟨w₀, IntermediateField.subset_adjoin K _
      ((Polynomial.mem_rootSet_of_ne hQ_monic.ne_zero).mpr (by simp [Q, hw₀]))⟩,
      Subtype.ext (by simpa using hw₀)⟩
  have hγ : ∃ γ : L, γ ^ 2 = IntermediateField.inclusion hL₀L ϖ₀.1 := by
    obtain ⟨γ₀, hγ₀⟩ := IsAlgClosed.exists_pow_nat_eq ((ϖ₀.1 : L₀) : NormedAlgCl K) (by norm_num : 0 < 2)
    have hP₀_γ : Polynomial.aeval γ₀ (P₀.comp (Polynomial.X ^ 2)) = 0 := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hγ₀]
      change Polynomial.aeval (L₀.val ϖ₀.1) P₀ = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval K (ϖ₀.1 : L₀), map_zero]
    exact ⟨⟨γ₀, IntermediateField.subset_adjoin K _
      ((Polynomial.mem_rootSet_of_ne hQ_monic.ne_zero).mpr (by simp [Q, hP₀_γ]))⟩,
      Subtype.ext (by simpa using hγ₀)⟩
  have hγu : ∃ γu : L, γu ^ 2 = IntermediateField.inclusion hL₀L u₀.1.1 := by
    obtain ⟨γ₀, hγ₀⟩ := IsAlgClosed.exists_pow_nat_eq ((u₀.1.1 : L₀) : NormedAlgCl K) (by norm_num : 0 < 2)
    have hP₁_γ : Polynomial.aeval γ₀ (P₁.comp (Polynomial.X ^ 2)) = 0 := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hγ₀]
      change Polynomial.aeval (L₀.val u₀.1.1) P₁ = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval K (u₀.1.1 : L₀), map_zero]
    exact ⟨⟨γ₀, IntermediateField.subset_adjoin K _
      ((Polynomial.mem_rootSet_of_ne hQ_monic.ne_zero).mpr (by simp [Q, hP₁_γ]))⟩,
      Subtype.ext (by simpa using hγ₀)⟩
  let LT := TowerTop L₀ L hL₀L
  have hfin_pow2 : ∃ k : ℕ, Module.finrank L₀ LT = 2 ^ k := by
    let S : Finset (NormedAlgCl K) := (Q.aroots (NormedAlgCl K)).toFinset
    have hS_set : (S : Set (NormedAlgCl K)) = Q.rootSet (NormedAlgCl K) :=
      (Polynomial.rootSet_def Q (NormedAlgCl K)).symm
    have hP₀_img : L₀.val '' P₀.rootSet L₀ = P₀.rootSet (NormedAlgCl K) :=
      (hNormL₀.splits ϖ₀.1).image_rootSet L₀.val
    have hP₁_img : L₀.val '' P₁.rootSet L₀ = P₁.rootSet (NormedAlgCl K) :=
      (hNormL₀.splits u₀.1.1).image_rootSet L₀.val
    have hS_sq : ∀ a ∈ S, ∃ b : L₀, a ^ 2 = algebraMap L₀ (NormedAlgCl K) b := fun a ha => by
      have ha0 := (Polynomial.mem_rootSet.mp (hS_set ▸ Finset.mem_coe.mpr ha)).2
      dsimp only [Q] at ha0
      rw [map_mul, map_mul, map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_comp, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X,
        mul_eq_zero, mul_eq_zero, mul_eq_zero] at ha0
      rcases ha0 with ((haf | hac) | haP₀) | haP₁
      · have haL₀ : a ∈ L₀ := IntermediateField.subset_adjoin K _
          ((Polynomial.mem_rootSet_of_ne hf_monic.ne_zero).mpr haf)
        exact ⟨⟨a ^ 2, pow_mem haL₀ 2⟩, rfl⟩
      · exact ⟨algebraMap K L₀ c, sub_eq_zero.mp hac⟩
      · have ha2 : a ^ 2 ∈ P₀.rootSet (NormedAlgCl K) :=
          (Polynomial.mem_rootSet_of_ne hP₀_monic.ne_zero).mpr haP₀
        rw [← hP₀_img] at ha2; obtain ⟨b, _, hb⟩ := ha2; exact ⟨b, hb.symm⟩
      · have ha2 : a ^ 2 ∈ P₁.rootSet (NormedAlgCl K) :=
          (Polynomial.mem_rootSet_of_ne hP₁_monic.ne_zero).mpr haP₁
        rw [← hP₁_img] at ha2; obtain ⟨b, _, hb⟩ := ha2; exact ⟨b, hb.symm⟩
    obtain ⟨k, hk⟩ := finrank_adjoin_sq_mem_eq_two_pow' S hS_sq
    let E : IntermediateField L₀ (NormedAlgCl K) := IntermediateField.adjoin L₀ (S : Set (NormedAlgCl K))
    have hE_eq : E.restrictScalars K = L := le_antisymm
      (by rw [← IntermediateField.le_extendScalars_iff hL₀L E, IntermediateField.adjoin_le_iff, hS_set]
          exact IntermediateField.subset_adjoin K _)
      (by rw [IntermediateField.adjoin_le_iff, ← hS_set]; exact IntermediateField.subset_adjoin L₀ _)
    let eFin : E ≃ₗ[L₀] LT :=
      { toFun := fun x => TowerTop.equiv L₀ L hL₀L ⟨x.1, hE_eq ▸ (IntermediateField.mem_restrictScalars K).mpr x.2⟩,
        invFun := fun x => ⟨((TowerTop.equiv L₀ L hL₀L).symm x).1,
          (IntermediateField.mem_restrictScalars K).mp (hE_eq.symm ▸ ((TowerTop.equiv L₀ L hL₀L).symm x).2)⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => by apply (TowerTop.equiv L₀ L hL₀L).symm.injective; apply Subtype.ext; rfl }
    exact ⟨k, by rw [← eFin.finrank_eq]; exact hk⟩
  have _ : Algebra.IsSeparable L₀ LT := inferInstance
  have _ : IsDiscreteValuationRing (normRingOfIntegers LT) :=
    normRingOfIntegers_isDiscreteValuationRing (M := L₀) (L := LT) inferInstance
  have _ : Module.Finite (normRingOfIntegers L₀) (normRingOfIntegers LT) :=
    normRingOfIntegers_module_finite (M := L₀) (L := LT)
      (isDedekindDomain_of_isDiscreteValuationRing_aux (normRingOfIntegers L₀))
  have _ : IsIntegralClosure (normRingOfIntegers LT) (normRingOfIntegers L₀) LT :=
    normRingOfIntegers_isIntegralClosure
  let eIdx := Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers LT))
    (normRingOfIntegers L₀)
  have hm_map : Ideal.map (algebraMap (normRingOfIntegers L₀) (normRingOfIntegers LT))
      (IsLocalRing.maximalIdeal (normRingOfIntegers L₀)) =
      IsLocalRing.maximalIdeal (normRingOfIntegers LT) ^ eIdx :=
    ideal_map_maximalIdeal_eq_pow_ramificationIdx (normRingOfIntegers L₀) L₀
      (normRingOfIntegers LT) LT
      (hTowerABL := instIsScalarTowerNormRingOfIntegers)
      (hTowerAML := instIsScalarTowerBaseNormRing)
      (hFracAM := instIsFractionRingNormRingOfIntegers)
      (hFracBL := instIsFractionRingNormRingOfIntegers)
  obtain ⟨k_γ, hk_γ⟩ : ∃ k_γ : ℕ, eIdx = 2 * k_γ := by
    obtain ⟨γ, hγ_sq⟩ := hγ; let γT : LT := TowerTop.equiv L₀ L hL₀L γ
    have hγT_le : ‖γT‖ ≤ 1 := by
      have : ‖γT‖ ^ 2 ≤ 1 := by
        rw [← norm_pow, show γT ^ 2 = algebraMap L₀ LT ϖ₀.1 from hγ_sq, norm_algebraMap']
        exact mem_normRingOfIntegers_iff.mp ϖ₀.2
      nlinarith [norm_nonneg γT]
    let γO : normRingOfIntegers LT := ⟨γT, mem_normRingOfIntegers_iff.mpr hγT_le⟩
    have hγO_sq : γO ^ 2 = algebraMap (normRingOfIntegers L₀) (normRingOfIntegers LT) ϖ₀ :=
      Subtype.ext hγ_sq
    have hγO_ne : γO ≠ 0 := fun h0 => hϖ₀.ne_zero
      (algebraMap_normRingOfIntegers_injective (M := L₀) (L := LT) (by simp [← hγO_sq, h0]))
    let k_γ := idealValDVR (normRingOfIntegers LT) (Ideal.span {γO})
      (Ideal.span_singleton_eq_bot.not.mpr hγO_ne)
    have hpow_eq : IsLocalRing.maximalIdeal (normRingOfIntegers LT) ^ eIdx =
        IsLocalRing.maximalIdeal (normRingOfIntegers LT) ^ (k_γ * 2) := by
      rw [← hm_map, hϖ₀.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, ← hγO_sq,
        ← Ideal.span_singleton_pow,
        ← maximalIdeal_pow_idealValDVR (Ideal.span {γO}) (Ideal.span_singleton_eq_bot.not.mpr hγO_ne),
        ← pow_mul]
    exact ⟨k_γ, by have := maximalIdeal_pow_injective hpow_eq; omega⟩
  have heIdx_coprime : Nat.Coprime p eIdx := by
    obtain ⟨k, hk⟩ := hfin_pow2
    have hmul := ramificationIdx_mul_inertiaDeg_eq_finrank (normRingOfIntegers L₀) L₀
      (normRingOfIntegers LT) LT
      (hTowerABL := instIsScalarTowerNormRingOfIntegers)
      (hTowerAML := instIsScalarTowerBaseNormRing)
      (hFracAM := instIsFractionRingNormRingOfIntegers)
      (hFracBL := instIsFractionRingNormRingOfIntegers)
    have he_dvd : eIdx ∣ 2 ^ k := ⟨_, by rw [← hk]; exact hmul.symm⟩
    have hcop_pow : Nat.Coprime p (2 ^ k) :=
      ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by norm_num) hp)).pow_right k
    exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr fun hdvd =>
      ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp hcop_pow) (hdvd.trans he_dvd)
  have hL₀_sq : ∀ x : L₀, x ≠ 0 → ∃ y : L, y ^ 2 = IntermediateField.inclusion hL₀L x :=
    exists_sq_of_uniformizer_and_nonsquare_unit_sq hp hL₀L ϖ₀ hϖ₀ a₀ ha₀_gen u₀ hu₀_res hγ hγu
  have hL₀_even_val : ∀ (ϖL : normRingOfIntegers L), Irreducible ϖL → ∀ x : L₀, x ≠ 0 →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ),
        (IntermediateField.inclusion hL₀L x : L) = (u.1 : L) * (ϖL : L) ^ (2 * n) :=
    exists_even_val_of_even_ramification hL₀L eIdx k_γ hk_γ hm_map
  have hroots : ∀ (ϖL : normRingOfIntegers L), Irreducible ϖL →
      ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
        (∃ y : L, y ^ 2 = r₁ - r₂) ∧
        (∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖL : L) ^ (2 * n)) := by
    intro ϖL hϖL r₁ hr₁ r₂ hr₂ hne
    have hmem_L₀ : ∀ r ∈ polyRootSetIn L f, (r : NormedAlgCl K) ∈ L₀ := fun r hr => by
      have ha := (Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp hr)).2
      have ha' : Polynomial.aeval (r : NormedAlgCl K) f = 0 := by
        change Polynomial.aeval (L.val r) f = 0
        rw [Polynomial.aeval_algHom_apply, ha, map_zero]
      exact IntermediateField.subset_adjoin K _
        ((Polynomial.mem_rootSet_of_ne hf_monic.ne_zero).mpr ha')
    let x : L₀ := ⟨(r₁ : NormedAlgCl K), hmem_L₀ r₁ hr₁⟩ - ⟨(r₂ : NormedAlgCl K), hmem_L₀ r₂ hr₂⟩
    have hx_eq : (IntermediateField.inclusion hL₀L x : L) = r₁ - r₂ := Subtype.ext rfl
    have hx_ne : x ≠ 0 := fun h0 => hne (sub_eq_zero.mp (by rw [← hx_eq, h0, map_zero]))
    exact ⟨by simpa [hx_eq] using hL₀_sq x hx_ne, by simpa [hx_eq] using hL₀_even_val ϖL hϖL x hx_ne⟩
  exact ⟨L, hfin_L, hgal_L, hf_splits_L, hw,
    ⟨hL₀L, hfin_pow2, ⟨k_γ, by rw [← two_mul]; exact hk_γ⟩, heIdx_coprime, hL₀_sq, hL₀_even_val⟩,
    hroots⟩

end ExtendedField


end SimplyBranched.Conductors.DDMM
