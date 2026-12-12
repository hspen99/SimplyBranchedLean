/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.LocalMonogenicity
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.Topology.Order.LeftRight

/-!
# Herbrand Function Continuity and Serre's Coset Ramification Formula

This file establishes finite-extension Herbrand and ramification foundations for DDMM Theorem 11.3:
1. `herbrandPhi_continuous_and_psi`: continuity of `herbrandPhi p K E`, right-inverse identity
   `herbrandPhi p K E (herbrandPsi p K E u) = u`, and Galois connection
   `u ≤ herbrandPhi p K E t ↔ herbrandPsi p K E u ≤ t`.
2. `serre_coset_ramification_formula`: Serre's coset formula
   `e(M/L') * i_{L'/K}(σ̄) = ∑ τ, i_{M/K}(σ * incl τ)` and the coset-maximizer identity
   `i_{M/K}(σ₀ * incl τ) = min (i_{M/L'}(τ)) (i_{M/K}(σ₀))`, alongside `|G_0| = e` and
   `e(M/K) = e(L'/K) * e(M/L')`.
3. `canonicalRamificationFun`: canonical `WithTop ℕ`-valued lower-ramification jump function.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open SimplyBranched SimplyBranched.WildConductor
open scoped Polynomial IntermediateField Topology

/-! ## Section 1: Continuity of `herbrandPhi` and Galois Connection with `herbrandPsi` -/

/-- Continuity of `herbrandPhi p K E`, the right-inverse identity `φ (ψ u) = u`, and the Galois
connection `u ≤ φ t ↔ ψ u ≤ t`. -/
theorem herbrandPhi_continuous_and_psi (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    [NormedAlgebra K E] [FiniteDimensional K E] :
    Continuous (herbrandPhi p K E) ∧
    (∀ u : ℝ, herbrandPhi p K E (herbrandPsi p K E u) = u) ∧
    (∀ u t : ℝ, u ≤ herbrandPhi p K E t ↔ herbrandPsi p K E u ≤ t) := by
  let g : ℕ → ℝ := fun i =>
    (Nat.card (@lowerRamificationGroup K E _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
      (Algebra.IsAlgebraic.of_finite K E) i) : ℝ) /
    (Nat.card (@lowerRamificationGroup K E _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
      (Algebra.IsAlgebraic.of_finite K E) 0) : ℝ)
  have hseg : ∀ (n : ℕ) {t : ℝ}, (n : ℝ) ≤ t → t ≤ (n : ℝ) + 1 →
      herbrandPhi p K E t = herbrandPhi p K E n + (t - n) * g (n + 1) := by
    intro n t hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · simp
    · have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg n) hlt
      have hceil : Nat.ceil t = n + 1 := by
        rw [Nat.ceil_eq_iff (Nat.succ_ne_zero n)]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [herbrandPhi, ite_eq_right (not_le_of_gt ht_pos), hceil, herbrandPhi_nat]
      simp [g]
  have hcont : Continuous (herbrandPhi p K E) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x < 0
    · refine continuousAt_id.congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hx0] with t ht
      rw [herbrandPhi, ite_eq_left ht.le]; rfl
    · have hx_nonneg : 0 ≤ x := le_of_not_gt hx0
      let n : ℕ := Nat.floor x
      have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx_nonneg
      have hn_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · rcases eq_or_lt_of_le hn_le with hnx | hnx
        · by_cases hn0 : n = 0
          · have hx_eq : x = 0 := by rw [← hnx, hn0, Nat.cast_zero]
            subst hx_eq
            exact continuousWithinAt_id.congr_of_mem
              (fun t ht => by rw [herbrandPhi, ite_eq_left (Set.mem_Iic.mp ht)]; rfl) le_rfl
          · let m : ℕ := n - 1
            have hm1 : (m : ℝ) + 1 = x := by
              have h1 : m + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
              rw [← hnx, ← h1]; push_cast; ring
            have hm_lt : (m : ℝ) < x := by linarith
            let fL : ℝ → ℝ := fun t => herbrandPhi p K E m + (t - m) * g (m + 1)
            have hfL_cont : ContinuousWithinAt fL (Set.Iic x) x :=
              (continuous_const.add
                ((continuous_id.sub continuous_const).mul continuous_const)).continuousWithinAt
            refine hfL_cont.congr_of_eventuallyEq_of_mem ?_ le_rfl
            filter_upwards [Filter.inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Ioi hm_lt))] with t ht
            have htx : t ≤ x := ht.1
            exact hseg m ht.2.le (by linarith)
        · let fL : ℝ → ℝ := fun t => herbrandPhi p K E n + (t - n) * g (n + 1)
          have hfL_cont : ContinuousWithinAt fL (Set.Iic x) x :=
            (continuous_const.add
              ((continuous_id.sub continuous_const).mul continuous_const)).continuousWithinAt
          refine hfL_cont.congr_of_eventuallyEq_of_mem ?_ le_rfl
          filter_upwards [Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Ioi hnx))] with t ht
          exact hseg n ht.2.le (ht.1.trans hn_lt.le)
      · let fR : ℝ → ℝ := fun t => herbrandPhi p K E n + (t - n) * g (n + 1)
        have hfR_cont : ContinuousWithinAt fR (Set.Ici x) x :=
          (continuous_const.add
            ((continuous_id.sub continuous_const).mul continuous_const)).continuousWithinAt
        refine hfR_cont.congr_of_eventuallyEq_of_mem ?_ le_rfl
        filter_upwards [Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Iio hn_lt))] with t ht
        exact hseg n (hn_le.trans ht.1) ht.2.le
  have hphi_psi : ∀ u : ℝ, herbrandPhi p K E (herbrandPsi p K E u) = u := by
    intro u
    let S : Set ℝ := { t : ℝ | u ≤ herbrandPhi p K E t }
    have hS_ne : S.Nonempty := herbrandPhi_nonempty_set p K E u
    have hS_bdd : BddBelow S := herbrandPhi_bddBelow_set p K E u
    have hS_closed : IsClosed S := isClosed_Ici.preimage hcont
    have hmem : herbrandPsi p K E u ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hle : u ≤ herbrandPhi p K E (herbrandPsi p K E u) := hmem
    by_contra hne
    have hlt : u < herbrandPhi p K E (herbrandPsi p K E u) := lt_of_le_of_ne hle (Ne.symm hne)
    have hnhds : herbrandPhi p K E ⁻¹' Set.Ioi u ∈ 𝓝 (herbrandPsi p K E u) :=
      hcont.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds isOpen_Ioi hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let t₀ : ℝ := herbrandPsi p K E u - δ / 2
    have ht₀_ball : t₀ ∈ Metric.ball (herbrandPsi p K E u) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub : t₀ - herbrandPsi p K E u = -(δ / 2) := by dsimp only [t₀]; ring
      rw [hsub, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have ht₀_mem : t₀ ∈ S := le_of_lt (hball ht₀_ball)
    have hinf_le : herbrandPsi p K E u ≤ t₀ := csInf_le hS_bdd ht₀_mem
    dsimp only [t₀] at hinf_le
    linarith
  have hgc : ∀ u t : ℝ, u ≤ herbrandPhi p K E t ↔ herbrandPsi p K E u ≤ t := by
    intro u t
    constructor
    · intro h
      exact csInf_le (herbrandPhi_bddBelow_set p K E u) h
    · intro h
      rw [← hphi_psi u]
      exact (herbrandPhi_strictMono p K E).monotone h
  exact ⟨hcont, hphi_psi, hgc⟩

/-! ## Section 2: DVR Ramification Helpers and Serre's Coset Formula -/

lemma adjoin_eq_top_of_tower {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    {α : T} (hα : Algebra.adjoin R {α} = ⊤) : Algebra.adjoin S {α} = ⊤ := by
  have hle : Algebra.adjoin R {α} ≤ (Algebra.adjoin S {α}).restrictScalars R := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    change α ∈ Algebra.adjoin S {α}
    exact Algebra.subset_adjoin (Set.mem_singleton α)
  ext x
  simp only [Algebra.mem_top, iff_true]
  exact hle (hα ▸ Algebra.mem_top)

/-- Monogenicity simplifies membership in `lowerRamificationGroup A B j` to the single generator. -/
private lemma mem_lowerRamificationGroup_iff_sub_mem {A B : Type*}
    [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [Algebra.IsAlgebraic A B]
    {γ : normRingOfIntegers B} (hγ : Algebra.adjoin (normRingOfIntegers A) {γ} = ⊤)
    (σ : B ≃ₐ[A] B) (j : ℕ) :
    σ ∈ lowerRamificationGroup A B j ↔
      galRingEquiv σ γ - γ ∈ IsLocalRing.maximalIdeal (normRingOfIntegers B) ^ (j + 1) := by
  constructor
  · intro hσ; exact hσ γ
  · intro hγ_mem x
    let I := IsLocalRing.maximalIdeal (normRingOfIntegers B) ^ (j + 1)
    let S : Subalgebra (normRingOfIntegers A) (normRingOfIntegers B) :=
      { carrier := { y | galRingEquiv σ y - y ∈ I }
        zero_mem' := by simp [I]
        one_mem' := by simp [I]
        add_mem' := fun {y z} hy hz => by
          change galRingEquiv σ (y + z) - (y + z) ∈ I
          have heq : galRingEquiv σ (y + z) - (y + z) =
              (galRingEquiv σ y - y) + (galRingEquiv σ z - z) := by
            rw [map_add]; ring
          rw [heq]
          exact Ideal.add_mem I hy hz
        mul_mem' := fun {y z} hy hz => by
          change galRingEquiv σ (y * z) - y * z ∈ I
          have heq : galRingEquiv σ (y * z) - y * z =
              (galRingEquiv σ y - y) * galRingEquiv σ z + y * (galRingEquiv σ z - z) := by
            rw [map_mul]; ring
          rw [heq]
          exact Ideal.add_mem I (Ideal.mul_mem_right _ I hy) (Ideal.mul_mem_left I _ hz)
        algebraMap_mem' := fun r => by
          change galRingEquiv σ (algebraMap (normRingOfIntegers A) (normRingOfIntegers B) r) -
              algebraMap (normRingOfIntegers A) (normRingOfIntegers B) r ∈ I
          have hfix : galRingEquiv σ (algebraMap (normRingOfIntegers A) (normRingOfIntegers B) r) =
              algebraMap (normRingOfIntegers A) (normRingOfIntegers B) r := by
            apply Subtype.ext
            change σ (algebraMap A B (r : A)) = algebraMap A B (r : A)
            exact σ.commutes (r : A)
          rw [hfix, sub_self]
          exact zero_mem I }
    have hsub : Algebra.adjoin (normRingOfIntegers A) {γ} ≤ S := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hγ_mem
    exact hsub (hγ ▸ Algebra.mem_top)

/-- A nontrivial automorphism moves any ring-of-integers generator `γ`. -/
private lemma galRingEquiv_sub_ne_zero_of_ne_one {A B : Type*}
    [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [Algebra.IsAlgebraic A B]
    {γ : normRingOfIntegers B} (hγ : Algebra.adjoin (normRingOfIntegers A) {γ} = ⊤)
    {σ : B ≃ₐ[A] B} (hσ : σ ≠ 1) :
    galRingEquiv σ γ - γ ≠ 0 := by
  intro h0
  have hγ_fix : galRingEquiv σ γ = γ := sub_eq_zero.mp h0
  let S : Subalgebra (normRingOfIntegers A) (normRingOfIntegers B) :=
    { carrier := { y | galRingEquiv σ y = y }
      zero_mem' := map_zero _
      one_mem' := map_one _
      add_mem' := fun {y z} hy hz => by
        change galRingEquiv σ (y + z) = y + z
        change galRingEquiv σ y = y at hy
        change galRingEquiv σ z = z at hz
        rw [map_add, hy, hz]
      mul_mem' := fun {y z} hy hz => by
        change galRingEquiv σ (y * z) = y * z
        change galRingEquiv σ y = y at hy
        change galRingEquiv σ z = z at hz
        rw [map_mul, hy, hz]
      algebraMap_mem' := fun r => by
        apply Subtype.ext
        change σ (algebraMap A B (r : A)) = algebraMap A B (r : A)
        exact σ.commutes (r : A) }
  have hsub : Algebra.adjoin (normRingOfIntegers A) {γ} ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hγ_fix
  have hfix_ring : ∀ x : normRingOfIntegers B, σ (x : B) = (x : B) := fun x =>
    congrArg Subtype.val (hsub (hγ ▸ Algebra.mem_top : x ∈ _))
  apply hσ
  ext z
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := normRingOfIntegers B) z
  rw [← hab]
  change σ ((a : B) / (b : B)) = (a : B) / (b : B)
  rw [map_div₀, hfix_ring a, hfix_ring b]

/-- Any abstract lower-ramification valuation function sends `1` to `⊤`. -/
lemma ramificationFun_one_eq_top {A B : Type*}
    [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [Algebra.IsAlgebraic A B]
    {iBA : (B ≃ₐ[A] B) → WithTop ℕ}
    (hiBA : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup A B j ↔ (j + 1 : WithTop ℕ) ≤ iBA σ) :
    iBA 1 = ⊤ := by
  cases h : iBA 1 with
  | top => rfl
  | coe n =>
    have hmem : (n + 1 : WithTop ℕ) ≤ (n : WithTop ℕ) := by
      have := (hiBA 1 n).mp (Subgroup.one_mem _)
      rwa [h] at this
    have hle : n + 1 ≤ n := by exact_mod_cast hmem
    omega

private lemma ramificationFun_eq_idealValDVR {A B : Type*}
    [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [Algebra.IsAlgebraic A B]
    [IsDiscreteValuationRing (normRingOfIntegers B)]
    {γ : normRingOfIntegers B} (hγ : Algebra.adjoin (normRingOfIntegers A) {γ} = ⊤)
    {iBA : (B ≃ₐ[A] B) → WithTop ℕ}
    (hiBA : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup A B j ↔ (j + 1 : WithTop ℕ) ≤ iBA σ)
    {σ : B ≃ₐ[A] B} (hσ : σ ≠ 1) :
    iBA σ = (idealValDVR (normRingOfIntegers B) (Ideal.span {galRingEquiv σ γ - γ})
      (Ideal.span_singleton_eq_bot.not.mpr (galRingEquiv_sub_ne_zero_of_ne_one hγ hσ)) :
      WithTop ℕ) := by
  let d := galRingEquiv σ γ - γ
  have hd : d ≠ 0 := galRingEquiv_sub_ne_zero_of_ne_one hγ hσ
  have hI : Ideal.span {d} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hd
  let k := idealValDVR (normRingOfIntegers B) (Ideal.span {d}) hI
  have hk : IsLocalRing.maximalIdeal (normRingOfIntegers B) ^ k = Ideal.span {d} :=
    maximalIdeal_pow_idealValDVR (Ideal.span {d}) hI
  have hiff : ∀ j : ℕ, (j + 1 : WithTop ℕ) ≤ iBA σ ↔ j + 1 ≤ k := fun j => by
    rw [← hiBA σ j, mem_lowerRamificationGroup_iff_sub_mem hγ σ j,
      ← Ideal.span_singleton_le_iff_mem, ← hk, maximalIdeal_pow_le_pow_iff]
  cases hi : iBA σ with
  | top =>
    have hle : k + 1 ≤ k := (hiff k).mp (by rw [hi]; exact le_top)
    omega
  | coe n =>
    have hnk : n ≤ k := by
      cases n with
      | zero => exact Nat.zero_le k
      | succ m => exact (hiff m).mp (by rw [hi]; exact_mod_cast le_rfl)
    have hkn : k ≤ n := by
      cases hk_eq : k with
      | zero => exact Nat.zero_le n
      | succ m =>
        have hle : (m + 1 : WithTop ℕ) ≤ (n : WithTop ℕ) := by
          have := (hiff m).mpr (by rw [hk_eq])
          rwa [hi] at this
        exact_mod_cast hle
    exact congrArg Nat.cast (le_antisymm hnk hkn)

private lemma ideal_span_singleton_prod {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R) :
    Ideal.span {∏ i ∈ s, f i} = ∏ i ∈ s, Ideal.span {f i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, Ideal.span_singleton_mul_span_singleton]

private lemma ideal_map_maximalIdeal_of_padicExt (p : ℕ) [Fact p.Prime]
    {A B : Type*} [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedAlgebra ℚ_[p] A] [FiniteDimensional ℚ_[p] A]
    [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [FiniteDimensional A B] [IsGalois A B] :
    Ideal.map (algebraMap (normRingOfIntegers A) (normRingOfIntegers B))
        (IsLocalRing.maximalIdeal (normRingOfIntegers A)) =
      IsLocalRing.maximalIdeal (normRingOfIntegers B) ^
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers B))
          (normRingOfIntegers A) := by
  have _ : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ_[p] A).injective
  have hDVR_A : IsDiscreteValuationRing (normRingOfIntegers A) := (localFieldData_of_padicExt p A).1
  have _ : IsDiscreteValuationRing (normRingOfIntegers A) := hDVR_A
  have _ : IsDiscreteValuationRing (normRingOfIntegers B) :=
    normRingOfIntegers_isDiscreteValuationRing hDVR_A
  have hDed_A : IsDedekindDomain (normRingOfIntegers A) :=
    isDedekindDomain_of_isDiscreteValuationRing_aux (normRingOfIntegers A)
  have _ : Module.Finite (normRingOfIntegers A) (normRingOfIntegers B) :=
    normRingOfIntegers_module_finite hDed_A
  have _ : IsIntegralClosure (normRingOfIntegers B) (normRingOfIntegers A) B :=
    normRingOfIntegers_isIntegralClosure
  have _ : Module.Free (normRingOfIntegers A) (normRingOfIntegers B) :=
    Module.free_of_finite_type_torsion_free'
  have _ : Module.Flat (normRingOfIntegers A) (normRingOfIntegers B) := Module.Flat.of_free
  exact ideal_map_maximalIdeal_eq_pow_ramificationIdx (normRingOfIntegers A) A
    (normRingOfIntegers B) B

lemma restrictNormal_restrictScalars_eq_one
    {K L' M : Type*} [Field K] [Field L'] [Field M]
    [Algebra K L'] [Algebra K M] [Algebra L' M] [IsScalarTower K L' M] [Normal K L']
    (τ : M ≃ₐ[L'] M) :
    AlgEquiv.restrictNormalHom L' (AlgEquiv.restrictScalars K τ) = 1 := by
  ext x
  apply (algebraMap L' M).injective
  have hc := AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars K τ) L' x
  change algebraMap L' M ((AlgEquiv.restrictScalars K τ).restrictNormal L' x) = algebraMap L' M x
  rw [hc]
  exact τ.commutes x

/-- Galois descent of `∏ τ : Gal(M/L'), (X - τ α)` to a monic polynomial in `𝒪_{L'}[X]`
matching `minpoly L' α` over `L'`. -/
private lemma serre_minpoly_descent
    {L' : Type*} [NontriviallyNormedField L'] [IsUltrametricDist L'] [CompleteSpace L']
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M]
    [NormedAlgebra L' M] [FiniteDimensional L' M] [IsGalois L' M]
    {α : normRingOfIntegers M} (hα_L : Algebra.adjoin (normRingOfIntegers L') {α} = ⊤) :
    ∃ F_O : (normRingOfIntegers L')[X],
      F_O.Monic ∧
      F_O.map (algebraMap (normRingOfIntegers L') (normRingOfIntegers M)) =
        ∏ τ : M ≃ₐ[L'] M, (Polynomial.X - Polynomial.C (galRingEquiv τ α)) ∧
      F_O.map (algebraMap (normRingOfIntegers L') L') = minpoly L' (α : M) := by
  classical
  let ι_LM : normRingOfIntegers L' →+* normRingOfIntegers M :=
    algebraMap (normRingOfIntegers L') (normRingOfIntegers M)
  let F_OM : (normRingOfIntegers M)[X] :=
    ∏ τ : M ≃ₐ[L'] M, (Polynomial.X - Polynomial.C (galRingEquiv τ α))
  have hF_OM_monic : F_OM.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  let F_M : M[X] := F_OM.map (algebraMap (normRingOfIntegers M) M)
  have hF_M_prod : F_M = ∏ τ : M ≃ₐ[L'] M, (Polynomial.X - Polynomial.C (τ (α : M))) := by
    simp only [F_M, F_OM, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    rfl
  have hF_M_inv : ∀ ρ : M ≃ₐ[L'] M, F_M.map ρ.toRingHom = F_M := fun ρ => by
    rw [hF_M_prod, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Fintype.prod_equiv (Equiv.mulLeft ρ) _ _ fun τ => by simp [AlgEquiv.mul_apply]
  have hF_OM_coeff_lift : ∀ j : ℕ, ∃ c : normRingOfIntegers L', ι_LM c = F_OM.coeff j := by
    intro j
    have hfix : ∀ ρ : M ≃ₐ[L'] M, ρ (F_M.coeff j) = F_M.coeff j := fun ρ => by
      simpa [Polynomial.coeff_map] using congrArg (fun P : M[X] => P.coeff j) (hF_M_inv ρ)
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L') (E := M) _).mpr hfix
    have hc_mem : c ∈ normRingOfIntegers L' := by
      rw [mem_normRingOfIntegers_iff, ← norm_algebraMap' M c, hc]
      have hcoeff : F_M.coeff j = ((F_OM.coeff j : normRingOfIntegers M) : M) :=
        Polynomial.coeff_map _ _
      rw [hcoeff]
      exact mem_normRingOfIntegers_iff.mp (F_OM.coeff j).2
    refine ⟨⟨c, hc_mem⟩, Subtype.ext ?_⟩
    change algebraMap L' M c = ((F_OM.coeff j : normRingOfIntegers M) : M)
    rw [hc]; exact Polynomial.coeff_map _ _
  let F_O : (normRingOfIntegers L')[X] :=
    ∑ j ∈ Finset.range (F_OM.natDegree + 1),
      Polynomial.monomial j (Classical.choose (hF_OM_coeff_lift j))
  have hF_O_map : F_O.map ι_LM = F_OM := by
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    by_cases hj : j ≤ F_OM.natDegree
    · rw [Finset.sum_eq_single j]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte]
        exact Classical.choose_spec (hF_OM_coeff_lift j)
      · intro k _ hkj; rw [Polynomial.coeff_monomial, ite_eq_right hkj]
      · intro hj'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj'
    · rw [Finset.sum_eq_zero, map_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)).symm
      · intro k hk
        have hkd : k ≤ F_OM.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkj : k ≠ j := fun h => hj (h ▸ hkd)
        rw [Polynomial.coeff_monomial, ite_eq_right hkj]
  have hinj := algebraMap_normRingOfIntegers_injective (M := L') (L := M)
  have hF_O_deg_eq : F_O.natDegree = F_OM.natDegree := by
    rw [← hF_O_map, Polynomial.natDegree_map_eq_of_injective hinj]
  have hF_O_monic : F_O.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    apply hinj
    rw [map_one, ← Polynomial.coeff_map, hF_O_map, hF_O_deg_eq]
    exact hF_OM_monic.leadingCoeff
  have hF_O_deg : F_O.natDegree = Module.finrank L' M := by
    have hdeg2 : F_OM.natDegree = Fintype.card (M ≃ₐ[L'] M) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    rw [hF_O_deg_eq, hdeg2, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  refine ⟨F_O, hF_O_monic, hF_O_map, ?_⟩
  let F_L : L'[X] := F_O.map (algebraMap (normRingOfIntegers L') L')
  have hF_L_monic : F_L.Monic := hF_O_monic.map _
  have hF_L_mapM : F_L.map (algebraMap L' M) = F_M := by
    dsimp only [F_L, F_M]
    rw [Polynomial.map_map, ← hF_O_map, Polynomial.map_map]
    congr 1
  have hF_L_aeval : Polynomial.aeval (α : M) F_L = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hF_L_mapM, hF_M_prod,
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : M ≃ₐ[L'] M)) (by simp)
  have hadj_top : IntermediateField.adjoin L' {(α : M)} = ⊤ := by
    ext z
    simp only [IntermediateField.mem_top, iff_true]
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := normRingOfIntegers M) z
    have hmem_ring : ∀ x : normRingOfIntegers M,
        (x : M) ∈ IntermediateField.adjoin L' {(α : M)} := by
      intro x
      have hx : x ∈ (Polynomial.aeval (R := normRingOfIntegers L') α).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval (normRingOfIntegers L') α, hα_L]
        exact Algebra.mem_top
      obtain ⟨P, hP⟩ := hx
      change Polynomial.aeval α P = x at hP
      have hval : ((Polynomial.aeval α P : normRingOfIntegers M) : M) =
          Polynomial.aeval (α : M) (P.map (algebraMap (normRingOfIntegers L') L')) := by
        change algebraMap (normRingOfIntegers M) M (Polynomial.aeval α P) = _
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
        congr 1
      rw [← hP, hval, Polynomial.aeval_eq_sum_range]
      simp_rw [Algebra.smul_def]
      exact sum_mem fun i _ => mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (IntermediateField.subset_adjoin L' {(α : M)} (Set.mem_singleton _)) i)
    rw [← hab]
    exact div_mem (hmem_ring a) (hmem_ring b)
  have hdeg_min : (minpoly L' (α : M)).natDegree = F_L.natDegree := by
    have h1 := IntermediateField.adjoin.finrank (K := L') (Algebra.IsIntegral.isIntegral (α : M))
    rw [hadj_top, IntermediateField.topEquiv.toLinearEquiv.finrank_eq] at h1
    rw [← h1, ← hF_O_deg]
    exact (Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective (normRingOfIntegers L') L') F_O).symm
  obtain ⟨r, hr⟩ := minpoly.dvd L' (α : M) hF_L_aeval
  have hr0 : r ≠ 0 := fun h0 => hF_L_monic.ne_zero (by rw [hr, h0, mul_zero])
  have hmin_monic : (minpoly L' (α : M)).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral (α : M))
  have hr_deg : r.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul hmin_monic.ne_zero hr0
    rw [← hr, hdeg_min] at hmul_deg; omega
  have hr_eq_C : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
  have hr_lc : r.coeff 0 = 1 := by
    have hlc : F_L.leadingCoeff = (minpoly L' (α : M)).leadingCoeff * r.leadingCoeff := by
      rw [hr, Polynomial.leadingCoeff_mul]
    rw [hF_L_monic.leadingCoeff, hmin_monic.leadingCoeff, one_mul,
      Polynomial.leadingCoeff, hr_deg] at hlc
    exact hlc.symm
  change F_L = minpoly L' (α : M)
  rw [hr, hr_eq_C, hr_lc, map_one, mul_one]

/-- Serre's coset valuation sum formula (Part 3 of `serre_coset_ramification_formula`). -/
private lemma serre_coset_sum_formula
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {L' : Type*} [NontriviallyNormedField L'] [IsUltrametricDist L'] [CompleteSpace L']
    [NormedAlgebra K L'] [FiniteDimensional K L'] [IsGalois K L']
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [NormedAlgebra K M] [NormedAlgebra L' M] [IsScalarTower K L' M]
    [FiniteDimensional K M] [FiniteDimensional L' M] [IsGalois K M] [IsGalois L' M]
    [IsDiscreteValuationRing (normRingOfIntegers L')]
    [IsDiscreteValuationRing (normRingOfIntegers M)]
    (hm_LM : Ideal.map (algebraMap (normRingOfIntegers L') (normRingOfIntegers M))
        (IsLocalRing.maximalIdeal (normRingOfIntegers L')) =
      IsLocalRing.maximalIdeal (normRingOfIntegers M) ^
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
          (normRingOfIntegers L'))
    {α : normRingOfIntegers M} (hα_K : Algebra.adjoin (normRingOfIntegers K) {α} = ⊤)
    {β : normRingOfIntegers L'} (hβ_K : Algebra.adjoin (normRingOfIntegers K) {β} = ⊤)
    {F_O : (normRingOfIntegers L')[X]} (hF_O_monic : F_O.Monic)
    (hF_O_map : F_O.map (algebraMap (normRingOfIntegers L') (normRingOfIntegers M)) =
      ∏ τ : M ≃ₐ[L'] M, (Polynomial.X - Polynomial.C (galRingEquiv τ α)))
    (hF_L_eq_minpoly : F_O.map (algebraMap (normRingOfIntegers L') L') = minpoly L' (α : M))
    {iMK : (M ≃ₐ[K] M) → WithTop ℕ} {iLK : (L' ≃ₐ[K] L') → WithTop ℕ}
    (hiMK : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup K M j ↔ (j + 1 : WithTop ℕ) ≤ iMK σ)
    (hiLK : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup K L' j ↔ (j + 1 : WithTop ℕ) ≤ iLK σ)
    (σbar : L' ≃ₐ[K] L') (σ : M ≃ₐ[K] M)
    (hσbar : σbar ≠ 1) (hσ_res : AlgEquiv.restrictNormalHom L' σ = σbar) :
    (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
      (normRingOfIntegers L') : WithTop ℕ) * iLK σbar =
      ∑ τ : M ≃ₐ[L'] M, iMK (σ * AlgEquiv.restrictScalars K τ) := by
  classical
  let ι_LM : normRingOfIntegers L' →+* normRingOfIntegers M :=
    algebraMap (normRingOfIntegers L') (normRingOfIntegers M)
  let σ_O : normRingOfIntegers M →+* normRingOfIntegers M := (galRingEquiv σ).toRingHom
  let σbar_O : normRingOfIntegers L' →+* normRingOfIntegers L' := (galRingEquiv σbar).toRingHom
  have hcomm_σ : σ_O.comp ι_LM = ι_LM.comp σbar_O := by
    apply RingHom.ext; intro x; apply Subtype.ext
    have hc := AlgEquiv.restrictNormal_commutes σ L' (x : L')
    change σ (algebraMap L' M (x : L')) = algebraMap L' M (σbar (x : L'))
    rw [← hσ_res]; exact hc.symm
  let a : normRingOfIntegers M := ι_LM (galRingEquiv σbar β - β)
  let P_prod : normRingOfIntegers M :=
    ∏ τ : M ≃ₐ[L'] M, (galRingEquiv (σ * AlgEquiv.restrictScalars K τ) α - α)
  have heval_Fσ : (F_O.map (σ_O.comp ι_LM)).eval α =
      ((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) * P_prod := by
    rw [← Polynomial.map_map, hF_O_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hterm : ∀ τ : M ≃ₐ[L'] M,
        α - σ_O (galRingEquiv τ α) =
          (-1 : normRingOfIntegers M) *
            (galRingEquiv (σ * AlgEquiv.restrictScalars K τ) α - α) := fun τ => by
      have heq : σ_O (galRingEquiv τ α) = galRingEquiv (σ * AlgEquiv.restrictScalars K τ) α := by
        apply Subtype.ext; rfl
      rw [heq]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rfl
  -- Divisibility 1: `a ∣ P_prod`
  have hdvd1 : a ∣ P_prod := by
    have hcoeff_dvd : ∀ j : ℕ, a ∣ (F_O.map (σ_O.comp ι_LM) - F_O.map ι_LM).coeff j := by
      intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_map, hcomm_σ,
        RingHom.comp_apply, ← map_sub]
      have hmem_β : F_O.coeff j ∈ (Polynomial.aeval (R := normRingOfIntegers K) β).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval (normRingOfIntegers K) β, hβ_K]
        exact Algebra.mem_top
      obtain ⟨pj, hpj⟩ := hmem_β
      change Polynomial.aeval β pj = F_O.coeff j at hpj
      let pj' : (normRingOfIntegers L')[X] :=
        pj.map (algebraMap (normRingOfIntegers K) (normRingOfIntegers L'))
      have hpj_eval : pj'.eval β = F_O.coeff j := by
        rw [← hpj, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hpj_σ : pj'.eval (galRingEquiv σbar β) = σbar_O (F_O.coeff j) := by
        rw [← hpj, Polynomial.aeval_def, Polynomial.hom_eval₂]
        dsimp only [pj']
        rw [← Polynomial.eval₂_eq_eval_map]
        congr 1
        apply RingHom.ext; intro r; apply Subtype.ext
        change algebraMap K L' (r : K) = σbar (algebraMap K L' (r : K))
        exact (σbar.commutes (r : K)).symm
      have hd : galRingEquiv σbar β - β ∣ σbar_O (F_O.coeff j) - F_O.coeff j := by
        rw [← hpj_σ, ← hpj_eval]
        exact Polynomial.sub_dvd_eval_sub (galRingEquiv σbar β) β pj'
      exact map_dvd ι_LM hd
    have heval_dvd : a ∣ (F_O.map (σ_O.comp ι_LM) - F_O.map ι_LM).eval α := by
      rw [Polynomial.eval_eq_sum_range]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hcoeff_dvd j) _
    have hF_eval0 : (F_O.map ι_LM).eval α = 0 := by
      rw [hF_O_map]
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : M ≃ₐ[L'] M)) (by
        have h1 : galRingEquiv (1 : M ≃ₐ[L'] M) α = α := Subtype.ext rfl
        rw [h1, sub_self])
    rw [Polynomial.eval_sub, hF_eval0, sub_zero, heval_Fσ] at heval_dvd
    obtain ⟨c, hc⟩ := heval_dvd
    refine ⟨((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) * c, ?_⟩
    have hsq : ((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) *
        ((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc P_prod = 1 * P_prod := (one_mul _).symm
      _ = ((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) *
            (((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) * P_prod) := by
          rw [← mul_assoc, hsq]
      _ = ((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) * (a * c) := by rw [hc]
      _ = a * (((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) * c) := by ring
  -- Divisibility 2: `P_prod ∣ a`
  have hdvd2 : P_prod ∣ a := by
    have hβ_in : ι_LM β ∈ (Polynomial.aeval (R := normRingOfIntegers K) α).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval (normRingOfIntegers K) α, hα_K]
      exact Algebra.mem_top
    obtain ⟨g, hg⟩ := hβ_in
    change Polynomial.aeval α g = ι_LM β at hg
    let H_O : (normRingOfIntegers L')[X] :=
      g.map (algebraMap (normRingOfIntegers K) (normRingOfIntegers L')) - Polynomial.C β
    let H_L : L'[X] := H_O.map (algebraMap (normRingOfIntegers L') L')
    have hH_L_eval : Polynomial.aeval (α : M) H_L = 0 := by
      have hg_map : Polynomial.aeval (α : M)
          ((g.map (algebraMap (normRingOfIntegers K) (normRingOfIntegers L'))).map
            (algebraMap (normRingOfIntegers L') L')) =
          ((Polynomial.aeval α g : normRingOfIntegers M) : M) := by
        change _ = algebraMap (normRingOfIntegers M) M (Polynomial.aeval α g)
        rw [Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map,
          Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        apply RingHom.ext; intro r
        change algebraMap L' M (algebraMap K L' (r : K)) = algebraMap K M (r : K)
        exact (IsScalarTower.algebraMap_apply K L' M (r : K)).symm
      simp only [H_L, H_O, Polynomial.map_sub, Polynomial.map_C, map_sub, hg_map, hg,
        Polynomial.aeval_C]
      exact sub_self _
    have hF_dvd_H_L : F_O.map (algebraMap (normRingOfIntegers L') L') ∣ H_L := by
      rw [hF_L_eq_minpoly]; exact minpoly.dvd L' (α : M) hH_L_eval
    have hmod0 : H_O %ₘ F_O = 0 := by
      apply Polynomial.map_injective (algebraMap (normRingOfIntegers L') L')
        (IsFractionRing.injective (normRingOfIntegers L') L')
      rw [Polynomial.map_modByMonic _ hF_O_monic, Polynomial.map_zero]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hF_O_monic.map _)).mpr hF_dvd_H_L
    obtain ⟨Q, hQ⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hF_O_monic).mp hmod0
    have hmap_comp : (σ_O.comp ι_LM).comp
        (algebraMap (normRingOfIntegers K) (normRingOfIntegers L')) =
        algebraMap (normRingOfIntegers K) (normRingOfIntegers M) := by
      apply RingHom.ext; intro r; apply Subtype.ext
      change σ (algebraMap L' M (algebraMap K L' (r : K))) = algebraMap K M (r : K)
      rw [← IsScalarTower.algebraMap_apply K L' M (r : K)]
      exact σ.commutes (r : K)
    have hH_eval : (H_O.map (σ_O.comp ι_LM)).eval α = -a := by
      simp only [H_O, Polynomial.map_sub, Polynomial.map_map, hmap_comp, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_C]
      have hg_ev : (g.map (algebraMap (normRingOfIntegers K) (normRingOfIntegers M))).eval α =
          ι_LM β := by
        rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, hg]
      rw [hg_ev, hcomm_σ, RingHom.comp_apply]
      change ι_LM β - ι_LM (galRingEquiv σbar β) = -(ι_LM (galRingEquiv σbar β - β))
      rw [map_sub]; ring
    have heval_eq : -a =
        ((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) * P_prod *
          (Q.map (σ_O.comp ι_LM)).eval α := by
      rw [← hH_eval, hQ, Polynomial.map_mul, Polynomial.eval_mul, heval_Fσ]
    refine ⟨-((-1 : normRingOfIntegers M) ^ Fintype.card (M ≃ₐ[L'] M)) *
      (Q.map (σ_O.comp ι_LM)).eval α, ?_⟩
    have ha_eq := congrArg Neg.neg heval_eq
    rw [neg_neg] at ha_eq; rw [ha_eq]; ring
  -- Equate DVR ideals
  have hspan_eq : Ideal.span {a} = Ideal.span {P_prod} :=
    le_antisymm (Ideal.span_singleton_le_span_singleton.mpr hdvd2)
      (Ideal.span_singleton_le_span_singleton.mpr hdvd1)
  have hI_bar : Ideal.span {galRingEquiv σbar β - β} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (galRingEquiv_sub_ne_zero_of_ne_one hβ_K hσbar)
  let k_bar := idealValDVR (normRingOfIntegers L') (Ideal.span {galRingEquiv σbar β - β}) hI_bar
  have hk_bar_eq : iLK σbar = (k_bar : WithTop ℕ) :=
    ramificationFun_eq_idealValDVR hβ_K hiLK hσbar
  have hτ_ne1 : ∀ τ : M ≃ₐ[L'] M, σ * AlgEquiv.restrictScalars K τ ≠ 1 := fun τ h => by
    have hres1 := congrArg (AlgEquiv.restrictNormalHom L') h
    rw [map_mul, hσ_res, restrictNormal_restrictScalars_eq_one τ, mul_one, map_one] at hres1
    exact hσbar hres1
  let k_τ : (M ≃ₐ[L'] M) → ℕ := fun τ =>
    idealValDVR (normRingOfIntegers M)
      (Ideal.span {galRingEquiv (σ * AlgEquiv.restrictScalars K τ) α - α})
      (Ideal.span_singleton_eq_bot.not.mpr (galRingEquiv_sub_ne_zero_of_ne_one hα_K (hτ_ne1 τ)))
  have hk_τ_eq : ∀ τ : M ≃ₐ[L'] M,
      iMK (σ * AlgEquiv.restrictScalars K τ) = (k_τ τ : WithTop ℕ) := fun τ =>
    ramificationFun_eq_idealValDVR hα_K hiMK (hτ_ne1 τ)
  have hLHS_ideal : Ideal.span {a} =
      IsLocalRing.maximalIdeal (normRingOfIntegers M) ^
        (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
          (normRingOfIntegers L') * k_bar) := by
    have h1 : Ideal.span {a} = Ideal.map ι_LM (Ideal.span {galRingEquiv σbar β - β}) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [h1, ← maximalIdeal_pow_idealValDVR (Ideal.span {galRingEquiv σbar β - β}) hI_bar,
      Ideal.map_pow, hm_LM, ← pow_mul]
  have hRHS_ideal : Ideal.span {P_prod} =
      IsLocalRing.maximalIdeal (normRingOfIntegers M) ^ (∑ τ : M ≃ₐ[L'] M, k_τ τ) := by
    dsimp only [P_prod]
    rw [ideal_span_singleton_prod]
    have hfac : ∀ τ : M ≃ₐ[L'] M,
        Ideal.span {galRingEquiv (σ * AlgEquiv.restrictScalars K τ) α - α} =
          IsLocalRing.maximalIdeal (normRingOfIntegers M) ^ k_τ τ := fun τ =>
      (maximalIdeal_pow_idealValDVR _ _).symm
    simp_rw [hfac]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  have hnat_eq :
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
        (normRingOfIntegers L') * k_bar = ∑ τ : M ≃ₐ[L'] M, k_τ τ :=
    maximalIdeal_pow_injective (hLHS_ideal.symm.trans (hspan_eq.trans hRHS_ideal))
  rw [hk_bar_eq]
  simp_rw [hk_τ_eq]
  rw [← Nat.cast_mul, hnat_eq, Nat.cast_sum]

/-- Coset-maximizer min identity (Part 4 of `serre_coset_ramification_formula`). -/
private lemma serre_coset_max_min
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {L' : Type*} [NontriviallyNormedField L'] [IsUltrametricDist L'] [CompleteSpace L']
    [NormedAlgebra K L'] [FiniteDimensional K L'] [IsGalois K L']
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [NormedAlgebra K M] [NormedAlgebra L' M] [IsScalarTower K L' M]
    [FiniteDimensional K M] [FiniteDimensional L' M] [IsGalois K M] [IsGalois L' M]
    [IsDiscreteValuationRing (normRingOfIntegers M)]
    {α : normRingOfIntegers M}
    (hα_K : Algebra.adjoin (normRingOfIntegers K) {α} = ⊤)
    (hα_L : Algebra.adjoin (normRingOfIntegers L') {α} = ⊤)
    {iMK : (M ≃ₐ[K] M) → WithTop ℕ} {iML : (M ≃ₐ[L'] M) → WithTop ℕ}
    (hiMK : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup K M j ↔ (j + 1 : WithTop ℕ) ≤ iMK σ)
    (hiML : ∀ τ (j : ℕ), τ ∈ lowerRamificationGroup L' M j ↔ (j + 1 : WithTop ℕ) ≤ iML τ)
    (σbar : L' ≃ₐ[K] L') (σ₀ : M ≃ₐ[K] M)
    (hσbar : σbar ≠ 1) (hσ₀_res : AlgEquiv.restrictNormalHom L' σ₀ = σbar)
    (hmax : ∀ τ : M ≃ₐ[L'] M, iMK (σ₀ * AlgEquiv.restrictScalars K τ) ≤ iMK σ₀)
    (τ : M ≃ₐ[L'] M) :
    iMK (σ₀ * AlgEquiv.restrictScalars K τ) = min (iML τ) (iMK σ₀) := by
  by_cases hτ : τ = 1
  · subst hτ
    have h1 : AlgEquiv.restrictScalars K (1 : M ≃ₐ[L'] M) = 1 := AlgEquiv.ext fun _ => rfl
    rw [h1, mul_one, ramificationFun_one_eq_top hiML, min_eq_right le_top]
  · have hσ₀_ne1 : σ₀ ≠ 1 := fun h => hσbar (by rw [← hσ₀_res, h, map_one])
    have hσ₀τ_ne1 : σ₀ * AlgEquiv.restrictScalars K τ ≠ 1 := fun h => by
      have hres1 := congrArg (AlgEquiv.restrictNormalHom L') h
      rw [map_mul, hσ₀_res, restrictNormal_restrictScalars_eq_one τ, mul_one, map_one] at hres1
      exact hσbar hres1
    let y := galRingEquiv σ₀ α - α
    let z := galRingEquiv τ α - α
    let w := galRingEquiv (σ₀ * AlgEquiv.restrictScalars K τ) α - α
    let k₀ := idealValDVR (normRingOfIntegers M) (Ideal.span {y})
      (Ideal.span_singleton_eq_bot.not.mpr (galRingEquiv_sub_ne_zero_of_ne_one hα_K hσ₀_ne1))
    let k_τ := idealValDVR (normRingOfIntegers M) (Ideal.span {z})
      (Ideal.span_singleton_eq_bot.not.mpr (galRingEquiv_sub_ne_zero_of_ne_one hα_L hτ))
    let k_c := idealValDVR (normRingOfIntegers M) (Ideal.span {w})
      (Ideal.span_singleton_eq_bot.not.mpr (galRingEquiv_sub_ne_zero_of_ne_one hα_K hσ₀τ_ne1))
    have hk₀ : iMK σ₀ = (k₀ : WithTop ℕ) := ramificationFun_eq_idealValDVR hα_K hiMK hσ₀_ne1
    have hk_τ : iML τ = (k_τ : WithTop ℕ) := ramificationFun_eq_idealValDVR hα_L hiML hτ
    have hk_c : iMK (σ₀ * AlgEquiv.restrictScalars K τ) = (k_c : WithTop ℕ) :=
      ramificationFun_eq_idealValDVR hα_K hiMK hσ₀τ_ne1
    have hmem_y : ∀ n : ℕ, y ∈ IsLocalRing.maximalIdeal (normRingOfIntegers M) ^ n ↔ n ≤ k₀ :=
      fun n => by
        rw [← Ideal.span_singleton_le_iff_mem, ← maximalIdeal_pow_idealValDVR (Ideal.span {y}) _,
          maximalIdeal_pow_le_pow_iff]
    have hmem_x : ∀ n : ℕ,
        galRingEquiv σ₀ z ∈ IsLocalRing.maximalIdeal (normRingOfIntegers M) ^ n ↔ n ≤ k_τ :=
      fun n => by
        rw [galRingEquiv_mem_maximalIdeal_pow_iff, ← Ideal.span_singleton_le_iff_mem,
          ← maximalIdeal_pow_idealValDVR (Ideal.span {z}) _, maximalIdeal_pow_le_pow_iff]
    have hmem_w : ∀ n : ℕ, w ∈ IsLocalRing.maximalIdeal (normRingOfIntegers M) ^ n ↔ n ≤ k_c :=
      fun n => by
        rw [← Ideal.span_singleton_le_iff_mem, ← maximalIdeal_pow_idealValDVR (Ideal.span {w}) _,
          maximalIdeal_pow_le_pow_iff]
    have hw_split : w = galRingEquiv σ₀ z + y := by
      apply Subtype.ext
      change σ₀ (τ (α : M)) - (α : M) = σ₀ (τ (α : M) - (α : M)) + (σ₀ (α : M) - (α : M))
      rw [map_sub]; ring
    have hkc_le_k0 : k_c ≤ k₀ := by
      have := hmax τ; rw [hk_c, hk₀] at this; exact_mod_cast this
    have hmin_le : min k_τ k₀ ≤ k_c := by
      rw [← hmem_w, hw_split]
      exact Ideal.add_mem _ ((hmem_x _).mpr (min_le_left _ _)) ((hmem_y _).mpr (min_le_right _ _))
    have hkc_le_min : k_c ≤ min k_τ k₀ := by
      apply le_min _ hkc_le_k0
      by_contra hgt
      have h1 : k_τ + 1 ≤ k_c := lt_of_not_ge hgt
      have h2 : k_τ + 1 ≤ k₀ := h1.trans hkc_le_k0
      have hx_mem : galRingEquiv σ₀ z ∈
          IsLocalRing.maximalIdeal (normRingOfIntegers M) ^ (k_τ + 1) := by
        rw [eq_sub_of_add_eq hw_split.symm]
        exact Ideal.sub_mem _ ((hmem_w _).mpr h1) ((hmem_y _).mpr h2)
      have hbad : k_τ + 1 ≤ k_τ := (hmem_x _).mp hx_mem
      omega
    have hnat_eq : k_c = min k_τ k₀ := le_antisymm hkc_le_min hmin_le
    rw [hk_c, hk_τ, hk₀, hnat_eq]; rfl

/-- **Serre's coset ramification formula and coset-maximizer identity** (Serre, *Local Fields*,
Ch. IV §1 Prop. 3 & §3 Lemma 3). -/
theorem serre_coset_ramification_formula (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L' : Type*} [NontriviallyNormedField L'] [IsUltrametricDist L'] [CompleteSpace L']
    [NormedAlgebra K L'] [FiniteDimensional K L'] [IsGalois K L']
    [NormedAlgebra ℚ_[p] L'] [FiniteDimensional ℚ_[p] L']
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [NormedAlgebra K M] [NormedAlgebra L' M] [IsScalarTower K L' M]
    [FiniteDimensional K M] [FiniteDimensional L' M] [IsGalois K M] [IsGalois L' M]
    (hmono_M : ∃ α : normRingOfIntegers M, Algebra.adjoin (normRingOfIntegers K) {α} = ⊤)
    (hmono_L : ∃ β : normRingOfIntegers L', Algebra.adjoin (normRingOfIntegers K) {β} = ⊤)
    (iMK : (M ≃ₐ[K] M) → WithTop ℕ)
    (iLK : (L' ≃ₐ[K] L') → WithTop ℕ)
    (iML : (M ≃ₐ[L'] M) → WithTop ℕ)
    (hiMK : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup K M j ↔ (j + 1 : WithTop ℕ) ≤ iMK σ)
    (hiLK : ∀ σ (j : ℕ), σ ∈ lowerRamificationGroup K L' j ↔ (j + 1 : WithTop ℕ) ≤ iLK σ)
    (hiML : ∀ τ (j : ℕ), τ ∈ lowerRamificationGroup L' M j ↔ (j + 1 : WithTop ℕ) ≤ iML τ) :
    (Nat.card (lowerRamificationGroup K M 0) =
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
          (normRingOfIntegers K) ∧
      Nat.card (lowerRamificationGroup K L' 0) =
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers L'))
          (normRingOfIntegers K) ∧
      Nat.card (lowerRamificationGroup L' M 0) =
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
          (normRingOfIntegers L') ∧
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
          (normRingOfIntegers K) =
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers L'))
          (normRingOfIntegers K) *
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
          (normRingOfIntegers L')) ∧
    (∀ τ : M ≃ₐ[L'] M, iMK (AlgEquiv.restrictScalars K τ) = iML τ) ∧
    (∀ (σbar : L' ≃ₐ[K] L') (σ : M ≃ₐ[K] M), σbar ≠ 1 → AlgEquiv.restrictNormalHom L' σ = σbar →
      (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
        (normRingOfIntegers L') : WithTop ℕ) * iLK σbar =
        ∑ τ : M ≃ₐ[L'] M, iMK (σ * AlgEquiv.restrictScalars K τ)) ∧
    (∀ (σbar : L' ≃ₐ[K] L') (σ₀ : M ≃ₐ[K] M), σbar ≠ 1 → AlgEquiv.restrictNormalHom L' σ₀ = σbar →
      (∀ τ : M ≃ₐ[L'] M, iMK (σ₀ * AlgEquiv.restrictScalars K τ) ≤ iMK σ₀) →
      ∀ τ : M ≃ₐ[L'] M, iMK (σ₀ * AlgEquiv.restrictScalars K τ) = min (iML τ) (iMK σ₀)) := by
  have hCharK : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hDVR_K : IsDiscreteValuationRing (normRingOfIntegers K) := (localFieldData_of_padicExt p K).1
  have _ : IsDiscreteValuationRing (normRingOfIntegers K) := hDVR_K
  have _ : IsDiscreteValuationRing (normRingOfIntegers L') := (localFieldData_of_padicExt p L').1
  have _ : IsDiscreteValuationRing (normRingOfIntegers M) :=
    @normRingOfIntegers_isDiscreteValuationRing K M _ _ inferInstance hCharK _ _ _ _ hDVR_K
  have hcard_MK := card_lowerRamificationGroup_zero_eq_ramificationIdx_norm p (M := K) (L := M)
  have hcard_LK := card_lowerRamificationGroup_zero_eq_ramificationIdx_norm p (M := K) (L := L')
  have hcard_ML := card_lowerRamificationGroup_zero_eq_ramificationIdx_norm p (M := L') (L := M)
  have hm_KL := ideal_map_maximalIdeal_of_padicExt p (A := K) (B := L')
  have hm_LM := ideal_map_maximalIdeal_of_padicExt p (A := L') (B := M)
  have hm_KM := ideal_map_maximalIdeal_of_padicExt p (A := K) (B := M)
  have he_mul :
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
          (normRingOfIntegers K) =
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers L'))
          (normRingOfIntegers K) *
        Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers M))
          (normRingOfIntegers L') := by
    apply maximalIdeal_pow_injective (R := normRingOfIntegers M)
    rw [← hm_KM,
      IsScalarTower.algebraMap_eq (normRingOfIntegers K) (normRingOfIntegers L')
        (normRingOfIntegers M),
      ← Ideal.map_map, hm_KL, Ideal.map_pow, hm_LM, ← pow_mul, mul_comm]
  obtain ⟨α, hα_K⟩ := hmono_M
  obtain ⟨β, hβ_K⟩ := hmono_L
  have hα_L : Algebra.adjoin (normRingOfIntegers L') {α} = ⊤ :=
    adjoin_eq_top_of_tower hα_K
  have hi_incl : ∀ τ : M ≃ₐ[L'] M, iMK (AlgEquiv.restrictScalars K τ) = iML τ := by
    intro τ
    by_cases hτ : τ = 1
    · subst hτ
      have h1 : AlgEquiv.restrictScalars K (1 : M ≃ₐ[L'] M) = 1 := AlgEquiv.ext fun _ => rfl
      rw [h1, ramificationFun_one_eq_top hiMK, ramificationFun_one_eq_top hiML]
    · have hτK : AlgEquiv.restrictScalars K τ ≠ 1 := fun h =>
        hτ (AlgEquiv.ext fun x => congrArg (fun f : M ≃ₐ[K] M => f x) h)
      rw [ramificationFun_eq_idealValDVR hα_K hiMK hτK,
        ramificationFun_eq_idealValDVR hα_L hiML hτ]
      refine congrArg Nat.cast (idealValDVR_eq_of_eq _ _ ?_)
      have hsub : galRingEquiv (AlgEquiv.restrictScalars K τ) α - α = galRingEquiv τ α - α := by
        apply Subtype.ext; rfl
      rw [hsub]
  obtain ⟨F_O, hF_O_monic, hF_O_map, hF_L_eq_minpoly⟩ := serre_minpoly_descent hα_L
  exact ⟨⟨hcard_MK, hcard_LK, hcard_ML, he_mul⟩, hi_incl,
    fun σbar σ hσbar hσ_res => serre_coset_sum_formula hm_LM hα_K hβ_K
      hF_O_monic hF_O_map hF_L_eq_minpoly hiMK hiLK σbar σ hσbar hσ_res,
    fun σbar σ₀ hσbar hσ₀_res hmax τ => serre_coset_max_min hα_K hα_L hiMK hiML
      σbar σ₀ hσbar hσ₀_res hmax τ⟩

/-! ## Section 3: Canonical `WithTop ℕ`-Valued Lower-Ramification Jump Function -/

lemma canonicalRamificationFun_exists (p : ℕ) [Fact p.Prime]
    {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedAlgebra ℚ_[p] A] [FiniteDimensional ℚ_[p] A]
    {B : Type*} [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [FiniteDimensional A B]
    (γ : B ≃ₐ[A] B) (hγ : γ ≠ 1) :
    ∃ j : ℕ, γ ∉ @lowerRamificationGroup A B _ _ inferInstance _ _ _
      (Algebra.IsAlgebraic.of_finite A B) j := by
  obtain ⟨N, hN⟩ := exists_lowerRamificationGroup_eq_bot p A B
  exact ⟨N, fun hmem => hγ (Subgroup.mem_bot.mp (hN N le_rfl ▸ hmem))⟩

open Classical in
/-- Canonical `WithTop ℕ`-valued lower-ramification jump function for a finite extension `B / A`. -/
def canonicalRamificationFun (p : ℕ) [Fact p.Prime]
    {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedAlgebra ℚ_[p] A] [FiniteDimensional ℚ_[p] A]
    {B : Type*} [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [FiniteDimensional A B] (γ : B ≃ₐ[A] B) : WithTop ℕ :=
  if hγ : γ = 1 then ⊤
  else (Nat.find (canonicalRamificationFun_exists p γ hγ) : WithTop ℕ)

open Classical in
lemma mem_lowerRamificationGroup_iff_canonicalRamificationFun (p : ℕ) [Fact p.Prime]
    {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedAlgebra ℚ_[p] A] [FiniteDimensional ℚ_[p] A]
    {B : Type*} [NontriviallyNormedField B] [IsUltrametricDist B]
    [NormedAlgebra A B] [FiniteDimensional A B] [Algebra.IsAlgebraic A B]
    (γ : B ≃ₐ[A] B) (j : ℕ) :
    γ ∈ lowerRamificationGroup A B j ↔ (j + 1 : WithTop ℕ) ≤ canonicalRamificationFun p γ := by
  dsimp only [canonicalRamificationFun]
  split_ifs with hγ
  · subst hγ; simp
  · constructor
    · intro hmem
      have hjlt : j < Nat.find (canonicalRamificationFun_exists p γ hγ) := by
        by_contra hle
        exact Nat.find_spec (canonicalRamificationFun_exists p γ hγ)
          (lowerRamificationGroup_antitone (not_lt.mp hle) hmem)
      exact_mod_cast hjlt
    · intro hle
      have hjlt : j < Nat.find (canonicalRamificationFun_exists p γ hγ) := by exact_mod_cast hle
      by_contra hnot
      exact Nat.find_min (canonicalRamificationFun_exists p γ hγ) hjlt hnot

end SimplyBranched.Conductors.DDMM
