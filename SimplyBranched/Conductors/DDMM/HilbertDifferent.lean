/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.LocalMonogenicity
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Polynomial.Tower

/-!
# Hilbert's Different Formula for Monogenic Local Field Extensions

This file establishes Hilbert's different formula (Serre, *Local Fields*, Ch. IV §1 Prop. 4)
for finite Galois extensions `L / M` of `ℚ_[p]`-local fields equipped with a monogenic generator
`α : LocalValRing p K L` (`Algebra.adjoin (LocalValRing p K M) {α} = ⊤`):
`v_L(𝒟_{L/M}) = ∑_{i=0}^{N-1} (|G_i(L/M)| - 1)` whenever `G_i(L/M) = ⊥` for all `i ≥ N`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open SimplyBranched SimplyBranched.WildConductor
open scoped Polynomial IntermediateField

universe u

/-! ## Section 1: Normalized Element Valuation in a DVR -/

open Classical in
/-- Normalized valuation `v_R(x) : ℕ` of an element `x` in a DVR `R` (with `v_R(0) = 0`). -/
private def elemValDVR (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (x : R) : ℕ :=
  if hx : x = 0 then 0
  else idealValDVR R (Ideal.span {x}) (Ideal.span_singleton_eq_bot.not.mpr hx)

private lemma elemValDVR_eq_idealValDVR {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} (hx : x ≠ 0) :
    elemValDVR R x = idealValDVR R (Ideal.span {x}) (Ideal.span_singleton_eq_bot.not.mpr hx) := by
  dsimp only [elemValDVR]
  split_ifs with h0
  · exact absurd h0 hx
  · rfl

private lemma maximalIdeal_pow_elemValDVR {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} (hx : x ≠ 0) :
    IsLocalRing.maximalIdeal R ^ elemValDVR R x = Ideal.span {x} := by
  rw [elemValDVR_eq_idealValDVR hx]
  exact maximalIdeal_pow_idealValDVR _ _

private lemma elemValDVR_one (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    elemValDVR R 1 = 0 := by
  apply maximalIdeal_pow_injective (R := R)
  rw [maximalIdeal_pow_elemValDVR (one_ne_zero : (1 : R) ≠ 0), Ideal.span_singleton_one,
    pow_zero, Ideal.one_eq_top]

private lemma elemValDVR_mul {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    elemValDVR R (x * y) = elemValDVR R x + elemValDVR R y := by
  apply maximalIdeal_pow_injective (R := R)
  rw [maximalIdeal_pow_elemValDVR (mul_ne_zero hx hy), pow_add,
    maximalIdeal_pow_elemValDVR hx, maximalIdeal_pow_elemValDVR hy,
    Ideal.span_singleton_mul_span_singleton]

private lemma elemValDVR_finset_prod {R ι : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [DecidableEq ι] (s : Finset ι) (g : ι → R)
    (hg : ∀ x ∈ s, g x ≠ 0) :
    elemValDVR R (∏ x ∈ s, g x) = ∑ x ∈ s, elemValDVR R (g x) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact elemValDVR_one R
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    have hs : ∀ x ∈ s, g x ≠ 0 := fun x hx => hg x (Finset.mem_insert_of_mem hx)
    have hprod : ∏ x ∈ s, g x ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [elemValDVR_mul ha hprod, ih hs]

private lemma mem_maximalIdeal_pow_iff_le_elemValDVR {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} (hx : x ≠ 0) (k : ℕ) :
    x ∈ IsLocalRing.maximalIdeal R ^ k ↔ k ≤ elemValDVR R x := by
  rw [← Ideal.span_singleton_le_iff_mem, ← maximalIdeal_pow_elemValDVR hx,
    maximalIdeal_pow_le_pow_iff]

/-! ## Section 2: Hilbert's Different Formula -/

/-- **Hilbert's different formula** (Serre, *Local Fields*, Ch. IV §1 Prop. 4):
if `L / M` is a finite Galois extension of `ℚ_[p]`-local fields, `𝒪_L = 𝒪_M[α]`, and
`G_i(L/M) = ⊥` for all `i ≥ N`, then `v_L(𝒟_{L/M}) = ∑_{i=0}^{N-1} (|G_i(L/M)| - 1)`. -/
theorem hilbert_different_formula (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (M L : Type*) [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] [NormedAlgebra K M] [FiniteDimensional K M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    [NormedAlgebra M L] [FiniteDimensional M L] [IsScalarTower K M L] [IsGalois M L]
    (α : LocalValRing p K L) (hα : Algebra.adjoin (LocalValRing p K M) {α} = ⊤)
    (N : ℕ) (hN : ∀ i ≥ N, lowerRamificationGroup M L i = ⊥) :
    idealValDVR (LocalValRing p K L) (differentIdeal (LocalValRing p K M) (LocalValRing p K L))
      differentIdeal_ne_bot =
      ∑ i ∈ Finset.Ico 0 N, (Nat.card (lowerRamificationGroup M L i) - 1) := by
  classical
  let A := LocalValRing p K M
  let B := LocalValRing p K L
  have _ : IsFractionRing A M := LocalValRing.instIsFractionRing p K M
  have _ : IsFractionRing B L := LocalValRing.instIsFractionRing p K L
  let αL : L := algebraMap B L α
  let G := (L ≃ₐ[M] L)
  let _ : Fintype G := Fintype.ofFinite G
  -- Step 1: Monogenicity `𝒪_L = 𝒪_M[α]` implies `L = M(α) = M[α]`.
  have hB_mem_IF : ∀ x : B, algebraMap B L x ∈ IntermediateField.adjoin M ({αL} : Set L) := by
    intro x
    have hx : x ∈ Algebra.adjoin A ({α} : Set B) := by rw [hα]; exact Algebra.mem_top
    refine Algebra.adjoin_induction
      (fun y hy => by
        rw [Set.mem_singleton_iff.mp hy]
        exact IntermediateField.mem_adjoin_simple_self M αL)
      (fun r => by
        rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A M L]
        exact IntermediateField.algebraMap_mem _ (algebraMap A M r))
      (fun _ _ _ _ hy hz => by rw [map_add]; exact add_mem hy hz)
      (fun _ _ _ _ hy hz => by rw [map_mul]; exact mul_mem hy hz)
      hx
  have htop_IF : IntermediateField.adjoin M ({αL} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    exact div_mem (hB_mem_IF a) (hB_mem_IF b)
  have hαL_int : IsIntegral M αL := Algebra.IsIntegral.isIntegral αL
  have hα_field : Algebra.adjoin M ({αL} : Set L) = ⊤ := by
    have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαL_int.isAlgebraic
    rw [← heq, htop_IF, IntermediateField.top_toSubalgebra]
  -- Step 2: Conductor is `⊤`, so `differentIdeal A B = Ideal.span {f'(α)}`.
  have hcond_top : conductor A α = ⊤ := conductor_eq_top_of_adjoin_eq_top hα
  have hdiff_eq : differentIdeal A B =
      Ideal.span {Polynomial.aeval α (minpoly A α).derivative} := by
    have hmul := conductor_mul_differentIdeal A M L α hα_field
    rwa [hcond_top, Ideal.top_mul] at hmul
  -- Step 3: Factor `minpoly M αL` over `L` as `∏ σ : G, (X - C (σ αL))`.
  have hinj_conj : Function.Injective (fun σ : G => σ αL) := by
    intro σ τ hστ
    apply AlgEquiv.ext
    intro z
    have hz : z ∈ Algebra.adjoin M ({αL} : Set L) := by rw [hα_field]; exact Algebra.mem_top
    exact Algebra.adjoin_induction
      (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hστ)
      (fun m => by rw [σ.commutes m, τ.commutes m])
      (fun _ _ _ _ hx hy => by rw [map_add, map_add, hx, hy])
      (fun _ _ _ _ hx hy => by rw [map_mul, map_mul, hx, hy])
      hz
  let fM : M[X] := minpoly M αL
  let fL : L[X] := fM.map (algebraMap M L)
  have hfM_monic : fM.Monic := minpoly.monic hαL_int
  have hfL_monic : fL.Monic := hfM_monic.map (algebraMap M L)
  have hfL_deg : fL.natDegree = Fintype.card G := by
    have h1 : fL.natDegree = fM.natDegree := hfM_monic.natDegree_map (algebraMap M L)
    have h2 : fM.natDegree = Module.finrank M (IntermediateField.adjoin M ({αL} : Set L)) :=
      (IntermediateField.adjoin.finrank hαL_int).symm
    have h3 : Module.finrank M (IntermediateField.adjoin M ({αL} : Set L)) = Module.finrank M L :=
      ((IntermediateField.equivOfEq htop_IF).trans IntermediateField.topEquiv).toLinearEquiv.finrank_eq
    have h4 : Fintype.card G = Module.finrank M L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank M L
    omega
  let P : L[X] := ∏ σ : G, (Polynomial.X - Polynomial.C (σ αL))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun σ _ => Polynomial.monic_X_sub_C (σ αL)
  have hP_deg : P.natDegree = Fintype.card G := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ (fun σ _ => Polynomial.monic_X_sub_C (σ αL))]
    simp
  have hP_dvd : P ∣ fL := by
    refine Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hinj_conj) fun σ => ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    dsimp only [fL]
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
    have h0 : Polynomial.aeval αL fM = 0 := minpoly.aeval M αL
    rw [h0, map_zero]
  have hfL_eq : fL = P := by
    obtain ⟨Q, hQ⟩ := hP_dvd
    have hQ_monic : Q.Monic := hP_monic.of_mul_monic_left (hQ ▸ hfL_monic)
    have hdeg_add : fL.natDegree = P.natDegree + Q.natDegree := by
      rw [hQ, hP_monic.natDegree_mul hQ_monic]
    have hQ_deg : Q.natDegree = 0 := by omega
    have hQ_one : Q = 1 := hQ_monic.natDegree_eq_zero.mp hQ_deg
    rw [hQ, hQ_one, mul_one]
  -- Step 4: Evaluate `fL'` at `αL` and pull back to `B`.
  have hderiv_L : fL.derivative.eval αL = ∏ σ ∈ Finset.univ.erase (1 : G), (αL - σ αL) := by
    rw [hfL_eq]
    dsimp only [P]
    rw [Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.sum_eq_single (1 : G)]
    · rw [Polynomial.eval_mul, Polynomial.derivative_X_sub_C, Polynomial.eval_one, mul_one,
        Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun σ _ => ?_
      simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    · intro τ _ hτ1
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have h1mem : (1 : G) ∈ Finset.univ.erase τ :=
        Finset.mem_erase.mpr ⟨hτ1.symm, Finset.mem_univ _⟩
      have hprod0 :
          (∏ σ ∈ Finset.univ.erase τ, Polynomial.eval αL (Polynomial.X - Polynomial.C (σ αL))) =
            0 :=
        Finset.prod_eq_zero h1mem (by simp; exact sub_self αL)
      rw [hprod0, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ (1 : G)) hnot
  let σB : G → (B ≃+* B) := fun σ =>
    (LocalValRing.toNormRing p K L).trans
      ((galRingEquiv (K := M) (L := L) σ).trans (LocalValRing.toNormRing p K L).symm)
  have hσB_val : ∀ (σ : G) (x : B), algebraMap B L (σB σ x) = σ (algebraMap B L x) :=
    fun _ _ => rfl
  have hα_int : IsIntegral A α := IsIntegralClosure.isIntegral A L α
  have hmin_eq : fM = (minpoly A α).map (algebraMap A M) :=
    minpoly.isIntegrallyClosed_eq_field_fractions M L hα_int
  have hderiv_B : Polynomial.aeval α (minpoly A α).derivative =
      ∏ σ ∈ Finset.univ.erase (1 : G), (α - σB σ α) := by
    apply IsFractionRing.injective B L
    have hLHS : algebraMap B L (Polynomial.aeval α (minpoly A α).derivative) =
        fL.derivative.eval αL := by
      calc algebraMap B L (Polynomial.aeval α (minpoly A α).derivative)
          = Polynomial.aeval αL (minpoly A α).derivative :=
            (Polynomial.aeval_algebraMap_apply L α (minpoly A α).derivative).symm
        _ = Polynomial.aeval αL ((minpoly A α).derivative.map (algebraMap A M)) :=
            (Polynomial.aeval_map_algebraMap M αL (minpoly A α).derivative).symm
        _ = Polynomial.aeval αL ((minpoly A α).map (algebraMap A M)).derivative := by
            rw [Polynomial.derivative_map]
        _ = Polynomial.aeval αL fM.derivative := by rw [← hmin_eq]
        _ = (fM.derivative.map (algebraMap M L)).eval αL := by
            rw [Polynomial.aeval_def, Polynomial.eval_map]
        _ = fL.derivative.eval αL := by
            dsimp only [fL]
            rw [Polynomial.derivative_map]
    have hRHS : algebraMap B L (∏ σ ∈ Finset.univ.erase (1 : G), (α - σB σ α)) =
        ∏ σ ∈ Finset.univ.erase (1 : G), (αL - σ αL) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [map_sub, hσB_val]
    rw [hLHS, hRHS, hderiv_L]
  -- Step 5: Characterize `σ ∈ G_i` via `i < elemValDVR B (α - σB σ α)`.
  have hdiff_ne : ∀ σ ∈ Finset.univ.erase (1 : G), α - σB σ α ≠ 0 := by
    intro σ hσ h0
    have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have heq : σB σ α = α := (sub_eq_zero.mp h0).symm
    have heqL : σ αL = (1 : G) αL := by
      calc σ αL = algebraMap B L (σB σ α) := (hσB_val σ α).symm
        _ = algebraMap B L α := congrArg (algebraMap B L) heq
        _ = (1 : G) αL := rfl
    exact hσ1 (hinj_conj heqL)
  let σAlg : G → (B →ₐ[A] B) := fun σ =>
    { toFun := σB σ
      map_one' := map_one (σB σ)
      map_mul' := map_mul (σB σ)
      map_zero' := map_zero (σB σ)
      map_add' := map_add (σB σ)
      commutes' := fun a => by
        apply IsFractionRing.injective B L
        rw [hσB_val, ← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A M L,
          σ.commutes] }
  have hmem_ram : ∀ (σ : G) (hσ : σ ≠ 1) (i : ℕ),
      σ ∈ lowerRamificationGroup M L i ↔ i < elemValDVR B (α - σB σ α) := by
    intro σ hσ i
    have hne : α - σB σ α ≠ 0 := hdiff_ne σ (Finset.mem_erase.mpr ⟨hσ, Finset.mem_univ _⟩)
    rw [Nat.lt_iff_add_one_le, ← mem_maximalIdeal_pow_iff_le_elemValDVR hne (i + 1)]
    have hneg_iff : α - σB σ α ∈ IsLocalRing.maximalIdeal B ^ (i + 1) ↔
        σB σ α - α ∈ IsLocalRing.maximalIdeal B ^ (i + 1) := by
      constructor
      · intro h; simpa only [neg_sub] using neg_mem h
      · intro h; simpa only [neg_sub] using neg_mem h
    rw [hneg_iff]
    constructor
    · intro hmem
      exact hmem (LocalValRing.toNormRing p K L α)
    · intro hα_mem x
      have hxB : (LocalValRing.toNormRing p K L).symm x ∈ Algebra.adjoin A ({α} : Set B) := by
        rw [hα]; exact Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hxB
      obtain ⟨Q, hQ⟩ := hxB
      have hsub_eq : σB σ ((LocalValRing.toNormRing p K L).symm x) -
          (LocalValRing.toNormRing p K L).symm x =
          (Q.map (algebraMap A B)).eval (σB σ α) - (Q.map (algebraMap A B)).eval α := by
        rw [← hQ]
        have h1 : σB σ (Polynomial.aeval α Q) = Polynomial.aeval (σB σ α) Q := by
          change (σAlg σ) (Polynomial.aeval α Q) = Polynomial.aeval ((σAlg σ) α) Q
          exact (Polynomial.aeval_algHom_apply (σAlg σ) α Q).symm
        rw [h1, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval_map, Polynomial.eval_map]
      obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (σB σ α) α (Q.map (algebraMap A B))
      have hmemB : σB σ ((LocalValRing.toNormRing p K L).symm x) -
          (LocalValRing.toNormRing p K L).symm x ∈ IsLocalRing.maximalIdeal B ^ (i + 1) := by
        rw [hsub_eq, hq]
        exact Ideal.mul_mem_right q _ hα_mem
      exact hmemB
  -- Step 6: Sum valuations over `σ ≠ 1` and swap the double sum.
  have hval_le_N : ∀ σ ∈ Finset.univ.erase (1 : G), elemValDVR B (α - σB σ α) ≤ N := by
    intro σ hσ
    have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    by_contra hgt
    have hlt : N < elemValDVR B (α - σB σ α) := lt_of_not_ge hgt
    have hmemN : σ ∈ lowerRamificationGroup M L N := (hmem_ram σ hσ1 N).mpr hlt
    rw [hN N le_rfl, Subgroup.mem_bot] at hmemN
    exact hσ1 hmemN
  have hprod_ne : (∏ σ ∈ Finset.univ.erase (1 : G), (α - σB σ α)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hdiff_ne
  have hdiff_val : idealValDVR B (differentIdeal A B) differentIdeal_ne_bot =
      ∑ σ ∈ Finset.univ.erase (1 : G), elemValDVR B (α - σB σ α) := by
    calc idealValDVR B (differentIdeal A B) differentIdeal_ne_bot
        = idealValDVR B (Ideal.span {∏ σ ∈ Finset.univ.erase (1 : G), (α - σB σ α)})
            (Ideal.span_singleton_eq_bot.not.mpr hprod_ne) :=
          idealValDVR_eq_of_eq _ _ (by rw [hdiff_eq, hderiv_B])
      _ = elemValDVR B (∏ σ ∈ Finset.univ.erase (1 : G), (α - σB σ α)) :=
          (elemValDVR_eq_idealValDVR hprod_ne).symm
      _ = ∑ σ ∈ Finset.univ.erase (1 : G), elemValDVR B (α - σB σ α) :=
          elemValDVR_finset_prod _ _ hdiff_ne
  rw [hdiff_val]
  have hval_eq_sum : ∀ σ ∈ Finset.univ.erase (1 : G),
      elemValDVR B (α - σB σ α) =
        ∑ i ∈ Finset.Ico 0 N, if σ ∈ lowerRamificationGroup M L i then 1 else 0 := by
    intro σ hσ
    have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hle : elemValDVR B (α - σB σ α) ≤ N := hval_le_N σ hσ
    rw [← Finset.card_filter]
    have hfilt : (Finset.Ico 0 N).filter (fun i => σ ∈ lowerRamificationGroup M L i) =
        Finset.Ico 0 (elemValDVR B (α - σB σ α)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, hmem_ram σ hσ1]
      omega
    rw [hfilt, Nat.card_Ico, Nat.sub_zero]
  rw [Finset.sum_congr rfl hval_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  have hfilt_eq : (Finset.univ.erase (1 : G)).filter (fun σ => σ ∈ lowerRamificationGroup M L i) =
      (Finset.univ.filter (fun σ : G => σ ∈ lowerRamificationGroup M L i)).erase (1 : G) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    tauto
  rw [hfilt_eq,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.one_mem _⟩)]
  congr 1
  let _ : Fintype (lowerRamificationGroup M L i) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (Finset.univ.filter (fun σ : G => σ ∈ lowerRamificationGroup M L i))
    fun σ => by simp).symm

end SimplyBranched.Conductors.DDMM
