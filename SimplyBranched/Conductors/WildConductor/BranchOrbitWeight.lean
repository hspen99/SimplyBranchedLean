/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.WildConductor.LocalIntegers
public import SimplyBranched.Conductors.WildConductor.TameDifferent
public import SimplyBranched.PadicTopology
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Normed.Field.Krasner

/-!
# Branch Orbit Weight `w_K` and Spencer [18, Lemma 1.11]

Defines the wild conductor orbit invariant `w_K` and its branch-polynomial counterpart `w_K_poly`,
proves Example 1.6 arithmetic, and proves `p`-adic local constancy (`w_K_poly_locally_constant`
and `w_K_locally_constant_in_family`, Spencer [18, Lemma 1.11]).
-/

@[expose] public noncomputable section

namespace SimplyBranched.WildConductor

open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped TensorProduct IntermediateField NNReal Polynomial nonZeroDivisors

universe u

/-! ## Section 4: `w_K`, Example 1.6, and Spencer [18, Lemma 1.11] -/

section WildWeightAndLemma1_11

open scoped Polynomial

instance instFiniteDimensionalAdjoinNormedAlgCl {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (α : NormedAlgCl K) :
    FiniteDimensional K K⟮α⟯ :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)

/-- Concrete `Gal(K̄/K)`-orbit of branch points over `K`, carrying a representative `α : K̄`
and the list of ramification indices `e_r ≥ 1` in the fiber `π⁻¹(b)`. -/
structure BranchOrbitData (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] where
  rep : NormedAlgCl K
  ramIndices : List ℕ
  ramIndices_pos : ∀ e ∈ ramIndices, 1 ≤ e

/-- Total branch multiplicity `m_b = ∑_{r ∈ π⁻¹(b)} (e_r - 1)` of an orbit `b`. -/
def BranchOrbitData.mult {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (b : BranchOrbitData K) : ℕ :=
  (b.ramIndices.map (fun e => e - 1)).sum

/-- Wild conductor orbit weight
`∑ b ∈ B, ∑ r ∈ π⁻¹(b), (e_r - 1) * (v_K(Δ_{K(b)/K}) - [K(b) : K] + f_{K(b)/K})`
computed on an explicit finite list of branch orbits `B`. -/
def w_K_orbits (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (orbits : List (BranchOrbitData K)) : ℤ :=
  (orbits.map fun b =>
    (b.ramIndices.map (fun e : ℕ => ((e : ℤ) - 1) * localWildTerm p K K⟮b.rep⟯)).sum).sum

lemma w_K_orbits_eq_sum_mult (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (orbits : List (BranchOrbitData K)) :
    w_K_orbits p K orbits =
      (orbits.map fun b => (b.mult : ℤ) * localWildTerm p K K⟮b.rep⟯).sum := by
  unfold w_K_orbits BranchOrbitData.mult
  congr 1
  refine List.map_congr_left fun b _ => ?_
  suffices ∀ l : List ℕ, (∀ e ∈ l, 1 ≤ e) →
      (l.map fun e : ℕ => ((e : ℤ) - 1) * localWildTerm p K K⟮b.rep⟯).sum =
        (((l.map fun e : ℕ => e - 1).sum : ℕ) : ℤ) * localWildTerm p K K⟮b.rep⟯ from
    this b.ramIndices b.ramIndices_pos
  intro l
  induction l with
  | nil => intro _; simp
  | cons e es ih =>
    intro hpos
    have he1 : 1 ≤ e := hpos e (List.mem_cons_self ..)
    have hes : ∀ x ∈ es, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem e hx)
    simp only [List.map_cons, List.sum_cons]
    rw [ih hes]
    have hcast : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := Nat.cast_sub he1
    push_cast
    rw [hcast]
    ring

/-- Spencer [2607.24454v1, Example 1.6] exact wild weight computation:
`n_wild = 2*(9 - 5 + 1) + (15 - 10 + 1) + (10 - 10 + 2) = 18`. -/
lemma example_1_6_wild_computation :
    (2 : ℤ) * (9 - 5 + 1) + 1 * (15 - 10 + 1) + 1 * (10 - 10 + 2) = 18 := by
  norm_num

lemma w_K_orbits_example_1_6 (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (b₁ b₂ b₃ : BranchOrbitData K)
    (hm₁ : b₁.mult = 2) (hm₂ : b₂.mult = 1) (hm₃ : b₃.mult = 1)
    (hv₁ : discriminantValuation p K K⟮b₁.rep⟯ = 9)
    (hd₁ : Module.finrank K K⟮b₁.rep⟯ = 5)
    (hf₁ : Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K K⟮b₁.rep⟯))
      (LocalValRing p K K) = 1)
    (hv₂ : discriminantValuation p K K⟮b₂.rep⟯ = 15)
    (hd₂ : Module.finrank K K⟮b₂.rep⟯ = 10)
    (hf₂ : Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K K⟮b₂.rep⟯))
      (LocalValRing p K K) = 1)
    (hv₃ : discriminantValuation p K K⟮b₃.rep⟯ = 10)
    (hd₃ : Module.finrank K K⟮b₃.rep⟯ = 10)
    (hf₃ : Ideal.inertiaDeg (IsLocalRing.maximalIdeal (LocalValRing p K K⟮b₃.rep⟯))
      (LocalValRing p K K) = 2) :
    w_K_orbits p K [b₁, b₂, b₃] = 18 := by
  rw [w_K_orbits_eq_sum_mult]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [localWildTerm, hv₁, hd₁, hf₁, hv₂, hd₂, hf₂, hv₃, hd₃, hf₃, hm₁, hm₂, hm₃]
  norm_num

lemma exists_root_in_normedAlgCl {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (g : K[X]) (hg : Irreducible g) :
    ∃ α : NormedAlgCl K, Polynomial.aeval α g = 0 := by
  have hdeg : (g.map (algebraMap K (NormedAlgCl K))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective K (NormedAlgCl K))]
    rw [Polynomial.degree_eq_natDegree hg.ne_zero]
    exact Nat.cast_ne_zero.mpr hg.natDegree_pos.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨α, ?_⟩
  rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- Local wild weight attached to an irreducible polynomial factor `g ∈ K[x]`. -/
def factorWildTerm (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (g : K[X]) : ℤ := by
  classical
  exact if hg : Irreducible g then
    localWildTerm p K K⟮Classical.choose (exists_root_in_normedAlgCl g hg)⟯
  else 0

def adjoinEquivOfRoot {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g : K[X]} (hg : Irreducible g)
    {α α₀ : NormedAlgCl K} (hα : Polynomial.aeval α g = 0) (hα₀ : Polynomial.aeval α₀ g = 0) :
    K⟮α⟯ ≃ₐ[K] K⟮α₀⟯ := by
  let g₀ : K[X] := Polynomial.C g.leadingCoeff⁻¹ * g
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg.ne_zero
  have hg₀_monic : g₀.Monic := by
    dsimp only [g₀]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit (inv_ne_zero hlc).isUnit,
      inv_mul_cancel₀ hlc]
  have hg₀_assoc : Associated g g₀ :=
    ⟨⟨Polynomial.C g.leadingCoeff⁻¹, Polynomial.C g.leadingCoeff,
      by simp [← Polynomial.C_mul, inv_mul_cancel₀ hlc],
      by simp [← Polynomial.C_mul, mul_inv_cancel₀ hlc]⟩, by dsimp [g₀]; rw [mul_comm]⟩
  have hg₀_irr : Irreducible g₀ := hg₀_assoc.irreducible_iff.mp hg
  have hmin1 : minpoly K α = g₀ := by
    refine (minpoly.eq_of_irreducible_of_monic hg₀_irr ?_ hg₀_monic).symm
    simp [g₀, hα]
  have hmin2 : minpoly K α₀ = g₀ := by
    refine (minpoly.eq_of_irreducible_of_monic hg₀_irr ?_ hg₀_monic).symm
    simp [g₀, hα₀]
  let pb1 := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) α)
  let pb2 := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) α₀)
  refine pb1.equivOfMinpoly pb2 ?_
  change minpoly K (⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ : K⟮α⟯) =
    minpoly K (⟨α₀, IntermediateField.mem_adjoin_simple_self K α₀⟩ : K⟮α₀⟯)
  have heq1 : minpoly K (⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ : K⟮α⟯) =
      minpoly K α :=
    (minpoly.algHom_eq K⟮α⟯.val Subtype.coe_injective
      ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩).symm
  have heq2 : minpoly K (⟨α₀, IntermediateField.mem_adjoin_simple_self K α₀⟩ : K⟮α₀⟯) =
      minpoly K α₀ :=
    (minpoly.algHom_eq K⟮α₀⟯.val Subtype.coe_injective
      ⟨α₀, IntermediateField.mem_adjoin_simple_self K α₀⟩).symm
  rw [heq1, heq2, hmin1, hmin2]

lemma factorWildTerm_eq_localWildTerm (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {g : K[X]} (hg : Irreducible g)
    {α : NormedAlgCl K} (hα : Polynomial.aeval α g = 0) :
    factorWildTerm p K g = localWildTerm p K K⟮α⟯ := by
  simp only [factorWildTerm, dite_eq_left hg]
  exact localWildTerm_congr p K (adjoinEquivOfRoot hg (Classical.choose_spec
    (exists_root_in_normedAlgCl g hg)) hα)

lemma finrank_adjoin_eq_natDegree {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g : K[X]} (hg : Irreducible g)
    {α : NormedAlgCl K} (hα : Polynomial.aeval α g = 0) :
    Module.finrank K K⟮α⟯ = g.natDegree := by
  let g₀ : K[X] := Polynomial.C g.leadingCoeff⁻¹ * g
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg.ne_zero
  have hg₀_monic : g₀.Monic := by
    dsimp only [g₀]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit (inv_ne_zero hlc).isUnit,
      inv_mul_cancel₀ hlc]
  have hg₀_assoc : Associated g g₀ :=
    ⟨⟨Polynomial.C g.leadingCoeff⁻¹, Polynomial.C g.leadingCoeff,
      by simp [← Polynomial.C_mul, inv_mul_cancel₀ hlc],
      by simp [← Polynomial.C_mul, mul_inv_cancel₀ hlc]⟩, by dsimp [g₀]; rw [mul_comm]⟩
  have hg₀_irr : Irreducible g₀ := hg₀_assoc.irreducible_iff.mp hg
  have hmin : minpoly K α = g₀ := by
    refine (minpoly.eq_of_irreducible_of_monic hg₀_irr ?_ hg₀_monic).symm
    simp [g₀, hα]
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) α), hmin]
  rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]

open Classical in
/-- Wild conductor weight `w_K_poly` associated to a weighted branch polynomial `F ∈ K[x]`. -/
def w_K_poly (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (F : K[X]) : ℤ :=
  ((UniqueFactorizationMonoid.normalizedFactors F).map (factorWildTerm p K)).sum

lemma aroots_multiset_prod {K L : Type*} [Field K] [CommRing L] [IsDomain L] [Algebra K L]
    [Module.IsTorsionFree K L] (s : Multiset K[X]) (hs : (0 : K[X]) ∉ s) :
    s.prod.aroots L = (s.map fun g => g.aroots L).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons g t ih =>
    have hg0 : g ≠ 0 := fun h => hs (h ▸ Multiset.mem_cons_self _ _)
    have ht0 : (0 : K[X]) ∉ t := fun h => hs (Multiset.mem_cons_of_mem h)
    have hprod0 : t.prod ≠ 0 := Multiset.prod_ne_zero ht0
    rw [Multiset.prod_cons, Polynomial.aroots_mul (mul_ne_zero hg0 hprod0),
      Multiset.map_cons, Multiset.sum_cons, ih ht0]

open Classical in
lemma w_K_poly_eq_sum_aroots (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {F : K[X]} (hF0 : F ≠ 0) :
    (w_K_poly p K F : ℚ) =
      ((F.aroots (NormedAlgCl K)).map fun β : NormedAlgCl K =>
        (localWildTerm p K K⟮β⟯ : ℚ) / (Module.finrank K K⟮β⟯ : ℚ)).sum := by
  let s := UniqueFactorizationMonoid.normalizedFactors F
  obtain ⟨v, hv⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hF0
  have hv_unit : IsUnit (v : K[X]) := v.isUnit
  obtain ⟨c, hc0, hc_eq⟩ := Polynomial.isUnit_iff.mp hv_unit
  have hs0 : (0 : K[X]) ∉ s := fun h0 =>
    UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h0 rfl
  have hF_eq : F = Polynomial.C c * s.prod := by
    rw [← hv, ← hc_eq, mul_comm]
  have haroots : F.aroots (NormedAlgCl K) = (s.map fun g => g.aroots (NormedAlgCl K)).sum := by
    rw [hF_eq, Polynomial.aroots_C_mul _ hc0.ne_zero, aroots_multiset_prod s hs0]
  rw [haroots, w_K_poly]
  push_cast
  have hsum : ∀ t : Multiset K[X], (∀ g ∈ t, Irreducible g) →
      ((t.map (factorWildTerm p K)).map (Int.cast : ℤ → ℚ)).sum =
        ((t.map fun g : K[X] => g.aroots (NormedAlgCl K)).sum.map fun β =>
          (localWildTerm p K K⟮β⟯ : ℚ) / (Module.finrank K K⟮β⟯ : ℚ)).sum := by
    intro t ht
    induction t using Multiset.induction_on with
    | empty => simp
    | @cons g r ih =>
      have hg : Irreducible g := ht g (Multiset.mem_cons_self _ _)
      have hr : ∀ x ∈ r, Irreducible x := fun x hx => ht x (Multiset.mem_cons_of_mem hx)
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add]
      rw [← ih hr]
      congr 1
      have hconst : ∀ β ∈ g.aroots (NormedAlgCl K),
          (localWildTerm p K K⟮β⟯ : ℚ) / (Module.finrank K K⟮β⟯ : ℚ) =
            (factorWildTerm p K g : ℚ) / (g.natDegree : ℚ) := by
        intro β hβ
        have hroot : Polynomial.aeval β g = 0 := (Polynomial.mem_aroots.mp hβ).2
        rw [factorWildTerm_eq_localWildTerm p K hg hroot, finrank_adjoin_eq_natDegree hg hroot]
      have hmap : (g.aroots (NormedAlgCl K)).map
          (fun β => (localWildTerm p K K⟮β⟯ : ℚ) / (Module.finrank K K⟮β⟯ : ℚ)) =
          Multiset.replicate (g.aroots (NormedAlgCl K)).card
            ((factorWildTerm p K g : ℚ) / (g.natDegree : ℚ)) :=
        Multiset.eq_replicate.mpr ⟨Multiset.card_map _ _, fun _ hy => by
          obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hy
          exact hconst β hβ⟩
      have hcard : (g.aroots (NormedAlgCl K)).card = g.natDegree := by
        rw [Polynomial.aroots_def]
        exact IsAlgClosed.card_roots_map_eq_natDegree_of_injective g
          (FaithfulSMul.algebraMap_injective K (NormedAlgCl K))
      have hdeg_pos : 0 < g.natDegree := hg.natDegree_pos
      have hdeg_ne0 : (g.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
      rw [hmap, Multiset.sum_replicate, nsmul_eq_mul, hcard, mul_div_cancel₀ _ hdeg_ne0]
  exact hsum s (fun g hg => UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg)

lemma w_K_poly_C_mul (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {c : K} (hc : c ≠ 0) {F : K[X]}
    (hF : F ≠ 0) :
    w_K_poly p K (Polynomial.C c * F) = w_K_poly p K F := by
  apply Int.cast_injective (α := ℚ)
  have hCF : Polynomial.C c * F ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hF
  rw [w_K_poly_eq_sum_aroots p K hCF, w_K_poly_eq_sum_aroots p K hF, Polynomial.aroots_C_mul _ hc]

lemma ultrametric_norm_add_eq_right {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {a b : E} (h : ‖a‖ < ‖b‖) :
    ‖a + b‖ = ‖b‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le h.le le_rfl)
  · have htri : ‖b‖ ≤ max ‖a + b‖ ‖-a‖ := by
      have hsub : b = (a + b) + (-a) := by abel
      conv_lhs => rw [hsub]
      exact IsUltrametricDist.norm_add_le_max _ _
    rw [norm_neg] at htri
    rcases le_max_iff.mp htri with h1 | h2
    · exact h1
    · exact absurd (lt_of_le_of_lt h2 h) (lt_irrefl _)

lemma ultrametric_norm_sum_lt {ι E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] (s : Finset ι) (f : ι → E) {B : ℝ} (hB : 0 < B)
    (hf : ∀ i ∈ s, ‖f i‖ < B) :
    ‖∑ i ∈ s, f i‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
    exact max_lt (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma cauchy_root_norm_le {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {P : K[X]} (hP : P.Monic) {R : ℝ} (hR1 : 1 ≤ R)
    (hcoeff : ∀ i < P.natDegree, ‖P.coeff i‖ < R) {β : NormedAlgCl K}
    (hβ : Polynomial.aeval β P = 0) :
    ‖β‖ ≤ R := by
  by_contra hlt
  have hRβ : R < ‖β‖ := lt_of_not_ge hlt
  have hβ1 : 1 < ‖β‖ := lt_of_le_of_lt hR1 hRβ
  have hβ_pos : 0 < ‖β‖ := lt_trans zero_lt_one hβ1
  let N := P.natDegree
  have hP_sum : P = Polynomial.X ^ N + ∑ i ∈ Finset.range N, Polynomial.C (P.coeff i) *
      Polynomial.X ^ i := by
    have h1 := Polynomial.as_sum_range' P (N + 1) (Nat.lt_succ_self N)
    rw [Finset.sum_range_succ] at h1
    have hlead : Polynomial.C (P.coeff N) * Polynomial.X ^ N = Polynomial.X ^ N := by
      change Polynomial.C P.leadingCoeff * Polynomial.X ^ N = Polynomial.X ^ N
      rw [hP.leadingCoeff, map_one, one_mul]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial] at h1
    rw [hlead] at h1
    conv_lhs => rw [h1]
    exact add_comm _ _
  have heval : β ^ N = -(∑ i ∈ Finset.range N,
      algebraMap K (NormedAlgCl K) (P.coeff i) * β ^ i) := by
    have h0 := hβ
    conv_lhs at h0 => rw [hP_sum]
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hlt_pow : ‖β ^ N‖ < ‖β ^ N‖ := by
    calc ‖β ^ N‖ = ‖∑ i ∈ Finset.range N, algebraMap K (NormedAlgCl K) (P.coeff i) * β ^ i‖ := by
          rw [heval, norm_neg]
      _ < ‖β ^ N‖ := by
          rw [norm_pow]
          apply ultrametric_norm_sum_lt _ _ (pow_pos hβ_pos N)
          intro i hi
          have hiN : i < N := Finset.mem_range.mp hi
          rw [norm_mul, norm_algebraMap', norm_pow]
          have hci : ‖P.coeff i‖ < ‖β‖ := lt_trans (hcoeff i hiN) hRβ
          have hpow_le : ‖β‖ ^ i ≤ ‖β‖ ^ (N - 1) :=
            pow_le_pow_right₀ hβ1.le (Nat.le_pred_of_lt hiN)
          calc ‖P.coeff i‖ * ‖β‖ ^ i < ‖β‖ * ‖β‖ ^ i :=
                mul_lt_mul_of_pos_right hci (pow_pos hβ_pos i)
            _ ≤ ‖β‖ * ‖β‖ ^ (N - 1) :=
                mul_le_mul_of_nonneg_left hpow_le hβ_pos.le
            _ = ‖β‖ ^ N := by
                have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hiN; exact Nat.not_lt_zero _ hiN)
                rw [← pow_succ', Nat.sub_add_cancel hN1]
  exact (lt_irrefl _ hlt_pow)

lemma krasner_adjoin_le {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    {α β : NormedAlgCl K}
    (hlt : ∀ α' : NormedAlgCl K, α' ≠ α → Polynomial.aeval α' (minpoly K α) = 0 →
      ‖β - α‖ < ‖α' - α‖) :
    K⟮α⟯ ≤ K⟮β⟯ := by
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hsep : IsSeparable K x :=
    (@Irreducible.separable K _ hchar _ (minpoly.irreducible
      (Algebra.IsIntegral.isIntegral (R := K) x)))
  refine IsKrasner.krasner (K := K) (L := NormedAlgCl K) hsep (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral (R := K) β) ?_
  intro γ hconj hne
  have hroot : Polynomial.aeval γ (minpoly K x) = 0 := hconj.aeval_eq_zero
  rw [norm_sub_rev x β, norm_sub_rev x γ]
  exact hlt γ hne.symm hroot

lemma conj_root_sub_norm_eq {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (M : IntermediateField K (NormedAlgCl K))
    [FiniteDimensional K M] {α β β' : NormedAlgCl K} (hα : α ∈ M)
    (hβ' : Polynomial.aeval β' (minpoly M β) = 0) :
    ‖β' - α‖ = ‖β - α‖ := by
  have hconj : IsConjRoot M β β' :=
    isConjRoot_of_aeval_eq_zero (Algebra.IsIntegral.isIntegral (R := M) β) hβ'
  have hconj_sub : IsConjRoot M (β - algebraMap M (NormedAlgCl K) ⟨α, hα⟩)
      (β' - algebraMap M (NormedAlgCl K) ⟨α, hα⟩) :=
    hconj.sub_algebraMap ⟨α, hα⟩
  have hmin : minpoly M (β' - α) = minpoly M (β - α) := hconj_sub.symm
  have hCompM : CompleteSpace M := FiniteDimensional.complete K M
  have h1 : ‖β' - α‖ = spectralNorm M (NormedAlgCl K) (β' - α) :=
    @NormedAlgebra.norm_eq_spectralNorm M _ _ (NormedAlgCl K) _ _ _ hCompM (β' - α)
  have h2 : ‖β - α‖ = spectralNorm M (NormedAlgCl K) (β - α) :=
    @NormedAlgebra.norm_eq_spectralNorm M _ _ (NormedAlgCl K) _ _ _ hCompM (β - α)
  rw [h1, h2]
  simp only [spectralNorm, hmin]

open Classical in
lemma finrank_towerTop_le_of_cluster {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    {F' : K[X]} (hF' : F' ≠ 0) {α β : NormedAlgCl K} {r : ℝ}
    (hML : K⟮α⟯ ≤ K⟮β⟯)
    (hβ_root : Polynomial.aeval β F' = 0)
    (hconj_ball : ∀ β' : NormedAlgCl K, Polynomial.aeval β' F' = 0 →
      ‖β' - α‖ = ‖β - α‖ → β' ∈ Metric.ball α r)
    (_hβ_ball : β ∈ Metric.ball α r) :
    Module.finrank K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) ≤
      ((F'.aroots (NormedAlgCl K)).filter (fun γ => γ ∈ Metric.ball α r)).card := by
  classical
  let M := K⟮α⟯
  let L := TowerTop M K⟮β⟯ hML
  let bL : L := TowerTop.equiv M K⟮β⟯ hML ⟨β, IntermediateField.mem_adjoin_simple_self K β⟩
  have hadj_top : IntermediateField.adjoin M ({bL} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_mem : ((TowerTop.equiv M K⟮β⟯ hML).symm x : NormedAlgCl K) ∈ (K⟮β⟯).toSubalgebra :=
      ((TowerTop.equiv M K⟮β⟯ hML).symm x).2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsIntegral.isIntegral (R := K) β).isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
    obtain ⟨q, hq⟩ := hx_mem
    have hx_eq : x = Polynomial.aeval bL (q.map (algebraMap K M)) := by
      apply TowerTop.toAlgCl_injective M K⟮β⟯ hML
      rw [← Polynomial.aeval_algHom_apply (TowerTop.toAlgCl M K⟮β⟯ hML) bL]
      have hbL : TowerTop.toAlgCl M K⟮β⟯ hML bL = β := rfl
      rw [hbL, Polynomial.aeval_map_algebraMap]
      exact hq.symm
    rw [hx_eq]
    let b₀ : M⟮bL⟯ := ⟨bL, IntermediateField.mem_adjoin_simple_self M bL⟩
    have hval : ((Polynomial.aeval b₀ (q.map (algebraMap K M)) : M⟮bL⟯) : L) =
        Polynomial.aeval bL (q.map (algebraMap K M)) :=
      (Polynomial.aeval_algHom_apply M⟮bL⟯.val b₀ (q.map (algebraMap K M))).symm
    rw [← hval]
    exact (Polynomial.aeval b₀ (q.map (algebraMap K M))).2
  have hfin_L : Module.finrank M L = (minpoly M bL).natDegree := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := M) bL)
    rw [hadj_top] at h1
    have htop := (IntermediateField.topEquiv (F := M) (E := L)).toLinearEquiv.finrank_eq
    rw [htop] at h1
    exact h1
  have hmin_eq : minpoly M bL = minpoly M β :=
    (minpoly.algHom_eq (TowerTop.toAlgCl M K⟮β⟯ hML)
      (TowerTop.toAlgCl_injective M K⟮β⟯ hML) bL).symm
  let g := minpoly M β
  have hg_irr : Irreducible g := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := M) β)
  have hcharM : CharZero M :=
    charZero_of_injective_ringHom (f := (algebraMap K M).comp (algebraMap ℚ_[p] K))
      ((algebraMap K M).injective.comp (algebraMap ℚ_[p] K).injective)
  have hg_sep : g.Separable := @Irreducible.separable M _ hcharM g hg_irr
  have hnodup : (g.aroots (NormedAlgCl K)).Nodup := by
    rw [Polynomial.aroots_def]
    exact Polynomial.nodup_roots (hg_sep.map (f := algebraMap M (NormedAlgCl K)))
  have hcard_g : (g.aroots (NormedAlgCl K)).card = g.natDegree := by
    rw [Polynomial.aroots_def]
    exact IsAlgClosed.card_roots_map_eq_natDegree_of_injective g
      (FaithfulSMul.algebraMap_injective M (NormedAlgCl K))
  have hdvd : g ∣ F'.map (algebraMap K M) := by
    refine minpoly.dvd M β ?_
    simpa [Polynomial.aeval_map_algebraMap] using hβ_root
  have hsub : g.aroots (NormedAlgCl K) ≤
      (F'.aroots (NormedAlgCl K)).filter (fun γ => γ ∈ Metric.ball α r) := by
    rw [Multiset.le_iff_subset hnodup]
    intro β' hβ'
    have hβ'_root_g : Polynomial.aeval β' g = 0 := (Polynomial.mem_aroots.mp hβ').2
    have hβ'_root_F : Polynomial.aeval β' F' = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      have h0 : Polynomial.aeval β' (F'.map (algebraMap K M)) = 0 := by
        rw [hq, map_mul, hβ'_root_g, zero_mul]
      simpa [Polynomial.aeval_map_algebraMap] using h0
    have hnorm_eq : ‖β' - α‖ = ‖β - α‖ :=
      conj_root_sub_norm_eq M (IntermediateField.mem_adjoin_simple_self K α) hβ'_root_g
    rw [Multiset.mem_filter, Polynomial.mem_aroots]
    exact ⟨⟨hF', hβ'_root_F⟩, hconj_ball β' hβ'_root_F hnorm_eq⟩
  calc Module.finrank M L = g.natDegree := by rw [hfin_L, hmin_eq]
    _ = (g.aroots (NormedAlgCl K)).card := hcard_g.symm
    _ ≤ ((F'.aroots (NormedAlgCl K)).filter (fun γ => γ ∈ Metric.ball α r)).card :=
      Multiset.card_le_card hsub

private lemma diff_aeval_norm_lt (p : ℕ) [Fact p.Prime] (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {N : ℕ} {F' F₀' : K[X]} (hF'_monic : F'.Monic) (hF₀'_monic : F₀'.Monic)
    (hF'_deg : F'.natDegree = N) (hF₀'_deg : F₀'.natDegree = N)
    {R δ : ℝ} (hR1 : 1 ≤ R) (hδ_pos : 0 < δ)
    (hF'_close : ∀ i < N, ‖F'.coeff i - F₀'.coeff i‖ < δ)
    (x : NormedAlgCl K) (hxR : ‖x‖ ≤ R) :
    ‖Polynomial.aeval x F' - Polynomial.aeval x F₀'‖ < δ * R ^ N := by
  classical
  have hsub : F' - F₀' = ∑ i ∈ Finset.range N,
      Polynomial.C (F'.coeff i - F₀'.coeff i) * Polynomial.X ^ i := by
    ext i
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    by_cases hi : i < N
    · rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro j _ hji
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hji.symm]
      · intro hni
        exact absurd (Finset.mem_range.mpr hi) hni
    · rw [Finset.sum_eq_zero]
      · have hi_ge : N ≤ i := Nat.le_of_not_lt hi
        rcases eq_or_lt_of_le hi_ge with rfl | hi_gt
        · have hc1 : F'.coeff N = 1 := by rw [← hF'_deg]; exact hF'_monic.leadingCoeff
          have hc2 : F₀'.coeff N = 1 := by rw [← hF₀'_deg]; exact hF₀'_monic.leadingCoeff
          rw [hc1, hc2, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hF'_deg.symm ▸ hi_gt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hF₀'_deg.symm ▸ hi_gt), sub_self]
      · intro j hj
        have hjN : j < N := Finset.mem_range.mp hj
        have hji : j ≠ i := fun h => hi (h ▸ hjN)
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hji.symm]
  have hev : Polynomial.aeval x F' - Polynomial.aeval x F₀' =
      ∑ i ∈ Finset.range N, algebraMap K (NormedAlgCl K) (F'.coeff i - F₀'.coeff i) * x ^ i := by
    rw [← map_sub, hsub, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hev]
  apply ultrametric_norm_sum_lt _ _ (mul_pos hδ_pos (pow_pos (by linarith) N))
  intro i hi
  have hiN : i < N := Finset.mem_range.mp hi
  rw [norm_mul, norm_algebraMap', norm_pow]
  have hxpow : ‖x‖ ^ i ≤ R ^ N :=
    le_trans (pow_le_pow_left₀ (norm_nonneg x) hxR i) (pow_le_pow_right₀ hR1 hiN.le)
  calc ‖F'.coeff i - F₀'.coeff i‖ * ‖x‖ ^ i
      < δ * R ^ N := by
        by_cases hxi : ‖x‖ ^ i = 0
        · rw [hxi, mul_zero]
          exact mul_pos hδ_pos (pow_pos (by linarith) N)
        · exact lt_of_lt_of_le
            (mul_lt_mul_of_pos_right (hF'_close i hiN)
              (lt_of_le_of_ne (pow_nonneg (norm_nonneg x) i) (Ne.symm hxi)))
            (mul_le_mul_of_nonneg_left hxpow hδ_pos.le)

section
open Classical

/-- For a monic polynomial `P ∈ K[X]`, `‖P(z)‖ = ∏_{γ ∈ aroots P} ‖z - γ‖` in `NormedAlgCl K`. -/
private lemma norm_aeval_eq_prod_norm_sub_aroots {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {P : K[X]} (hP : P.Monic) (z : NormedAlgCl K) :
    ‖Polynomial.aeval z P‖ = ((P.aroots (NormedAlgCl K)).map (fun γ => ‖z - γ‖)).prod := by
  rw [(IsAlgClosed.splits (P.map (algebraMap K (NormedAlgCl K)))).aeval_eq_prod_aroots_of_monic hP z]
  induction P.aroots (NormedAlgCl K) using Multiset.induction_on with
  | empty => simp
  | @cons γ t ih => simp [norm_mul, ih]

/-- Partition a multiset sum over a finset of disjoint predicates covering every element uniquely. -/
private lemma multiset_sum_eq_sum_filter_unique {α β : Type*} [AddCommMonoid β]
    (S : Finset α) (P : α → α → Prop) (M : Multiset α)
    (huniq : ∀ x ∈ M, ∃! a, a ∈ S ∧ P a x) (f : α → β) :
    (M.map f).sum = ∑ a ∈ S, ((M.filter (P a)).map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons x M' ih =>
    obtain ⟨a₀, ⟨ha₀S, ha₀P⟩, ha₀u⟩ := huniq x (Multiset.mem_cons_self _ _)
    have huniq' : ∀ y ∈ M', ∃! a, a ∈ S ∧ P a y :=
      fun y hy => huniq y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.sum_cons, ih huniq']
    have hterm : ∀ a ∈ S,
        (((x ::ₘ M').filter (P a)).map f).sum =
          (if a = a₀ then f x else 0) + ((M'.filter (P a)).map f).sum := by
      intro a haS
      by_cases haeq : a = a₀
      · subst haeq
        rw [Multiset.filter_cons_of_pos _ ha₀P, Multiset.map_cons, Multiset.sum_cons,
          ite_eq_left rfl]
      · have hnp : ¬ P a x := fun hp => haeq (ha₀u a ⟨haS, hp⟩)
        rw [Multiset.filter_cons_of_neg _ hnp, ite_eq_right haeq, zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' S a₀,
      ite_eq_left ha₀S]

/-- Multiplicative version of `multiset_sum_eq_sum_filter_unique`. -/
private lemma multiset_prod_eq_prod_filter_unique {α β : Type*} [CommMonoid β]
    (S : Finset α) (P : α → α → Prop) (M : Multiset α)
    (huniq : ∀ x ∈ M, ∃! a, a ∈ S ∧ P a x) (g : α → β) :
    (M.map g).prod = ∏ a ∈ S, ((M.filter (P a)).map g).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons x M' ih =>
    obtain ⟨a₀, ⟨ha₀S, ha₀P⟩, ha₀u⟩ := huniq x (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons, ih (fun y hy => huniq y (Multiset.mem_cons_of_mem hy))]
    have hterm : ∀ a ∈ S,
        (((x ::ₘ M').filter (P a)).map g).prod =
          (if a = a₀ then g x else 1) * ((M'.filter (P a)).map g).prod := by
      intro a haS
      by_cases haeq : a = a₀
      · subst haeq
        rw [Multiset.filter_cons_of_pos _ ha₀P, Multiset.map_cons, Multiset.prod_cons,
          ite_eq_left rfl]
      · have hnp : ¬ P a x := fun hp => haeq (ha₀u a ⟨haS, hp⟩)
        rw [Multiset.filter_cons_of_neg _ hnp, ite_eq_right haeq, one_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq' S a₀,
      ite_eq_left ha₀S]

/-- Summing `M.count a` over a finset containing all elements of `M` gives `M.card`. -/
private lemma multiset_sum_count_eq_card {α : Type*} (S : Finset α) (M : Multiset α)
    (hM : ∀ x ∈ M, x ∈ S) : ∑ a ∈ S, M.count a = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    have hxS : x ∈ S := hM x (Multiset.mem_cons_self _ _)
    have iht := ih fun y hy => hM y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.card_cons, ← iht]
    have hterm : ∀ a ∈ S, (x ::ₘ t).count a = (if a = x then 1 else 0) + t.count a := by
      intro a _
      by_cases hax : a = x
      · subst hax; rw [Multiset.count_cons_self, ite_eq_left rfl]; exact Nat.add_comm _ 1
      · rw [Multiset.count_cons_of_ne hax, ite_eq_right hax, Nat.zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' S x,
      ite_eq_left hxS]
    exact Nat.add_comm 1 _

/-- Lower bound `r ^ L.card ≤ L.prod` when every element of `L : Multiset ℝ` is at least `r ≥ 0`. -/
private lemma multiset_pow_card_le_prod {r : ℝ} (hr : 0 ≤ r) (L : Multiset ℝ)
    (hL : ∀ x ∈ L, r ≤ x) : r ^ L.card ≤ L.prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    have hx := hL x (Multiset.mem_cons_self _ _)
    have ih' := ih fun y hy => hL y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    exact mul_le_mul hx ih' (pow_nonneg hr _) (le_trans hr hx)

/-- Upper bound `L.prod ≤ M ^ L.card` when every element of `L : Multiset ℝ` lies in `[0, M]`. -/
private lemma multiset_prod_le_pow_card {M : ℝ} (hM : 0 ≤ M) (L : Multiset ℝ)
    (hL : ∀ x ∈ L, 0 ≤ x ∧ x ≤ M) : L.prod ≤ M ^ L.card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    have hx := hL x (Multiset.mem_cons_self _ _)
    have ih' := ih fun y hy => hL y (Multiset.mem_cons_of_mem hy)
    simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul hx.2 ih'
      (Multiset.prod_nonneg fun y hy => (hL y (Multiset.mem_cons_of_mem hy)).1) hM

/-- Rouché-type ultrametric multiplicity lower bound: if `F'` is sufficiently close to `F₀'` on the
ball of radius `R` containing all roots of `F₀'`, then the ball `B(α, r)` contains at least
`m(α) = count α (aroots F₀)` roots of `F'`. -/
private lemma cluster_count_le_card {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {F₀ F₀' F' : K[X]} {N : ℕ}
    (hF₀'_monic : F₀'.Monic) (hF'_monic : F'.Monic)
    (haroots_F₀' : F₀'.aroots (NormedAlgCl K) = F₀.aroots (NormedAlgCl K))
    (hcard_F₀ : (F₀.aroots (NormedAlgCl K)).card = N)
    {S₀ : Finset (NormedAlgCl K)} (hS₀_eq : S₀ = (F₀.aroots (NormedAlgCl K)).toFinset)
    {sepRadius R d_min d_max s r m_eval δ : ℝ} {s_elt : NormedAlgCl K}
    (hs_eq : s = ‖s_elt‖) (hs_pos : 0 < s) (hs_lt_one : s < 1) (hs_lt_sep : s < sepRadius)
    (hr_lt_s : r < s) (hr_lt_sep : r < sepRadius)
    (hR1 : 1 ≤ R) (hR_roots : ∀ γ ∈ S₀, ‖γ‖ ≤ R)
    (hsep_le : ∀ γ ∈ S₀, ∀ γ' ∈ S₀, γ' ≠ γ → 2 * sepRadius ≤ ‖γ' - γ‖)
    (hd_min_pos : 0 < d_min) (hd_min_le_one : d_min ≤ 1) (hd_min_le_sep : d_min ≤ 2 * sepRadius)
    (hd_max_pos : 0 < d_max) (hd_max_ge_one : 1 ≤ d_max) (hd_max_ge_2R : 2 * R ≤ d_max)
    (hs_lt_ratio : s * d_max ^ N < d_min ^ N)
    (hm_eval_le : ∀ γ ∈ S₀, m_eval ≤ ‖Polynomial.aeval (γ + s_elt) F₀'‖)
    (hδ_m : δ * R ^ N < m_eval)
    (hdiff_aeval : ∀ x : NormedAlgCl K, ‖x‖ ≤ R →
      ‖Polynomial.aeval x F' - Polynomial.aeval x F₀'‖ < δ * R ^ N)
    (huniq_F' : ∀ β ∈ F'.aroots (NormedAlgCl K), ∃! γ, γ ∈ S₀ ∧ β ∈ Metric.ball γ r)
    (hsum_c : ∑ γ ∈ S₀, ((F'.aroots (NormedAlgCl K)).filter (fun β => β ∈ Metric.ball γ r)).card = N)
    {α : NormedAlgCl K} (hα : α ∈ S₀) :
    (F₀.aroots (NormedAlgCl K)).count α ≤
      ((F'.aroots (NormedAlgCl K)).filter (fun β => β ∈ Metric.ball α r)).card := by
  let B : NormedAlgCl K → Multiset (NormedAlgCl K) :=
    fun γ => (F'.aroots (NormedAlgCl K)).filter (fun β => β ∈ Metric.ball γ r)
  let c : NormedAlgCl K → ℕ := fun γ => (B γ).card
  let m : NormedAlgCl K → ℕ := fun γ => (F₀.aroots (NormedAlgCl K)).count γ
  change m α ≤ c α
  by_contra hlt
  have hc_le : c α ≤ m α - 1 := by omega
  have hm_pos : 1 ≤ m α := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hS₀_eq ▸ hα))
  let z := α + s_elt
  have hz_R : ‖z‖ ≤ R := by
    refine le_trans (IsUltrametricDist.norm_add_le_max α s_elt) (max_le (hR_roots α hα) ?_)
    exact le_trans (hs_eq ▸ hs_lt_one.le) hR1
  have heval_eq : ‖Polynomial.aeval z F'‖ = ‖Polynomial.aeval z F₀'‖ := by
    have hdiff : ‖Polynomial.aeval z F' - Polynomial.aeval z F₀'‖ < ‖Polynomial.aeval z F₀'‖ :=
      lt_of_lt_of_le (lt_trans (hdiff_aeval z hz_R) hδ_m) (hm_eval_le α hα)
    have hadd : Polynomial.aeval z F' =
        (Polynomial.aeval z F' - Polynomial.aeval z F₀') + Polynomial.aeval z F₀' := by ring
    conv_lhs => rw [hadd]
    exact ultrametric_norm_add_eq_right hdiff
  have hnorm_z_self : ‖z - α‖ = s := by dsimp [z]; rw [add_sub_cancel_left, ← hs_eq]
  have hnorm_z_other : ∀ α' ∈ S₀, α' ≠ α → ‖z - α'‖ = ‖α - α'‖ := by
    intro α' hα' hne
    have hlt_s : ‖s_elt‖ < ‖α - α'‖ := by
      have hs_le := hsep_le α hα α' hα' hne
      rw [norm_sub_rev] at hs_le
      rw [← hs_eq]; linarith
    have hsub : z - α' = s_elt + (α - α') := by dsimp [z]; ring
    rw [hsub]
    exact ultrametric_norm_add_eq_right hlt_s
  have hnorm_z_ball : ∀ α' ∈ S₀, ∀ β ∈ B α',
      ‖z - β‖ = if α' = α then s else ‖α - α'‖ := by
    intro α' hα' β hβ
    rw [Multiset.mem_filter] at hβ
    have hβ_dist : ‖β - α'‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hβ.2
    by_cases hαeq : α' = α
    · subst hαeq
      rw [ite_eq_left rfl]
      have hsub : z - β = (α' - β) + s_elt := by dsimp [z]; ring
      have hlt_r : ‖α' - β‖ < ‖s_elt‖ := by
        rw [norm_sub_rev, ← hs_eq]; exact lt_trans hβ_dist hr_lt_s
      rw [hsub, hs_eq]
      exact ultrametric_norm_add_eq_right hlt_r
    · rw [ite_eq_right hαeq]
      have hsub : z - β = (s_elt + (α' - β)) + (α - α') := by dsimp [z]; ring
      have h1 : ‖s_elt + (α' - β)‖ < ‖α - α'‖ := by
        have htri : ‖s_elt + (α' - β)‖ ≤ max ‖s_elt‖ ‖α' - β‖ :=
          IsUltrametricDist.norm_add_le_max _ _
        have hmax : max ‖s_elt‖ ‖α' - β‖ < sepRadius := by
          rw [norm_sub_rev, ← hs_eq]
          exact max_lt hs_lt_sep (lt_trans hβ_dist hr_lt_sep)
        have hs_le := hsep_le α hα α' hα' hαeq
        rw [norm_sub_rev] at hs_le
        linarith
      rw [hsub]
      exact ultrametric_norm_add_eq_right h1
  have hLHS_ge : s ^ (m α - 1) * d_min ^ N ≤ ‖Polynomial.aeval z F'‖ := by
    rw [norm_aeval_eq_prod_norm_sub_aroots hF'_monic z,
      multiset_prod_eq_prod_filter_unique S₀ (fun γ β => β ∈ Metric.ball γ r)
        (F'.aroots (NormedAlgCl K)) huniq_F' (fun β => ‖z - β‖)]
    have hclust : ∀ α' ∈ S₀,
        ((B α').map (fun β => ‖z - β‖)).prod = (if α' = α then s else ‖α - α'‖) ^ c α' := by
      intro α' hα'
      have hrep : (B α').map (fun β => ‖z - β‖) =
          Multiset.replicate (B α').card (if α' = α then s else ‖α - α'‖) :=
        Multiset.eq_replicate.mpr ⟨Multiset.card_map _ _, fun _ hβ => by
          obtain ⟨β, hβm, rfl⟩ := Multiset.mem_map.mp hβ
          exact hnorm_z_ball α' hα' _ hβm⟩
      rw [hrep, Multiset.prod_replicate]
    rw [Finset.prod_congr rfl hclust, ← Finset.mul_prod_erase S₀ _ hα, ite_eq_left rfl]
    have hs_pow : s ^ (m α - 1) ≤ s ^ c α := pow_le_pow_of_le_one hs_pos.le hs_lt_one.le hc_le
    have hother_ge : d_min ^ N ≤ ∏ α' ∈ S₀.erase α, (if α' = α then s else ‖α - α'‖) ^ c α' := by
      have heach : ∀ α' ∈ S₀.erase α,
          d_min ^ c α' ≤ (if α' = α then s else ‖α - α'‖) ^ c α' := by
        intro α' hα'
        have hne : α' ≠ α := (Finset.mem_erase.mp hα').1
        have hα'S : α' ∈ S₀ := (Finset.mem_erase.mp hα').2
        rw [ite_eq_right hne]
        refine pow_le_pow_left₀ hd_min_pos.le ?_ (c α')
        have h2 := hsep_le α hα α' hα'S hne
        rw [norm_sub_rev] at h2
        exact le_trans hd_min_le_sep h2
      have h1 : d_min ^ (∑ α' ∈ S₀.erase α, c α') ≤
          ∏ α' ∈ S₀.erase α, (if α' = α then s else ‖α - α'‖) ^ c α' := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hd_min_pos.le _) heach
      have hsum_le : ∑ α' ∈ S₀.erase α, c α' ≤ N := by
        rw [← hsum_c]
        exact Finset.sum_le_sum_of_subset (Finset.erase_subset α S₀)
      exact le_trans (pow_le_pow_of_le_one hd_min_pos.le hd_min_le_one hsum_le) h1
    exact mul_le_mul hs_pow hother_ge (pow_nonneg hd_min_pos.le N) (pow_nonneg hs_pos.le _)
  have hRHS_le : ‖Polynomial.aeval z F₀'‖ ≤ s ^ m α * d_max ^ N := by
    rw [norm_aeval_eq_prod_norm_sub_aroots hF₀'_monic z, haroots_F₀']
    have hmap_le : ∀ (M : Multiset (NormedAlgCl K)),
        (∀ γ ∈ M, γ ∈ S₀) →
        (M.map (fun γ => ‖z - γ‖)).prod =
          s ^ (M.count α) * ((M.filter (fun γ => γ ≠ α)).map (fun γ => ‖z - γ‖)).prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons γ t ih =>
        intro ht
        have iht := ih fun x hx => ht x (Multiset.mem_cons_of_mem hx)
        by_cases hγα : γ = α
        · subst hγα
          rw [Multiset.map_cons, Multiset.prod_cons, iht, Multiset.count_cons_self,
            Multiset.filter_cons_of_neg _ (by simp), hnorm_z_self, pow_succ']
          ring
        · rw [Multiset.map_cons, Multiset.prod_cons, iht, Multiset.count_cons_of_ne (Ne.symm hγα),
            Multiset.filter_cons_of_pos (p := fun γ => γ ≠ α) t hγα,
            Multiset.map_cons, Multiset.prod_cons]
          ring
    rw [hmap_le (F₀.aroots (NormedAlgCl K)) (fun γ hγ => hS₀_eq ▸ Multiset.mem_toFinset.mpr hγ)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs_pos.le _)
    have heach : ∀ x ∈ ((F₀.aroots (NormedAlgCl K)).filter (fun γ => γ ≠ α)).map
        (fun γ => ‖z - γ‖), 0 ≤ x ∧ x ≤ d_max := by
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨γ, hγ, rfl⟩ := hx
      rw [Multiset.mem_filter] at hγ
      have hγS : γ ∈ S₀ := hS₀_eq ▸ Multiset.mem_toFinset.mpr hγ.1
      rw [hnorm_z_other γ hγS hγ.2]
      refine ⟨norm_nonneg _, ?_⟩
      have htri : ‖α - γ‖ ≤ max ‖α‖ ‖-γ‖ := by
        have : α - γ = α + (-γ) := by ring
        conv_lhs => rw [this]
        exact IsUltrametricDist.norm_add_le_max _ _
      rw [norm_neg] at htri
      have h2R : max ‖α‖ ‖γ‖ ≤ 2 * R := by
        have := max_le (hR_roots α hα) (hR_roots γ hγS); linarith
      exact le_trans htri (le_trans h2R hd_max_ge_2R)
    have hprod_le : (((F₀.aroots (NormedAlgCl K)).filter (fun γ => γ ≠ α)).map
        (fun γ => ‖z - γ‖)).prod ≤
        d_max ^ (((F₀.aroots (NormedAlgCl K)).filter (fun γ => γ ≠ α)).card) := by
      simpa [Multiset.card_map] using multiset_prod_le_pow_card hd_max_pos.le _ heach
    have hcard_le : ((F₀.aroots (NormedAlgCl K)).filter (fun γ => γ ≠ α)).card ≤ N :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq hcard_F₀
    exact le_trans hprod_le (pow_le_pow_right₀ hd_max_ge_one hcard_le)
  have hstrict : s ^ m α * d_max ^ N < s ^ (m α - 1) * d_min ^ N := by
    have hm1 : m α = (m α - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    conv_lhs => rw [hm1, pow_succ, mul_assoc]
    exact mul_lt_mul_of_pos_left hs_lt_ratio (pow_pos hs_pos _)
  rw [heval_eq] at hLHS_ge
  linarith

/-- Krasner's lemma + tame discriminant tower invariance on a single root cluster `B α`:
if `B α` has cardinality `m(α) < p` and lies in `Metric.ball α r` with `r < 2 * sepRadius`,
then every `β ∈ B α` has the same normalized wild term as `α`. -/
private lemma cluster_localWildTerm_sum_eq (p : ℕ) [Fact p.Prime] (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {F₀ F' : K[X]} (hF₀ : F₀ ≠ 0) (hF'_ne0 : F' ≠ 0)
    {S₀ : Finset (NormedAlgCl K)} (hS₀_eq : S₀ = (F₀.aroots (NormedAlgCl K)).toFinset)
    {sepRadius r : ℝ} (hsep_pos : 0 < sepRadius) (hr_lt_sep : r < sepRadius)
    (hsep_le : ∀ γ ∈ S₀, ∀ γ' ∈ S₀, γ' ≠ γ → 2 * sepRadius ≤ ‖γ' - γ‖)
    {α : NormedAlgCl K} (hα : α ∈ S₀)
    (hm_lt : (F₀.aroots (NormedAlgCl K)).count α < p)
    (heq_cm : ((F'.aroots (NormedAlgCl K)).filter (fun β => β ∈ Metric.ball α r)).card =
      (F₀.aroots (NormedAlgCl K)).count α) :
    (((F'.aroots (NormedAlgCl K)).filter (fun β => β ∈ Metric.ball α r)).map
        fun β : NormedAlgCl K =>
          (localWildTerm p K K⟮β⟯ : ℚ) / (Module.finrank K K⟮β⟯ : ℚ)).sum =
      ((F₀.aroots (NormedAlgCl K)).count α : ℚ) *
        ((localWildTerm p K K⟮α⟯ : ℚ) / (Module.finrank K K⟮α⟯ : ℚ)) := by
  let Bα := (F'.aroots (NormedAlgCl K)).filter (fun β => β ∈ Metric.ball α r)
  have hterm_eq : ∀ β ∈ Bα,
      (localWildTerm p K K⟮β⟯ : ℚ) / (Module.finrank K K⟮β⟯ : ℚ) =
        (localWildTerm p K K⟮α⟯ : ℚ) / (Module.finrank K K⟮α⟯ : ℚ) := by
    intro β hβ
    have hβ_mem := Multiset.mem_filter.mp hβ
    have hβ_root : Polynomial.aeval β F' = 0 := (Polynomial.mem_aroots.mp hβ_mem.1).2
    have hβ_ball : β ∈ Metric.ball α r := hβ_mem.2
    have hβ_dist : ‖β - α‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hβ_ball
    have hML : K⟮α⟯ ≤ K⟮β⟯ := by
      refine krasner_adjoin_le (p := p) fun α' hne hroot' => ?_
      have hdvd : minpoly K α ∣ F₀ :=
        minpoly.dvd K α (Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp (hS₀_eq ▸ hα))).2
      obtain ⟨q, hq⟩ := hdvd
      have hα'F₀ : Polynomial.aeval α' F₀ = 0 := by rw [hq, map_mul, hroot', zero_mul]
      have hα'S : α' ∈ S₀ := hS₀_eq ▸ Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hF₀, hα'F₀⟩)
      have hsep := hsep_le α hα α' hα'S hne
      have hr_lt : r < 2 * sepRadius := by linarith
      exact lt_trans hβ_dist (lt_of_lt_of_le hr_lt hsep)
    have hconj_ball : ∀ β' : NormedAlgCl K, Polynomial.aeval β' F' = 0 →
        ‖β' - α‖ = ‖β - α‖ → β' ∈ Metric.ball α r := by
      intro β' _ hnorm_eq
      rw [Metric.mem_ball, dist_eq_norm, hnorm_eq]
      exact hβ_dist
    have hdeg_le : Module.finrank K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) ≤ Bα.card :=
      finrank_towerTop_le_of_cluster (p := p) hF'_ne0 hML hβ_root hconj_ball hβ_ball
    have hdeg_lt_p : Module.finrank K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) < p := by
      rw [show Bα.card = (F₀.aroots (NormedAlgCl K)).count α from heq_cm] at hdeg_le
      exact lt_of_le_of_lt hdeg_le hm_lt
    let 𝒪M := LocalValRing p K K⟮α⟯
    let 𝒪L := LocalValRing p K (TowerTop K⟮α⟯ K⟮β⟯ hML)
    let e₁ := Ideal.ramificationIdx (IsLocalRing.maximalIdeal 𝒪L) 𝒪M
    have he₁_mul := ramificationIdx_mul_inertiaDeg_eq_finrank
      𝒪M K⟮α⟯ 𝒪L (TowerTop K⟮α⟯ K⟮β⟯ hML)
      (hTowerABL := LocalValRing.instIsScalarTowerField p K K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML))
      (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML))
      (hFracAM := LocalValRing.instIsFractionRing p K K⟮α⟯)
      (hFracBL := LocalValRing.instIsFractionRing p K (TowerTop K⟮α⟯ K⟮β⟯ hML))
    have he₁_pos : 0 < e₁ :=
      ramificationIdx_pos_of_dvr 𝒪M K⟮α⟯ 𝒪L (TowerTop K⟮α⟯ K⟮β⟯ hML)
        (hTowerABL := LocalValRing.instIsScalarTowerField p K K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML))
        (hTowerAML := LocalValRing.instIsScalarTowerBaseField p K K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML))
        (hFracAM := LocalValRing.instIsFractionRing p K K⟮α⟯)
        (hFracBL := LocalValRing.instIsFractionRing p K (TowerTop K⟮α⟯ K⟮β⟯ hML))
    have he₁_le : e₁ ≤ Module.finrank K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) := by
      have hf₁_pos : 0 < Ideal.inertiaDeg (IsLocalRing.maximalIdeal 𝒪L) 𝒪M := by
        have hpos : 0 < Module.finrank K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) := Module.finrank_pos
        rw [← he₁_mul] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      calc e₁ = e₁ * 1 := (mul_one e₁).symm
        _ ≤ e₁ * Ideal.inertiaDeg (IsLocalRing.maximalIdeal 𝒪L) 𝒪M := Nat.mul_le_mul_left e₁ hf₁_pos
        _ = Module.finrank K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) := he₁_mul
    have htame : ¬ p ∣ e₁ :=
      Nat.not_dvd_of_pos_of_lt he₁_pos (lt_of_le_of_lt he₁_le hdeg_lt_p)
    have hwild_eq : localWildTerm p K K⟮β⟯ =
        (Module.finrank K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) : ℤ) * localWildTerm p K K⟮α⟯ := by
      rw [localWildTerm_congr p K (TowerTop.equiv K⟮α⟯ K⟮β⟯ hML)]
      exact localWildTerm_tower_of_tame p K K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) htame
    have hfin_eq : Module.finrank K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) * Module.finrank K K⟮α⟯ =
        Module.finrank K K⟮β⟯ :=
      TowerTop.finrank_eq K⟮α⟯ K⟮β⟯ hML
    have hd0 : (Module.finrank K K⟮α⟯ : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := K⟮α⟯)).ne'
    have hd1 : (Module.finrank K⟮α⟯ (TowerTop K⟮α⟯ K⟮β⟯ hML) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (Module.finrank_pos (R := K⟮α⟯) (M := TowerTop K⟮α⟯ K⟮β⟯ hML)).ne'
    rw [hwild_eq, ← hfin_eq]
    push_cast
    field_simp [hd0, hd1]
  have hrep : Bα.map (fun β => (localWildTerm p K K⟮β⟯ : ℚ) / (Module.finrank K K⟮β⟯ : ℚ)) =
      Multiset.replicate Bα.card
        ((localWildTerm p K K⟮α⟯ : ℚ) / (Module.finrank K K⟮α⟯ : ℚ)) :=
    Multiset.eq_replicate.mpr ⟨Multiset.card_map _ _, fun _ hβ => by
      obtain ⟨β, hβm, rfl⟩ := Multiset.mem_map.mp hβ
      exact hterm_eq β hβm⟩
  rw [show ((F'.aroots (NormedAlgCl K)).filter (fun β => β ∈ Metric.ball α r)) = Bα from rfl,
    hrep, Multiset.sum_replicate, nsmul_eq_mul, heq_cm]

private lemma w_K_poly_locally_constant_pos (p : ℕ) [Fact p.Prime] (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {F₀ : K[X]} (hF₀ : F₀ ≠ 0) (hN_pos : 0 < F₀.natDegree)
    (hp_lt : ∀ α ∈ F₀.aroots (NormedAlgCl K),
      (F₀.aroots (NormedAlgCl K)).count α < p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : K[X], F.natDegree ≤ F₀.natDegree →
      (∀ i, ‖F.coeff i - F₀.coeff i‖ < ε) → w_K_poly p K F = w_K_poly p K F₀ := by
    classical
    let N := F₀.natDegree
    change 0 < N at hN_pos
    let F₀' : K[X] := Polynomial.C F₀.leadingCoeff⁻¹ * F₀
    have hlc0 : F₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF₀
    have hF₀'_monic : F₀'.Monic := by
      dsimp only [F₀']
      rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit (inv_ne_zero hlc0).isUnit,
        inv_mul_cancel₀ hlc0]
    have hF₀'_ne0 : F₀' ≠ 0 := hF₀'_monic.ne_zero
    have hF₀'_deg : F₀'.natDegree = N := Polynomial.natDegree_C_mul (inv_ne_zero hlc0)
    have haroots_F₀' : F₀'.aroots (NormedAlgCl K) = F₀.aroots (NormedAlgCl K) :=
      Polynomial.aroots_C_mul _ (inv_ne_zero hlc0)
    let S₀ : Finset (NormedAlgCl K) := (F₀.aroots (NormedAlgCl K)).toFinset
    have hS₀_card : 0 < (F₀.aroots (NormedAlgCl K)).card := by
      rw [Polynomial.aroots_def, IsAlgClosed.card_roots_map_eq_natDegree_of_injective F₀
        (FaithfulSMul.algebraMap_injective K (NormedAlgCl K))]
      exact hN_pos
    have hS₀_ne : S₀.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 : F₀.aroots (NormedAlgCl K) = 0 := Multiset.toFinset_eq_empty.mp hemp
      rw [h0, Multiset.card_zero] at hS₀_card
      exact Nat.lt_irrefl 0 hS₀_card
    let sepRadius : ℝ :=
      if h : S₀.offDiag.Nonempty then (S₀.offDiag.inf' h (fun q => ‖q.1 - q.2‖)) / 2 else 1
    have hsep_pos : 0 < sepRadius := by
      dsimp [sepRadius]
      split_ifs with h
      · apply div_pos _ zero_lt_two
        rw [Finset.lt_inf'_iff]
        intro q hq
        rw [Finset.mem_offDiag] at hq
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hq.2.2)
      · exact zero_lt_one
    have hsep_le : ∀ α ∈ S₀, ∀ α' ∈ S₀, α' ≠ α → 2 * sepRadius ≤ ‖α' - α‖ := by
      intro α hα α' hα' hne
      have hne_off : (α', α) ∈ S₀.offDiag := Finset.mem_offDiag.mpr ⟨hα', hα, hne⟩
      have hne_ne : S₀.offDiag.Nonempty := ⟨(α', α), hne_off⟩
      have hinf := Finset.inf'_le (fun q : NormedAlgCl K × NormedAlgCl K => ‖q.1 - q.2‖) hne_off
      dsimp [sepRadius]
      rw [dite_eq_left hne_ne]
      linarith
    let R : ℝ :=
      1 + (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN_pos⟩ (fun i => ‖F₀'.coeff i‖) +
        S₀.sup' hS₀_ne (fun α => ‖α‖)
    have hR1 : 1 ≤ R := by
      dsimp [R]
      have h1 : 0 ≤ (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN_pos⟩
          (fun i => ‖F₀'.coeff i‖) :=
        le_trans (norm_nonneg (F₀'.coeff 0))
          (Finset.le_sup' (fun i => ‖F₀'.coeff i‖) (Finset.mem_range.mpr hN_pos))
      have h2 : 0 ≤ S₀.sup' hS₀_ne (fun α => ‖α‖) := by
        obtain ⟨α₀, hα₀⟩ := hS₀_ne
        exact le_trans (norm_nonneg α₀) (Finset.le_sup' (fun α => ‖α‖) hα₀)
      linarith
    have hR_roots : ∀ α ∈ S₀, ‖α‖ ≤ R := by
      intro α hα
      have h1 : ‖α‖ ≤ S₀.sup' hS₀_ne (fun γ => ‖γ‖) := Finset.le_sup' (fun γ => ‖γ‖) hα
      have h2 : 0 ≤ (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN_pos⟩
          (fun i => ‖F₀'.coeff i‖) :=
        le_trans (norm_nonneg (F₀'.coeff 0))
          (Finset.le_sup' (fun i => ‖F₀'.coeff i‖) (Finset.mem_range.mpr hN_pos))
      dsimp [R]; linarith
    let d_min : ℝ := min 1 (2 * sepRadius)
    let d_max : ℝ := max 1 (2 * R)
    have hd_min_pos : 0 < d_min := lt_min zero_lt_one (by linarith)
    have hd_max_pos : 0 < d_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hd_min_le_one : d_min ≤ 1 := min_le_left _ _
    have hd_max_ge_one : 1 ≤ d_max := le_max_left _ _
    let s_bound : ℝ := min (min 1 sepRadius) ((d_min ^ N) / (2 * d_max ^ N))
    have hs_bound_pos : 0 < s_bound := by
      apply lt_min (lt_min zero_lt_one hsep_pos)
      exact div_pos (pow_pos hd_min_pos N) (mul_pos zero_lt_two (pow_pos hd_max_pos N))
    have hp_lt_one : ‖(p : K)‖ < 1 := by
      have hp_eq : (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) := by simp
      rw [hp_eq, norm_algebraMap']
      exact Padic.norm_p_lt_one
    have hp_pos : 0 < ‖(p : K)‖ := by
      have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
      rw [norm_pos_iff]
      exact (@Nat.cast_ne_zero K _ hchar p).mpr (Fact.out : p.Prime).ne_zero
    obtain ⟨k_exp, hk_exp⟩ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : K)) hp_lt_one).eventually
        (gt_mem_nhds hs_bound_pos) |>.exists
    let s_elt : NormedAlgCl K := algebraMap K (NormedAlgCl K) ((p : K) ^ k_exp)
    let s : ℝ := ‖s_elt‖
    have hs_pos : 0 < s := by
      dsimp [s, s_elt]
      rw [norm_algebraMap', norm_pow]
      exact pow_pos hp_pos k_exp
    have hs_lt : s < s_bound := by
      dsimp [s, s_elt]
      rw [norm_algebraMap', norm_pow]
      exact hk_exp
    have hs_lt_one : s < 1 := lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have hs_lt_sep : s < sepRadius :=
      lt_of_lt_of_le hs_lt (le_trans (min_le_left _ _) (min_le_right _ _))
    have hs_lt_ratio : s * d_max ^ N < d_min ^ N := by
      have h1 : s < d_min ^ N / (2 * d_max ^ N) := lt_of_lt_of_le hs_lt (min_le_right _ _)
      have h2 : s * (2 * d_max ^ N) < d_min ^ N :=
        (lt_div_iff₀ (mul_pos zero_lt_two (pow_pos hd_max_pos N))).mp h1
      nlinarith [pow_pos hd_max_pos N]
    let r : ℝ := s / 2
    have hr_pos : 0 < r := div_pos hs_pos zero_lt_two
    have hr_lt_s : r < s := by dsimp [r]; linarith
    have hr_lt_sep : r < sepRadius := lt_trans hr_lt_s hs_lt_sep
    let m_eval : ℝ := S₀.inf' hS₀_ne (fun α => ‖Polynomial.aeval (α + s_elt) F₀'‖)
    have hm_eval_pos : 0 < m_eval := by
      dsimp [m_eval]
      rw [Finset.lt_inf'_iff]
      intro α hα
      rw [norm_pos_iff]
      intro hev
      have hroot : α + s_elt ∈ F₀'.aroots (NormedAlgCl K) :=
        Polynomial.mem_aroots.mpr ⟨hF₀'_ne0, hev⟩
      rw [haroots_F₀'] at hroot
      have hmemS₀ : α + s_elt ∈ S₀ := Multiset.mem_toFinset.mpr hroot
      by_cases heq : α + s_elt = α
      · have hs0 : s_elt = 0 := by simpa using heq
        dsimp [s] at hs_pos
        rw [hs0, norm_zero] at hs_pos
        exact lt_irrefl 0 hs_pos
      · have hdist := hsep_le α hα (α + s_elt) hmemS₀ heq
        rw [add_sub_cancel_left] at hdist
        exact absurd (lt_trans hs_lt_sep (by linarith)) (lt_irrefl _)
    let δ : ℝ := min 1 (min (r ^ N / (2 * R ^ N)) (m_eval / (2 * R ^ N)))
    have hδ_pos : 0 < δ := by
      apply lt_min zero_lt_one
      apply lt_min
      · exact div_pos (pow_pos hr_pos N) (mul_pos zero_lt_two (pow_pos (by linarith) N))
      · exact div_pos hm_eval_pos (mul_pos zero_lt_two (pow_pos (by linarith) N))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_R : δ * R ^ N < r ^ N := by
      have h1 : δ ≤ r ^ N / (2 * R ^ N) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : δ * (2 * R ^ N) ≤ r ^ N :=
        (le_div_iff₀ (mul_pos zero_lt_two (pow_pos (by linarith) N))).mp h1
      nlinarith [pow_pos hr_pos N]
    have hδ_m : δ * R ^ N < m_eval := by
      have h1 : δ ≤ m_eval / (2 * R ^ N) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : δ * (2 * R ^ N) ≤ m_eval :=
        (le_div_iff₀ (mul_pos zero_lt_two (pow_pos (by linarith) N))).mp h1
      nlinarith
    let L₀ : ℝ := ‖F₀.leadingCoeff‖
    have hL₀_pos : 0 < L₀ := norm_pos_iff.mpr hlc0
    let M_coeff : ℝ := 1 +
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        (fun i => ‖F₀.coeff i‖)
    have hM_coeff_pos : 0 < M_coeff := by
      have h0 : 0 ≤ (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          (fun i => ‖F₀.coeff i‖) :=
        le_trans (norm_nonneg (F₀.coeff 0))
          (Finset.le_sup' (fun i => ‖F₀.coeff i‖) (Finset.mem_range.mpr (Nat.succ_pos N)))
      dsimp [M_coeff]; linarith
    let ε : ℝ := min (L₀ / 2) (min (δ * L₀ / 2) (δ * L₀ ^ 2 / (2 * M_coeff)))
    have hε_pos : 0 < ε := by
      apply lt_min (div_pos hL₀_pos zero_lt_two)
      apply lt_min
      · exact div_pos (mul_pos hδ_pos hL₀_pos) zero_lt_two
      · exact div_pos (mul_pos hδ_pos (pow_pos hL₀_pos 2)) (mul_pos zero_lt_two hM_coeff_pos)
    refine ⟨ε, hε_pos, fun F hF_deg hclose => ?_⟩
    have hF_lead_eq : ‖F.coeff N‖ = L₀ := by
      have hlt : ‖F.coeff N - F₀.leadingCoeff‖ < L₀ := by
        have h1 : ‖F.coeff N - F₀.coeff N‖ < ε := hclose N
        have h2 : ε ≤ L₀ / 2 := min_le_left _ _
        change ‖F.coeff N - F₀.coeff N‖ < L₀
        linarith
      have hsum : F.coeff N = (F.coeff N - F₀.leadingCoeff) + F₀.leadingCoeff := by ring
      conv_lhs => rw [hsum]
      exact ultrametric_norm_add_eq_right hlt
    have hF_coeffN_ne0 : F.coeff N ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hF_lead_eq
      exact hL₀_pos.ne' hF_lead_eq.symm
    have hF_natDeg : F.natDegree = N := by
      apply le_antisymm hF_deg
      exact Polynomial.le_natDegree_of_ne_zero hF_coeffN_ne0
    have hF_ne0 : F ≠ 0 := fun h0 => by rw [h0, Polynomial.coeff_zero] at hF_coeffN_ne0; exact hF_coeffN_ne0 rfl
    have hF_lc : F.leadingCoeff = F.coeff N := by rw [Polynomial.leadingCoeff, hF_natDeg]
    let F' : K[X] := Polynomial.C F.leadingCoeff⁻¹ * F
    have hF'_monic : F'.Monic := by
      have hFlc : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_ne0
      dsimp only [F']
      rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit (inv_ne_zero hFlc).isUnit,
        inv_mul_cancel₀ hFlc]
    have hF'_ne0 : F' ≠ 0 := hF'_monic.ne_zero
    have hF'_deg : F'.natDegree = N := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hF_ne0)),
        hF_natDeg]
    have hF'_close : ∀ i < N, ‖F'.coeff i - F₀'.coeff i‖ < δ := by
      intro i hiN
      have hsplit : F'.coeff i - F₀'.coeff i =
          F.leadingCoeff⁻¹ * (F.coeff i - F₀.coeff i) +
            (F₀.leadingCoeff - F.leadingCoeff) *
              (F.leadingCoeff⁻¹ * F₀.leadingCoeff⁻¹ * F₀.coeff i) := by
        simp only [F', F₀', Polynomial.coeff_C_mul]
        field_simp [hlc0, Polynomial.leadingCoeff_ne_zero.mpr hF_ne0]
        ring
      rw [hsplit]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [norm_mul, norm_inv, hF_lc, hF_lead_eq]
        have h1 : ε ≤ δ * L₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 : ‖F.coeff i - F₀.coeff i‖ < δ * L₀ / 2 := lt_of_lt_of_le (hclose i) h1
        have h3 : L₀⁻¹ * ‖F.coeff i - F₀.coeff i‖ < L₀⁻¹ * (δ * L₀ / 2) :=
          mul_lt_mul_of_pos_left h2 (inv_pos.mpr hL₀_pos)
        calc L₀⁻¹ * ‖F.coeff i - F₀.coeff i‖ < L₀⁻¹ * (δ * L₀ / 2) := h3
          _ = δ / 2 := by field_simp [hL₀_pos.ne']
          _ < δ := by linarith
      · rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hF_lc, hF_lead_eq]
        have h1 : ε ≤ δ * L₀ ^ 2 / (2 * M_coeff) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hdiff_lt : ‖F₀.leadingCoeff - F.coeff N‖ < δ * L₀ ^ 2 / (2 * M_coeff) := by
          rw [norm_sub_rev]
          exact lt_of_lt_of_le (hclose N) h1
        have hci_le : ‖F₀.coeff i‖ ≤ M_coeff := by
          have hmem : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hiN)
          have hs := Finset.le_sup' (fun j => ‖F₀.coeff j‖) hmem
          dsimp [M_coeff]; linarith
        calc ‖F₀.leadingCoeff - F.coeff N‖ * (L₀⁻¹ * L₀⁻¹ * ‖F₀.coeff i‖)
            ≤ ‖F₀.leadingCoeff - F.coeff N‖ * (L₀⁻¹ * L₀⁻¹ * M_coeff) := by
              gcongr
          _ < (δ * L₀ ^ 2 / (2 * M_coeff)) * (L₀⁻¹ * L₀⁻¹ * M_coeff) := by
              refine mul_lt_mul_of_pos_right hdiff_lt ?_
              exact mul_pos (mul_pos (inv_pos.mpr hL₀_pos) (inv_pos.mpr hL₀_pos)) hM_coeff_pos
          _ = δ / 2 := by field_simp [hL₀_pos.ne', hM_coeff_pos.ne']
          _ < δ := by linarith
    have hF'_bound : ∀ i < N, ‖F'.coeff i‖ < R := by
      intro i hiN
      have htri : ‖F'.coeff i‖ ≤ max ‖F'.coeff i - F₀'.coeff i‖ ‖F₀'.coeff i‖ := by
        have hsub : F'.coeff i = (F'.coeff i - F₀'.coeff i) + F₀'.coeff i := by ring
        conv_lhs => rw [hsub]
        exact IsUltrametricDist.norm_add_le_max _ _
      have h1 : ‖F'.coeff i - F₀'.coeff i‖ < 1 := lt_of_lt_of_le (hF'_close i hiN) hδ_le1
      have h2 : ‖F₀'.coeff i‖ ≤ (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN_pos⟩
          (fun j => ‖F₀'.coeff j‖) :=
        Finset.le_sup' (fun j => ‖F₀'.coeff j‖) (Finset.mem_range.mpr hiN)
      have h3 : 0 ≤ S₀.sup' hS₀_ne (fun α => ‖α‖) := by
        obtain ⟨α₀, hα₀⟩ := hS₀_ne
        exact le_trans (norm_nonneg α₀) (Finset.le_sup' (fun α => ‖α‖) hα₀)
      have hlt : max ‖F'.coeff i - F₀'.coeff i‖ ‖F₀'.coeff i‖ < R := by
        rw [max_lt_iff]
        refine ⟨?_, ?_⟩
        · have hs : 0 ≤ (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN_pos⟩
              (fun j => ‖F₀'.coeff j‖) :=
            le_trans (norm_nonneg (F₀'.coeff 0))
              (Finset.le_sup' (fun j => ‖F₀'.coeff j‖) (Finset.mem_range.mpr hN_pos))
          dsimp [R]; linarith
        · dsimp [R]; linarith
      exact lt_of_le_of_lt htri hlt
    have hdiff_aeval : ∀ x : NormedAlgCl K, ‖x‖ ≤ R →
        ‖Polynomial.aeval x F' - Polynomial.aeval x F₀'‖ < δ * R ^ N :=
      diff_aeval_norm_lt p K hF'_monic hF₀'_monic hF'_deg hF₀'_deg hR1 hδ_pos hF'_close
    have hF'_roots_R : ∀ β ∈ F'.aroots (NormedAlgCl K), ‖β‖ ≤ R := by
      intro β hβ
      have hroot : Polynomial.aeval β F' = 0 := (Polynomial.mem_aroots.mp hβ).2
      exact cauchy_root_norm_le hF'_monic hR1 (hF'_deg ▸ hF'_bound) hroot
    have hF'_ball : ∀ β ∈ F'.aroots (NormedAlgCl K), ∃ α ∈ S₀, β ∈ Metric.ball α r := by
      intro β hβ
      have hβ_R : ‖β‖ ≤ R := hF'_roots_R β hβ
      have hβ_root : Polynomial.aeval β F' = 0 := (Polynomial.mem_aroots.mp hβ).2
      have hev_lt : ‖Polynomial.aeval β F₀'‖ < r ^ N := by
        have hsub : Polynomial.aeval β F₀' = -(Polynomial.aeval β F' - Polynomial.aeval β F₀') := by
          rw [hβ_root]; ring
        rw [hsub, norm_neg]
        exact lt_trans (hdiff_aeval β hβ_R) hδ_R
      have hnorm_prod : ‖Polynomial.aeval β F₀'‖ =
          ((F₀'.aroots (NormedAlgCl K)).map (fun γ => ‖β - γ‖)).prod :=
        norm_aeval_eq_prod_norm_sub_aroots hF₀'_monic β
      by_contra hnone
      push Not at hnone
      have hge : ∀ x ∈ (F₀'.aroots (NormedAlgCl K)).map (fun γ => ‖β - γ‖), r ≤ x := by
        intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨γ, hγ, rfl⟩ := hx
        have hγS : γ ∈ S₀ := Multiset.mem_toFinset.mpr (haroots_F₀' ▸ hγ)
        have hnb := hnone γ hγS
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnb
        exact hnb
      have hcard_F₀' : (F₀'.aroots (NormedAlgCl K)).card = N := by
        rw [Polynomial.aroots_def, IsAlgClosed.card_roots_map_eq_natDegree_of_injective F₀'
          (FaithfulSMul.algebraMap_injective K (NormedAlgCl K)), hF₀'_deg]
      have hprod_ge : r ^ N ≤ ((F₀'.aroots (NormedAlgCl K)).map (fun γ => ‖β - γ‖)).prod := by
        simpa [Multiset.card_map, hcard_F₀'] using multiset_pow_card_le_prod hr_pos.le _ hge
      rw [← hnorm_prod] at hprod_ge
      linarith
    have hball_unique : ∀ {β α₁ α₂ : NormedAlgCl K}, α₁ ∈ S₀ → α₂ ∈ S₀ →
        β ∈ Metric.ball α₁ r → β ∈ Metric.ball α₂ r → α₁ = α₂ := by
      intro β α₁ α₂ h₁ h₂ hb₁ hb₂
      by_contra hne
      have hsep := hsep_le α₂ h₂ α₁ h₁ hne
      rw [Metric.mem_ball, dist_eq_norm] at hb₁ hb₂
      have htri : ‖α₁ - α₂‖ ≤ max ‖α₁ - β‖ ‖β - α₂‖ := by
        have hsub : α₁ - α₂ = (α₁ - β) + (β - α₂) := by ring
        conv_lhs => rw [hsub]
        exact IsUltrametricDist.norm_add_le_max _ _
      rw [norm_sub_rev α₁ β] at htri
      have hlt : max ‖β - α₁‖ ‖β - α₂‖ < r := max_lt hb₁ hb₂
      have : 2 * sepRadius < r := lt_of_le_of_lt hsep (lt_of_le_of_lt htri hlt)
      linarith
    let B : NormedAlgCl K → Multiset (NormedAlgCl K) :=
      fun α => (F'.aroots (NormedAlgCl K)).filter (fun β => β ∈ Metric.ball α r)
    have hpart_aux : ∀ (M : Multiset (NormedAlgCl K)),
        (∀ β ∈ M, ∃! α, α ∈ S₀ ∧ β ∈ Metric.ball α r) →
        ∀ (f : NormedAlgCl K → ℚ),
          (M.map f).sum = ∑ α ∈ S₀, ((M.filter (fun β => β ∈ Metric.ball α r)).map f).sum :=
      fun M huniq f => multiset_sum_eq_sum_filter_unique S₀ (fun α β => β ∈ Metric.ball α r) M huniq f
    have huniq_F' : ∀ β ∈ F'.aroots (NormedAlgCl K), ∃! α, α ∈ S₀ ∧ β ∈ Metric.ball α r := by
      intro β hβ
      obtain ⟨α, hαS, hαb⟩ := hF'_ball β hβ
      refine ⟨α, ⟨hαS, hαb⟩, ?_⟩
      rintro α' ⟨hα'S, hα'b⟩
      exact hball_unique hα'S hαS hα'b hαb
    let c : NormedAlgCl K → ℕ := fun α => (B α).card
    let m : NormedAlgCl K → ℕ := fun α => (F₀.aroots (NormedAlgCl K)).count α
    have hsum_c : ∑ α ∈ S₀, c α = N := by
      have hcard_F' : (F'.aroots (NormedAlgCl K)).card = N := by
        rw [Polynomial.aroots_def, IsAlgClosed.card_roots_map_eq_natDegree_of_injective F'
          (FaithfulSMul.algebraMap_injective K (NormedAlgCl K)), hF'_deg]
      have h1 := hpart_aux (F'.aroots (NormedAlgCl K)) huniq_F' (fun _ => (1 : ℚ))
      simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at h1
      have hcast : ((F'.aroots (NormedAlgCl K)).card : ℚ) = ∑ α ∈ S₀, ((B α).card : ℚ) := by
        simpa [B] using h1
      have hnat : (F'.aroots (NormedAlgCl K)).card = ∑ α ∈ S₀, c α := by
        exact_mod_cast hcast
      rw [← hcard_F', hnat]
    have hcard_F₀ : (F₀.aroots (NormedAlgCl K)).card = N := by
      rw [Polynomial.aroots_def, IsAlgClosed.card_roots_map_eq_natDegree_of_injective F₀
        (FaithfulSMul.algebraMap_injective K (NormedAlgCl K))]
    have hsum_m : ∑ α ∈ S₀, m α = N := by
      rw [← hcard_F₀]
      exact multiset_sum_count_eq_card S₀ (F₀.aroots (NormedAlgCl K))
        (fun γ hγ => Multiset.mem_toFinset.mpr hγ)
    have hle_mc : ∀ α ∈ S₀, m α ≤ c α := fun α hα =>
      cluster_count_le_card hF₀'_monic hF'_monic haroots_F₀' hcard_F₀ rfl rfl
        hs_pos hs_lt_one hs_lt_sep hr_lt_s hr_lt_sep hR1 hR_roots hsep_le
        hd_min_pos hd_min_le_one (min_le_right 1 (2 * sepRadius))
        hd_max_pos hd_max_ge_one (le_max_right 1 (2 * R))
        hs_lt_ratio (fun γ hγ => Finset.inf'_le (fun γ => ‖Polynomial.aeval (γ + s_elt) F₀'‖) hγ)
        hδ_m hdiff_aeval huniq_F' hsum_c hα
    have heq_cm : ∀ α ∈ S₀, c α = m α := by
      have hsum_eq : ∑ α ∈ S₀, c α = ∑ α ∈ S₀, m α := hsum_c.trans hsum_m.symm
      intro α hα
      by_contra hne
      have hlt : m α < c α := lt_of_le_of_ne (hle_mc α hα) (Ne.symm hne)
      have hsum_lt : ∑ α' ∈ S₀, m α' < ∑ α' ∈ S₀, c α' :=
        Finset.sum_lt_sum (fun α' hα' => hle_mc α' hα') ⟨α, hα, hlt⟩
      omega
    have hcluster_sum : ∀ α ∈ S₀,
        ((B α).map fun β : NormedAlgCl K =>
          (localWildTerm p K K⟮β⟯ : ℚ) / (Module.finrank K K⟮β⟯ : ℚ)).sum =
          (m α : ℚ) * ((localWildTerm p K K⟮α⟯ : ℚ) / (Module.finrank K K⟮α⟯ : ℚ)) := fun α hα =>
      cluster_localWildTerm_sum_eq p K hF₀ hF'_ne0 rfl hsep_pos hr_lt_sep hsep_le hα
        (hp_lt α (Multiset.mem_toFinset.mp hα)) (heq_cm α hα)
    have hF'_sum : (w_K_poly p K F' : ℚ) = (w_K_poly p K F₀' : ℚ) := by
      rw [w_K_poly_eq_sum_aroots p K hF'_ne0, w_K_poly_eq_sum_aroots p K hF₀'_ne0]
      rw [hpart_aux (F'.aroots (NormedAlgCl K)) huniq_F'
        (fun β => (localWildTerm p K K⟮β⟯ : ℚ) / (Module.finrank K K⟮β⟯ : ℚ))]
      rw [Finset.sum_congr rfl hcluster_sum]
      rw [haroots_F₀']
      have huniq_F₀ : ∀ γ ∈ F₀.aroots (NormedAlgCl K), ∃! α, α ∈ S₀ ∧ γ ∈ Metric.ball α r := by
        intro γ hγ
        refine ⟨γ, ⟨Multiset.mem_toFinset.mpr hγ, Metric.mem_ball_self hr_pos⟩, ?_⟩
        rintro α' ⟨hα'S, hα'b⟩
        by_contra hne
        have hsep := hsep_le γ (Multiset.mem_toFinset.mpr hγ) α' hα'S hne
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hα'b
        linarith
      rw [hpart_aux (F₀.aroots (NormedAlgCl K)) huniq_F₀
        (fun γ => (localWildTerm p K K⟮γ⟯ : ℚ) / (Module.finrank K K⟮γ⟯ : ℚ))]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hfilt : (F₀.aroots (NormedAlgCl K)).filter (fun γ => γ ∈ Metric.ball α r) =
          Multiset.replicate (m α) α := by
        refine Multiset.ext.mpr fun γ => ?_
        rw [Multiset.count_filter, Multiset.count_replicate]
        by_cases hγα : γ = α
        · subst hγα
          rw [ite_eq_left (Metric.mem_ball_self hr_pos), ite_eq_left rfl]
        · rw [ite_eq_right (Ne.symm hγα)]
          split_ifs with hb
          · by_contra hcnt
            have hmem : γ ∈ F₀.aroots (NormedAlgCl K) :=
              Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)
            have hsep := hsep_le α hα γ (Multiset.mem_toFinset.mpr hmem) hγα
            rw [Metric.mem_ball, dist_eq_norm] at hb
            linarith
          · rfl
      rw [hfilt, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    have hwF : w_K_poly p K F = w_K_poly p K F' :=
      (w_K_poly_C_mul p K (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hF_ne0)) hF_ne0).symm
    have hwF₀ : w_K_poly p K F₀ = w_K_poly p K F₀' :=
      (w_K_poly_C_mul p K (inv_ne_zero hlc0) hF₀).symm
    exact hwF.trans ((Int.cast_injective hF'_sum).trans hwF₀.symm)

end

open Classical in
/-- **Spencer [18, Lemma 1.11] for branch polynomials**:
Suppose `F₀ ∈ K[x]` is nonzero and every root `α` of `F₀` has multiplicity `< p`. Then for all
polynomials `F ∈ K[x]` of degree `≤ deg F₀` sufficiently `p`-adically close to `F₀`,
`w_K_poly p K F = w_K_poly p K F₀`. -/
lemma w_K_poly_locally_constant (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {F₀ : K[X]} (hF₀ : F₀ ≠ 0)
    (hp_lt : ∀ α ∈ F₀.aroots (NormedAlgCl K),
      (F₀.aroots (NormedAlgCl K)).count α < p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : K[X], F.natDegree ≤ F₀.natDegree →
      (∀ i, ‖F.coeff i - F₀.coeff i‖ < ε) → w_K_poly p K F = w_K_poly p K F₀ := by
  classical
  let N := F₀.natDegree
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · refine ⟨‖F₀.leadingCoeff‖, norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hF₀),
        fun F hFdeg hclose => ?_⟩
    have hF_deg0 : F.natDegree = 0 := Nat.eq_zero_of_le_zero (hN0 ▸ hFdeg)
    have hF0_eq : F₀ = Polynomial.C (F₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hN0
    have hF_eq : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hF_deg0
    have hF_ne0 : F ≠ 0 := by
      intro h0
      have h0' := hclose 0
      rw [h0, Polynomial.coeff_zero, zero_sub, norm_neg] at h0'
      have hlc : F₀.leadingCoeff = F₀.coeff 0 := by
        rw [Polynomial.leadingCoeff]
        change F₀.coeff N = F₀.coeff 0
        rw [hN0]
      rw [← hlc] at h0'
      exact (lt_irrefl _ h0')
    rw [w_K_poly, w_K_poly]
    have hc0_F0 : F₀.coeff 0 ≠ 0 := by
      intro hc
      exact hF₀ (by rw [hF0_eq, hc, map_zero])
    have hnf0 : UniqueFactorizationMonoid.normalizedFactors F₀ = 0 := by
      rw [hF0_eq]
      exact UniqueFactorizationMonoid.normalizedFactors_of_isUnit
        (Polynomial.isUnit_C.mpr hc0_F0.isUnit)
    have hnf : UniqueFactorizationMonoid.normalizedFactors F = 0 := by
      rw [hF_eq]
      exact UniqueFactorizationMonoid.normalizedFactors_of_isUnit
        (Polynomial.isUnit_C.mpr (by
          have hc0 : F.coeff 0 ≠ 0 := by
            intro hc
            have hc' : F = 0 := by rw [hF_eq, hc, map_zero]
            exact hF_ne0 hc'
          exact hc0.isUnit))
    rw [hnf, hnf0]
  · exact w_K_poly_locally_constant_pos p K hF₀ hN_pos hp_lt

/-- `K̄`-points of a smooth curve `D` over `K`. -/
def KBarPoint {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (D : SmoothCurve K) : Type u :=
  { x : Spec (CommRingCat.of (NormedAlgCl K)) ⟶ D.toScheme //
    x ≫ D.str = Spec.map (CommRingCat.ofHom (algebraMap K (NormedAlgCl K))) }

instance instMulActionGalKBarPoint {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (D : SmoothCurve K) :
    MulAction (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (KBarPoint D) where
  smul σ x :=
    ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.1, by
      rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext a
      exact σ.commutes a⟩
  one_smul x := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ x.1 = x.1
    rw [CommRingCat.ofHom_id, Spec.map_id _, Category.id_comp]
  mul_smul σ τ x := by
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom ((σ * τ).toRingHom)) ≫ x.1 =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x.1)
    have hhom : (σ * τ).toRingHom = RingHom.comp σ.toRingHom τ.toRingHom := rfl
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hhom]

/-- View a `K̄`-point of `D` as a geometric point `GeomPoint D.toScheme`. -/
def geomPointOfKBarPoint {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {D : SmoothCurve K} (x : KBarPoint D) :
    GeomPoint D.toScheme where
  field := NormedAlgCl K
  toHom := x.1

/-- Field of definition `K(b)` of a `K̄`-point `x`, defined as the fixed field of its
`Gal(K̄/K)`-stabilizer. -/
def fieldOfKBarPoint {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {D : SmoothCurve K} (x : KBarPoint D) :
    IntermediateField K (NormedAlgCl K) :=
  IntermediateField.fixedField
    (MulAction.stabilizer (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) x)

/-- Wild conductor orbit invariant `w_K(π)` (Spencer 2607.24454v1 §1.2 Notation):
`w_K(π) = ∑ b ∈ B, ∑ r ∈ π⁻¹(b), (e_r - 1) * (v_K(Δ_{K(b)/K}) - [K(b) : K] + f_{K(b)/K})`,
summed over `Gal(K̄/K)`-orbits `b` of closed (`[K(b) : K] < ∞`) branch points of `π`. -/
def w_K (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C D : SmoothCurve K} (π : CurveCover K C D) : ℤ := by
  classical
  exact ∑ᶠ b : Quotient (MulAction.orbitRel (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) (KBarPoint D)),
    let x := Quotient.out b
    if hfin : FiniteDimensional K (fieldOfKBarPoint x) then
      let _ : Fintype (π.fibrePts (geomPointOfKBarPoint x)) := Fintype.ofFinite _
      ∑ r : π.fibrePts (geomPointOfKBarPoint x),
        ((π.ramificationIdx (geomPointOfKBarPoint x) r : ℤ) - 1) *
          @localWildTerm p _ K (fieldOfKBarPoint x) _ _ _ _ _ _ _ hfin
    else 0

lemma deg_ramification_sub_one_lt {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (gp : GeomPoint D.toScheme) [Fintype (π.fibrePts gp)] :
    (∑ r : π.fibrePts gp, (π.ramificationIdx gp r - 1)) < π.deg := by
  have hsum : ∑ r : π.fibrePts gp, π.ramificationIdx gp r = π.deg :=
    π.sum_ramificationIdx_eq_deg gp
  have hpos : 0 < π.deg := π.deg_pos
  have hcard : 0 < Fintype.card (π.fibrePts gp) := by
    by_contra h0
    have hemp : IsEmpty (π.fibrePts gp) := Fintype.card_eq_zero_iff.mp (by omega)
    rw [Finset.sum_eq_zero (fun r _ => (hemp.false r).elim)] at hsum
    omega
  calc ∑ r : π.fibrePts gp, (π.ramificationIdx gp r - 1)
      < ∑ r : π.fibrePts gp, (π.ramificationIdx gp r - 1) + Fintype.card (π.fibrePts gp) :=
        Nat.lt_add_of_pos_right hcard
    _ = ∑ r : π.fibrePts gp, ((π.ramificationIdx gp r - 1) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ = ∑ r : π.fibrePts gp, π.ramificationIdx gp r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        exact Nat.sub_add_cancel (π.one_le_ramificationIdx gp r)
    _ = π.deg := hsum

open Classical in
/-- Local constancy of `w_K(π_t)` when the weighted branch polynomial `F_t(x) ∈ K[x]`
has `p`-adically continuous coefficients near `t₀` and every branch multiplicity `< p`. -/
lemma w_K_locally_constant_of_continuous_branchPoly (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {T : Type*} [TopologicalSpace T] (t₀ : T)
    {C : T → SmoothCurve K} {D : T → SmoothCurve K}
    (π : ∀ t : T, CurveCover K (C t) (D t))
    (F : T → K[X])
    (hF₀_ne0 : F t₀ ≠ 0)
    (hF_deg : ∀ᶠ t in nhds t₀, (F t).natDegree ≤ (F t₀).natDegree)
    (hF_cont : ∀ i ≤ (F t₀).natDegree, ContinuousAt (fun t => (F t).coeff i) t₀)
    (hmult_lt : ∀ α ∈ (F t₀).aroots (NormedAlgCl K),
      ((F t₀).aroots (NormedAlgCl K)).count α < p)
    (hw : ∀ᶠ t in nhds t₀, w_K p (π t) = w_K_poly p K (F t)) :
    ∀ᶠ t in nhds t₀, w_K p (π t) = w_K p (π t₀) := by
  obtain ⟨ε, hε_pos, hε⟩ := w_K_poly_locally_constant p K hF₀_ne0 hmult_lt
  have hcoeff_ev : ∀ i ≤ (F t₀).natDegree,
      ∀ᶠ t in nhds t₀, ‖(F t).coeff i - (F t₀).coeff i‖ < ε := by
    intro i hi
    simpa [Metric.mem_ball, dist_eq_norm] using
      (hF_cont i hi).eventually (Metric.ball_mem_nhds ((F t₀).coeff i) hε_pos)
  have hall_coeff : ∀ᶠ t in nhds t₀, ∀ i ≤ (F t₀).natDegree,
      ‖(F t).coeff i - (F t₀).coeff i‖ < ε :=
    (Filter.eventually_all_finset (I := Finset.range ((F t₀).natDegree + 1))).mpr
      (fun i hi => hcoeff_ev i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      |>.mono fun t ht i hi => ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hw₀ : w_K p (π t₀) = w_K_poly p K (F t₀) := hw.self_of_nhds
  filter_upwards [hw, hF_deg, hall_coeff] with t hwt ht_deg ht_coeff
  rw [hwt, hw₀]
  refine hε (F t) ht_deg fun i => ?_
  by_cases hi : i ≤ (F t₀).natDegree
  · exact ht_coeff i hi
  · have hi_gt : (F t₀).natDegree < i := lt_of_not_ge hi
    have hct : (F t).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ht_deg hi_gt)
    have hct₀ : (F t₀).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt
    rw [hct, hct₀, sub_self, norm_zero]
    exact hε_pos

open Classical in
/-- Local constancy of `w_K(π_t)` when branch-polynomial coefficients arise as regular
functions on a Zariski open neighborhood `U` of `t₀` in `S`, using `SimplyBranched.Padic`'s
`padicTopology`, `isOpenEmbedding_of_isOpenImmersion`, and `continuous_padicMap`. -/
lemma w_K_locally_constant_of_branchMorphism (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {S : Scheme.{u}} (tStr : S ⟶ Scheme.Spec.obj (op (CommRingCat.of K)))
    (t₀ : @SimplyBranched.Padic.KPointOver K _ S tStr)
    (C D : @SimplyBranched.Padic.KPointOver K _ S tStr → SmoothCurve K)
    (π : ∀ t : @SimplyBranched.Padic.KPointOver K _ S tStr, CurveCover K (C t) (D t))
    (F : @SimplyBranched.Padic.KPointOver K _ S tStr → K[X])
    (hF₀_ne0 : F t₀ ≠ 0)
    (hF_deg : ∀ᶠ t in @nhds _ (@SimplyBranched.Padic.padicTopology K _ _ S tStr) t₀,
      (F t).natDegree ≤ (F t₀).natDegree)
    (hF_cont : ∀ i ≤ (F t₀).natDegree,
      @ContinuousAt _ K (@SimplyBranched.Padic.padicTopology K _ _ S tStr) _
        (fun t => (F t).coeff i) t₀)
    (hmult_lt : ∀ α ∈ (F t₀).aroots (NormedAlgCl K),
      ((F t₀).aroots (NormedAlgCl K)).count α < p)
    (hw : ∀ᶠ t in @nhds _ (@SimplyBranched.Padic.padicTopology K _ _ S tStr) t₀,
      w_K p (π t) = w_K_poly p K (F t)) :
    ∀ᶠ t in @nhds _ (@SimplyBranched.Padic.padicTopology K _ _ S tStr) t₀,
      w_K p (π t) = w_K p (π t₀) := by
  exact @w_K_locally_constant_of_continuous_branchPoly p _ K _ _ _ _ _
    (@SimplyBranched.Padic.KPointOver K _ S tStr)
    (@SimplyBranched.Padic.padicTopology K _ _ S tStr)
    t₀ C D π F hF₀_ne0 hF_deg hF_cont hmult_lt hw

open Classical in
/-- **Spencer [18, Lemma 1.11] in families** (`p`-adic local constancy of `w_K(π_t)`):
given a relative cover `π : RelativeCurveCover S X D` over a `K`-scheme `S`, a point `t₀ ∈ S(K)`
with `deg π_{t₀} < p`, and a family of branch polynomials `F : S(K) → K[X]` whose coefficients
vary `p`-adically continuously at `t₀`, whose degree does not jump near `t₀`, whose roots at `t₀`
have multiplicity `< deg π_{t₀}`, and which satisfies `w_K(π_t) = w_K_poly(F t)` near `t₀`,
the invariant `t ↦ w_K(π_t)` is locally constant around `t₀` in `padicTopology`.
(In `SimplyBranched.Conductors.MainApplication`, the branch-polynomial hypotheses are discharged
unconditionally for covers of `ℙ¹` unramified at `∞`.) -/
lemma w_K_locally_constant_in_family (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {S : Scheme.{u}} {X D : RelativeSmoothCurve S} (π : RelativeCurveCover S X D)
    (tStr : S ⟶ Scheme.Spec.obj (op (CommRingCat.of K)))
    (t₀ : @SimplyBranched.Padic.KPointOver K _ S tStr)
    (F : @SimplyBranched.Padic.KPointOver K _ S tStr → K[X])
    (hF₀_ne0 : F t₀ ≠ 0)
    (hF_deg : ∀ᶠ t in @nhds _ (@SimplyBranched.Padic.padicTopology K _ _ S tStr) t₀,
      (F t).natDegree ≤ (F t₀).natDegree)
    (hF_cont : ∀ i ≤ (F t₀).natDegree,
      @ContinuousAt _ K (@SimplyBranched.Padic.padicTopology K _ _ S tStr) _
        (fun t => (F t).coeff i) t₀)
    (hp_deg : ∀ α ∈ (F t₀).aroots (NormedAlgCl K),
      ((F t₀).aroots (NormedAlgCl K)).count α < (π.fibre t₀.1).deg)
    (hp_gt : (π.fibre t₀.1).deg < p)
    (hw : ∀ᶠ t in @nhds _ (@SimplyBranched.Padic.padicTopology K _ _ S tStr) t₀,
      w_K p (π.fibre t.1) = w_K_poly p K (F t)) :
    ∀ᶠ t in @nhds _ (@SimplyBranched.Padic.padicTopology K _ _ S tStr) t₀,
      w_K p (π.fibre t.1) = w_K p (π.fibre t₀.1) :=
  @w_K_locally_constant_of_branchMorphism p _ K _ _ _ _ _ S tStr t₀
    (fun t => X.fibre t.1) (fun t => D.fibre t.1) (fun t => π.fibre t.1)
    F hF₀_ne0 hF_deg hF_cont (fun α hα => lt_trans (hp_deg α hα) hp_gt) hw

end WildWeightAndLemma1_11

end SimplyBranched.WildConductor
