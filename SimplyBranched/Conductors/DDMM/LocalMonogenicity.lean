/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.WildConductor
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Local Field Monogenicity, Inertia Cardinality, and Ramification Definitions

This file establishes local-field foundations for DDMM Theorem 11.3:
1. Shared definitions (`permRep`, `polyRootSetIn`, `absGalRestrictNormed`,
   `inertiaSubgroup`, `wildInertiaSubgroup`, `absWildInertia`).
2. Monogenicity of rings of integers of finite extensions of `ℚ_[p]`-local fields
   (Serre, *Local Fields*, Ch. III §6 Prop. 12): `normRingOfIntegers_monogenic` and
   `localValRing_monogenic`.
3. Identification of the inertia group size `|G_0(L/M)|` with the ramification index
   `e(L/M)`: `card_lowerRamificationGroup_zero_eq_ramificationIdx_norm` and
   `card_lowerRamificationGroup_zero_eq_ramificationIdx`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open SimplyBranched SimplyBranched.WildConductor
open scoped Polynomial IntermediateField

universe u

/-! ## Section 1: Shared Ramification Definitions -/

/-- Permutation representation `G → GL(α → R)` induced by a `MulAction G α`. -/
def permRep {G α : Type*} [Group G] [MulAction G α] (R : Type*) [CommRing R] :
    Representation R G (α → R) where
  toFun g :=
    { toFun := fun f a => f (g⁻¹ • a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f a; simp
  map_mul' g h := by ext f a; simp [mul_inv_rev, mul_smul]

open Classical in
/-- Finset of roots of `f : K[X]` inside an intermediate field `L` of `NormedAlgCl K`. -/
def polyRootSetIn {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) : Finset L :=
  (f.aroots L).toFinset

open Classical in
instance instMulActionPolyRootSetIn {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K))
    (f : K[X]) : MulAction (L ≃ₐ[K] L) (polyRootSetIn L f) where
  smul σ r := ⟨σ r.1, by
    have hr := Multiset.mem_toFinset.mp r.2
    rw [Polynomial.mem_aroots] at hr
    dsimp only [polyRootSetIn]
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨hr.1, ?_⟩
    simpa [Polynomial.aeval_algHom_apply] using congrArg σ hr.2⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- Restriction of `Field.absoluteGaloisGroup K` to a normal intermediate field
`L ≤ NormedAlgCl K`. -/
def absGalRestrictNormed {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K))
    [Normal K L] :
    Field.absoluteGaloisGroup K →* (L ≃ₐ[K] L) :=
  let toNormed : Field.absoluteGaloisGroup K →* (NormedAlgCl K ≃ₐ[K] NormedAlgCl K) :=
    { toFun := fun σ => { toRingEquiv := σ.toRingEquiv, commutes' := σ.commutes }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  (AlgEquiv.restrictNormalHom L).comp toNormed

/-- Inertia subgroup `G_0(L/K)` of a finite extension `L/K` of `ℚ_[p]`-local fields. -/
def inertiaSubgroup (p : ℕ) [Fact p.Prime] (K L : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] :
    Subgroup (L ≃ₐ[K] L) :=
  @lowerRamificationGroup K L _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
    (Algebra.IsAlgebraic.of_finite K L) 0

/-- Wild inertia subgroup `G_1(L/K)` of a finite extension `L/K` of `ℚ_[p]`-local fields. -/
def wildInertiaSubgroup (p : ℕ) [Fact p.Prime] (K L : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L] :
    Subgroup (L ≃ₐ[K] L) :=
  @lowerRamificationGroup K L _ _ (FiniteDimensional.complete ℚ_[p] K) _ _ _
    (Algebra.IsAlgebraic.of_finite K L) 1

/-- Absolute wild inertia subgroup `P_K ≤ Gal(K̄/K)`. -/
def absWildInertia (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    Subgroup (Field.absoluteGaloisGroup K) where
  carrier := { σ | ∀ (M : IntermediateField K (PadicAlgClExt p K))
    [FiniteDimensional K M] [Normal K M],
    PadicAlgClExt.absGalRestrictHom p K M σ ∈ wildInertiaSubgroup p K M }
  one_mem' M _ _ := by rw [map_one]; exact Subgroup.one_mem _
  mul_mem' {σ τ} hσ hτ M _ _ := by rw [map_mul]; exact Subgroup.mul_mem _ (hσ M) (hτ M)
  inv_mem' {σ} hσ M _ _ := by rw [map_inv]; exact Subgroup.inv_mem _ (hσ M)

/-! ## Section 2: DVR Monogenicity (Serre, *Local Fields*, Ch. III §6 Prop. 12) -/

/-- Lift a monic polynomial over `A ⧸ I` (for any surjective ring hom `f : A →+* B`) to a
monic polynomial over `A` of the same degree. -/
private lemma exists_monic_lift_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Surjective f) (q : B[X]) (hq : q.Monic) :
    ∃ P : A[X], P.Monic ∧ P.map f = q := by
  classical
  let d := q.natDegree
  let liftCoeff : ℕ → A := fun i =>
    if i = d then 1 else if i < d then Classical.choose (hf (q.coeff i)) else 0
  let P : A[X] := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (liftCoeff i)
  have hP_coeff : ∀ i, P.coeff i = if i ≤ d then liftCoeff i else 0 := by
    intro i
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ≤ d
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hji : j ≠ i := fun h => hi (h ▸ hjd)
      simp [hji]
  have hP_deg_le : P.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [hP_coeff n, ite_eq_right (not_le_of_gt hn)]
  have hP_coeff_d : P.coeff d = 1 := by
    rw [hP_coeff d, ite_eq_left le_rfl]
    simp [liftCoeff]
  have hP_map : P.map f = q := by
    ext i
    rw [Polynomial.coeff_map, hP_coeff i]
    by_cases hi : i ≤ d
    · rw [ite_eq_left hi]
      dsimp only [liftCoeff]
      by_cases hid : i = d
      · subst hid
        rw [ite_eq_left rfl, map_one, hq.coeff_natDegree]
      · have hilt : i < d := lt_of_le_of_ne hi hid
        rw [ite_eq_right hid, ite_eq_left hilt]
        exact Classical.choose_spec (hf (q.coeff i))
    · rw [ite_eq_right hi, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)).symm
  have hP_monic : P.Monic := by
    by_cases htriv : Subsingleton A
    · exact Polynomial.monic_of_subsingleton P
    · have _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp htriv
      have hP_deg : P.natDegree = d :=
        le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff_d]; exact one_ne_zero))
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff_d]
  exact ⟨P, hP_monic, hP_map⟩

/-- Taylor expansion of `P(x + h)` modulo `(h^2)` in any commutative ring:
`P.eval (x + h) - (P.eval x + P.derivative.eval x * h)` is divisible by `h ^ 2`. -/
private lemma sq_dvd_eval_add_sub {R : Type*} [CommRing R] (P : R[X]) (x h : R) :
    h ^ 2 ∣ P.eval (x + h) - (P.eval x + P.derivative.eval x * h) := by
  let Q := R ⧸ Ideal.span {h ^ 2}
  let π : R →+* Q := Ideal.Quotient.mk (Ideal.span {h ^ 2})
  have hsq : π h ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton (h ^ 2))
  have hev := Polynomial.eval_add_of_sq_eq_zero (P.map π) (π x) (π h) hsq
  have h1 : (P.map π).eval (π x + π h) = π (P.eval (x + h)) := by
    rw [← map_add, Polynomial.eval_map_apply π (x + h)]
  have h2 : (P.map π).eval (π x) = π (P.eval x) := Polynomial.eval_map_apply π x
  have h3 : (P.map π).derivative.eval (π x) = π (P.derivative.eval x) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map_apply π x]
  rw [h1, h2, h3, ← map_mul, ← map_add] at hev
  have hsub : π (P.eval (x + h) - (P.eval x + P.derivative.eval x * h)) = 0 := by
    rw [map_sub, hev, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsub
  exact hsub

/-- **Monogenicity of rings of integers of local fields** (Serre, *Local Fields*, Ch. III §6
Prop. 12): for any finite extension `E / K` of finite extensions of `ℚ_[p]`, `𝒪_E = 𝒪_K[α]`. -/
theorem normRingOfIntegers_monogenic (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    [NormedAlgebra K E] [FiniteDimensional K E] :
    ∃ α : normRingOfIntegers E, Algebra.adjoin (normRingOfIntegers K) {α} = ⊤ := by
  classical
  have hCompK : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hCharK : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hDVR_K : IsDiscreteValuationRing (normRingOfIntegers K) :=
    (localFieldData_of_padicExt p K).1
  have hProperK : ProperSpace K := (localFieldData_of_padicExt p K).2.2.1
  have hDVR_E : IsDiscreteValuationRing (normRingOfIntegers E) :=
    @normRingOfIntegers_isDiscreteValuationRing K E _ _ hCompK hCharK _ _ _ _ hDVR_K
  have hFin_OE : Module.Finite (normRingOfIntegers K) (normRingOfIntegers E) :=
    @normRingOfIntegers_module_finite K E _ _ hCompK hCharK _ _ _ _
      (@isDedekindDomain_of_isDiscreteValuationRing_aux _ _ _ hDVR_K)
  have hFinResK : Finite (IsLocalRing.ResidueField (normRingOfIntegers K)) :=
    (localFieldData_of_padicExt p K).2.2.2.1
  have hFinResE : Finite (IsLocalRing.ResidueField (normRingOfIntegers E)) :=
    @normRingOfIntegers_finite_residueField K E _ _ hProperK _ _ _ _
  let kK := IsLocalRing.ResidueField (normRingOfIntegers K)
  let kE := IsLocalRing.ResidueField (normRingOfIntegers E)
  let resK : normRingOfIntegers K →+* kK := IsLocalRing.residue (normRingOfIntegers K)
  let resE : normRingOfIntegers E →+* kE := IsLocalRing.residue (normRingOfIntegers E)
  let mapRes : kK →+* kE :=
    IsLocalRing.ResidueField.map (algebraMap (normRingOfIntegers K) (normRingOfIntegers E))
  let _instAlgRes : Algebra kK kE := mapRes.toAlgebra
  have hcomm_res : ∀ r : normRingOfIntegers K,
      resE (algebraMap (normRingOfIntegers K) (normRingOfIntegers E) r) = mapRes (resK r) :=
    fun r => by
      change (IsLocalRing.residue _).comp (algebraMap _ _) r =
        (IsLocalRing.ResidueField.map (algebraMap _ _)).comp (IsLocalRing.residue _) r
      rw [IsLocalRing.ResidueField.map_comp_residue]
  have _instPerfK : PerfectField kK := @PerfectField.ofFinite kK _ hFinResK
  have _ : Finite kE := hFinResE
  obtain ⟨abar, habar⟩ :=
    @Field.exists_primitive_element_of_finite_top kK _ kE _ _instAlgRes hFinResE
  have _instFinRes : FiniteDimensional kK kE := Module.Finite.of_finite
  have _instSepRes : Algebra.IsSeparable kK kE := inferInstance
  let Pbar : kK[X] := minpoly kK abar
  have hPbar_monic : Pbar.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral abar)
  have hPbar_irr : Irreducible Pbar := minpoly.irreducible (Algebra.IsIntegral.isIntegral abar)
  have hPbar_sep : Pbar.Separable := PerfectField.separable_iff_squarefree.mpr hPbar_irr.squarefree
  have hPbar_deriv_ne : Polynomial.aeval abar Pbar.derivative ≠ 0 := by
    intro h0
    have hdvd : minpoly kK abar ∣ Pbar.derivative := minpoly.dvd kK abar h0
    have hcop : IsCoprime Pbar Pbar.derivative := hPbar_sep
    have hu : IsUnit Pbar := by
      obtain ⟨a, b, hab⟩ := hcop
      obtain ⟨c, hc⟩ := hdvd
      refine isUnit_iff_exists_inv.mpr ⟨a + b * c, ?_⟩
      calc Pbar * (a + b * c) = a * Pbar + b * (Pbar * c) := by ring
        _ = a * Pbar + b * Pbar.derivative := by rw [← hc]
        _ = 1 := hab
    exact hPbar_irr.not_isUnit hu
  obtain ⟨P, hP_monic, hP_map⟩ :=
    exists_monic_lift_of_surjective IsLocalRing.residue_surjective Pbar hPbar_monic
  obtain ⟨α₀, hα₀⟩ := IsLocalRing.residue_surjective abar
  obtain ⟨ϖE, hϖE⟩ := @IsDiscreteValuationRing.exists_irreducible (normRingOfIntegers E) _ _ hDVR_E
  have hϖE_max : IsLocalRing.maximalIdeal (normRingOfIntegers E) = Ideal.span {ϖE} :=
    (@IsDiscreteValuationRing.irreducible_iff_uniformizer
      (normRingOfIntegers E) _ _ hDVR_E ϖE).mp hϖE
  have hϖE_mem : ϖE ∈ IsLocalRing.maximalIdeal (normRingOfIntegers E) := by
    rw [hϖE_max]; exact Ideal.subset_span (Set.mem_singleton ϖE)
  have hres_aeval : ∀ (Q : (normRingOfIntegers K)[X]) (x : normRingOfIntegers E),
      resE (Polynomial.aeval x Q) = Polynomial.aeval (resE x) (Q.map resK) := by
    intro Q x
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    exact congrArg (fun f => Polynomial.eval₂ f (resE x) Q) (RingHom.ext hcomm_res)
  have hres_Pα₀ : resE (Polynomial.aeval α₀ P) = 0 := by
    rw [hres_aeval, hP_map, hα₀]
    exact minpoly.aeval kK abar
  have hPα₀_mem : Polynomial.aeval α₀ P ∈ IsLocalRing.maximalIdeal (normRingOfIntegers E) :=
    (IsLocalRing.residue_eq_zero_iff _).mp hres_Pα₀
  have hres_dPα₀ : resE (Polynomial.aeval α₀ P.derivative) ≠ 0 := by
    rw [hres_aeval, ← Polynomial.derivative_map, hP_map, hα₀]
    exact hPbar_deriv_ne
  have hdPα₀_unit : IsUnit (Polynomial.aeval α₀ P.derivative) := by
    by_contra hnu
    exact hres_dPα₀ ((IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  let α : normRingOfIntegers E :=
    if Polynomial.aeval α₀ P ∈ IsLocalRing.maximalIdeal (normRingOfIntegers E) ^ 2 then
      α₀ + ϖE
    else α₀
  have hα_res : resE α = abar := by
    dsimp only [α]
    split_ifs
    · rw [map_add, hα₀, (IsLocalRing.residue_eq_zero_iff _).mpr hϖE_mem, add_zero]
    · exact hα₀
  have hPα_mem : Polynomial.aeval α P ∈ IsLocalRing.maximalIdeal (normRingOfIntegers E) := by
    rw [← IsLocalRing.residue_eq_zero_iff, hres_aeval, hP_map, hα_res]
    exact minpoly.aeval kK abar
  have hPα_not_sq : Polynomial.aeval α P ∉ IsLocalRing.maximalIdeal (normRingOfIntegers E) ^ 2 := by
    dsimp only [α]
    split_ifs with hsq
    · intro hmem
      let PE : (normRingOfIntegers E)[X] :=
        P.map (algebraMap (normRingOfIntegers K) (normRingOfIntegers E))
      have hdvd := sq_dvd_eval_add_sub PE α₀ ϖE
      have hev1 : PE.eval (α₀ + ϖE) = Polynomial.aeval (α₀ + ϖE) P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hev2 : PE.eval α₀ = Polynomial.aeval α₀ P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hev3 : PE.derivative.eval α₀ = Polynomial.aeval α₀ P.derivative := by
        rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [hev1, hev2, hev3] at hdvd
      have hdiff_mem : Polynomial.aeval (α₀ + ϖE) P -
          (Polynomial.aeval α₀ P + Polynomial.aeval α₀ P.derivative * ϖE) ∈
          IsLocalRing.maximalIdeal (normRingOfIntegers E) ^ 2 := by
        rw [hϖE_max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact hdvd
      have hterm_mem : Polynomial.aeval α₀ P.derivative * ϖE ∈
          IsLocalRing.maximalIdeal (normRingOfIntegers E) ^ 2 := by
        have h1 : Polynomial.aeval α₀ P + Polynomial.aeval α₀ P.derivative * ϖE ∈
            IsLocalRing.maximalIdeal (normRingOfIntegers E) ^ 2 := by
          have := Ideal.sub_mem _ hmem hdiff_mem
          simpa using this
        have := Ideal.sub_mem _ h1 hsq
        simpa using this
      rw [hϖE_max, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hterm_mem
      obtain ⟨c, hc⟩ := hterm_mem
      have hϖ0 : ϖE ≠ 0 := hϖE.ne_zero
      have hu_eq : Polynomial.aeval α₀ P.derivative = ϖE * c := by
        apply mul_right_cancel₀ hϖ0
        calc Polynomial.aeval α₀ P.derivative * ϖE = ϖE ^ 2 * c := hc
          _ = ϖE * c * ϖE := by ring
      have hu_mem : Polynomial.aeval α₀ P.derivative ∈
          IsLocalRing.maximalIdeal (normRingOfIntegers E) := by
        rw [hu_eq, hϖE_max]
        exact Ideal.mul_mem_right c _ (Ideal.subset_span (Set.mem_singleton ϖE))
      exact ((IsLocalRing.mem_maximalIdeal _).mp hu_mem) hdPα₀_unit
    · exact hsq
  let π : normRingOfIntegers E := Polynomial.aeval α P
  have hπ_max : IsLocalRing.maximalIdeal (normRingOfIntegers E) = Ideal.span {π} := by
    have hπ0 : π ≠ 0 := fun h0 => hPα_not_sq (by change π ∈ _; rw [h0]; exact zero_mem _)
    obtain ⟨n, hn⟩ := @IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (normRingOfIntegers E) _ _ hDVR_E (Ideal.span {π}) (Ideal.span_singleton_eq_bot.not.mpr hπ0) ϖE hϖE
    have h1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, pow_zero, Ideal.span_singleton_one] at hn
      have h1mem : (1 : normRingOfIntegers E) ∈ Ideal.span {π} := hn ▸ Submodule.mem_top
      have : (1 : normRingOfIntegers E) ∈ IsLocalRing.maximalIdeal (normRingOfIntegers E) :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hPα_mem) h1mem
      exact IsLocalRing.maximalIdeal.isMaximal _ |>.ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
    have h2 : n < 2 := by
      by_contra hge
      have hle : Ideal.span {π} ≤ IsLocalRing.maximalIdeal (normRingOfIntegers E) ^ 2 := by
        rw [hn, hϖE_max, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow ϖE (not_lt.mp hge)
      exact hPα_not_sq (hle (Ideal.subset_span (Set.mem_singleton π)))
    have hn1 : n = 1 := by omega
    rw [hn1, pow_one] at hn
    exact hϖE_max.trans hn.symm
  refine ⟨α, ?_⟩
  let A := Algebra.adjoin (normRingOfIntegers K) {α}
  have hα_A : α ∈ A := Algebra.subset_adjoin (Set.mem_singleton α)
  have hπ_A : π ∈ A := by
    change Polynomial.aeval α P ∈ A
    rw [Polynomial.aeval_eq_sum_range]
    exact A.sum_mem fun i _ => A.mul_mem (A.algebraMap_mem _) (A.pow_mem hα_A i)
  have hres_surj : ∀ x : normRingOfIntegers E, ∃ a ∈ A, resE a = resE x := by
    intro x
    let S : Subalgebra kK kE :=
      { carrier := { y : kE | ∃ a ∈ A, resE a = y }
        mul_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a * b, A.mul_mem ha hb, map_mul resE a b⟩
        one_mem' := ⟨1, A.one_mem, map_one resE⟩
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, A.add_mem ha hb, map_add resE a b⟩
        zero_mem' := ⟨0, A.zero_mem, map_zero resE⟩
        algebraMap_mem' := fun r => by
          obtain ⟨r₀, rfl⟩ := IsLocalRing.residue_surjective r
          exact ⟨algebraMap _ _ r₀, A.algebraMap_mem r₀, hcomm_res r₀⟩ }
    have hsub : Algebra.adjoin kK {abar} ≤ S := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨α, hα_A, hα_res⟩
    have htop : (Algebra.adjoin kK {abar} : Subalgebra kK kE) = ⊤ := by
      ext y
      simp only [Algebra.mem_top, iff_true]
      have hy : y ∈ IntermediateField.adjoin kK {abar} := by rw [habar]; trivial
      have hfin : IsIntegral kK abar := Algebra.IsIntegral.isIntegral abar
      have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsIntegral.isAlgebraic hfin)
      have hy' : y ∈ (IntermediateField.adjoin kK {abar}).toSubalgebra := hy
      rwa [heq] at hy'
    have hmem : resE x ∈ S := hsub (htop ▸ Algebra.mem_top)
    exact hmem
  have hstep : ∀ k : ℕ, ∀ x : normRingOfIntegers E,
      ∃ a ∈ A, x - a ∈ IsLocalRing.maximalIdeal (normRingOfIntegers E) ^ k := by
    intro k
    induction k with
    | zero =>
      intro x
      exact ⟨0, A.zero_mem, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨a₁, ha₁, hx₁⟩ := ih x
      rw [hπ_max, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx₁
      obtain ⟨q, hq⟩ := hx₁
      obtain ⟨b, hb, hbq⟩ := hres_surj q
      have hdiff_q : q - b ∈ IsLocalRing.maximalIdeal (normRingOfIntegers E) := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hbq, sub_self]
      refine ⟨a₁ + π ^ k * b, A.add_mem ha₁ (A.mul_mem (A.pow_mem hπ_A k) hb), ?_⟩
      have heq : x - (a₁ + π ^ k * b) = π ^ k * (q - b) := by
        calc x - (a₁ + π ^ k * b) = (x - a₁) - π ^ k * b := by ring
          _ = π ^ k * q - π ^ k * b := by rw [hq]
          _ = π ^ k * (q - b) := by ring
      rw [heq, pow_succ, hπ_max, Ideal.span_singleton_pow]
      rw [hπ_max] at hdiff_q
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton (π ^ k))) hdiff_q
  let e := Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers E))
    (normRingOfIntegers K)
  have _ : IsDiscreteValuationRing (normRingOfIntegers K) := hDVR_K
  have _ : IsDiscreteValuationRing (normRingOfIntegers E) := hDVR_E
  have hmK_map : Ideal.map (algebraMap (normRingOfIntegers K) (normRingOfIntegers E))
      (IsLocalRing.maximalIdeal (normRingOfIntegers K)) =
      IsLocalRing.maximalIdeal (normRingOfIntegers E) ^ e :=
    ideal_map_maximalIdeal_eq_pow_ramificationIdx (normRingOfIntegers K) K
      (normRingOfIntegers E) E
  let A_mod : Submodule (normRingOfIntegers K) (normRingOfIntegers E) := A.toSubmodule
  have htop_le : (⊤ : Submodule (normRingOfIntegers K) (normRingOfIntegers E)) ≤
      A_mod ⊔ IsLocalRing.maximalIdeal (normRingOfIntegers K) • ⊤ := by
    intro x _
    obtain ⟨a, ha, hxa⟩ := hstep e x
    rw [← hmK_map] at hxa
    have hsmul : x - a ∈ (IsLocalRing.maximalIdeal (normRingOfIntegers K) •
        (⊤ : Submodule (normRingOfIntegers K) (normRingOfIntegers E))) := by
      refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2)
        (fun b y _ hy => ?_) hxa
      · rintro _ ⟨r, hr, rfl⟩
        have h1 : algebraMap (normRingOfIntegers K) (normRingOfIntegers E) r =
            r • (1 : normRingOfIntegers E) := by
          rw [Algebra.smul_def, mul_one]
        rw [h1]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · have : ∀ z ∈ IsLocalRing.maximalIdeal (normRingOfIntegers K) •
            (⊤ : Submodule (normRingOfIntegers K) (normRingOfIntegers E)),
            b * z ∈ IsLocalRing.maximalIdeal (normRingOfIntegers K) •
              (⊤ : Submodule (normRingOfIntegers K) (normRingOfIntegers E)) := by
          intro z hz
          refine Submodule.smul_induction_on hz (fun r hr u _ => ?_) (fun u v hu hv => ?_)
          · have hmul : b * (r • u) = r • (b * u) := by
              rw [Algebra.smul_def, Algebra.smul_def]; ring
            rw [hmul]
            exact Submodule.smul_mem_smul hr Submodule.mem_top
          · rw [mul_add]
            exact add_mem hu hv
        exact this y hy
    have hx_eq : x = a + (x - a) := by ring
    rw [hx_eq]
    exact Submodule.add_mem_sup ha hsmul
  have hjac : IsLocalRing.maximalIdeal (normRingOfIntegers K) ≤
      Ideal.jacobson (⊥ : Ideal (normRingOfIntegers K)) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  have hA_top : (⊤ : Submodule (normRingOfIntegers K) (normRingOfIntegers E)) ≤ A_mod :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top) hjac htop_le
  ext x
  simp only [Algebra.mem_top, iff_true]
  exact hA_top Submodule.mem_top

/-- Transport of `normRingOfIntegers_monogenic` to `LocalValRing`. -/
theorem localValRing_monogenic (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (M L : Type*) [NontriviallyNormedField M] [IsUltrametricDist M]
    [NormedAlgebra K M] [FiniteDimensional K M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    [NormedAlgebra M L] [FiniteDimensional M L] [IsScalarTower K M L] :
    ∃ α : LocalValRing p K L, Algebra.adjoin (LocalValRing p K M) {α} = ⊤ := by
  let _instAlgQpM : Algebra ℚ_[p] M := Algebra.compHom M (algebraMap ℚ_[p] K)
  have _instST_QpKM : IsScalarTower ℚ_[p] K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _instNormQpM : NormedAlgebra ℚ_[p] M :=
    { norm_smul_le := fun r x => by
        change ‖(algebraMap ℚ_[p] K r) • x‖ ≤ ‖r‖ * ‖x‖
        exact (norm_smul_le _ _).trans (by rw [norm_algebraMap']) }
  have _instFinQpM : FiniteDimensional ℚ_[p] M :=
    @FiniteDimensional.trans ℚ_[p] K M _ _ _ _ _ _instAlgQpM.toModule _instST_QpKM _ _
  exact @normRingOfIntegers_monogenic p _ M _ _ _instNormQpM _instFinQpM L _ _ _ _

/-! ## Section 3: Cardinality of Inertia Group `|G_0(L/M)| = e(L/M)` -/

/-- For a finite Galois extension `L / M` of `ℚ_[p]`-local fields, `|G_0(L/M)| = e(L/M)`. -/
theorem card_lowerRamificationGroup_zero_eq_ramificationIdx_norm (p : ℕ) [Fact p.Prime]
    {M : Type*} [NontriviallyNormedField M] [IsUltrametricDist M] [CompleteSpace M]
    [NormedAlgebra ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra M L] [FiniteDimensional M L] [IsGalois M L] :
    Nat.card (lowerRamificationGroup M L 0) =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers L))
        (normRingOfIntegers M) := by
  classical
  have hCharM : CharZero M :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] M).injective
  have hDVR_M : IsDiscreteValuationRing (normRingOfIntegers M) :=
    (localFieldData_of_padicExt p M).1
  have hDVR_L : IsDiscreteValuationRing (normRingOfIntegers L) :=
    @normRingOfIntegers_isDiscreteValuationRing M L _ _ inferInstance hCharM _ _ _ _ hDVR_M
  have hDed_M : IsDedekindDomain (normRingOfIntegers M) :=
    @isDedekindDomain_of_isDiscreteValuationRing_aux _ _ _ hDVR_M
  have hDed_L : IsDedekindDomain (normRingOfIntegers L) :=
    @isDedekindDomain_of_isDiscreteValuationRing_aux _ _ _ hDVR_L
  have hFin_OL : Module.Finite (normRingOfIntegers M) (normRingOfIntegers L) :=
    @normRingOfIntegers_module_finite M L _ _ inferInstance hCharM _ _ _ _ hDed_M
  have hIntClos : IsIntegralClosure (normRingOfIntegers L) (normRingOfIntegers M) L :=
    normRingOfIntegers_isIntegralClosure
  have hFinResM : Finite (IsLocalRing.ResidueField (normRingOfIntegers M)) :=
    (localFieldData_of_padicExt p M).2.2.2.1
  have _instPerfM : PerfectField (IsLocalRing.ResidueField (normRingOfIntegers M)) :=
    @PerfectField.ofFinite _ _ hFinResM
  let _instMSA : MulSemiringAction (L ≃ₐ[M] L) (normRingOfIntegers L) :=
    galRingMulSemiringAction M L
  have _instGalGrp : IsGaloisGroup (L ≃ₐ[M] L) (normRingOfIntegers M) (normRingOfIntegers L) := by
    have _ : IsGaloisGroup (L ≃ₐ[M] L) M L := IsGaloisGroup.of_isGalois M L
    have _ : Algebra.IsIntegral (normRingOfIntegers M) (normRingOfIntegers L) :=
      Algebra.IsIntegral.of_finite (normRingOfIntegers M) (normRingOfIntegers L)
    have _ : IsIntegrallyClosed (normRingOfIntegers M) := inferInstance
    have _ : SMulDistribClass (L ≃ₐ[M] L) (normRingOfIntegers L) L :=
      ⟨fun σ x y => by
        change σ ((x : L) * y) = σ (x : L) * σ y
        exact map_mul σ (x : L) y⟩
    exact IsGaloisGroup.of_isFractionRing (L ≃ₐ[M] L) (normRingOfIntegers M)
      (normRingOfIntegers L) M L
  have h_eq_inertia : lowerRamificationGroup M L 0 =
      Ideal.inertia (L ≃ₐ[M] L) (IsLocalRing.maximalIdeal (normRingOfIntegers L)) := by
    ext σ
    rw [Ideal.mem_inertia]
    constructor
    · intro hσ x
      have hmem := hσ x
      rw [zero_add, pow_one] at hmem
      exact hmem
    · intro hσ x
      rw [zero_add, pow_one]
      exact hσ x
  let pM : Ideal (normRingOfIntegers M) := IsLocalRing.maximalIdeal (normRingOfIntegers M)
  let pL : Ideal (normRingOfIntegers L) := IsLocalRing.maximalIdeal (normRingOfIntegers L)
  have _ : IsDiscreteValuationRing (normRingOfIntegers M) := hDVR_M
  have _ : IsDiscreteValuationRing (normRingOfIntegers L) := hDVR_L
  have _ : pL.LiesOver pM := by
    refine ⟨Ideal.ext fun x => ?_⟩
    change x ∈ IsLocalRing.maximalIdeal (normRingOfIntegers M) ↔
      algebraMap (normRingOfIntegers M) (normRingOfIntegers L) x ∈
        IsLocalRing.maximalIdeal (normRingOfIntegers L)
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, not_iff_not]
    exact isUnit_map_iff (algebraMap (normRingOfIntegers M) (normRingOfIntegers L)) x |>.symm
  have hFin_pM : Finite pM.ResidueField := by
    have _ : pM.IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
    let _ : Field ((normRingOfIntegers M) ⧸ pM) := Ideal.Quotient.field pM
    have hsurj : Function.Surjective
        (algebraMap ((normRingOfIntegers M) ⧸ pM) pM.ResidueField) := by
      intro z
      obtain ⟨⟨a, s⟩, hzs⟩ :=
        IsLocalization.surj (nonZeroDivisors ((normRingOfIntegers M) ⧸ pM)) z
      have hs0 : (s : (normRingOfIntegers M) ⧸ pM) ≠ 0 :=
        mem_nonZeroDivisors_iff_ne_zero.mp s.2
      refine ⟨a * (s : (normRingOfIntegers M) ⧸ pM)⁻¹, ?_⟩
      apply mul_right_cancel₀ (map_ne_zero_of_mem_nonZeroDivisors _
        pM.injective_algebraMap_quotient_residueField s.2)
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hs0, mul_one, hzs]
    exact @Finite.of_surjective ((normRingOfIntegers M) ⧸ pM) pM.ResidueField hFinResM _ hsurj
  have _ : PerfectField pM.ResidueField := @PerfectField.ofFinite _ _ hFin_pM
  have _ : Algebra.IsIntegral (normRingOfIntegers M) (normRingOfIntegers L) :=
    Algebra.IsIntegral.of_finite (normRingOfIntegers M) (normRingOfIntegers L)
  have _ : Module.Free (normRingOfIntegers M) (normRingOfIntegers L) :=
    Module.free_of_finite_type_torsion_free'
  have _ : Module.Flat (normRingOfIntegers M) (normRingOfIntegers L) := Module.Flat.of_free
  rw [h_eq_inertia,
    Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[M] L) pM pL,
    Ideal.ramificationIdxIn_eq_ramificationIdx pM pL (L ≃ₐ[M] L)]

/-- Transport of `card_lowerRamificationGroup_zero_eq_ramificationIdx_norm` to `LocalValRing`. -/
theorem card_lowerRamificationGroup_zero_eq_ramificationIdx (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (M L : Type*) [NontriviallyNormedField M] [IsUltrametricDist M]
    [CompleteSpace M] [NormedAlgebra K M] [FiniteDimensional K M]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    [NormedAlgebra M L] [FiniteDimensional M L] [IsScalarTower K M L] [IsGalois M L] :
    Nat.card (lowerRamificationGroup M L 0) =
      Ideal.ramificationIdx (IsLocalRing.maximalIdeal (LocalValRing p K L))
        (LocalValRing p K M) := by
  let _instAlgQpM : Algebra ℚ_[p] M := Algebra.compHom M (algebraMap ℚ_[p] K)
  have _instST_QpKM : IsScalarTower ℚ_[p] K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _instNormQpM : NormedAlgebra ℚ_[p] M :=
    { norm_smul_le := fun r x => by
        change ‖(algebraMap ℚ_[p] K r) • x‖ ≤ ‖r‖ * ‖x‖
        exact (norm_smul_le _ _).trans (by rw [norm_algebraMap']) }
  have _instFinQpM : FiniteDimensional ℚ_[p] M :=
    @FiniteDimensional.trans ℚ_[p] K M _ _ _ _ _ _instAlgQpM.toModule _instST_QpKM _ _
  exact @card_lowerRamificationGroup_zero_eq_ramificationIdx_norm p _ M _ _ _ _instNormQpM
    _instFinQpM L _ _ _ _ _

end SimplyBranched.Conductors.DDMM
