/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterChartReduction

/-!
# Localized Special-Fibre Reduction Homs on Cluster Chart Rings

Lifts the polynomial/annulus reduction homs from `ClusterChartReduction` to the localized
chart rings `ringInf`, `ringSm s`, and `ringAn t`:
1. `evInf : ringInf →+* RatFunc k_L` with kernel `(ϖ)`.
2. `evSm s : ringSm s →+* RatFunc k_L` with kernel `(ϖ)` and `evSm s (P_s * denomSm) ≠ 0`.
3. `evAnU t, evAnV t : ringAn t →+* RatFunc k_L` with kernels `(ϖ, v_t)`, `(ϖ, u_t)`, and
   common kernel `(ϖ)`.
4. `ratFunc_sq_add_X_mul_eq_zero`: valuation-parity helper for odd-cluster nodes.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Polynomial Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section Helpers

lemma subalgebra_map_prod_eq_one {R F B : Type u} [CommRing R] [Field F] [Algebra R F]
    [CommRing B] {A : Subalgebra R F} (φ : A →+* B)
    {α : Type*} (S : Finset α) (g : α → F) (hg : ∀ a ∈ S, g a ∈ A)
    (h1 : ∀ a (ha : a ∈ S), φ ⟨g a, hg a ha⟩ = 1) :
    φ ⟨∏ a ∈ S, g a, prod_mem hg⟩ = 1 := by
  revert hg h1
  induction S using Finset.cons_induction with
  | empty =>
    intro hg _
    have he : (⟨∏ a ∈ (∅ : Finset α), g a, prod_mem hg⟩ : A) = 1 :=
      Subtype.ext (Finset.prod_empty (f := g))
    rw [he, φ.map_one]
  | cons a S' ha ih =>
    intro hg h1
    have hgs : ∀ x ∈ S', g x ∈ A := fun x hx => hg x (Finset.mem_cons_of_mem hx)
    have hmul : (⟨∏ x ∈ S'.cons a ha, g x, prod_mem hg⟩ : A) =
        ⟨g a, hg a (Finset.mem_cons_self a S')⟩ * ⟨∏ x ∈ S', g x, prod_mem hgs⟩ :=
      Subtype.ext (Finset.prod_cons ha)
    rw [hmul, φ.map_mul, h1 a (Finset.mem_cons_self a S'),
      ih hgs (fun x hx => h1 x (Finset.mem_cons_of_mem hx)), one_mul]

lemma subalgebra_map_prod_ne_zero {R F B : Type u} [CommRing R] [Field F] [Algebra R F]
    [CommRing B] [IsDomain B] {A : Subalgebra R F} (φ : A →+* B)
    {α : Type*} (S : Finset α) (g : α → F) (hg : ∀ a ∈ S, g a ∈ A)
    (hne : ∀ a (ha : a ∈ S), φ ⟨g a, hg a ha⟩ ≠ 0) :
    φ ⟨∏ a ∈ S, g a, prod_mem hg⟩ ≠ 0 := by
  revert hg hne
  induction S using Finset.cons_induction with
  | empty =>
    intro hg _
    have he : (⟨∏ a ∈ (∅ : Finset α), g a, prod_mem hg⟩ : A) = 1 :=
      Subtype.ext (Finset.prod_empty (f := g))
    rw [he, φ.map_one]; exact one_ne_zero
  | cons a S' ha ih =>
    intro hg hne
    have hgs : ∀ x ∈ S', g x ∈ A := fun x hx => hg x (Finset.mem_cons_of_mem hx)
    have hmul : (⟨∏ x ∈ S'.cons a ha, g x, prod_mem hg⟩ : A) =
        ⟨g a, hg a (Finset.mem_cons_self a S')⟩ * ⟨∏ x ∈ S', g x, prod_mem hgs⟩ :=
      Subtype.ext (Finset.prod_cons ha)
    rw [hmul, φ.map_mul]
    exact mul_ne_zero (hne a (Finset.mem_cons_self a S'))
      (ih hgs (fun x hx => hne x (Finset.mem_cons_of_mem hx)))

lemma locReduceRatFunc_eq_zero_iff_two {R k F : Type u} [CommRing R] [Field k] [Field F] [Algebra R F]
    {A₀ A : Subalgebra R F} (hA : A₀ ≤ A) (d : A₀)
    (hloc : let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
      IsLocalization.Away d A)
    (φ : A₀ →+* Polynomial k) (hd : φ d ≠ 0) (r : R) (g : A₀)
    (hker : ∀ z : A₀, φ z = 0 ↔ ∃ p q : A₀, z = algebraMap R A₀ r * p + g * q) (x : A) :
    locReduceRatFunc hA d hloc φ hd x = 0 ↔
      ∃ p q : A, x = algebraMap R A r * p + Subalgebra.inclusion hA g * q := by
  let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
  constructor
  · intro hx0
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := A) d x
    have ha_map := congrArg (locReduceRatFunc hA d hloc φ hd) ha
    rw [map_mul, hx0, zero_mul, locReduceRatFunc_algebraMap] at ha_map
    have hφa : φ a = 0 := IsFractionRing.injective (Polynomial k) (RatFunc k) (ha_map.symm.trans (map_zero _).symm)
    obtain ⟨p₀, q₀, hpq⟩ := (hker a).mp hφa
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := A) d
    refine ⟨algebraMap A₀ A p₀ * ((u⁻¹ : Aˣ) : A) ^ n, algebraMap A₀ A q₀ * ((u⁻¹ : Aˣ) : A) ^ n, ?_⟩
    have hx_eq : x = algebraMap A₀ A a * ((u⁻¹ : Aˣ) : A) ^ n := by
      have h1 := congrArg (fun z : A => z * ((u⁻¹ : Aˣ) : A) ^ n) ha
      rw [mul_assoc, ← mul_pow, show algebraMap A₀ A d * ((u⁻¹ : Aˣ) : A) = 1 by
        rw [← hu]; exact u.mul_inv, one_pow, mul_one] at h1
      exact h1
    rw [hx_eq, hpq, map_add, map_mul, map_mul, add_mul, mul_assoc, mul_assoc]; rfl
  · rintro ⟨p, q, rfl⟩
    rw [map_add, map_mul, map_mul]
    have hr0 : locReduceRatFunc hA d hloc φ hd (algebraMap R A r) = 0 := by
      change locReduceRatFunc hA d hloc φ hd (algebraMap A₀ A (algebraMap R A₀ r)) = 0
      rw [locReduceRatFunc_algebraMap, (hker _).mpr ⟨1, 0, by simp⟩, map_zero]
    have hg0 : locReduceRatFunc hA d hloc φ hd (Subalgebra.inclusion hA g) = 0 := by
      change locReduceRatFunc hA d hloc φ hd (algebraMap A₀ A g) = 0
      rw [locReduceRatFunc_algebraMap, (hker g).mpr ⟨0, 1, by simp⟩, map_zero]
    rw [hr0, hg0, zero_mul, zero_mul, add_zero]

lemma locReduceRatFunc_both_zero_iff {R k F : Type u} [CommRing R] [Field k] [Field F] [Algebra R F]
    {A₀ A : Subalgebra R F} (hA : A₀ ≤ A) (d : A₀)
    (hloc : let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
      IsLocalization.Away d A)
    (φ₁ φ₂ : A₀ →+* Polynomial k) (hd₁ : φ₁ d ≠ 0) (hd₂ : φ₂ d ≠ 0) (r : R)
    (hker : ∀ z : A₀, φ₁ z = 0 ∧ φ₂ z = 0 ↔ algebraMap R A₀ r ∣ z) (x : A) :
    locReduceRatFunc hA d hloc φ₁ hd₁ x = 0 ∧ locReduceRatFunc hA d hloc φ₂ hd₂ x = 0 ↔
      algebraMap R A r ∣ x := by
  let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := A) d x
    have ha1 := congrArg (locReduceRatFunc hA d hloc φ₁ hd₁) ha
    have ha2 := congrArg (locReduceRatFunc hA d hloc φ₂ hd₂) ha
    rw [map_mul, h1, zero_mul, locReduceRatFunc_algebraMap] at ha1
    rw [map_mul, h2, zero_mul, locReduceRatFunc_algebraMap] at ha2
    have hφ1 : φ₁ a = 0 := IsFractionRing.injective (Polynomial k) (RatFunc k) (ha1.symm.trans (map_zero _).symm)
    have hφ2 : φ₂ a = 0 := IsFractionRing.injective (Polynomial k) (RatFunc k) (ha2.symm.trans (map_zero _).symm)
    obtain ⟨b, hb⟩ := (hker a).mp ⟨hφ1, hφ2⟩
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := A) d
    refine ⟨algebraMap A₀ A b * ((u⁻¹ : Aˣ) : A) ^ n, ?_⟩
    have hx_eq : x = algebraMap A₀ A a * ((u⁻¹ : Aˣ) : A) ^ n := by
      have h' := congrArg (fun z : A => z * ((u⁻¹ : Aˣ) : A) ^ n) ha
      rw [mul_assoc, ← mul_pow, show algebraMap A₀ A d * ((u⁻¹ : Aˣ) : A) = 1 by
        rw [← hu]; exact u.mul_inv, one_pow, mul_one] at h'
      exact h'
    rw [hx_eq, hb, map_mul, mul_assoc]; rfl
  · rintro ⟨q, rfl⟩
    have hr1 : locReduceRatFunc hA d hloc φ₁ hd₁ (algebraMap R A r) = 0 := by
      change locReduceRatFunc hA d hloc φ₁ hd₁ (algebraMap A₀ A (algebraMap R A₀ r)) = 0
      rw [locReduceRatFunc_algebraMap, ((hker _).mpr dvd_rfl).1, map_zero]
    have hr2 : locReduceRatFunc hA d hloc φ₂ hd₂ (algebraMap R A r) = 0 := by
      change locReduceRatFunc hA d hloc φ₂ hd₂ (algebraMap A₀ A (algebraMap R A₀ r)) = 0
      rw [locReduceRatFunc_algebraMap, ((hker _).mpr dvd_rfl).2, map_zero]
    rw [map_mul, map_mul, hr1, hr2, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}

lemma adjoinReducePoly_gen (t : RatFunc L) (hinj : Function.Injective (Polynomial.aeval (R := L) t))
    (ht : t ∈ Algebra.adjoin (normRingOfIntegers L) ({t} : Set (RatFunc L))) :
    adjoinReducePoly t hinj ⟨t, ht⟩ = Polynomial.X := by
  change ((polyEquivAdjoin t hinj).symm ⟨t, ht⟩).map (IsLocalRing.residue (normRingOfIntegers L)) = Polynomial.X
  have h1 : (polyEquivAdjoin t hinj).symm ⟨t, ht⟩ = Polynomial.X := by
    apply (polyEquivAdjoin t hinj).injective
    rw [AlgEquiv.apply_symm_apply]
    change _ = Polynomial.aeval (⟨t, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
      Algebra.adjoin (normRingOfIntegers L) ({t} : Set (RatFunc L))) Polynomial.X
    exact (Polynomial.aeval_X _).symm
  rw [h1, Polynomial.map_X]

lemma adjoinReducePoly_algebraMap (t : RatFunc L) (hinj : Function.Injective (Polynomial.aeval (R := L) t))
    (c : normRingOfIntegers L) :
    adjoinReducePoly t hinj (algebraMap (normRingOfIntegers L) _ c) =
      Polynomial.C (IsLocalRing.residue (normRingOfIntegers L) c) := by
  change ((polyEquivAdjoin t hinj).symm (algebraMap (normRingOfIntegers L) _ c)).map _ = _
  have h1 : (polyEquivAdjoin t hinj).symm (algebraMap (normRingOfIntegers L) _ c) = Polynomial.C c := by
    apply (polyEquivAdjoin t hinj).injective
    rw [AlgEquiv.apply_symm_apply]
    exact ((polyEquivAdjoin t hinj).commutes c).symm
  rw [h1, Polynomial.map_C]

end Helpers

section LocalizedReductions

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-- Pre-localized infinity ring `𝒪_L[z_∞]`. -/
abbrev ringInfPre (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Subalgebra (normRingOfIntegers L) (RatFunc L) :=
  Algebra.adjoin (normRingOfIntegers L) {zInfCoord ϖ hϖ f hR2}

lemma ringInfPre_le_ringInf (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    ringInfPre ϖ hϖ f hR2 ≤ ringInf ϖ hϖ f hR2 :=
  Algebra.adjoin_le fun _ hy => by rw [Set.mem_singleton_iff.mp hy]; exact Algebra.subset_adjoin (Set.mem_insert _ _)

lemma denomInf_mem_ringInfPre (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    denomInf ϖ hϖ f hR2 ∈ ringInfPre ϖ hϖ f hR2 :=
  prod_mem fun r hr => sub_mem (one_mem _) (mul_mem
    ((ringInfPre ϖ hϖ f hR2).algebraMap_mem
      ⟨rootOffset ϖ hϖ f (rootProper f hR2) r,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f (rootProper f hR2) hr)⟩)
    (Algebra.subset_adjoin (Set.mem_singleton _)))

lemma ringInf_isLoc_ringInfPre (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (ringInfPre ϖ hϖ f hR2) (ringInf ϖ hϖ f hR2) :=
      (Subalgebra.inclusion (ringInfPre_le_ringInf ϖ hϖ f hR2)).toAlgebra
    IsLocalization.Away (⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩ : ringInfPre ϖ hϖ f hR2)
      (ringInf ϖ hϖ f hR2) := by
  have hne : denomInf ϖ hϖ f hR2 ≠ 0 := by
    dsimp only [denomInf]
    rw [Finset.prod_congr rfl (fun r _ => one_sub_rootOffset_mul_zInf ϖ hϖ f hR2 r)]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => div_ne_zero (ratX_sub_ratC_ne_zero r) (ratX_sub_ratC_ne_zero _)
  refine isLocalization_away_of_adjoin_inv (ringInfPre_le_ringInf ϖ hϖ f hR2)
    ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩ hne
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))) ?_
  let S : Set (RatFunc L) := {(denomInf ϖ hϖ f hR2)⁻¹}
  refine Algebra.adjoin_le fun y hy => ?_
  change y ∈ Algebra.adjoin (ringInfPre ϖ hϖ f hR2) S
  rcases hy with rfl | rfl
  · exact (Algebra.adjoin (ringInfPre ϖ hϖ f hR2) S).algebraMap_mem ⟨_, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  · exact Algebra.subset_adjoin (Set.mem_singleton _)

lemma aeval_zInf_inj (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Function.Injective (Polynomial.aeval (R := L) (zInfCoord ϖ hϖ f hR2)) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hEq : zInfCoord ϖ hϖ f hR2 =
      ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) / (ratX L - ratC (finsetCenter (rootProper f hR2).1)) := by
    dsimp only [zInfCoord, xCoord]; rw [inv_div]
  rw [hEq]
  exact aeval_inv_affine_inj _ _ (zpow_ne_zero _ hϖ_ne)

lemma evInfPre_denomInf_ne (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    adjoinReducePoly (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2)
      ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩ ≠ 0 := by
  intro h0
  have hev0 : (adjoinReducePoly (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2)
      ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩).eval 0 = 0 := by rw [h0]; simp
  let φ : ringInfPre ϖ hϖ f hR2 →+* resFieldL L :=
    (Polynomial.evalRingHom 0).comp (adjoinReducePoly (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2))
  have hz_mem : zInfCoord ϖ hϖ f hR2 ∈ ringInfPre ϖ hϖ f hR2 := Algebra.subset_adjoin (Set.mem_singleton _)
  have hz0 : φ ⟨zInfCoord ϖ hϖ f hR2, hz_mem⟩ = 0 := by
    dsimp only [φ, RingHom.comp_apply, Polynomial.coe_evalRingHom]
    rw [adjoinReducePoly_gen, Polynomial.eval_X]
  have hg : ∀ r ∈ polyRootSetIn L f,
      (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2) ∈ ringInfPre ϖ hϖ f hR2 :=
    fun r hr => sub_mem (one_mem _) (mul_mem ((ringInfPre ϖ hϖ f hR2).algebraMap_mem
      ⟨rootOffset ϖ hϖ f (rootProper f hR2) r,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f (rootProper f hR2) hr)⟩) hz_mem)
  have h1 : φ ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩ = 1 :=
    subalgebra_map_prod_eq_one φ (polyRootSetIn L f) _ hg fun r hr => by
      let c : normRingOfIntegers L := ⟨rootOffset ϖ hϖ f (rootProper f hR2) r,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f (rootProper f hR2) hr)⟩
      have heq : (⟨1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2,
          hg r hr⟩ : ringInfPre ϖ hϖ f hR2) =
          1 - algebraMap (normRingOfIntegers L) (ringInfPre ϖ hϖ f hR2) c * ⟨zInfCoord ϖ hϖ f hR2, hz_mem⟩ :=
        Subtype.ext rfl
      rw [heq, φ.map_sub, φ.map_one, φ.map_mul, hz0, mul_zero, sub_zero]
  exact one_ne_zero (h1.symm.trans hev0)

/-- Reduction hom `evInf : ringInf →+* RatFunc k_L` with kernel `(ϖ)`. -/
def evInf (hR2 : 2 ≤ (polyRootSetIn L f).card) : ringInf ϖ hϖ f hR2 →+* RatFunc (resFieldL L) :=
  locReduceRatFunc (ringInfPre_le_ringInf ϖ hϖ f hR2)
    ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩
    (ringInf_isLoc_ringInfPre ϖ hϖ f hR2)
    (adjoinReducePoly (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2))
    (evInfPre_denomInf_ne ϖ hϖ f hR2)

lemma evInf_eq_zero_iff (hR2 : 2 ≤ (polyRootSetIn L f).card) (x : ringInf ϖ hϖ f hR2) :
    evInf ϖ hϖ f hR2 x = 0 ↔ algebraMap (normRingOfIntegers L) _ ϖ ∣ x :=
  locReduceRatFunc_eq_zero_iff _ _ _ _ _ ϖ (adjoinReducePoly_eq_zero_iff ϖ hϖ _ _) x

/-- Pre-localized smooth ring `𝒪_L[x_s]`. -/
abbrev ringSmPre (s : ProperCluster L f) : Subalgebra (normRingOfIntegers L) (RatFunc L) :=
  Algebra.adjoin (normRingOfIntegers L) {xCoord ϖ hϖ f s}

lemma ringSmPre_le_ringSm (s : ProperCluster L f) : ringSmPre ϖ hϖ f s ≤ ringSm ϖ hϖ f s :=
  Algebra.adjoin_le fun _ hy => by rw [Set.mem_singleton_iff.mp hy]; exact Algebra.subset_adjoin (Set.mem_insert _ _)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma mem_of_mem_properChildRoots (s : ProperCluster L f) {r : L}
    (hr : r ∈ properChildRoots f s) : r ∈ s.1 := by
  obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hr
  have ht_cl := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  exact (Finset.ssubset_iff_subset_ne.mp ht_cl.2.2.1).1 hrt

lemma denomSm_mem_ringSmPre (s : ProperCluster L f) : denomSm ϖ hϖ f s ∈ ringSmPre ϖ hϖ f s := by
  refine mul_mem (prod_mem fun r hr => ?_) (prod_mem fun r hr => ?_)
  · exact sub_mem (Algebra.subset_adjoin (Set.mem_singleton _))
      ((ringSmPre ϖ hϖ f s).algebraMap_mem ⟨rootOffset ϖ hϖ f s r,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (mem_of_mem_properChildRoots f s hr))⟩)
  · refine add_mem (one_mem _) (mul_mem ?_ (Algebra.subset_adjoin (Set.mem_singleton _)))
    exact (ringSmPre ϖ hϖ f s).algebraMap_mem
      ⟨_, mem_normRingOfIntegers_iff.mpr (norm_extCoeff_lt_one ϖ hϖ f s
        (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).le⟩

lemma singPolySm_mem_ringSmPre (s : ProperCluster L f) :
    (∏ r ∈ singChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))) ∈ ringSmPre ϖ hϖ f s :=
  prod_mem fun r hr => sub_mem (Algebra.subset_adjoin (Set.mem_singleton _))
    ((ringSmPre ϖ hϖ f s).algebraMap_mem ⟨rootOffset ϖ hϖ f s r,
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1)⟩)

lemma ringSm_isLoc_ringSmPre (s : ProperCluster L f) :
    let _ : Algebra (ringSmPre ϖ hϖ f s) (ringSm ϖ hϖ f s) :=
      (Subalgebra.inclusion (ringSmPre_le_ringSm ϖ hϖ f s)).toAlgebra
    IsLocalization.Away (⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩ : ringSmPre ϖ hϖ f s)
      (ringSm ϖ hϖ f s) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hne : denomSm ϖ hϖ f s ≠ 0 := by
    dsimp only [denomSm]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => ?_) (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
    · rw [xCoord_sub_rootOffset]
      exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
    · rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2]
      exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr fun h =>
        (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1)))
  refine isLocalization_away_of_adjoin_inv (ringSmPre_le_ringSm ϖ hϖ f s)
    ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩ hne
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))) ?_
  let S : Set (RatFunc L) := {(denomSm ϖ hϖ f s)⁻¹}
  refine Algebra.adjoin_le fun y hy => ?_
  change y ∈ Algebra.adjoin (ringSmPre ϖ hϖ f s) S
  rcases hy with rfl | rfl
  · exact (Algebra.adjoin (ringSmPre ϖ hϖ f s) S).algebraMap_mem ⟨_, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  · exact Algebra.subset_adjoin (Set.mem_singleton _)

lemma aeval_xCoord_inj (s : ProperCluster L f) :
    Function.Injective (Polynomial.aeval (R := L) (xCoord ϖ hϖ f s)) :=
  aeval_affine_inj _ _ (zpow_ne_zero _ (fun h0 => hϖ.ne_zero (Subtype.ext h0)))

lemma evSmPre_denomSm_ne (s : ProperCluster L f) :
    adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
      ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩ ≠ 0 := by
  let φ := adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
  have hx_mem : xCoord ϖ hϖ f s ∈ ringSmPre ϖ hϖ f s := Algebra.subset_adjoin (Set.mem_singleton _)
  have hX : φ ⟨xCoord ϖ hϖ f s, hx_mem⟩ = Polynomial.X := adjoinReducePoly_gen _ _ hx_mem
  have hC : ∀ c : normRingOfIntegers L, φ (algebraMap _ _ c) = Polynomial.C (IsLocalRing.residue _ c) :=
    adjoinReducePoly_algebraMap _ _
  have hg1 : ∀ r ∈ properChildRoots f s,
      (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)) ∈ ringSmPre ϖ hϖ f s := fun r hr =>
    sub_mem hx_mem ((ringSmPre ϖ hϖ f s).algebraMap_mem ⟨rootOffset ϖ hϖ f s r,
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (mem_of_mem_properChildRoots f s hr))⟩)
  have hg2 : ∀ r ∈ (polyRootSetIn L f) \ s.1,
      (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s) ∈ ringSmPre ϖ hϖ f s :=
    fun r hr => add_mem (one_mem _) (mul_mem ((ringSmPre ϖ hϖ f s).algebraMap_mem
      ⟨_, mem_normRingOfIntegers_iff.mpr (norm_extCoeff_lt_one ϖ hϖ f s
        (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).le⟩) hx_mem)
  let P₁ : ringSmPre ϖ hϖ f s := ⟨_, prod_mem hg1⟩
  let P₂ : ringSmPre ϖ hϖ f s := ⟨_, prod_mem hg2⟩
  have hP1 : φ P₁ ≠ 0 := subalgebra_map_prod_ne_zero φ (properChildRoots f s) _ hg1 fun r hr => by
    let c : normRingOfIntegers L := ⟨rootOffset ϖ hϖ f s r,
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (mem_of_mem_properChildRoots f s hr))⟩
    have heq : (⟨xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r), hg1 r hr⟩ : ringSmPre ϖ hϖ f s) =
        ⟨xCoord ϖ hϖ f s, hx_mem⟩ - algebraMap (normRingOfIntegers L) (ringSmPre ϖ hϖ f s) c := Subtype.ext rfl
    rw [heq, φ.map_sub, hX, hC c]; exact Polynomial.X_sub_C_ne_zero _
  have hP2 : φ P₂ ≠ 0 := subalgebra_map_prod_ne_zero φ ((polyRootSetIn L f) \ s.1) _ hg2 fun r hr => by
    let c : normRingOfIntegers L := ⟨_, mem_normRingOfIntegers_iff.mpr (norm_extCoeff_lt_one ϖ hϖ f s
      (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).le⟩
    have heq : (⟨1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s,
        hg2 r hr⟩ : ringSmPre ϖ hϖ f s) =
        1 + algebraMap (normRingOfIntegers L) (ringSmPre ϖ hϖ f s) c * ⟨xCoord ϖ hϖ f s, hx_mem⟩ := Subtype.ext rfl
    have hres0 : IsLocalRing.residue (normRingOfIntegers L) c = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_normRingOfIntegers_iff]
      exact norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
    rw [heq, φ.map_add, φ.map_one, φ.map_mul, hC c, hX, hres0, Polynomial.C_0, zero_mul, add_zero]
    exact one_ne_zero
  have hfac : (⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩ : ringSmPre ϖ hϖ f s) = P₁ * P₂ := by
    apply Subtype.ext; rw [Subalgebra.coe_mul]; rfl
  change φ ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩ ≠ 0
  rw [hfac, φ.map_mul]
  exact mul_ne_zero hP1 hP2

/-- Reduction hom `evSm s : ringSm s →+* RatFunc k_L` with kernel `(ϖ)`. -/
def evSm (s : ProperCluster L f) : ringSm ϖ hϖ f s →+* RatFunc (resFieldL L) :=
  locReduceRatFunc (ringSmPre_le_ringSm ϖ hϖ f s)
    ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩
    (ringSm_isLoc_ringSmPre ϖ hϖ f s)
    (adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s))
    (evSmPre_denomSm_ne ϖ hϖ f s)

lemma evSm_eq_zero_iff (s : ProperCluster L f) (x : ringSm ϖ hϖ f s) :
    evSm ϖ hϖ f s x = 0 ↔ algebraMap (normRingOfIntegers L) _ ϖ ∣ x :=
  locReduceRatFunc_eq_zero_iff _ _ _ _ _ ϖ (adjoinReducePoly_eq_zero_iff ϖ hϖ _ _) x

lemma evSm_singPoly_mul_denomSm_ne (s : ProperCluster L f) :
    evSm ϖ hϖ f s ⟨(∏ r ∈ singChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))) *
      denomSm ϖ hϖ f s, mul_mem (ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s))
        (ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s))⟩ ≠ 0 := by
  let p_pre : ringSmPre ϖ hϖ f s :=
    ⟨(∏ r ∈ singChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))) * denomSm ϖ hϖ f s,
      mul_mem (singPolySm_mem_ringSmPre ϖ hϖ f s) (denomSm_mem_ringSmPre ϖ hϖ f s)⟩
  let _ : Algebra (ringSmPre ϖ hϖ f s) (ringSm ϖ hϖ f s) :=
    (Subalgebra.inclusion (ringSmPre_le_ringSm ϖ hϖ f s)).toAlgebra
  have h1 : evSm ϖ hϖ f s (algebraMap (ringSmPre ϖ hϖ f s) (ringSm ϖ hϖ f s) p_pre) =
      algebraMap (Polynomial (resFieldL L)) (RatFunc (resFieldL L))
        (adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s) p_pre) :=
    locReduceRatFunc_algebraMap (ringSmPre_le_ringSm ϖ hϖ f s) _
      (ringSm_isLoc_ringSmPre ϖ hϖ f s) _ (evSmPre_denomSm_ne ϖ hϖ f s) p_pre
  change evSm ϖ hϖ f s (algebraMap (ringSmPre ϖ hϖ f s) (ringSm ϖ hϖ f s) p_pre) ≠ 0
  rw [h1]
  intro h0
  have hp0 := IsFractionRing.injective (Polynomial (resFieldL L)) (RatFunc (resFieldL L)) (h0.trans (map_zero _).symm)
  let φ := adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
  have hx_mem : xCoord ϖ hϖ f s ∈ ringSmPre ϖ hϖ f s := Algebra.subset_adjoin (Set.mem_singleton _)
  have hX : φ ⟨xCoord ϖ hϖ f s, hx_mem⟩ = Polynomial.X := adjoinReducePoly_gen _ _ hx_mem
  have hC : ∀ c : normRingOfIntegers L, φ (algebraMap _ _ c) = Polynomial.C (IsLocalRing.residue _ c) :=
    adjoinReducePoly_algebraMap _ _
  have hg : ∀ r ∈ singChildRoots f s,
      (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)) ∈ ringSmPre ϖ hϖ f s := fun r hr =>
    sub_mem hx_mem ((ringSmPre ϖ hϖ f s).algebraMap_mem ⟨rootOffset ϖ hϖ f s r,
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1)⟩)
  have hsing_ne : φ ⟨_, prod_mem hg⟩ ≠ 0 := subalgebra_map_prod_ne_zero φ (singChildRoots f s) _ hg fun r hr => by
    let c : normRingOfIntegers L := ⟨rootOffset ϖ hϖ f s r,
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1)⟩
    have heq : (⟨xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r), hg r hr⟩ : ringSmPre ϖ hϖ f s) =
        ⟨xCoord ϖ hϖ f s, hx_mem⟩ - algebraMap (normRingOfIntegers L) (ringSmPre ϖ hϖ f s) c := Subtype.ext rfl
    rw [heq, φ.map_sub, hX, hC c]; exact Polynomial.X_sub_C_ne_zero _
  have hp_eq : p_pre = ⟨_, prod_mem hg⟩ * ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩ := by
    apply Subtype.ext; rw [Subalgebra.coe_mul]
  have hmul_ne : φ p_pre ≠ 0 := by
    rw [hp_eq, φ.map_mul]; exact mul_ne_zero hsing_ne (evSmPre_denomSm_ne ϖ hϖ f s)
  exact hmul_ne hp0

/-- Reduction homs `evAnU, evAnV : ringAn t →+* RatFunc k_L` with kernels `(ϖ, v_t)`, `(ϖ, u_t)`,
and intersection `(ϖ)`. -/
def evAnU (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ringAn ϖ hϖ f t →+* RatFunc (resFieldL L) :=
  locReduceRatFunc (ringAnPre_le_ringAn ϖ hϖ f t)
    ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩
    (ringAn_isLoc_ringAnPre ϖ hϖ f t)
    (evAnPreU ϖ hϖ f t)
    (fun h0 => (evAnPre_denomAn_eval_zero_ne ϖ hϖ f t).1 (by rw [h0]; simp))

def evAnV (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ringAn ϖ hϖ f t →+* RatFunc (resFieldL L) :=
  locReduceRatFunc (ringAnPre_le_ringAn ϖ hϖ f t)
    ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩
    (ringAn_isLoc_ringAnPre ϖ hϖ f t)
    (evAnPreV ϖ hϖ f t)
    (fun h0 => (evAnPre_denomAn_eval_zero_ne ϖ hϖ f t).2 (by rw [h0]; simp))

lemma evAnU_eq_zero_iff (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (x : ringAn ϖ hϖ f t) :
    evAnU ϖ hϖ f t x = 0 ↔ ∃ p q : ringAn ϖ hϖ f t,
      x = algebraMap (normRingOfIntegers L) _ ϖ * p +
        ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ * q :=
  locReduceRatFunc_eq_zero_iff_two _ _ _ _ _ ϖ
    ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    (evAnPreU_eq_zero_iff ϖ hϖ f t) x

lemma evAnV_eq_zero_iff (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (x : ringAn ϖ hϖ f t) :
    evAnV ϖ hϖ f t x = 0 ↔ ∃ p q : ringAn ϖ hϖ f t,
      x = algebraMap (normRingOfIntegers L) _ ϖ * p +
        ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ * q :=
  locReduceRatFunc_eq_zero_iff_two _ _ _ _ _ ϖ
    ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    (evAnPreV_eq_zero_iff ϖ hϖ f t) x

lemma evAn_both_zero_iff (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (x : ringAn ϖ hϖ f t) :
    evAnU ϖ hϖ f t x = 0 ∧ evAnV ϖ hϖ f t x = 0 ↔ algebraMap (normRingOfIntegers L) _ ϖ ∣ x :=
  locReduceRatFunc_both_zero_iff _ _ _ _ _ _ _ ϖ (evAnPre_both_zero_iff ϖ hϖ f t) x

end LocalizedReductions

/-- In `RatFunc k`, if `w : k[X]` has `w.eval 0 ≠ 0`, then `a^2 + X * w(X) * b^2 = 0` implies `a = 0 ∧ b = 0`. -/
lemma ratFunc_sq_add_X_mul_eq_zero {k : Type u} [Field k] {w : Polynomial k} (hw : w.eval 0 ≠ 0)
    {a b : RatFunc k} (hab : a ^ 2 + ratX k * algebraMap (Polynomial k) (RatFunc k) w * b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb0 : b = 0
  · rw [hb0, zero_pow two_ne_zero, mul_zero, add_zero] at hab
    exact ⟨sq_eq_zero_iff.mp hab, hb0⟩
  · exfalso
    obtain ⟨p, q, hq_mem, hpq⟩ := IsFractionRing.div_surjective (A := Polynomial k) (a / b)
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq_mem
    have hpoly : p * p = -(Polynomial.X * w) * (q * q) := by
      apply IsFractionRing.injective (Polynomial k) (RatFunc k)
      have hqF : algebraMap (Polynomial k) (RatFunc k) q ≠ 0 :=
        fun h0 => hq0 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
      have hab' : (a / b) ^ 2 = -(ratX k * algebraMap (Polynomial k) (RatFunc k) w) := by
        rw [div_pow, eq_neg_iff_add_eq_zero]
        have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
        calc a ^ 2 / b ^ 2 + ratX k * algebraMap (Polynomial k) (RatFunc k) w
            = (a ^ 2 + ratX k * algebraMap (Polynomial k) (RatFunc k) w * b ^ 2) / b ^ 2 := by
              rw [add_div, mul_div_cancel_right₀ _ hb2]
          _ = 0 := by rw [hab, zero_div]
      rw [map_mul, map_mul, map_neg, map_mul, map_mul, ← sq, ← sq]
      change (algebraMap k[X] (RatFunc k) p) ^ 2 =
        -(ratX k * algebraMap k[X] (RatFunc k) w) * (algebraMap k[X] (RatFunc k) q) ^ 2
      rw [← hab', ← hpq, div_pow]
      exact (div_mul_cancel₀ _ (pow_ne_zero 2 hqF)).symm
    have hw0 : w ≠ 0 := fun h0 => hw (by rw [h0]; simp)
    have hXw0 : -(Polynomial.X * w) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Polynomial.X_ne_zero hw0)
    have hp0 : p ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hpoly
      exact mul_ne_zero hXw0 (mul_ne_zero hq0 hq0) hpoly.symm
    have hw_td : w.natTrailingDegree = 0 :=
      Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero
        (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
    have hmult := congrArg Polynomial.natTrailingDegree hpoly
    rw [Polynomial.natTrailingDegree_mul hp0 hp0,
      Polynomial.natTrailingDegree_mul hXw0 (mul_ne_zero hq0 hq0),
      Polynomial.natTrailingDegree_neg,
      Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero hw0,
      Polynomial.natTrailingDegree_X, hw_td,
      Polynomial.natTrailingDegree_mul hq0 hq0] at hmult
    omega

end SimplyBranched.Conductors.DDMM
