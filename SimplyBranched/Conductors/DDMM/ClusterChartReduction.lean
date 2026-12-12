/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterChartRings
public import SimplyBranched.Conductors.DDMM.ClusterDepth

/-!
# Special-Fibre Reduction Homomorphisms on Cluster Chart Rings

Constructs concrete reduction ring homomorphisms from each cluster chart ring (`ringInf`,
`ringSm s`, `ringAn t`) into `RatFunc k_L` (where `k_L = ResidueField 𝒪_L`), proving:
1. `evInf : ringInf →+* RatFunc k_L` with kernel `(ϖ)` and `evInf denomInf ≠ 0`.
2. `evSm s : ringSm s →+* RatFunc k_L` with kernel `(ϖ)` and `evSm s denomSm ≠ 0`,
   `evSm s (P_s * denomSm) ≠ 0`.
3. `evAnU t, evAnV t : ringAn t →+* RatFunc k_L` with:
   - `ker (evAnU t) = (ϖ, v_t)`, `ker (evAnV t) = (ϖ, u_t)`,
   - `ker (evAnU t) ∩ ker (evAnV t) = (ϖ)`,
   - `evAnU t (denomAn t)` and `evAnV t (denomAn t)` evaluate to nonzero constants at `0`!
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Polynomial Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section PolySubalgebraReduction

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}
  [IsDiscreteValuationRing (normRingOfIntegers L)]

abbrev resFieldL (L : IntermediateField K (NormedAlgCl K)) : Type u :=
  IsLocalRing.ResidueField (normRingOfIntegers L)

/-- Every element of `normRingOfIntegers L` in `maximalIdeal` is a multiple of a uniformizer `ϖ`. -/
lemma mem_maxIdeal_iff_varpi_dvd (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (a : normRingOfIntegers L) :
    a ∈ IsLocalRing.maximalIdeal (normRingOfIntegers L) ↔ ϖ ∣ a := by
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]

lemma residue_eq_zero_iff_varpi_dvd (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (a : normRingOfIntegers L) :
    IsLocalRing.residue (normRingOfIntegers L) a = 0 ↔ ϖ ∣ a := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maxIdeal_iff_varpi_dvd ϖ hϖ]

lemma poly_map_residue_eq_zero_iff (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (p : Polynomial (normRingOfIntegers L)) :
    p.map (IsLocalRing.residue (normRingOfIntegers L)) = 0 ↔ Polynomial.C ϖ ∣ p := by
  constructor
  · intro hp
    have hcoeff : ∀ n, ϖ ∣ p.coeff n := fun n => by
      have h1 : (p.map (IsLocalRing.residue (normRingOfIntegers L))).coeff n = 0 := by rw [hp]; rfl
      rw [Polynomial.coeff_map] at h1
      exact (residue_eq_zero_iff_varpi_dvd ϖ hϖ _).mp h1
    choose q hq using hcoeff
    let r : Polynomial (normRingOfIntegers L) :=
      ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (q i)
    refine ⟨r, Polynomial.ext fun n => ?_⟩
    rw [Polynomial.coeff_C_mul]
    dsimp only [r]
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n ≤ p.natDegree
    · rw [Finset.sum_eq_single n]
      · rw [Polynomial.coeff_monomial_same]; exact hq n
      · intro i _ hin; exact Polynomial.coeff_monomial_of_ne _ hin.symm
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      rw [Finset.sum_eq_zero (fun i hi => Polynomial.coeff_monomial_of_ne _ (by
        have := Finset.mem_range.mp hi; omega)), mul_zero]
  · rintro ⟨q, rfl⟩
    rw [Polynomial.map_mul, Polynomial.map_C,
      (residue_eq_zero_iff_varpi_dvd ϖ hϖ ϖ).mpr dvd_rfl, Polynomial.C_0, zero_mul]

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
/-- Any affine-linear coordinate `t = (x - a) / b` (`b ≠ 0`) or `b / (x - a)` is transcendental over `L`. -/
lemma aeval_affine_inj (a b : L) (hb : b ≠ 0) :
    Function.Injective (Polynomial.aeval (R := L) ((ratX L - ratC a) / ratC b)) := by
  let e : Polynomial L ≃ₐ[L] Polynomial L :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.C b⁻¹ * (Polynomial.X - Polynomial.C a)))
      (Polynomial.aeval (Polynomial.C b * Polynomial.X + Polynomial.C a))
      (by
        apply Polynomial.algHom_ext
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
          map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
        change Polynomial.C b * (Polynomial.C b⁻¹ * (Polynomial.X - Polynomial.C a)) + Polynomial.C a =
          Polynomial.X
        rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hb, Polynomial.C_1, one_mul, sub_add_cancel])
      (by
        apply Polynomial.algHom_ext
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
          map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
        change Polynomial.C b⁻¹ * (Polynomial.C b * Polynomial.X + Polynomial.C a - Polynomial.C a) =
          Polynomial.X
        rw [add_sub_cancel_right, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb, Polynomial.C_1, one_mul])
  intro p q hpq
  have haev : ∀ r : Polynomial L,
      Polynomial.aeval ((ratX L - ratC a) / ratC b) r =
        algebraMap (Polynomial L) (RatFunc L) (e r) := by
    intro r; induction r using Polynomial.induction_on' with
    | add r₁ r₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, e,
        AlgEquiv.ofAlgHom_apply]
      change ratC c * ((ratX L - ratC a) / ratC b) ^ n =
        ratC c * (ratC b⁻¹ * (ratX L - ratC a)) ^ n
      rw [map_inv₀, div_eq_inv_mul]
  rw [haev p, haev q] at hpq
  exact e.injective (IsFractionRing.injective (Polynomial L) (RatFunc L) hpq)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma aeval_inv_affine_inj (a b : L) (hb : b ≠ 0) :
    Function.Injective (Polynomial.aeval (R := L) (ratC b / (ratX L - ratC a))) := by
  let t : RatFunc L := (ratX L - ratC a) / ratC b
  have ht_ne : t ≠ 0 := div_ne_zero (ratX_sub_ratC_ne_zero a) ((_root_.map_ne_zero _).mpr hb)
  have hinv_eq : ratC b / (ratX L - ratC a) = t⁻¹ := by dsimp only [t]; rw [inv_div]
  intro p q hpq
  rw [hinv_eq] at hpq
  have hsub : Polynomial.aeval t⁻¹ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  let _ : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht_ne)
  have hrev0 : Polynomial.aeval t (p - q).reverse = 0 := by
    rw [Polynomial.aeval_def] at hsub ⊢
    have h1 := (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap L (RatFunc L)) t⁻¹ (p - q)).mpr hsub
    rwa [invOf_eq_inv, inv_inv] at h1
  have hrev_eq0 : (p - q).reverse = 0 := aeval_affine_inj a b hb (hrev0.trans (map_zero _).symm)
  exact sub_eq_zero.mp (Polynomial.reverse_eq_zero.mp hrev_eq0)

/-- For any transcendental `t : RatFunc L`, `𝒪_L[X] ≃ₐ[𝒪_L] Algebra.adjoin 𝒪_L {t}`. -/
def polyEquivAdjoin (t : RatFunc L) (hinj : Function.Injective (Polynomial.aeval (R := L) t)) :
    Polynomial (normRingOfIntegers L) ≃ₐ[normRingOfIntegers L]
      Algebra.adjoin (normRingOfIntegers L) ({t} : Set (RatFunc L)) := by
  let φ : Polynomial (normRingOfIntegers L) →ₐ[normRingOfIntegers L]
      Algebra.adjoin (normRingOfIntegers L) ({t} : Set (RatFunc L)) :=
    Polynomial.aeval (⟨t, Algebra.subset_adjoin (Set.mem_singleton _)⟩)
  have hφ_inj : Function.Injective φ := fun p q hpq => by
    have h1 : Polynomial.aeval t (p.map (algebraMap (normRingOfIntegers L) L)) =
        Polynomial.aeval t (q.map (algebraMap (normRingOfIntegers L) L)) := by
      have hval := congrArg (Algebra.adjoin (normRingOfIntegers L) ({t} : Set (RatFunc L))).val hpq
      dsimp only [φ] at hval
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at hval
      have hcomp : (algebraMap L (RatFunc L)).comp (algebraMap (normRingOfIntegers L) L) =
          algebraMap (normRingOfIntegers L) (RatFunc L) := RingHom.ext fun _ => rfl
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map, hcomp]
      exact hval
    exact Polynomial.map_injective _ Subtype.val_injective (hinj h1)
  have hφ_surj : Function.Surjective φ := fun y => by
    suffices hs : ∀ z : RatFunc L, z ∈ Algebra.adjoin (normRingOfIntegers L) ({t} : Set (RatFunc L)) →
        ∃ p : Polynomial (normRingOfIntegers L), (φ p : RatFunc L) = z by
      obtain ⟨p, hp⟩ := hs y.1 y.2; exact ⟨p, Subtype.ext hp⟩
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact ⟨Polynomial.X, by simp [φ]⟩
    · intro c; exact ⟨Polynomial.C c, by simp [φ]⟩
    · rintro _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p + q, by rw [map_add, Subalgebra.coe_add, hp, hq]⟩
    · rintro _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p * q, by rw [map_mul, Subalgebra.coe_mul, hp, hq]⟩
  exact AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- Reduction hom `Algebra.adjoin 𝒪_L {t} →+* k_L[X]` with kernel `Ideal.span {ϖ}`. -/
def adjoinReducePoly (t : RatFunc L) (hinj : Function.Injective (Polynomial.aeval (R := L) t)) :
    Algebra.adjoin (normRingOfIntegers L) ({t} : Set (RatFunc L)) →+* Polynomial (resFieldL L) :=
  (Polynomial.mapRingHom (IsLocalRing.residue (normRingOfIntegers L))).comp
    (polyEquivAdjoin t hinj).symm.toRingHom

lemma adjoinReducePoly_eq_zero_iff (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (t : RatFunc L) (hinj : Function.Injective (Polynomial.aeval (R := L) t))
    (z : Algebra.adjoin (normRingOfIntegers L) ({t} : Set (RatFunc L))) :
    adjoinReducePoly t hinj z = 0 ↔
      algebraMap (normRingOfIntegers L) _ ϖ ∣ z := by
  change ((polyEquivAdjoin t hinj).symm z).map (IsLocalRing.residue (normRingOfIntegers L)) = 0 ↔ _
  rw [poly_map_residue_eq_zero_iff ϖ hϖ]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(polyEquivAdjoin t hinj) q, ?_⟩
    have h1 := congrArg (polyEquivAdjoin t hinj) hq
    have hC : (polyEquivAdjoin t hinj) (Polynomial.C ϖ) = algebraMap (normRingOfIntegers L) _ ϖ :=
      (polyEquivAdjoin t hinj).commutes ϖ
    rw [AlgEquiv.apply_symm_apply, map_mul, hC] at h1
    exact h1
  · rintro ⟨q, rfl⟩
    refine ⟨(polyEquivAdjoin t hinj).symm q, ?_⟩
    rw [map_mul]; congr 1
    apply (polyEquivAdjoin t hinj).injective
    rw [AlgEquiv.apply_symm_apply]
    exact ((polyEquivAdjoin t hinj).commutes ϖ).symm

/-- Lifting a reduction hom `φ : A₀ →+* k[X]` with kernel `(ϖ)` to a principal localization `A = A₀[d⁻¹]`
when `φ d ≠ 0`, yielding `A →+* RatFunc k` with kernel `(ϖ)`. -/
def locReduceRatFunc {R k F : Type u} [CommRing R] [Field k] [Field F] [Algebra R F]
    {A₀ A : Subalgebra R F} (hA : A₀ ≤ A) (d : A₀)
    (hloc : let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
      IsLocalization.Away d A)
    (φ : A₀ →+* Polynomial k) (hd : φ d ≠ 0) :
    A →+* RatFunc k :=
  let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
  IsLocalization.Away.lift (R := A₀) (S := A) d (g := (algebraMap (Polynomial k) (RatFunc k)).comp φ)
    (isUnit_iff_ne_zero.mpr (by
      rw [RingHom.comp_apply]
      exact fun h0 => hd (IsFractionRing.injective (Polynomial k) (RatFunc k) (h0.trans (map_zero _).symm))))

lemma locReduceRatFunc_algebraMap {R k F : Type u} [CommRing R] [Field k] [Field F] [Algebra R F]
    {A₀ A : Subalgebra R F} (hA : A₀ ≤ A) (d : A₀)
    (hloc : let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
      IsLocalization.Away d A)
    (φ : A₀ →+* Polynomial k) (hd : φ d ≠ 0) (a : A₀) :
    let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
    locReduceRatFunc hA d hloc φ hd (algebraMap A₀ A a) =
      algebraMap (Polynomial k) (RatFunc k) (φ a) := by
  intro _
  dsimp only [locReduceRatFunc]
  exact IsLocalization.Away.lift_eq d _ a

lemma locReduceRatFunc_eq_zero_iff {R k F : Type u} [CommRing R] [Field k] [Field F] [Algebra R F]
    {A₀ A : Subalgebra R F} (hA : A₀ ≤ A) (d : A₀)
    (hloc : let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
      IsLocalization.Away d A)
    (φ : A₀ →+* Polynomial k) (hd : φ d ≠ 0) (ϖ : R)
    (hker : ∀ z : A₀, φ z = 0 ↔ algebraMap R A₀ ϖ ∣ z) (x : A) :
    locReduceRatFunc hA d hloc φ hd x = 0 ↔ algebraMap R A ϖ ∣ x := by
  let _ : Algebra A₀ A := (Subalgebra.inclusion hA).toAlgebra
  constructor
  · intro hx0
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := A) d x
    have ha_map := congrArg (locReduceRatFunc hA d hloc φ hd) ha
    rw [map_mul, hx0, zero_mul, locReduceRatFunc_algebraMap] at ha_map
    have hφa : φ a = 0 := IsFractionRing.injective (Polynomial k) (RatFunc k) (ha_map.symm.trans (map_zero _).symm)
    obtain ⟨b, hb⟩ := (hker a).mp hφa
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := A) d
    refine ⟨algebraMap A₀ A b * ((u⁻¹ : Aˣ) : A) ^ n, ?_⟩
    have hx_eq : x = algebraMap A₀ A a * ((u⁻¹ : Aˣ) : A) ^ n := by
      have h1 := congrArg (fun z : A => z * ((u⁻¹ : Aˣ) : A) ^ n) ha
      rw [mul_assoc, ← mul_pow, show algebraMap A₀ A d * ((u⁻¹ : Aˣ) : A) = 1 by
        rw [← hu]; exact u.mul_inv, one_pow, mul_one] at h1
      exact h1
    rw [hx_eq, hb, map_mul, mul_assoc]; rfl
  · rintro ⟨y, rfl⟩
    rw [map_mul]
    have hϖ0 : locReduceRatFunc hA d hloc φ hd (algebraMap R A ϖ) = 0 := by
      change locReduceRatFunc hA d hloc φ hd (algebraMap A₀ A (algebraMap R A₀ ϖ)) = 0
      rw [locReduceRatFunc_algebraMap, (hker (algebraMap R A₀ ϖ)).mpr dvd_rfl, map_zero]
    rw [hϖ0, zero_mul]

end PolySubalgebraReduction

/-- Cross-product reduction for `u * v = ϖ^e` over any `R`-algebra `S`:
`p(u) * (v * q(v))` reduces to `a(u) + v * b(v)`. -/
lemma annulus_cross_normalForm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (varpi : R) {u v : S} {e : ℕ}
    (huv : u * v = algebraMap R S (varpi ^ e))
    (p q : Polynomial R) :
    ∃ ab : Polynomial R × Polynomial R,
      Polynomial.aeval u p * (v * Polynomial.aeval v q) =
        Polynomial.aeval u ab.1 + v * Polynomial.aeval v ab.2 := by
  let ι := algebraMap R S
  have huv_pow : ∀ k : ℕ, u ^ k * v ^ k = ι (varpi ^ (e * k)) := fun k => by
    rw [← mul_pow, huv, ← map_pow, ← pow_mul]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih1 ih2 =>
    obtain ⟨⟨a₁, b₁⟩, h1⟩ := ih1
    obtain ⟨⟨a₂, b₂⟩, h2⟩ := ih2
    exact ⟨(a₁ + a₂, b₁ + b₂), by rw [map_add, add_mul, h1, h2, map_add, map_add]; ring⟩
  | monomial n c =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih1 ih2 =>
      obtain ⟨⟨a₁, b₁⟩, h1⟩ := ih1
      obtain ⟨⟨a₂, b₂⟩, h2⟩ := ih2
      exact ⟨(a₁ + a₂, b₁ + b₂), by rw [map_add, mul_add, mul_add, h1, h2, map_add, map_add]; ring⟩
    | monomial m d =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      by_cases hnm : n ≤ m + 1
      · by_cases heq : n = m + 1
        · refine ⟨(Polynomial.C (c * d * varpi ^ (e * n)), 0), ?_⟩
          rw [map_zero, mul_zero, add_zero, Polynomial.aeval_C]
          change ι c * u ^ n * (v * (ι d * v ^ m)) = ι (c * d * varpi ^ (e * n))
          rw [map_mul, map_mul, ← huv_pow n]
          have hvm : v * v ^ m = v ^ n := by rw [heq, pow_succ']
          calc ι c * u ^ n * (v * (ι d * v ^ m))
              = ι c * ι d * (u ^ n * (v * v ^ m)) := by ring
            _ = ι c * ι d * (u ^ n * v ^ n) := by rw [hvm]
        · refine ⟨(0, Polynomial.monomial (m - n) (c * d * varpi ^ (e * n))), ?_⟩
          rw [map_zero, zero_add, Polynomial.aeval_monomial]
          change ι c * u ^ n * (v * (ι d * v ^ m)) = v * (ι (c * d * varpi ^ (e * n)) * v ^ (m - n))
          rw [map_mul, map_mul, ← huv_pow n]
          have hvm : v * v ^ m = v ^ n * (v * v ^ (m - n)) := by
            rw [← pow_succ', ← pow_succ', ← pow_add]; congr 1; omega
          calc ι c * u ^ n * (v * (ι d * v ^ m))
              = ι c * ι d * (u ^ n * (v * v ^ m)) := by ring
            _ = ι c * ι d * (u ^ n * (v ^ n * (v * v ^ (m - n)))) := by rw [hvm]
            _ = v * (ι c * ι d * (u ^ n * v ^ n) * v ^ (m - n)) := by ring
      · refine ⟨(Polynomial.monomial (n - (m + 1)) (c * d * varpi ^ (e * (m + 1))), 0), ?_⟩
        rw [map_zero, mul_zero, add_zero, Polynomial.aeval_monomial]
        change ι c * u ^ n * (v * (ι d * v ^ m)) = ι (c * d * varpi ^ (e * (m + 1))) * u ^ (n - (m + 1))
        rw [map_mul, map_mul, ← huv_pow (m + 1)]
        have hun : u ^ n = u ^ (m + 1) * u ^ (n - (m + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hvm : v * v ^ m = v ^ (m + 1) := (pow_succ' v m).symm
        calc ι c * u ^ n * (v * (ι d * v ^ m))
            = ι c * ι d * (u ^ n * (v * v ^ m)) := by ring
          _ = ι c * ι d * ((u ^ (m + 1) * u ^ (n - (m + 1))) * v ^ (m + 1)) := by rw [hun, hvm]
          _ = ι c * ι d * (u ^ (m + 1) * v ^ (m + 1)) * u ^ (n - (m + 1)) := by ring

lemma annulus_u_mul_id {S : Type*} [CommRing S] {u v w a d₀ b₁ pe : S}
    (hw : w = a + v * (d₀ + v * b₁)) (huv : u * v = pe) :
    u * w = (pe * d₀ + u * a) + v * (pe * b₁) := by
  calc u * w
      = u * (a + v * (d₀ + v * b₁)) := by rw [hw]
    _ = u * a + (u * v) * d₀ + v * ((u * v) * b₁) := by ring
    _ = (pe * d₀ + u * a) + v * (pe * b₁) := by rw [huv]; ring

lemma annulus_v_mul_id {S : Type*} [CommRing S] {u v x y c1 c2 a1 a2 b1 b2 au bu : S}
    (hx : x = c1 + u * a1 + v * b1) (hy : y = c2 + u * a2 + v * b2)
    (huw : u * (a1 * y + (c1 + v * b1) * a2) = au + v * bu) :
    x * y = (c1 * c2 + au) + v * (c1 * b2 + c2 * b1 + v * b1 * b2 + bu) := by
  calc x * y
      = (c1 + v * b1) * y + u * (a1 * y) := by rw [hx]; ring
    _ = (c1 + v * b1) * (c2 + u * a2 + v * b2) + u * (a1 * y) := by rw [← hy]
    _ = c1 * c2 + v * (c1 * b2 + c2 * b1 + v * b1 * b2) + u * (a1 * y + (c1 + v * b1) * a2) := by ring
    _ = c1 * c2 + v * (c1 * b2 + c2 * b1 + v * b1 * b2) + (au + v * bu) := by rw [huw]
    _ = (c1 * c2 + au) + v * (c1 * b2 + c2 * b1 + v * b1 * b2 + bu) := by ring

lemma annulus_poly_v_split {S : Type*} [CommRing S] (X c1 c2 c0 b1 b2 b0 : S) :
    (c1 * c2 + c0) + X * (c1 * b2 + c2 * b1 + X * b1 * b2 + b0) =
    (c1 + X * b1) * (c2 + X * b2) + (c0 + X * b0) := by
  ring

section AnnulusReduction

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-- Pre-localized annulus subalgebra `R_an = 𝒪_L[u_t, v_t] ≤ RatFunc L`. -/
def ringAnPre (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    Subalgebra (normRingOfIntegers L) (RatFunc L) :=
  Algebra.adjoin (normRingOfIntegers L) {uCoord ϖ hϖ f t, vCoord ϖ hϖ f t}

lemma ringAnPre_le_ringAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ringAnPre ϖ hϖ f t ≤ ringAn ϖ hϖ f t :=
  Algebra.adjoin_le fun y hy => by
    rcases hy with rfl | rfl
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

lemma denomAn_mem_ringAnPre (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    denomAn ϖ hϖ f t ∈ ringAnPre ϖ hϖ f t := by
  let s := parentProper f t
  have hst : t.1.1 ⊂ s.1 := (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  have hrt_s : finsetCenter t.1.1 ∈ s.1 := (Finset.ssubset_iff_subset_ne.mp hst).1 (finsetCenter_mem t.1.2.1.2.1)
  refine mul_mem (mul_mem (prod_mem fun r hr => ?_) (prod_mem fun r hr => ?_)) (prod_mem fun r hr => ?_)
  · refine sub_mem (one_mem _) (mul_mem ?_ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    exact (ringAnPre ϖ hϖ f t).algebraMap_mem
      ⟨rootOffset ϖ hϖ f t.1 r, mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f t.1 hr)⟩
  · refine sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) ?_
    have hnorm : ‖(r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s‖ ≤ 1 := by
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
      exact (div_le_one (clusterDiam_pos f s)).mpr
        (norm_sub_le_clusterDiam f s (Finset.mem_sdiff.mp hr).1 hrt_s)
    exact (ringAnPre ϖ hϖ f t).algebraMap_mem ⟨_, mem_normRingOfIntegers_iff.mpr hnorm⟩
  · refine add_mem (one_mem _) (mul_mem ?_ (Algebra.subset_adjoin (Set.mem_insert _ _)))
    have hnorm : ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)‖ ≤ 1 := by
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
      have hlt := clusterDiam_lt_norm_sub_ext f s hrt_s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
      exact (div_le_one (lt_of_lt_of_le (clusterDiam_pos f s) hlt.le)).mpr hlt.le
    exact (ringAnPre ϖ hϖ f t).algebraMap_mem ⟨_, mem_normRingOfIntegers_iff.mpr hnorm⟩

lemma ringAn_isLoc_ringAnPre (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (ringAnPre ϖ hϖ f t) (ringAn ϖ hϖ f t) :=
      (Subalgebra.inclusion (ringAnPre_le_ringAn ϖ hϖ f t)).toAlgebra
    IsLocalization.Away (⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩ : ringAnPre ϖ hϖ f t)
      (ringAn ϖ hϖ f t) := by
  have hne : denomAn ϖ hϖ f t ≠ 0 := by
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    let s := parentProper f t
    have hrt_s : finsetCenter t.1.1 ∈ s.1 :=
      (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
        (finsetCenter_mem t.1.2.1.2.1)
    dsimp only [denomAn]
    refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun r _ => ?_)) (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
    · have h1 : 1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t =
          (ratX L - ratC r) / (ratX L - ratC (finsetCenter t.1.1)) := by
        dsimp only [rootOffset, vCoord]
        have hne1 : ratX L - ratC (finsetCenter t.1.1) ≠ 0 := ratX_sub_ratC_ne_zero _
        have hne2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) ≠ 0 := (_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        rw [map_div₀, map_sub]; field_simp [hne1, hne2]; ring
      rw [h1]; exact div_ne_zero (ratX_sub_ratC_ne_zero r) (ratX_sub_ratC_ne_zero _)
    · have h1 : uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) =
          (ratX L - ratC r) / ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) := by
        dsimp only [uCoord]; rw [map_div₀, map_sub, ← sub_div]; ring
      rw [h1]; exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
    · have hsr : finsetCenter t.1.1 - r ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hrt_s)
      have h1 : 1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t =
          (ratX L - ratC r) / ratC (finsetCenter t.1.1 - r) := by
        dsimp only [uCoord, s]
        have hne1 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ≠ 0 :=
          (_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        have hne2 : ratC (finsetCenter t.1.1) - ratC r ≠ 0 := by
          rw [← map_sub]; exact (_root_.map_ne_zero _).mpr hsr
        rw [map_div₀, map_sub]; field_simp [hne1, hne2]; ring
      rw [h1]; exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((_root_.map_ne_zero _).mpr hsr)
  refine isLocalization_away_of_adjoin_inv (ringAnPre_le_ringAn ϖ hϖ f t)
    ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩ hne
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) ?_
  let S : Set (RatFunc L) := {(denomAn ϖ hϖ f t)⁻¹}
  refine Algebra.adjoin_le fun y hy => ?_
  change y ∈ Algebra.adjoin (ringAnPre ϖ hϖ f t) S
  rcases hy with rfl | rfl | rfl
  · exact (Algebra.adjoin (ringAnPre ϖ hϖ f t) S).algebraMap_mem ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  · exact (Algebra.adjoin (ringAnPre ϖ hϖ f t) S).algebraMap_mem ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  · exact Algebra.subset_adjoin (Set.mem_singleton _)

lemma aeval_mem_ringAnPre (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (q : Polynomial (normRingOfIntegers L)) {g : RatFunc L} (hg : g ∈ ringAnPre ϖ hϖ f t) :
    Polynomial.aeval g q ∈ ringAnPre ϖ hϖ f t := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem ((ringAnPre ϖ hϖ f t).algebraMap_mem c) (pow_mem hg n)

lemma uCoord_mul_vCoord_eq (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    uCoord ϖ hϖ f t * vCoord ϖ hϖ f t =
      algebraMap (normRingOfIntegers L) (RatFunc L)
        (ϖ ^ (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)).toNat) := by
  have hlt : clusterDepth ϖ hϖ f (parentProper f t) < clusterDepth ϖ hϖ f t.1 :=
    clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  have h1 := uCoord_mul_vCoord ϖ hϖ f t
  have h2 : clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t) =
      ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)).toNat : ℤ) := by omega
  rw [h2, zpow_natCast] at h1
  rw [h1, map_pow, map_pow]; rfl

lemma ringAnPre_normalForm_exists (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {x : RatFunc L} (hx : x ∈ ringAnPre ϖ hϖ f t) :
    ∃ ab : Polynomial (normRingOfIntegers L) × Polynomial (normRingOfIntegers L),
      x = Polynomial.aeval (uCoord ϖ hϖ f t) ab.1 +
        vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ab.2 := by
  have huv := uCoord_mul_vCoord_eq ϖ hϖ f t
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with rfl | rfl
    · exact ⟨(Polynomial.X, 0), by simp⟩
    · exact ⟨(0, 1), by simp⟩
  · intro c; exact ⟨(Polynomial.C c, 0), by simp⟩
  · rintro _ _ _ _ ⟨⟨a₁, b₁⟩, h1⟩ ⟨⟨a₂, b₂⟩, h2⟩
    refine ⟨(a₁ + a₂, b₁ + b₂), ?_⟩
    rw [h1, h2, map_add, map_add]; ring
  · rintro _ _ _ _ ⟨⟨a₁, b₁⟩, h1⟩ ⟨⟨a₂, b₂⟩, h2⟩
    let u := uCoord ϖ hϖ f t
    let v := vCoord ϖ hϖ f t
    obtain ⟨⟨c₁, d₁⟩, hc₁⟩ := annulus_cross_normalForm ϖ (u := u) (v := v) huv a₁ b₂
    obtain ⟨⟨c₂, d₂⟩, hc₂⟩ := annulus_cross_normalForm ϖ (u := u) (v := v) huv a₂ b₁
    refine ⟨(a₁ * a₂ + c₁ + c₂, Polynomial.X * b₁ * b₂ + d₁ + d₂), ?_⟩
    rw [h1, h2]
    calc (Polynomial.aeval u a₁ + v * Polynomial.aeval v b₁) * (Polynomial.aeval u a₂ + v * Polynomial.aeval v b₂)
        = Polynomial.aeval u a₁ * Polynomial.aeval u a₂ +
          Polynomial.aeval u a₁ * (v * Polynomial.aeval v b₂) +
          Polynomial.aeval u a₂ * (v * Polynomial.aeval v b₁) +
          v * (v * Polynomial.aeval v b₁ * Polynomial.aeval v b₂) := by ring
      _ = Polynomial.aeval u (a₁ * a₂ + c₁ + c₂) + v * Polynomial.aeval v (Polynomial.X * b₁ * b₂ + d₁ + d₂) := by
          rw [hc₁, hc₂]; simp only [map_add, map_mul, Polynomial.aeval_X]; ring

lemma ringAnPre_normalForm_unique (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {ab ab' : Polynomial (normRingOfIntegers L) × Polynomial (normRingOfIntegers L)}
    (heq : Polynomial.aeval (uCoord ϖ hϖ f t) ab'.1 + vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ab'.2 =
      Polynomial.aeval (uCoord ϖ hϖ f t) ab.1 + vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ab.2) :
    ab' = ab := by
  let s := parentProper f t
  let u := uCoord ϖ hϖ f t
  let v := vCoord ϖ hϖ f t
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hlt_d : clusterDepth ϖ hϖ f s < clusterDepth ϖ hϖ f t.1 :=
    clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  let e : ℕ := (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s).toNat
  have huv : u * v = ratC ((ϖ : L) ^ e) := by
    have h1 := uCoord_mul_vCoord ϖ hϖ f t
    have h2 : clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s = (e : ℤ) := by omega
    rw [h2, zpow_natCast] at h1; exact h1
  let da := ab'.1 - ab.1
  let db := ab'.2 - ab.2
  have hdiff : Polynomial.aeval u da + v * Polynomial.aeval v db = 0 := by
    dsimp only [da, db]; rw [map_sub, map_sub]; linear_combination heq
  let N := db.natDegree + 1
  have hu_ne : u ≠ 0 := div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  have hv_eq : v = ratC ((ϖ : L) ^ e) / u := by rw [← huv, mul_div_cancel_left₀ _ hu_ne]
  let P_u : Polynomial L :=
    Polynomial.X ^ N * da.map (algebraMap (normRingOfIntegers L) L) +
    ∑ j ∈ Finset.range N, Polynomial.monomial (N - 1 - j) ((db.coeff j : L) * (ϖ : L) ^ (e * (j + 1)))
  have hPu0 : Polynomial.aeval u P_u = 0 := by
    have hmul : u ^ N * (Polynomial.aeval u da + v * Polynomial.aeval v db) = 0 := by rw [hdiff, mul_zero]
    have hEq : Polynomial.aeval u P_u = u ^ N * (Polynomial.aeval u da + v * Polynomial.aeval v db) := by
      dsimp only [P_u]
      rw [map_add, map_mul, map_pow, Polynomial.aeval_X, map_sum, mul_add]
      congr 1
      · congr 1
        have hcomp : (algebraMap L (RatFunc L)).comp (algebraMap (normRingOfIntegers L) L) =
            algebraMap (normRingOfIntegers L) (RatFunc L) := RingHom.ext fun _ => rfl
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (hn := Nat.lt_succ_self _),
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < N := Finset.mem_range.mp hj
        rw [Polynomial.aeval_monomial]
        change ratC ((db.coeff j : L) * (ϖ : L) ^ (e * (j + 1))) * u ^ (N - 1 - j) =
          u ^ N * (v * (ratC (db.coeff j : L) * v ^ j))
        rw [hv_eq, div_pow, map_mul]
        have hpow_u : u ^ N = u ^ (N - 1 - j) * u ^ (j + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_u, show (ratC ((ϖ : L) ^ e) / u) * (ratC (db.coeff j : L) * (ratC ((ϖ : L) ^ e) ^ j / u ^ j)) =
          ratC (db.coeff j : L) * (ratC ((ϖ : L) ^ e) ^ (j + 1) / u ^ (j + 1)) by rw [pow_succ', pow_succ']; ring]
        rw [← map_pow, ← pow_mul]
        field_simp [pow_ne_zero (j + 1) hu_ne]
    rw [hEq, hmul]
  have hPu_zero : P_u = 0 :=
    aeval_affine_inj (finsetCenter t.1.1) ((ϖ : L) ^ clusterDepth ϖ hϖ f s) (zpow_ne_zero _ hϖ_ne)
      (hPu0.trans (map_zero _).symm)
  have hda0 : da = 0 := Polynomial.ext fun i => by
    have hci : P_u.coeff (i + N) = 0 := by rw [hPu_zero, Polynomial.coeff_zero]
    dsimp only [P_u] at hci
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul, Polynomial.coeff_map,
      Polynomial.finsetSum_coeff, Finset.sum_eq_zero (fun j hj => Polynomial.coeff_monomial_of_ne _ (by
        have := Finset.mem_range.mp hj; omega)), add_zero] at hci
    rw [Polynomial.coeff_zero]
    exact Subtype.ext hci
  have hdb0 : db = 0 := Polynomial.ext fun j => by
    rw [Polynomial.coeff_zero]
    by_cases hj : j < N
    · have hcj : P_u.coeff (N - 1 - j) = 0 := by rw [hPu_zero, Polynomial.coeff_zero]
      dsimp only [P_u] at hcj
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), zero_add,
        Polynomial.finsetSum_coeff, Finset.sum_eq_single j] at hcj
      · rw [Polynomial.coeff_monomial_same] at hcj
        exact Subtype.ext ((mul_eq_zero.mp hcj).resolve_right (pow_ne_zero _ hϖ_ne))
      · intro k hk hkj; exact Polynomial.coeff_monomial_of_ne _ (by
          have := Finset.mem_range.mp hk; omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact Prod.ext (sub_eq_zero.mp hda0) (sub_eq_zero.mp hdb0)

/-- Unique normal form on `ringAnPre ϖ hϖ f t`: every `z ∈ ringAnPre` is UNIQUELY
`aeval u_t a + v_t * aeval v_t b` for `a, b : Polynomial 𝒪_L`. -/
lemma ringAnPre_normalForm (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (z : ringAnPre ϖ hϖ f t) :
    ∃! ab : Polynomial (normRingOfIntegers L) × Polynomial (normRingOfIntegers L),
      (z : RatFunc L) = Polynomial.aeval (uCoord ϖ hϖ f t) ab.1 +
        vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ab.2 := by
  obtain ⟨ab, hab⟩ := ringAnPre_normalForm_exists ϖ hϖ f t z.2
  exact ⟨ab, hab, fun _ hab' => ringAnPre_normalForm_unique ϖ hϖ f t (hab'.symm.trans hab)⟩

/-- Chosen normal-form pair `(a, b) : 𝒪_L[X] × 𝒪_L[X]` for `z ∈ ringAnPre ϖ hϖ f t`. -/
def ringAnPreNF (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (z : ringAnPre ϖ hϖ f t) : Polynomial (normRingOfIntegers L) × Polynomial (normRingOfIntegers L) :=
  (ringAnPre_normalForm_exists ϖ hϖ f t z.2).choose

lemma ringAnPreNF_spec (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (z : ringAnPre ϖ hϖ f t) :
    (z : RatFunc L) = Polynomial.aeval (uCoord ϖ hϖ f t) (ringAnPreNF ϖ hϖ f t z).1 +
      vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) (ringAnPreNF ϖ hϖ f t z).2 :=
  (ringAnPre_normalForm_exists ϖ hϖ f t z.2).choose_spec

lemma ringAnPreNF_eq_of (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {z : ringAnPre ϖ hϖ f t} {a b : Polynomial (normRingOfIntegers L)}
    (hz : (z : RatFunc L) = Polynomial.aeval (uCoord ϖ hϖ f t) a +
      vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) b) :
    ringAnPreNF ϖ hϖ f t z = (a, b) :=
  ringAnPre_normalForm_unique ϖ hϖ f t ((ringAnPreNF_spec ϖ hϖ f t z).symm.trans hz)

lemma evAnPreU_map_mul (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (x y : ringAnPre ϖ hϖ f t) :
    (ringAnPreNF ϖ hϖ f t (x * y)).1.map (IsLocalRing.residue (normRingOfIntegers L)) =
      (ringAnPreNF ϖ hϖ f t x).1.map (IsLocalRing.residue (normRingOfIntegers L)) *
      (ringAnPreNF ϖ hϖ f t y).1.map (IsLocalRing.residue (normRingOfIntegers L)) := by
  let u := uCoord ϖ hϖ f t
  let v := vCoord ϖ hϖ f t
  let e : ℕ := (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)).toNat
  have hlt_d : clusterDepth ϖ hϖ f (parentProper f t) < clusterDepth ϖ hϖ f t.1 :=
    clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  have he_pos : 1 ≤ e := by omega
  have huv : u * v = algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ e) :=
    uCoord_mul_vCoord_eq ϖ hϖ f t
  let vEl : ringAnPre ϖ hϖ f t := ⟨v, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hv_mul : ∀ w : ringAnPre ϖ hϖ f t,
      (ringAnPreNF ϖ hϖ f t (vEl * w)).1.map (IsLocalRing.residue (normRingOfIntegers L)) = 0 := by
    intro w
    let abw := ringAnPreNF ϖ hϖ f t w
    let c₀ := abw.1.coeff 0
    let a₁ := abw.1.divX
    have ha_split : abw.1 = Polynomial.C c₀ + Polynomial.X * a₁ :=
      (Polynomial.X_mul_divX_add abw.1).symm.trans (add_comm _ _)
    have hvw : ((vEl * w : ringAnPre ϖ hϖ f t) : RatFunc L) =
        Polynomial.aeval u (Polynomial.C (ϖ ^ e) * a₁) +
        v * Polynomial.aeval v (Polynomial.C c₀ + Polynomial.X * abw.2) := by
      change v * (w : RatFunc L) = _
      have hw := ringAnPreNF_spec ϖ hϖ f t w
      change (w : RatFunc L) = Polynomial.aeval u abw.1 + v * Polynomial.aeval v abw.2 at hw
      rw [hw, ha_split]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      have h1 : v * (u * Polynomial.aeval u a₁) =
          algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ e) * Polynomial.aeval u a₁ := by
        rw [← mul_assoc, mul_comm v u, huv]
      rw [mul_add, mul_add, h1]; ring
    rw [ringAnPreNF_eq_of ϖ hϖ f t hvw, Polynomial.map_mul, Polynomial.map_C, map_pow,
      (residue_eq_zero_iff_varpi_dvd ϖ hϖ ϖ).mpr dvd_rfl, zero_pow (by omega), Polynomial.C_0, zero_mul]
  let ab1 := ringAnPreNF ϖ hϖ f t x
  let ab2 := ringAnPreNF ϖ hϖ f t y
  let w_mem : RatFunc L := Polynomial.aeval u ab1.1 * Polynomial.aeval v ab2.2 +
    Polynomial.aeval u ab2.1 * Polynomial.aeval v ab1.2 +
    v * Polynomial.aeval v ab1.2 * Polynomial.aeval v ab2.2
  have hu_mem : u ∈ ringAnPre ϖ hϖ f t := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hv_mem : v ∈ ringAnPre ϖ hϖ f t := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hw_mem : w_mem ∈ ringAnPre ϖ hϖ f t :=
    add_mem (add_mem (mul_mem (aeval_mem_ringAnPre ϖ hϖ f t _ hu_mem) (aeval_mem_ringAnPre ϖ hϖ f t _ hv_mem))
      (mul_mem (aeval_mem_ringAnPre ϖ hϖ f t _ hu_mem) (aeval_mem_ringAnPre ϖ hϖ f t _ hv_mem)))
      (mul_mem (mul_mem hv_mem (aeval_mem_ringAnPre ϖ hϖ f t _ hv_mem)) (aeval_mem_ringAnPre ϖ hϖ f t _ hv_mem))
  let vw : ringAnPre ϖ hϖ f t := vEl * ⟨w_mem, hw_mem⟩
  let abvw := ringAnPreNF ϖ hϖ f t vw
  have hxy_nf : ((x * y : ringAnPre ϖ hϖ f t) : RatFunc L) =
      Polynomial.aeval u (ab1.1 * ab2.1 + abvw.1) + v * Polynomial.aeval v abvw.2 := by
    have hvw_eq : (vw : RatFunc L) = v * w_mem := rfl
    have hvw_sp := ringAnPreNF_spec ϖ hϖ f t vw
    change (vw : RatFunc L) = Polynomial.aeval u abvw.1 + v * Polynomial.aeval v abvw.2 at hvw_sp
    have hx_sp := ringAnPreNF_spec ϖ hϖ f t x
    have hy_sp := ringAnPreNF_spec ϖ hϖ f t y
    change (x : RatFunc L) = Polynomial.aeval u ab1.1 + v * Polynomial.aeval v ab1.2 at hx_sp
    change (y : RatFunc L) = Polynomial.aeval u ab2.1 + v * Polynomial.aeval v ab2.2 at hy_sp
    rw [map_add, add_assoc, ← hvw_sp, hvw_eq]
    change (x : RatFunc L) * (y : RatFunc L) = _
    rw [hx_sp, hy_sp, map_mul]; dsimp only [w_mem]; ring
  have h0 : abvw.1.map (IsLocalRing.residue (normRingOfIntegers L)) = 0 := hv_mul ⟨w_mem, hw_mem⟩
  rw [ringAnPreNF_eq_of ϖ hϖ f t hxy_nf, Polynomial.map_add, Polynomial.map_mul, h0, add_zero]

/-- Reduction hom `evAnPreU : ringAnPre ϖ hϖ f t →+* k_L[X]` sending `u_t ↦ X`, `v_t ↦ 0`, `ϖ ↦ 0`. -/
def evAnPreU (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ringAnPre ϖ hϖ f t →+* Polynomial (resFieldL L) where
  toFun z := (ringAnPreNF ϖ hϖ f t z).1.map (IsLocalRing.residue (normRingOfIntegers L))
  map_one' := by rw [ringAnPreNF_eq_of ϖ hϖ f t (a := 1) (b := 0) (by simp)]; simp
  map_zero' := by rw [ringAnPreNF_eq_of ϖ hϖ f t (a := 0) (b := 0) (by simp)]; simp
  map_add' x y := by
    have hadd : ((x + y : ringAnPre ϖ hϖ f t) : RatFunc L) =
        Polynomial.aeval (uCoord ϖ hϖ f t) ((ringAnPreNF ϖ hϖ f t x).1 + (ringAnPreNF ϖ hϖ f t y).1) +
        vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ((ringAnPreNF ϖ hϖ f t x).2 + (ringAnPreNF ϖ hϖ f t y).2) := by
      change (x : RatFunc L) + (y : RatFunc L) = _
      rw [ringAnPreNF_spec ϖ hϖ f t x, ringAnPreNF_spec ϖ hϖ f t y, map_add, map_add]; ring
    rw [ringAnPreNF_eq_of ϖ hϖ f t hadd, Polynomial.map_add]
  map_mul' x y := evAnPreU_map_mul ϖ hϖ f t x y

lemma evAnPreV_u_mul (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (w : ringAnPre ϖ hϖ f t) :
    (Polynomial.C ((ringAnPreNF ϖ hϖ f t
        ((⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringAnPre ϖ hϖ f t) * w)).1.coeff 0) +
      Polynomial.X * (ringAnPreNF ϖ hϖ f t
        ((⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringAnPre ϖ hϖ f t) * w)).2).map
      (IsLocalRing.residue (normRingOfIntegers L)) = 0 := by
  let u := uCoord ϖ hϖ f t; let v := vCoord ϖ hϖ f t
  let e : ℕ := (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)).toNat
  have hlt_d : clusterDepth ϖ hϖ f (parentProper f t) < clusterDepth ϖ hϖ f t.1 :=
    clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  have he_pos : 1 ≤ e := by omega
  have huv : u * v = algebraMap (normRingOfIntegers L) (RatFunc L) (ϖ ^ e) := uCoord_mul_vCoord_eq ϖ hϖ f t
  let abw := ringAnPreNF ϖ hϖ f t w; let d₀ := abw.2.coeff 0; let b₁ := abw.2.divX
  have hb_split : abw.2 = Polynomial.C d₀ + Polynomial.X * b₁ :=
    (Polynomial.X_mul_divX_add abw.2).symm.trans (add_comm _ _)
  have hw_eq : (w : RatFunc L) = Polynomial.aeval u abw.1 +
      v * (algebraMap (normRingOfIntegers L) (RatFunc L) d₀ + v * Polynomial.aeval v b₁) := by
    have hw := ringAnPreNF_spec ϖ hϖ f t w
    change (w : RatFunc L) = Polynomial.aeval u abw.1 + v * Polynomial.aeval v abw.2 at hw
    rw [hw, hb_split]; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  let uEl : ringAnPre ϖ hϖ f t := ⟨u, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have huw : ((uEl * w : ringAnPre ϖ hϖ f t) : RatFunc L) =
      Polynomial.aeval u (Polynomial.C (ϖ ^ e * d₀) + Polynomial.X * abw.1) +
      v * Polynomial.aeval v (Polynomial.C (ϖ ^ e) * b₁) := by
    change u * (w : RatFunc L) = _
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    exact annulus_u_mul_id hw_eq huv
  change (Polynomial.C ((ringAnPreNF ϖ hϖ f t (uEl * w)).1.coeff 0) +
    Polynomial.X * (ringAnPreNF ϖ hϖ f t (uEl * w)).2).map (IsLocalRing.residue (normRingOfIntegers L)) = 0
  rw [ringAnPreNF_eq_of ϖ hϖ f t huw, Polynomial.coeff_add, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_mul_zero, add_zero, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, map_mul, map_pow,
    (residue_eq_zero_iff_varpi_dvd ϖ hϖ ϖ).mpr dvd_rfl, zero_pow (by omega),
    zero_mul, Polynomial.C_0, zero_mul, mul_zero, add_zero]

lemma evAnPreV_map_mul (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (x y : ringAnPre ϖ hϖ f t) :
    (Polynomial.C ((ringAnPreNF ϖ hϖ f t (x * y)).1.coeff 0) +
        Polynomial.X * (ringAnPreNF ϖ hϖ f t (x * y)).2).map (IsLocalRing.residue (normRingOfIntegers L)) =
      (Polynomial.C ((ringAnPreNF ϖ hϖ f t x).1.coeff 0) +
        Polynomial.X * (ringAnPreNF ϖ hϖ f t x).2).map (IsLocalRing.residue (normRingOfIntegers L)) *
      (Polynomial.C ((ringAnPreNF ϖ hϖ f t y).1.coeff 0) +
        Polynomial.X * (ringAnPreNF ϖ hϖ f t y).2).map (IsLocalRing.residue (normRingOfIntegers L)) := by
  let u := uCoord ϖ hϖ f t; let v := vCoord ϖ hϖ f t
  let ab1 := ringAnPreNF ϖ hϖ f t x; let ab2 := ringAnPreNF ϖ hϖ f t y
  let c1 := ab1.1.coeff 0; let a1 := ab1.1.divX; let c2 := ab2.1.coeff 0; let a2 := ab2.1.divX
  have ha1 : ab1.1 = Polynomial.C c1 + Polynomial.X * a1 := (Polynomial.X_mul_divX_add ab1.1).symm.trans (add_comm _ _)
  have ha2 : ab2.1 = Polynomial.C c2 + Polynomial.X * a2 := (Polynomial.X_mul_divX_add ab2.1).symm.trans (add_comm _ _)
  have hu_mem : u ∈ ringAnPre ϖ hϖ f t := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hv_mem : v ∈ ringAnPre ϖ hϖ f t := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let w_mem : RatFunc L := Polynomial.aeval u a1 * (y : RatFunc L) +
    (algebraMap (normRingOfIntegers L) (RatFunc L) c1 + v * Polynomial.aeval v ab1.2) * Polynomial.aeval u a2
  have hw_mem : w_mem ∈ ringAnPre ϖ hϖ f t :=
    add_mem (mul_mem (aeval_mem_ringAnPre ϖ hϖ f t _ hu_mem) y.2)
      (mul_mem (add_mem ((ringAnPre ϖ hϖ f t).algebraMap_mem c1)
        (mul_mem hv_mem (aeval_mem_ringAnPre ϖ hϖ f t _ hv_mem))) (aeval_mem_ringAnPre ϖ hϖ f t _ hu_mem))
  let uw : ringAnPre ϖ hϖ f t := ⟨u, hu_mem⟩ * ⟨w_mem, hw_mem⟩
  let abuw := ringAnPreNF ϖ hϖ f t uw
  have hxy_nf : ((x * y : ringAnPre ϖ hϖ f t) : RatFunc L) =
      Polynomial.aeval u (Polynomial.C (c1 * c2) + abuw.1) +
      v * Polynomial.aeval v (Polynomial.C c1 * ab2.2 + Polynomial.C c2 * ab1.2 + Polynomial.X * ab1.2 * ab2.2 + abuw.2) := by
    have huw_sp : u * w_mem = Polynomial.aeval u abuw.1 + v * Polynomial.aeval v abuw.2 := ringAnPreNF_spec ϖ hϖ f t uw
    dsimp only [w_mem] at huw_sp
    have h1 : (x : RatFunc L) = algebraMap (normRingOfIntegers L) (RatFunc L) c1 +
        u * Polynomial.aeval u a1 + v * Polynomial.aeval v ab1.2 := by
      have hx := ringAnPreNF_spec ϖ hϖ f t x
      change (x : RatFunc L) = Polynomial.aeval u ab1.1 + v * Polynomial.aeval v ab1.2 at hx
      rw [hx, ha1]; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have h2 : (y : RatFunc L) = algebraMap (normRingOfIntegers L) (RatFunc L) c2 +
        u * Polynomial.aeval u a2 + v * Polynomial.aeval v ab2.2 := by
      have hy := ringAnPreNF_spec ϖ hϖ f t y
      change (y : RatFunc L) = Polynomial.aeval u ab2.1 + v * Polynomial.aeval v ab2.2 at hy
      rw [hy, ha2]; simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change (x : RatFunc L) * (y : RatFunc L) = _
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    exact annulus_v_mul_id h1 h2 huw_sp
  rw [ringAnPreNF_eq_of ϖ hϖ f t hxy_nf, Polynomial.coeff_add, Polynomial.coeff_C_zero]
  dsimp only
  have h0 := evAnPreV_u_mul ϖ hϖ f t ⟨w_mem, hw_mem⟩
  change (Polynomial.C (abuw.1.coeff 0) + Polynomial.X * abuw.2).map (IsLocalRing.residue (normRingOfIntegers L)) = 0 at h0
  have hsplit : (Polynomial.C (c1 * c2 + abuw.1.coeff 0) +
      Polynomial.X * (Polynomial.C c1 * ab2.2 + Polynomial.C c2 * ab1.2 + Polynomial.X * ab1.2 * ab2.2 + abuw.2)).map
      (IsLocalRing.residue (normRingOfIntegers L)) =
      ((Polynomial.C c1 + Polynomial.X * ab1.2).map (IsLocalRing.residue (normRingOfIntegers L))) *
      ((Polynomial.C c2 + Polynomial.X * ab2.2).map (IsLocalRing.residue (normRingOfIntegers L))) +
      (Polynomial.C (abuw.1.coeff 0) + Polynomial.X * abuw.2).map (IsLocalRing.residue (normRingOfIntegers L)) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_add, map_mul]
    exact annulus_poly_v_split _ _ _ _ _ _ _
  rw [hsplit, h0, add_zero]

/-- Reduction hom `evAnPreV : ringAnPre ϖ hϖ f t →+* k_L[X]` sending `u_t ↦ 0`, `v_t ↦ X`, `ϖ ↦ 0`. -/
def evAnPreV (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ringAnPre ϖ hϖ f t →+* Polynomial (resFieldL L) where
  toFun z :=
    let ab := ringAnPreNF ϖ hϖ f t z
    (Polynomial.C (ab.1.coeff 0) + Polynomial.X * ab.2).map (IsLocalRing.residue (normRingOfIntegers L))
  map_one' := by rw [ringAnPreNF_eq_of ϖ hϖ f t (a := 1) (b := 0) (by simp)]; simp
  map_zero' := by rw [ringAnPreNF_eq_of ϖ hϖ f t (a := 0) (b := 0) (by simp)]; simp
  map_add' x y := by
    have hadd : ((x + y : ringAnPre ϖ hϖ f t) : RatFunc L) =
        Polynomial.aeval (uCoord ϖ hϖ f t) ((ringAnPreNF ϖ hϖ f t x).1 + (ringAnPreNF ϖ hϖ f t y).1) +
        vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ((ringAnPreNF ϖ hϖ f t x).2 + (ringAnPreNF ϖ hϖ f t y).2) := by
      change (x : RatFunc L) + (y : RatFunc L) = _
      rw [ringAnPreNF_spec ϖ hϖ f t x, ringAnPreNF_spec ϖ hϖ f t y, map_add, map_add]; ring
    dsimp only; rw [ringAnPreNF_eq_of ϖ hϖ f t hadd]
    simp only [Polynomial.coeff_add, map_add, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]; ring
  map_mul' x y := evAnPreV_map_mul ϖ hϖ f t x y

lemma evAnPreU_eq_zero_iff (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (z : ringAnPre ϖ hϖ f t) :
    evAnPreU ϖ hϖ f t z = 0 ↔
      ∃ p q : ringAnPre ϖ hϖ f t,
        z = algebraMap (normRingOfIntegers L) _ ϖ * p +
          ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ * q := by
  let ab := ringAnPreNF ϖ hϖ f t z
  constructor
  · intro hz0
    obtain ⟨a₁, ha₁⟩ := (poly_map_residue_eq_zero_iff ϖ hϖ ab.1).mp hz0
    refine ⟨⟨Polynomial.aeval (uCoord ϖ hϖ f t) a₁,
        aeval_mem_ringAnPre ϖ hϖ f t _ (Algebra.subset_adjoin (Set.mem_insert _ _))⟩,
      ⟨Polynomial.aeval (vCoord ϖ hϖ f t) ab.2,
        aeval_mem_ringAnPre ϖ hϖ f t _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩, ?_⟩
    apply Subtype.ext
    change (z : RatFunc L) = algebraMap (normRingOfIntegers L) (RatFunc L) ϖ * Polynomial.aeval (uCoord ϖ hϖ f t) a₁ +
      vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ab.2
    have hspec : (z : RatFunc L) = Polynomial.aeval (uCoord ϖ hϖ f t) ab.1 +
        vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ab.2 := ringAnPreNF_spec ϖ hϖ f t z
    rw [hspec, ha₁, map_mul, Polynomial.aeval_C]
  · rintro ⟨p, q, rfl⟩
    let ev := evAnPreU ϖ hϖ f t
    change ev (algebraMap (normRingOfIntegers L) _ ϖ * p +
      ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ * q) = 0
    rw [ev.map_add, ev.map_mul, ev.map_mul]
    have hϖ0 : ev (algebraMap (normRingOfIntegers L) _ ϖ) = 0 := by
      dsimp only [ev, evAnPreU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [ringAnPreNF_eq_of ϖ hϖ f t (a := Polynomial.C ϖ) (b := 0) (by simp),
        Polynomial.map_C, (residue_eq_zero_iff_varpi_dvd ϖ hϖ ϖ).mpr dvd_rfl, Polynomial.C_0]
    have hv0 : ev ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ = 0 := by
      dsimp only [ev, evAnPreU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [ringAnPreNF_eq_of ϖ hϖ f t (a := 0) (b := 1) (by simp), Polynomial.map_zero]
    rw [hϖ0, hv0, zero_mul, zero_mul, add_zero]

lemma evAnPreV_eq_zero_iff (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (z : ringAnPre ϖ hϖ f t) :
    evAnPreV ϖ hϖ f t z = 0 ↔
      ∃ p q : ringAnPre ϖ hϖ f t,
        z = algebraMap (normRingOfIntegers L) _ ϖ * p +
          ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ * q := by
  let ab := ringAnPreNF ϖ hϖ f t z
  constructor
  · intro hz0
    obtain ⟨r, hr⟩ := (poly_map_residue_eq_zero_iff ϖ hϖ (Polynomial.C (ab.1.coeff 0) + Polynomial.X * ab.2)).mp hz0
    have hc0 : ϖ ∣ ab.1.coeff 0 := ⟨r.coeff 0, by
      have h0 := congrArg (fun p : Polynomial (normRingOfIntegers L) => p.coeff 0) hr
      simpa using h0⟩
    obtain ⟨c₀', hc₀'⟩ := hc0
    have hb_dvd : Polynomial.C ϖ ∣ ab.2 := ⟨r.divX, Polynomial.ext fun n => by
      have h1 := congrArg (fun p : Polynomial (normRingOfIntegers L) => p.coeff (n + 1)) hr
      simpa [Polynomial.coeff_divX] using h1⟩
    obtain ⟨b', hb'⟩ := hb_dvd
    have ha_eval : Polynomial.aeval (uCoord ϖ hϖ f t) ab.1 =
        algebraMap (normRingOfIntegers L) (RatFunc L) ϖ * algebraMap (normRingOfIntegers L) (RatFunc L) c₀' +
        uCoord ϖ hϖ f t * Polynomial.aeval (uCoord ϖ hϖ f t) ab.1.divX := by
      have hsplit : ab.1 = Polynomial.C (ab.1.coeff 0) + Polynomial.X * ab.1.divX :=
        (Polynomial.X_mul_divX_add ab.1).symm.trans (add_comm _ _)
      have heq := congrArg (Polynomial.aeval (uCoord ϖ hϖ f t)) hsplit
      rw [hc₀'] at heq
      simpa only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using heq
    refine ⟨⟨algebraMap _ (RatFunc L) c₀' + vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) b',
        add_mem ((ringAnPre ϖ hϖ f t).algebraMap_mem c₀')
          (mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (aeval_mem_ringAnPre ϖ hϖ f t _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))⟩,
      ⟨Polynomial.aeval (uCoord ϖ hϖ f t) ab.1.divX,
        aeval_mem_ringAnPre ϖ hϖ f t _ (Algebra.subset_adjoin (Set.mem_insert _ _))⟩, ?_⟩
    apply Subtype.ext
    change (z : RatFunc L) = algebraMap (normRingOfIntegers L) (RatFunc L) ϖ *
        (algebraMap (normRingOfIntegers L) (RatFunc L) c₀' +
          vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) b') +
      uCoord ϖ hϖ f t * Polynomial.aeval (uCoord ϖ hϖ f t) ab.1.divX
    have hspec : (z : RatFunc L) = Polynomial.aeval (uCoord ϖ hϖ f t) ab.1 +
        vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ab.2 := ringAnPreNF_spec ϖ hϖ f t z
    rw [hspec, ha_eval, hb', map_mul, Polynomial.aeval_C]; ring
  · rintro ⟨p, q, rfl⟩
    let ev := evAnPreV ϖ hϖ f t
    change ev (algebraMap (normRingOfIntegers L) _ ϖ * p +
      ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ * q) = 0
    rw [ev.map_add, ev.map_mul, ev.map_mul]
    have hϖ0 : ev (algebraMap (normRingOfIntegers L) _ ϖ) = 0 := by
      dsimp only [ev, evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [ringAnPreNF_eq_of ϖ hϖ f t (a := Polynomial.C ϖ) (b := 0) (by simp)]
      simp [(residue_eq_zero_iff_varpi_dvd ϖ hϖ ϖ).mpr dvd_rfl]
    have hu0 : ev ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 0 := by
      dsimp only [ev, evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [ringAnPreNF_eq_of ϖ hϖ f t (a := Polynomial.X) (b := 0) (by simp)]; simp
    rw [hϖ0, hu0, zero_mul, zero_mul, add_zero]

lemma evAnPre_both_zero_iff (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (z : ringAnPre ϖ hϖ f t) :
    evAnPreU ϖ hϖ f t z = 0 ∧ evAnPreV ϖ hϖ f t z = 0 ↔
      algebraMap (normRingOfIntegers L) _ ϖ ∣ z := by
  let ab := ringAnPreNF ϖ hϖ f t z
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨a', ha'⟩ := (poly_map_residue_eq_zero_iff ϖ hϖ ab.1).mp hu
    obtain ⟨r, hr⟩ := (poly_map_residue_eq_zero_iff ϖ hϖ (Polynomial.C (ab.1.coeff 0) + Polynomial.X * ab.2)).mp hv
    have hb_dvd : Polynomial.C ϖ ∣ ab.2 := ⟨r.divX, Polynomial.ext fun n => by
      have h1 := congrArg (fun p : Polynomial (normRingOfIntegers L) => p.coeff (n + 1)) hr
      simpa [Polynomial.coeff_divX] using h1⟩
    obtain ⟨b', hb'⟩ := hb_dvd
    refine ⟨⟨Polynomial.aeval (uCoord ϖ hϖ f t) a' + vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) b',
      add_mem (aeval_mem_ringAnPre ϖ hϖ f t _ (Algebra.subset_adjoin (Set.mem_insert _ _)))
        (mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (aeval_mem_ringAnPre ϖ hϖ f t _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))⟩, ?_⟩
    apply Subtype.ext
    change (z : RatFunc L) = algebraMap (normRingOfIntegers L) (RatFunc L) ϖ *
      (Polynomial.aeval (uCoord ϖ hϖ f t) a' +
        vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) b')
    have hspec : (z : RatFunc L) = Polynomial.aeval (uCoord ϖ hϖ f t) ab.1 +
        vCoord ϖ hϖ f t * Polynomial.aeval (vCoord ϖ hϖ f t) ab.2 := ringAnPreNF_spec ϖ hϖ f t z
    rw [hspec, ha', hb']
    simp only [map_mul, Polynomial.aeval_C]; ring
  · rintro ⟨q, rfl⟩
    exact ⟨(evAnPreU_eq_zero_iff ϖ hϖ f t (algebraMap (normRingOfIntegers L) _ ϖ * q)).mpr ⟨q, 0, by simp⟩,
      (evAnPreV_eq_zero_iff ϖ hϖ f t (algebraMap (normRingOfIntegers L) _ ϖ * q)).mpr ⟨q, 0, by simp⟩⟩

lemma denomAn_map_ne_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φ : ringAnPre ϖ hϖ f t →+* resFieldL L)
    (hu : φ ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 0)
    (hv : φ ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ = 0)
    (hc : ∀ c : normRingOfIntegers L, φ (algebraMap (normRingOfIntegers L) _ c) = IsLocalRing.residue _ c) :
    φ ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩ ≠ 0 := by
  let s := parentProper f t
  have hst : t.1.1 ⊂ s.1 := (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  have hrt_s : finsetCenter t.1.1 ∈ s.1 := (Finset.ssubset_iff_subset_ne.mp hst).1 (finsetCenter_mem t.1.2.1.2.1)
  have hu_mem : uCoord ϖ hϖ f t ∈ ringAnPre ϖ hϖ f t := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hv_mem : vCoord ϖ hϖ f t ∈ ringAnPre ϖ hϖ f t :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hprod_ne : ∀ (S : Finset L) (g : L → RatFunc L) (hg : ∀ r ∈ S, g r ∈ ringAnPre ϖ hϖ f t),
      (∀ r (hr : r ∈ S), φ ⟨g r, hg r hr⟩ ≠ 0) → φ ⟨∏ r ∈ S, g r, prod_mem hg⟩ ≠ 0 := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro g hg _
      have h1 : (⟨∏ r ∈ (∅ : Finset L), g r, prod_mem hg⟩ : ringAnPre ϖ hϖ f t) = 1 :=
        Subtype.ext (Finset.prod_empty (f := g))
      rw [h1, φ.map_one]; exact one_ne_zero
    | cons a S' ha ih =>
      intro g hg hne
      have hgs : ∀ r ∈ S', g r ∈ ringAnPre ϖ hϖ f t := fun r hr => hg r (Finset.mem_cons_of_mem hr)
      have hmul : (⟨∏ r ∈ S'.cons a ha, g r, prod_mem hg⟩ : ringAnPre ϖ hϖ f t) =
          ⟨g a, hg a (Finset.mem_cons_self a S')⟩ * ⟨∏ r ∈ S', g r, prod_mem hgs⟩ := Subtype.ext (Finset.prod_cons ha)
      rw [hmul, φ.map_mul]
      exact mul_ne_zero (hne a (Finset.mem_cons_self a S')) (ih g hgs fun r hr => hne r (Finset.mem_cons_of_mem hr))
  have hmem2 : ∀ r ∈ s.1 \ t.1.1, (r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s ∈ normRingOfIntegers L :=
    fun r hr => mem_normRingOfIntegers_iff.mpr <| by
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
      exact (div_le_one (clusterDiam_pos f s)).mpr (norm_sub_le_clusterDiam f s (Finset.mem_sdiff.mp hr).1 hrt_s)
  have hmem3 : ∀ r ∈ (polyRootSetIn L f) \ s.1,
      (ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r) ∈ normRingOfIntegers L :=
    fun r hr => mem_normRingOfIntegers_iff.mpr <| by
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
      have hlt := clusterDiam_lt_norm_sub_ext f s hrt_s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
      exact (div_le_one (lt_of_lt_of_le (clusterDiam_pos f s) hlt.le)).mpr hlt.le
  have hg1 : ∀ r ∈ t.1.1, (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t) ∈ ringAnPre ϖ hϖ f t := fun r hr =>
    sub_mem (one_mem _) (mul_mem ((ringAnPre ϖ hϖ f t).algebraMap_mem
      ⟨rootOffset ϖ hϖ f t.1 r, mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f t.1 hr)⟩) hv_mem)
  have hg2 : ∀ r ∈ s.1 \ t.1.1,
      (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s)) ∈ ringAnPre ϖ hϖ f t :=
    fun r hr => sub_mem hu_mem ((ringAnPre ϖ hϖ f t).algebraMap_mem ⟨_, hmem2 r hr⟩)
  have hg3 : ∀ r ∈ (polyRootSetIn L f) \ s.1,
      (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t) ∈ ringAnPre ϖ hϖ f t :=
    fun r hr => add_mem (one_mem _) (mul_mem ((ringAnPre ϖ hϖ f t).algebraMap_mem ⟨_, hmem3 r hr⟩) hu_mem)
  let P₁ : ringAnPre ϖ hϖ f t := ⟨_, prod_mem hg1⟩
  let P₂ : ringAnPre ϖ hϖ f t := ⟨_, prod_mem hg2⟩
  let P₃ : ringAnPre ϖ hϖ f t := ⟨_, prod_mem hg3⟩
  have hP1 : φ P₁ ≠ 0 := hprod_ne _ _ hg1 fun r hr => by
    let c : normRingOfIntegers L :=
      ⟨rootOffset ϖ hϖ f t.1 r, mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f t.1 hr)⟩
    have heq : (⟨1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t, hg1 r hr⟩ : ringAnPre ϖ hϖ f t) =
        1 - algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t) c * ⟨vCoord ϖ hϖ f t, hv_mem⟩ := Subtype.ext rfl
    rw [heq, φ.map_sub, φ.map_one, φ.map_mul, hv, mul_zero, sub_zero]; exact one_ne_zero
  have hP2 : φ P₂ ≠ 0 := hprod_ne _ _ hg2 fun r hr => by
    let c : normRingOfIntegers L := ⟨_, hmem2 r hr⟩
    have heq : (⟨uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s),
        hg2 r hr⟩ : ringAnPre ϖ hϖ f t) =
        ⟨uCoord ϖ hϖ f t, hu_mem⟩ - algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t) c := Subtype.ext rfl
    rw [heq, φ.map_sub, hu, hc c, zero_sub, neg_ne_zero]; intro h0
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_normRingOfIntegers_iff] at h0; dsimp only [c] at h0
    have hlt : ‖r - finsetCenter t.1.1‖ < clusterDiam f s := by
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth] at h0; exact (div_lt_one (clusterDiam_pos f s)).mp h0
    obtain ⟨w, hw, hrw⟩ := exists_childCluster_mem s.2.1 s.2.2 (Finset.mem_sdiff.mp hr).1
    have hwt : w ≠ t.1.1 := fun heq => (Finset.mem_sdiff.mp hr).2 (heq ▸ hrw)
    exact lt_irrefl _ (norm_sub_eq_clusterDiam_of_diff_child f s hw (isChildCluster_clusterParent t.1.2.1 t.2)
      hwt hrw (finsetCenter_mem t.1.2.1.2.1) ▸ hlt)
  have hP3 : φ P₃ ≠ 0 := hprod_ne _ _ hg3 fun r hr => by
    let c : normRingOfIntegers L := ⟨_, hmem3 r hr⟩
    have heq : (⟨1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t,
        hg3 r hr⟩ : ringAnPre ϖ hϖ f t) =
        1 + algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t) c * ⟨uCoord ϖ hϖ f t, hu_mem⟩ := Subtype.ext rfl
    rw [heq, φ.map_add, φ.map_one, φ.map_mul, hu, mul_zero, add_zero]; exact one_ne_zero
  have hfac : (⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩ : ringAnPre ϖ hϖ f t) = P₁ * P₂ * P₃ := by
    apply Subtype.ext; rw [Subalgebra.coe_mul, Subalgebra.coe_mul]; rfl
  have h123 : φ ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩ = φ P₁ * φ P₂ * φ P₃ :=
    (congrArg φ hfac).trans ((φ.map_mul (P₁ * P₂) P₃).trans (congrArg (· * φ P₃) (φ.map_mul P₁ P₂)))
  rw [h123]; exact mul_ne_zero (mul_ne_zero hP1 hP2) hP3

/-- Constant term of `evAnPreU` and `evAnPreV` on `denomAn t` is NONZERO (`∏_{r ∈ s \ t} (-b̄_{t,r}) ≠ 0`). -/
lemma evAnPre_denomAn_eval_zero_ne (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (evAnPreU ϖ hϖ f t ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩).eval 0 ≠ 0 ∧
    (evAnPreV ϖ hϖ f t ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩).eval 0 ≠ 0 := by
  let φU : ringAnPre ϖ hϖ f t →+* resFieldL L := (Polynomial.evalRingHom 0).comp (evAnPreU ϖ hϖ f t)
  let φV : ringAnPre ϖ hϖ f t →+* resFieldL L := (Polynomial.evalRingHom 0).comp (evAnPreV ϖ hϖ f t)
  refine ⟨denomAn_map_ne_zero ϖ hϖ f t φU ?_ ?_ (fun c => ?_), denomAn_map_ne_zero ϖ hϖ f t φV ?_ ?_ (fun c => ?_)⟩
  · dsimp only [φU, RingHom.comp_apply, Polynomial.coe_evalRingHom, evAnPreU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ringAnPreNF_eq_of ϖ hϖ f t (a := Polynomial.X) (b := 0) (by simp)]; simp
  · dsimp only [φU, RingHom.comp_apply, Polynomial.coe_evalRingHom, evAnPreU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ringAnPreNF_eq_of ϖ hϖ f t (a := 0) (b := 1) (by simp)]; simp
  · dsimp only [φU, RingHom.comp_apply, Polynomial.coe_evalRingHom, evAnPreU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ringAnPreNF_eq_of ϖ hϖ f t (a := Polynomial.C c) (b := 0) (by simp)]; simp
  · dsimp only [φV, RingHom.comp_apply, Polynomial.coe_evalRingHom, evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ringAnPreNF_eq_of ϖ hϖ f t (a := Polynomial.X) (b := 0) (by simp)]; simp
  · dsimp only [φV, RingHom.comp_apply, Polynomial.coe_evalRingHom, evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ringAnPreNF_eq_of ϖ hϖ f t (a := 0) (b := 1) (by simp)]; simp
  · dsimp only [φV, RingHom.comp_apply, Polynomial.coe_evalRingHom, evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ringAnPreNF_eq_of ϖ hϖ f t (a := Polynomial.C c) (b := 0) (by simp)]; simp

end AnnulusReduction

end SimplyBranched.Conductors.DDMM
