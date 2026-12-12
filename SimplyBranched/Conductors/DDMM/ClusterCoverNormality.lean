/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterCoverRings
public import SimplyBranched.Conductors.DDMM.ClusterModelGeneric

/-!
# Integral Closure Identification, Galois Invariance, and Overlaps for `coverRing S i`

Proves `coverRing_eq_integralClosure` (`coverRing S i = integralClosure (chartRing i) KH`),
`coverRing_isIntegrallyClosed`, `coverRing_galois_iff`, and `coverRing_sup_isLoc`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Polynomial Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section Helpers

/-- Direct high-priority scalar tower `R → A → QuadExt A h` (a `Prop` class). -/
instance (priority := 5000) instIsScalarTowerBaseQuadExt {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {h : A} :
    IsScalarTower R A (QuadExt A h) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Direct high-priority scalar tower `R → S → QuadExt A h` for any `S : Subalgebra R A`
(for base rings like fields `L` where `Algebra R (QuadExt A h)` is `instAlgebraQuadExtBase`). -/
instance (priority := 5000) instIsScalarTowerSubalgebraQuadExt {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (S : Subalgebra R A) {h : A} :
    IsScalarTower R S (QuadExt A h) :=
  IsScalarTower.of_algebraMap_eq fun _ => QuadExt.ext rfl rfl

private lemma algebraMap_valSubring_ratFunc_quadExt {R : Type u} [Field R]
    (R₀ : ValuationSubring R) {h : RatFunc R} (r : R₀) :
    algebraMap R₀ (QuadExt (RatFunc R) h) r = ⟨algebraMap R₀ (RatFunc R) r, 0⟩ :=
  QuadExt.ext (by
    rw [IsScalarTower.algebraMap_apply R₀ R[X] (RatFunc R)]
    change RatFunc.C (r : R) = algebraMap R[X] (RatFunc R) (Polynomial.C (r : R))
    rw [RatFunc.algebraMap_C]) rfl

/-- Direct scalar tower `R₀ → RatFunc R → QuadExt (RatFunc R) h` (`RatFunc.instAlgebra` + `ofSubsemiring`). -/
instance (priority := high) instIsScalarTowerValSubringRatFuncQuadExt {R : Type u} [Field R]
    (R₀ : ValuationSubring R) {h : RatFunc R} :
    IsScalarTower R₀ (RatFunc R) (QuadExt (RatFunc R) h) :=
  IsScalarTower.of_algebraMap_eq (algebraMap_valSubring_ratFunc_quadExt R₀)

/-- Direct scalar tower `R₀ → S → QuadExt (RatFunc R) h` (`Subalgebra.algebra` + `toAlgebra` + `ofSubsemiring`). -/
instance (priority := high) instIsScalarTowerValSubringSubalgebraRatFuncQuadExt {R : Type u} [Field R]
    (R₀ : ValuationSubring R) (S : Subalgebra R₀ (RatFunc R)) {h : RatFunc R} :
    IsScalarTower R₀ S (QuadExt (RatFunc R) h) :=
  IsScalarTower.of_algebraMap_eq (algebraMap_valSubring_ratFunc_quadExt R₀)

private lemma polyEquivP1A1Ring_coe {F : Type u} [Field F] (r : F[X]) :
    ((polyEquivP1A1Ring F r : p1A1Ring F) : RatFunc F) = algebraMap F[X] (RatFunc F) r := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, ha, hb]
  | monomial n d =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
      polyEquivP1A1Ring_X, map_mul, map_pow, RatFunc.algebraMap_X]
    have hC : ((polyEquivP1A1Ring F (Polynomial.C d) : p1A1Ring F) : RatFunc F) =
        algebraMap F[X] (RatFunc F) (Polynomial.C d) := by
      change ((polyEquivP1A1Ring F (algebraMap F F[X] d) : p1A1Ring F) : RatFunc F) = _
      rw [AlgEquiv.commutes, Subalgebra.coe_algebraMap, RatFunc.algebraMap_C]; rfl
    rw [hC]

private lemma p1A1Ring_finsetProd_coe {F : Type u} [Field F] (S : Finset F) :
    ((∏ r ∈ S, (⟨ratX F, Algebra.subset_adjoin (Set.mem_singleton _)⟩ -
        algebraMap F (p1A1Ring F) r) : p1A1Ring F) : RatFunc F) =
      ∏ r ∈ S, (ratX F - ratC r) := by
  rw [SubmonoidClass.coe_finsetProd]
  exact Finset.prod_congr rfl fun _ _ => by rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap]; rfl

private lemma isIntegral_of_ringHom_pair {A₁ A₂ B₁ B₂ : Type u}
    [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂]
    (gA : A₁ →+* A₂) (gB : B₁ →+* B₂)
    (hcomm : ∀ a : A₁, gB (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (gA a))
    {x : B₁} (hx : IsIntegral A₁ x) : IsIntegral A₂ (gB x) := by
  obtain ⟨q, hq_mon, hq_ev⟩ := hx
  refine ⟨q.map gA, hq_mon.map _, ?_⟩
  have h1 := congrArg gB hq_ev
  have hfc : gB.comp (algebraMap A₁ B₁) = (algebraMap A₂ B₂).comp gA := RingHom.ext hcomm
  rw [Polynomial.hom_eval₂, hfc, ← Polynomial.eval₂_map, map_zero] at h1; exact h1

private lemma isIntegral_of_ringHom {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A C] [Algebra B C] (f : A →+* B)
    (hcomp : ∀ a : A, algebraMap B C (f a) = algebraMap A C a)
    {ξ : C} (hξ : IsIntegral A ξ) : IsIntegral B ξ := by
  obtain ⟨q, hq_mon, hq_ev⟩ := hξ
  refine ⟨q.map f, hq_mon.map _, ?_⟩
  have hfc : (algebraMap B C).comp f = algebraMap A C := RingHom.ext hcomp
  rw [Polynomial.eval₂_map, hfc]; exact hq_ev

private lemma isIntegral_quadExt_of_fst_mem {L F B : Type u} [Field L] [Field F] [Algebra L F]
    {h : F} (A : Subalgebra L F) [CommRing B] [Algebra B (QuadExt F h)]
    (hfst : ∀ b : B, (algebraMap B (QuadExt F h) b).fst ∈ A)
    {ξ : QuadExt F h} (hξ : IsIntegral B ξ) : IsIntegral A ξ := by
  let IC : Subalgebra A (QuadExt F h) := integralClosure A (QuadExt F h)
  have hmem : ∀ b : B, algebraMap B (QuadExt F h) b ∈ IC := fun b => by
    let x : QuadExt F h := algebraMap B (QuadExt F h) b
    have hx1 : x.fst ∈ A := hfst b
    have hx2 : (x * x).fst ∈ A := by
      have hsq : x * x = algebraMap B (QuadExt F h) (b * b) := (map_mul _ b b).symm
      rw [hsq]; exact hfst (b * b)
    have hhsnd : h * x.snd * x.snd ∈ A := by
      have hEq : h * x.snd * x.snd = (x * x).fst - x.fst * x.fst := by
        change h * x.snd * x.snd = (x.fst * x.fst + h * x.snd * x.snd) - x.fst * x.fst; ring
      rw [hEq]; exact sub_mem hx2 (mul_mem hx1 hx1)
    let y : QuadExt F h := ⟨0, x.snd⟩
    have hy : IsIntegral A y :=
      ⟨Polynomial.X ^ 2 - Polynomial.C ⟨h * x.snd * x.snd, hhsnd⟩,
        Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sq]
          exact QuadExt.ext (by change (0 * 0 + h * x.snd * x.snd) - h * x.snd * x.snd = 0; ring)
            (by change (0 * x.snd + x.snd * 0) - 0 = 0; ring)⟩
    have hx_eq : x = algebraMap A (QuadExt F h) ⟨x.fst, hx1⟩ + y :=
      QuadExt.ext (add_zero _).symm (zero_add _).symm
    change IsIntegral A x; rw [hx_eq]; exact isIntegral_algebraMap.add hy
  let ι : B →+* IC :=
    { toFun := fun b => ⟨algebraMap B (QuadExt F h) b, hmem b⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have _ : IsScalarTower A IC (QuadExt F h) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans _ (isIntegral_of_ringHom ι (fun _ => rfl) hξ)

private lemma subalgebra_eq_of_isLoc_away_unit {L F : Type u} [Field L] [Field F] [Algebra L F]
    {A B : Subalgebra L F} (hAB : A ≤ B) (u : A) (hu : IsUnit u)
    (hloc : let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra; IsLocalization.Away u B) :
    A = B := by
  let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
  have _ := hloc
  refine le_antisymm hAB fun y hy => ?_
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := B) u ⟨y, hy⟩
  obtain ⟨v, hv⟩ := hu
  have h1 : y * (u : F) ^ n = (a : F) := by
    have h := congrArg (Subtype.val : B → F) ha
    rw [Subalgebra.coe_mul] at h; change y * ((u ^ n : A) : F) = (a : F) at h; rwa [Subalgebra.coe_pow] at h
  have huv : (u : F) * (((v⁻¹ : Aˣ) : A) : F) = 1 := by
    have := congrArg (Subtype.val : A → F) v.mul_inv; rwa [Subalgebra.coe_mul, Subalgebra.coe_one, hv] at this
  have hEq : y = ((a * ((v⁻¹ : Aˣ) : A) ^ n : A) : F) := by
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, ← h1, mul_assoc, ← mul_pow, huv, one_pow, mul_one]
  rw [hEq]; exact (a * ((v⁻¹ : Aˣ) : A) ^ n).2

private lemma exists_pow_mul_mem_of_mem_baseChangeLoc {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (A : Subalgebra R F)
    {z : F} (hz : z ∈ subalgebraBaseChangeLoc (L := L) A) :
    ∃ n : ℕ, (algebraMap R F ϖ) ^ n * z ∈ A := by
  let _ : Algebra A (subalgebraBaseChangeLoc (L := L) A) := (subalgebraBaseChangeLocIncl A).toAlgebra
  have _ := isLocalization_away_subalgebraBaseChangeLoc hlocL A
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := subalgebraBaseChangeLoc (L := L) A)
    (algebraMap R A ϖ) ⟨z, hz⟩
  refine ⟨n, ?_⟩
  have ha' : z * (algebraMap R F ϖ) ^ n = (a : F) := by
    have h1 := congrArg (Subtype.val : subalgebraBaseChangeLoc (L := L) A → F) ha
    rw [Subalgebra.coe_mul] at h1; change z * (((algebraMap R A ϖ) ^ n : A) : F) = (a : F) at h1
    rwa [Subalgebra.coe_pow, Subalgebra.coe_algebraMap] at h1
  rw [mul_comm, ha']; exact a.2

private lemma exists_pow_mul_pair_of_baseChangeLoc {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L) (A : Subalgebra R F)
    {x y g : F} (hx : x ∈ subalgebraBaseChangeLoc (L := L) A)
    (hy : y / g ∈ subalgebraBaseChangeLoc (L := L) A) :
    ∃ n : ℕ, (algebraMap R F ϖ) ^ n * x ∈ A ∧ ((algebraMap R F ϖ) ^ n * y) / g ∈ A := by
  obtain ⟨n₁, hn₁⟩ := exists_pow_mul_mem_of_mem_baseChangeLoc hlocL A hx
  obtain ⟨n₂, hn₂⟩ := exists_pow_mul_mem_of_mem_baseChangeLoc hlocL A hy
  refine ⟨n₁ + n₂, ?_, ?_⟩
  · rw [pow_add, mul_comm ((algebraMap R F ϖ) ^ n₁), mul_assoc]; exact mul_mem (pow_mem (A.algebraMap_mem ϖ) n₂) hn₁
  · rw [mul_div_assoc, pow_add, mul_assoc]; exact mul_mem (pow_mem (A.algebraMap_mem ϖ) n₁) hn₂

private lemma isLocalization_away_baseChangeLoc_adjoin_pair {R L F : Type u} [CommRing R] [Field L] [Field F]
    [Algebra R L] [Algebra R F] [Algebra L F] [IsScalarTower R L F]
    (x d : F) (hd_ne : d ≠ 0) (hd_mem : d ∈ Algebra.adjoin L ({x} : Set F)) :
    let A0 : Subalgebra L F := Algebra.adjoin L ({x} : Set F)
    let B : Subalgebra L F := subalgebraBaseChangeLoc (L := L) (Algebra.adjoin R ({x, d⁻¹} : Set F))
    let hle : A0 ≤ B := Algebra.adjoin_le fun _ hy => by
      rw [Set.mem_singleton_iff.mp hy]; exact le_subalgebraBaseChangeLoc _ (Algebra.subset_adjoin (Set.mem_insert _ _))
    let _ : Algebra A0 B := (Subalgebra.inclusion hle).toAlgebra
    IsLocalization.Away (⟨d, hd_mem⟩ : A0) B := by
  intro A0 B hle _
  refine isLocalization_away_of_adjoin_inv hle ⟨d, hd_mem⟩ hd_ne
    (le_subalgebraBaseChangeLoc _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) ?_
  let T : Subalgebra A0 F := Algebra.adjoin A0 ({d⁻¹} : Set F)
  refine Algebra.adjoin_le fun z hz => ?_; change z ∈ T
  refine Algebra.adjoin_induction ?_ ?_ (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun _ _ _ _ h1 h2 => mul_mem h1 h2) hz
  · intro y hy; rcases Set.mem_insert_iff.mp hy with h1 | h2
    · rw [h1]; exact T.algebraMap_mem ⟨x, Algebra.subset_adjoin (Set.mem_singleton _)⟩
    · rw [Set.mem_singleton_iff.mp h2]; exact Algebra.subset_adjoin (Set.mem_singleton _)
  · intro r; rw [IsScalarTower.algebraMap_apply R L F r]
    exact T.algebraMap_mem ⟨algebraMap L F (algebraMap R L r), A0.algebraMap_mem (algebraMap R L r)⟩

private lemma ne_zero_of_isLocalization_away {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    {A A' : Subalgebra R F} (hAA' : A ≤ A') (h : A)
    (hloc : let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra; IsLocalization.Away h A') :
    (h : F) ≠ 0 := by
  let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra; have _ := hloc
  have hu := IsLocalization.Away.algebraMap_isUnit (S := A') h
  intro h0; have hzero : algebraMap A A' h = 0 := Subtype.ext h0; rw [hzero] at hu
  exact zero_ne_one (congrArg (Subtype.val : A' → F) (isUnit_zero_iff.mp hu))

private lemma inv_mem_of_isLocalization_away {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    {A A' : Subalgebra R F} (hAA' : A ≤ A') (h : A) (hne : (h : F) ≠ 0)
    (hloc : let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra; IsLocalization.Away h A') :
    (h : F)⁻¹ ∈ A' := by
  let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra; have _ := hloc
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := A') h
  have huv : (((u⁻¹ : A'ˣ) : A') : F) = (h : F)⁻¹ := by
    have hmF : (h : F) * (((u⁻¹ : A'ˣ) : A') : F) = 1 := by
      have := congrArg (fun z : A' => (z : F)) u.mul_inv; rwa [Subalgebra.coe_mul, Subalgebra.coe_one, hu] at this
    rw [← mul_one ((h : F)⁻¹), ← hmF, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [← huv]; exact ((u⁻¹ : A'ˣ) : A').2

private lemma dvd_of_sq_dvd_of_isReduced_quot {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {ϖ : R} (hred : IsReduced (B ⧸ Ideal.span ({algebraMap R B ϖ} : Set B)))
    (b : B) (hb : ∃ c : B, b ^ 2 = algebraMap R B ϖ * c) : ∃ d : B, b = algebraMap R B ϖ * d := by
  have hmk0 : (Ideal.Quotient.mk (Ideal.span ({algebraMap R B ϖ} : Set B)) b) ^ 2 = 0 := by
    rw [← (Ideal.Quotient.mk _).map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hb
  have hb0 := (isReduced_iff_pow_one_lt 2 Nat.one_lt_two).mp hred _ hmk0
  rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hb0

private lemma quadExt_mk_zero_pow_mul {F : Type u} [Field F] {h : F} (c : F) (n : ℕ) (ξ : QuadExt F h) :
    (⟨c, 0⟩ : QuadExt F h) ^ n * ξ = ⟨c ^ n * ξ.fst, c ^ n * ξ.snd⟩ := by
  have hpow : ∀ m : ℕ, (⟨c, 0⟩ : QuadExt F h) ^ m = ⟨c ^ m, 0⟩ := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact QuadExt.ext rfl rfl
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      exact QuadExt.ext (by change c ^ m * c + h * 0 * 0 = c ^ m * c; rw [mul_zero, add_zero])
        (by change c ^ m * 0 + 0 * c = 0; rw [mul_zero, zero_mul, add_zero])
  rw [hpow n]
  exact QuadExt.ext (by change c ^ n * ξ.fst + h * 0 * ξ.snd = _; rw [mul_zero, zero_mul, add_zero])
    (by change c ^ n * ξ.snd + 0 * ξ.fst = _; rw [zero_mul, add_zero])

private lemma quadExt_mul_algebraMap_pow {F : Type u} [Field F] {h : F} (ξ : QuadExt F h) (r : F) (k : ℕ) :
    ξ * (algebraMap F (QuadExt F h) r) ^ k = ⟨ξ.fst * r ^ k, ξ.snd * r ^ k⟩ := by
  rw [← map_pow]
  exact QuadExt.ext (by change ξ.fst * r ^ k + h * ξ.snd * 0 = _; rw [mul_zero, add_zero])
    (by change ξ.fst * 0 + ξ.snd * r ^ k = _; rw [mul_zero, zero_add])

private lemma mem_span_pair_one_of_mem {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    (A : Subalgebra R F) (w : F) {x : F} (hx : x ∈ A) : x ∈ Submodule.span A ({(1 : F), w} : Set F) := by
  have hm := (Submodule.span A ({(1 : F), w} : Set F)).smul_mem ⟨x, hx⟩ (Submodule.subset_span (Set.mem_insert (1 : F) {w}))
  change x * 1 ∈ _ at hm; rwa [mul_one] at hm

private lemma exists_pow_mul_mem_integralClosure_of_away {R F K : Type u} [CommRing R] [Field F] [Field K]
    [Algebra R F] [Algebra R K] [Algebra F K] [IsScalarTower R F K]
    {A A' : Subalgebra R F} (hAA' : A ≤ A') (h : A) (hne : (h : F) ≠ 0)
    (hloc : let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra; IsLocalization.Away h A')
    {ξ : K} (hξ : IsIntegral A' ξ) :
    ∃ (k : ℕ) (a : K), IsIntegral A a ∧ ξ * (algebraMap F K (h : F)) ^ k = a := by
  let B := (integralClosure A K).restrictScalars R
  let B' := (integralClosure A' K).restrictScalars R
  let hB : B := ⟨algebraMap F K (h : F), isIntegral_algebraMap (R := A) (A := K) (x := h)⟩
  let _ : Algebra B B' := (Subalgebra.inclusion (integralClosure_restrictScalars_mono (K := K) hAA')).toAlgebra
  have _ := integralClosure_away_isLoc (K := K) hAA' h hne hloc
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (S := B') hB ⟨ξ, hξ⟩
  have ha' : ξ * (algebraMap F K (h : F)) ^ k = a.1 := by
    have h1 := congrArg (Subtype.val : B' → K) ha
    rw [Subalgebra.coe_mul] at h1
    change ξ * ((hB ^ k : B) : K) = a.1 at h1
    rwa [Subalgebra.coe_pow] at h1
  exact ⟨k, a.1, a.2, ha'⟩

private lemma isFractionRing_quadExt_of_subalgebra {R F : Type u} [CommRing R] [Field F]
    [Algebra R F] {h : F} (hh : ¬ IsSquare h)
    (A : Subalgebra R F) (B : Subalgebra R (QuadExt F h))
    (hAB : ∀ a : A, (⟨a.1, 0⟩ : QuadExt F h) ∈ B)
    (hfracA : ∀ r : F, ∃ u v : A, (v : F) ≠ 0 ∧ r = (u : F) / (v : F))
    (hex_g : ∃ g : F, g ≠ 0 ∧ (⟨0, g⟩ : QuadExt F h) ∈ B) :
    let _ : Field (QuadExt F h) := quadExtField hh
    IsFractionRing B (QuadExt F h) := by
  intro _
  refine {
    map_units := fun ⟨y, hy⟩ => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0))
    surj := fun z => by
      obtain ⟨g, hg_ne, hg_B⟩ := hex_g
      obtain ⟨u₁, v₁, hv₁, h1⟩ := hfracA z.fst
      obtain ⟨u₂, v₂, hv₂, h2⟩ := hfracA (z.snd / g)
      let denom : B := ⟨⟨(v₁ * v₂ : A).1, 0⟩, hAB (v₁ * v₂)⟩
      have hdenom_ne : denom ≠ 0 := fun h0 =>
        mul_ne_zero hv₁ hv₂ (by rw [← Subalgebra.coe_mul]; exact congrArg (fun q : B => q.1.fst) h0)
      refine ⟨(⟨⟨(u₁ * v₂ : A).1, 0⟩, hAB (u₁ * v₂)⟩ + ⟨⟨(u₂ * v₁ : A).1, 0⟩, hAB (u₂ * v₁)⟩ * ⟨⟨0, g⟩, hg_B⟩,
        ⟨denom, mem_nonZeroDivisors_of_ne_zero hdenom_ne⟩), ?_⟩
      apply QuadExt.ext
      · change z.fst * (v₁.1 * v₂.1) + h * z.snd * 0 = u₁.1 * v₂.1 + (u₂.1 * v₁.1 * 0 + h * 0 * g)
        simp only [mul_zero, zero_mul, add_zero]; rw [h1, ← mul_assoc, div_mul_cancel₀ _ hv₁]
      · change z.fst * 0 + z.snd * (v₁.1 * v₂.1) = 0 + (u₂.1 * v₁.1 * g + 0 * 0)
        simp only [mul_zero, zero_add, add_zero]
        have h2' : z.snd = (u₂.1 / v₂.1) * g := by rw [← h2, div_mul_cancel₀ _ hg_ne]
        rw [h2', show (u₂.1 / v₂.1) * g * (v₁.1 * v₂.1) = ((u₂.1 / v₂.1) * v₂.1) * v₁.1 * g by ring, div_mul_cancel₀ _ hv₂]
    exists_of_eq := fun h => ⟨1, by simpa using Subtype.ext h⟩ }

private lemma isIntegrallyClosed_of_reduced_quot_of_isFractionRing {R F : Type u} [CommRing R] [Field F]
    [Algebra R F] {ϖ : R} (hϖ : algebraMap R F ϖ ≠ 0) (B : Subalgebra R F)
    [IsFractionRing B F]
    (hloc : ∀ ξ : F, IsIntegral B ξ → ∃ n : ℕ, (algebraMap R F ϖ) ^ n * ξ ∈ B)
    (hred : IsReduced (B ⧸ Ideal.span ({algebraMap R B ϖ} : Set B))) :
    IsIntegrallyClosed B := by
  rw [isIntegrallyClosed_iff F]
  intro ξ hξ
  exact ⟨⟨ξ, mem_subalgebra_of_isIntegral_of_reduced_quot hϖ B hloc
    (dvd_of_sq_dvd_of_isReduced_quot hred) hξ⟩, rfl⟩

private lemma isIntegrallyClosed_adjoin_single {F : Type u} [Field F] (z : RatFunc F) :
    IsIntegrallyClosed (Algebra.adjoin F ({z} : Set (RatFunc F))) := by
  let A0 : Subalgebra F (RatFunc F) := Algebra.adjoin F ({z} : Set (RatFunc F))
  let φ : F[X] →ₐ[F] A0 := Polynomial.aeval ⟨z, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hsurj : Function.Surjective φ := fun y => by
    suffices hs : ∀ w : RatFunc F, w ∈ A0 → ∃ q : F[X], (φ q : RatFunc F) = w by
      obtain ⟨q, hq⟩ := hs y.1 y.2; exact ⟨q, Subtype.ext hq⟩
    intro w hw; refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
    · intro _ ha; rw [Set.mem_singleton_iff.mp ha]; exact ⟨Polynomial.X, by dsimp only [φ]; rw [Polynomial.aeval_X]⟩
    · intro a; exact ⟨Polynomial.C a, by dsimp only [φ]; rw [Polynomial.aeval_C]; rfl⟩
    · rintro _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩; exact ⟨q₁ + q₂, by rw [map_add, Subalgebra.coe_add, hq₁, hq₂]⟩
    · rintro _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩; exact ⟨q₁ * q₂, by rw [map_mul, Subalgebra.coe_mul, hq₁, hq₂]⟩
  have _ : IsPrincipalIdealRing A0 := IsPrincipalIdealRing.of_surjective φ.toRingHom hsurj
  infer_instance

private lemma isIntegrallyClosed_of_isLoc_away_subalgebra {L F : Type u} [Field L] [Field F] [Algebra L F]
    {A0 A1 : Subalgebra L F} (hle : A0 ≤ A1) (d : A0) (hd_ne : (d : F) ≠ 0) [IsIntegrallyClosed A0]
    (hloc : let _ : Algebra A0 A1 := (Subalgebra.inclusion hle).toAlgebra; IsLocalization.Away d A1) :
    IsIntegrallyClosed A1 := by
  let _ : Algebra A0 A1 := (Subalgebra.inclusion hle).toAlgebra
  have _ := hloc
  have hne_d : d ≠ 0 := fun h0 => hd_ne (congrArg Subtype.val h0)
  exact isIntegrallyClosed_of_isLocalization A1 (Submonoid.powers d)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hne_d))

private lemma isFractionRing_adjoin_inv_affine {F : Type u} [Field F] (c d : F) (hd : d ≠ 0)
    (z : RatFunc F) (hz : z = ((ratX F - ratC c) / ratC d)⁻¹) :
    IsFractionRing (Algebra.adjoin F ({z} : Set (RatFunc F))) (RatFunc F) := by
  let A0 : Subalgebra F (RatFunc F) := Algebra.adjoin F ({z} : Set (RatFunc F))
  have hne1 : ratX F - ratC c ≠ 0 := by
    intro h0
    have h1 : algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C c) = 0 := by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]; exact h0
    have h2 : Polynomial.X - Polynomial.C c = 0 :=
      IsFractionRing.injective F[X] (RatFunc F) (h1.trans (map_zero _).symm)
    have hdeg := congrArg Polynomial.natDegree h2
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_zero] at hdeg
    exact one_ne_zero hdeg
  have hne2 : ratC d ≠ 0 := (_root_.map_ne_zero _).mpr hd
  have hz_ne : z ≠ 0 := by
    rw [hz]; exact inv_ne_zero (div_ne_zero hne1 hne2)
  have hx_frac : ∃ a b : A0, (b : RatFunc F) ≠ 0 ∧ ratX F = (a : RatFunc F) / (b : RatFunc F) := by
    refine ⟨algebraMap F A0 c * ⟨z, Algebra.subset_adjoin (Set.mem_singleton _)⟩ + algebraMap F A0 d,
      ⟨z, Algebra.subset_adjoin (Set.mem_singleton _)⟩, hz_ne, ?_⟩
    rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
    change ratX F = (ratC c * z + ratC d) / z
    rw [hz, inv_div]
    field_simp [hne1, hne2]; ring
  have hpoly_frac : ∀ r : F[X], ∃ a b : A0, (b : RatFunc F) ≠ 0 ∧
      algebraMap F[X] (RatFunc F) r = (a : RatFunc F) / (b : RatFunc F) := fun r => by
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih1 ih2 =>
      obtain ⟨a₁, b₁, hb1, h1⟩ := ih1; obtain ⟨a₂, b₂, hb2, h2⟩ := ih2
      refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [Subalgebra.coe_mul]; exact mul_ne_zero hb1 hb2, ?_⟩
      rw [map_add, h1, h2, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul]
      field_simp [hb1, hb2]
    | monomial n e =>
      obtain ⟨ax, bx, hbx, hx⟩ := hx_frac
      refine ⟨algebraMap F A0 e * ax ^ n, bx ^ n, by rw [Subalgebra.coe_pow]; exact pow_ne_zero n hbx, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      change ratC e * (ratX F) ^ n = _
      rw [hx, div_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
      change ratC e * ((ax : RatFunc F) ^ n / (bx : RatFunc F) ^ n) = (ratC e * (ax : RatFunc F) ^ n) / (bx : RatFunc F) ^ n
      ring
  exact {
    map_units := fun ⟨y, hy⟩ => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0))
    surj := fun w => by
      obtain ⟨q₁, q₂, hq₂, hq12⟩ := IsFractionRing.div_surjective (A := F[X]) w
      obtain ⟨ap, bp, hbp, hp'⟩ := hpoly_frac q₁
      obtain ⟨aq, bq, hbq, hq'⟩ := hpoly_frac q₂
      have haq_ne : (aq : RatFunc F) ≠ 0 := fun h0 => by
        have : algebraMap F[X] (RatFunc F) q₂ = 0 := by rw [hq', h0, zero_div]
        exact nonZeroDivisors.ne_zero hq₂ (IsFractionRing.injective F[X] (RatFunc F) (this.trans (map_zero _).symm))
      refine ⟨(ap * bq, ⟨bp * aq, mem_nonZeroDivisors_of_ne_zero (fun h0 =>
        mul_ne_zero hbp haq_ne (by rw [← Subalgebra.coe_mul]; exact congrArg Subtype.val h0))⟩), ?_⟩
      change w * ((bp * aq : A0) : RatFunc F) = ((ap * bq : A0) : RatFunc F)
      rw [← hq12, hp', hq', Subalgebra.coe_mul, Subalgebra.coe_mul]; field_simp [hbp, hbq, haq_ne]
    exists_of_eq := fun h => ⟨1, by simpa using Subtype.ext h⟩ }

private lemma isFractionRing_of_subalgebra_le {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    {A0 A1 : Subalgebra R F} (hle : A0 ≤ A1) [IsFractionRing A0 F] :
    IsFractionRing A1 F where
  map_units := fun ⟨y, hy⟩ => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0))
  surj := fun z => by
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A0) z
    refine ⟨(⟨a.1, hle a.2⟩, ⟨⟨b.1, hle b.2⟩, mem_nonZeroDivisors_of_ne_zero (fun h0 =>
      nonZeroDivisors.ne_zero hb (Subtype.ext (congrArg (Subtype.val : A1 → F) h0)))⟩), hab⟩
  exists_of_eq := fun h => ⟨1, by simpa using Subtype.ext h⟩

private lemma quadExt_rescale_mem_of_isIntegral {F : Type u} [Field F] (h2 : (2 : F) ≠ 0)
    (A : Subalgebra F (RatFunc F)) [IsIntegrallyClosed A] [IsFractionRing A (RatFunc F)]
    {f0 g d : RatFunc F} (hg_ne : g ≠ 0) (hd_ne : d ≠ 0)
    (hd_mem : d ∈ A) (hd_inv : d⁻¹ ∈ A) (hsq : g ^ 2 * f0 = d)
    {ξ : QuadExt (RatFunc F) f0} (hξ : IsIntegral A ξ) :
    ξ.fst ∈ A ∧ ξ.snd / g ∈ A := by
  have hsq' : ((Units.mk0 g hg_ne : (RatFunc F)ˣ) : RatFunc F) ^ 2 * f0 = d := by
    rw [Units.val_mk0]; exact hsq
  let eRes : QuadExt (RatFunc F) f0 ≃+* QuadExt (RatFunc F) d :=
    (quadExtRescale f0 (Units.mk0 g hg_ne)).trans (quadExtCongr hsq')
  have heRes_fst : ∀ x : QuadExt (RatFunc F) f0, (eRes x).fst = x.fst := fun x => by
    dsimp only [eRes]; rw [RingEquiv.trans_apply, quadExtCongr_fst]; rfl
  have heRes_snd : ∀ x : QuadExt (RatFunc F) f0, (eRes x).snd = x.snd / g := fun x => by
    dsimp only [eRes]; rw [RingEquiv.trans_apply, quadExtCongr_snd, div_eq_mul_inv]; rfl
  have hξ'_int : IsIntegral A (eRes ξ) :=
    isIntegral_of_ringHom_pair (RingHom.id A) eRes.toRingHom
      (fun a => QuadExt.ext (heRes_fst _) ((heRes_snd _).trans (zero_div g))) hξ
  have htr_nm := quadExt_trace_norm_isIntegral A hd_mem hξ'_int
  obtain ⟨a2, ha2⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := RatFunc F)).mp htr_nm.1
  change (a2 : RatFunc F) = 2 * (eRes ξ).fst at ha2
  have hfst_mem : ξ.fst ∈ A := by
    have h2_rat : ratC (2 : F) = (2 : RatFunc F) := _root_.map_ofNat (ratC (L := F)) 2
    have hEq : ξ.fst = ratC (2 : F)⁻¹ * (a2 : RatFunc F) := by
      rw [ha2, heRes_fst, map_inv₀, h2_rat, ← mul_assoc,
        inv_mul_cancel₀ (by rw [← h2_rat]; exact (_root_.map_ne_zero _).mpr h2), one_mul]
    rw [hEq]; exact mul_mem (A.algebraMap_mem _) a2.2
  obtain ⟨nm, hnm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := RatFunc F)).mp htr_nm.2
  change (nm : RatFunc F) = (eRes ξ).fst ^ 2 - d * (eRes ξ).snd ^ 2 at hnm
  have hsq_snd_mem : (ξ.snd / g) ^ 2 ∈ A := by
    have h1 : d * (ξ.snd / g) ^ 2 = ξ.fst ^ 2 - (nm : RatFunc F) := by
      rw [hnm, heRes_fst, heRes_snd]; ring
    have hEq : (ξ.snd / g) ^ 2 = d⁻¹ * (ξ.fst ^ 2 - (nm : RatFunc F)) := by
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    rw [hEq]; exact mul_mem hd_inv (sub_mem (pow_mem hfst_mem 2) nm.2)
  have hsnd_mem : ξ.snd / g ∈ A := by
    have hint : IsIntegral A (ξ.snd / g) :=
      ⟨Polynomial.X ^ 2 - Polynomial.C ⟨(ξ.snd / g) ^ 2, hsq_snd_mem⟩,
        Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_self _⟩
    obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := RatFunc F)).mp hint
    change (b : RatFunc F) = ξ.snd / g at hb
    rw [← hb]; exact b.2
  exact ⟨hfst_mem, hsnd_mem⟩

end Helpers

section ChartFrac

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)} [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-- Every `r : RatFunc L` is a quotient of two elements of `chartRing i`. -/
private lemma chartRing_ratFunc_div_surj (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f)
    (r : RatFunc L) :
    ∃ u v : chartRing ϖ hϖ f hR2 i, (v : RatFunc L) ≠ 0 ∧ r = (u : RatFunc L) / (v : RatFunc L) := by
  have h1 : ∀ w : p1A1Ring L, ∃ u v : chartRing ϖ hϖ f hR2 i, (v : RatFunc L) ≠ 0 ∧ (w : RatFunc L) = (u : RatFunc L) / (v : RatFunc L) := fun w => by
    have hw_gen : (w : RatFunc L) ∈ ringGen ϖ f :=
      Algebra.adjoin_induction
        (fun _ hy => by rw [Set.mem_singleton_iff.mp hy]; exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (fun a => by
          have hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
          obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (S := L) ϖ a
          have hϖ_ne' : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
          have hEq : ratC a = ratC (b : L) * (ratC ((ϖ : L)⁻¹)) ^ n := by
            rw [← map_pow, ← map_mul]; apply congrArg ratC
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero n hϖ_ne')]; exact hb
          change ratC a ∈ ringGen ϖ f
          rw [hEq]; exact mul_mem ((ringGen ϖ f).algebraMap_mem b) (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n))
        (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun _ _ _ _ h1 h2 => mul_mem h1 h2) w.2
    let _ : Algebra (chartRing ϖ hϖ f hR2 i) (ringGen ϖ f) :=
      (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 i)).toAlgebra
    have _ := ringGen_isLoc_chartRing ϖ hϖ f hR2 i
    obtain ⟨n, u, hu⟩ := IsLocalization.Away.surj (S := ringGen ϖ f) (genLocElem ϖ hϖ f hR2 i) ⟨w.1, hw_gen⟩
    have hne : (genLocElem ϖ hϖ f hR2 i : RatFunc L) ≠ 0 :=
      ne_zero_of_isLocalization_away (chartRing_le_ringGen ϖ hϖ f hR2 i)
        (genLocElem ϖ hϖ f hR2 i) (ringGen_isLoc_chartRing ϖ hϖ f hR2 i)
    refine ⟨u, (genLocElem ϖ hϖ f hR2 i) ^ n, by rw [Subalgebra.coe_pow]; exact pow_ne_zero n hne, ?_⟩
    have hu' : (w : RatFunc L) * (genLocElem ϖ hϖ f hR2 i : RatFunc L) ^ n = (u : RatFunc L) := by
      have h2 := congrArg (Subtype.val : ringGen ϖ f → RatFunc L) hu
      rw [Subalgebra.coe_mul] at h2
      change (w : RatFunc L) * (((genLocElem ϖ hϖ f hR2 i) ^ n : chartRing ϖ hϖ f hR2 i) : RatFunc L) = (u : RatFunc L) at h2
      rwa [Subalgebra.coe_pow] at h2
    rw [Subalgebra.coe_pow, ← hu', mul_div_cancel_right₀ _ (pow_ne_zero n hne)]
  obtain ⟨p0, q0, hq0, hpq⟩ := IsFractionRing.div_surjective (A := L[X]) r
  obtain ⟨up, vp, hvp, hp'⟩ := h1 (polyEquivP1A1Ring L p0)
  obtain ⟨uq, vq, hvq, hq'⟩ := h1 (polyEquivP1A1Ring L q0)
  rw [polyEquivP1A1Ring_coe] at hp' hq'
  have huq : (uq : RatFunc L) ≠ 0 := fun h0 => by
    have : algebraMap L[X] (RatFunc L) q0 = 0 := by rw [hq', h0, zero_div]
    exact nonZeroDivisors.ne_zero hq0 (IsFractionRing.injective L[X] (RatFunc L) (this.trans (map_zero _).symm))
  refine ⟨up * vq, vp * uq, by rw [Subalgebra.coe_mul]; exact mul_ne_zero hvp huq, ?_⟩
  rw [← hpq, hp', hq', Subalgebra.coe_mul, Subalgebra.coe_mul]; field_simp [hvp, hvq, huq]

private lemma chartRingL_an_eq_ringGenL (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) = ringGenL (L := L) f := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hEq : algebraMap L (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) (ϖ : L) =
      ⟨(genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) : RatFunc L),
        mem_chartRingL_of_mem_chartRing ϖ hϖ f (genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inr t))).2⟩ := Subtype.ext rfl
  exact subalgebra_eq_of_isLoc_away_unit (chartRingL_le_ringGenL ϖ hϖ f hR2 _) _
    (hEq ▸ (isUnit_iff_ne_zero.mpr hϖ_ne).map (algebraMap L _)) (ringGenL_isLoc_chartRingL ϖ hϖ f hR2 _)

private lemma chartRingL_an_isLoc_p1A1Ring (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let h_gen : p1A1Ring L := ∏ r ∈ polyRootSetIn L f,
      (⟨ratX L, Algebra.subset_adjoin (Set.mem_singleton _)⟩ - algebraMap L (p1A1Ring L) r)
    let _ : Algebra (p1A1Ring L) (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) :=
      (Subalgebra.inclusion (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t)).toAlgebra
    IsLocalization.Away h_gen (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) := by
  intro h_gen _
  have hgen_eq := chartRingL_an_eq_ringGenL ϖ hϖ f hR2 t
  have hhgen_eq : (h_gen : RatFunc L) = denomGen (L := L) f := p1A1Ring_finsetProd_coe _
  have h_gen_ne : (h_gen : RatFunc L) ≠ 0 := by
    rw [hhgen_eq]; exact Finset.prod_ne_zero_iff.mpr fun r _ => ratX_sub_ratC_ne_zero r
  have hinv_hgen : (h_gen : RatFunc L)⁻¹ ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) := by
    rw [hgen_eq, hhgen_eq]; exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine isLocalization_away_of_adjoin_inv (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t) h_gen h_gen_ne hinv_hgen ?_
  let T : Subalgebra (p1A1Ring L) (RatFunc L) := Algebra.adjoin (p1A1Ring L) ({(h_gen : RatFunc L)⁻¹} : Set (RatFunc L))
  rw [hgen_eq]; refine Algebra.adjoin_le fun y hy => ?_
  change y ∈ T
  rcases hy with rfl | rfl
  · exact T.algebraMap_mem ⟨ratX L, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  · rw [← hhgen_eq]; exact Algebra.subset_adjoin (Set.mem_singleton _)

end ChartFrac

section CoverNormality

variable {p : ℕ} [Fact p.Prime]
  {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
  (c : K) (f : K[X])

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
/-- Every `x ∈ CoverAmbientField L c f` integral over `p1A1Ring L` lies in `quadExtSubalgebra (p1A1Ring L)`. -/
lemma mem_quadExt_p1A1Ring_of_isIntegral (hp : 2 < p) (hc : c ≠ 0)
    (_hf_mon : f.Monic) (hf_sep : f.Separable) (_hf_deg : 1 ≤ f.natDegree) :
    have hmem : fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ p1A1Ring L := by
      rw [fRat_eq_algebraMap, ← polyEquivP1A1Ring_coe]; exact (polyEquivP1A1Ring L _).2
    ∀ x : CoverAmbientField L c f, IsIntegral (p1A1Ring L) x →
      x ∈ quadExtSubalgebra (p1A1Ring L) hmem := by
  intro hmem x hx
  have _ : IsPrincipalIdealRing (p1A1Ring L) :=
    IsPrincipalIdealRing.of_surjective (polyEquivP1A1Ring L).toRingHom (polyEquivP1A1Ring L).surjective
  have _ : IsFractionRing (p1A1Ring L) (RatFunc L) := {
    map_units := fun ⟨y, hy⟩ => isUnit_iff_ne_zero.mpr (fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0))
    surj := fun z => by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := L[X]) z
      have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have hb0 : polyEquivP1A1Ring L b ≠ 0 := fun h0 => hb_ne ((polyEquivP1A1Ring L).injective (h0.trans (map_zero _).symm))
      refine ⟨(polyEquivP1A1Ring L a, ⟨polyEquivP1A1Ring L b, mem_nonZeroDivisors_of_ne_zero hb0⟩), ?_⟩
      change z * ((polyEquivP1A1Ring L b : RatFunc L)) = ((polyEquivP1A1Ring L a : RatFunc L))
      rw [polyEquivP1A1Ring_coe a, polyEquivP1A1Ring_coe b, ← hab,
        div_mul_cancel₀ _ (fun h0 => hb_ne (IsFractionRing.injective L[X] (RatFunc L) (h0.trans (map_zero _).symm)))]
    exists_of_eq := fun h => ⟨1, by simpa using Subtype.ext h⟩ }
  have h2_L : (2 : L) ≠ 0 := by
    have h := norm_two_eq_one (p := p) hp L
    intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have h2_unit : IsUnit (2 : p1A1Ring L) := by
    simpa only [_root_.map_ofNat] using (isUnit_iff_ne_zero.mpr h2_L).map (algebraMap L (p1A1Ring L))
  have hsqf : ∀ q : p1A1Ring L, Prime q → ¬ q ^ 2 ∣ (⟨fRat (algebraMap K L c) (f.map (algebraMap K L)), hmem⟩ : p1A1Ring L) := by
    intro q hq hdvd
    let e := polyEquivP1A1Ring L
    let q0 : L[X] := e.symm q
    have hq0_prime : Prime q0 := (MulEquiv.prime_iff e.symm.toRingEquiv.toMulEquiv).mpr hq
    have hf_eq : e.symm ⟨fRat (algebraMap K L c) (f.map (algebraMap K L)), hmem⟩ =
        Polynomial.C (algebraMap K L c) * f.map (algebraMap K L) := by
      apply e.injective; rw [AlgEquiv.apply_symm_apply]; apply Subtype.ext
      change fRat (algebraMap K L c) (f.map (algebraMap K L)) = ((polyEquivP1A1Ring L _ : p1A1Ring L) : RatFunc L)
      rw [polyEquivP1A1Ring_coe, fRat_eq_algebraMap]
    have hdvd0 : q0 ^ 2 ∣ f.map (algebraMap K L) := by
      have h1 : q0 ^ 2 ∣ Polynomial.C (algebraMap K L c) * f.map (algebraMap K L) := by
        rw [← hf_eq]; simpa [q0] using map_dvd e.symm.toRingHom hdvd
      have hcL_unit : IsUnit (Polynomial.C (algebraMap K L c)) :=
        (isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr hc)).map Polynomial.C
      exact hcL_unit.dvd_mul_left.mp h1
    obtain ⟨g, hg⟩ := hdvd0
    have hderiv : q0 ∣ Polynomial.derivative (f.map (algebraMap K L)) := by
      rw [hg, Polynomial.derivative_mul, Polynomial.derivative_pow]
      refine dvd_add ?_ (dvd_mul_of_dvd_left (dvd_pow_self q0 two_ne_zero) _)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]) _) _) _
    have hcop : IsCoprime (f.map (algebraMap K L)) (Polynomial.derivative (f.map (algebraMap K L))) := hf_sep.map
    exact hq0_prime.not_isUnit (hcop.isUnit_of_dvd' ((dvd_pow_self q0 two_ne_zero).trans ⟨g, hg⟩) hderiv)
  exact quadExtSubalgebra_eq_integralClosure_of_squarefree (p1A1Ring L) h2_unit hmem hsqf x hx

/-- `∞`-chart case of `coverRing_loc_contains_integral`. -/
private lemma coverRing_loc_contains_integral_inf (hp : 2 < p)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    {ξ : CoverAmbientField L c f} (hξ_AiL : IsIntegral (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) ξ) :
    let R0 := rootProper f hR2
    let g : RatFunc L := (zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β R0)
    ξ.fst ∈ chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) ∧ ξ.snd / g ∈ chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) := by
  intro R0 g
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hz_ne : zInfCoord ϖ hϖ f hR2 ≠ 0 :=
    inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
  have hg_ne : g ≠ 0 := div_ne_zero (pow_ne_zero _ hz_ne) ((_root_.map_ne_zero _).mpr (S.β_ne R0))
  have hsq_eq : g ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) = denomInf ϖ hϖ f hR2 :=
    coverRingInf_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2
  have hdenom_ne : denomInf ϖ hϖ f hR2 ≠ 0 := by
    dsimp only [denomInf]
    rw [Finset.prod_congr rfl (fun r _ => one_sub_rootOffset_mul_zInf ϖ hϖ f hR2 r)]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => div_ne_zero (ratX_sub_ratC_ne_zero r) (ratX_sub_ratC_ne_zero _)
  let A0 : Subalgebra L (RatFunc L) := Algebra.adjoin L {zInfCoord ϖ hϖ f hR2}
  have hA0_le : A0 ≤ chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) :=
    Algebra.adjoin_le fun _ hy => by
      rw [Set.mem_singleton_iff.mp hy]
      exact le_subalgebraBaseChangeLoc _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hdenom_A0 : denomInf ϖ hϖ f hR2 ∈ A0 :=
    prod_mem fun _ _ => sub_mem (one_mem A0) (mul_mem (A0.algebraMap_mem _) (Algebra.subset_adjoin (Set.mem_singleton _)))
  have hloc_inf : let _ : Algebra A0 (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) := (Subalgebra.inclusion hA0_le).toAlgebra
      IsLocalization.Away (⟨denomInf ϖ hϖ f hR2, hdenom_A0⟩ : A0) (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) :=
    isLocalization_away_baseChangeLoc_adjoin_pair (R := normRingOfIntegers L) (L := L)
      (zInfCoord ϖ hϖ f hR2) (denomInf ϖ hϖ f hR2) hdenom_ne hdenom_A0
  have _ : IsIntegrallyClosed A0 := isIntegrallyClosed_adjoin_single (zInfCoord ϖ hϖ f hR2)
  have _ : IsIntegrallyClosed (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) :=
    isIntegrallyClosed_of_isLoc_away_subalgebra hA0_le ⟨denomInf ϖ hϖ f hR2, hdenom_A0⟩ hdenom_ne hloc_inf
  have _ : IsFractionRing A0 (RatFunc L) :=
    isFractionRing_adjoin_inv_affine (finsetCenter R0.1) ((ϖ : L) ^ clusterDepth ϖ hϖ f R0)
      (zpow_ne_zero _ hϖ_ne) (zInfCoord ϖ hϖ f hR2) rfl
  have _ : IsFractionRing (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) (RatFunc L) :=
    isFractionRing_of_subalgebra_le hA0_le
  have h2_L : (2 : L) ≠ 0 := by
    have h := norm_two_eq_one (p := p) hp L; intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hdenom_inv : (denomInf ϖ hϖ f hR2)⁻¹ ∈ chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩) :=
    le_subalgebraBaseChangeLoc _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact quadExt_rescale_mem_of_isIntegral h2_L (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
    hg_ne hdenom_ne (hA0_le hdenom_A0) hdenom_inv hsq_eq hξ_AiL

/-- `s^{sm}`-chart case of `coverRing_loc_contains_integral`. -/
private lemma coverRing_loc_contains_integral_sm (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (hR2 : 2 ≤ (polyRootSetIn L f).card) (s : ProperCluster L f)
    {ξ : CoverAmbientField L c f} (hξ_AiL : IsIntegral (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) ξ) :
    ξ.fst ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) ∧
      ξ.snd / (ratC (S.β s))⁻¹ ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) := by
  have hf_deg : 1 ≤ f.natDegree := by have := polyRootSetIn_card L hf_sep hf_splits; omega
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]; exact hf_deg)
  let h_s : p1A1Ring L := ∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s,
    (⟨ratX L, Algebra.subset_adjoin (Set.mem_singleton _)⟩ - algebraMap L (p1A1Ring L) r)
  have h_s_ne : (h_s : RatFunc L) ≠ 0 := by
    dsimp only [h_s]; rw [p1A1Ring_finsetProd_coe]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => ratX_sub_ratC_ne_zero r
  have hloc_sm := chartRingL_sm_isLoc_p1A1Ring ϖ hϖ f hR2 s
  obtain ⟨k, a, ha_int, ha_eq⟩ := exists_pow_mul_mem_integralClosure_of_away
    (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s) h_s h_s_ne hloc_sm hξ_AiL
  rw [quadExt_mul_algebraMap_pow] at ha_eq
  have ha_mem := mem_quadExt_p1A1Ring_of_isIntegral (p := p) c f hp hc hf_mon hf_sep hf_deg a ha_int
  have hinv_hs : (h_s : RatFunc L)⁻¹ ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) :=
    inv_mem_of_isLocalization_away (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s) h_s h_s_ne hloc_sm
  refine ⟨?_, ?_⟩
  · have ha1 : ξ.fst * (h_s : RatFunc L) ^ k = a.fst := congrArg QuadExt.fst ha_eq
    have hEq : ξ.fst = a.fst * ((h_s : RatFunc L)⁻¹) ^ k := by
      rw [← ha1, mul_assoc, ← mul_pow, mul_inv_cancel₀ h_s_ne, one_pow, mul_one]
    rw [hEq]; exact mul_mem (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s ha_mem.1) (pow_mem hinv_hs k)
  · have ha2 : ξ.snd * (h_s : RatFunc L) ^ k = a.snd := congrArg QuadExt.snd ha_eq
    have hEq : ξ.snd / (ratC (S.β s))⁻¹ = ratC (S.β s) * (a.snd * ((h_s : RatFunc L)⁻¹) ^ k) := by
      rw [div_inv_eq_mul, ← ha2, mul_assoc, ← mul_pow, mul_inv_cancel₀ h_s_ne, one_pow, mul_one, mul_comm]
    rw [hEq]
    exact mul_mem ((chartRingL ϖ hϖ f hR2 _).algebraMap_mem (S.β s))
      (mul_mem (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s ha_mem.2) (pow_mem hinv_hs k))

/-- `t^{an}`-chart case of `coverRing_loc_contains_integral`. -/
private lemma coverRing_loc_contains_integral_an (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (hR2 : 2 ≤ (polyRootSetIn L f).card) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {ξ : CoverAmbientField L c f} (hξ_AiL : IsIntegral (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) ξ) :
    let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
    let g : RatFunc L := (ratC γ * (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹
    ξ.fst ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) ∧
      ξ.snd / g ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) := by
  intro γ g
  have hf_deg : 1 ≤ f.natDegree := by have := polyRootSetIn_card L hf_sep hf_splits; omega
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]; exact hf_deg)
  let h_gen : p1A1Ring L := ∏ r ∈ polyRootSetIn L f,
    (⟨ratX L, Algebra.subset_adjoin (Set.mem_singleton _)⟩ - algebraMap L (p1A1Ring L) r)
  have h_gen_ne : (h_gen : RatFunc L) ≠ 0 := by
    dsimp only [h_gen]; rw [p1A1Ring_finsetProd_coe]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => ratX_sub_ratC_ne_zero r
  have hloc_an := chartRingL_an_isLoc_p1A1Ring ϖ hϖ f hR2 t
  obtain ⟨k, a, ha_int, ha_eq⟩ := exists_pow_mul_mem_integralClosure_of_away
    (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t) h_gen h_gen_ne hloc_an hξ_AiL
  rw [quadExt_mul_algebraMap_pow] at ha_eq
  have ha_mem := mem_quadExt_p1A1Ring_of_isIntegral (p := p) c f hp hc hf_mon hf_sep hf_deg a ha_int
  have hinv_hgen : (h_gen : RatFunc L)⁻¹ ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) :=
    inv_mem_of_isLocalization_away (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t) h_gen h_gen_ne hloc_an
  refine ⟨?_, ?_⟩
  · have ha1 : ξ.fst * (h_gen : RatFunc L) ^ k = a.fst := congrArg QuadExt.fst ha_eq
    have hEq : ξ.fst = a.fst * ((h_gen : RatFunc L)⁻¹) ^ k := by
      rw [← ha1, mul_assoc, ← mul_pow, mul_inv_cancel₀ h_gen_ne, one_pow, mul_one]
    rw [hEq]; exact mul_mem (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t ha_mem.1) (pow_mem hinv_hgen k)
  · have ha2 : ξ.snd * (h_gen : RatFunc L) ^ k = a.snd := congrArg QuadExt.snd ha_eq
    have hsnd_eq : ξ.snd = a.snd * ((h_gen : RatFunc L)⁻¹) ^ k := by
      rw [← ha2, mul_assoc, ← mul_pow, mul_inv_cancel₀ h_gen_ne, one_pow, mul_one]
    have hEq : ξ.snd / g = (ratC γ * (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2)) * (a.snd * ((h_gen : RatFunc L)⁻¹) ^ k) := by
      dsimp only [g]; rw [div_inv_eq_mul, hsnd_eq, mul_comm]
    rw [hEq]
    exact mul_mem (mul_mem ((chartRingL ϖ hϖ f hR2 _).algebraMap_mem γ)
        (pow_mem (le_subalgebraBaseChangeLoc _ (Algebra.subset_adjoin (Set.mem_insert _ _))) _))
      (mul_mem (p1A1Ring_le_chartRingL_an ϖ hϖ f hR2 t ha_mem.2) (pow_mem hinv_hgen k))

private lemma coverRingAn_fst_mem (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) {b : CoverAmbientField L c f}
    (hb : b ∈ coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t) :
    b.fst ∈ ringAn ϖ hϖ f t := by
  dsimp only [coverRingAn] at hb; split_ifs at hb <;> exact hb.1

private lemma coverRingInf_exists_pow_mul (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    {ξ : CoverAmbientField L c f} (h1 : ξ.fst ∈ chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
    (h2 : ξ.snd / ((zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β (rootProper f hR2))) ∈
      chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) :
    ∃ n : ℕ, (algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) ϖ) ^ n * ξ ∈
      coverRingInf (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 := by
  obtain ⟨n, hn1, hn2⟩ := exists_pow_mul_pair_of_baseChangeLoc
    (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ) (ringInf ϖ hϖ f hR2) h1 h2
  have hϖ_eq : algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) ϖ =
      ⟨algebraMap (normRingOfIntegers L) (RatFunc L) ϖ, 0⟩ :=
    algebraMap_valSubring_ratFunc_quadExt (normRingOfIntegers L) ϖ
  refine ⟨n, ?_⟩; rw [hϖ_eq, quadExt_mk_zero_pow_mul]; exact ⟨hn1, hn2⟩

private lemma coverRingSm_exists_pow_mul (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (hR2 : 2 ≤ (polyRootSetIn L f).card) (s : ProperCluster L f) {ξ : CoverAmbientField L c f}
    (h1 : ξ.fst ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)))
    (h2 : ξ.snd / (ratC (S.β s))⁻¹ ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) :
    ∃ n : ℕ, (algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) ϖ) ^ n * ξ ∈
      coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s := by
  obtain ⟨n, hn1, hn2⟩ := exists_pow_mul_pair_of_baseChangeLoc
    (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ) (ringSm ϖ hϖ f s) h1 h2
  have hϖ_eq : algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) ϖ =
      ⟨algebraMap (normRingOfIntegers L) (RatFunc L) ϖ, 0⟩ :=
    algebraMap_valSubring_ratFunc_quadExt (normRingOfIntegers L) ϖ
  refine ⟨n, ?_⟩; rw [hϖ_eq, quadExt_mk_zero_pow_mul]; exact ⟨hn1, hn2⟩

private lemma coverRingAn_exists_pow_mul (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (hR2 : 2 ≤ (polyRootSetIn L f).card) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {ξ : CoverAmbientField L c f} (h1 : ξ.fst ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)))
    (h2 : ξ.snd / ((ratC (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose *
      (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹) ∈ chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) :
    ∃ n : ℕ, (algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) ϖ) ^ n * ξ ∈
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := by
  obtain ⟨n, hn1, hn2⟩ := exists_pow_mul_pair_of_baseChangeLoc
    (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ) (ringAn ϖ hϖ f t) h1 h2
  have hϖ_eq : algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) ϖ =
      ⟨algebraMap (normRingOfIntegers L) (RatFunc L) ϖ, 0⟩ :=
    algebraMap_valSubring_ratFunc_quadExt (normRingOfIntegers L) ϖ
  refine ⟨n, ?_⟩; rw [hϖ_eq, quadExt_mk_zero_pow_mul]
  dsimp only [coverRingAn]; split_ifs
  · exact ⟨hn1, hn2⟩
  · exact ⟨hn1, mem_span_pair_one_of_mem _ _ hn2⟩

/-- Every `x ∈ CoverAmbientField L c f` integral over `chartRingL i` has `ϖ^n * x ∈ coverRing S i` for some `n`. -/
lemma coverRing_loc_contains_integral (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) :
    let B := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
    ∀ ξ : CoverAmbientField L c f, IsIntegral B ξ →
      ∃ n : ℕ, (algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) ϖ) ^ n * ξ ∈ B := by
  intro B ξ hξ
  rcases i with ⟨⟨⟩⟩ | s | t
  · have hξ_AiL : IsIntegral (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩)) ξ :=
      isIntegral_quadExt_of_fst_mem (chartRingL ϖ hϖ f hR2 (Sum.inl ⟨()⟩))
        (fun b => le_subalgebraBaseChangeLoc _ b.2.1) hξ
    obtain ⟨h1, h2⟩ := coverRing_loc_contains_integral_inf (p := p) ϖ hϖ c f hp S hf_mon hf_sep hf_even hf_splits hR2 hξ_AiL
    exact coverRingInf_exists_pow_mul (p := p) ϖ hϖ c f S hf_mon hf_sep hf_even hf_splits hR2 h1 h2
  · have hξ_AiL : IsIntegral (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) ξ :=
      isIntegral_quadExt_of_fst_mem (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s)))
        (fun b => le_subalgebraBaseChangeLoc _ b.2.1) hξ
    obtain ⟨h1, h2⟩ := coverRing_loc_contains_integral_sm (p := p) ϖ hϖ c f hp hc S hf_mon hf_sep hf_splits hR2 s hξ_AiL
    exact coverRingSm_exists_pow_mul (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits hR2 s h1 h2
  · have hξ_AiL : IsIntegral (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t))) ξ :=
      isIntegral_quadExt_of_fst_mem (chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inr t)))
        (fun b => le_subalgebraBaseChangeLoc _
          (coverRingAn_fst_mem (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t b.2)) hξ
    obtain ⟨h1, h2⟩ := coverRing_loc_contains_integral_an (p := p) ϖ hϖ c f hp hc S hf_mon hf_sep hf_splits hR2 t hξ_AiL
    exact coverRingAn_exists_pow_mul (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits hR2 t h1 h2

/-- **Main Normality Theorem**: every `coverRing S i` equals the full integral closure of
`chartRing i` inside `CoverAmbientField L c f`. -/
theorem coverRing_eq_integralClosure (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) :
    coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i =
      (integralClosure (chartRing ϖ hϖ f hR2 i) (CoverAmbientField L c f)).restrictScalars
        (normRingOfIntegers L) := by
  have hf_deg : 1 ≤ f.natDegree := by have := polyRootSetIn_card L hf_sep hf_splits; omega
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]; exact hf_deg)
  let B := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  let _ : Algebra (chartRing ϖ hϖ f hR2 i) B :=
    (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).toAlgebra
  have _ : Algebra.IsIntegral (chartRing ϖ hϖ f hR2 i) B :=
    have _ := coverRing_finite (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
    inferInstance
  have hϖ_ne : algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) ϖ ≠ 0 := fun h0 =>
    hϖ.ne_zero (Subtype.ext (RatFunc.C_injective ((congrArg QuadExt.fst h0).trans (map_zero _).symm)))
  have hred_quot := coverRing_reduced_mod_varpi (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  refine le_antisymm ?_ ?_
  · intro x hx
    exact isIntegral_of_ringHom_pair (RingHom.id (chartRing ϖ hϖ f hR2 i)) (Subalgebra.val B).toRingHom
      (fun _ => QuadExt.ext rfl rfl) (Algebra.IsIntegral.isIntegral (R := chartRing ϖ hϖ f hR2 i) (⟨x, hx⟩ : B))
  · intro ξ hξ
    have hξB : IsIntegral B ξ :=
      isIntegral_of_ringHom (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
        (fun _ => rfl) hξ
    exact mem_subalgebra_of_isIntegral_of_reduced_quot hϖ_ne B
      (coverRing_loc_contains_integral (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
      (dvd_of_sq_dvd_of_isReduced_quot hred_quot) hξB

/-- Every `coverRing S i` is integrally closed. -/
lemma coverRing_isIntegrallyClosed (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i : ChartIdx L f) :
    IsIntegrallyClosed (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) := by
  have hf_deg : 1 ≤ f.natDegree := by have := polyRootSetIn_card L hf_sep hf_splits; omega
  have hnsq : ¬ IsSquare (fRat (algebraMap K L c) (f.map (algebraMap K L))) :=
    not_isSquare_fRat ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]; exact hf_deg)
  let _ : Field (CoverAmbientField L c f) := quadExtField hnsq
  let B := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  have hϖ_ne : algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) ϖ ≠ 0 := fun h0 =>
    hϖ.ne_zero (Subtype.ext (RatFunc.C_injective ((congrArg QuadExt.fst h0).trans (map_zero _).symm)))
  have hex_g : ∃ g : RatFunc L, g ≠ 0 ∧ (⟨0, g⟩ : CoverAmbientField L c f) ∈ B := by
    have hϖ_ne' : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    rcases i with _ | s | t
    · let R0 := rootProper f hR2
      have hz_ne : zInfCoord ϖ hϖ f hR2 ≠ 0 :=
        inv_ne_zero (div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne')))
      have hg_ne : (zInfCoord ϖ hϖ f hR2) ^ (f.natDegree / 2) / ratC (S.β R0) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ hz_ne) ((_root_.map_ne_zero _).mpr (S.β_ne R0))
      exact ⟨_, hg_ne, zero_mem _, by rw [div_self hg_ne]; exact one_mem _⟩
    · have hg_ne : (ratC (S.β s))⁻¹ ≠ 0 := inv_ne_zero ((_root_.map_ne_zero _).mpr (S.β_ne s))
      exact ⟨_, hg_ne, zero_mem _, by rw [div_self hg_ne]; exact one_mem _⟩
    · let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
      have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
      have hu_ne : uCoord ϖ hϖ f t ≠ 0 := div_ne_zero (ratX_sub_ratC_ne_zero _) ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne'))
      let g : RatFunc L := (ratC γ * (uCoord ϖ hϖ f t) ^ (t.1.1.card / 2))⁻¹
      have hg_ne : g ≠ 0 := inv_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hγ_ne) (pow_ne_zero _ hu_ne))
      refine ⟨g, hg_ne, ?_⟩
      dsimp only [B, coverRing, coverRingAn]
      split_ifs
      · exact ⟨zero_mem _, by rw [div_self hg_ne]; exact one_mem _⟩
      · exact ⟨zero_mem _, by rw [div_self hg_ne]; exact Submodule.subset_span (Set.mem_insert _ _)⟩
  have _ : IsFractionRing B (CoverAmbientField L c f) :=
    isFractionRing_quadExt_of_subalgebra hnsq (chartRing ϖ hϖ f hR2 i) B
      (fun a => (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i a).2)
      (chartRing_ratFunc_div_surj ϖ hϖ f hR2 i) hex_g
  exact isIntegrallyClosed_of_reduced_quot_of_isFractionRing hϖ_ne B
    (coverRing_loc_contains_integral (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)
    (coverRing_reduced_mod_varpi (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i)

/-- Galois invariance of `coverRing S i`: immediate from `coverRing_eq_integralClosure` + `chartRing_galois_iff`. -/
lemma coverRing_galois_iff (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : L ≃ₐ[K] L) (i : ChartIdx L f) (x : CoverAmbientField L c f) :
    x ∈ coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (chartIdxEquiv f σ i) ↔
      galQuadExt c f σ⁻¹ x ∈ coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i := by
  rw [coverRing_eq_integralClosure (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 _,
    coverRing_eq_integralClosure (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 _]
  change IsIntegral (chartRing ϖ hϖ f hR2 (chartIdxEquiv f σ i)) x ↔
    IsIntegral (chartRing ϖ hϖ f hR2 i) (galQuadExt c f σ⁻¹ x)
  let eA : chartRing ϖ hϖ f hR2 (chartIdxEquiv f σ i) ≃+* chartRing ϖ hϖ f hR2 i :=
    { toFun := fun a => ⟨galRatFunc σ⁻¹ a.1, (chartRing_galois_iff ϖ hϖ f hR2 σ i a.1).mp a.2⟩
      invFun := fun b => ⟨galRatFunc σ b.1, (chartRing_galois_iff ϖ hϖ f hR2 σ i (galRatFunc σ b.1)).mpr (by
        have h : galRatFunc σ⁻¹ (galRatFunc σ b.1) = b.1 := by
          change ((galRatFunc σ).trans (galRatFunc σ⁻¹)) b.1 = b.1
          rw [← galRatFunc_mul, inv_mul_cancel, galRatFunc_one]; rfl
        rw [h]; exact b.2)⟩
      left_inv := fun a => Subtype.ext (by
        change ((galRatFunc σ⁻¹).trans (galRatFunc σ)) a.1 = a.1
        rw [← galRatFunc_mul, mul_inv_cancel, galRatFunc_one]; rfl)
      right_inv := fun b => Subtype.ext (by
        change ((galRatFunc σ).trans (galRatFunc σ⁻¹)) b.1 = b.1
        rw [← galRatFunc_mul, inv_mul_cancel, galRatFunc_one]; rfl)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  constructor
  · exact isIntegral_of_ringHom_pair eA.toRingHom (galQuadExt c f σ⁻¹).toRingHom
      (fun a => galQuadExt_algebraMap_ratFunc c f σ⁻¹ a.1)
  · intro hx
    have hinv_x : galQuadExt c f σ (galQuadExt c f σ⁻¹ x) = x := by
      change ((galQuadExt c f σ⁻¹).trans (galQuadExt c f σ)) x = x
      rw [← galQuadExt_mul, mul_inv_cancel, galQuadExt_one]; rfl
    rw [← hinv_x]
    exact isIntegral_of_ringHom_pair eA.symm.toRingHom (galQuadExt c f σ).toRingHom
      (fun b => galQuadExt_algebraMap_ratFunc c f σ b.1) hx

/-- Pairwise overlap localization for `coverRing S i`: `coverRing S i ⊔ coverRing S j` is
`IsLocalization.Away` of `coverRing S i` at the exact same element `clusterModelGlueData.loc i j`. -/
lemma coverRing_sup_isLoc (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (i j : ChartIdx L f) :
    let B := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let h := (clusterModelGlueData ϖ hϖ f hR2).loc i j
    let hB : B i := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i h
    let _ : Algebra (B i) (B i ⊔ B j : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f)) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away hB (B i ⊔ B j : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f)) := by
  intro B h hB _
  have hf_deg : 1 ≤ f.natDegree := by have := polyRootSetIn_card L hf_sep hf_splits; omega
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]; exact hf_deg)
  let A := chartRing ϖ hϖ f hR2
  let D := clusterModelGlueData ϖ hϖ f hR2
  let hA : A i := h
  have hloc_ij : let _ : Algebra (A i) (A i ⊔ A j : Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
      IsLocalization.Away hA (A i ⊔ A j : Subalgebra (normRingOfIntegers L) (RatFunc L)) := D.isLoc i j
  have hh_ne : (hA : RatFunc L) ≠ 0 := ne_zero_of_isLocalization_away le_sup_left hA hloc_ij
  have hB_ne : (hB : CoverAmbientField L c f) ≠ 0 := fun h0 => hh_ne (congrArg QuadExt.fst h0)
  have hinv_Aij : (hA : RatFunc L)⁻¹ ∈ (A i ⊔ A j : Subalgebra (normRingOfIntegers L) (RatFunc L)) :=
    inv_mem_of_isLocalization_away le_sup_left hA hh_ne hloc_ij
  have hAij_le : ∀ z : RatFunc L, z ∈ (A i ⊔ A j : Subalgebra (normRingOfIntegers L) (RatFunc L)) →
      algebraMap (RatFunc L) (CoverAmbientField L c f) z ∈ (B i ⊔ B j : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f)) := fun z hz => by
    let S' : Subalgebra (normRingOfIntegers L) (RatFunc L) :=
      (B i ⊔ B j : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f)).comap
        (IsScalarTower.toAlgHom (normRingOfIntegers L) (RatFunc L) (CoverAmbientField L c f))
    exact (sup_le
      (fun a ha => (le_sup_left : B i ≤ B i ⊔ B j)
        (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i ⟨a, ha⟩).2)
      (fun a ha => (le_sup_right : B j ≤ B i ⊔ B j)
        (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 j ⟨a, ha⟩).2) :
      (A i ⊔ A j : Subalgebra (normRingOfIntegers L) (RatFunc L)) ≤ S') hz
  have hinv_sup : (hB : CoverAmbientField L c f)⁻¹ ∈ (B i ⊔ B j : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f)) := by
    have hEq : (hB : CoverAmbientField L c f)⁻¹ = algebraMap (RatFunc L) (CoverAmbientField L c f) (hA : RatFunc L)⁻¹ := by
      rw [map_inv₀]; rfl
    rw [hEq]; exact hAij_le _ hinv_Aij
  let B_ij : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f) :=
    (integralClosure (A i ⊔ A j : Subalgebra (normRingOfIntegers L) (RatFunc L))
      (CoverAmbientField L c f)).restrictScalars (normRingOfIntegers L)
  have hBi_eq : B i = (integralClosure (A i) (CoverAmbientField L c f)).restrictScalars (normRingOfIntegers L) :=
    coverRing_eq_integralClosure (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  have hBj_eq : B j = (integralClosure (A j) (CoverAmbientField L c f)).restrictScalars (normRingOfIntegers L) :=
    coverRing_eq_integralClosure (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 j
  have hclear : ∀ x ∈ B_ij, ∃ (n : ℕ) (a : CoverAmbientField L c f), a ∈ B i ∧
      x = a * ((hB : CoverAmbientField L c f)⁻¹) ^ n := fun x hx => by
    obtain ⟨n, a, ha_int, ha'⟩ := exists_pow_mul_mem_integralClosure_of_away
      (R := normRingOfIntegers L) (F := RatFunc L) (K := CoverAmbientField L c f)
      (A := A i) (A' := A i ⊔ A j) le_sup_left hA hh_ne hloc_ij hx
    have hA_K_ne : algebraMap (RatFunc L) (CoverAmbientField L c f) (hA : RatFunc L) ≠ 0 :=
      fun h0 => hh_ne (congrArg QuadExt.fst h0)
    refine ⟨n, a, hBi_eq.symm ▸ ha_int, ?_⟩
    change x = a * ((algebraMap (RatFunc L) (CoverAmbientField L c f) (hA : RatFunc L))⁻¹) ^ n
    rw [← ha', mul_assoc, ← mul_pow, mul_inv_cancel₀ hA_K_ne, one_pow, mul_one]
  have hsup_eq : (B i ⊔ B j : Subalgebra (normRingOfIntegers L) (CoverAmbientField L c f)) = B_ij := by
    refine le_antisymm (sup_le ?_ ?_) (fun x hx => ?_)
    · rw [hBi_eq]; exact fun _ hx => isIntegral_of_ringHom (Subalgebra.inclusion le_sup_left).toRingHom (fun _ => rfl) hx
    · rw [hBj_eq]; exact fun _ hx => isIntegral_of_ringHom (Subalgebra.inclusion le_sup_right).toRingHom (fun _ => rfl) hx
    · obtain ⟨n, a, haB, hx_eq⟩ := hclear x hx
      rw [hx_eq]; exact mul_mem ((le_sup_left : B i ≤ B i ⊔ B j) haB) (pow_mem hinv_sup n)
  refine isLocalization_away_of_adjoin_inv le_sup_left hB hB_ne hinv_sup ?_
  let T : Subalgebra (B i) (CoverAmbientField L c f) :=
    Algebra.adjoin (B i) ({(hB : CoverAmbientField L c f)⁻¹} : Set (CoverAmbientField L c f))
  intro x hx; rw [hsup_eq] at hx
  obtain ⟨n, a, haB, hx_eq⟩ := hclear x hx
  change x ∈ T; rw [hx_eq]
  exact mul_mem (T.algebraMap_mem ⟨a, haB⟩) (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) n)

end CoverNormality

end SimplyBranched.Conductors.DDMM
