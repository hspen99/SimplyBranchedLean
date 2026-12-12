/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticQuadExt
public import SimplyBranched.Conductors.DDMM.ClusterChartRings
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Field Structure, Reducedness, Normality, and Galois Action on `QuadExt`

Provides the concrete algebraic toolkit for quadratic covers inside `QuadExt (RatFunc F) (fRat c f)`:
1. `fRat c f : RatFunc F` and `not_isSquare_fRat` (for `2 ≠ 0`, `c ≠ 0`, monic separable `f`, `1 ≤ deg f`).
2. `quadExtField`: `Field (QuadExt K h)` whenever `¬ IsSquare h`.
3. `quadExt_isReduced_of_domain`: 6-line proof that `QuadExt A h` is reduced for any domain `A`
   with `(2 : A) ≠ 0` and `h ≠ 0`.
4. `quadExt_mem_of_isIntegral_squarefree`: for a localization `A` of `F[X]` (a PID with `2 ≠ 0`)
   and squarefree `g ∈ A`, every `x ∈ QuadExt (RatFunc F) g` integral over `A` lies in `QuadExt A g`!
5. `galQuadExt`: explicit Galois automorphism `⟨a, b⟩ ↦ ⟨galRatFunc σ a, galRatFunc σ b⟩` of
   `QuadExt (RatFunc L) (fRat c_L f_L)`.
6. `integralClosure_away_isLoc`: integral closure commutes with principal localization `A[h⁻¹]`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Polynomial Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u v w

section QuadExtGeneral

/-- Field structure on `QuadExt K h` when `K` is a field and `h` is not a square in `K`. -/
@[instance_reducible]
def quadExtField {K : Type u} [Field K] {h : K} (hh : ¬ IsSquare h) : Field (QuadExt K h) where
  __ := instCommRingQuadExt (A := K) (h := h)
  exists_pair_ne := ⟨0, 1, fun h01 => zero_ne_one (congrArg QuadExt.fst h01)⟩
  inv x :=
    if x.fst = 0 ∧ x.snd = 0 then 0
    else
      let d := x.fst ^ 2 - h * x.snd ^ 2
      ⟨x.fst / d, -x.snd / d⟩
  inv_zero := by simp
  mul_inv_cancel x hx := by
    have hne : ¬ (x.fst = 0 ∧ x.snd = 0) := fun ⟨h1, h2⟩ => hx (QuadExt.ext h1 h2)
    have hd : x.fst ^ 2 - h * x.snd ^ 2 ≠ 0 := by
      intro hd0
      by_cases hb : x.snd = 0
      · rw [hb, zero_pow two_ne_zero, mul_zero, sub_zero] at hd0
        exact hne ⟨sq_eq_zero_iff.mp hd0, hb⟩
      · apply hh
        refine ⟨x.fst / x.snd, ?_⟩
        have h1 : x.fst ^ 2 = h * x.snd ^ 2 := sub_eq_zero.mp hd0
        rw [div_mul_div_comm, ← sq, ← sq, h1, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)]
    dsimp only; rw [ite_eq_right hne]
    ext
    · change x.fst * (x.fst / (x.fst ^ 2 - h * x.snd ^ 2)) +
        h * x.snd * (-x.snd / (x.fst ^ 2 - h * x.snd ^ 2)) = 1
      field_simp [hd]; ring
    · change x.fst * (-x.snd / (x.fst ^ 2 - h * x.snd ^ 2)) +
        x.snd * (x.fst / (x.fst ^ 2 - h * x.snd ^ 2)) = 0
      field_simp [hd]; ring
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- `QuadExt A h` is reduced whenever `A` is an integral domain with `2 ≠ 0` and `h ≠ 0`. -/
lemma quadExt_isReduced_of_domain {A : Type u} [CommRing A] [IsDomain A]
    (h2 : (2 : A) ≠ 0) {h : A} (hh : h ≠ 0) : IsReduced (QuadExt A h) := by
  rw [isReduced_iff_pow_one_lt 2 Nat.one_lt_two]
  intro x hx
  have hfst : x.fst ^ 2 + h * x.snd ^ 2 = 0 := by
    have h1 := congrArg QuadExt.fst hx
    simpa [sq, mul_assoc] using h1
  have hsnd : 2 * (x.fst * x.snd) = 0 := by
    have h1 := congrArg QuadExt.snd hx
    have h2' : x.fst * x.snd + x.snd * x.fst = 0 := by simpa [sq] using h1
    rw [show x.fst * x.snd + x.snd * x.fst = 2 * (x.fst * x.snd) by ring] at h2'
    exact h2'
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsnd).resolve_left h2) with ha | hb
  · rw [ha, zero_pow two_ne_zero, zero_add] at hfst
    exact QuadExt.ext ha (sq_eq_zero_iff.mp ((mul_eq_zero.mp hfst).resolve_left hh))
  · rw [hb, zero_pow two_ne_zero, mul_zero, add_zero] at hfst
    exact QuadExt.ext (sq_eq_zero_iff.mp hfst) hb

/-- Map `QuadExt A h →+* QuadExt B (φ h)` induced by a ring hom `φ : A →+* B`. -/
def quadExtMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (h : A) :
    QuadExt A h →+* QuadExt B (φ h) where
  toFun x := ⟨φ x.fst, φ x.snd⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_add, map_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [map_add]

lemma quadExtMap_injective {A B : Type u} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Function.Injective φ) (h : A) : Function.Injective (quadExtMap φ h) := fun _ _ hxy =>
  QuadExt.ext (hφ (congrArg QuadExt.fst hxy)) (hφ (congrArg QuadExt.snd hxy))

/-- Ring equivalence `QuadExt A h ≃+* QuadExt B (e h)` induced by `e : A ≃+* B`. -/
def quadExtEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (h : A) :
    QuadExt A h ≃+* QuadExt B (e h) where
  toFun x := ⟨e x.fst, e x.snd⟩
  invFun y := ⟨e.symm y.fst, e.symm y.snd⟩
  left_inv x := QuadExt.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  right_inv y := QuadExt.ext (e.apply_symm_apply _) (e.apply_symm_apply _)
  map_mul' x y := by ext <;> simp [map_add, map_mul]
  map_add' x y := by ext <;> simp [map_add]

/-- Ring equivalence `QuadExt A h₁ ≃+* QuadExt A h₂` when `h₁ = h₂`. -/
def quadExtCongr {A : Type u} [CommRing A] {h₁ h₂ : A} (heq : h₁ = h₂) :
    QuadExt A h₁ ≃+* QuadExt A h₂ :=
  heq ▸ RingEquiv.refl (QuadExt A h₁)

@[simp] lemma quadExtCongr_fst {A : Type u} [CommRing A] {h₁ h₂ : A} (heq : h₁ = h₂)
    (x : QuadExt A h₁) : (quadExtCongr heq x).fst = x.fst := by
  subst heq; rfl

@[simp] lemma quadExtCongr_snd {A : Type u} [CommRing A] {h₁ h₂ : A} (heq : h₁ = h₂)
    (x : QuadExt A h₁) : (quadExtCongr heq x).snd = x.snd := by
  subst heq; rfl

/-- Rescaling equivalence `QuadExt A h ≃+* QuadExt A (u^2 * h)` for a unit `u : Aˣ`,
sending `⟨a, b⟩ ↦ ⟨a, b * u⁻¹⟩` (so `y_2 = u * y_1` satisfies `y_2^2 = u^2 * h`). -/
def quadExtRescale {A : Type u} [CommRing A] (h : A) (u : Aˣ) :
    QuadExt A h ≃+* QuadExt A ((u : A) ^ 2 * h) where
  toFun x := ⟨x.fst, x.snd * (u⁻¹ : Aˣ)⟩
  invFun y := ⟨y.fst, y.snd * (u : A)⟩
  left_inv x := QuadExt.ext rfl (by dsimp only; rw [mul_assoc, Units.inv_mul, mul_one])
  right_inv y := QuadExt.ext rfl (by dsimp only; rw [mul_assoc, Units.mul_inv, mul_one])
  map_mul' x y := by
    ext
    · change x.fst * y.fst + h * x.snd * y.snd =
        x.fst * y.fst + (u : A) ^ 2 * h * (x.snd * (u⁻¹ : Aˣ)) * (y.snd * (u⁻¹ : Aˣ))
      have hu : (u : A) ^ 2 * ((u⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A) = 1 := by
        calc (u : A) ^ 2 * ((u⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)
            = ((u : A) * ((u⁻¹ : Aˣ) : A)) * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by ring
          _ = 1 * 1 := by rw [Units.mul_inv]
          _ = 1 := one_mul 1
      calc x.fst * y.fst + h * x.snd * y.snd
          = x.fst * y.fst + 1 * (h * x.snd * y.snd) := by ring
        _ = x.fst * y.fst + ((u : A) ^ 2 * ((u⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) * (h * x.snd * y.snd) := by rw [hu]
        _ = _ := by ring
    · change (x.fst * y.snd + x.snd * y.fst) * (u⁻¹ : Aˣ) =
        x.fst * (y.snd * (u⁻¹ : Aˣ)) + x.snd * (u⁻¹ : Aˣ) * y.fst
      ring
  map_add' x y := by ext <;> simp [add_mul]

/-- Base `R`-algebra structure on `QuadExt A h` induced by `[Algebra R A]` (priority strictly
below `instAlgebraQuadExt` and `Ring.toIntAlgebra`). -/
instance (priority := 50) instAlgebraQuadExtBase {R : Type v} {A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] {h : A} : Algebra R (QuadExt A h) :=
  ((quadExtBaseMap h).comp (algebraMap R A)).toAlgebra

@[simp] lemma quadExt_algebraMap_base_fst {R : Type v} {A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] {h : A} (r : R) :
    (algebraMap R (QuadExt A h) r).fst = algebraMap R A r := rfl

@[simp] lemma quadExt_algebraMap_base_snd {R : Type v} {A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] {h : A} (r : R) :
    (algebraMap R (QuadExt A h) r).snd = 0 := rfl

instance (priority := 50) instIsScalarTowerQuadExtBase {R : Type v} {A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] {h : A} :
    IsScalarTower R A (QuadExt A h) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance (priority := 40) instIsScalarTowerQuadExt {R : Type v} {S : Type w} {A : Type u}
    [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A] {h : A} :
    IsScalarTower R S (QuadExt A h) :=
  IsScalarTower.of_algebraMap_eq fun r =>
    QuadExt.ext (IsScalarTower.algebraMap_apply R S A r) rfl

/-- The subalgebra of `QuadExt F h` consisting of pairs with both coordinates in a subalgebra `A ≤ F`. -/
def quadExtSubalgebra {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    (A : Subalgebra R F) {h : F} (hh : h ∈ A) :
    Subalgebra R (QuadExt F h) where
  carrier := { x | x.fst ∈ A ∧ x.snd ∈ A }
  mul_mem' := fun {_ _} hx hy => ⟨add_mem (mul_mem hx.1 hy.1) (mul_mem (mul_mem hh hx.2) hy.2),
    add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)⟩
  one_mem' := ⟨one_mem A, zero_mem A⟩
  add_mem' := fun {_ _} hx hy => ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem A, zero_mem A⟩
  algebraMap_mem' r := ⟨A.algebraMap_mem r, zero_mem A⟩

/-- Ring isomorphism `QuadExt A ⟨h, hh⟩ ≃+* quadExtSubalgebra A hh`. -/
def quadExtEquivSubalgebra {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    (A : Subalgebra R F) {h : F} (hh : h ∈ A) :
    QuadExt A ⟨h, hh⟩ ≃+* quadExtSubalgebra A hh where
  toFun x := ⟨⟨x.fst.1, x.snd.1⟩, x.fst.2, x.snd.2⟩
  invFun y := ⟨⟨y.1.fst, y.2.1⟩, ⟨y.1.snd, y.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Any element `x = ⟨a, b⟩ ∈ QuadExt F h` integral over a subalgebra `A ≤ F` satisfies
`2 * a ∈ integralClosure A F` and `a^2 - h * b^2 ∈ integralClosure A F`. -/
lemma quadExt_trace_norm_isIntegral {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    (A : Subalgebra R F) {h : F} (_hh : h ∈ A) {x : QuadExt F h}
    (hx : IsIntegral A x) :
    IsIntegral A (2 * x.fst) ∧ IsIntegral A (x.fst ^ 2 - h * x.snd ^ 2) := by
  let σ : QuadExt F h ≃ₐ[A] QuadExt F h :=
    { (quadExtConj h).toRingEquiv with
      commutes' := fun _ => QuadExt.ext rfl neg_zero }
  have hconj : IsIntegral A (quadExtConj h x) := by
    obtain ⟨p, hp, hev⟩ := hx
    refine ⟨p, hp, ?_⟩
    have h1 : σ.toAlgHom (Polynomial.aeval x p) = 0 := by rw [Polynomial.aeval_def, hev, map_zero]
    rw [← Polynomial.aeval_algHom_apply] at h1
    exact h1
  have hsum : IsIntegral A (x + quadExtConj h x) := hx.add hconj
  have hprod : IsIntegral A (x * quadExtConj h x) := hx.mul hconj
  have hinj : Function.Injective (algebraMap F (QuadExt F h)) := fun _ _ hab => congrArg QuadExt.fst hab
  have h1 : x + quadExtConj h x = algebraMap F (QuadExt F h) (2 * x.fst) := by
    ext
    · change x.fst + x.fst = 2 * x.fst; ring
    · change x.snd + -x.snd = 0; ring
  have h2 : x * quadExtConj h x = algebraMap F (QuadExt F h) (x.fst ^ 2 - h * x.snd ^ 2) := by
    ext
    · change x.fst * x.fst + h * x.snd * -x.snd = x.fst ^ 2 - h * x.snd ^ 2; ring
    · change x.fst * -x.snd + x.snd * x.fst = 0; ring
  rw [h1] at hsum; rw [h2] at hprod
  have hcomp : (algebraMap F (QuadExt F h)).comp (algebraMap A F) = algebraMap A (QuadExt F h) :=
    RingHom.ext fun _ => rfl
  constructor
  · obtain ⟨p, hp, hev⟩ := hsum
    refine ⟨p, hp, hinj ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, hcomp]
    exact hev
  · obtain ⟨p, hp, hev⟩ := hprod
    refine ⟨p, hp, hinj ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, hcomp]
    exact hev

/-- If `A ≤ F` is a PID (with `F = FractionRing A`, `2 ∈ Aˣ`) and `h ∈ A` is squarefree,
then `quadExtSubalgebra A hh` is integrally closed in `QuadExt F h`. -/
lemma quadExtSubalgebra_eq_integralClosure_of_squarefree {R F : Type u} [CommRing R] [Field F]
    [Algebra R F] (A : Subalgebra R F) [IsPrincipalIdealRing A] [IsFractionRing A F]
    (h2 : IsUnit (2 : A)) {h : F} (hh : h ∈ A)
    (hsqf : ∀ p : A, Prime p → ¬ p ^ 2 ∣ (⟨h, hh⟩ : A)) :
    ∀ x : QuadExt F h, IsIntegral A x → x ∈ quadExtSubalgebra A hh := by
  intro x hx
  obtain ⟨htr, hnm⟩ := quadExt_trace_norm_isIntegral A hh hx
  have hIC : IsIntegrallyClosed A := inferInstance
  obtain ⟨a2, ha2⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := F)).mp htr
  obtain ⟨u2, hu2⟩ := h2
  have ha_mem : x.fst ∈ A := by
    have hEq : x.fst = (a2 * (u2⁻¹ : Aˣ) : A) := by
      have h1 : (2 : F) * x.fst = (a2 : F) := ha2.symm
      have h2' : (((u2⁻¹ : Aˣ) : A) : F) * (2 : F) = 1 := by
        have hmul : ((u2⁻¹ : Aˣ) : A) * (2 : A) = 1 := by rw [← hu2]; exact u2.inv_mul
        have := congrArg A.val hmul
        simpa only [map_mul, _root_.map_ofNat, map_one, Subalgebra.val_apply] using this
      calc x.fst = ((((u2⁻¹ : Aˣ) : A) : F) * (2 : F)) * x.fst := by rw [h2', one_mul]
        _ = (((u2⁻¹ : Aˣ) : A) : F) * ((2 : F) * x.fst) := by ring
        _ = (((u2⁻¹ : Aˣ) : A) : F) * (a2 : F) := by rw [h1]
        _ = _ := by push_cast; ring
    rw [hEq]; exact (a2 * (u2⁻¹ : Aˣ) : A).2
  obtain ⟨nm, hnm_eq⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := F)).mp hnm
  have hhb2_mem : h * x.snd ^ 2 ∈ A := by
    have hEq : h * x.snd ^ 2 = x.fst ^ 2 - (nm : F) := by
      have : (nm : F) = x.fst ^ 2 - h * x.snd ^ 2 := hnm_eq
      rw [this]; ring
    rw [hEq]; exact sub_mem (pow_mem ha_mem 2) nm.2
  have hb_mem : x.snd ∈ A := by
    obtain ⟨r, s, hs0, hbs⟩ := IsFractionRing.div_surjective (A := A) x.snd
    have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs0
    by_cases hr0 : r = 0
    · rw [← hbs, hr0, map_zero, zero_div]; exact zero_mem A
    · suffices hdvd : s ∣ r by
        obtain ⟨q, rfl⟩ := hdvd
        have hsF : algebraMap A F s ≠ 0 := fun h0 => hs_ne (Subtype.ext h0)
        rw [← hbs, map_mul, mul_div_cancel_left₀ _ hsF]; exact q.2
      have hrel : (⟨h, hh⟩ : A) * r ^ 2 = ⟨h * x.snd ^ 2, hhb2_mem⟩ * s ^ 2 := by
        apply Subtype.ext
        have hsF : algebraMap A F s ≠ 0 := fun h0 => hs_ne (Subtype.ext h0)
        change h * (algebraMap A F r) ^ 2 = (h * x.snd ^ 2) * (algebraMap A F s) ^ 2
        rw [← hbs, div_pow]; field_simp [hsF]
      have hdvd_sq : s ^ 2 ∣ (⟨h, hh⟩ : A) * r ^ 2 := ⟨⟨h * x.snd ^ 2, hhb2_mem⟩, by rw [hrel, mul_comm]⟩
      let I : Ideal A := Ideal.span ({r, s} : Set A)
      let g : A := Submodule.IsPrincipal.generator I
      have hI : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
      have hgr : g ∣ r := Ideal.mem_span_singleton.mp (hI ▸ Ideal.subset_span (Set.mem_insert r {s}))
      have hgs : g ∣ s := Ideal.mem_span_singleton.mp (hI ▸ Ideal.subset_span (Set.mem_insert_of_mem r (Set.mem_singleton s)))
      obtain ⟨r', hr'⟩ := hgr
      obtain ⟨s', hs'⟩ := hgs
      have hg0 : g ≠ 0 := fun h0 => hs_ne (by rw [hs', h0, zero_mul])
      have hcop : IsCoprime r' s' := by
        have hgI : g ∈ Ideal.span ({r, s} : Set A) := by
          change g ∈ I; rw [hI]; exact Ideal.subset_span (Set.mem_singleton g)
        rw [Ideal.mem_span_pair] at hgI
        obtain ⟨a, b, hab⟩ := hgI
        refine ⟨a, b, mul_left_cancel₀ hg0 ?_⟩
        calc g * (a * r' + b * s') = a * (g * r') + b * (g * s') := by ring
          _ = a * r + b * s := by rw [← hr', ← hs']
          _ = g * 1 := by rw [hab, mul_one]
      have hs'_dvd : s' ^ 2 ∣ (⟨h, hh⟩ : A) * r' ^ 2 := by
        obtain ⟨k, hk⟩ := hdvd_sq
        refine ⟨k, mul_left_cancel₀ (pow_ne_zero 2 hg0) ?_⟩
        calc g ^ 2 * ((⟨h, hh⟩ : A) * r' ^ 2)
            = (⟨h, hh⟩ : A) * (g * r') ^ 2 := by ring
          _ = (⟨h, hh⟩ : A) * r ^ 2 := by rw [← hr']
          _ = s ^ 2 * k := hk
          _ = (g * s') ^ 2 * k := by rw [← hs']
          _ = g ^ 2 * (s' ^ 2 * k) := by ring
      have hs'_dvd_h : s' ^ 2 ∣ (⟨h, hh⟩ : A) := (hcop.pow_left.pow_right).symm.dvd_of_dvd_mul_right hs'_dvd
      have hs'_unit : IsUnit s' := by
        by_contra hnu
        have hs'0 : s' ≠ 0 := fun h0 => hs_ne (by rw [hs', h0, mul_zero])
        obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hs'0
        exact hsqf p (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr)
          ((pow_dvd_pow_of_dvd hp_dvd 2).trans hs'_dvd_h)
      obtain ⟨u, rfl⟩ := hs'_unit
      refine ⟨r' * (u⁻¹ : Aˣ), ?_⟩
      calc r = g * r' := hr'
        _ = g * (r' * ((u : A) * ((u⁻¹ : Aˣ) : A))) := by rw [Units.mul_inv, mul_one]
        _ = (g * (u : A)) * (r' * ((u⁻¹ : Aˣ) : A)) := by ring
        _ = s * (r' * ((u⁻¹ : Aˣ) : A)) := by rw [← hs']
  exact ⟨ha_mem, hb_mem⟩

end QuadExtGeneral

section RatFuncQuadExt

variable {F : Type u} [Field F]

/-- The rational function `c * f(x) ∈ RatFunc F`. -/
def fRat (c : F) (f : F[X]) : RatFunc F :=
  ratC c * Polynomial.aeval (ratX F) f

lemma fRat_eq_algebraMap (c : F) (f : F[X]) :
    fRat c f = algebraMap F[X] (RatFunc F) (Polynomial.C c * f) := by
  have haev : ∀ p : F[X], Polynomial.aeval (ratX F) p = algebraMap F[X] (RatFunc F) p := by
    intro p; induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]; rfl
  rw [fRat, haev, map_mul]; rfl

/-- If `c ≠ 0` and `f : F[X]` is monic separable of degree `≥ 1`, then `c * f(x)` is NOT a square in `RatFunc F`. -/
lemma not_isSquare_fRat {c : F} (hc : c ≠ 0) {f : F[X]} (hf_mon : f.Monic)
    (hf_sep : f.Separable) (hf_deg : 1 ≤ f.natDegree) : ¬ IsSquare (fRat c f) := by
  rintro ⟨z, hz⟩
  rw [← sq] at hz
  obtain ⟨p, q, hq0, hzq⟩ := IsFractionRing.div_surjective (A := F[X]) z
  have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq0
  have hpoly : Polynomial.C c * f * q ^ 2 = p ^ 2 := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    have hqF : algebraMap F[X] (RatFunc F) q ≠ 0 :=
      fun h0 => hq_ne (IsFractionRing.injective F[X] (RatFunc F) (h0.trans (map_zero _).symm))
    rw [map_mul, map_pow, map_pow, ← fRat_eq_algebraMap, hz, ← hzq, div_pow]
    field_simp [hqF]
  -- Pass to `E := AlgebraicClosure F` where `f` has a root `r` of multiplicity `1`!
  let E := AlgebraicClosure F
  let fE : E[X] := f.map (algebraMap F E)
  let pE : E[X] := p.map (algebraMap F E)
  let qE : E[X] := q.map (algebraMap F E)
  have hfE_deg : 1 ≤ fE.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective]; exact hf_deg
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root fE (by
    intro h0
    have := Polynomial.natDegree_eq_of_degree_eq_some (n := 0) h0
    omega)
  have hpolyE : Polynomial.C (algebraMap F E c) * fE * qE ^ 2 = pE ^ 2 := by
    have h1 := congrArg (Polynomial.map (algebraMap F E)) hpoly
    simpa [fE, pE, qE, Polynomial.map_mul, Polynomial.map_pow] using h1
  have hqE0 : qE ≠ 0 := by
    intro h0; exact hq_ne (Polynomial.map_injective _ (algebraMap F E).injective (h0.trans (Polynomial.map_zero _).symm))
  have hfE0 : fE ≠ 0 := (hf_mon.map (algebraMap F E)).ne_zero
  have hcE0 : Polynomial.C (algebraMap F E c) ≠ 0 :=
    Polynomial.C_ne_zero.mpr ((_root_.map_ne_zero _).mpr hc)
  have hpE0 : pE ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hpolyE
    exact mul_ne_zero (mul_ne_zero hcE0 hfE0) (pow_ne_zero 2 hqE0) hpolyE
  have hmult_f : fE.rootMultiplicity r = 1 := by
    have hge1 : 1 ≤ fE.rootMultiplicity r := (Polynomial.rootMultiplicity_pos hfE0).mpr hr
    have hle1 : fE.rootMultiplicity r ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hdvd2 : (Polynomial.X - Polynomial.C r) ^ 2 ∣ fE :=
        (Polynomial.le_rootMultiplicity_iff hfE0).mp (by omega)
      obtain ⟨g, hg⟩ := hdvd2
      have hderiv : Polynomial.X - Polynomial.C r ∣ Polynomial.derivative fE := by
        rw [hg, Polynomial.derivative_mul, Polynomial.derivative_pow]
        refine dvd_add
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _) _)
          (dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _)
      have hcop : IsCoprime fE (Polynomial.derivative fE) := hf_sep.map
      have hunit : IsUnit (Polynomial.X - Polynomial.C r) :=
        hcop.isUnit_of_dvd' ((dvd_pow_self _ two_ne_zero).trans ⟨g, hg⟩) hderiv
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      rw [Polynomial.natDegree_X_sub_C] at hdeg0; omega
    omega
  have hmult_eq : (Polynomial.C (algebraMap F E c) * fE * qE ^ 2).rootMultiplicity r =
      (pE ^ 2).rootMultiplicity r := congrArg (fun s => Polynomial.rootMultiplicity r s) hpolyE
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hcE0 hfE0) (pow_ne_zero 2 hqE0)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hcE0 hfE0),
    Polynomial.rootMultiplicity_C, zero_add, hmult_f,
    sq qE, sq pE,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hqE0 hqE0),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hpE0 hpE0)] at hmult_eq
  omega

/-- Field instance on `QuadExt (RatFunc F) (fRat c f)`. -/
@[instance_reducible]
def quadExtRatFuncField {c : F} (hc : c ≠ 0) {f : F[X]} (hf_mon : f.Monic)
    (hf_sep : f.Separable) (hf_deg : 1 ≤ f.natDegree) :
    Field (QuadExt (RatFunc F) (fRat c f)) :=
  quadExtField (not_isSquare_fRat hc hf_mon hf_sep hf_deg)

/-- Canonical injective embedding `HyperellipticAffineRing c f →ₐ[F[X]] QuadExt (RatFunc F) (fRat c f)`. -/
def hyperellipticToQuadExtRatFunc (c : F) (f : F[X]) :
    HyperellipticAffineRing c f →ₐ[F[X]] QuadExt (RatFunc F) (fRat c f) :=
  hyperellipticLift c f (quadExtGen (fRat c f)) (by
    rw [quadExtGen_sq, fRat_eq_algebraMap]; rfl)

lemma hyperellipticToQuadExtRatFunc_injective (c : F) (f : F[X]) :
    Function.Injective (hyperellipticToQuadExtRatFunc c f) := by
  have hcomp : (hyperellipticToQuadExtRatFunc c f).toRingHom.comp
      (hyperellipticEquivQuadExt c f).symm.toRingHom =
      (quadExtCongr (fRat_eq_algebraMap c f).symm).toRingHom.comp
        (quadExtMap (algebraMap F[X] (RatFunc F)) (Polynomial.C c * f)) := by
    refine RingHom.ext fun x => ?_
    have hx_symm : (hyperellipticEquivQuadExt c f).symm x =
        algebraMap F[X] (HyperellipticAffineRing c f) x.fst +
          algebraMap F[X] (HyperellipticAffineRing c f) x.snd * hyperellipticY c f := rfl
    have hlhs : hyperellipticToQuadExtRatFunc c f ((hyperellipticEquivQuadExt c f).symm x) =
        ⟨algebraMap F[X] (RatFunc F) x.fst, algebraMap F[X] (RatFunc F) x.snd⟩ := by
      rw [hx_symm, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
      change algebraMap F[X] (QuadExt (RatFunc F) (fRat c f)) x.fst +
        algebraMap F[X] (QuadExt (RatFunc F) (fRat c f)) x.snd *
          hyperellipticLift c f (quadExtGen (fRat c f)) _ (hyperellipticY c f) = _
      rw [hyperellipticLift_Y]
      ext <;> simp [quadExtGen]
    apply QuadExt.ext
    · change (hyperellipticToQuadExtRatFunc c f ((hyperellipticEquivQuadExt c f).symm x)).fst =
        (quadExtCongr (fRat_eq_algebraMap c f).symm
          (quadExtMap (algebraMap F[X] (RatFunc F)) (Polynomial.C c * f) x)).fst
      rw [hlhs, quadExtCongr_fst]; rfl
    · change (hyperellipticToQuadExtRatFunc c f ((hyperellipticEquivQuadExt c f).symm x)).snd =
        (quadExtCongr (fRat_eq_algebraMap c f).symm
          (quadExtMap (algebraMap F[X] (RatFunc F)) (Polynomial.C c * f) x)).snd
      rw [hlhs, quadExtCongr_snd]; rfl
  intro x y hxy
  apply (hyperellipticEquivQuadExt c f).injective
  have h1 := quadExtMap_injective (IsFractionRing.injective F[X] (RatFunc F)) (Polynomial.C c * f)
  have hx : hyperellipticToQuadExtRatFunc c f x =
      quadExtCongr (fRat_eq_algebraMap c f).symm
        (quadExtMap (algebraMap F[X] (RatFunc F)) (Polynomial.C c * f) (hyperellipticEquivQuadExt c f x)) := by
    have h := RingHom.congr_fun hcomp (hyperellipticEquivQuadExt c f x)
    change hyperellipticToQuadExtRatFunc c f
      ((hyperellipticEquivQuadExt c f).symm (hyperellipticEquivQuadExt c f x)) = _ at h
    rwa [AlgEquiv.symm_apply_apply] at h
  have hy : hyperellipticToQuadExtRatFunc c f y =
      quadExtCongr (fRat_eq_algebraMap c f).symm
        (quadExtMap (algebraMap F[X] (RatFunc F)) (Polynomial.C c * f) (hyperellipticEquivQuadExt c f y)) := by
    have h := RingHom.congr_fun hcomp (hyperellipticEquivQuadExt c f y)
    change hyperellipticToQuadExtRatFunc c f
      ((hyperellipticEquivQuadExt c f).symm (hyperellipticEquivQuadExt c f y)) = _ at h
    rwa [AlgEquiv.symm_apply_apply] at h
  exact h1 ((quadExtCongr (fRat_eq_algebraMap c f).symm).injective (hx.symm.trans (hxy.trans hy)))

end RatFuncQuadExt

section GaloisQuadExt

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}

lemma galRatFunc_fRat (c : K) (f : K[X]) (σ : L ≃ₐ[K] L) :
    galRatFunc σ (fRat (algebraMap K L c) (f.map (algebraMap K L))) =
      fRat (algebraMap K L c) (f.map (algebraMap K L)) := by
  dsimp only [fRat]
  rw [map_mul, galRatFunc_ratC, σ.commutes c]
  congr 1
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add, map_add, map_add, ha, hb]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, galRatFunc_ratX]
    change galRatFunc σ (ratC (algebraMap K L a)) * _ = ratC (algebraMap K L a) * _
    rw [galRatFunc_ratC, σ.commutes a]

/-- Explicit Galois ring automorphism `⟨a, b⟩ ↦ ⟨galRatFunc σ a, galRatFunc σ b⟩` of
`QuadExt (RatFunc L) (fRat c_L f_L)`. -/
def galQuadExt (c : K) (f : K[X]) (σ : L ≃ₐ[K] L) :
    QuadExt (RatFunc L) (fRat (algebraMap K L c) (f.map (algebraMap K L))) ≃+*
      QuadExt (RatFunc L) (fRat (algebraMap K L c) (f.map (algebraMap K L))) :=
  (quadExtEquiv (galRatFunc σ) _).trans (quadExtCongr (galRatFunc_fRat c f σ))

lemma galQuadExt_fst (c : K) (f : K[X]) (σ : L ≃ₐ[K] L)
    (x : QuadExt (RatFunc L) (fRat (algebraMap K L c) (f.map (algebraMap K L)))) :
    (galQuadExt c f σ x).fst = galRatFunc σ x.fst := by
  dsimp only [galQuadExt, RingEquiv.trans_apply]
  rw [quadExtCongr_fst]; rfl

lemma galQuadExt_snd (c : K) (f : K[X]) (σ : L ≃ₐ[K] L)
    (x : QuadExt (RatFunc L) (fRat (algebraMap K L c) (f.map (algebraMap K L)))) :
    (galQuadExt c f σ x).snd = galRatFunc σ x.snd := by
  dsimp only [galQuadExt, RingEquiv.trans_apply]
  rw [quadExtCongr_snd]; rfl

lemma galQuadExt_one (c : K) (f : K[X]) :
    galQuadExt (L := L) c f 1 = RingEquiv.refl _ := by
  ext x
  · rw [galQuadExt_fst, galRatFunc_one]; rfl
  · rw [galQuadExt_snd, galRatFunc_one]; rfl

lemma galQuadExt_mul (c : K) (f : K[X]) (σ τ : L ≃ₐ[K] L) :
    galQuadExt (L := L) c f (σ * τ) = (galQuadExt c f τ).trans (galQuadExt c f σ) := by
  ext x
  · rw [RingEquiv.trans_apply, galQuadExt_fst, galQuadExt_fst, galQuadExt_fst, galRatFunc_mul]; rfl
  · rw [RingEquiv.trans_apply, galQuadExt_snd, galQuadExt_snd, galQuadExt_snd, galRatFunc_mul]; rfl

lemma galQuadExt_algebraMap_ratFunc (c : K) (f : K[X]) (σ : L ≃ₐ[K] L) (a : RatFunc L) :
    galQuadExt c f σ (algebraMap (RatFunc L) _ a) = algebraMap (RatFunc L) _ (galRatFunc σ a) :=
  QuadExt.ext (galQuadExt_fst c f σ _) (by rw [galQuadExt_snd]; exact map_zero _)

lemma galQuadExt_gen (c : K) (f : K[X]) (σ : L ≃ₐ[K] L) :
    galQuadExt c f σ (quadExtGen (fRat (algebraMap K L c) (f.map (algebraMap K L)))) =
      quadExtGen (fRat (algebraMap K L c) (f.map (algebraMap K L))) :=
  QuadExt.ext (by rw [galQuadExt_fst]; exact map_zero _) (by rw [galQuadExt_snd]; exact map_one _)

end GaloisQuadExt

section IntegralClosureLoc

/-- Monotonicity of `integralClosure` restricted to `R`. -/
lemma integralClosure_restrictScalars_mono {R F K : Type u} [CommRing R] [Field F] [Field K]
    [Algebra R F] [Algebra R K] [Algebra F K] [IsScalarTower R F K]
    {A A' : Subalgebra R F} (hAA' : A ≤ A') :
    (integralClosure A K).restrictScalars R ≤ (integralClosure A' K).restrictScalars R := by
  intro x hx
  obtain ⟨p, hp, hev⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion hAA').toRingHom, hp.map _, ?_⟩
  have hcomp : (algebraMap A' K).comp (Subalgebra.inclusion hAA').toRingHom = algebraMap A K :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, hcomp]
  exact hev

/-- Denominator-clearing step: if `A' = A[h⁻¹]` and `x ∈ K` is integral over `A'`, then
`h ^ k * x` is integral over `A` for some `k : ℕ`. -/
lemma isIntegral_mul_pow_of_isIntegral_away {R F K : Type u} [CommRing R] [Field F] [Field K]
    [Algebra R F] [Algebra R K] [Algebra F K] [IsScalarTower R F K]
    {A A' : Subalgebra R F} (hAA' : A ≤ A') (h : A)
    (hloc : let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra
      IsLocalization.Away h A')
    {x : K} (hx : IsIntegral A' x) :
    ∃ k : ℕ, IsIntegral A ((algebraMap F K (h : F)) ^ k * x) := by
  let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra
  obtain ⟨p, hp, hev⟩ := hx
  have hclear : ∃ k : ℕ, ∀ i ≤ p.natDegree, (h : F) ^ k * (p.coeff i : F) ∈ A := by
    have hcoeff : ∀ i : Fin (p.natDegree + 1), ∃ n : ℕ, (h : F) ^ n * (p.coeff i.1 : F) ∈ A := fun i => by
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := A') h (p.coeff i.1)
      exact ⟨n, by
        have ha' : (p.coeff i.1 : F) * (h : F) ^ n = (a : F) := by
          have := congrArg (algebraMap A' F) ha
          rw [map_mul, map_pow] at this
          exact this
        rw [mul_comm, ha']; exact a.2⟩
    choose n hn using hcoeff
    let k := Finset.univ.sup n
    refine ⟨k, fun i hi => ?_⟩
    let idx : Fin (p.natDegree + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hle : n idx ≤ k := Finset.le_sup (Finset.mem_univ idx)
    rw [show k = (k - n idx) + n idx by omega, pow_add, mul_assoc]
    exact mul_mem (pow_mem h.2 _) (hn idx)
  obtain ⟨k, hk⟩ := hclear
  let d := p.natDegree
  refine ⟨k, ?_⟩
  let q : A[X] := ∑ i ∈ Finset.range (d + 1),
    Polynomial.monomial i (⟨(h : F) ^ (k * (d - i)) * (p.coeff i : F), by
      rcases lt_trichotomy i d with hlt | rfl | hgt
      · have h1 : k * (d - i) = k * (d - i - 1) + k := by
          calc k * (d - i) = k * ((d - i - 1) + 1) := by congr 1; omega
            _ = k * (d - i - 1) + k := by rw [mul_add, mul_one]
        rw [h1, pow_add, mul_assoc]
        exact mul_mem (pow_mem h.2 _) (hk i (le_of_lt hlt))
      · rw [Nat.sub_self, mul_zero, pow_zero, one_mul]
        change (p.coeff p.natDegree : F) ∈ A
        rw [hp.coeff_natDegree]
        exact one_mem A
      · have h0 : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        rw [h0]
        simp⟩ : A)
  have hq_mon : q.Monic := by
    have hdeg_le : q.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hcoeff_d : q.coeff d = 1 := by
      dsimp only [q]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
      · rw [Polynomial.coeff_monomial_same]; apply Subtype.ext
        change (h : F) ^ (k * (d - d)) * (p.coeff p.natDegree : F) = 1
        rw [Nat.sub_self, mul_zero, pow_zero, one_mul, hp.coeff_natDegree]; rfl
      · intro i _ hid; exact Polynomial.coeff_monomial_of_ne _ hid.symm
      · intro hd_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_not
    have hdeg_eq : q.natDegree = d := le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_d]
  refine ⟨q, hq_mon, ?_⟩
  have hev_q : Polynomial.aeval ((algebraMap F K (h : F)) ^ k * x) q =
      (algebraMap F K (h : F)) ^ (k * d) * Polynomial.aeval x p := by
    dsimp only [q]
    rw [map_sum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.aeval_monomial, mul_pow, ← pow_mul, mul_comm k i]
    change algebraMap F K ((h : F) ^ (k * (d - i)) * (p.coeff i : F)) *
      ((algebraMap F K (h : F)) ^ (i * k) * x ^ i) =
      (algebraMap F K (h : F)) ^ (k * d) * (algebraMap F K (p.coeff i : F) * x ^ i)
    rw [map_mul, map_pow]
    have hexp : k * (d - i) + i * k = k * d := by
      rw [mul_comm i k, ← mul_add, Nat.sub_add_cancel hi_le]
    calc (algebraMap F K (h : F)) ^ (k * (d - i)) * algebraMap F K (p.coeff i : F) *
          ((algebraMap F K (h : F)) ^ (i * k) * x ^ i)
        = ((algebraMap F K (h : F)) ^ (k * (d - i)) * (algebraMap F K (h : F)) ^ (i * k)) *
          (algebraMap F K (p.coeff i : F) * x ^ i) := by ring
      _ = (algebraMap F K (h : F)) ^ (k * (d - i) + i * k) * (algebraMap F K (p.coeff i : F) * x ^ i) := by rw [pow_add]
      _ = _ := by rw [hexp]
  rw [← Polynomial.aeval_def, hev_q, Polynomial.aeval_def, hev, mul_zero]

/-- Integral closure in an ambient field `K` commutes with principal localization `A[h⁻¹]`. -/
lemma integralClosure_away_isLoc {R F K : Type u} [CommRing R] [Field F] [Field K]
    [Algebra R F] [Algebra R K] [Algebra F K] [IsScalarTower R F K]
    {A A' : Subalgebra R F} (hAA' : A ≤ A') (h : A) (hne : (h : F) ≠ 0)
    (hloc : let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra
      IsLocalization.Away h A') :
    let B : Subalgebra R K :=
      (integralClosure A K).restrictScalars R
    let B' : Subalgebra R K :=
      (integralClosure A' K).restrictScalars R
    let hBB' : B ≤ B' := integralClosure_restrictScalars_mono hAA'
    let _ : Algebra B B' := (Subalgebra.inclusion hBB').toAlgebra
    IsLocalization.Away (⟨algebraMap F K (h : F), isIntegral_algebraMap (R := A) (A := K) (x := h)⟩ : B) B' := by
  intro B B' hBB' _
  let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra
  have hneK : algebraMap F K (h : F) ≠ 0 := (_root_.map_ne_zero _).mpr hne
  have hinv_A' : (h : F)⁻¹ ∈ A' := by
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := A') h
    have huv : (((u⁻¹ : A'ˣ) : A') : F) = (h : F)⁻¹ := by
      have hm : (u : A') * ((u⁻¹ : A'ˣ) : A') = 1 := u.mul_inv
      have hmF : (h : F) * (((u⁻¹ : A'ˣ) : A') : F) = 1 := by
        have := congrArg (algebraMap A' F) hm
        rw [map_mul, map_one, hu] at this
        exact this
      calc (((u⁻¹ : A'ˣ) : A') : F)
          = (h : F)⁻¹ * ((h : F) * (((u⁻¹ : A'ˣ) : A') : F)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = (h : F)⁻¹ * 1 := by rw [hmF]
        _ = (h : F)⁻¹ := mul_one _
    rw [← huv]; exact ((u⁻¹ : A'ˣ) : A').2
  let hB : B := ⟨algebraMap F K (h : F), isIntegral_algebraMap (R := A) (A := K) (x := h)⟩
  have hinv_B' : (hB : K)⁻¹ ∈ B' := by
    change (algebraMap F K (h : F))⁻¹ ∈ B'
    rw [← map_inv₀]
    exact isIntegral_algebraMap (R := A') (A := K) (x := ⟨(h : F)⁻¹, hinv_A'⟩)
  refine isLocalization_away_of_adjoin_inv hBB' hB hneK hinv_B' ?_
  intro x hx
  obtain ⟨k, hmul_int⟩ := isIntegral_mul_pow_of_isIntegral_away hAA' h hloc hx
  let S : Set K := {(hB : K)⁻¹}
  change x ∈ Algebra.adjoin B S
  have hx_eq : x = ((algebraMap F K (h : F)) ^ k * x) * ((hB : K)⁻¹) ^ k := by
    change x = ((algebraMap F K (h : F)) ^ k * x) * ((algebraMap F K (h : F))⁻¹) ^ k
    rw [mul_assoc, mul_comm x, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hneK, one_pow, one_mul]
  rw [hx_eq]
  have h1 : (algebraMap F K (h : F)) ^ k * x ∈ Algebra.adjoin B S :=
    (Algebra.adjoin B S).algebraMap_mem ⟨(algebraMap F K (h : F)) ^ k * x, hmul_int⟩
  have h2 : ((hB : K)⁻¹) ^ k ∈ Algebra.adjoin B S :=
    pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) k
  exact mul_mem h1 h2

end IntegralClosureLoc

end SimplyBranched.Conductors.DDMM
