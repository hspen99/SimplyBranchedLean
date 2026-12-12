/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreFiberProd
public import SimplyBranched.Conductors.DDMM.ClusterCoverRings

/-!
# Special-Fibre Base Chart Isomorphisms and Polynomial Factorizations

Computes the exact base changes `chartRing i ⊗[𝒪_L] k̄` and polynomial factorizations for all 3
base chart types (`∞`, `s^{sm}`, `t^{an}`):
1. `denomInfBar`, `denomSmBar s`, `denomAnUxBar t`, `denomAnVBar t : k̄[X]` (all nonzero, with
   nonvanishing at `0` / `childCenterBar s t`).
2. `chartBaseInfEquiv`, `chartBaseSmEquiv s` identifying `ringInf ⊗ k̄` and `ringSm s ⊗ k̄`.
3. Exact square-unit factorizations over `k̄[X]` relating each chart's quadratic equation to
   `compPoly s` and `hyperellipticInfPoly (compPoly s)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial TensorProduct IntermediateField

universe u

section AbstractHelpers

private lemma tensorModQuotEquiv_tmul_one {O k kbar R : Type u}
    [CommRing O] [CommRing k] [CommRing kbar] [CommRing R]
    [Algebra O R] [Algebra O k] [Algebra k kbar] [Algebra O kbar]
    (hcomp : ∀ a : O, algebraMap k kbar (algebraMap O k a) = algebraMap O kbar a)
    (ϖ : O) (hϖ_zero : algebraMap O k ϖ = 0)
    (hsurj : Function.Surjective (algebraMap O k))
    [Algebra k (R ⧸ Ideal.span ({algebraMap O R ϖ} : Set R))]
    (hcompQ : ∀ a : O, algebraMap k (R ⧸ Ideal.span ({algebraMap O R ϖ} : Set R)) (algebraMap O k a) =
      algebraMap O (R ⧸ Ideal.span ({algebraMap O R ϖ} : Set R)) a) (r : R) :
    tensorModQuotEquiv hcomp ϖ hϖ_zero hsurj hcompQ (r ⊗ₜ[O] (1 : kbar)) =
      (Ideal.Quotient.mk (Ideal.span ({algebraMap O R ϖ} : Set R)) r) ⊗ₜ[k] (1 : kbar) :=
  rfl

/-- Variant of `polyLocTensorEquiv` whose codomain uses the explicit
`((algebraMap k[X] _).comp Polynomial.C).toAlgebra` instance. -/
def polyLocTensorEquivToAlg {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] (p : k₀[X]) :
    let _ : Algebra k (Localization.Away p ⊗[k₀] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (Localization.Away (p.map (algebraMap k₀ k))) :=
      ((algebraMap k[X] (Localization.Away (p.map (algebraMap k₀ k)))).comp Polynomial.C).toAlgebra
    (Localization.Away p ⊗[k₀] k) ≃ₐ[k] Localization.Away (p.map (algebraMap k₀ k)) :=
  let _ : Algebra k (Localization.Away p ⊗[k₀] k) := Algebra.TensorProduct.rightAlgebra
  let e := polyLocTensorEquiv (k := k) p
  let eRing : (Localization.Away p ⊗[k₀] k) ≃+* Localization.Away (p.map (algebraMap k₀ k)) :=
    e.toRingEquiv
  have he_comm : ∀ c : k, eRing ((1 : Localization.Away p) ⊗ₜ[k₀] c) =
      algebraMap k[X] (Localization.Away (p.map (algebraMap k₀ k))) (Polynomial.C c) :=
    fun c => e.commutes c
  let _ : Algebra k (Localization.Away (p.map (algebraMap k₀ k))) :=
    ((algebraMap k[X] (Localization.Away (p.map (algebraMap k₀ k)))).comp Polynomial.C).toAlgebra
  AlgEquiv.ofRingEquiv (f := eRing) he_comm

private lemma polyLocTensorEquivToAlg_tmul_one {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k]
    (p q : k₀[X]) :
    polyLocTensorEquivToAlg (k := k) p (algebraMap k₀[X] (Localization.Away p) q ⊗ₜ[k₀] (1 : k)) =
      algebraMap k[X] (Localization.Away (p.map (algebraMap k₀ k))) (q.map (algebraMap k₀ k)) := by
  have hcoe : polyLocTensorEquivToAlg (k := k) p
      (algebraMap k₀[X] (Localization.Away p) q ⊗ₜ[k₀] (1 : k)) =
      polyLocTensorEquiv (k := k) p
        (algebraMap k₀[X] (Localization.Away p) q ⊗ₜ[k₀] (1 : k)) := by
    dsimp only [polyLocTensorEquivToAlg, AlgEquiv.ofRingEquiv_apply, AlgEquiv.coe_toRingEquiv]; rfl
  rw [hcoe]
  dsimp only [polyLocTensorEquiv]
  change Algebra.TensorProduct.lift _ _ (fun _ _ => Commute.all _ _)
    (algebraMap k₀[X] (Localization.Away p) q ⊗ₜ[k₀] (1 : k)) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  change IsLocalization.Away.lift p
    (g := (algebraMap k[X] (Localization.Away (p.map (algebraMap k₀ k)))).comp
      (Polynomial.mapRingHom (algebraMap k₀ k)))
    (by
      change IsUnit (algebraMap k[X] (Localization.Away (p.map (algebraMap k₀ k)))
        (p.map (algebraMap k₀ k)))
      exact IsLocalization.Away.algebraMap_isUnit (p.map (algebraMap k₀ k)))
    (algebraMap k₀[X] (Localization.Away p) q) = _
  rw [IsLocalization.Away.lift_eq]
  rfl

/-- `F`-algebra equivalence `Localization.Away p ≃ₐ[F] Localization.Away q` induced by `p = q`,
using `((algebraMap F[X] _).comp Polynomial.C).toAlgebra` on both sides. -/
def locAwayCongrEquiv {F : Type u} [Field F] {p q : F[X]} (hpq : p = q) :
    let _ : Algebra F (Localization.Away p) :=
      ((algebraMap F[X] (Localization.Away p)).comp Polynomial.C).toAlgebra
    let _ : Algebra F (Localization.Away q) :=
      ((algebraMap F[X] (Localization.Away q)).comp Polynomial.C).toAlgebra
    Localization.Away p ≃ₐ[F] Localization.Away q := by
  subst hpq
  intro _ _
  exact AlgEquiv.refl

private lemma locAwayCongrEquiv_algebraMap {F : Type u} [Field F] {p q : F[X]} (hpq : p = q)
    (x : F[X]) :
    locAwayCongrEquiv hpq (algebraMap F[X] (Localization.Away p) x) =
      algebraMap F[X] (Localization.Away q) x := by
  subst hpq
  rfl

private lemma awayToRatFunc_injective {k : Type u} [Field k] (d0 : k[X]) (hd0 : d0 ≠ 0) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away d0) d0
      (g := algebraMap k[X] (RatFunc k))
      (isUnit_iff_ne_zero.mpr (fun h0 =>
        hd0 (IsFractionRing.injective k[X] (RatFunc k) (h0.trans (map_zero _).symm))))) := by
  let toRat : Localization.Away d0 →+* RatFunc k :=
    IsLocalization.Away.lift d0 (g := algebraMap k[X] (RatFunc k))
      (isUnit_iff_ne_zero.mpr (fun h0 =>
        hd0 (IsFractionRing.injective k[X] (RatFunc k) (h0.trans (map_zero _).symm))))
  intro u v huv
  change toRat u = toRat v at huv
  obtain ⟨p₁, ⟨_, n₁, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d0) u
  obtain ⟨p₂, ⟨_, n₂, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d0) v
  let yd1 : Submonoid.powers d0 := ⟨d0 ^ n₁, n₁, rfl⟩
  let yd2 : Submonoid.powers d0 := ⟨d0 ^ n₂, n₂, rfl⟩
  have h1 : algebraMap k[X] (RatFunc k) (p₁ * d0 ^ n₂) =
      algebraMap k[X] (RatFunc k) (p₂ * d0 ^ n₁) := by
    have hm1 := congrArg toRat (IsLocalization.mk'_spec (Localization.Away d0) p₁ yd1)
    have hm2 := congrArg toRat (IsLocalization.mk'_spec (Localization.Away d0) p₂ yd2)
    rw [toRat.map_mul] at hm1 hm2
    have h1a : toRat (algebraMap k[X] (Localization.Away d0) p₁) = algebraMap k[X] (RatFunc k) p₁ :=
      IsLocalization.Away.lift_eq d0 _ p₁
    have h1d : toRat (algebraMap k[X] (Localization.Away d0) (d0 ^ n₁)) =
        algebraMap k[X] (RatFunc k) (d0 ^ n₁) := IsLocalization.Away.lift_eq d0 _ (d0 ^ n₁)
    have h2a : toRat (algebraMap k[X] (Localization.Away d0) p₂) = algebraMap k[X] (RatFunc k) p₂ :=
      IsLocalization.Away.lift_eq d0 _ p₂
    have h2d : toRat (algebraMap k[X] (Localization.Away d0) (d0 ^ n₂)) =
        algebraMap k[X] (RatFunc k) (d0 ^ n₂) := IsLocalization.Away.lift_eq d0 _ (d0 ^ n₂)
    change toRat (IsLocalization.mk' (Localization.Away d0) p₁ yd1) *
        toRat (algebraMap k[X] (Localization.Away d0) (d0 ^ n₁)) =
      toRat (algebraMap k[X] (Localization.Away d0) p₁) at hm1
    change toRat (IsLocalization.mk' (Localization.Away d0) p₂ yd2) *
        toRat (algebraMap k[X] (Localization.Away d0) (d0 ^ n₂)) =
      toRat (algebraMap k[X] (Localization.Away d0) p₂) at hm2
    rw [h1a, h1d] at hm1
    rw [h2a, h2d] at hm2
    rw [map_mul, map_mul, ← hm1, ← hm2]
    change (toRat (IsLocalization.mk' (Localization.Away d0) p₁ yd1) *
        algebraMap k[X] (RatFunc k) (d0 ^ n₁)) * algebraMap k[X] (RatFunc k) (d0 ^ n₂) =
      (toRat (IsLocalization.mk' (Localization.Away d0) p₂ yd2) *
        algebraMap k[X] (RatFunc k) (d0 ^ n₂)) * algebraMap k[X] (RatFunc k) (d0 ^ n₁)
    rw [huv]; ring
  have h2 : p₁ * d0 ^ n₂ = p₂ * d0 ^ n₁ :=
    IsFractionRing.injective k[X] (RatFunc k) h1
  change IsLocalization.mk' (Localization.Away d0) p₁ yd1 =
    IsLocalization.mk' (Localization.Away d0) p₂ yd2
  rw [IsLocalization.mk'_eq_iff_eq']
  exact congrArg (algebraMap k[X] (Localization.Away d0)) h2

/-- Abstract base-change equivalence `A ⊗[O] kbar ≃ₐ[kbar] Localization.Away dBar` for a principal
localization `A = Apre[d⁻¹]` with surjective reduction `red : Apre →+* k[X]`. Keeping `O, k, kbar,
Apre, A` opaque avoids unfolding concrete local-field types during elaboration. -/
def locReduceTensorEquiv {O k kbar Apre A : Type u}
    [CommRing O] [Field k] [Field kbar] [CommRing Apre] [CommRing A]
    [Algebra O k] [Algebra k kbar] [Algebra O kbar]
    [Algebra O Apre] [Algebra O A] [Algebra Apre A]
    (hcomp : ∀ a : O, algebraMap k kbar (algebraMap O k a) = algebraMap O kbar a)
    (hcompA : ∀ r : O, algebraMap Apre A (algebraMap O Apre r) = algebraMap O A r)
    (ϖ : O) (hϖ_zero : algebraMap O k ϖ = 0) (hsurj_k : Function.Surjective (algebraMap O k))
    [Algebra k (A ⧸ Ideal.span ({algebraMap O A ϖ} : Set A))]
    (hcompQ : ∀ a : O, algebraMap k (A ⧸ Ideal.span ({algebraMap O A ϖ} : Set A)) (algebraMap O k a) =
      algebraMap O (A ⧸ Ideal.span ({algebraMap O A ϖ} : Set A)) a)
    (d : Apre) [IsLocalization.Away d A]
    (red : Apre →+* k[X])
    (hred_surj : Function.Surjective red)
    (hred_alg : ∀ r : O, red (algebraMap O Apre r) = Polynomial.C (algebraMap O k r))
    (hker_lift : ∀ x : A,
      IsLocalization.Away.lift d (g := (algebraMap k[X] (Localization.Away (red d))).comp red)
        (IsLocalization.Away.algebraMap_isUnit (red d)) x = 0 ↔
      algebraMap O A ϖ ∣ x) :
    let _ : Algebra kbar (A ⊗[O] kbar) := Algebra.TensorProduct.rightAlgebra
    let dBar : kbar[X] := (red d).map (algebraMap k kbar)
    let _ : Algebra kbar (Localization.Away dBar) :=
      ((algebraMap kbar[X] (Localization.Away dBar)).comp Polynomial.C).toAlgebra
    (A ⊗[O] kbar) ≃ₐ[kbar] Localization.Away dBar := by
  intro _ dBar _
  let d0 : k[X] := red d
  let m0 : Apre →+* Localization.Away d0 :=
    (algebraMap k[X] (Localization.Away d0)).comp red
  have hd_u : IsUnit (m0 d) := IsLocalization.Away.algebraMap_isUnit d0
  let φ : A →+* Localization.Away d0 := IsLocalization.Away.lift d hd_u
  have hsurj : Function.Surjective φ := fun s => by
    obtain ⟨q, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d0) s
    obtain ⟨a, ha⟩ := hred_surj q
    let yd : Submonoid.powers d := ⟨d ^ n, n, rfl⟩
    let yd0 : Submonoid.powers d0 := ⟨d0 ^ n, n, rfl⟩
    refine ⟨IsLocalization.mk' A a yd, ?_⟩
    have hmk := congrArg φ (IsLocalization.mk'_spec A a yd)
    rw [φ.map_mul] at hmk
    have hlift_a : φ (algebraMap Apre A a) = m0 a := IsLocalization.Away.lift_eq d hd_u a
    have hlift_dn : φ (algebraMap Apre A (d ^ n)) = m0 (d ^ n) :=
      IsLocalization.Away.lift_eq d hd_u (d ^ n)
    change φ (IsLocalization.mk' A a yd) * φ (algebraMap Apre A (d ^ n)) =
      φ (algebraMap Apre A a) at hmk
    rw [hlift_a, hlift_dn] at hmk
    have hu : IsUnit (algebraMap k[X] (Localization.Away d0) (d0 ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d0).pow n
    apply hu.mul_right_cancel
    have hspec0 : IsLocalization.mk' (Localization.Away d0) q yd0 *
        algebraMap k[X] (Localization.Away d0) (d0 ^ n) =
        algebraMap k[X] (Localization.Away d0) q :=
      IsLocalization.mk'_spec (Localization.Away d0) q yd0
    change φ (IsLocalization.mk' A a yd) *
        algebraMap k[X] (Localization.Away d0) (d0 ^ n) =
      IsLocalization.mk' (Localization.Away d0) q yd0 *
        algebraMap k[X] (Localization.Away d0) (d0 ^ n)
    rw [hspec0]
    have hmd : m0 (d ^ n) = algebraMap k[X] (Localization.Away d0) (d0 ^ n) := by
      dsimp only [m0, d0]; rw [RingHom.comp_apply, map_pow]
    have hma : m0 a = algebraMap k[X] (Localization.Away d0) q := by
      dsimp only [m0]; rw [RingHom.comp_apply, ha]
    rw [← hmd, ← hma]
    exact hmk
  have hker : RingHom.ker φ = Ideal.span ({algebraMap O A ϖ} : Set A) := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact hker_lift x
  let Q := A ⧸ Ideal.span ({algebraMap O A ϖ} : Set A)
  let eQ : Q ≃ₐ[k] Localization.Away d0 :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))
      (fun c => by
        obtain ⟨r, rfl⟩ := hsurj_k c
        rw [hcompQ r]
        change φ (algebraMap O A r) = algebraMap k (Localization.Away d0) (algebraMap O k r)
        rw [← hcompA r]
        have hlift : φ (algebraMap Apre A (algebraMap O Apre r)) = m0 (algebraMap O Apre r) :=
          IsLocalization.Away.lift_eq d hd_u (algebraMap O Apre r)
        rw [hlift]
        dsimp only [m0]
        rw [RingHom.comp_apply, hred_alg r]
        rfl)
  let _ : Algebra kbar (Q ⊗[k] kbar) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra kbar (Localization.Away d0 ⊗[k] kbar) := Algebra.TensorProduct.rightAlgebra
  let eT : (Q ⊗[k] kbar) ≃ₐ[kbar] (Localization.Away d0 ⊗[k] kbar) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.congr eQ AlgEquiv.refl).toRingEquiv)
      (fun c => by
        change Algebra.TensorProduct.congr eQ AlgEquiv.refl (1 ⊗ₜ[k] c) = 1 ⊗ₜ[k] c
        rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
        change (eQ 1) ⊗ₜ[k] c = 1 ⊗ₜ[k] c
        rw [map_one])
  exact (tensorModQuotEquiv hcomp ϖ hϖ_zero hsurj_k hcompQ).trans
    (eT.trans (polyLocTensorEquivToAlg (k := kbar) d0))

private lemma locReduceTensorEquiv_tmul {O k kbar Apre A : Type u}
    [CommRing O] [Field k] [Field kbar] [CommRing Apre] [CommRing A]
    [Algebra O k] [Algebra k kbar] [Algebra O kbar]
    [Algebra O Apre] [Algebra O A] [Algebra Apre A]
    (hcomp : ∀ a : O, algebraMap k kbar (algebraMap O k a) = algebraMap O kbar a)
    (hcompA : ∀ r : O, algebraMap Apre A (algebraMap O Apre r) = algebraMap O A r)
    (ϖ : O) (hϖ_zero : algebraMap O k ϖ = 0) (hsurj_k : Function.Surjective (algebraMap O k))
    [Algebra k (A ⧸ Ideal.span ({algebraMap O A ϖ} : Set A))]
    (hcompQ : ∀ a : O, algebraMap k (A ⧸ Ideal.span ({algebraMap O A ϖ} : Set A)) (algebraMap O k a) =
      algebraMap O (A ⧸ Ideal.span ({algebraMap O A ϖ} : Set A)) a)
    (d : Apre) [IsLocalization.Away d A]
    (red : Apre →+* k[X])
    (hred_surj : Function.Surjective red)
    (hred_alg : ∀ r : O, red (algebraMap O Apre r) = Polynomial.C (algebraMap O k r))
    (hker_lift : ∀ x : A,
      IsLocalization.Away.lift d (g := (algebraMap k[X] (Localization.Away (red d))).comp red)
        (IsLocalization.Away.algebraMap_isUnit (red d)) x = 0 ↔
      algebraMap O A ϖ ∣ x)
    (a : Apre) :
    locReduceTensorEquiv hcomp hcompA ϖ hϖ_zero hsurj_k hcompQ d red hred_surj hred_alg hker_lift
        (algebraMap Apre A a ⊗ₜ[O] (1 : kbar)) =
      algebraMap kbar[X] (Localization.Away ((red d).map (algebraMap k kbar)))
        ((red a).map (algebraMap k kbar)) := by
  let _ : Algebra kbar ((A ⧸ Ideal.span ({algebraMap O A ϖ} : Set A)) ⊗[k] kbar) :=
    Algebra.TensorProduct.rightAlgebra
  let _ : Algebra kbar (Localization.Away (red d) ⊗[k] kbar) :=
    Algebra.TensorProduct.rightAlgebra
  dsimp only [locReduceTensorEquiv, AlgEquiv.trans_apply]
  rw [tensorModQuotEquiv_tmul_one, AlgEquiv.ofRingEquiv_apply, AlgEquiv.coe_toRingEquiv,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change polyLocTensorEquivToAlg (k := kbar) (red d)
    ((IsLocalization.Away.lift d (g := (algebraMap k[X] (Localization.Away (red d))).comp red)
      (IsLocalization.Away.algebraMap_isUnit (red d)) (algebraMap Apre A a)) ⊗ₜ[k] (1 : kbar)) = _
  rw [IsLocalization.Away.lift_eq]
  exact polyLocTensorEquivToAlg_tmul_one (k := kbar) (red d) (red a)

private lemma polyEquivP1InfRing_val_eq_aeval {F : Type u} [Field F] (p : F[X]) :
    ((polyEquivP1InfRing F p : p1InfRing F) : RatFunc F) =
      Polynomial.aeval ((ratX F)⁻¹) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, ha, hb]
  | monomial n c =>
    have hC : ((polyEquivP1InfRing F (Polynomial.C c) : p1InfRing F) : RatFunc F) =
        algebraMap F (RatFunc F) c := by
      change ((polyEquivP1InfRing F (algebraMap F F[X] c) : p1InfRing F) : RatFunc F) = _
      rw [AlgEquiv.commutes]
      rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul,
      Subalgebra.coe_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      polyEquivP1InfRing_X, hC]

private lemma hyperellipticInfPoly_prod_X_sub_C {F : Type u} [Field F] {ι : Type*}
    (s : Finset ι) (c : ι → F) (hs : Even s.card) :
    hyperellipticInfPoly (∏ i ∈ s, (Polynomial.X - Polynomial.C (c i))) =
      ∏ i ∈ s, (1 - Polynomial.C (c i) * Polynomial.X) := by
  let g : F[X] := ∏ i ∈ s, (Polynomial.X - Polynomial.C (c i))
  have hdeg : g.natDegree = s.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (c i))]
    simp
  have h2m : 2 * halfDegCeil g = s.card := by
    obtain ⟨m, hm⟩ := hs
    dsimp only [halfDegCeil]
    rw [hdeg]
    omega
  apply (polyEquivP1InfRing F).injective
  apply Subtype.ext
  rw [polyEquivP1InfRing_val_eq_aeval, polyEquivP1InfRing_val_eq_aeval,
    hyperellipticInfPoly_eval_inv, h2m]
  dsimp only [fRat, g]
  rw [map_one, one_mul, map_prod, map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub, map_sub, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, inv_mul_cancel₀ (ratX_ne_zero F), mul_comm]

end AbstractHelpers

section ReduceMapHelpers

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}

lemma adjoinReducePoly_surjective (z : RatFunc L)
    (hz : Function.Injective (Polynomial.aeval (R := L) z)) :
    Function.Surjective (adjoinReducePoly z hz) := fun q => by
  obtain ⟨P, hP⟩ : ∃ P : (normRingOfIntegers L)[X],
      P.map (IsLocalRing.residue (normRingOfIntegers L)) = q := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨P₁, rfl⟩ := ha; obtain ⟨P₂, rfl⟩ := hb; exact ⟨P₁ + P₂, Polynomial.map_add _⟩
    | monomial n c =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨Polynomial.monomial n a, Polynomial.map_monomial _⟩
  refine ⟨polyEquivAdjoin z hz P, ?_⟩
  change ((polyEquivAdjoin z hz).symm ((polyEquivAdjoin z hz) P)).map
    (IsLocalRing.residue (normRingOfIntegers L)) = q
  rw [AlgEquiv.symm_apply_apply]
  exact hP

private lemma adjoinReducePoly_gen_map (z : RatFunc L)
    (hz : Function.Injective (Polynomial.aeval (R := L) z)) :
    (Polynomial.mapRingHom (algebraMap (resFieldL L) (residueAlgCl L)))
      (adjoinReducePoly z hz ⟨z, Algebra.subset_adjoin (Set.mem_singleton _)⟩) = Polynomial.X := by
  rw [adjoinReducePoly_gen]
  exact Polynomial.map_X _

private lemma adjoinReducePoly_algebraMap_map (z : RatFunc L)
    (hz : Function.Injective (Polynomial.aeval (R := L) z)) (c : normRingOfIntegers L) :
    (Polynomial.mapRingHom (algebraMap (resFieldL L) (residueAlgCl L)))
      (adjoinReducePoly z hz (algebraMap (normRingOfIntegers L) _ c)) = Polynomial.C (resBar L c) := by
  rw [adjoinReducePoly_algebraMap]
  exact Polynomial.map_C _

end ReduceMapHelpers

section SpecialFibreBaseCharts

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-! ## Section 1: Generic Base Change of `𝒪_L[z, d⁻¹]` to `k̄[X, d̄⁻¹]` -/

include ϖ hϖ in
/-- Canonical `resFieldL L`-algebra structure on `R ⧸ (ϖ)` for any `𝒪_L`-algebra `R`. -/
@[instance_reducible]
def resFieldQuotAlgebra {R : Type u} [CommRing R] [Algebra (normRingOfIntegers L) R] :
    Algebra (resFieldL L) (R ⧸ Ideal.span ({algebraMap (normRingOfIntegers L) R ϖ} : Set R)) :=
  let fRes : resFieldL L →+* (R ⧸ Ideal.span ({algebraMap (normRingOfIntegers L) R ϖ} : Set R)) :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal (normRingOfIntegers L))
      ((Ideal.Quotient.mk (Ideal.span ({algebraMap (normRingOfIntegers L) R ϖ} : Set R))).comp
        (algebraMap (normRingOfIntegers L) R)) fun a ha => by
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      rw [RingHom.comp_apply, RingHom.map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  fRes.toAlgebra' fun r x => by exact mul_comm (fRes r) x

include ϖ hϖ in
lemma adjoinLocTensorEquiv_ker (z : RatFunc L)
    (hz : Function.Injective (Polynomial.aeval (R := L) z))
    {A : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    (hle : Algebra.adjoin (normRingOfIntegers L) {z} ≤ A)
    (d : Algebra.adjoin (normRingOfIntegers L) {z})
    (hloc : let _ : Algebra (Algebra.adjoin (normRingOfIntegers L) {z}) A := (Subalgebra.inclusion hle).toAlgebra
      IsLocalization.Away d A)
    (hd_ne : adjoinReducePoly z hz d ≠ 0) (x : A) :
    let _ : Algebra (Algebra.adjoin (normRingOfIntegers L) {z}) A := (Subalgebra.inclusion hle).toAlgebra
    IsLocalization.Away.lift d
      (g := (algebraMap (resFieldL L)[X] (Localization.Away (adjoinReducePoly z hz d))).comp
        (adjoinReducePoly z hz))
      (IsLocalization.Away.algebraMap_isUnit (adjoinReducePoly z hz d)) x = 0 ↔
    algebraMap (normRingOfIntegers L) A ϖ ∣ x := by
  intro _
  let Apre := Algebra.adjoin (normRingOfIntegers L) {z}
  let d0 : (resFieldL L)[X] := adjoinReducePoly z hz d
  let φ : A →+* Localization.Away d0 :=
    IsLocalization.Away.lift d (g := (algebraMap (resFieldL L)[X] (Localization.Away d0)).comp
      (adjoinReducePoly z hz)) (IsLocalization.Away.algebraMap_isUnit d0)
  let toRat : Localization.Away d0 →+* RatFunc (resFieldL L) :=
    IsLocalization.Away.lift d0 (g := algebraMap (resFieldL L)[X] (RatFunc (resFieldL L)))
      (isUnit_iff_ne_zero.mpr (fun h0 =>
        hd_ne (IsFractionRing.injective (resFieldL L)[X] (RatFunc (resFieldL L))
          (h0.trans (map_zero _).symm))))
  have htoRat_inj : Function.Injective toRat := awayToRatFunc_injective d0 hd_ne
  have hcomp : toRat.comp φ = locReduceRatFunc hle d hloc (adjoinReducePoly z hz) hd_ne := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    ext a
    simp only [RingHom.comp_apply]
    rw [locReduceRatFunc_algebraMap]
    have hφa : φ (algebraMap Apre A a) =
        algebraMap (resFieldL L)[X] (Localization.Away d0) (adjoinReducePoly z hz a) :=
      IsLocalization.Away.lift_eq d _ a
    rw [hφa]
    exact IsLocalization.Away.lift_eq d0 _ (adjoinReducePoly z hz a)
  change φ x = 0 ↔ _
  rw [show φ x = 0 ↔ toRat (φ x) = 0 from
      ⟨fun h => by rw [h, toRat.map_zero], fun h => htoRat_inj (h.trans (map_zero _).symm)⟩,
    ← RingHom.comp_apply, hcomp]
  exact locReduceRatFunc_eq_zero_iff hle d hloc (adjoinReducePoly z hz) hd_ne ϖ
    (adjoinReducePoly_eq_zero_iff ϖ hϖ z hz) x

include ϖ hϖ in
/-- General base-change isomorphism `A ⊗[𝒪_L] k̄ ≃ₐ[k̄] Localization.Away d̄` for `A = 𝒪_L[z, d⁻¹]`. -/
def adjoinLocTensorEquiv (z : RatFunc L) (hz : Function.Injective (Polynomial.aeval (R := L) z))
    {A : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    (hle : Algebra.adjoin (normRingOfIntegers L) {z} ≤ A)
    (d : Algebra.adjoin (normRingOfIntegers L) {z})
    (hloc : let _ : Algebra (Algebra.adjoin (normRingOfIntegers L) {z}) A := (Subalgebra.inclusion hle).toAlgebra
      IsLocalization.Away d A)
    (hd_ne : adjoinReducePoly z hz d ≠ 0) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (A ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let dBar : (residueAlgCl L)[X] :=
      (adjoinReducePoly z hz d).map (algebraMap (resFieldL L) (residueAlgCl L))
    let _ : Algebra (residueAlgCl L) (Localization.Away dBar) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away dBar)).comp Polynomial.C).toAlgebra
    (A ⊗[normRingOfIntegers L] residueAlgCl L) ≃ₐ[residueAlgCl L] Localization.Away dBar :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let Apre := Algebra.adjoin (normRingOfIntegers L) {z}
  let _ : Algebra Apre A := (Subalgebra.inclusion hle).toAlgebra
  have _ : IsLocalization.Away d A := hloc
  let _ : Algebra (resFieldL L) (A ⧸ Ideal.span ({algebraMap (normRingOfIntegers L) A ϖ} : Set A)) :=
    resFieldQuotAlgebra ϖ hϖ
  locReduceTensorEquiv (O := normRingOfIntegers L) (k := resFieldL L) (kbar := residueAlgCl L)
    (Apre := Apre) (A := A) (fun _ => rfl) (fun _ => rfl) ϖ
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hϖ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
    Ideal.Quotient.mk_surjective (fun _ => rfl) d (adjoinReducePoly z hz)
    (adjoinReducePoly_surjective z hz) (adjoinReducePoly_algebraMap z hz)
    (adjoinLocTensorEquiv_ker ϖ hϖ z hz hle d hloc hd_ne)

include ϖ hϖ in
/-- Evaluation of `adjoinLocTensorEquiv` on elements `a ⊗ₜ 1` coming from `𝒪_L[z]`. -/
lemma adjoinLocTensorEquiv_tmul (z : RatFunc L) (hz : Function.Injective (Polynomial.aeval (R := L) z))
    {A : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    (hle : Algebra.adjoin (normRingOfIntegers L) {z} ≤ A)
    (d : Algebra.adjoin (normRingOfIntegers L) {z})
    (hloc : let _ : Algebra (Algebra.adjoin (normRingOfIntegers L) {z}) A := (Subalgebra.inclusion hle).toAlgebra
      IsLocalization.Away d A)
    (hd_ne : adjoinReducePoly z hz d ≠ 0)
    (a : Algebra.adjoin (normRingOfIntegers L) {z}) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (A ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let dBar : (residueAlgCl L)[X] :=
      (adjoinReducePoly z hz d).map (algebraMap (resFieldL L) (residueAlgCl L))
    adjoinLocTensorEquiv ϖ hϖ z hz hle d hloc hd_ne
        ((⟨a.1, hle a.2⟩ : A) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      algebraMap (residueAlgCl L)[X] (Localization.Away dBar)
        ((adjoinReducePoly z hz a).map (algebraMap (resFieldL L) (residueAlgCl L))) := by
  intro _ _ _
  let Apre := Algebra.adjoin (normRingOfIntegers L) {z}
  let _ : Algebra Apre A := (Subalgebra.inclusion hle).toAlgebra
  have _ : IsLocalization.Away d A := hloc
  let _ : Algebra (resFieldL L) (A ⧸ Ideal.span ({algebraMap (normRingOfIntegers L) A ϖ} : Set A)) :=
    resFieldQuotAlgebra ϖ hϖ
  dsimp only [adjoinLocTensorEquiv]
  exact locReduceTensorEquiv_tmul (O := normRingOfIntegers L) (k := resFieldL L) (kbar := residueAlgCl L)
    (Apre := Apre) (A := A) (fun _ => rfl) (fun _ => rfl) ϖ
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hϖ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
    Ideal.Quotient.mk_surjective (fun _ => rfl) d (adjoinReducePoly z hz)
    (adjoinReducePoly_surjective z hz) (adjoinReducePoly_algebraMap z hz)
    (adjoinLocTensorEquiv_ker ϖ hϖ z hz hle d hloc hd_ne) a

/-! ## Section 2: Explicit Reduced Denominators and Square-Unit Factorizations -/

/-- Proper children `t ⊂ s` with `2 ≤ t.card`. -/
def properChildren (s : ProperCluster L f) : Finset (Finset L) :=
  (clusterChildren (polyRootSetIn L f) s.1).filter (fun t => 2 ≤ t.card)

/-- Reduced denominator `denomInfBar = ∏ r ∈ R, (1 - α_{R, r} * X)` on `∞`-chart (`k̄[X]`). -/
def denomInfBar (hR2 : 2 ≤ (polyRootSetIn L f).card) : (residueAlgCl L)[X] :=
  ∏ r ∈ (polyRootSetIn L f).attach,
    (1 - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f (rootProper f hR2) r.1,
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f (rootProper f hR2) r.2)⟩) * Polynomial.X)

/-- Reduced denominator `denomSmBar s = ∏ t ∈ properChildren s, (X - α_{s, t})^{|t|}` on `s^{sm}` (`k̄[X]`). -/
def denomSmBar (s : ProperCluster L f) : (residueAlgCl L)[X] :=
  ∏ t ∈ properChildren f s, (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s t)) ^ t.card

/-- Reduced `u`-denominator on `t^{an}` in the shifted coordinate `X = U + α_{s, t}` (`k̄[X]`):
`∏_{r ∈ s \ t} (X - α_{s, r})`. -/
def denomAnUxBar (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : (residueAlgCl L)[X] :=
  let s := parentProper f t
  ∏ r ∈ (s.1 \ t.1.1).attach,
    (Polynomial.X - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f s r.1,
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩))

/-- Reduced constant factor `c_t = ∏_{r ∈ s \ t} (α_{s, t} - α_{s, r}) ∈ k̄ˣ` of `denomAn t` at `(0, 0)`. -/
def anNodeConstBar (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : residueAlgCl L :=
  let s := parentProper f t
  ∏ r ∈ (s.1 \ t.1.1).attach,
    (childCenterBar ϖ hϖ f s t.1.1 - resBar L ⟨rootOffset ϖ hϖ f s r.1,
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩)

/-- Reduced `v`-denominator on `t^{an}` (`k̄[X]`): `c_t * ∏_{r ∈ t} (1 - α_{t, r} * X)`. -/
def denomAnVBar (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : (residueAlgCl L)[X] :=
  Polynomial.C (anNodeConstBar ϖ hϖ f t) *
    ∏ r ∈ t.1.1.attach,
      (1 - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f t.1 r.1,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f t.1 r.2)⟩) * Polynomial.X)

lemma anNodeConstBar_ne_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anNodeConstBar ϖ hϖ f t ≠ 0 := by
  let s := parentProper f t
  have hch_t : IsChildCluster (polyRootSetIn L f) s.1 t.1.1 := isChildCluster_clusterParent t.1.2.1 t.2
  dsimp only [anNodeConstBar]
  refine Finset.prod_ne_zero_iff.mpr fun r _ => sub_ne_zero.mpr fun heq => ?_
  have hrs : r.1 ∈ s.1 := (Finset.mem_sdiff.mp r.2).1
  have hrnt : r.1 ∉ t.1.1 := (Finset.mem_sdiff.mp r.2).2
  obtain ⟨w, hw, hrw⟩ := exists_childCluster_mem s.2.1 s.2.2 hrs
  have hne_wt : t.1.1 ≠ w := fun h => hrnt (h ▸ hrw)
  rw [← childCenterBar_eq_rootOffsetBar ϖ hϖ f s hw hrw] at heq
  exact hne_wt (childCenterBar_injOn_children ϖ hϖ f s
    (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch_t.2.1.1, hch_t⟩))
    (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw.2.1.1, hw⟩)) heq)

lemma denomInfBar_eval_zero (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (denomInfBar ϖ hϖ f hR2).eval 0 = 1 := by
  dsimp only [denomInfBar]; rw [Polynomial.eval_prod]
  exact Finset.prod_eq_one fun r _ => by simp

lemma denomInfBar_ne_zero (hR2 : 2 ≤ (polyRootSetIn L f).card) : denomInfBar ϖ hϖ f hR2 ≠ 0 :=
  fun h0 => one_ne_zero ((denomInfBar_eval_zero ϖ hϖ f hR2).symm.trans (by rw [h0]; simp))

lemma denomSmBar_ne_zero (s : ProperCluster L f) : denomSmBar ϖ hϖ f s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)

lemma denomAnUxBar_eval_center (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (denomAnUxBar ϖ hϖ f t).eval (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) =
      anNodeConstBar ϖ hϖ f t := by
  dsimp only [denomAnUxBar, anNodeConstBar]; rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun r _ => by simp

lemma denomAnUxBar_ne_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    denomAnUxBar ϖ hϖ f t ≠ 0 :=
  fun h0 => anNodeConstBar_ne_zero ϖ hϖ f t ((denomAnUxBar_eval_center ϖ hϖ f t).symm.trans (by rw [h0]; simp))

lemma denomAnVBar_eval_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (denomAnVBar ϖ hϖ f t).eval 0 = anNodeConstBar ϖ hϖ f t := by
  dsimp only [denomAnVBar]; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  rw [Finset.prod_eq_one (fun r _ => by simp), mul_one]

lemma denomAnVBar_ne_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    denomAnVBar ϖ hϖ f t ≠ 0 :=
  fun h0 => anNodeConstBar_ne_zero ϖ hϖ f t ((denomAnVBar_eval_zero ϖ hϖ f t).symm.trans (by rw [h0]; simp))

/-- Exact polynomial factorization on `s^{sm}`:
`(∏_{r ∈ singChildRoots s} (X - α_{s, r})) * denomSmBar s = compPoly s * (∏_{t ∈ properChildren s} (X - α_{s, t})^{|t|/2})²`. -/
lemma smPolyBar_factorization (s : ProperCluster L f) :
    (∏ r ∈ (singChildRoots f s).attach, (Polynomial.X - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f s r.1,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩))) *
      denomSmBar ϖ hϖ f s =
    compPoly ϖ hϖ f s *
      (∏ t ∈ properChildren f s, (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s t)) ^ (t.card / 2)) ^ 2 := by
  let ch := clusterChildren (polyRootSetIn L f) s.1
  let singCh := ch.filter (fun t => ¬ 2 ≤ t.card)
  let propCh := properChildren f s
  have hsing_bij :
      (∏ r ∈ (singChildRoots f s).attach, (Polynomial.X - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f s r.1,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩))) =
      ∏ t ∈ singCh, (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s t)) := by
    refine Finset.prod_bij (fun r _ => ({r.1} : Finset L)) ?_ (fun _ _ _ _ h => Subtype.ext (Finset.singleton_injective h)) ?_ ?_
    · intro r _
      have hrs : r.1 ∈ s.1 := (Finset.mem_sdiff.mp r.2).1
      have hrnp : r.1 ∉ properChildRoots f s := (Finset.mem_sdiff.mp r.2).2
      obtain ⟨t, ht, hrt⟩ := exists_childCluster_mem s.2.1 s.2.2 hrs
      have ht1 : t = {r.1} := by
        by_contra hne
        have ht2 : 2 ≤ t.card := by
          have hpos := Finset.Nonempty.card_pos ht.2.1.2.1
          by_contra hlt
          have ht_card : t.card = 1 := by omega
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp ht_card
          exact hne (by rw [Finset.mem_singleton.mp hrt])
        exact hrnp (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.2.1.1, ht⟩, ht2⟩, hrt⟩)
      rw [← ht1]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.2.1.1, ht⟩, ?_⟩
      rw [ht1, Finset.card_singleton]; omega
    · intro t ht
      have htp := Finset.mem_filter.mp ht
      have htc := (Finset.mem_filter.mp htp.1).2
      have ht1 : t.card = 1 := by have := Finset.Nonempty.card_pos htc.2.1.2.1; have := htp.2; omega
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp ht1
      have hrs : r ∈ s.1 := (Finset.ssubset_iff_subset_ne.mp htc.2.2.1).1 (Finset.mem_singleton_self r)
      have hrnp : r ∉ properChildRoots f s := by
        intro hmem; obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hmem
        have hwp := Finset.mem_filter.mp hw
        have hwc := (Finset.mem_filter.mp hwp.1).2
        have hne : ({r} : Finset L) ≠ w := fun heq => by rw [← heq, Finset.card_singleton] at hwp; omega
        have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s.1
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr htc.2.1.1, htc⟩))
          (Finset.mem_coe.mpr hwp.1) hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self r) hrw
      exact ⟨⟨r, Finset.mem_sdiff.mpr ⟨hrs, hrnp⟩⟩, Finset.mem_attach _ _, rfl⟩
    · intro r _
      have hrs : r.1 ∈ s.1 := (Finset.mem_sdiff.mp r.2).1
      have hrnp : r.1 ∉ properChildRoots f s := (Finset.mem_sdiff.mp r.2).2
      obtain ⟨t, ht, hrt⟩ := exists_childCluster_mem s.2.1 s.2.2 hrs
      have ht1 : t = {r.1} := by
        by_contra hne
        have ht2 : 2 ≤ t.card := by
          have hpos := Finset.Nonempty.card_pos ht.2.1.2.1
          by_contra hlt
          have ht_card : t.card = 1 := by omega
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp ht_card
          exact hne (by rw [Finset.mem_singleton.mp hrt])
        exact hrnp (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.2.1.1, ht⟩, ht2⟩, hrt⟩)
      rw [childCenterBar_eq_rootOffsetBar ϖ hϖ f s (ht1 ▸ ht) (Finset.mem_singleton_self r.1)]
  rw [hsing_bij]
  have hodd_split : ch.filter (fun t => Odd t.card) = singCh ∪ propCh.filter (fun t => Odd t.card) := by
    ext t; simp only [singCh, propCh, properChildren, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨ht, hodd⟩
      by_cases h2 : 2 ≤ t.card
      · exact Or.inr ⟨⟨ht, h2⟩, hodd⟩
      · exact Or.inl ⟨ht, h2⟩
    · rintro (⟨ht, h2⟩ | ⟨⟨ht, _⟩, hodd⟩)
      · have hpos := Finset.Nonempty.card_pos (Finset.mem_filter.mp ht).2.2.1.2.1
        have h1 : t.card = 1 := by omega
        exact ⟨ht, by rw [h1]; exact odd_one⟩
      · exact ⟨ht, hodd⟩
  have hdisj : Disjoint singCh (propCh.filter (fun t => Odd t.card)) :=
    Finset.disjoint_left.mpr fun t h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  dsimp only [compPoly, denomSmBar]
  rw [hodd_split, Finset.prod_union hdisj, mul_assoc]
  congr 1
  rw [← Finset.prod_pow, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← pow_mul]
  by_cases ho : Odd t.card
  · rw [ite_eq_left ho, ← pow_succ']
    obtain ⟨m, hm⟩ := ho; congr 1; omega
  · rw [ite_eq_right ho, one_mul]
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho; congr 1; omega

/-- Exact polynomial factorization on `∞`-chart (using `Even R₀.card`):
`denomInfBar = hyperellipticInfPoly (compPoly R₀) * (∏_{t ∈ properChildren R₀} (1 - α_{R₀, t} X)^{|t|/2})²`. -/
lemma denomInfBar_factorization (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let R0 := rootProper f hR2
    denomInfBar ϖ hϖ f hR2 =
      hyperellipticInfPoly (compPoly ϖ hϖ f R0) *
        (∏ t ∈ properChildren f R0, (1 - Polynomial.C (childCenterBar ϖ hϖ f R0 t) * Polynomial.X) ^ (t.card / 2)) ^ 2 := by
  intro R0
  have hR0_even : Even R0.1.card := by
    change Even (polyRootSetIn L f).card
    rw [polyRootSetIn_card L hf_sep hf_splits]; exact hf_even
  have hdeg_even : Even (compPoly ϖ hϖ f R0).natDegree := by
    rw [Nat.even_iff, compPoly_natDegree_mod_two, Nat.even_iff.mp hR0_even]
  have hcard_even : Even ((clusterChildren (polyRootSetIn L f) R0.1).filter (fun t => Odd t.card)).card := by
    rw [← oddFixedChildCount_one_eq_card_odd_children, ← compPoly_natDegree ϖ hϖ f R0]
    exact hdeg_even
  have hinf_eq : hyperellipticInfPoly (compPoly ϖ hϖ f R0) =
      ∏ t ∈ (clusterChildren (polyRootSetIn L f) R0.1).filter (fun t => Odd t.card),
        (1 - Polynomial.C (childCenterBar ϖ hϖ f R0 t) * Polynomial.X) :=
    hyperellipticInfPoly_prod_X_sub_C _ _ hcard_even
  rw [hinf_eq]
  have hbiU : (clusterChildren (polyRootSetIn L f) R0.1).biUnion id = R0.1 := by
    convert clusterChildren_biUnion_eq R0.2.1 R0.2.2
  have hgroup : denomInfBar ϖ hϖ f hR2 =
      ∏ t ∈ clusterChildren (polyRootSetIn L f) R0.1,
        (1 - Polynomial.C (childCenterBar ϖ hϖ f R0 t) * Polynomial.X) ^ t.card := by
    dsimp only [denomInfBar]
    have h1 : ∏ r ∈ (polyRootSetIn L f).attach,
        (1 - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f R0 r.1,
          mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f R0 r.2)⟩) * Polynomial.X) =
        ∏ r ∈ (clusterChildren (polyRootSetIn L f) R0.1).biUnion id,
          (if hr : r ∈ R0.1 then
            1 - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f R0 r,
              mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f R0 hr)⟩) * Polynomial.X
          else 1) := by
      rw [hbiU]
      refine Finset.prod_bij (fun r _ => r.1) (fun r _ => r.2) (fun _ _ _ _ h => Subtype.ext h)
        (fun r hr => ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩) (fun r _ => ?_)
      have hrR0 : r.1 ∈ R0.1 := r.2
      rw [dite_eq_left hrR0]
    rw [h1, Finset.prod_biUnion (clusterChildren_pairwiseDisjoint _ _)]
    refine Finset.prod_congr rfl fun t ht => ?_
    have htc := (Finset.mem_filter.mp ht).2
    have hsub : t ⊆ R0.1 := (Finset.ssubset_iff_subset_ne.mp htc.2.2.1).1
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [dite_eq_left (hsub hr), childCenterBar_eq_rootOffsetBar ϖ hϖ f R0 htc hr]
  rw [hgroup, ← Finset.prod_pow]
  dsimp only [properChildren]
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht => ?_
  have htc := (Finset.mem_filter.mp ht).2
  have hpos := Finset.Nonempty.card_pos htc.2.1.2.1
  by_cases h2 : 2 ≤ t.card
  · rw [ite_eq_left h2, ← pow_mul]
    by_cases ho : Odd t.card
    · rw [ite_eq_left ho, ← pow_succ']; obtain ⟨m, hm⟩ := ho; congr 1; omega
    · rw [ite_eq_right ho, one_mul]; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho; congr 1; omega
  · have h1 : t.card = 1 := by omega
    rw [ite_eq_right h2, mul_one, ite_eq_left (by rw [h1]; exact odd_one), h1, pow_one]

/-! ## Section 3: Base Chart Equivalences `ringInf ⊗ k̄` and `ringSm s ⊗ k̄` -/

lemma denomInf_reduce_map (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    (adjoinReducePoly (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2)
      ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩).map
        (algebraMap (resFieldL L) (residueAlgCl L)) = denomInfBar ϖ hϖ f hR2 := by
  let φ := (Polynomial.mapRingHom (algebraMap (resFieldL L) (residueAlgCl L))).comp
    (adjoinReducePoly (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2))
  have hfac : (⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩ : ringInfPre ϖ hϖ f hR2) =
      ∏ r ∈ (polyRootSetIn L f).attach, (1 - algebraMap (normRingOfIntegers L) _
        ⟨rootOffset ϖ hϖ f (rootProper f hR2) r.1,
          mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f (rootProper f hR2) r.2)⟩ *
        ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_singleton _)⟩) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_finsetProd]
    dsimp only [denomInf]
    rw [← Finset.prod_attach (polyRootSetIn L f)]
    exact Finset.prod_congr rfl fun r _ => rfl
  change φ ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩ = _
  rw [hfac, map_prod φ]
  dsimp only [denomInfBar]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [φ.map_sub, φ.map_one, φ.map_mul]
  dsimp only [φ, RingHom.comp_apply]
  rw [adjoinReducePoly_algebraMap_map, adjoinReducePoly_gen_map]

lemma denomSm_reduce_map (s : ProperCluster L f) :
    (adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
      ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩).map
        (algebraMap (resFieldL L) (residueAlgCl L)) = denomSmBar ϖ hϖ f s := by
  let φ := (Polynomial.mapRingHom (algebraMap (resFieldL L) (residueAlgCl L))).comp
    (adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s))
  have hX : φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_singleton _)⟩ = Polynomial.X :=
    adjoinReducePoly_gen_map _ _
  have hC : ∀ c : normRingOfIntegers L, φ (algebraMap _ _ c) = Polynomial.C (resBar L c) :=
    adjoinReducePoly_algebraMap_map _ _
  let extElem : ∀ r : { x // x ∈ (polyRootSetIn L f) \ s.1 }, normRingOfIntegers L := fun r =>
    ⟨_, mem_normRingOfIntegers_iff.mpr (norm_extCoeff_lt_one ϖ hϖ f s
      (Finset.mem_sdiff.mp r.2).1 (Finset.mem_sdiff.mp r.2).2).le⟩
  have hfac : (⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩ : ringSmPre ϖ hϖ f s) =
      (∏ r ∈ (properChildRoots f s).attach, (⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_singleton _)⟩ -
        algebraMap (normRingOfIntegers L) _ ⟨rootOffset ϖ hϖ f s r.1, mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (by
          obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp r.2
          exact (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2.2.1).1 hrt))⟩)) *
      (∏ r ∈ ((polyRootSetIn L f) \ s.1).attach, (1 + algebraMap (normRingOfIntegers L) _ (extElem r) *
        ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_singleton _)⟩)) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul]
    exact congrArg₂ (· * ·)
      ((map_prod (ringSmPre ϖ hϖ f s).val.toRingHom _ _).trans
        (Finset.prod_attach (properChildRoots f s) (fun r => xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)))).symm
      ((map_prod (ringSmPre ϖ hϖ f s).val.toRingHom _ _).trans
        (Finset.prod_attach ((polyRootSetIn L f) \ s.1)
          (fun r => 1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s))).symm
  change φ ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩ = _
  rw [hfac, φ.map_mul, map_prod φ, map_prod φ]
  rw [Finset.prod_eq_one (s := ((polyRootSetIn L f) \ s.1).attach) (fun r _ => by
    rw [φ.map_add, φ.map_one, φ.map_mul, hC, hX]
    have h0 : resBar L (extElem r) = 0 :=
      (resBar_eq_zero_iff (extElem r)).mpr
        (norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1 (Finset.mem_sdiff.mp r.2).2)
    rw [h0, Polynomial.C_0, zero_mul, add_zero]), mul_one]
  trans ∏ r ∈ (properChildren f s).biUnion id,
      (if hr : r ∈ s.1 then
        Polynomial.X - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f s r,
          mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s hr)⟩)
      else 1)
  · refine Finset.prod_bij (fun r _ => r.1)
      (fun r _ => Finset.mem_biUnion.mpr (Finset.mem_biUnion.mp r.2))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun r hr => ⟨⟨r, Finset.mem_biUnion.mpr (Finset.mem_biUnion.mp hr)⟩, Finset.mem_attach _ _, rfl⟩)
      (fun r _ => ?_)
    have hrs : r.1 ∈ s.1 := by
      obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp r.2
      exact (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2.2.1).1 hrt
    rw [dite_eq_left hrs]
    exact (φ.map_sub _ _).trans (by rw [hX, hC])
  · dsimp only [properChildren]
    rw [Finset.prod_biUnion ((clusterChildren_pairwiseDisjoint _ _).subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    dsimp only [denomSmBar]
    refine Finset.prod_congr rfl fun t ht => ?_
    have htc := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have hsub : t ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp htc.2.2.1).1
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [dite_eq_left (hsub hr), childCenterBar_eq_rootOffsetBar ϖ hϖ f s htc hr]

/-- Exact base change `ringInf ⊗[𝒪_L] k̄ ≃ₐ[k̄] Localization.Away denomInfBar`. -/
def chartBaseInfEquiv (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (ringInf ϖ hϖ f hR2 ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    let _ : Algebra (residueAlgCl L) (Localization.Away (denomInfBar ϖ hϖ f hR2)) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomInfBar ϖ hϖ f hR2))).comp Polynomial.C).toAlgebra
    (ringInf ϖ hϖ f hR2 ⊗[normRingOfIntegers L] residueAlgCl L) ≃ₐ[residueAlgCl L]
      Localization.Away (denomInfBar ϖ hϖ f hR2) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L) (ringInf ϖ hϖ f hR2 ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (residueAlgCl L) (Localization.Away (denomInfBar ϖ hϖ f hR2)) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomInfBar ϖ hϖ f hR2))).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) (Localization.Away
      (Polynomial.map (algebraMap (resFieldL L) (residueAlgCl L))
        (adjoinReducePoly (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2)
          ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩))) :=
    ((algebraMap (residueAlgCl L)[X] _).comp Polynomial.C).toAlgebra
  (adjoinLocTensorEquiv ϖ hϖ (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2)
    (ringInfPre_le_ringInf ϖ hϖ f hR2) ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩
    (ringInf_isLoc_ringInfPre ϖ hϖ f hR2) (evInfPre_denomInf_ne ϖ hϖ f hR2)).trans
    (locAwayCongrEquiv (denomInf_reduce_map ϖ hϖ f hR2))

/-- Exact base change `ringSm s ⊗[𝒪_L] k̄ ≃ₐ[k̄] Localization.Away (denomSmBar s)`. -/
def chartBaseSmEquiv (s : ProperCluster L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (ringSm ϖ hϖ f s ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    let _ : Algebra (residueAlgCl L) (Localization.Away (denomSmBar ϖ hϖ f s)) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomSmBar ϖ hϖ f s))).comp Polynomial.C).toAlgebra
    (ringSm ϖ hϖ f s ⊗[normRingOfIntegers L] residueAlgCl L) ≃ₐ[residueAlgCl L]
      Localization.Away (denomSmBar ϖ hϖ f s) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L) (ringSm ϖ hϖ f s ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (residueAlgCl L) (Localization.Away (denomSmBar ϖ hϖ f s)) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomSmBar ϖ hϖ f s))).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) (Localization.Away
      (Polynomial.map (algebraMap (resFieldL L) (residueAlgCl L))
        (adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
          ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩))) :=
    ((algebraMap (residueAlgCl L)[X] _).comp Polynomial.C).toAlgebra
  (adjoinLocTensorEquiv ϖ hϖ (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
    (ringSmPre_le_ringSm ϖ hϖ f s) ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩
    (ringSm_isLoc_ringSmPre ϖ hϖ f s) (evSmPre_denomSm_ne ϖ hϖ f s)).trans
    (locAwayCongrEquiv (denomSm_reduce_map ϖ hϖ f s))

/-- Evaluation of `chartBaseInfEquiv` on `z_∞ ⊗ₜ 1` and `denomInf ⊗ₜ 1`. -/
lemma chartBaseInfEquiv_zInf (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    chartBaseInfEquiv ϖ hϖ f hR2
        ((⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
          ringInf ϖ hϖ f hR2) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomInfBar ϖ hϖ f hR2)) Polynomial.X := by
  intro _
  dsimp only [chartBaseInfEquiv, AlgEquiv.trans_apply]
  rw [adjoinLocTensorEquiv_tmul ϖ hϖ (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2)
    (ringInfPre_le_ringInf ϖ hϖ f hR2) ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩
    (ringInf_isLoc_ringInfPre ϖ hϖ f hR2) (evInfPre_denomInf_ne ϖ hϖ f hR2)
    ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_singleton _)⟩,
    locAwayCongrEquiv_algebraMap, adjoinReducePoly_gen, Polynomial.map_X]

lemma chartBaseInfEquiv_denomInf (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    chartBaseInfEquiv ϖ hϖ f hR2
        ((⟨denomInf ϖ hϖ f hR2, ringInfPre_le_ringInf ϖ hϖ f hR2
          (denomInf_mem_ringInfPre ϖ hϖ f hR2)⟩ : ringInf ϖ hϖ f hR2) ⊗ₜ[normRingOfIntegers L]
          (1 : residueAlgCl L)) =
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomInfBar ϖ hϖ f hR2))
        (denomInfBar ϖ hϖ f hR2) := by
  intro _
  dsimp only [chartBaseInfEquiv, AlgEquiv.trans_apply]
  rw [adjoinLocTensorEquiv_tmul ϖ hϖ (zInfCoord ϖ hϖ f hR2) (aeval_zInf_inj ϖ hϖ f hR2)
    (ringInfPre_le_ringInf ϖ hϖ f hR2) ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩
    (ringInf_isLoc_ringInfPre ϖ hϖ f hR2) (evInfPre_denomInf_ne ϖ hϖ f hR2)
    ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInfPre ϖ hϖ f hR2⟩,
    locAwayCongrEquiv_algebraMap, denomInf_reduce_map ϖ hϖ f hR2]

/-- Evaluation of `chartBaseSmEquiv` on `x_s ⊗ₜ 1`, `denomSm s ⊗ₜ 1`, and `singPolySm s ⊗ₜ 1`. -/
lemma chartBaseSmEquiv_xCoord (s : ProperCluster L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    chartBaseSmEquiv ϖ hϖ f s
        ((⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
          ringSm ϖ hϖ f s) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomSmBar ϖ hϖ f s)) Polynomial.X := by
  intro _
  dsimp only [chartBaseSmEquiv, AlgEquiv.trans_apply]
  rw [adjoinLocTensorEquiv_tmul ϖ hϖ (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
    (ringSmPre_le_ringSm ϖ hϖ f s) ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩
    (ringSm_isLoc_ringSmPre ϖ hϖ f s) (evSmPre_denomSm_ne ϖ hϖ f s)
    ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_singleton _)⟩,
    locAwayCongrEquiv_algebraMap, adjoinReducePoly_gen, Polynomial.map_X]

lemma chartBaseSmEquiv_denomSm (s : ProperCluster L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    chartBaseSmEquiv ϖ hϖ f s
        ((⟨denomSm ϖ hϖ f s, ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s)⟩ :
          ringSm ϖ hϖ f s) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomSmBar ϖ hϖ f s))
        (denomSmBar ϖ hϖ f s) := by
  intro _
  dsimp only [chartBaseSmEquiv, AlgEquiv.trans_apply]
  rw [adjoinLocTensorEquiv_tmul ϖ hϖ (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
    (ringSmPre_le_ringSm ϖ hϖ f s) ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩
    (ringSm_isLoc_ringSmPre ϖ hϖ f s) (evSmPre_denomSm_ne ϖ hϖ f s)
    ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩,
    locAwayCongrEquiv_algebraMap, denomSm_reduce_map ϖ hϖ f s]

private lemma singPolySm_reduce_map (s : ProperCluster L f) :
    Polynomial.map (algebraMap (resFieldL L) (residueAlgCl L))
      (adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
        ⟨∏ r ∈ singChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)),
          singPolySm_mem_ringSmPre ϖ hϖ f s⟩) =
      ∏ r ∈ (singChildRoots f s).attach,
        (Polynomial.X - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f s r.1,
          mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩)) := by
  let φ := (Polynomial.mapRingHom (algebraMap (resFieldL L) (residueAlgCl L))).comp
    (adjoinReducePoly (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s))
  have hX : φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_singleton _)⟩ = Polynomial.X :=
    adjoinReducePoly_gen_map _ _
  have hC : ∀ c : normRingOfIntegers L, φ (algebraMap _ _ c) = Polynomial.C (resBar L c) :=
    adjoinReducePoly_algebraMap_map _ _
  have hfac : (⟨∏ r ∈ singChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)),
      singPolySm_mem_ringSmPre ϖ hϖ f s⟩ : ringSmPre ϖ hϖ f s) =
      ∏ r ∈ (singChildRoots f s).attach,
        (⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_singleton _)⟩ -
          algebraMap (normRingOfIntegers L) _ ⟨rootOffset ϖ hϖ f s r.1,
            mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩) := by
    apply Subtype.ext
    exact ((map_prod (ringSmPre ϖ hϖ f s).val.toRingHom _ _).trans
      (Finset.prod_attach (singChildRoots f s) (fun r => xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)))).symm
  change φ ⟨_, singPolySm_mem_ringSmPre ϖ hϖ f s⟩ = _
  rw [hfac, map_prod φ]
  refine Finset.prod_congr rfl fun r _ => ?_
  exact (φ.map_sub _ _).trans (by rw [hX, hC])

lemma chartBaseSmEquiv_singPolySm (s : ProperCluster L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    chartBaseSmEquiv ϖ hϖ f s
        ((⟨∏ r ∈ singChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)),
          ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s)⟩ :
            ringSm ϖ hϖ f s) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomSmBar ϖ hϖ f s))
        (∏ r ∈ (singChildRoots f s).attach,
          (Polynomial.X - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f s r.1,
            mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩))) := by
  intro _
  dsimp only [chartBaseSmEquiv, AlgEquiv.trans_apply]
  rw [adjoinLocTensorEquiv_tmul ϖ hϖ (xCoord ϖ hϖ f s) (aeval_xCoord_inj ϖ hϖ f s)
    (ringSmPre_le_ringSm ϖ hϖ f s) ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSmPre ϖ hϖ f s⟩
    (ringSm_isLoc_ringSmPre ϖ hϖ f s) (evSmPre_denomSm_ne ϖ hϖ f s)
    ⟨_, singPolySm_mem_ringSmPre ϖ hϖ f s⟩, locAwayCongrEquiv_algebraMap,
    singPolySm_reduce_map ϖ hϖ f s]

end SpecialFibreBaseCharts

end SimplyBranched.Conductors.DDMM
