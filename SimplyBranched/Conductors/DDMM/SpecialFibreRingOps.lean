/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreCompletion
public import SimplyBranched.Conductors.DDMM.SpecialFibrePolys
public import SimplyBranched.Conductors.DDMM.ClusterChartReduction
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Base-Change, Localization, and Fiber-Product Commutative Algebra for Special Fibres

Provides pure commutative algebra infrastructure used across all 4 chart types of `X₀`:
1. `tensorModVarpiEquiv`: `R ⊗[𝒪_L] k̄ ≃ₐ[k̄] (R ⧸ (ϖ)) ⊗[k_L] k̄`.
2. `polyLocTensorEquiv`, `quadExtTensorEquiv`, `quadExtOneEquivProd`, `quadExtAwayEquiv`.
3. `isDVR_and_surj_residue_at_maximal_of_loc_poly` and `..._of_loc_hyper`: every maximal
   localization of a principal localization of `k[X]` or `HyperellipticAffineRing 1 g` (over
   algebraically closed `k`, `2 ≠ 0`) is a DVR with residue field `k`.
4. `AlgFiberProd π₁ π₂` (`D₁ ×_E D₂` for `E = k` and `E = k × k`): reducedness, finiteness of
   `AlgFiberProd ↪ D₁ × D₂`, exact localization isomorphism at non-nodal primes (giving unique
   preimage + isomorphic stalks), exact two preimages at nodal primes, and stalk isomorphism with
   `RingFiberProd` of two DVRs at every nodal prime!
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial TensorProduct

universe u

/-! ## Section 1: Base Change Modulo `ϖ`, Tensor Products, and DVR Stalks -/

section BaseChangeAndTensor

/-- Canonical algebra structure on `residueAlgCl L` over `normRingOfIntegers L` via `resBar L`. -/
@[instance_reducible]
def instAlgebraNormRingResidueAlgCl {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K)) :
    Algebra (normRingOfIntegers L) (residueAlgCl L) :=
  (resBar L).toAlgebra

/-- Abstract base-change equivalence `R ⊗[O] kbar ≃ₐ[kbar] (R ⧸ (ϖ)) ⊗[k] kbar` when `O →+* k`
is surjective and kills `ϖ`. Keeping `O, k, kbar, R` opaque avoids unfolding concrete local-field
residue types inside `TensorProduct`. -/
def tensorModQuotEquiv {O k kbar R : Type u} [CommRing O] [CommRing k] [CommRing kbar] [CommRing R]
    [Algebra O R] [Algebra O k] [Algebra k kbar] [Algebra O kbar]
    (hcomp : ∀ a : O, algebraMap k kbar (algebraMap O k a) = algebraMap O kbar a)
    (ϖ : O) (hϖ_zero : algebraMap O k ϖ = 0) (hsurj : Function.Surjective (algebraMap O k))
    [Algebra k (R ⧸ Ideal.span ({algebraMap O R ϖ} : Set R))]
    (hcompQ : ∀ a : O, algebraMap k (R ⧸ Ideal.span ({algebraMap O R ϖ} : Set R)) (algebraMap O k a) =
      algebraMap O (R ⧸ Ideal.span ({algebraMap O R ϖ} : Set R)) a) :
    let _ : Algebra kbar (R ⊗[O] kbar) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra kbar ((R ⧸ Ideal.span ({algebraMap O R ϖ} : Set R)) ⊗[k] kbar) :=
      Algebra.TensorProduct.rightAlgebra
    (R ⊗[O] kbar) ≃ₐ[kbar] ((R ⧸ Ideal.span ({algebraMap O R ϖ} : Set R)) ⊗[k] kbar) := by
  intro _ _
  let Q := R ⧸ Ideal.span ({algebraMap O R ϖ} : Set R)
  let alg1 : Algebra O (Q ⊗[k] kbar) :=
    ((algebraMap kbar (Q ⊗[k] kbar)).comp (algebraMap O kbar)).toAlgebra
  let _ : Algebra O (Q ⊗[k] kbar) := alg1
  let _ : Module O (Q ⊗[k] kbar) := alg1.toModule
  let _ : DistribMulAction O (Q ⊗[k] kbar) := alg1.toModule.toDistribMulAction
  let _ : MulAction O (Q ⊗[k] kbar) := alg1.toModule.toMulAction
  let _ : SMul O (Q ⊗[k] kbar) := alg1.toSMul
  let qMk : R →ₐ[O] Q := Ideal.Quotient.mkₐ O _
  let fwdLin : R ⊗[O] kbar →ₗ[O] Q ⊗[k] kbar :=
    TensorProduct.lift
      { toFun := fun r =>
          { toFun := fun c => qMk r ⊗ₜ[k] c
            map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
            map_smul' := fun a c => by
              rw [Algebra.smul_def]
              change qMk r ⊗ₜ[k] (algebraMap O kbar a * c) =
                (1 ⊗ₜ[k] algebraMap O kbar a) * (qMk r ⊗ₜ[k] c)
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul] }
        map_add' := fun r₁ r₂ => LinearMap.ext fun c => by simp [map_add, TensorProduct.add_tmul]
        map_smul' := fun a r => LinearMap.ext fun c => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul]
          rw [Algebra.smul_def a (qMk r), ← hcompQ a, ← Algebra.smul_def (algebraMap O k a) (qMk r),
            TensorProduct.smul_tmul, Algebra.smul_def (algebraMap O k a) c, hcomp a]
          change qMk r ⊗ₜ[k] (algebraMap O kbar a * c) =
            (1 ⊗ₜ[k] algebraMap O kbar a) * (qMk r ⊗ₜ[k] c)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul] }
  have hfwdLin (r : R) (c : kbar) : fwdLin (r ⊗ₜ[O] c) = qMk r ⊗ₜ[k] c :=
    TensorProduct.lift.tmul _ _
  let fwd : (R ⊗[O] kbar) →+* (Q ⊗[k] kbar) :=
    { toFun := fwdLin
      map_one' := by
        rw [Algebra.TensorProduct.one_def, hfwdLin, map_one, ← Algebra.TensorProduct.one_def]
      map_mul' := fun x y => by
        induction x using TensorProduct.inductionOn with
        | tmul r₁ c₁ =>
          induction y using TensorProduct.inductionOn with
          | tmul r₂ c₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, hfwdLin, hfwdLin, hfwdLin,
              map_mul, Algebra.TensorProduct.tmul_mul_tmul]
          | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
        | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
      map_zero' := map_zero fwdLin
      map_add' := map_add fwdLin }
  have hϖ_kbar : algebraMap O kbar ϖ = 0 := by
    rw [← hcomp ϖ, hϖ_zero, map_zero]
  let liftQ : Q →+* (R ⊗[O] kbar) :=
    Ideal.Quotient.lift _
      (Algebra.TensorProduct.includeLeft (R := O) (S := O) (A := R) (B := kbar)).toRingHom
      fun r hr => by
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨s, rfl⟩ := hr
        change (algebraMap O R ϖ * s) ⊗ₜ[O] (1 : kbar) = 0
        rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def,
          hϖ_kbar, zero_mul, TensorProduct.tmul_zero]
  let alg2 : Algebra k (R ⊗[O] kbar) :=
    ((algebraMap kbar (R ⊗[O] kbar)).comp (algebraMap k kbar)).toAlgebra
  let _ : Algebra k (R ⊗[O] kbar) := alg2
  let liftQA : Q →ₐ[k] (R ⊗[O] kbar) :=
    { toRingHom := liftQ
      commutes' := fun a => by
        obtain ⟨r, rfl⟩ := hsurj a
        rw [hcompQ r]
        change liftQ (Ideal.Quotient.mk _ (algebraMap O R r)) =
          (1 : R) ⊗ₜ[O] algebraMap k kbar (algebraMap O k r)
        change algebraMap O R r ⊗ₜ[O] (1 : kbar) =
          (1 : R) ⊗ₜ[O] algebraMap k kbar (algebraMap O k r)
        rw [hcomp r, ← mul_one (algebraMap O R r), ← Algebra.smul_def,
          TensorProduct.smul_tmul, Algebra.smul_def, mul_one] }
  let rightA : kbar →ₐ[k] (R ⊗[O] kbar) :=
    { toRingHom := algebraMap kbar (R ⊗[O] kbar)
      commutes' := fun _ => rfl }
  let invAlg : (Q ⊗[k] kbar) →ₐ[k] (R ⊗[O] kbar) :=
    Algebra.TensorProduct.lift liftQA rightA (fun _ _ => Commute.all _ _)
  let inv : (Q ⊗[k] kbar) →+* (R ⊗[O] kbar) := invAlg.toRingHom
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom fwd inv ?_ ?_) (fun c => ?_)
  · apply RingHom.ext; intro x
    induction x using TensorProduct.inductionOn with
    | tmul q c =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      change fwdLin (invAlg (Ideal.Quotient.mk _ r ⊗ₜ[k] c)) = Ideal.Quotient.mk _ r ⊗ₜ[k] c
      dsimp only [invAlg]
      rw [Algebra.TensorProduct.lift_tmul]
      change fwdLin ((r ⊗ₜ[O] (1 : kbar)) * ((1 : R) ⊗ₜ[O] c)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hfwdLin]; rfl
    | add x y hx hy =>
      change fwd (inv (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  · apply RingHom.ext; intro x
    induction x using TensorProduct.inductionOn with
    | tmul r c =>
      change invAlg (fwdLin (r ⊗ₜ[O] c)) = r ⊗ₜ[O] c
      rw [hfwdLin]
      dsimp only [invAlg]
      rw [Algebra.TensorProduct.lift_tmul]
      change (r ⊗ₜ[O] (1 : kbar)) * ((1 : R) ⊗ₜ[O] c) = r ⊗ₜ[O] c
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      change inv (fwd (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  · change fwdLin ((1 : R) ⊗ₜ[O] c) = (1 : Q) ⊗ₜ[k] c
    rw [hfwdLin, map_one]

/-- Base change along `resBar L : 𝒪_L →+* k̄` factors through `R ⧸ (ϖ)`. -/
def tensorModVarpiEquiv {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {L : IntermediateField K (NormedAlgCl K)}
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (R : Type u) [CommRing R] [Algebra (normRingOfIntegers L) R] :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let Q := R ⧸ Ideal.span ({algebraMap (normRingOfIntegers L) R ϖ} : Set R)
    let _ : Algebra (resFieldL L) Q :=
      (Ideal.Quotient.lift (IsLocalRing.maximalIdeal (normRingOfIntegers L))
        ((Ideal.Quotient.mk _).comp (algebraMap (normRingOfIntegers L) R)) fun a ha => by
          rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at ha
          obtain ⟨b, rfl⟩ := ha
          rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))).toAlgebra
    let _ : Algebra (residueAlgCl L) (R ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra (residueAlgCl L) (Q ⊗[resFieldL L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    (R ⊗[normRingOfIntegers L] residueAlgCl L) ≃ₐ[residueAlgCl L] (Q ⊗[resFieldL L] residueAlgCl L) := by
  intro _ Q _ _ _
  exact tensorModQuotEquiv (O := normRingOfIntegers L) (k := resFieldL L) (kbar := residueAlgCl L) (R := R)
    (fun _ => rfl) ϖ
    (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hϖ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
    Ideal.Quotient.mk_surjective (fun _ => rfl)

/-- Base change of `Localization.Away p` of `k₀[X]` to `k` is `Localization.Away (p.map i)`. -/
def polyLocTensorEquiv {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] (p : k₀[X]) :
    let _ : Algebra k (Localization.Away p ⊗[k₀] k) := Algebra.TensorProduct.rightAlgebra
    (Localization.Away p ⊗[k₀] k) ≃ₐ[k] Localization.Away (p.map (algebraMap k₀ k)) := by
  intro _
  let pK := p.map (algebraMap k₀ k)
  let m₁ : k₀[X] →+* Localization.Away pK :=
    (algebraMap k[X] (Localization.Away pK)).comp (Polynomial.mapRingHom (algebraMap k₀ k))
  have hp_unit : IsUnit (m₁ p) := IsLocalization.Away.algebraMap_isUnit pK
  let fL : Localization.Away p →ₐ[k₀] Localization.Away pK :=
    { toRingHom := IsLocalization.Away.lift p hp_unit
      commutes' := fun c => by
        change IsLocalization.Away.lift p hp_unit (algebraMap k₀[X] _ (Polynomial.C c)) = _
        rw [IsLocalization.Away.lift_eq]
        change algebraMap k[X] _ ((Polynomial.C c).map (algebraMap k₀ k)) = _
        rw [Polynomial.map_C]; rfl }
  let fwdAlg : (Localization.Away p ⊗[k₀] k) →ₐ[k₀] Localization.Away pK :=
    Algebra.TensorProduct.lift fL ((Algebra.ofId k _).restrictScalars k₀) (fun _ _ => Commute.all _ _)
  let fwd : (Localization.Away p ⊗[k₀] k) →ₐ[k] Localization.Away pK :=
    { toRingHom := fwdAlg.toRingHom
      commutes' := fun c => by
        change fwdAlg (1 ⊗ₜ[k₀] c) = _
        dsimp only [fwdAlg]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl }
  let xT : Localization.Away p ⊗[k₀] k := algebraMap k₀[X] _ Polynomial.X ⊗ₜ[k₀] 1
  let m₂ : k[X] →ₐ[k] (Localization.Away p ⊗[k₀] k) := Polynomial.aeval xT
  have hm₂_map : ∀ q : k₀[X], m₂ (q.map (algebraMap k₀ k)) = algebraMap k₀[X] _ q ⊗ₜ[k₀] 1 := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.map_add, map_add, map_add, TensorProduct.add_tmul, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, map_mul, map_pow, map_mul, map_pow]
      dsimp only [m₂]
      rw [Polynomial.aeval_C, Polynomial.aeval_X]
      change (1 ⊗ₜ[k₀] algebraMap k₀ k c) * (algebraMap k₀[X] _ Polynomial.X ⊗ₜ[k₀] 1) ^ n = _
      rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        show algebraMap k₀ k c = c • (1 : k) by rw [Algebra.smul_def, mul_one], TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def,
        IsScalarTower.algebraMap_apply k₀ k₀[X] (Localization.Away p) c]
      rfl
  have hpK_unit : IsUnit (m₂ pK) := by
    rw [hm₂_map p]
    exact (IsLocalization.Away.algebraMap_isUnit p).map
      (Algebra.TensorProduct.includeLeft (R := k₀) (S := k₀) (A := Localization.Away p) (B := k)).toMonoidHom
  let inv : Localization.Away pK →ₐ[k] (Localization.Away p ⊗[k₀] k) :=
    { toRingHom := IsLocalization.Away.lift pK hpK_unit
      commutes' := fun c => by
        change IsLocalization.Away.lift pK hpK_unit (algebraMap k[X] _ (Polynomial.C c)) = _
        rw [IsLocalization.Away.lift_eq]; simp [m₂] }
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply AlgHom.ext; intro s
    obtain ⟨q, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers pK) s
    let y : Submonoid.powers pK := ⟨pK ^ n, n, rfl⟩
    have hq_eq : ∀ r : k[X], fwd (inv (algebraMap k[X] _ r)) = algebraMap k[X] _ r := fun r => by
      change fwd (IsLocalization.Away.lift pK hpK_unit (algebraMap k[X] _ r)) = _
      rw [IsLocalization.Away.lift_eq]
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
        have hc : fwd (m₂ (Polynomial.C c)) = algebraMap k _ c := by
          dsimp only [m₂]; rw [Polynomial.aeval_C, fwd.commutes]
        have hx : fwd (m₂ Polynomial.X) = algebraMap k[X] _ Polynomial.X := by
          dsimp only [m₂]; rw [Polynomial.aeval_X]
          change fwdAlg (algebraMap k₀[X] _ Polynomial.X ⊗ₜ[k₀] 1) = _
          dsimp only [fwdAlg]
          rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
          change IsLocalization.Away.lift p hp_unit (algebraMap k₀[X] _ Polynomial.X) = _
          rw [IsLocalization.Away.lift_eq]
          change algebraMap k[X] _ (Polynomial.X.map (algebraMap k₀ k)) = _
          rw [Polynomial.map_X]
        change fwd (m₂ (Polynomial.C c)) * fwd (m₂ Polynomial.X) ^ m = _
        rw [hc, hx, IsScalarTower.algebraMap_apply k k[X] (Localization.Away pK) c]; rfl
    have hmk : IsLocalization.mk' (Localization.Away pK) q y * algebraMap k[X] (Localization.Away pK) (pK ^ n) =
        algebraMap k[X] (Localization.Away pK) q := IsLocalization.mk'_spec (Localization.Away pK) q y
    have hu : IsUnit (algebraMap k[X] (Localization.Away pK) (pK ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit pK).pow n
    apply hu.mul_right_cancel
    change fwd (inv (IsLocalization.mk' (Localization.Away pK) q y)) *
        algebraMap k[X] (Localization.Away pK) (pK ^ n) =
      IsLocalization.mk' (Localization.Away pK) q y *
        algebraMap k[X] (Localization.Away pK) (pK ^ n)
    rw [hmk]
    rw [← hq_eq (pK ^ n), ← map_mul, ← map_mul, hmk, hq_eq q]
  · apply AlgHom.ext; intro x
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      have ha : inv (fwd (a ⊗ₜ[k₀] 1)) = a ⊗ₜ[k₀] 1 := by
        obtain ⟨q, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers p) a
        let y : Submonoid.powers p := ⟨p ^ n, n, rfl⟩
        have hq_eq : ∀ r : k₀[X], inv (fwd (algebraMap k₀[X] _ r ⊗ₜ[k₀] 1)) = algebraMap k₀[X] _ r ⊗ₜ[k₀] 1 := fun r => by
          change inv (fwdAlg (algebraMap k₀[X] _ r ⊗ₜ[k₀] 1)) = _
          dsimp only [fwdAlg]
          rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
          change inv (IsLocalization.Away.lift p hp_unit (algebraMap k₀[X] _ r)) = _
          rw [IsLocalization.Away.lift_eq]
          change IsLocalization.Away.lift pK hpK_unit (algebraMap k[X] _ (r.map (algebraMap k₀ k))) = _
          rw [IsLocalization.Away.lift_eq]; exact hm₂_map r
        have hmk : IsLocalization.mk' (Localization.Away p) q y * algebraMap k₀[X] (Localization.Away p) (p ^ n) =
            algebraMap k₀[X] (Localization.Away p) q := IsLocalization.mk'_spec (Localization.Away p) q y
        have hu : IsUnit (algebraMap k₀[X] (Localization.Away p) (p ^ n) ⊗ₜ[k₀] (1 : k)) := by
          rw [map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit p).pow n).map
            (Algebra.TensorProduct.includeLeft (R := k₀) (S := k₀) (A := Localization.Away p) (B := k)).toMonoidHom
        apply hu.mul_right_cancel
        change inv (fwd (IsLocalization.mk' (Localization.Away p) q y ⊗ₜ[k₀] 1)) *
            (algebraMap k₀[X] (Localization.Away p) (p ^ n) ⊗ₜ[k₀] 1) =
          (IsLocalization.mk' (Localization.Away p) q y ⊗ₜ[k₀] 1) *
            (algebraMap k₀[X] (Localization.Away p) (p ^ n) ⊗ₜ[k₀] 1)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hmk]
        rw [← hq_eq (p ^ n), ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hmk, hq_eq q]
      have hc : inv (fwd (1 ⊗ₜ[k₀] c)) = 1 ⊗ₜ[k₀] c := by
        change inv (fwd (algebraMap k (Localization.Away p ⊗[k₀] k) c)) = algebraMap k _ c
        rw [fwd.commutes, inv.commutes]
      have hsplit : a ⊗ₜ[k₀] c = (a ⊗ₜ[k₀] (1 : k)) * (1 ⊗ₜ[k₀] c) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      change inv (fwd (a ⊗ₜ[k₀] c)) = a ⊗ₜ[k₀] c
      rw [hsplit, map_mul, map_mul, ha, hc]
    | add x y hx hy =>
      change inv (fwd (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy

/-- Tensor product distributes into `QuadExt`: `(QuadExt A h) ⊗[k₀] k ≃ₐ[k] QuadExt (A ⊗[k₀] k) (h ⊗ₜ 1)`. -/
def quadExtTensorEquiv {k₀ k A : Type u} [Field k₀] [Field k] [Algebra k₀ k]
    [CommRing A] [Algebra k₀ A] (h : A) :
    let _ : Algebra k (QuadExt A h ⊗[k₀] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (A ⊗[k₀] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt (A ⊗[k₀] k) (h ⊗ₜ[k₀] (1 : k))) :=
      ((algebraMap (A ⊗[k₀] k) (QuadExt (A ⊗[k₀] k) (h ⊗ₜ[k₀] (1 : k)))).comp
        (algebraMap k (A ⊗[k₀] k))).toAlgebra
    (QuadExt A h ⊗[k₀] k) ≃ₐ[k] QuadExt (A ⊗[k₀] k) (h ⊗ₜ[k₀] (1 : k)) := by
  intro _ _ _
  let fwdLin : QuadExt A h ⊗[k₀] k →ₗ[k₀] QuadExt (A ⊗[k₀] k) (h ⊗ₜ[k₀] (1 : k)) :=
    TensorProduct.lift
      { toFun := fun z =>
          { toFun := fun c => ⟨z.fst ⊗ₜ[k₀] c, z.snd ⊗ₜ[k₀] c⟩
            map_add' := fun _ _ => by ext <;> simp [TensorProduct.tmul_add]
            map_smul' := fun a c => by
              ext <;>
              · simp [Algebra.smul_def, Algebra.TensorProduct.tmul_mul_tmul]
                rw [← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul] }
        map_add' := fun x y => LinearMap.ext fun c => by ext <;> simp [TensorProduct.add_tmul]
        map_smul' := fun a x => LinearMap.ext fun c => by
          ext <;> simp [Algebra.smul_def, Algebra.TensorProduct.tmul_mul_tmul] }
  have hfwdLin_tmul : ∀ (z : QuadExt A h) (c : k),
      fwdLin (z ⊗ₜ[k₀] c) = ⟨z.fst ⊗ₜ[k₀] c, z.snd ⊗ₜ[k₀] c⟩ := fun z c =>
    TensorProduct.lift.tmul z c
  let fwd : (QuadExt A h ⊗[k₀] k) →+* QuadExt (A ⊗[k₀] k) (h ⊗ₜ[k₀] (1 : k)) :=
    { toFun := fwdLin
      map_one' := by
        change fwdLin ((1 : QuadExt A h) ⊗ₜ[k₀] (1 : k)) = 1
        rw [hfwdLin_tmul]
        ext
        · rfl
        · exact TensorProduct.zero_tmul _ _
      map_mul' := fun x y => by
        induction x using TensorProduct.inductionOn with
        | tmul z₁ c₁ =>
          induction y using TensorProduct.inductionOn with
          | tmul z₂ c₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, hfwdLin_tmul, hfwdLin_tmul, hfwdLin_tmul]
            ext
            · change (z₁.fst * z₂.fst + h * z₁.snd * z₂.snd) ⊗ₜ[k₀] (c₁ * c₂) =
                (z₁.fst ⊗ₜ[k₀] c₁) * (z₂.fst ⊗ₜ[k₀] c₂) + (h ⊗ₜ[k₀] 1) * (z₁.snd ⊗ₜ[k₀] c₁) * (z₂.snd ⊗ₜ[k₀] c₂)
              rw [TensorProduct.add_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            · change (z₁.fst * z₂.snd + z₁.snd * z₂.fst) ⊗ₜ[k₀] (c₁ * c₂) =
                (z₁.fst ⊗ₜ[k₀] c₁) * (z₂.snd ⊗ₜ[k₀] c₂) + (z₁.snd ⊗ₜ[k₀] c₁) * (z₂.fst ⊗ₜ[k₀] c₂)
              rw [TensorProduct.add_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.tmul_mul_tmul]
          | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
        | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
      map_zero' := map_zero fwdLin
      map_add' := map_add fwdLin }
  let toQ : (A ⊗[k₀] k) →+* (QuadExt A h ⊗[k₀] k) :=
    (Algebra.TensorProduct.map (Algebra.ofId A (QuadExt A h) |>.restrictScalars k₀) (AlgHom.id k₀ k)).toRingHom
  let genT : QuadExt A h ⊗[k₀] k := quadExtGen h ⊗ₜ[k₀] 1
  let inv : QuadExt (A ⊗[k₀] k) (h ⊗ₜ[k₀] (1 : k)) →+* (QuadExt A h ⊗[k₀] k) :=
    { toFun := fun z => toQ z.fst + toQ z.snd * genT
      map_one' := by simp [toQ]
      map_mul' := fun x y => by
        have hgen_sq : genT * genT = toQ (h ⊗ₜ[k₀] 1) := by
          dsimp only [genT, toQ]
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← sq, quadExtGen_sq]
          change (algebraMap A (QuadExt A h) h) ⊗ₜ[k₀] (1 : k) =
            Algebra.TensorProduct.map ((Algebra.ofId A (QuadExt A h)).restrictScalars k₀)
              (AlgHom.id k₀ k) (h ⊗ₜ[k₀] 1)
          rw [Algebra.TensorProduct.map_tmul]; rfl
        simp only [quadExt_mul_fst, quadExt_mul_snd, map_add, map_mul]
        linear_combination (toQ x.snd * toQ y.snd) * hgen_sq.symm
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add]; ring }
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom fwd inv ?_ ?_) (fun c => ?_)
  · apply RingHom.ext; intro w
    have hfwd_toQ : ∀ t : A ⊗[k₀] k, fwd (toQ t) = ⟨t, 0⟩ := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a c =>
        change fwd (Algebra.TensorProduct.map ((Algebra.ofId A (QuadExt A h)).restrictScalars k₀)
          (AlgHom.id k₀ k) (a ⊗ₜ[k₀] c)) = ⟨a ⊗ₜ[k₀] c, 0⟩
        rw [Algebra.TensorProduct.map_tmul]
        change fwdLin (⟨a, 0⟩ ⊗ₜ[k₀] c) = ⟨a ⊗ₜ[k₀] c, 0⟩
        rw [hfwdLin_tmul]
        ext
        · rfl
        · exact TensorProduct.zero_tmul _ _
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy]
        ext <;> simp
    have hfwd_genT : fwd genT = ⟨0, 1⟩ := by
      change fwdLin (quadExtGen h ⊗ₜ[k₀] (1 : k)) = ⟨0, 1⟩
      rw [hfwdLin_tmul]
      ext
      · exact TensorProduct.zero_tmul _ _
      · rfl
    change fwd (toQ w.fst + toQ w.snd * genT) = w
    rw [map_add, map_mul, hfwd_toQ w.fst, hfwd_toQ w.snd, hfwd_genT]
    ext <;> simp
  · apply RingHom.ext; intro x
    induction x using TensorProduct.inductionOn with
    | tmul z c =>
      change inv (fwdLin (z ⊗ₜ[k₀] c)) = z ⊗ₜ[k₀] c
      rw [hfwdLin_tmul]
      change toQ (z.fst ⊗ₜ[k₀] c) + toQ (z.snd ⊗ₜ[k₀] c) * genT = z ⊗ₜ[k₀] c
      have htoQ : ∀ a : A, toQ (a ⊗ₜ[k₀] c) = (⟨a, 0⟩ : QuadExt A h) ⊗ₜ[k₀] c := fun a => by
        change Algebra.TensorProduct.map ((Algebra.ofId A (QuadExt A h)).restrictScalars k₀)
          (AlgHom.id k₀ k) (a ⊗ₜ[k₀] c) = _
        rw [Algebra.TensorProduct.map_tmul]; rfl
      rw [htoQ z.fst, htoQ z.snd]
      dsimp only [genT]
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.add_tmul]
      congr 1; ext <;> simp [quadExtGen]
    | add x y hx hy =>
      change inv (fwd (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  · change fwdLin ((1 : QuadExt A h) ⊗ₜ[k₀] c) = ⟨(1 : A) ⊗ₜ[k₀] c, 0⟩
    rw [hfwdLin_tmul]
    ext
    · rfl
    · exact TensorProduct.zero_tmul _ _

/-- When `2` is a unit in `A`, `QuadExt A 1 ≃ₐ[A] A × A` via `⟨a, b⟩ ↦ (a + b, a - b)`. -/
def quadExtOneEquivProd {A : Type u} [CommRing A] (h2 : IsUnit (2 : A)) :
    QuadExt A 1 ≃ₐ[A] A × A :=
  let inv2 : A := (h2.unit⁻¹ : Aˣ).1
  have h2inv : 2 * inv2 = 1 := h2.unit.mul_inv
  { toFun := fun z => (z.fst + z.snd, z.fst - z.snd)
    invFun := fun p => ⟨inv2 * (p.1 + p.2), inv2 * (p.1 - p.2)⟩
    left_inv := fun z => by
      ext <;> dsimp
      · linear_combination z.fst * h2inv
      · linear_combination z.snd * h2inv
    right_inv := fun p => by
      ext <;> dsimp
      · linear_combination p.1 * h2inv
      · linear_combination p.2 * h2inv
    map_mul' := fun x y => by ext <;> simp <;> ring
    map_add' := fun x y => by ext <;> simp <;> ring
    commutes' := fun a => by ext <;> simp }

/-- `QuadExt (Localization.Away d) h ≃ₐ[k] Localization.Away (algebraMap k[X] (HyperellipticAffineRing 1 h) d)`. -/
def quadExtAwayEquiv {k : Type u} [Field k] (h d : k[X]) :
    let R := HyperellipticAffineRing 1 h
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) := ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h) ≃ₐ[k] S := by
  intro R S _ _ _
  let _ : Algebra k[X] S := ((algebraMap R S).comp (algebraMap k[X] R)).toAlgebra
  have hd_unit : IsUnit (algebraMap k[X] S d) := IsLocalization.Away.algebraMap_isUnit (algebraMap k[X] R d)
  let baseMap : Localization.Away d →+* S := IsLocalization.Away.lift d hd_unit
  let fwd : QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h) →+* S :=
    { toFun := fun z => baseMap z.fst + baseMap z.snd * algebraMap R S (hyperellipticY 1 h)
      map_one' := by simp
      map_mul' := fun x y => by
        have hysq : algebraMap R S (hyperellipticY 1 h) * algebraMap R S (hyperellipticY 1 h) =
            baseMap (algebraMap k[X] (Localization.Away d) h) := by
          rw [← sq, ← map_pow, hyperellipticY_sq, map_one, one_mul]
          exact (IsLocalization.Away.lift_eq d hd_unit h).symm
        simp only [quadExt_mul_fst, quadExt_mul_snd, map_add, map_mul]
        linear_combination (baseMap x.snd * baseMap y.snd) * hysq.symm
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add]; ring }
  let Q := QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)
  let _ : Algebra k[X] Q := ((algebraMap (Localization.Away d) Q).comp (algebraMap k[X] (Localization.Away d))).toAlgebra
  have hgen : quadExtGen (algebraMap k[X] (Localization.Away d) h) ^ 2 =
      algebraMap k[X] Q (Polynomial.C 1 * h) := by
    rw [quadExtGen_sq, map_one, one_mul]; rfl
  let liftR : R →ₐ[k[X]] Q := hyperellipticLift 1 h (quadExtGen _) hgen
  have hd_unit_Q : IsUnit (liftR (algebraMap k[X] R d)) := by
    rw [liftR.commutes]
    exact (IsLocalization.Away.algebraMap_isUnit d).map (algebraMap (Localization.Away d) Q).toMonoidHom
  let inv : S →+* Q := IsLocalization.Away.lift (algebraMap k[X] R d) hd_unit_Q
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom fwd inv ?_ ?_) (fun c => ?_)
  · apply RingHom.ext; intro s
    obtain ⟨r, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap k[X] R d)) s
    have hmul : ∀ u : R, fwd (inv (algebraMap R S u)) = algebraMap R S u := fun u => by
      rw [IsLocalization.Away.lift_eq]
      obtain ⟨q, rfl⟩ : ∃ q : k[X][X], hyperellipticMk 1 h q = u := Ideal.Quotient.mk_surjective u
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial m p =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hp : fwd (liftR (hyperellipticMk 1 h (Polynomial.C p))) =
            algebraMap R S (hyperellipticMk 1 h (Polynomial.C p)) := by
          change fwd (liftR (algebraMap k[X] R p)) = algebraMap R S (algebraMap k[X] R p)
          rw [liftR.commutes]
          change baseMap (algebraMap k[X] _ p) + baseMap 0 * _ = _
          rw [map_zero, zero_mul, add_zero, IsLocalization.Away.lift_eq]; rfl
        have hy : fwd (liftR (hyperellipticMk 1 h Polynomial.X)) =
            algebraMap R S (hyperellipticMk 1 h Polynomial.X) := by
          change fwd (liftR (hyperellipticY 1 h)) = algebraMap R S (hyperellipticY 1 h)
          rw [hyperellipticLift_Y]
          change baseMap 0 + baseMap 1 * algebraMap R S (hyperellipticY 1 h) = _
          simp
        change fwd (liftR (hyperellipticMk 1 h (Polynomial.C p))) *
            fwd (liftR (hyperellipticMk 1 h Polynomial.X)) ^ m = _
        rw [hp, hy]
    let y : Submonoid.powers (algebraMap k[X] R d) := ⟨algebraMap k[X] R d ^ n, n, rfl⟩
    have hmk : IsLocalization.mk' S r y * algebraMap R S (algebraMap k[X] R d ^ n) = algebraMap R S r :=
      IsLocalization.mk'_spec S r y
    have hu : IsUnit (algebraMap R S (algebraMap k[X] R d ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow n
    apply hu.mul_right_cancel
    change fwd (inv (IsLocalization.mk' S r y)) *
        algebraMap R S (algebraMap k[X] R d ^ n) =
      IsLocalization.mk' S r y *
        algebraMap R S (algebraMap k[X] R d ^ n)
    rw [hmk]
    rw [← hmul (algebraMap k[X] R d ^ n), ← map_mul, ← map_mul, hmk, hmul r]
  · apply RingHom.ext; intro z
    have hbase : ∀ w : Localization.Away d, inv (baseMap w) = algebraMap (Localization.Away d) Q w := fun w => by
      obtain ⟨q, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) w
      let y : Submonoid.powers d := ⟨d ^ n, n, rfl⟩
      have hmk : IsLocalization.mk' (Localization.Away d) q y * algebraMap k[X] (Localization.Away d) (d ^ n) =
          algebraMap k[X] (Localization.Away d) q := IsLocalization.mk'_spec (Localization.Away d) q y
      have hu : IsUnit (algebraMap (Localization.Away d) Q (algebraMap k[X] _ (d ^ n))) := by
        rw [map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit d).pow n).map (algebraMap _ Q).toMonoidHom
      have hp : ∀ r : k[X], inv (baseMap (algebraMap k[X] _ r)) = algebraMap (Localization.Away d) Q (algebraMap k[X] _ r) := fun r => by
        rw [IsLocalization.Away.lift_eq]; change inv (algebraMap R S (algebraMap k[X] R r)) = _
        rw [IsLocalization.Away.lift_eq]; exact liftR.commutes r
      apply hu.mul_right_cancel
      change inv (baseMap (IsLocalization.mk' (Localization.Away d) q y)) *
          algebraMap (Localization.Away d) Q (algebraMap k[X] (Localization.Away d) (d ^ n)) =
        algebraMap (Localization.Away d) Q (IsLocalization.mk' (Localization.Away d) q y) *
          algebraMap (Localization.Away d) Q (algebraMap k[X] (Localization.Away d) (d ^ n))
      rw [← map_mul (algebraMap (Localization.Away d) Q), hmk]
      rw [← hp (d ^ n), ← map_mul, ← map_mul, hmk, hp q]
    have hy : inv (algebraMap R S (hyperellipticY 1 h)) = quadExtGen _ := by
      rw [IsLocalization.Away.lift_eq]; exact hyperellipticLift_Y 1 h _ hgen
    change inv (baseMap z.fst + baseMap z.snd * algebraMap R S (hyperellipticY 1 h)) = z
    rw [map_add, map_mul, hbase z.fst, hbase z.snd, hy]
    dsimp only [Q]
    apply QuadExt.ext
    · change z.fst + (z.snd * 0 + algebraMap k[X] (Localization.Away d) h * 0 * 1) = z.fst; ring
    · change 0 + (z.snd * 1 + 0 * 0) = z.snd; ring
  · change baseMap (algebraMap k[X] _ (Polynomial.C c)) + baseMap 0 * _ = _
    rw [map_zero, zero_mul, add_zero, IsLocalization.Away.lift_eq]; rfl

/-- Over an algebraically closed field `k`, any finite-dimensional field extension `E / k` has
surjective `algebraMap k E`. -/
lemma algebraMap_surjective_of_isAlgClosed_finite {k E : Type*} [Field k] [IsAlgClosed k]
    [Field E] [Algebra k E] [Module.Finite k E] :
    Function.Surjective (algebraMap k E) := fun x => by
  have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hirr : Irreducible (minpoly k x) := minpoly.irreducible hint
  have hdeg : (minpoly k x).natDegree = 1 := by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly k x) (fun h0 =>
      (minpoly.natDegree_pos hint).ne' (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le))
    have hdvd : Polynomial.X - Polynomial.C c ∣ minpoly k x := Polynomial.dvd_iff_isRoot.mpr hc
    obtain ⟨q, hq⟩ := hdvd
    have hq_unit : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left (Polynomial.irreducible_X_sub_C c).not_isUnit
    have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq_unit.ne_zero,
      Polynomial.natDegree_X_sub_C, hq0, add_zero]
  have hmon := minpoly.monic hint
  have hlin : minpoly k x = Polynomial.X - Polynomial.C (-(minpoly k x).coeff 0) := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le,
      show (minpoly k x).coeff 1 = 1 by rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff]]
    simp [sub_eq_add_neg]
  have hev := minpoly.aeval k x
  rw [hlin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hev
  exact ⟨-(minpoly k x).coeff 0, hev.symm⟩

lemma isDomain_locAtPrime_away_poly {k : Type u} [Field k]
    {d : k[X]} (hd : d ≠ 0) (𝔪 : Ideal (Localization.Away d)) [𝔪.IsMaximal] :
    IsDomain (Localization.AtPrime 𝔪) := by
  have hsub : Submonoid.powers d ≤ nonZeroDivisors k[X] := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hd)
  have _ : IsDomain (Localization.Away d) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away d) hsub
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime 𝔪) 𝔪.primeCompl_le_nonZeroDivisors

/-- Every maximal localization of `Localization.Away d` (`d ≠ 0` in `k[X]`, `k` algebraically closed)
is a DVR with residue field `k`. -/
lemma isDVR_and_surj_residue_of_loc_poly {k : Type u} [Field k] [IsAlgClosed k]
    {d : k[X]} (hd : d ≠ 0) (𝔪 : Ideal (Localization.Away d)) [hmax : 𝔪.IsMaximal] :
    let _ : Algebra k (Localization.Away d) := ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (Localization.AtPrime 𝔪) :=
      ((algebraMap (Localization.Away d) (Localization.AtPrime 𝔪)).comp (algebraMap k (Localization.Away d))).toAlgebra
    let _ : IsDomain (Localization.AtPrime 𝔪) := isDomain_locAtPrime_away_poly hd 𝔪
    IsDomain (Localization.AtPrime 𝔪) ∧ IsDiscreteValuationRing (Localization.AtPrime 𝔪) ∧
      Function.Surjective ((IsLocalRing.residue (Localization.AtPrime 𝔪)).comp (algebraMap k (Localization.AtPrime 𝔪))) := by
  intro _ _ _
  have hsub : Submonoid.powers d ≤ nonZeroDivisors k[X] := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hd)
  have _ : IsDomain (Localization.Away d) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away d) hsub
  have _ : IsDedekindDomain (Localization.Away d) :=
    IsLocalization.isDedekindDomain k[X] hsub (Localization.Away d)
  have h𝔪_ne : 𝔪 ≠ ⊥ := by
    intro hbot
    -- `k[X][d⁻¹]` is NEVER a field: `d * X + 1` is nonconstant and coprime to `d`, hence not a unit!
    let q : k[X] := d * Polynomial.X + 1
    have hq_ne : q ≠ 0 := fun h0 => by
      have hc := congrArg (fun p : k[X] => p.coeff 0) h0
      simp [q] at hc
    have hq_map_ne : algebraMap k[X] (Localization.Away d) q ≠ 0 :=
      fun h0 => hq_ne (IsLocalization.injective (Localization.Away d) hsub (h0.trans (map_zero _).symm))
    have htop : Ideal.span {algebraMap k[X] (Localization.Away d) q} = ⊤ := by
      by_contra hne
      have heq := hmax.eq_of_le hne (hbot ▸ bot_le)
      exact hq_map_ne (Ideal.span_singleton_eq_bot.mp (heq.symm.trans hbot))
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
      (htop.symm ▸ Submodule.mem_top : (1 : Localization.Away d) ∈ Ideal.span {algebraMap k[X] (Localization.Away d) q})
    obtain ⟨r, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) w
    let y : Submonoid.powers d := ⟨d ^ n, n, rfl⟩
    have hmk : IsLocalization.mk' (Localization.Away d) r y * algebraMap k[X] (Localization.Away d) (d ^ n) =
        algebraMap k[X] (Localization.Away d) r := IsLocalization.mk'_spec (Localization.Away d) r y
    have hw' : algebraMap k[X] (Localization.Away d) q * IsLocalization.mk' (Localization.Away d) r y = 1 := hw.symm
    have hmul : algebraMap k[X] (Localization.Away d) (q * r) = algebraMap k[X] (Localization.Away d) (d ^ n) := by
      rw [map_mul, ← hmk, ← mul_assoc, hw', one_mul]
    have hpoly : q * r = d ^ n := IsLocalization.injective (Localization.Away d) hsub hmul
    have hcop : IsCoprime q d := ⟨1, -Polynomial.X, by dsimp [q]; ring⟩
    have hcopn : IsCoprime q (d ^ n) := hcop.pow_right
    have hq_u : IsUnit q := hcopn.isUnit_of_dvd' dvd_rfl ⟨r, hpoly.symm⟩
    have hq_deg : q.natDegree = d.natDegree + 1 := by
      have h1 : (d * Polynomial.X).natDegree = d.natDegree + 1 := by
        rw [Polynomial.natDegree_mul hd Polynomial.X_ne_zero, Polynomial.natDegree_X]
      rw [show q = d * Polynomial.X + 1 from rfl, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [Polynomial.natDegree_one, h1]; omega
    have := Polynomial.natDegree_eq_zero_of_isUnit hq_u; omega
  have _ : IsDiscreteValuationRing (Localization.AtPrime 𝔪) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Localization.Away d) h𝔪_ne _
  refine ⟨inferInstance, inferInstance, ?_⟩
  let 𝔭 : Ideal k[X] := 𝔪.comap (algebraMap k[X] (Localization.Away d))
  have h𝔭_prime : 𝔭.IsPrime := Ideal.IsPrime.comap _
  have h𝔭_ne : 𝔭 ≠ ⊥ := fun hbot => h𝔪_ne (by
    rw [← IsLocalization.map_under (Submonoid.powers d) (Localization.Away d) 𝔪,
      show Ideal.under k[X] 𝔪 = ⊥ from hbot, Ideal.map_bot])
  obtain ⟨α, hα⟩ : ∃ α : k, 𝔭 = Ideal.span {Polynomial.X - Polynomial.C α} := by
    let p := Submodule.IsPrincipal.generator 𝔭
    have hp_eq : 𝔭 = Ideal.span {p} := (Submodule.IsPrincipal.span_singleton_generator 𝔭).symm
    have hp_irr : Irreducible p :=
      ((Ideal.span_singleton_prime (fun h0 => h𝔭_ne (by rw [hp_eq, h0, Ideal.span_singleton_zero]))).mp
        (hp_eq ▸ h𝔭_prime)).irreducible
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p (by
      intro h0; exact hp_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0))
    have hdvd : Polynomial.X - Polynomial.C α ∣ p := Polynomial.dvd_iff_isRoot.mpr hα
    obtain ⟨u, hu⟩ := hdvd
    have hu_unit : IsUnit u := (hp_irr.isUnit_or_isUnit hu).resolve_left (Polynomial.irreducible_X_sub_C α).not_isUnit
    exact ⟨α, by rw [hp_eq, hu, Ideal.span_singleton_mul_right_unit hu_unit]⟩
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq 𝔪.primeCompl z
  obtain ⟨p₁, ⟨_, n₁, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) a
  obtain ⟨p₂, ⟨_, n₂, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) s
  let yd₁ : Submonoid.powers d := ⟨d ^ n₁, n₁, rfl⟩
  let yd₂ : Submonoid.powers d := ⟨d ^ n₂, n₂, rfl⟩
  have hs' : IsLocalization.mk' (Localization.Away d) p₂ yd₂ ∈ 𝔪.primeCompl := hs
  have hd_α : Polynomial.eval α d ≠ 0 := fun h0 => by
    have hd_mem : d ∈ 𝔭 := by rw [hα, Ideal.mem_span_singleton]; exact Polynomial.dvd_iff_isRoot.mpr h0
    have : algebraMap k[X] (Localization.Away d) d ∈ 𝔪 := hd_mem
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 this (IsLocalization.Away.algebraMap_isUnit d))
  have hp₂_α : Polynomial.eval α p₂ ≠ 0 := fun h0 => by
    have hp₂_mem : p₂ ∈ 𝔭 := by rw [hα, Ideal.mem_span_singleton]; exact Polynomial.dvd_iff_isRoot.mpr h0
    have h1 : algebraMap k[X] (Localization.Away d) p₂ ∈ 𝔪 := hp₂_mem
    have h2 : IsLocalization.mk' (Localization.Away d) p₂ yd₂ * algebraMap k[X] (Localization.Away d) (d ^ n₂) =
        algebraMap k[X] (Localization.Away d) p₂ := IsLocalization.mk'_spec (Localization.Away d) p₂ yd₂
    have h3 : IsLocalization.mk' (Localization.Away d) p₂ yd₂ ∈ 𝔪 := by
      have hmul : IsLocalization.mk' (Localization.Away d) p₂ yd₂ *
          algebraMap k[X] (Localization.Away d) (d ^ n₂) ∈ 𝔪 := by rw [h2]; exact h1
      exact (hmax.isPrime.mem_or_mem hmul).resolve_right fun hdn =>
        hmax.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 hdn (by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d).pow n₂))
    exact hs' h3
  let c : k := (Polynomial.eval α p₁ * (Polynomial.eval α d) ^ n₂) / (Polynomial.eval α p₂ * (Polynomial.eval α d) ^ n₁)
  refine ⟨c, ?_⟩
  change IsLocalRing.residue _ (algebraMap k _ c) = IsLocalRing.residue _ _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hs_unit : IsUnit (algebraMap (Localization.Away d) (Localization.AtPrime 𝔪)
      (IsLocalization.mk' (Localization.Away d) p₂ yd₂)) :=
    IsLocalization.map_units _ ⟨_, hs'⟩
  have hdn_unit : ∀ m : ℕ, IsUnit (algebraMap (Localization.Away d) (Localization.AtPrime 𝔪)
      (algebraMap k[X] (Localization.Away d) (d ^ m))) := fun m => by
    rw [map_pow, map_pow]; exact ((IsLocalization.Away.algebraMap_isUnit d).map _).pow m
  have hprod_mem : algebraMap (Localization.Away d) (Localization.AtPrime 𝔪)
      (algebraMap k[X] (Localization.Away d) (Polynomial.C c * p₂ * d ^ n₁ - p₁ * d ^ n₂)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) := by
    have hroot : Polynomial.eval α (Polynomial.C c * p₂ * d ^ n₁ - p₁ * d ^ n₂) = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, c]
      field_simp [hp₂_α, pow_ne_zero n₁ hd_α]; ring
    have hmem_p : Polynomial.C c * p₂ * d ^ n₁ - p₁ * d ^ n₂ ∈ 𝔭 := by
      rw [hα, Ideal.mem_span_singleton]; exact Polynomial.dvd_iff_isRoot.mpr hroot
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔪) 𝔪 _).mpr hmem_p
  have heq : (algebraMap k (Localization.AtPrime 𝔪) c -
      IsLocalization.mk' (Localization.AtPrime 𝔪)
        (IsLocalization.mk' (Localization.Away d) p₁ yd₁)
        ⟨IsLocalization.mk' (Localization.Away d) p₂ yd₂, hs'⟩) *
      (algebraMap (Localization.Away d) (Localization.AtPrime 𝔪)
        (IsLocalization.mk' (Localization.Away d) p₂ yd₂) *
        algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (algebraMap k[X] _ (d ^ n₁)) *
        algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (algebraMap k[X] _ (d ^ n₂))) =
      algebraMap (Localization.Away d) (Localization.AtPrime 𝔪)
        (algebraMap k[X] (Localization.Away d) (Polynomial.C c * p₂ * d ^ n₁ - p₁ * d ^ n₂)) := by
    have hmkS : IsLocalization.mk' (Localization.AtPrime 𝔪)
        (IsLocalization.mk' (Localization.Away d) p₁ yd₁)
        ⟨IsLocalization.mk' (Localization.Away d) p₂ yd₂, hs'⟩ *
        algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (IsLocalization.mk' (Localization.Away d) p₂ yd₂) =
        algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (IsLocalization.mk' (Localization.Away d) p₁ yd₁) :=
      IsLocalization.mk'_spec (Localization.AtPrime 𝔪)
        (IsLocalization.mk' (Localization.Away d) p₁ yd₁)
        ⟨IsLocalization.mk' (Localization.Away d) p₂ yd₂, hs'⟩
    have hmk1 : algebraMap (Localization.Away d) (Localization.AtPrime 𝔪)
        (IsLocalization.mk' (Localization.Away d) p₁ yd₁) *
        algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (algebraMap k[X] (Localization.Away d) (d ^ n₁)) =
        algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (algebraMap k[X] (Localization.Away d) p₁) := by
      rw [← map_mul]; exact congrArg _ (IsLocalization.mk'_spec (Localization.Away d) p₁ yd₁)
    have hmk2 : algebraMap (Localization.Away d) (Localization.AtPrime 𝔪)
        (IsLocalization.mk' (Localization.Away d) p₂ yd₂) *
        algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (algebraMap k[X] (Localization.Away d) (d ^ n₂)) =
        algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (algebraMap k[X] (Localization.Away d) p₂) := by
      rw [← map_mul]; exact congrArg _ (IsLocalization.mk'_spec (Localization.Away d) p₂ yd₂)
    simp only [map_sub, map_mul]
    calc _ = (algebraMap k (Localization.AtPrime 𝔪) c *
            (algebraMap _ _ (IsLocalization.mk' (Localization.Away d) p₂ yd₂) *
              algebraMap _ _ (algebraMap k[X] _ (d ^ n₂))) *
            algebraMap _ _ (algebraMap k[X] _ (d ^ n₁))) -
          ((IsLocalization.mk' (Localization.AtPrime 𝔪)
              (IsLocalization.mk' (Localization.Away d) p₁ yd₁)
              ⟨IsLocalization.mk' (Localization.Away d) p₂ yd₂, hs'⟩ *
            algebraMap _ _ (IsLocalization.mk' (Localization.Away d) p₂ yd₂)) *
            algebraMap _ _ (algebraMap k[X] _ (d ^ n₁)) *
            algebraMap _ _ (algebraMap k[X] _ (d ^ n₂))) := by ring
      _ = _ := by rw [hmk2, hmkS, hmk1]; rfl
  have hu_all : IsUnit (algebraMap (Localization.Away d) (Localization.AtPrime 𝔪)
      (IsLocalization.mk' (Localization.Away d) p₂ yd₂) *
      algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (algebraMap k[X] _ (d ^ n₁)) *
      algebraMap (Localization.Away d) (Localization.AtPrime 𝔪) (algebraMap k[X] _ (d ^ n₂))) :=
    (hs_unit.mul (hdn_unit n₁)).mul (hdn_unit n₂)
  change (algebraMap k (Localization.AtPrime 𝔪) c -
      IsLocalization.mk' (Localization.AtPrime 𝔪)
        (IsLocalization.mk' (Localization.Away d) p₁ yd₁)
        ⟨IsLocalization.mk' (Localization.Away d) p₂ yd₂, hs'⟩) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)
  exact ((IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_or_mem (heq.symm ▸ hprod_mem)).resolve_right
    (fun hm => (IsLocalRing.mem_maximalIdeal _).mp hm hu_all)

lemma isDomain_locAtPrime_away_hyper {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {g d : k[X]} (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) (hd : d ≠ 0)
    (𝔪 : Ideal (Localization.Away (algebraMap k[X] (HyperellipticAffineRing 1 g) d))) [𝔪.IsMaximal] :
    IsDomain (Localization.AtPrime 𝔪) := by
  let R := HyperellipticAffineRing 1 g
  let B := Localization.Away (algebraMap k[X] R d)
  have _ : IsDedekindDomain R := hyperellipticAffineRing_isDedekindDomain h2 hg_mon hg_sep hg_deg
  have hdR_ne : algebraMap k[X] R d ≠ 0 := fun h0 => hd (by
    have h1 := congrArg (fun z => (hyperellipticEquivQuadExt 1 g z).fst) h0
    rw [(hyperellipticEquivQuadExt 1 g).commutes d, map_zero] at h1
    exact h1)
  have hsub : Submonoid.powers (algebraMap k[X] R d) ≤ nonZeroDivisors R := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hdR_ne)
  have _ : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hsub
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime 𝔪) 𝔪.primeCompl_le_nonZeroDivisors

/-- Every maximal localization of `Localization.Away (algebraMap k[X] (HyperellipticAffineRing 1 g) d)`
(`g` monic separable of degree `≥ 1`, `d ≠ 0`, `k` algebraically closed, `2 ≠ 0`) is a DVR with
residue field `k`. -/
lemma isDVR_and_surj_residue_of_loc_hyper {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {g d : k[X]} (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) (hd : d ≠ 0)
    (𝔪 : Ideal (Localization.Away (algebraMap k[X] (HyperellipticAffineRing 1 g) d))) [hmax : 𝔪.IsMaximal] :
    let R := HyperellipticAffineRing 1 g
    let B := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.AtPrime 𝔪) :=
      ((algebraMap B (Localization.AtPrime 𝔪)).comp (algebraMap k B)).toAlgebra
    let _ : IsDomain (Localization.AtPrime 𝔪) := isDomain_locAtPrime_away_hyper h2 hg_mon hg_sep hg_deg hd 𝔪
    IsDomain (Localization.AtPrime 𝔪) ∧ IsDiscreteValuationRing (Localization.AtPrime 𝔪) ∧
      Function.Surjective ((IsLocalRing.residue (Localization.AtPrime 𝔪)).comp (algebraMap k (Localization.AtPrime 𝔪))) := by
  intro R B _ _ _
  have _ : IsDedekindDomain R := hyperellipticAffineRing_isDedekindDomain h2 hg_mon hg_sep hg_deg
  have hdR_ne : algebraMap k[X] R d ≠ 0 := fun h0 => hd (by
    have h1 := congrArg (fun z => (hyperellipticEquivQuadExt 1 g z).fst) h0
    rw [(hyperellipticEquivQuadExt 1 g).commutes d, map_zero] at h1
    exact h1)
  have hsub : Submonoid.powers (algebraMap k[X] R d) ≤ nonZeroDivisors R := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hdR_ne)
  have _ : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hsub
  have _ : IsDedekindDomain B := IsLocalization.isDedekindDomain R hsub B
  -- `B ≃ₐ[Localization.Away d] QuadExt (Localization.Away d) _` is finite over `A := Localization.Away d`!
  let A := Localization.Away d
  let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
  let _ : Algebra k[X] B := ((algebraMap R B).comp (algebraMap k[X] R)).toAlgebra
  have hd_u : IsUnit (algebraMap k[X] B d) := IsLocalization.Away.algebraMap_isUnit (algebraMap k[X] R d)
  let _ : Algebra A B := (IsLocalization.Away.lift d hd_u).toAlgebra
  have hmap_k : ∀ c : k, algebraMap A B (algebraMap k A c) = algebraMap k B c := fun c => by
    change IsLocalization.Away.lift d hd_u (algebraMap k[X] A (Polynomial.C c)) =
      algebraMap R B (algebraMap k R c)
    rw [IsLocalization.Away.lift_eq]; rfl
  let eQ : QuadExt A (algebraMap k[X] A g) ≃ₐ[k] B := quadExtAwayEquiv g d
  have heQ_fst : ∀ a : A, eQ ⟨a, 0⟩ = algebraMap A B a := fun a => by
    change IsLocalization.Away.lift d hd_u a +
      IsLocalization.Away.lift d hd_u (0 : A) * algebraMap R B (hyperellipticY 1 g) =
      IsLocalization.Away.lift d hd_u a
    rw [map_zero, zero_mul, add_zero]
  let eLin : B ≃ₗ[A] A × A :=
    { toFun := fun x => ((eQ.symm x).fst, (eQ.symm x).snd)
      invFun := fun p => eQ ⟨p.1, p.2⟩
      left_inv := fun x => eQ.apply_symm_apply x
      right_inv := fun p => by
        change ((eQ.symm (eQ ⟨p.1, p.2⟩)).fst, (eQ.symm (eQ ⟨p.1, p.2⟩)).snd) = p
        rw [eQ.symm_apply_apply]
      map_add' := fun x y => by
        change ((eQ.symm (x + y)).fst, (eQ.symm (x + y)).snd) =
          ((eQ.symm x).fst + (eQ.symm y).fst, (eQ.symm x).snd + (eQ.symm y).snd)
        rw [map_add]; rfl
      map_smul' := fun a x => by
        have hsmul : eQ.symm (a • x) = ⟨a * (eQ.symm x).fst, a * (eQ.symm x).snd⟩ := by
          apply eQ.injective; rw [AlgEquiv.apply_symm_apply]
          have : (⟨a * (eQ.symm x).fst, a * (eQ.symm x).snd⟩ : QuadExt A _) = ⟨a, 0⟩ * eQ.symm x := by
            ext <;> simp
          rw [this, map_mul, heQ_fst a, AlgEquiv.apply_symm_apply]; rfl
        rw [hsmul]; rfl }
  have _ : Module.Finite A B := Module.Finite.equiv eLin.symm
  have _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let 𝔪A : Ideal A := 𝔪.comap (algebraMap A B)
  have _ : 𝔪A.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) 𝔪
  have hA_props := isDVR_and_surj_residue_of_loc_poly hd 𝔪A
  have h𝔪_ne : 𝔪 ≠ ⊥ := fun hbot => by
    have h𝔪A_bot : 𝔪A = ⊥ := by
      ext a; rw [Ideal.mem_comap, hbot, Ideal.mem_bot, Ideal.mem_bot]
      refine ⟨fun ha => ?_, fun h0 => by rw [h0, map_zero]⟩
      have h1 : eLin (algebraMap A B a) = (a, 0) := by
        change ((eQ.symm (algebraMap A B a)).fst, (eQ.symm (algebraMap A B a)).snd) = (a, 0)
        rw [← heQ_fst a, eQ.symm_apply_apply]
      rw [ha, map_zero] at h1; exact (congrArg Prod.fst h1).symm
    have _ : IsDomain (Localization.AtPrime 𝔪A) := hA_props.1
    have hA_dvr : IsDiscreteValuationRing (Localization.AtPrime 𝔪A) := hA_props.2.1
    have hmax_bot : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪A) = ⊥ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr (le_trans h𝔪A_bot.le bot_le))
    exact hA_dvr.not_a_field' hmax_bot
  have _ : IsDiscreteValuationRing (Localization.AtPrime 𝔪) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B h𝔪_ne _
  refine ⟨inferInstance, inferInstance, ?_⟩
  -- `B ⧸ 𝔪` is generated over `k` by `y₀ = mk 𝔪 (eQ ⟨0, 1⟩)` whose square lies in `k`; since `k` is alg. closed, `y₀ ∈ k`!
  let _ : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let φ : k →+* (B ⧸ 𝔪) := (Ideal.Quotient.mk 𝔪).comp (algebraMap k B)
  have hsurj_A : ∀ a : A, ∃ c : k, algebraMap k A c - a ∈ 𝔪A := fun a => by
    obtain ⟨c, hc⟩ := hA_props.2.2 (IsLocalRing.residue _ (algebraMap A (Localization.AtPrime 𝔪A) a))
    refine ⟨c, ?_⟩
    have hc' : IsLocalRing.residue (Localization.AtPrime 𝔪A)
        (algebraMap A (Localization.AtPrime 𝔪A) (algebraMap k A c)) =
        IsLocalRing.residue (Localization.AtPrime 𝔪A) (algebraMap A (Localization.AtPrime 𝔪A) a) := hc
    have hker : algebraMap A (Localization.AtPrime 𝔪A) (algebraMap k A c - a) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪A) := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_sub, hc', sub_self]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔪A) 𝔪A _).mp hker
  have hsurj_AB : ∀ a : A, ∃ c : k, Ideal.Quotient.mk 𝔪 (algebraMap A B a) = φ c := fun a => by
    obtain ⟨c, hc⟩ := hsurj_A a
    refine ⟨c, ?_⟩
    have hmem : algebraMap k B c - algebraMap A B a ∈ 𝔪 := by
      rw [← hmap_k c, ← map_sub]
      exact hc
    exact (Ideal.Quotient.eq.mpr hmem).symm
  have hy₀_sq : eQ ⟨0, 1⟩ ^ 2 = algebraMap A B (algebraMap k[X] A g) := by
    rw [← map_pow, ← heQ_fst]
    congr 1; ext <;> simp [sq]
  obtain ⟨a₀, ha₀⟩ := hsurj_AB (algebraMap k[X] A g)
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq a₀ (by norm_num : 0 < 2)
  have hy₀_mem : ∃ r : k, Ideal.Quotient.mk 𝔪 (eQ ⟨0, 1⟩) = φ r := by
    have hsq : (Ideal.Quotient.mk 𝔪 (eQ ⟨0, 1⟩) - φ r₀) * (Ideal.Quotient.mk 𝔪 (eQ ⟨0, 1⟩) + φ r₀) = 0 := by
      have h1 : Ideal.Quotient.mk 𝔪 (eQ ⟨0, 1⟩) ^ 2 = φ r₀ ^ 2 := by
        rw [← map_pow, hy₀_sq, ha₀, ← map_pow, hr₀]
      linear_combination h1
    rcases mul_eq_zero.mp hsq with h | h
    · exact ⟨r₀, sub_eq_zero.mp h⟩
    · exact ⟨-r₀, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h⟩
  obtain ⟨r₀', hr₀'⟩ := hy₀_mem
  have hsurj_B : ∀ b : B, ∃ c : k, Ideal.Quotient.mk 𝔪 b = φ c := fun b => by
    have hb_eq : b = algebraMap A B (eQ.symm b).fst + algebraMap A B (eQ.symm b).snd * eQ ⟨0, 1⟩ := by
      have hdecomp : eQ.symm b = ⟨(eQ.symm b).fst, 0⟩ + ⟨(eQ.symm b).snd, 0⟩ * ⟨0, 1⟩ := by
        ext <;> simp
      conv_lhs => rw [← eQ.apply_symm_apply b, hdecomp]
      rw [map_add, map_mul, heQ_fst, heQ_fst]
    obtain ⟨c₁, hc₁⟩ := hsurj_AB (eQ.symm b).fst
    obtain ⟨c₂, hc₂⟩ := hsurj_AB (eQ.symm b).snd
    refine ⟨c₁ + c₂ * r₀', ?_⟩
    rw [hb_eq, map_add, map_mul, hc₁, hc₂, hr₀', map_add, map_mul]
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq 𝔪.primeCompl z
  obtain ⟨c₁, hc₁⟩ := hsurj_B b
  obtain ⟨c₂, hc₂⟩ := hsurj_B s
  have hc₂_ne : c₂ ≠ 0 := fun h0 => hs (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [hc₂, h0, map_zero]))
  refine ⟨c₁ / c₂, ?_⟩
  change IsLocalRing.residue _ (algebraMap k _ (c₁ / c₂)) = IsLocalRing.residue _ _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hs_u : IsUnit (algebraMap B (Localization.AtPrime 𝔪) s) := IsLocalization.map_units _ ⟨s, hs⟩
  have hdiff : algebraMap k B (c₁ / c₂) * s - b ∈ 𝔪 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
    change φ (c₁ / c₂) * Ideal.Quotient.mk 𝔪 s - Ideal.Quotient.mk 𝔪 b = 0
    rw [hc₁, hc₂, ← map_mul, div_mul_cancel₀ _ hc₂_ne, sub_self]
  have hprod : (algebraMap k (Localization.AtPrime 𝔪) (c₁ / c₂) -
      IsLocalization.mk' (Localization.AtPrime 𝔪) b ⟨s, hs⟩) * algebraMap B (Localization.AtPrime 𝔪) s =
      algebraMap B (Localization.AtPrime 𝔪) (algebraMap k B (c₁ / c₂) * s - b) := by
    rw [sub_mul, IsLocalization.mk'_spec, map_sub, map_mul]; rfl
  have hmem : algebraMap B (Localization.AtPrime 𝔪) (algebraMap k B (c₁ / c₂) * s - b) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔪) 𝔪 _).mpr hdiff
  exact ((IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_or_mem (hprod.symm ▸ hmem)).resolve_right
    fun hm => (IsLocalRing.mem_maximalIdeal _).mp hm hs_u

end BaseChangeAndTensor


end SimplyBranched.Conductors.DDMM
