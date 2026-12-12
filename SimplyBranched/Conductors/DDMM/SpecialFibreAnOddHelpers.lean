/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreCoverCharts

/-!
# Generic Odd-Annulus `QuadExt` & Fiber-Product Helpers

Purely abstract algebraic helpers for `SpecialFibreAnOddChart.lean`:
1. `quadExtEvalZero` + `quadExtEvalZero_surjective`: 1-node evaluation `QuadExt A h →ₐ[k] k`
   when `π h = 0`.
2. `fiberProdBaseFst`, `fiberProdBaseSnd`, `fiberProdBase_algebraMap`: pullbacks of the two
   projections of `(R ⊗[O] k) ≃ₐ[k] AlgFiberProd π₁ π₂` along `a ↦ a ⊗ₜ 1`.
3. `ker_evalLocAt_dvd` and `ringHom_eq_of_mul_add_zero`: small opaque localization / domain helpers.
4. `OddAnData` and its abstract isomorphism `OddAnData.fwd`, `OddAnData.inv`, `OddAnData.equiv`
   (`B ⊗[O] k ≃ₐ[k] AlgFiberProd D.evP D.evC`) together with `OddAnData.fwd_tmul_one` and
   `OddAnData.equiv_tmul_one`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial TensorProduct

universe u

section SpecialFibreAnOddHelpers

/-- One-point evaluation `QuadExt A h →ₐ[k] k` at a `k`-point `π : A →ₐ[k] k` where `π h = 0`. -/
def quadExtEvalZero {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (π : A →ₐ[k] k) {h : A} (hh : π h = 0) :
    let _ : Algebra k (QuadExt A h) := ((algebraMap A (QuadExt A h)).comp (algebraMap k A)).toAlgebra
    QuadExt A h →ₐ[k] k :=
  let _ : Algebra k (QuadExt A h) := ((algebraMap A (QuadExt A h)).comp (algebraMap k A)).toAlgebra
  { toFun := fun z => π z.fst
    map_one' := map_one π
    map_mul' := fun x y => by
      change π (x.fst * y.fst + h * x.snd * y.snd) = π x.fst * π y.fst
      rw [map_add, map_mul, map_mul, map_mul, hh, zero_mul, zero_mul, add_zero]
    map_zero' := map_zero π
    map_add' := fun x y => map_add π x.fst y.fst
    commutes' := fun r => π.commutes r }

lemma quadExtEvalZero_surjective {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (π : A →ₐ[k] k) {h : A} (hh : π h = 0) :
    Function.Surjective (quadExtEvalZero π hh) :=
  let _ : Algebra k (QuadExt A h) := ((algebraMap A (QuadExt A h)).comp (algebraMap k A)).toAlgebra
  fun r => ⟨algebraMap k (QuadExt A h) r, (quadExtEvalZero π hh).commutes r⟩

/-- First projection `R →+* A₁` of `(R ⊗[O] k) ≃ₐ[k] AlgFiberProd π₁ π₂` precomposed with `a ↦ a ⊗ₜ 1`. -/
def fiberProdBaseFst {O k R A₁ A₂ E : Type u} [CommRing O] [Field k] [Algebra O k]
    [CommRing R] [Algebra O R] [CommRing A₁] [CommRing A₂] [CommRing E]
    [Algebra k A₁] [Algebra k A₂] [Algebra k E]
    {π₁ : A₁ →ₐ[k] E} {π₂ : A₂ →ₐ[k] E}
    (e : let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (R ⊗[O] k) ≃ₐ[k] AlgFiberProd π₁ π₂) : R →+* A₁ :=
  let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  ((RingHom.fst A₁ A₂).comp (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom).comp
    (e.toRingHom.comp (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] k))

/-- Second projection `R →+* A₂` of `(R ⊗[O] k) ≃ₐ[k] AlgFiberProd π₁ π₂` precomposed with `a ↦ a ⊗ₜ 1`. -/
def fiberProdBaseSnd {O k R A₁ A₂ E : Type u} [CommRing O] [Field k] [Algebra O k]
    [CommRing R] [Algebra O R] [CommRing A₁] [CommRing A₂] [CommRing E]
    [Algebra k A₁] [Algebra k A₂] [Algebra k E]
    {π₁ : A₁ →ₐ[k] E} {π₂ : A₂ →ₐ[k] E}
    (e : let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (R ⊗[O] k) ≃ₐ[k] AlgFiberProd π₁ π₂) : R →+* A₂ :=
  let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  ((RingHom.snd A₁ A₂).comp (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom).comp
    (e.toRingHom.comp (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] k))

lemma fiberProdBase_algebraMap {O k R A₁ A₂ E : Type u} [CommRing O] [Field k] [Algebra O k]
    [CommRing R] [Algebra O R] [CommRing A₁] [CommRing A₂] [CommRing E]
    [Algebra k A₁] [Algebra k A₂] [Algebra k E]
    {π₁ : A₁ →ₐ[k] E} {π₂ : A₂ →ₐ[k] E}
    (e : let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (R ⊗[O] k) ≃ₐ[k] AlgFiberProd π₁ π₂) (r : O) :
    fiberProdBaseFst e (algebraMap O R r) = algebraMap k A₁ (algebraMap O k r) ∧
    fiberProdBaseSnd e (algebraMap O R r) = algebraMap k A₂ (algebraMap O k r) := by
  let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  have h1 : (algebraMap O R r) ⊗ₜ[O] (1 : k) = algebraMap k (R ⊗[O] k) (algebraMap O k r) := by
    rw [show algebraMap O R r = r • (1 : R) by rw [Algebra.smul_def, mul_one],
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  have h2 := congrArg e h1
  rw [AlgEquiv.commutes] at h2
  exact ⟨congrArg (fun z => z.1.1) h2, congrArg (fun z => z.1.2) h2⟩

/-- In `Localization.Away d`, every element vanishing under evaluation at `α` is divisible by `X - α`. -/
lemma ker_evalLocAt_dvd {k : Type u} [Field k] (α : k) {d : k[X]}
    (π : let _ : Algebra k (Localization.Away d) :=
        ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
      Localization.Away d →ₐ[k] k)
    (hπ : ∀ P : k[X], π (algebraMap k[X] (Localization.Away d) P) = P.eval α)
    (r : Localization.Away d) (hr : π r = 0) :
    ∃ r' : Localization.Away d,
      r = algebraMap k[X] (Localization.Away d) (Polynomial.X - Polynomial.C α) * r' := by
  let A := Localization.Away d
  let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
  obtain ⟨P, ⟨_, n, rfl⟩, hP⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) r
  let s : Submonoid.powers d := ⟨d ^ n, n, rfl⟩
  have hP0 : P.eval α = 0 := by
    have hmk := congrArg π (IsLocalization.mk'_spec A P s)
    rw [hP, map_mul, hr, zero_mul, hπ] at hmk
    exact hmk.symm
  obtain ⟨P', hP'⟩ := Polynomial.dvd_iff_isRoot.mpr hP0
  refine ⟨IsLocalization.mk' A P' s, ?_⟩
  have hu : IsUnit (algebraMap k[X] A (d ^ n)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d).pow n
  apply hu.mul_right_cancel
  rw [← hP, IsLocalization.mk'_spec A P s, mul_assoc, IsLocalization.mk'_spec A P' s, ← map_mul, ← hP']

/-- Opaque domain cancellation for a ring homomorphism killing one summand. -/
lemma ringHom_eq_of_mul_add_zero {R S : Type u} [CommRing R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {a b c d e u : R}
    (h : (a - b) * u + (c - d) * e = 0) (he : φ e = 0) (hu : φ u ≠ 0) :
    φ a = φ b := by
  have h0 := congrArg φ h
  rw [map_add, map_mul, map_mul, map_sub, he, mul_zero, add_zero, map_zero] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu)

/-- Abstract algebraic data for an odd-annulus cover chart
`(B ⊗[O] k) ≃ₐ[k] AlgFiberProd (quadExtEvalZero πU hhU) (quadExtEvalZero πV hhV)`. -/
structure OddAnData (O k A B AU AV : Type u)
    [CommRing O] [Field k] [Algebra O k]
    [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
    [CommRing AU] [Algebra k AU] [CommRing AV] [Algebra k AV]
    (πU : AU →ₐ[k] k) (πV : AV →ₐ[k] k) (hU : AU) (hV : AV) where
  eBase : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    (A ⊗[O] k) ≃ₐ[k] AlgFiberProd πU πV
  hhU : πU hU = 0
  hhV : πV hV = 0
  ϖh : O
  hϖh0 : algebraMap O k ϖh = 0
  uA : A
  vA : A
  dA : A
  xU : AU
  xV : AV
  hπU_xU : πU xU = 0
  hπV_xV : πV xV = 0
  hkerU : ∀ r : AU, πU r = 0 → ∃ r' : AU, r = xU * r'
  hkerV : ∀ r : AV, πV r = 0 → ∃ r' : AV, r = xV * r'
  hfU_u : fiberProdBaseFst eBase uA = xU
  hfV_u : fiberProdBaseSnd eBase uA = 0
  hfU_v : fiberProdBaseFst eBase vA = 0
  hfV_v : fiberProdBaseSnd eBase vA = xV
  uP : AUˣ
  uC : AVˣ
  hU_sq : fiberProdBaseFst eBase uA * fiberProdBaseFst eBase dA = hU * uP.1 ^ 2
  hV_sq : fiberProdBaseSnd eBase vA * fiberProdBaseSnd eBase dA = hV * uC.1 ^ 2
  inclA : A →ₐ[O] B
  yB : B
  zB : B
  hyB_sq : yB * yB = inclA (uA * dA)
  hzB_sq : zB * zB = inclA (vA * dA)
  hyzB : yB * zB = algebraMap O B ϖh * inclA dA
  hv_yB : inclA vA * yB = algebraMap O B ϖh * zB
  hu_zB : inclA uA * zB = algebraMap O B ϖh * yB
  hdecomp : ∀ x : B, ∃ a p q : A, x = inclA a + inclA p * yB + inclA q * zB
  huniq : ∀ a₁ p₁ q₁ a₂ p₂ q₂ : A,
    inclA a₁ + inclA p₁ * yB + inclA q₁ * zB = inclA a₂ + inclA p₂ * yB + inclA q₂ * zB →
    a₁ = a₂ ∧ fiberProdBaseFst eBase p₁ = fiberProdBaseFst eBase p₂ ∧
      fiberProdBaseSnd eBase q₁ = fiberProdBaseSnd eBase q₂

section OddAnDataTheory

variable {O k A B AU AV : Type u}
  [CommRing O] [Field k] [Algebra O k]
  [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
  [CommRing AU] [Algebra k AU] [CommRing AV] [Algebra k AV]
  {πU : AU →ₐ[k] k} {πV : AV →ₐ[k] k} {hU : AU} {hV : AV}
  (D : OddAnData O k A B AU AV πU πV hU hV)

def OddAnData.fU : A →+* AU := fiberProdBaseFst D.eBase
def OddAnData.fV : A →+* AV := fiberProdBaseSnd D.eBase

def OddAnData.evP :
    let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
    QuadExt AU hU →ₐ[k] k :=
  quadExtEvalZero πU D.hhU

def OddAnData.evC :
    let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
    QuadExt AV hV →ₐ[k] k :=
  quadExtEvalZero πV D.hhV

lemma OddAnData.fU_ϖh : D.fU (algebraMap O A D.ϖh) = 0 := by
  dsimp only [OddAnData.fU]
  rw [(fiberProdBase_algebraMap D.eBase D.ϖh).1, D.hϖh0, map_zero]

lemma OddAnData.fV_ϖh : D.fV (algebraMap O A D.ϖh) = 0 := by
  dsimp only [OddAnData.fV]
  rw [(fiberProdBase_algebraMap D.eBase D.ϖh).2, D.hϖh0, map_zero]

def OddAnData.aOf (x : B) : A := (D.hdecomp x).choose
def OddAnData.pOf (x : B) : A := (D.hdecomp x).choose_spec.choose
def OddAnData.qOf (x : B) : A := (D.hdecomp x).choose_spec.choose_spec.choose

lemma OddAnData.decomp_eq (x : B) :
    x = D.inclA (D.aOf x) + D.inclA (D.pOf x) * D.yB + D.inclA (D.qOf x) * D.zB :=
  (D.hdecomp x).choose_spec.choose_spec.choose_spec

lemma OddAnData.aOf_eq (x : B) {a p q : A}
    (h : x = D.inclA a + D.inclA p * D.yB + D.inclA q * D.zB) :
    D.aOf x = a :=
  (D.huniq _ _ _ _ _ _ ((D.decomp_eq x).symm.trans h)).1

lemma OddAnData.fU_pOf_eq (x : B) {a p q : A}
    (h : x = D.inclA a + D.inclA p * D.yB + D.inclA q * D.zB) :
    D.fU (D.pOf x) = D.fU p :=
  (D.huniq _ _ _ _ _ _ ((D.decomp_eq x).symm.trans h)).2.1

lemma OddAnData.fV_qOf_eq (x : B) {a p q : A}
    (h : x = D.inclA a + D.inclA p * D.yB + D.inclA q * D.zB) :
    D.fV (D.qOf x) = D.fV q :=
  (D.huniq _ _ _ _ _ _ ((D.decomp_eq x).symm.trans h)).2.2

lemma OddAnData.mul_decomp (a₁ p₁ q₁ a₂ p₂ q₂ : A) :
    (D.inclA a₁ + D.inclA p₁ * D.yB + D.inclA q₁ * D.zB) *
      (D.inclA a₂ + D.inclA p₂ * D.yB + D.inclA q₂ * D.zB) =
    D.inclA (a₁ * a₂ + p₁ * p₂ * (D.uA * D.dA) + q₁ * q₂ * (D.vA * D.dA) +
      (p₁ * q₂ + q₁ * p₂) * (algebraMap O A D.ϖh * D.dA)) +
    D.inclA (a₁ * p₂ + p₁ * a₂) * D.yB +
    D.inclA (a₁ * q₂ + q₁ * a₂) * D.zB := by
  have hy2 : D.yB * D.yB = D.inclA D.uA * D.inclA D.dA := by rw [D.hyB_sq, map_mul]
  have hz2 : D.zB * D.zB = D.inclA D.vA * D.inclA D.dA := by rw [D.hzB_sq, map_mul]
  have hyz : D.yB * D.zB = D.inclA (algebraMap O A D.ϖh) * D.inclA D.dA := by
    rw [D.hyzB, AlgHom.commutes]
  simp only [map_add, map_mul]
  linear_combination (D.inclA p₁ * D.inclA p₂) * hy2 +
    (D.inclA q₁ * D.inclA q₂) * hz2 +
    (D.inclA p₁ * D.inclA q₂ + D.inclA q₁ * D.inclA p₂) * hyz

lemma OddAnData.decomp_mul (x y : B) :
    x * y =
    D.inclA (D.aOf x * D.aOf y + D.pOf x * D.pOf y * (D.uA * D.dA) +
      D.qOf x * D.qOf y * (D.vA * D.dA) +
      (D.pOf x * D.qOf y + D.qOf x * D.pOf y) * (algebraMap O A D.ϖh * D.dA)) +
    D.inclA (D.aOf x * D.pOf y + D.pOf x * D.aOf y) * D.yB +
    D.inclA (D.aOf x * D.qOf y + D.qOf x * D.aOf y) * D.zB := by
  conv_lhs => rw [D.decomp_eq x, D.decomp_eq y]
  exact D.mul_decomp (D.aOf x) (D.pOf x) (D.qOf x) (D.aOf y) (D.pOf y) (D.qOf y)

lemma OddAnData.decomp_add (x y : B) :
    x + y = D.inclA (D.aOf x + D.aOf y) + D.inclA (D.pOf x + D.pOf y) * D.yB +
      D.inclA (D.qOf x + D.qOf y) * D.zB := by
  conv_lhs => rw [D.decomp_eq x, D.decomp_eq y]
  simp only [map_add]; ring

def OddAnData.toD1 : B →+* QuadExt AU hU where
  toFun x := ⟨D.fU (D.aOf x), D.fU (D.pOf x) * D.uP.1⟩
  map_one' := by
    have h1 : (1 : B) = D.inclA 1 + D.inclA 0 * D.yB + D.inclA 0 * D.zB := by simp
    exact QuadExt.ext (by rw [D.aOf_eq 1 h1, map_one]; rfl) (by rw [D.fU_pOf_eq 1 h1, map_zero, zero_mul]; rfl)
  map_mul' x y := QuadExt.ext
    (by
      change D.fU (D.aOf (x * y)) =
        D.fU (D.aOf x) * D.fU (D.aOf y) + hU * (D.fU (D.pOf x) * D.uP.1) * (D.fU (D.pOf y) * D.uP.1)
      rw [D.aOf_eq (x * y) (D.decomp_mul x y)]
      have hv0 : D.fU D.vA = 0 := D.hfU_v
      simp only [map_add, map_mul, hv0, D.fU_ϖh, zero_mul, mul_zero, add_zero]
      have hsq : D.fU D.uA * D.fU D.dA = hU * D.uP.1 ^ 2 := D.hU_sq
      linear_combination (D.fU (D.pOf x) * D.fU (D.pOf y)) * hsq)
    (by
      change D.fU (D.pOf (x * y)) * D.uP.1 =
        D.fU (D.aOf x) * (D.fU (D.pOf y) * D.uP.1) + (D.fU (D.pOf x) * D.uP.1) * D.fU (D.aOf y)
      rw [D.fU_pOf_eq (x * y) (D.decomp_mul x y)]
      simp only [map_add, map_mul]; ring)
  map_zero' := by
    have h0 : (0 : B) = D.inclA 0 + D.inclA 0 * D.yB + D.inclA 0 * D.zB := by simp
    exact QuadExt.ext (by rw [D.aOf_eq 0 h0, map_zero]; rfl) (by rw [D.fU_pOf_eq 0 h0, map_zero, zero_mul]; rfl)
  map_add' x y := QuadExt.ext
    (by rw [D.aOf_eq (x + y) (D.decomp_add x y), map_add]; rfl)
    (by rw [D.fU_pOf_eq (x + y) (D.decomp_add x y), map_add, add_mul]; rfl)

def OddAnData.toD2 : B →+* QuadExt AV hV where
  toFun x := ⟨D.fV (D.aOf x), D.fV (D.qOf x) * D.uC.1⟩
  map_one' := by
    have h1 : (1 : B) = D.inclA 1 + D.inclA 0 * D.yB + D.inclA 0 * D.zB := by simp
    exact QuadExt.ext (by rw [D.aOf_eq 1 h1, map_one]; rfl) (by rw [D.fV_qOf_eq 1 h1, map_zero, zero_mul]; rfl)
  map_mul' x y := QuadExt.ext
    (by
      change D.fV (D.aOf (x * y)) =
        D.fV (D.aOf x) * D.fV (D.aOf y) + hV * (D.fV (D.qOf x) * D.uC.1) * (D.fV (D.qOf y) * D.uC.1)
      rw [D.aOf_eq (x * y) (D.decomp_mul x y)]
      have hu0 : D.fV D.uA = 0 := D.hfV_u
      simp only [map_add, map_mul, hu0, D.fV_ϖh, zero_mul, mul_zero, add_zero]
      have hsq : D.fV D.vA * D.fV D.dA = hV * D.uC.1 ^ 2 := D.hV_sq
      linear_combination (D.fV (D.qOf x) * D.fV (D.qOf y)) * hsq)
    (by
      change D.fV (D.qOf (x * y)) * D.uC.1 =
        D.fV (D.aOf x) * (D.fV (D.qOf y) * D.uC.1) + (D.fV (D.qOf x) * D.uC.1) * D.fV (D.aOf y)
      rw [D.fV_qOf_eq (x * y) (D.decomp_mul x y)]
      simp only [map_add, map_mul]; ring)
  map_zero' := by
    have h0 : (0 : B) = D.inclA 0 + D.inclA 0 * D.yB + D.inclA 0 * D.zB := by simp
    exact QuadExt.ext (by rw [D.aOf_eq 0 h0, map_zero]; rfl) (by rw [D.fV_qOf_eq 0 h0, map_zero, zero_mul]; rfl)
  map_add' x y := QuadExt.ext
    (by rw [D.aOf_eq (x + y) (D.decomp_add x y), map_add]; rfl)
    (by rw [D.fV_qOf_eq (x + y) (D.decomp_add x y), map_add, add_mul]; rfl)

def OddAnData.toFPAlg :
    let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
    let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
    let _ : Algebra O (AlgFiberProd D.evP D.evC) :=
      ((algebraMap k (AlgFiberProd D.evP D.evC)).comp (algebraMap O k)).toAlgebra
    B →ₐ[O] AlgFiberProd D.evP D.evC :=
  let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
  let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
  let _ : Algebra O (AlgFiberProd D.evP D.evC) :=
    ((algebraMap k (AlgFiberProd D.evP D.evC)).comp (algebraMap O k)).toAlgebra
  { toFun := fun x => ⟨(D.toD1 x, D.toD2 x), (D.eBase (D.aOf x ⊗ₜ[O] (1 : k))).2⟩
    map_one' := Subtype.ext (Prod.ext (map_one D.toD1) (map_one D.toD2))
    map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul D.toD1 _ _) (map_mul D.toD2 _ _))
    map_zero' := Subtype.ext (Prod.ext (map_zero D.toD1) (map_zero D.toD2))
    map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add D.toD1 _ _) (map_add D.toD2 _ _))
    commutes' := fun r => by
      have hr : algebraMap O B r = D.inclA (algebraMap O A r) + D.inclA 0 * D.yB + D.inclA 0 * D.zB := by
        simp [AlgHom.commutes]
      exact Subtype.ext (Prod.ext
        (QuadExt.ext
          (by
            change D.fU (D.aOf (algebraMap O B r)) = algebraMap k AU (algebraMap O k r)
            rw [D.aOf_eq _ hr]; exact (fiberProdBase_algebraMap D.eBase r).1)
          (by
            change D.fU (D.pOf (algebraMap O B r)) * D.uP.1 = 0
            rw [D.fU_pOf_eq _ hr, map_zero, zero_mul]))
        (QuadExt.ext
          (by
            change D.fV (D.aOf (algebraMap O B r)) = algebraMap k AV (algebraMap O k r)
            rw [D.aOf_eq _ hr]; exact (fiberProdBase_algebraMap D.eBase r).2)
          (by
            change D.fV (D.qOf (algebraMap O B r)) * D.uC.1 = 0
            rw [D.fV_qOf_eq _ hr, map_zero, zero_mul]))) }

def OddAnData.fwd :
    let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
    let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
    (B ⊗[O] k) →ₐ[k] AlgFiberProd D.evP D.evC :=
  let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
  let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
  let _ : Algebra O (AlgFiberProd D.evP D.evC) :=
    ((algebraMap k (AlgFiberProd D.evP D.evC)).comp (algebraMap O k)).toAlgebra
  have _ : IsScalarTower O k (AlgFiberProd D.evP D.evC) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  { toRingHom := (Algebra.TensorProduct.lift D.toFPAlg
      ((Algebra.ofId k (AlgFiberProd D.evP D.evC)).restrictScalars O)
      (fun _ _ => Commute.all _ _)).toRingHom
    commutes' := fun r => by
      change Algebra.TensorProduct.lift D.toFPAlg
        ((Algebra.ofId k (AlgFiberProd D.evP D.evC)).restrictScalars O)
        (fun _ _ => Commute.all _ _) (1 ⊗ₜ[O] r) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl }

lemma OddAnData.fwd_tmul_one (x : B) {a p q : A}
    (h : x = D.inclA a + D.inclA p * D.yB + D.inclA q * D.zB) :
    (D.fwd (x ⊗ₜ[O] (1 : k))).1 = (⟨D.fU a, D.fU p * D.uP.1⟩, ⟨D.fV a, D.fV q * D.uC.1⟩) := by
  let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
  let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
  let _ : Algebra O (AlgFiberProd D.evP D.evC) :=
    ((algebraMap k (AlgFiberProd D.evP D.evC)).comp (algebraMap O k)).toAlgebra
  have _ : IsScalarTower O k (AlgFiberProd D.evP D.evC) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (Algebra.TensorProduct.lift D.toFPAlg
    ((Algebra.ofId k (AlgFiberProd D.evP D.evC)).restrictScalars O)
    (fun _ _ => Commute.all _ _) (x ⊗ₜ[O] (1 : k))).1 = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  exact Prod.ext
    (QuadExt.ext (congrArg D.fU (D.aOf_eq x h)) (congrArg (· * D.uP.1) (D.fU_pOf_eq x h)))
    (QuadExt.ext (congrArg D.fV (D.aOf_eq x h)) (congrArg (· * D.uC.1) (D.fV_qOf_eq x h)))

def OddAnData.inclT :
    let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    (A ⊗[O] k) →ₐ[k] (B ⊗[O] k) :=
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  { toRingHom := (Algebra.TensorProduct.map D.inclA (AlgHom.id O k)).toRingHom
    commutes' := fun r => by change (D.inclA 1) ⊗ₜ[O] r = 1 ⊗ₜ[O] r; rw [map_one] }

lemma OddAnData.inclT_tmul (a : A) (r : k) :
    D.inclT (a ⊗ₜ[O] r) = (D.inclA a) ⊗ₜ[O] r :=
  Algebra.TensorProduct.map_tmul D.inclA (AlgHom.id O k) a r

def OddAnData.bToT :
    let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    AlgFiberProd πU πV →ₐ[k] (B ⊗[O] k) :=
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  D.inclT.comp D.eBase.symm.toAlgHom

def OddAnData.yT : B ⊗[O] k := D.yB ⊗ₜ[O] (1 : k)
def OddAnData.zT : B ⊗[O] k := D.zB ⊗ₜ[O] (1 : k)

def OddAnData.liftU : AU →ₐ[k] AlgFiberProd πU πV :=
  let _ := D
  { toFun := fun a => ⟨(a, algebraMap k AV (πU a)), (πV.commutes (πU a)).symm⟩
    map_one' := Subtype.ext (Prod.ext rfl (by simp))
    map_mul' := fun _ _ => Subtype.ext (Prod.ext rfl (by simp))
    map_zero' := Subtype.ext (Prod.ext rfl (by simp))
    map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (by simp))
    commutes' := fun _ => Subtype.ext (Prod.ext rfl (by simp)) }

def OddAnData.liftV : AV →ₐ[k] AlgFiberProd πU πV :=
  let _ := D
  { toFun := fun b => ⟨(algebraMap k AU (πV b), b), πU.commutes (πV b)⟩
    map_one' := Subtype.ext (Prod.ext (by simp) rfl)
    map_mul' := fun _ _ => Subtype.ext (Prod.ext (by simp) rfl)
    map_zero' := Subtype.ext (Prod.ext (by simp) rfl)
    map_add' := fun _ _ => Subtype.ext (Prod.ext (by simp) rfl)
    commutes' := fun _ => Subtype.ext (Prod.ext (by simp) rfl) }

lemma OddAnData.ϖh_mul_tmul (x : B) :
    (algebraMap O B D.ϖh * x) ⊗ₜ[O] (1 : k) = 0 := by
  rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, D.hϖh0, zero_mul,
    TensorProduct.tmul_zero]

lemma OddAnData.yT_mul_zT : D.yT * D.zT = 0 := by
  dsimp only [OddAnData.yT, OddAnData.zT]
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, D.hyzB, D.ϖh_mul_tmul]

lemma OddAnData.xV_mul_yT :
    D.bToT ⟨(0, D.xV), by change πU 0 = πV D.xV; rw [map_zero, D.hπV_xV]⟩ * D.yT = 0 := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  have hv : D.eBase.symm ⟨(0, D.xV), by change πU 0 = πV D.xV; rw [map_zero, D.hπV_xV]⟩ =
      D.vA ⊗ₜ[O] (1 : k) :=
    D.eBase.injective (by
      rw [AlgEquiv.apply_symm_apply]
      exact Subtype.ext (Prod.ext D.hfU_v.symm D.hfV_v.symm))
  change D.inclT (D.eBase.symm _) * D.yT = 0
  rw [hv, D.inclT_tmul]
  dsimp only [OddAnData.yT]
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, D.hv_yB, D.ϖh_mul_tmul]

lemma OddAnData.xU_mul_zT :
    D.bToT ⟨(D.xU, 0), by change πU D.xU = πV 0; rw [D.hπU_xU, map_zero]⟩ * D.zT = 0 := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  have hu : D.eBase.symm ⟨(D.xU, 0), by change πU D.xU = πV 0; rw [D.hπU_xU, map_zero]⟩ =
      D.uA ⊗ₜ[O] (1 : k) :=
    D.eBase.injective (by
      rw [AlgEquiv.apply_symm_apply]
      exact Subtype.ext (Prod.ext D.hfU_u.symm D.hfV_u.symm))
  change D.inclT (D.eBase.symm _) * D.zT = 0
  rw [hu, D.inclT_tmul]
  dsimp only [OddAnData.zT]
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, D.hu_zB, D.ϖh_mul_tmul]

lemma OddAnData.bToT_mul_yT (q : AlgFiberProd πU πV) :
    D.bToT q * D.yT = D.bToT (D.liftU q.1.1) * D.yT := by
  suffices h : D.bToT (q - D.liftU q.1.1) * D.yT = 0 by
    rw [map_sub, sub_mul] at h; exact sub_eq_zero.mp h
  let r : AV := q.1.2 - algebraMap k AV (πU q.1.1)
  have hr0 : πV r = 0 := by
    dsimp only [r]; rw [map_sub, πV.commutes]; exact sub_eq_zero.mpr q.2.symm
  obtain ⟨r', hr'⟩ := D.hkerV r hr0
  have hdiff : q - D.liftU q.1.1 =
      ⟨(0, D.xV), by change πU 0 = πV D.xV; rw [map_zero, D.hπV_xV]⟩ * D.liftV r' :=
    Subtype.ext (Prod.ext (by change q.1.1 - q.1.1 = 0 * _; rw [sub_self, zero_mul])
      (by change r = D.xV * r'; exact hr'))
  rw [hdiff, map_mul, mul_comm _ (D.bToT (D.liftV r')), mul_assoc, D.xV_mul_yT, mul_zero]

lemma OddAnData.bToT_mul_zT (q : AlgFiberProd πU πV) :
    D.bToT q * D.zT = D.bToT (D.liftV q.1.2) * D.zT := by
  suffices h : D.bToT (q - D.liftV q.1.2) * D.zT = 0 by
    rw [map_sub, sub_mul] at h; exact sub_eq_zero.mp h
  let r : AU := q.1.1 - algebraMap k AU (πV q.1.2)
  have hr0 : πU r = 0 := by
    dsimp only [r]; rw [map_sub, πU.commutes]; exact sub_eq_zero.mpr q.2
  obtain ⟨r', hr'⟩ := D.hkerU r hr0
  have hdiff : q - D.liftV q.1.2 =
      ⟨(D.xU, 0), by change πU D.xU = πV 0; rw [D.hπU_xU, map_zero]⟩ * D.liftU r' :=
    Subtype.ext (Prod.ext (by change r = D.xU * r'; exact hr')
      (by change q.1.2 - q.1.2 = 0 * _; rw [sub_self, zero_mul]))
  rw [hdiff, map_mul, mul_comm _ (D.bToT (D.liftU r')), mul_assoc, D.xU_mul_zT, mul_zero]

lemma OddAnData.yT_sq :
    D.bToT (D.liftU ((D.uP⁻¹ : AUˣ).1 ^ 2)) * (D.yT * D.yT) =
      D.bToT ⟨(hU, 0), by change πU hU = πV 0; rw [D.hhU, map_zero]⟩ := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  have hy2 : D.yT * D.yT =
      D.bToT ⟨(D.fU D.uA * D.fU D.dA, 0), by
        change πU (D.fU D.uA * D.fU D.dA) = πV 0
        rw [map_mul, show D.fU D.uA = D.xU from D.hfU_u, D.hπU_xU, zero_mul, map_zero]⟩ := by
    have he : D.eBase ((D.uA * D.dA) ⊗ₜ[O] (1 : k)) =
        ⟨(D.fU D.uA * D.fU D.dA, 0), by
          change πU (D.fU D.uA * D.fU D.dA) = πV 0
          rw [map_mul, show D.fU D.uA = D.xU from D.hfU_u, D.hπU_xU, zero_mul, map_zero]⟩ :=
      Subtype.ext (Prod.ext (map_mul D.fU D.uA D.dA)
        (by
          change D.fV (D.uA * D.dA) = 0
          rw [map_mul, show D.fV D.uA = 0 from D.hfV_u, zero_mul]))
    dsimp only [OddAnData.yT]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, D.hyB_sq, ← D.inclT_tmul]
    change D.inclT ((D.uA * D.dA) ⊗ₜ[O] (1 : k)) = D.inclT (D.eBase.symm _)
    rw [← he, AlgEquiv.symm_apply_apply]
  rw [hy2, ← map_mul]
  congr 1
  apply Subtype.ext; apply Prod.ext
  · change (D.uP⁻¹ : AUˣ).1 ^ 2 * (D.fU D.uA * D.fU D.dA) = hU
    have hsq : D.fU D.uA * D.fU D.dA = hU * D.uP.1 ^ 2 := D.hU_sq
    rw [hsq, mul_comm hU, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  · change algebraMap k AV (πU ((D.uP⁻¹ : AUˣ).1 ^ 2)) * 0 = 0
    exact mul_zero _

lemma OddAnData.zT_sq :
    D.bToT (D.liftV ((D.uC⁻¹ : AVˣ).1 ^ 2)) * (D.zT * D.zT) =
      D.bToT ⟨(0, hV), by change πU 0 = πV hV; rw [map_zero, D.hhV]⟩ := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  have hz2 : D.zT * D.zT =
      D.bToT ⟨(0, D.fV D.vA * D.fV D.dA), by
        change πU 0 = πV (D.fV D.vA * D.fV D.dA)
        rw [map_zero, map_mul, show D.fV D.vA = D.xV from D.hfV_v, D.hπV_xV, zero_mul]⟩ := by
    have he : D.eBase ((D.vA * D.dA) ⊗ₜ[O] (1 : k)) =
        ⟨(0, D.fV D.vA * D.fV D.dA), by
          change πU 0 = πV (D.fV D.vA * D.fV D.dA)
          rw [map_zero, map_mul, show D.fV D.vA = D.xV from D.hfV_v, D.hπV_xV, zero_mul]⟩ :=
      Subtype.ext (Prod.ext
        (by
          change D.fU (D.vA * D.dA) = 0
          rw [map_mul, show D.fU D.vA = 0 from D.hfU_v, zero_mul])
        (map_mul D.fV D.vA D.dA))
    dsimp only [OddAnData.zT]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, D.hzB_sq, ← D.inclT_tmul]
    change D.inclT ((D.vA * D.dA) ⊗ₜ[O] (1 : k)) = D.inclT (D.eBase.symm _)
    rw [← he, AlgEquiv.symm_apply_apply]
  rw [hz2, ← map_mul]
  congr 1
  apply Subtype.ext; apply Prod.ext
  · change algebraMap k AU (πV ((D.uC⁻¹ : AVˣ).1 ^ 2)) * 0 = 0
    exact mul_zero _
  · change (D.uC⁻¹ : AVˣ).1 ^ 2 * (D.fV D.vA * D.fV D.dA) = hV
    have hsq : D.fV D.vA * D.fV D.dA = hV * D.uC.1 ^ 2 := D.hV_sq
    rw [hsq, mul_comm hV, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

def OddAnData.invFun :
    let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
    let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
    AlgFiberProd D.evP D.evC → (B ⊗[O] k) :=
  fun z =>
    D.bToT ⟨(z.1.1.fst, z.1.2.fst), z.2⟩ +
    D.bToT (D.liftU (z.1.1.snd * (D.uP⁻¹ : AUˣ).1)) * D.yT +
    D.bToT (D.liftV (z.1.2.snd * (D.uC⁻¹ : AVˣ).1)) * D.zT

lemma OddAnData.invFun_mul :
    let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
    let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
    ∀ x y : AlgFiberProd D.evP D.evC, D.invFun (x * y) = D.invFun x * D.invFun y := by
  intro _ _ x y
  let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let qx : AlgFiberProd πU πV := ⟨(x.1.1.fst, x.1.2.fst), x.2⟩
  let qy : AlgFiberProd πU πV := ⟨(y.1.1.fst, y.1.2.fst), y.2⟩
  have hcomp_add :
      (⟨((x * y).1.1.fst, (x * y).1.2.fst), (x * y).2⟩ : AlgFiberProd πU πV) =
      qx * qy +
      D.liftU (x.1.1.snd * y.1.1.snd) * ⟨(hU, 0), by change πU hU = πV 0; rw [D.hhU, map_zero]⟩ +
      D.liftV (x.1.2.snd * y.1.2.snd) * ⟨(0, hV), by change πU 0 = πV hV; rw [map_zero, D.hhV]⟩ :=
    Subtype.ext (Prod.ext
      (by
        change x.1.1.fst * y.1.1.fst + hU * x.1.1.snd * y.1.1.snd =
          x.1.1.fst * y.1.1.fst + x.1.1.snd * y.1.1.snd * hU + algebraMap k AU _ * 0
        ring)
      (by
        change x.1.2.fst * y.1.2.fst + hV * x.1.2.snd * y.1.2.snd =
          x.1.2.fst * y.1.2.fst + algebraMap k AV _ * 0 + x.1.2.snd * y.1.2.snd * hV
        ring))
  have hmul_sndU : D.bToT (D.liftU ((x * y).1.1.snd * (D.uP⁻¹ : AUˣ).1)) * D.yT =
      D.bToT qx * (D.bToT (D.liftU (y.1.1.snd * (D.uP⁻¹ : AUˣ).1)) * D.yT) +
      D.bToT qy * (D.bToT (D.liftU (x.1.1.snd * (D.uP⁻¹ : AUˣ).1)) * D.yT) := by
    have hlin : (x * y).1.1.snd * (D.uP⁻¹ : AUˣ).1 =
        x.1.1.fst * (y.1.1.snd * (D.uP⁻¹ : AUˣ).1) + y.1.1.fst * (x.1.1.snd * (D.uP⁻¹ : AUˣ).1) := by
      change (x.1.1.fst * y.1.1.snd + x.1.1.snd * y.1.1.fst) * (D.uP⁻¹ : AUˣ).1 = _; ring
    rw [hlin, map_add D.liftU, map_mul D.liftU x.1.1.fst, map_mul D.liftU y.1.1.fst,
      map_add D.bToT, map_mul D.bToT, map_mul D.bToT, add_mul]
    have h1 : D.bToT (D.liftU x.1.1.fst) * D.yT = D.bToT qx * D.yT := (D.bToT_mul_yT qx).symm
    have h2 : D.bToT (D.liftU y.1.1.fst) * D.yT = D.bToT qy * D.yT := (D.bToT_mul_yT qy).symm
    linear_combination D.bToT (D.liftU (y.1.1.snd * (D.uP⁻¹ : AUˣ).1)) * h1 +
      D.bToT (D.liftU (x.1.1.snd * (D.uP⁻¹ : AUˣ).1)) * h2
  have hmul_sndV : D.bToT (D.liftV ((x * y).1.2.snd * (D.uC⁻¹ : AVˣ).1)) * D.zT =
      D.bToT qx * (D.bToT (D.liftV (y.1.2.snd * (D.uC⁻¹ : AVˣ).1)) * D.zT) +
      D.bToT qy * (D.bToT (D.liftV (x.1.2.snd * (D.uC⁻¹ : AVˣ).1)) * D.zT) := by
    have hlin : (x * y).1.2.snd * (D.uC⁻¹ : AVˣ).1 =
        x.1.2.fst * (y.1.2.snd * (D.uC⁻¹ : AVˣ).1) + y.1.2.fst * (x.1.2.snd * (D.uC⁻¹ : AVˣ).1) := by
      change (x.1.2.fst * y.1.2.snd + x.1.2.snd * y.1.2.fst) * (D.uC⁻¹ : AVˣ).1 = _; ring
    rw [hlin, map_add D.liftV, map_mul D.liftV x.1.2.fst, map_mul D.liftV y.1.2.fst,
      map_add D.bToT, map_mul D.bToT, map_mul D.bToT, add_mul]
    have h1 : D.bToT (D.liftV x.1.2.fst) * D.zT = D.bToT qx * D.zT := (D.bToT_mul_zT qx).symm
    have h2 : D.bToT (D.liftV y.1.2.fst) * D.zT = D.bToT qy * D.zT := (D.bToT_mul_zT qy).symm
    linear_combination D.bToT (D.liftV (y.1.2.snd * (D.uC⁻¹ : AVˣ).1)) * h1 +
      D.bToT (D.liftV (x.1.2.snd * (D.uC⁻¹ : AVˣ).1)) * h2
  have hsqU_eq : D.bToT (D.liftU (x.1.1.snd * y.1.1.snd)) * (D.bToT (D.liftU ((D.uP⁻¹ : AUˣ).1 ^ 2)) * (D.yT * D.yT)) =
      (D.bToT (D.liftU (x.1.1.snd * (D.uP⁻¹ : AUˣ).1)) * D.yT) *
      (D.bToT (D.liftU (y.1.1.snd * (D.uP⁻¹ : AUˣ).1)) * D.yT) := by
    have hm : x.1.1.snd * y.1.1.snd * (D.uP⁻¹ : AUˣ).1 ^ 2 =
        (x.1.1.snd * (D.uP⁻¹ : AUˣ).1) * (y.1.1.snd * (D.uP⁻¹ : AUˣ).1) := by ring
    have hb : D.bToT (D.liftU (x.1.1.snd * y.1.1.snd)) * D.bToT (D.liftU ((D.uP⁻¹ : AUˣ).1 ^ 2)) =
        D.bToT (D.liftU (x.1.1.snd * (D.uP⁻¹ : AUˣ).1)) * D.bToT (D.liftU (y.1.1.snd * (D.uP⁻¹ : AUˣ).1)) := by
      rw [← map_mul, ← map_mul, hm, map_mul, map_mul]
    linear_combination (D.yT * D.yT) * hb
  have hsqV_eq : D.bToT (D.liftV (x.1.2.snd * y.1.2.snd)) * (D.bToT (D.liftV ((D.uC⁻¹ : AVˣ).1 ^ 2)) * (D.zT * D.zT)) =
      (D.bToT (D.liftV (x.1.2.snd * (D.uC⁻¹ : AVˣ).1)) * D.zT) *
      (D.bToT (D.liftV (y.1.2.snd * (D.uC⁻¹ : AVˣ).1)) * D.zT) := by
    have hm : x.1.2.snd * y.1.2.snd * (D.uC⁻¹ : AVˣ).1 ^ 2 =
        (x.1.2.snd * (D.uC⁻¹ : AVˣ).1) * (y.1.2.snd * (D.uC⁻¹ : AVˣ).1) := by ring
    have hb : D.bToT (D.liftV (x.1.2.snd * y.1.2.snd)) * D.bToT (D.liftV ((D.uC⁻¹ : AVˣ).1 ^ 2)) =
        D.bToT (D.liftV (x.1.2.snd * (D.uC⁻¹ : AVˣ).1)) * D.bToT (D.liftV (y.1.2.snd * (D.uC⁻¹ : AVˣ).1)) := by
      rw [← map_mul, ← map_mul, hm, map_mul, map_mul]
    linear_combination (D.zT * D.zT) * hb
  dsimp only [OddAnData.invFun]
  rw [hcomp_add, map_add D.bToT, map_add D.bToT, map_mul D.bToT, map_mul D.bToT, map_mul D.bToT,
    ← D.yT_sq, ← D.zT_sq, hmul_sndU, hmul_sndV, hsqU_eq, hsqV_eq]
  linear_combination -(D.bToT (D.liftU (x.1.1.snd * (D.uP⁻¹ : AUˣ).1)) *
      D.bToT (D.liftV (y.1.2.snd * (D.uC⁻¹ : AVˣ).1)) +
    D.bToT (D.liftV (x.1.2.snd * (D.uC⁻¹ : AVˣ).1)) *
      D.bToT (D.liftU (y.1.1.snd * (D.uP⁻¹ : AUˣ).1))) * D.yT_mul_zT

def OddAnData.inv :
    let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
    let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
    AlgFiberProd D.evP D.evC →ₐ[k] (B ⊗[O] k) :=
  let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
  let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
  { toFun := D.invFun
    map_one' := by
      change D.bToT 1 + D.bToT (D.liftU (0 * (D.uP⁻¹ : AUˣ).1)) * D.yT +
        D.bToT (D.liftV (0 * (D.uC⁻¹ : AVˣ).1)) * D.zT = 1
      rw [map_one, zero_mul, map_zero, map_zero, zero_mul, add_zero,
        zero_mul, map_zero, map_zero, zero_mul, add_zero]
    map_mul' := D.invFun_mul
    map_zero' := by
      change D.bToT 0 + D.bToT (D.liftU (0 * (D.uP⁻¹ : AUˣ).1)) * D.yT +
        D.bToT (D.liftV (0 * (D.uC⁻¹ : AVˣ).1)) * D.zT = 0
      rw [map_zero, zero_mul, map_zero, map_zero, zero_mul, add_zero,
        zero_mul, map_zero, map_zero, zero_mul, add_zero]
    map_add' := fun x y => by
      have h1 : (⟨((x + y).1.1.fst, (x + y).1.2.fst), (x + y).2⟩ : AlgFiberProd πU πV) =
          ⟨(x.1.1.fst, x.1.2.fst), x.2⟩ + ⟨(y.1.1.fst, y.1.2.fst), y.2⟩ := rfl
      have hUadd : (x + y).1.1.snd * (D.uP⁻¹ : AUˣ).1 =
          x.1.1.snd * (D.uP⁻¹ : AUˣ).1 + y.1.1.snd * (D.uP⁻¹ : AUˣ).1 := by
        change (x.1.1.snd + y.1.1.snd) * (D.uP⁻¹ : AUˣ).1 = _; ring
      have hVadd : (x + y).1.2.snd * (D.uC⁻¹ : AVˣ).1 =
          x.1.2.snd * (D.uC⁻¹ : AVˣ).1 + y.1.2.snd * (D.uC⁻¹ : AVˣ).1 := by
        change (x.1.2.snd + y.1.2.snd) * (D.uC⁻¹ : AVˣ).1 = _; ring
      dsimp only [OddAnData.invFun]
      rw [h1, map_add, hUadd, hVadd, map_add, map_add, map_add, map_add]; ring
    commutes' := fun r => by
      change D.bToT (algebraMap k (AlgFiberProd πU πV) r) +
        D.bToT (D.liftU (0 * (D.uP⁻¹ : AUˣ).1)) * D.yT +
        D.bToT (D.liftV (0 * (D.uC⁻¹ : AVˣ).1)) * D.zT = algebraMap k (B ⊗[O] k) r
      rw [AlgHom.commutes, zero_mul, map_zero, map_zero, zero_mul, add_zero,
        zero_mul, map_zero, map_zero, zero_mul, add_zero] }

lemma OddAnData.fwd_comp_inv :
    let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
    let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
    D.fwd.comp D.inv = AlgHom.id k (AlgFiberProd D.evP D.evC) := by
  intro _ _ _
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  have hfwd_b : ∀ q : AlgFiberProd πU πV, D.fwd (D.bToT q) = ⟨(⟨q.1.1, 0⟩, ⟨q.1.2, 0⟩), q.2⟩ := fun q => by
    obtain ⟨u, rfl⟩ := D.eBase.surjective q
    dsimp only [OddAnData.bToT, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [AlgEquiv.symm_apply_apply]
    induction u using TensorProduct.inductionOn with
    | tmul a r =>
      have htm : a ⊗ₜ[O] r = (a ⊗ₜ[O] (1 : k)) * algebraMap k (A ⊗[O] k) r := by
        change a ⊗ₜ[O] r = (a ⊗ₜ[O] (1 : k)) * (1 ⊗ₜ[O] r)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [htm, map_mul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes]
      have h1 : D.fwd (D.inclT (a ⊗ₜ[O] (1 : k))) =
          ⟨(⟨D.fU a, 0⟩, ⟨D.fV a, 0⟩), (D.eBase (a ⊗ₜ[O] (1 : k))).2⟩ := by
        apply Subtype.ext
        rw [D.inclT_tmul]
        have hf := D.fwd_tmul_one (D.inclA a) (a := a) (p := 0) (q := 0) (by simp)
        rw [hf, map_zero, map_zero, zero_mul, zero_mul]
      rw [h1]
      apply Subtype.ext; apply Prod.ext
      · apply QuadExt.ext
        · change D.fU a * algebraMap k AU r + hU * 0 * 0 = D.fU a * algebraMap k AU r
          rw [mul_zero, add_zero]
        · change D.fU a * 0 + 0 * algebraMap k AU r = 0
          rw [mul_zero, zero_mul, add_zero]
      · apply QuadExt.ext
        · change D.fV a * algebraMap k AV r + hV * 0 * 0 = D.fV a * algebraMap k AV r
          rw [mul_zero, add_zero]
        · change D.fV a * 0 + 0 * algebraMap k AV r = 0
          rw [mul_zero, zero_mul, add_zero]
    | add u₁ u₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂]
      apply Subtype.ext; apply Prod.ext
      · exact QuadExt.ext rfl (add_zero 0)
      · exact QuadExt.ext rfl (add_zero 0)
  have hfwd_y : D.fwd D.yT =
      ⟨(⟨0, D.uP.1⟩, ⟨0, 0⟩), by change πU 0 = πV 0; rw [map_zero, map_zero]⟩ := by
    apply Subtype.ext
    have hf := D.fwd_tmul_one D.yB (a := 0) (p := 1) (q := 0) (by simp)
    rw [show D.yT = D.yB ⊗ₜ[O] (1 : k) from rfl, hf, map_zero, map_one, map_zero, one_mul, zero_mul]
  have hfwd_z : D.fwd D.zT =
      ⟨(⟨0, 0⟩, ⟨0, D.uC.1⟩), by change πU 0 = πV 0; rw [map_zero, map_zero]⟩ := by
    apply Subtype.ext
    have hf := D.fwd_tmul_one D.zB (a := 0) (p := 0) (q := 1) (by simp)
    rw [show D.zT = D.zB ⊗ₜ[O] (1 : k) from rfl, hf, map_zero, map_zero, map_one, zero_mul, one_mul]
  apply AlgHom.ext; intro z
  change D.fwd (D.bToT ⟨(z.1.1.fst, z.1.2.fst), z.2⟩ +
    D.bToT (D.liftU (z.1.1.snd * (D.uP⁻¹ : AUˣ).1)) * D.yT +
    D.bToT (D.liftV (z.1.2.snd * (D.uC⁻¹ : AVˣ).1)) * D.zT) = z
  rw [map_add D.fwd, map_add D.fwd, map_mul D.fwd, map_mul D.fwd, hfwd_b, hfwd_b, hfwd_b, hfwd_y, hfwd_z]
  apply Subtype.ext; apply Prod.ext
  · apply QuadExt.ext
    · change z.1.1.fst + (z.1.1.snd * (D.uP⁻¹ : AUˣ).1 * 0 + hU * 0 * D.uP.1) +
        (algebraMap k AU _ * 0 + hU * 0 * 0) = z.1.1.fst
      ring
    · change 0 + (z.1.1.snd * (D.uP⁻¹ : AUˣ).1 * D.uP.1 + 0 * 0) +
        (algebraMap k AU _ * 0 + 0 * 0) = z.1.1.snd
      simp only [mul_zero, zero_add, add_zero, mul_assoc, Units.inv_mul, mul_one]
  · apply QuadExt.ext
    · change z.1.2.fst + (algebraMap k AV _ * 0 + hV * 0 * 0) +
        (z.1.2.snd * (D.uC⁻¹ : AVˣ).1 * 0 + hV * 0 * D.uC.1) = z.1.2.fst
      ring
    · change 0 + (algebraMap k AV _ * 0 + 0 * 0) +
        (z.1.2.snd * (D.uC⁻¹ : AVˣ).1 * D.uC.1 + 0 * 0) = z.1.2.snd
      simp only [mul_zero, zero_add, add_zero, mul_assoc, Units.inv_mul, mul_one]

lemma OddAnData.inv_comp_fwd :
    let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
    let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
    D.inv.comp D.fwd = AlgHom.id k (B ⊗[O] k) := by
  intro _ _ _
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  apply AlgHom.ext; intro x
  induction x using TensorProduct.inductionOn with
  | tmul b r =>
    have htm : b ⊗ₜ[O] r = (b ⊗ₜ[O] (1 : k)) * algebraMap k (B ⊗[O] k) r := by
      change b ⊗ₜ[O] r = (b ⊗ₜ[O] (1 : k)) * (1 ⊗ₜ[O] r)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [htm, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
    congr 1
    obtain ⟨a, p, q, hb⟩ := D.hdecomp b
    have hfwd_b1 : D.fwd (b ⊗ₜ[O] (1 : k)) =
        ⟨(⟨D.fU a, D.fU p * D.uP.1⟩, ⟨D.fV a, D.fV q * D.uC.1⟩), (D.eBase (a ⊗ₜ[O] (1 : k))).2⟩ :=
      Subtype.ext (D.fwd_tmul_one b hb)
    change D.inv (D.fwd (b ⊗ₜ[O] (1 : k))) = b ⊗ₜ[O] (1 : k)
    rw [hfwd_b1]
    change D.bToT (D.eBase (a ⊗ₜ[O] (1 : k))) +
      D.bToT (D.liftU ((D.eBase (p ⊗ₜ[O] (1 : k))).1.1 * D.uP.1 * (D.uP⁻¹ : AUˣ).1)) * D.yT +
      D.bToT (D.liftV ((D.eBase (q ⊗ₜ[O] (1 : k))).1.2 * D.uC.1 * (D.uC⁻¹ : AVˣ).1)) * D.zT =
      b ⊗ₜ[O] (1 : k)
    rw [mul_assoc _ D.uP.1, Units.mul_inv, mul_one, mul_assoc _ D.uC.1, Units.mul_inv, mul_one,
      ← D.bToT_mul_yT (D.eBase (p ⊗ₜ[O] (1 : k))), ← D.bToT_mul_zT (D.eBase (q ⊗ₜ[O] (1 : k)))]
    dsimp only [OddAnData.bToT, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
      D.inclT_tmul, D.inclT_tmul, D.inclT_tmul]
    dsimp only [OddAnData.yT, OddAnData.zT]
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
    exact congrArg (· ⊗ₜ[O] (1 : k)) hb.symm
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂]

/-- Abstract odd-annulus cover isomorphism `(B ⊗[O] k) ≃ₐ[k] AlgFiberProd D.evP D.evC`. -/
def OddAnData.equiv :
    let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
    let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
    (B ⊗[O] k) ≃ₐ[k] AlgFiberProd D.evP D.evC :=
  let _ : Algebra k (B ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (QuadExt AU hU) := ((algebraMap AU (QuadExt AU hU)).comp (algebraMap k AU)).toAlgebra
  let _ : Algebra k (QuadExt AV hV) := ((algebraMap AV (QuadExt AV hV)).comp (algebraMap k AV)).toAlgebra
  AlgEquiv.ofAlgHom D.fwd D.inv D.fwd_comp_inv D.inv_comp_fwd

lemma OddAnData.equiv_tmul_one (x : B) {a p q : A}
    (h : x = D.inclA a + D.inclA p * D.yB + D.inclA q * D.zB) :
    (D.equiv (x ⊗ₜ[O] (1 : k))).1 = (⟨D.fU a, D.fU p * D.uP.1⟩, ⟨D.fV a, D.fV q * D.uC.1⟩) :=
  D.fwd_tmul_one x h

lemma OddAnData.equiv_tmul_one_inclA (a : A) :
    (D.equiv (D.inclA a ⊗ₜ[O] (1 : k))).1 = (⟨D.fU a, 0⟩, ⟨D.fV a, 0⟩) := by
  have hf := D.equiv_tmul_one (D.inclA a) (a := a) (p := 0) (q := 0) (by simp)
  rw [hf, map_zero, map_zero, zero_mul, zero_mul]

lemma OddAnData.equiv_tmul_one_yB :
    (D.equiv (D.yB ⊗ₜ[O] (1 : k))).1 = (⟨0, D.uP.1⟩, ⟨0, 0⟩) := by
  have hf := D.equiv_tmul_one D.yB (a := 0) (p := 1) (q := 0) (by simp)
  rw [hf, map_zero, map_one, map_zero, one_mul, zero_mul]

lemma OddAnData.equiv_tmul_one_zB :
    (D.equiv (D.zB ⊗ₜ[O] (1 : k))).1 = (⟨0, 0⟩, ⟨0, D.uC.1⟩) := by
  have hf := D.equiv_tmul_one D.zB (a := 0) (p := 0) (q := 1) (by simp)
  rw [hf, map_zero, map_zero, map_one, zero_mul, one_mul]

end OddAnDataTheory

end SpecialFibreAnOddHelpers

end SimplyBranched.Conductors.DDMM
