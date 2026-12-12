/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormCharts

/-!
# Abstract Algebraic & Gluing Helpers for `SpecialFibreNormGeneric`

Isolates abstract `QuadExt`, `TensorProduct`, `Subalgebra`, `dite`, localization-evaluation,
and `SubringGlueData` gluing helpers so `SpecialFibreNormGeneric.lean` stays concise, well under
the line ceiling, and free of `CoverAmbientField` / `whnf` bottlenecks.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormGenericHelpers

/-! ## `QuadExt`, `TensorProduct`, and `dite` Helpers -/

lemma quadExt_mk_zero_pow {F : Type*} [CommRing F] {h : F} (x : F) (n : ℕ) :
    (⟨x, 0⟩ : QuadExt F h) ^ n = ⟨x ^ n, 0⟩ := by
  induction n with
  | zero => simp only [pow_zero]; exact QuadExt.ext rfl rfl
  | succ m hm =>
      rw [pow_succ, pow_succ, hm]
      exact QuadExt.ext (by change _ + _ * 0 * 0 = _; ring) (by simp)

lemma quadExt_mk_mul_zero {A : Type u} [CommRing A] {h : A} {a a' u b : A}
    (ha : a = a') (hb : b = 0) :
    (⟨a, u * b⟩ : QuadExt A h) = ⟨a', 0⟩ :=
  QuadExt.ext ha (by rw [hb, mul_zero])

lemma quadExt_mk_mul_one {A : Type u} [CommRing A] {h : A} {a u b : A}
    (ha : a = 0) (hb : b = 1) :
    (⟨a, u * b⟩ : QuadExt A h) = ⟨0, u⟩ :=
  QuadExt.ext ha (by rw [hb, mul_one])

lemma tmul_one_map_zero_algEquiv {O k A B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing A] [Algebra O A] [CommRing B] {instB : Algebra k B}
    (e : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      let _ : Algebra k B := instB
      (A ⊗[O] k) ≃ₐ[k] B)
    {a : A} (ha : a = 0) : e (a ⊗ₜ[O] (1 : k)) = 0 := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k B := instB
  subst ha; rw [TensorProduct.zero_tmul]; exact e.toRingHom.map_zero

lemma tmul_one_map_one_algEquiv {O k A B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing A] [Algebra O A] [CommRing B] {instB : Algebra k B}
    (e : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      let _ : Algebra k B := instB
      (A ⊗[O] k) ≃ₐ[k] B)
    {a : A} (ha : a = 1) : e (a ⊗ₜ[O] (1 : k)) = 1 := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k B := instB
  subst ha; change e 1 = 1; exact e.toRingHom.map_one

lemma tmul_one_mul_pow_mul {O k A : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing A] [Algebra O A] (a b c : A) (n : ℕ) :
    (a * b ^ n * c) ⊗ₜ[O] (1 : k) =
      (a ⊗ₜ[O] (1 : k)) * (b ⊗ₜ[O] (1 : k)) ^ n * (c ⊗ₜ[O] (1 : k)) := by
  have h1 : (a * b ^ n * c) ⊗ₜ[O] (1 : k) =
      Algebra.TensorProduct.includeLeftRingHom (R := O) (A := A) (B := k) (a * b ^ n * c) := rfl
  rw [h1, map_mul, map_mul, map_pow]; rfl

lemma tmul_one_map_one_algHom {O k A B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing A] [Algebra O A] [CommRing B] {instB : Algebra k B}
    (φ : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      let _ : Algebra k B := instB
      (A ⊗[O] k) →ₐ[k] B)
    {a : A} (ha : a = 1) : φ (a ⊗ₜ[O] (1 : k)) = 1 := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k B := instB
  subst ha; change φ 1 = 1; exact φ.toRingHom.map_one

lemma tmul_one_map_add_algHom {O k A B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing A] [Algebra O A] [CommRing B] {instB : Algebra k B}
    (φ : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      let _ : Algebra k B := instB
      (A ⊗[O] k) →ₐ[k] B)
    (a b : A) :
    φ ((a + b) ⊗ₜ[O] (1 : k)) = φ (a ⊗ₜ[O] (1 : k)) + φ (b ⊗ₜ[O] (1 : k)) := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k B := instB
  rw [TensorProduct.add_tmul]; exact φ.toRingHom.map_add _ _

lemma tmul_one_map_mul_pow_mul_algHom {O k A B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing A] [Algebra O A] [CommRing B] {instB : Algebra k B}
    (φ : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      let _ : Algebra k B := instB
      (A ⊗[O] k) →ₐ[k] B)
    (a b c : A) (n : ℕ) :
    φ ((a * b ^ n * c) ⊗ₜ[O] (1 : k)) =
      φ (a ⊗ₜ[O] (1 : k)) * φ (b ⊗ₜ[O] (1 : k)) ^ n * φ (c ⊗ₜ[O] (1 : k)) := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k B := instB
  rw [tmul_one_mul_pow_mul, map_mul, map_mul, map_pow]

lemma algHom_tensor_algebraMap_tmul_one {O k A B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing A] [Algebra O A] [CommRing B] [Algebra k B]
    (φ : let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (A ⊗[O] k) →ₐ[k] B)
    (r : O) :
    φ ((algebraMap O A r) ⊗ₜ[O] (1 : k)) = algebraMap k B (algebraMap O k r) := by
  let _ : Algebra k (A ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  have h1 : (algebraMap O A r) ⊗ₜ[O] (1 : k) = (1 : A) ⊗ₜ[O] (algebraMap O k r) := by
    rw [show algebraMap O A r = r • (1 : A) by rw [Algebra.smul_def, mul_one],
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rw [h1]; exact φ.commutes (algebraMap O k r)

lemma dite_algHom_apply_left {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    {instA : Algebra k A} {instB : Algebra k B} {p : Prop} {dec : Decidable p}
    (f : p → let _ : Algebra k A := instA; let _ : Algebra k B := instB; A →ₐ[k] B)
    (g : ¬ p → let _ : Algebra k A := instA; let _ : Algebra k B := instB; A →ₐ[k] B)
    (h : p) (x : A) :
    (@dite _ p dec f g) x = f h x :=
  let _ : Algebra k A := instA
  let _ : Algebra k B := instB
  let _ : Decidable p := dec
  congrArg (fun φ : A →ₐ[k] B => φ x) (dite_eq_left h)

lemma dite_algHom_apply_right {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    {instA : Algebra k A} {instB : Algebra k B} {p : Prop} {dec : Decidable p}
    (f : p → let _ : Algebra k A := instA; let _ : Algebra k B := instB; A →ₐ[k] B)
    (g : ¬ p → let _ : Algebra k A := instA; let _ : Algebra k B := instB; A →ₐ[k] B)
    (h : ¬ p) (x : A) :
    (@dite _ p dec f g) x = g h x :=
  let _ : Algebra k A := instA
  let _ : Algebra k B := instB
  let _ : Decidable p := dec
  congrArg (fun φ : A →ₐ[k] B => φ x) (dite_eq_right h)

/-! ## `Subalgebra` Uniqueness & Join Cancellation Helpers -/

lemma subalg_coe_mul_pow_mul {O K0 : Type u} [CommRing O] [CommRing K0] [Algebra O K0]
    {B : Subalgebra O K0} (a b c : B) (n : ℕ) :
    ((a * b ^ n * c : B) : K0) = (a : K0) * (b : K0) ^ n * (c : K0) := by
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow]

lemma subalg_sup_apply_right_algebraMap {O K0 T : Type u} [CommRing O] [CommRing K0] [Algebra O K0]
    [CommRing T] {A B : Subalgebra O K0}
    (ψ_sup : (A ⊔ B : Subalgebra O K0) →+* T) (ψ_A : A →+* T)
    (hleft : ψ_sup.comp (Subalgebra.inclusion le_sup_left).toRingHom = ψ_A) (r : O) :
    ψ_sup (Subalgebra.inclusion le_sup_right (algebraMap O B r)) = ψ_A (algebraMap O A r) := by
  have h1 : (Subalgebra.inclusion le_sup_right (algebraMap O B r) : (A ⊔ B : Subalgebra O K0)) =
      Subalgebra.inclusion le_sup_left (algebraMap O A r) := Subtype.ext rfl
  rw [h1]; exact congrArg (fun m => m (algebraMap O A r)) hleft

lemma subalg_sup_apply_right_of_mul_pow {O K0 T : Type u} [CommRing O] [CommRing K0] [Algebra O K0]
    [CommRing T] [IsDomain T] {A B : Subalgebra O K0}
    (ψ_sup : (A ⊔ B : Subalgebra O K0) →+* T) (ψ_A : A →+* T)
    (hleft : ψ_sup.comp (Subalgebra.inclusion le_sup_left).toRingHom = ψ_A)
    {q y : A} {z : B} {n : ℕ} {v : T}
    (hq : ψ_A q ≠ 0)
    (hval : (y : K0) = (q : K0) ^ n * (z : K0))
    (hψ : ψ_A y = (ψ_A q) ^ n * v) :
    ψ_sup (Subalgebra.inclusion le_sup_right z) = v := by
  have hmul : Subalgebra.inclusion le_sup_left y =
      (Subalgebra.inclusion le_sup_left q) ^ n * Subalgebra.inclusion le_sup_right z :=
    Subtype.ext (by
      change (y : K0) = (((Subalgebra.inclusion le_sup_left q : (A ⊔ B : Subalgebra O K0)) ^ n :
        (A ⊔ B : Subalgebra O K0)) : K0) * (z : K0)
      rw [Subalgebra.coe_pow]; exact hval)
  have hap : ψ_sup (Subalgebra.inclusion le_sup_left y) =
      (ψ_sup (Subalgebra.inclusion le_sup_left q)) ^ n * ψ_sup (Subalgebra.inclusion le_sup_right z) := by
    rw [hmul, ψ_sup.map_mul, ψ_sup.map_pow]
  have hL1 : ψ_sup (Subalgebra.inclusion le_sup_left y) = ψ_A y := congrArg (fun m => m y) hleft
  have hL2 : ψ_sup (Subalgebra.inclusion le_sup_left q) = ψ_A q := congrArg (fun m => m q) hleft
  rw [hL1, hL2, hψ] at hap
  exact mul_left_cancel₀ (pow_ne_zero n hq) hap.symm

lemma ringHom_eq_of_adjoin_singleton {O F T : Type u} [CommRing O] [CommRing F] [Algebra O F] [CommRing T]
    (R : Subalgebra O F) {x : F} (hRx : Algebra.adjoin O ({x} : Set F) ≤ R)
    {φ₁ φ₂ : R →+* T}
    (hO : ∀ r : O, φ₁ (algebraMap O R r) = φ₂ (algebraMap O R r))
    (hx : φ₁ ⟨x, hRx (Algebra.subset_adjoin (Set.mem_singleton x))⟩ =
      φ₂ ⟨x, hRx (Algebra.subset_adjoin (Set.mem_singleton x))⟩) :
    ∀ a : F, (ha : a ∈ Algebra.adjoin O ({x} : Set F)) → φ₁ ⟨a, hRx ha⟩ = φ₂ ⟨a, hRx ha⟩ := by
  intro a ha
  refine Algebra.adjoin_induction (p := fun y hy => φ₁ ⟨y, hRx hy⟩ = φ₂ ⟨y, hRx hy⟩)
    (fun y hy => by rcases Set.mem_singleton_iff.mp hy with rfl; exact hx)
    (fun r => hO r)
    (fun y₁ y₂ hy₁ hy₂ h₁ h₂ => by
      have heq : (⟨y₁ + y₂, hRx (add_mem hy₁ hy₂)⟩ : R) = ⟨y₁, hRx hy₁⟩ + ⟨y₂, hRx hy₂⟩ := rfl
      rw [heq, φ₁.map_add, φ₂.map_add, h₁, h₂])
    (fun y₁ y₂ hy₁ hy₂ h₁ h₂ => by
      have heq : (⟨y₁ * y₂, hRx (mul_mem hy₁ hy₂)⟩ : R) = ⟨y₁, hRx hy₁⟩ * ⟨y₂, hRx hy₂⟩ := rfl
      rw [heq, φ₁.map_mul, φ₂.map_mul, h₁, h₂]) ha

lemma ringHom_eq_of_adjoin_pair_inv {O K0 T : Type u} [CommRing O] [Field K0] [Algebra O K0] [Field T]
    {x d : K0} (hd_ne : d ≠ 0) (hd_mem : d ∈ Algebra.adjoin O ({x} : Set K0))
    {φ₁ φ₂ : Algebra.adjoin O ({x, d⁻¹} : Set K0) →+* T}
    (hO : ∀ r : O, φ₁ (algebraMap O _ r) = φ₂ (algebraMap O _ r))
    (hx : φ₁ ⟨x, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ =
      φ₂ ⟨x, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) :
    φ₁ = φ₂ := by
  have hle : Algebra.adjoin O ({x} : Set K0) ≤ Algebra.adjoin O ({x, d⁻¹} : Set K0) :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hpre := ringHom_eq_of_adjoin_singleton _ hle hO hx
  ext ⟨a, ha⟩
  refine Algebra.adjoin_induction (p := fun y hy => φ₁ ⟨y, hy⟩ = φ₂ ⟨y, hy⟩)
    (fun y hy => by
      rcases hy with rfl | rfl
      · exact hx
      · let dA : Algebra.adjoin O ({x, d⁻¹} : Set K0) := ⟨d, hle hd_mem⟩
        let diA : Algebra.adjoin O ({x, d⁻¹} : Set K0) :=
          ⟨d⁻¹, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
        have hmul1 : dA * diA = 1 := Subtype.ext (mul_inv_cancel₀ hd_ne)
        have hd_eq : φ₁ dA = φ₂ dA := hpre d hd_mem
        have hm1 : φ₁ dA * φ₁ diA = 1 := by rw [← φ₁.map_mul, hmul1, φ₁.map_one]
        have hm2 : φ₁ dA * φ₂ diA = 1 := by rw [hd_eq, ← φ₂.map_mul, hmul1, φ₂.map_one]
        have hd0 : φ₁ dA ≠ 0 := fun h0 => by rw [h0, zero_mul] at hm1; exact zero_ne_one hm1
        exact mul_left_cancel₀ hd0 (hm1.trans hm2.symm))
    (fun r => hO r)
    (fun y₁ y₂ hy₁ hy₂ h₁ h₂ => by
      have heq : (⟨y₁ + y₂, add_mem hy₁ hy₂⟩ : Algebra.adjoin O ({x, d⁻¹} : Set K0)) =
          ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
      rw [heq, φ₁.map_add, φ₂.map_add, h₁, h₂])
    (fun y₁ y₂ hy₁ hy₂ h₁ h₂ => by
      have heq : (⟨y₁ * y₂, mul_mem hy₁ hy₂⟩ : Algebra.adjoin O ({x, d⁻¹} : Set K0)) =
          ⟨y₁, hy₁⟩ * ⟨y₂, hy₂⟩ := rfl
      rw [heq, φ₁.map_mul, φ₂.map_mul, h₁, h₂]) ha

lemma quadExt_subalg_incl_hom_eq {O K0 T : Type u} [CommRing O] [Field K0] [Algebra O K0] [Field T]
    {h g : K0} [Algebra O (QuadExt K0 h)] (hg_ne : g ≠ 0)
    {x d : K0} (hd_ne : d ≠ 0) (hd_mem : d ∈ Algebra.adjoin O ({x} : Set K0))
    {B : Subalgebra O (QuadExt K0 h)}
    (hB_fst : ∀ z : B, z.1.fst ∈ Algebra.adjoin O ({x, d⁻¹} : Set K0))
    (hB_snd : ∀ z : B, z.1.snd / g ∈ Algebra.adjoin O ({x, d⁻¹} : Set K0))
    (hR_in : ∀ a : Algebra.adjoin O ({x, d⁻¹} : Set K0), (⟨a.1, 0⟩ : QuadExt K0 h) ∈ B)
    (hy_mem : (⟨0, g⟩ : QuadExt K0 h) ∈ B)
    (halg : ∀ r : O, algebraMap O (QuadExt K0 h) r = ⟨algebraMap O K0 r, 0⟩)
    {φ₁ φ₂ : B →+* T}
    (hO : ∀ r : O, φ₁ (algebraMap O B r) = φ₂ (algebraMap O B r))
    (hx : φ₁ ⟨⟨x, 0⟩, hR_in ⟨x, Algebra.subset_adjoin (Set.mem_insert _ _)⟩⟩ =
      φ₂ ⟨⟨x, 0⟩, hR_in ⟨x, Algebra.subset_adjoin (Set.mem_insert _ _)⟩⟩)
    (hy : φ₁ ⟨⟨0, g⟩, hy_mem⟩ = φ₂ ⟨⟨0, g⟩, hy_mem⟩) :
    φ₁ = φ₂ := by
  let R := Algebra.adjoin O ({x, d⁻¹} : Set K0)
  let incl : R →+* B :=
    { toFun := fun a => ⟨⟨a.1, 0⟩, hR_in a⟩
      map_one' := Subtype.ext (QuadExt.ext rfl rfl)
      map_mul' := fun a b => Subtype.ext (QuadExt.ext
        (by change (a * b).1 = a.1 * b.1 + h * 0 * 0; rw [Subalgebra.coe_mul]; ring) (by simp))
      map_zero' := Subtype.ext (QuadExt.ext rfl rfl)
      map_add' := fun a b => Subtype.ext (QuadExt.ext rfl (by simp)) }
  have hincl_alg : ∀ r : O, incl (algebraMap O R r) = algebraMap O B r := fun r =>
    Subtype.ext (halg r).symm
  have hbase_hom : φ₁.comp incl = φ₂.comp incl :=
    ringHom_eq_of_adjoin_pair_inv hd_ne hd_mem
      (fun r => by
        change φ₁ (incl (algebraMap O R r)) = φ₂ (incl (algebraMap O R r))
        rw [hincl_alg r]; exact hO r)
      hx
  have hbase : ∀ a : R, φ₁ (incl a) = φ₂ (incl a) := fun a => congrArg (fun m => m a) hbase_hom
  ext z
  have hz : z = incl ⟨z.1.fst, hB_fst z⟩ + incl ⟨z.1.snd / g, hB_snd z⟩ * ⟨⟨0, g⟩, hy_mem⟩ := by
    apply Subtype.ext; apply QuadExt.ext
    · change z.1.fst = z.1.fst + (z.1.snd / g * 0 + h * 0 * g); ring
    · change z.1.snd = 0 + (z.1.snd / g * g + 0 * 0); rw [div_mul_cancel₀ _ hg_ne]; ring
  rw [hz, φ₁.map_add, φ₂.map_add, φ₁.map_mul, φ₂.map_mul, hbase, hbase, hy]

/-! ## Function-Field Evaluation & `SubringGlueData` Gluing Helpers -/

lemma polyEquivP1A1Ring_coe_eq_aeval {k : Type u} [Field k] (q : k[X]) :
    ((polyEquivP1A1Ring k q : p1A1Ring k) : RatFunc k) = Polynomial.aeval (ratX k) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, ha, hb]
  | monomial n c0 =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, polyEquivP1A1Ring_X,
      ← Polynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl

lemma quadExtA1LocToFuncField_mk {k : Type u} [Field k] (g d : k[X]) (hd : d ≠ 0) (p₁ p₂ : k[X]) :
    quadExtA1LocToFuncField g d hd
        ⟨algebraMap k[X] (Localization.Away d) p₁, algebraMap k[X] (Localization.Away d) p₂⟩ =
      ⟨Polynomial.aeval (ratX k) p₁, Polynomial.aeval (ratX k) p₂⟩ := by
  let m : k[X] →+* RatFunc k := (Subalgebra.val (p1A1Ring k)).toRingHom.comp (polyEquivP1A1Ring k).toRingHom
  have hmu : IsUnit (m d) := isUnit_polyEquivP1A1Ring_val k d hd
  apply QuadExt.ext
  · exact (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu p₁).trans
      (polyEquivP1A1Ring_coe_eq_aeval p₁)
  · exact (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu p₂).trans
      (polyEquivP1A1Ring_coe_eq_aeval p₂)

lemma quadExtInfLocToFuncField_mk {k : Type u} [Field k] (g d : k[X]) (hd : d ≠ 0) (p₁ p₂ : k[X]) :
    quadExtInfLocToFuncField g d hd
        ⟨algebraMap k[X] (Localization.Away d) p₁, algebraMap k[X] (Localization.Away d) p₂⟩ =
      ⟨Polynomial.aeval ((ratX k)⁻¹) p₁,
       Polynomial.aeval ((ratX k)⁻¹) p₂ / (ratX k) ^ halfDegCeil g⟩ := by
  let m : k[X] →+* RatFunc k := (Subalgebra.val (p1InfRing k)).toRingHom.comp (polyEquivP1InfRing k).toRingHom
  have hmu : IsUnit (m d) := isUnit_polyEquivP1InfRing_val k d hd
  apply QuadExt.ext
  · exact (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu p₁).trans
      (polyEquivP1InfRing_coe_eq p₁)
  · exact congrArg (· / (ratX k) ^ halfDegCeil g)
      ((IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu p₂).trans
        (polyEquivP1InfRing_coe_eq p₂))

lemma p1A1LocToFuncField_oneSheet {k : Type u} [Field k] (d : k[X]) (hd : d ≠ 0) (h : k[X])
    (hh : algebraMap k[X] (Localization.Away d) h = 1) (b : Bool) (p₁ p₂ : k[X]) :
    let A := Localization.Away d
    let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt A (1 : A)) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
    p1A1LocToFuncField k d hd
      ((quadExtOneSheetProj (k := k) b).comp
        (quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := A)) (hA := algebraMap k[X] A h) (hB := (1 : A)) hh).toAlgHom
        ⟨algebraMap k[X] A p₁, algebraMap k[X] A p₂⟩) =
      if b then Polynomial.aeval (ratX k) p₁ - Polynomial.aeval (ratX k) p₂
      else Polynomial.aeval (ratX k) p₁ + Polynomial.aeval (ratX k) p₂ := by
  intro A _ _
  let m : k[X] →+* RatFunc k := (Subalgebra.val (p1A1Ring k)).toRingHom.comp (polyEquivP1A1Ring k).toRingHom
  have hmu : IsUnit (m d) := isUnit_polyEquivP1A1Ring_val k d hd
  have h1 := (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu p₁).trans
    (polyEquivP1A1Ring_coe_eq_aeval p₁)
  have h2 := (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu p₂).trans
    (polyEquivP1A1Ring_coe_eq_aeval p₂)
  cases b
  · change p1A1LocToFuncField k d hd (algebraMap k[X] A p₁ + algebraMap k[X] A p₂) = _
    rw [map_add]; exact congrArg₂ (· + ·) h1 h2
  · change p1A1LocToFuncField k d hd (algebraMap k[X] A p₁ - algebraMap k[X] A p₂) = _
    rw [map_sub]; exact congrArg₂ (· - ·) h1 h2

lemma p1InfLocToFuncField_oneSheet {k : Type u} [Field k] (d : k[X]) (hd : d ≠ 0) (h : k[X])
    (hh : algebraMap k[X] (Localization.Away d) h = 1) (b : Bool) (p₁ p₂ : k[X]) :
    let A := Localization.Away d
    let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt A (1 : A)) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
    p1InfLocToFuncField k d hd
      ((quadExtOneSheetProj (k := k) b).comp
        (quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := A)) (hA := algebraMap k[X] A h) (hB := (1 : A)) hh).toAlgHom
        ⟨algebraMap k[X] A p₁, algebraMap k[X] A p₂⟩) =
      if b then Polynomial.aeval ((ratX k)⁻¹) p₁ - Polynomial.aeval ((ratX k)⁻¹) p₂
      else Polynomial.aeval ((ratX k)⁻¹) p₁ + Polynomial.aeval ((ratX k)⁻¹) p₂ := by
  intro A _ _
  let m : k[X] →+* RatFunc k := (Subalgebra.val (p1InfRing k)).toRingHom.comp (polyEquivP1InfRing k).toRingHom
  have hmu : IsUnit (m d) := isUnit_polyEquivP1InfRing_val k d hd
  have h1 := (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu p₁).trans
    (polyEquivP1InfRing_coe_eq p₁)
  have h2 := (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu p₂).trans
    (polyEquivP1InfRing_coe_eq p₂)
  cases b
  · change p1InfLocToFuncField k d hd (algebraMap k[X] A p₁ + algebraMap k[X] A p₂) = _
    rw [map_add]; exact congrArg₂ (· + ·) h1 h2
  · change p1InfLocToFuncField k d hd (algebraMap k[X] A p₁ - algebraMap k[X] A p₂) = _
    rw [map_sub]; exact congrArg₂ (· - ·) h1 h2

lemma subringGlueBaseChart_spec_comp_fst_eq {R F k B₁ B₂ T : Type u} [CommRing R] [CommRing F]
    [Algebra R F] [CommRing k] [Algebra R k] [CommRing B₁] [CommRing B₂] [CommRing T]
    (D : SubringGlueData R F) (i j : D.J)
    (f₁ : D.A i ⊗[R] k →+* B₁) (g₁ : B₁ →+* T)
    (f₂ : D.A j ⊗[R] k →+* B₂) (g₂ : B₂ →+* T)
    (ψ_sup : (D.A i ⊔ D.A j : Subalgebra R F) →+* T)
    (hleft : ψ_sup.comp (Subalgebra.inclusion le_sup_left).toRingHom =
      g₁.comp (f₁.comp (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := D.A i) (B := k))))
    (hright : ψ_sup.comp (Subalgebra.inclusion le_sup_right).toRingHom =
      g₂.comp (f₂.comp (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := D.A j) (B := k)))) :
    (Spec.map (CommRingCat.ofHom g₁) ≫ Spec.map (CommRingCat.ofHom f₁) ≫ subringGlueBaseChart (k := k) D i) ≫
        pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))) =
      (Spec.map (CommRingCat.ofHom g₂) ≫ Spec.map (CommRingCat.ofHom f₂) ≫ subringGlueBaseChart (k := k) D j) ≫
        pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
  let ψ₁ : D.A i →+* T := g₁.comp (f₁.comp (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := D.A i) (B := k)))
  let ψ₂ : D.A j →+* T := g₂.comp (f₂.comp (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := D.A j) (B := k)))
  have h1 : (Spec.map (CommRingCat.ofHom g₁) ≫ Spec.map (CommRingCat.ofHom f₁) ≫ subringGlueBaseChart (k := k) D i) ≫
      pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))) =
      Spec.map (CommRingCat.ofHom ψ₁) ≫ D.toSchemeGlueData.ι i := by
    rw [Category.assoc, Category.assoc, subringGlueBaseChart_fst, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (· ≫ D.toSchemeGlueData.ι i) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))
  have h2 : (Spec.map (CommRingCat.ofHom g₂) ≫ Spec.map (CommRingCat.ofHom f₂) ≫ subringGlueBaseChart (k := k) D j) ≫
      pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))) =
      Spec.map (CommRingCat.ofHom ψ₂) ≫ D.toSchemeGlueData.ι j := by
    rw [Category.assoc, Category.assoc, subringGlueBaseChart_fst, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (· ≫ D.toSchemeGlueData.ι j) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))
  have hL : Spec.map (CommRingCat.ofHom ψ₁) =
      Spec.map (CommRingCat.ofHom ψ_sup) ≫ D.toSchemeGlueData.f i j := by
    dsimp only [SubringGlueData.toSchemeGlueData]
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => congrArg (fun m => m x) hleft.symm))
  have hR : Spec.map (CommRingCat.ofHom ψ₂) =
      Spec.map (CommRingCat.ofHom ψ_sup) ≫ D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i := by
    dsimp only [SubringGlueData.toSchemeGlueData]
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => congrArg (fun m => m x) hright.symm))
  have hc1 : Spec.map (CommRingCat.ofHom ψ₁) ≫ D.toSchemeGlueData.ι i =
      Spec.map (CommRingCat.ofHom ψ_sup) ≫ (D.toSchemeGlueData.f i j ≫ D.toSchemeGlueData.ι i) :=
    (congrArg (· ≫ D.toSchemeGlueData.ι i) hL).trans
      (Category.assoc (Spec.map (CommRingCat.ofHom ψ_sup)) (D.toSchemeGlueData.f i j) (D.toSchemeGlueData.ι i))
  have hc2 : Spec.map (CommRingCat.ofHom ψ_sup) ≫ (D.toSchemeGlueData.f i j ≫ D.toSchemeGlueData.ι i) =
      Spec.map (CommRingCat.ofHom ψ_sup) ≫
        (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i ≫ D.toSchemeGlueData.ι j) :=
    congrArg (Spec.map (CommRingCat.ofHom ψ_sup) ≫ ·) (D.toSchemeGlueData.glue_condition i j).symm
  have hc3 : Spec.map (CommRingCat.ofHom ψ_sup) ≫
        (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i ≫ D.toSchemeGlueData.ι j) =
      Spec.map (CommRingCat.ofHom ψ_sup) ≫
        ((D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ D.toSchemeGlueData.ι j) :=
    congrArg (Spec.map (CommRingCat.ofHom ψ_sup) ≫ ·)
      (Category.assoc (D.toSchemeGlueData.t i j) (D.toSchemeGlueData.f j i) (D.toSchemeGlueData.ι j)).symm
  have hc4 : Spec.map (CommRingCat.ofHom ψ_sup) ≫
        ((D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ D.toSchemeGlueData.ι j) =
      (Spec.map (CommRingCat.ofHom ψ_sup) ≫ (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i)) ≫
        D.toSchemeGlueData.ι j :=
    (Category.assoc (Spec.map (CommRingCat.ofHom ψ_sup))
      (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) (D.toSchemeGlueData.ι j)).symm
  have hc5 : (Spec.map (CommRingCat.ofHom ψ_sup) ≫ (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i)) ≫
        D.toSchemeGlueData.ι j =
      Spec.map (CommRingCat.ofHom ψ₂) ≫ D.toSchemeGlueData.ι j :=
    congrArg (· ≫ D.toSchemeGlueData.ι j) hR.symm
  exact h1.trans ((hc1.trans (hc2.trans (hc3.trans (hc4.trans hc5)))).trans h2.symm)

lemma ratX_sub_ratC_ne_zero_field {F : Type u} [Field F] (a : F) :
    ratX F - ratC a ≠ 0 := by
  intro h0
  have h1 : algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C a) = 0 := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]; exact h0
  have h2 : Polynomial.X - Polynomial.C a = 0 :=
    (IsFractionRing.injective F[X] (RatFunc F)) (h1.trans (map_zero _).symm)
  have := congrArg (Polynomial.eval (a + 1)) h2
  simp at this

end SpecialFibreNormGenericHelpers

section SpecialFibreNormGenericBase

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Component Function-Field Algebra, `coverRingSm` Uniqueness & Smooth-Chart Evaluations -/

instance instAlgebraRatFuncCompFuncField (v : ClusterVertex L f) :
    Algebra (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) :=
  match v with
  | Sum.inl _ => inferInstanceAs (Algebra (RatFunc (residueAlgCl L)) (HyperCurveField _))
  | Sum.inr _ => inferInstanceAs (Algebra (RatFunc (residueAlgCl L)) (RatFunc (residueAlgCl L)))

omit [FiniteDimensional K L] in
lemma algebraMap_ratFunc_compFuncField_inl (s : NonUberEvenCluster L f) (r : RatFunc (residueAlgCl L)) :
    algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f (Sum.inl s)) r = ⟨r, 0⟩ := rfl

omit [FiniteDimensional K L] in
lemma algebraMap_ratFunc_compFuncField_inr (s : UberEvenCluster L f) (b : Bool) (r : RatFunc (residueAlgCl L)) :
    algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f (Sum.inr (s, b))) r = r := rfl

omit [FiniteDimensional K L] in
lemma algebraMap_ratFunc_compFuncField_ratC (v : ClusterVertex L f) (a : residueAlgCl L) :
    algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) (ratC a) =
      algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v) a := by
  cases v <;> rfl

lemma coverRingSm_hom_ext (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (s : ProperCluster L f) {F : Type u} [Field F]
    {φ₁ φ₂ : coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s →+* F}
    (hO : ∀ r : normRingOfIntegers L,
      φ₁ (algebraMap (normRingOfIntegers L) _ r) = φ₂ (algebraMap (normRingOfIntegers L) _ r))
    (hx : φ₁ ⟨⟨xCoord ϖ hϖ f s, 0⟩, ⟨Algebra.subset_adjoin (Set.mem_insert _ _), by simp⟩⟩ =
      φ₂ ⟨⟨xCoord ϖ hϖ f s, 0⟩, ⟨Algebra.subset_adjoin (Set.mem_insert _ _), by simp⟩⟩)
    (hy : φ₁ ⟨⟨0, (ratC (S.β s))⁻¹⟩, ⟨zero_mem _, by
        rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne s)))]; exact one_mem _⟩⟩ =
      φ₂ ⟨⟨0, (ratC (S.β s))⁻¹⟩, ⟨zero_mem _, by
        rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne s)))]; exact one_mem _⟩⟩) :
    φ₁ = φ₂ := by
  have hden_ne : denomSm ϖ hϖ f s ≠ 0 := by
    dsimp only [denomSm]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => ?_) (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
    · rw [xCoord_sub_rootOffset]
      exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((map_ne_zero _).mpr (zpow_ne_zero _ fun h0 => hϖ.ne_zero (Subtype.ext h0)))
    · rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2]
      exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((map_ne_zero _).mpr (sub_ne_zero.mpr fun h =>
        (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1)))
  exact quadExt_subalg_incl_hom_eq
    (B := coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s)
    (g := (ratC (S.β s))⁻¹)
    (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne s))) hden_ne
    (denomSm_mem_ringSmPre ϖ hϖ f s)
    (fun z => (z.2 : z.1.fst ∈ ringSm ϖ hϖ f s ∧ z.1.snd / (ratC (S.β s))⁻¹ ∈ ringSm ϖ hϖ f s).1)
    (fun z => (z.2 : z.1.fst ∈ ringSm ϖ hϖ f s ∧ z.1.snd / (ratC (S.β s))⁻¹ ∈ ringSm ϖ hϖ f s).2)
    (fun a => (⟨a.2, by rw [zero_div]; exact zero_mem _⟩ :
      a.1 ∈ ringSm ϖ hϖ f s ∧ (0 : RatFunc L) / (ratC (S.β s))⁻¹ ∈ ringSm ϖ hϖ f s))
    (⟨zero_mem _, by rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne s)))]; exact one_mem _⟩ :
      (0 : RatFunc L) ∈ ringSm ϖ hϖ f s ∧ (ratC (S.β s))⁻¹ / (ratC (S.β s))⁻¹ ∈ ringSm ϖ hϖ f s)
    (fun r => (IsScalarTower.algebraMap_apply (normRingOfIntegers L) (RatFunc L) (CoverAmbientField L c f) r).trans
      (QuadExt.ext rfl rfl))
    hO hx hy

omit [FiniteDimensional K L] in
lemma halfDegCeil_compPoly_add_sum_half_card (s : ProperCluster L f) :
    halfDegCeil (compPoly ϖ hϖ f s) + ∑ w ∈ properChildren f s, w.card / 2 = (s.1.card + 1) / 2 := by
  have hcard : s.1.card = ∑ w ∈ clusterChildren (polyRootSetIn L f) s.1, w.card := by
    conv_lhs => rw [← clusterChildren_biUnion_eq s.2.1 s.2.2]
    convert Finset.card_biUnion (clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s.1)
    rfl
  have hdeg : (compPoly ϖ hϖ f s).natDegree =
      ((clusterChildren (polyRootSetIn L f) s.1).filter (fun w => Odd w.card)).card := by
    rw [compPoly_natDegree, oddFixedChildCount_one_eq_card_odd_children]
  have hsplit : s.1.card = (compPoly ϖ hϖ f s).natDegree + 2 * ∑ w ∈ properChildren f s, w.card / 2 := by
    rw [hcard, hdeg, Finset.card_filter, Finset.mul_sum]; dsimp only [properChildren]
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hpos := Finset.Nonempty.card_pos (Finset.mem_filter.mp hw).2.2.1.2.1
    by_cases h2 : 2 ≤ w.card
    · rw [ite_eq_left h2]
      by_cases ho : Odd w.card
      · rw [ite_eq_left ho]; obtain ⟨m, hm⟩ := ho; omega
      · rw [ite_eq_right ho]; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho; omega
    · have h1 : w.card = 1 := by omega
      rw [ite_eq_right h2, h1]; simp
  dsimp only [halfDegCeil]; omega

omit [FiniteDimensional K L] in
lemma aeval_inv_childUnitPoly (s : ProperCluster L f) :
    Polynomial.aeval ((ratX (residueAlgCl L))⁻¹)
      (∏ w ∈ properChildren f s, (1 - Polynomial.C (childCenterBar ϖ hϖ f s w) * Polynomial.X) ^ (w.card / 2)) =
    ((ratX (residueAlgCl L))⁻¹) ^ (∑ w ∈ properChildren f s, w.card / 2) *
      Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f s) := by
  dsimp only [smUnitPoly]
  rw [map_prod, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_pow, map_pow, ← mul_pow]; congr 1
  rw [map_sub, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_X]
  change 1 - ratC (childCenterBar ϖ hϖ f s w) * (ratX (residueAlgCl L))⁻¹ =
    (ratX (residueAlgCl L))⁻¹ * (ratX (residueAlgCl L) - ratC (childCenterBar ϖ hϖ f s w))
  rw [mul_sub, inv_mul_cancel₀ (ratX_ne_zero _), mul_comm]

omit [FiniteDimensional K L] in
lemma eval_toFunc_of_quad_a1 (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v) (hα : α = none ∨ ∃ t, α = some (some t))
    (p₁ p₂ : (residueAlgCl L)[X]) :
    compChartToFuncField ϖ hϖ f hR2 v α
      (compChartQuadProj ϖ hϖ f hR2 v α
        ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩) =
    match v with
    | Sum.inl _ => ⟨Polynomial.aeval (ratX (residueAlgCl L)) p₁, Polynomial.aeval (ratX (residueAlgCl L)) p₂⟩
    | Sum.inr (_, b) =>
        if b then Polynomial.aeval (ratX (residueAlgCl L)) p₁ - Polynomial.aeval (ratX (residueAlgCl L)) p₂
        else Polynomial.aeval (ratX (residueAlgCl L)) p₁ + Polynomial.aeval (ratX (residueAlgCl L)) p₂ := by
  rcases hα with rfl | ⟨t, rfl⟩ <;> rcases v with s | ⟨s, b⟩
  · exact quadExtA1LocToFuncField_mk _ _ (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) none) p₁ p₂
  · exact p1A1LocToFuncField_oneSheet _ (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) none) _
      (by rw [compChartPoly_eq_one_of_uberEven ϖ hϖ f s b none, map_one]) b p₁ p₂
  · exact quadExtA1LocToFuncField_mk _ _ (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) (some (some t))) p₁ p₂
  · exact p1A1LocToFuncField_oneSheet _ (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) (some (some t))) _
      (by rw [compChartPoly_eq_one_of_uberEven ϖ hϖ f s b (some (some t)), map_one]) b p₁ p₂

omit [FiniteDimensional K L] in
lemma eval_toFunc_of_quad_inf (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (p₁ p₂ : (residueAlgCl L)[X]) :
    compChartToFuncField ϖ hϖ f hR2 v (some none)
      (compChartQuadProj ϖ hϖ f hR2 v (some none)
        ⟨algebraMap (residueAlgCl L)[X] _ p₁, algebraMap (residueAlgCl L)[X] _ p₂⟩) =
    match v with
    | Sum.inl s =>
        ⟨Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) p₁,
         Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) p₂ /
           (ratX (residueAlgCl L)) ^ halfDegCeil (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)⟩
    | Sum.inr (_, b) =>
        if b then Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) p₁ - Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) p₂
        else Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) p₁ + Polynomial.aeval ((ratX (residueAlgCl L))⁻¹) p₂ := by
  rcases v with s | ⟨s, b⟩
  · exact quadExtInfLocToFuncField_mk _ _ (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl s) (some none)) p₁ p₂
  · exact p1InfLocToFuncField_oneSheet _ (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (s, b)) (some none)) _
      (by rw [compChartPoly_eq_one_of_uberEven ϖ hϖ f s b (some none), map_one]) b p₁ p₂

lemma compChartToFuncField_ringHom_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) (α : CompChartIdx f v)
    (x : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (compChartToChartIdx f hR2 v α))
    {q : QuadExt (Localization.Away (compChartDenom ϖ hϖ f hR2 v α))
      (algebraMap (residueAlgCl L)[X] _ (compChartPoly ϖ hϖ f v α))}
    {y : CompFuncField ϖ hϖ f v}
    (h1 : let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
      compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) = q)
    (h2 : compChartToFuncField ϖ hϖ f hR2 v α (compChartQuadProj ϖ hϖ f hR2 v α q) = y) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToFuncField ϖ hϖ f hR2 v α
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α
        (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) = y := by
  intro _
  change compChartToFuncField ϖ hϖ f hR2 v α (compChartQuadProj ϖ hϖ f hR2 v α
    (compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v α
      (x ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)))) = y
  exact (congrArg (fun z => compChartToFuncField ϖ hϖ f hR2 v α (compChartQuadProj ϖ hϖ f hR2 v α z)) h1).trans h2

lemma compChartToFuncField_sm_x (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToFuncField ϖ hϖ f hR2 v none
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none
        ((⟨⟨xCoord ϖ hϖ f (vertexCluster f v), 0⟩, ⟨Algebra.subset_adjoin (Set.mem_insert _ _), by simp⟩⟩ :
          coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v)) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) =
      algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) (ratX (residueAlgCl L)) := by
  intro _
  let x_sm : coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v) :=
    ⟨⟨xCoord ϖ hϖ f (vertexCluster f v), 0⟩, ⟨Algebra.subset_adjoin (Set.mem_insert _ _), by simp⟩⟩
  have h1 : compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none
      (x_sm ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ Polynomial.X, algebraMap (residueAlgCl L)[X] _ 0⟩ :=
    (coverChartSmEquiv_tmul_one (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v) x_sm).trans
      ((quadExt_mk_mul_zero (chartBaseSmEquiv_xCoord ϖ hϖ f (vertexCluster f v))
        (tmul_one_map_zero_algEquiv (chartBaseSmEquiv ϖ hϖ f (vertexCluster f v))
          (show (⟨x_sm.1.snd / (ratC (S.β (vertexCluster f v)))⁻¹, x_sm.2.2⟩ :
            ringSm ϖ hϖ f (vertexCluster f v)) = 0 from Subtype.ext (zero_div _)))).trans
        (QuadExt.ext rfl (map_zero _).symm))
  refine compChartToFuncField_ringHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    v none x_sm h1 ((eval_toFunc_of_quad_a1 ϖ hϖ f hR2 v none (Or.inl rfl) Polynomial.X 0).trans ?_)
  cases v with
  | inl s => rw [algebraMap_ratFunc_compFuncField_inl, Polynomial.aeval_X, map_zero]
  | inr sb =>
    rcases sb with ⟨_, b⟩
    cases b
    · exact (congrArg₂ (· + ·) (Polynomial.aeval_X (ratX (residueAlgCl L)))
        (map_zero (Polynomial.aeval (ratX (residueAlgCl L))))).trans (add_zero _)
    · exact (congrArg₂ (· - ·) (Polynomial.aeval_X (ratX (residueAlgCl L)))
        (map_zero (Polynomial.aeval (ratX (residueAlgCl L))))).trans (sub_zero _)

lemma compChartToFuncField_sm_y (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (v : ClusterVertex L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    compChartToFuncField ϖ hϖ f hR2 v none
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none
        ((⟨⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩, ⟨zero_mem _, by
          rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne (vertexCluster f v))))]; exact one_mem _⟩⟩ :
          coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v)) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))) =
      match v with
      | Sum.inl _ => ⟨0, Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f v))⟩
      | Sum.inr (_, b) =>
          if b then -Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f v))
          else Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f v)) := by
  intro _
  have hy_mem : (⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩ : CoverAmbientField L c f) ∈
      coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v) :=
    ⟨zero_mem _, by rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne (vertexCluster f v))))]; exact one_mem _⟩
  let y_sm : coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v) :=
    ⟨⟨0, (ratC (S.β (vertexCluster f v)))⁻¹⟩, hy_mem⟩
  have h1 : compChartToQuad (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none
      (y_sm ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L)) =
      ⟨algebraMap (residueAlgCl L)[X] _ 0, algebraMap (residueAlgCl L)[X] _ (smUnitPoly ϖ hϖ f (vertexCluster f v))⟩ :=
    (coverChartSmEquiv_tmul_one (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v) y_sm).trans
      ((quadExt_mk_mul_one
        (tmul_one_map_zero_algEquiv (chartBaseSmEquiv ϖ hϖ f (vertexCluster f v))
          (show (⟨y_sm.1.fst, y_sm.2.1⟩ : ringSm ϖ hϖ f (vertexCluster f v)) = 0 from rfl))
        (tmul_one_map_one_algEquiv (chartBaseSmEquiv ϖ hϖ f (vertexCluster f v))
          (show (⟨y_sm.1.snd / (ratC (S.β (vertexCluster f v)))⁻¹, y_sm.2.2⟩ :
            ringSm ϖ hϖ f (vertexCluster f v)) = 1 from
            Subtype.ext (div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne (vertexCluster f v)))))))).trans
        (QuadExt.ext (map_zero _).symm rfl))
  refine compChartToFuncField_ringHom_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    v none y_sm h1 ((eval_toFunc_of_quad_a1 ϖ hϖ f hR2 v none (Or.inl rfl) 0 (smUnitPoly ϖ hϖ f (vertexCluster f v))).trans ?_)
  cases v with
  | inl _ => exact QuadExt.ext (map_zero _) rfl
  | inr sb =>
    rcases sb with ⟨_, b⟩
    cases b
    · exact (congrArg (· + _) (map_zero (Polynomial.aeval (ratX (residueAlgCl L))))).trans (zero_add _)
    · exact (congrArg (· - _) (map_zero (Polynomial.aeval (ratX (residueAlgCl L))))).trans (zero_sub _)

end SpecialFibreNormGenericBase

end SimplyBranched.Conductors.DDMM
