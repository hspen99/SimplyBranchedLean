/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreFiberProd

/-!
# Generic `QuadExt`, Fiber-Product, and Nodal-Disjointness Helpers

Abstract algebraic helpers used by `SpecialFibreCoverCharts.lean`:
1. `quadExtTensorRingEquiv` + `quadExtTensorRingEquiv_tmul`
2. `quadExtRescaleEquiv`, `quadExtMapEquiv`, `quadExtEvalTwo` + `quadExtEvalTwo_surjective`
3. `quadExtAlgFiberProdEquiv`, `algFiberProdCongr`, `algEquiv_tmul_one_mul`
4. `tensorQuadEquivLeft`, `coverQuadChartEquiv` (+ `_tmul_one`, `_tmul_one_eq`)
5. `coverAnEvenChartEquiv` (+ `_tmul_one_fst`, `_tmul_one_fst_eq`, `_tmul_one_snd`, `_tmul_one_snd_eq`)
6. `not_isNodalPoint_of_isDomain_completion`, `not_isNodalPoint_of_isSmoothPoint`,
   `not_isNodalPoint_of_isField_stalk`, and `quadExt_loc_poly_isReduced`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory
open scoped Polynomial TensorProduct

universe u

section SpecialFibreCoverHelpers

/-- Tensor product distributes into `QuadExt` over any commutative ring `R`:
`(QuadExt A h) ⊗[R] k ≃ₐ[k] QuadExt (A ⊗[R] k) (h ⊗ₜ 1)`. -/
def quadExtTensorRingEquiv (R k A : Type u) [CommRing R] [CommRing k] [Algebra R k]
    [CommRing A] [Algebra R A] (h : A) :
    let _ : Algebra k (QuadExt A h ⊗[R] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (A ⊗[R] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt (A ⊗[R] k) (h ⊗ₜ[R] (1 : k))) :=
      ((algebraMap (A ⊗[R] k) (QuadExt (A ⊗[R] k) (h ⊗ₜ[R] (1 : k)))).comp
        (algebraMap k (A ⊗[R] k))).toAlgebra
    (QuadExt A h ⊗[R] k) ≃ₐ[k] QuadExt (A ⊗[R] k) (h ⊗ₜ[R] (1 : k)) := by
  intro _ _ _
  let fwdLin : QuadExt A h ⊗[R] k →ₗ[R] QuadExt (A ⊗[R] k) (h ⊗ₜ[R] (1 : k)) :=
    TensorProduct.lift
      { toFun := fun z =>
          { toFun := fun c => ⟨z.fst ⊗ₜ[R] c, z.snd ⊗ₜ[R] c⟩
            map_add' := fun _ _ => by ext <;> simp [TensorProduct.tmul_add]
            map_smul' := fun a c => by
              ext <;>
              · simp [Algebra.smul_def, Algebra.TensorProduct.tmul_mul_tmul]
                rw [← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul] }
        map_add' := fun x y => LinearMap.ext fun c => by ext <;> simp [TensorProduct.add_tmul]
        map_smul' := fun a x => LinearMap.ext fun c => by
          ext <;> simp [Algebra.smul_def, Algebra.TensorProduct.tmul_mul_tmul] }
  have hfwdLin_tmul : ∀ (z : QuadExt A h) (c : k),
      fwdLin (z ⊗ₜ[R] c) = ⟨z.fst ⊗ₜ[R] c, z.snd ⊗ₜ[R] c⟩ := fun z c =>
    TensorProduct.lift.tmul z c
  let fwd : (QuadExt A h ⊗[R] k) →+* QuadExt (A ⊗[R] k) (h ⊗ₜ[R] (1 : k)) :=
    { toFun := fwdLin
      map_one' := by
        change fwdLin ((1 : QuadExt A h) ⊗ₜ[R] (1 : k)) = 1
        rw [hfwdLin_tmul]; ext
        · rfl
        · exact TensorProduct.zero_tmul _ _
      map_mul' := fun x y => by
        induction x using TensorProduct.inductionOn with
        | tmul z₁ c₁ =>
          induction y using TensorProduct.inductionOn with
          | tmul z₂ c₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, hfwdLin_tmul, hfwdLin_tmul, hfwdLin_tmul]
            ext
            · change (z₁.fst * z₂.fst + h * z₁.snd * z₂.snd) ⊗ₜ[R] (c₁ * c₂) =
                (z₁.fst ⊗ₜ[R] c₁) * (z₂.fst ⊗ₜ[R] c₂) + (h ⊗ₜ[R] 1) * (z₁.snd ⊗ₜ[R] c₁) * (z₂.snd ⊗ₜ[R] c₂)
              rw [TensorProduct.add_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            · change (z₁.fst * z₂.snd + z₁.snd * z₂.fst) ⊗ₜ[R] (c₁ * c₂) =
                (z₁.fst ⊗ₜ[R] c₁) * (z₂.snd ⊗ₜ[R] c₂) + (z₁.snd ⊗ₜ[R] c₁) * (z₂.fst ⊗ₜ[R] c₂)
              rw [TensorProduct.add_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.tmul_mul_tmul]
          | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
        | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
      map_zero' := map_zero fwdLin
      map_add' := map_add fwdLin }
  let toQ : (A ⊗[R] k) →+* (QuadExt A h ⊗[R] k) :=
    (Algebra.TensorProduct.map (Algebra.ofId A (QuadExt A h) |>.restrictScalars R) (AlgHom.id R k)).toRingHom
  let genT : QuadExt A h ⊗[R] k := quadExtGen h ⊗ₜ[R] 1
  let inv : QuadExt (A ⊗[R] k) (h ⊗ₜ[R] (1 : k)) →+* (QuadExt A h ⊗[R] k) :=
    { toFun := fun z => toQ z.fst + toQ z.snd * genT
      map_one' := by simp [toQ]
      map_mul' := fun x y => by
        have hgen_sq : genT * genT = toQ (h ⊗ₜ[R] 1) := by
          dsimp only [genT, toQ]
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← sq, quadExtGen_sq]
          change (algebraMap A (QuadExt A h) h) ⊗ₜ[R] (1 : k) =
            Algebra.TensorProduct.map ((Algebra.ofId A (QuadExt A h)).restrictScalars R)
              (AlgHom.id R k) (h ⊗ₜ[R] 1)
          rw [Algebra.TensorProduct.map_tmul]; rfl
        simp only [quadExt_mul_fst, quadExt_mul_snd, map_add, map_mul]
        linear_combination (toQ x.snd * toQ y.snd) * hgen_sq.symm
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add]; ring }
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom fwd inv ?_ ?_) (fun c => ?_)
  · apply RingHom.ext; intro w
    have hfwd_toQ : ∀ t : A ⊗[R] k, fwd (toQ t) = ⟨t, 0⟩ := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a c =>
        change fwd (Algebra.TensorProduct.map ((Algebra.ofId A (QuadExt A h)).restrictScalars R)
          (AlgHom.id R k) (a ⊗ₜ[R] c)) = ⟨a ⊗ₜ[R] c, 0⟩
        rw [Algebra.TensorProduct.map_tmul]
        change fwdLin (⟨a, 0⟩ ⊗ₜ[R] c) = ⟨a ⊗ₜ[R] c, 0⟩
        rw [hfwdLin_tmul]; ext
        · rfl
        · exact TensorProduct.zero_tmul _ _
      | add x y hx hy => rw [map_add, map_add, hx, hy]; ext <;> simp
    have hfwd_genT : fwd genT = ⟨0, 1⟩ := by
      change fwdLin (quadExtGen h ⊗ₜ[R] (1 : k)) = ⟨0, 1⟩
      rw [hfwdLin_tmul]; ext
      · exact TensorProduct.zero_tmul _ _
      · rfl
    change fwd (toQ w.fst + toQ w.snd * genT) = w
    rw [map_add, map_mul, hfwd_toQ w.fst, hfwd_toQ w.snd, hfwd_genT]
    ext <;> simp
  · apply RingHom.ext; intro x
    induction x using TensorProduct.inductionOn with
    | tmul z c =>
      change inv (fwdLin (z ⊗ₜ[R] c)) = z ⊗ₜ[R] c
      rw [hfwdLin_tmul]
      change toQ (z.fst ⊗ₜ[R] c) + toQ (z.snd ⊗ₜ[R] c) * genT = z ⊗ₜ[R] c
      have htoQ : ∀ a : A, toQ (a ⊗ₜ[R] c) = (⟨a, 0⟩ : QuadExt A h) ⊗ₜ[R] c := fun a => by
        change Algebra.TensorProduct.map ((Algebra.ofId A (QuadExt A h)).restrictScalars R)
          (AlgHom.id R k) (a ⊗ₜ[R] c) = _
        rw [Algebra.TensorProduct.map_tmul]; rfl
      rw [htoQ z.fst, htoQ z.snd]
      dsimp only [genT]
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.add_tmul]
      congr 1; ext <;> simp [quadExtGen]
    | add x y hx hy =>
      change inv (fwd (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  · change fwdLin ((1 : QuadExt A h) ⊗ₜ[R] c) = ⟨(1 : A) ⊗ₜ[R] c, 0⟩
    rw [hfwdLin_tmul]; ext
    · rfl
    · exact TensorProduct.zero_tmul _ _

lemma quadExtTensorRingEquiv_tmul (R k A : Type u) [CommRing R] [CommRing k] [Algebra R k]
    [CommRing A] [Algebra R A] (h : A) (z : QuadExt A h) (c : k) :
    quadExtTensorRingEquiv R k A h (z ⊗ₜ[R] c) = ⟨z.fst ⊗ₜ[R] c, z.snd ⊗ₜ[R] c⟩ :=
  rfl

/-- Rescaling isomorphism `QuadExt A (u² * h) ≃ₐ[k] QuadExt A h` for `u : Aˣ`. -/
def quadExtRescaleEquiv {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (u : Aˣ) (h : A) :
    let _ : Algebra k (QuadExt A (u.1 ^ 2 * h)) :=
      ((algebraMap A (QuadExt A (u.1 ^ 2 * h))).comp (algebraMap k A)).toAlgebra
    let _ : Algebra k (QuadExt A h) :=
      ((algebraMap A (QuadExt A h)).comp (algebraMap k A)).toAlgebra
    QuadExt A (u.1 ^ 2 * h) ≃ₐ[k] QuadExt A h :=
  let _ : Algebra k (QuadExt A (u.1 ^ 2 * h)) :=
    ((algebraMap A (QuadExt A (u.1 ^ 2 * h))).comp (algebraMap k A)).toAlgebra
  let _ : Algebra k (QuadExt A h) :=
    ((algebraMap A (QuadExt A h)).comp (algebraMap k A)).toAlgebra
  { toFun := fun z => ⟨z.fst, u.1 * z.snd⟩
    invFun := fun z => ⟨z.fst, (u⁻¹ : Aˣ).1 * z.snd⟩
    left_inv := fun z => QuadExt.ext rfl (by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul])
    right_inv := fun z => QuadExt.ext rfl (by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul])
    map_mul' := fun x y => QuadExt.ext (by dsimp; ring) (by dsimp; ring)
    map_add' := fun x y => QuadExt.ext rfl (by dsimp; ring)
    commutes' := fun r => QuadExt.ext rfl (by simp) }

/-- Transport `QuadExt A hA ≃ₐ[k] QuadExt B hB` along `e : A ≃ₐ[k] B` with `e hA = hB`. -/
def quadExtMapEquiv {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) {hA : A} {hB : B} (he : e hA = hB) :
    let _ : Algebra k (QuadExt A hA) := ((algebraMap A (QuadExt A hA)).comp (algebraMap k A)).toAlgebra
    let _ : Algebra k (QuadExt B hB) := ((algebraMap B (QuadExt B hB)).comp (algebraMap k B)).toAlgebra
    QuadExt A hA ≃ₐ[k] QuadExt B hB :=
  let _ : Algebra k (QuadExt A hA) := ((algebraMap A (QuadExt A hA)).comp (algebraMap k A)).toAlgebra
  let _ : Algebra k (QuadExt B hB) := ((algebraMap B (QuadExt B hB)).comp (algebraMap k B)).toAlgebra
  { toFun := fun z => ⟨e z.fst, e z.snd⟩
    invFun := fun z => ⟨e.symm z.fst, e.symm z.snd⟩
    left_inv := fun z => QuadExt.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
    right_inv := fun z => QuadExt.ext (e.apply_symm_apply _) (e.apply_symm_apply _)
    map_mul' := fun x y => QuadExt.ext (by simp [map_add, map_mul, he]) (by simp [map_add, map_mul])
    map_add' := fun x y => QuadExt.ext (map_add e _ _) (map_add e _ _)
    commutes' := fun r => QuadExt.ext (e.commutes r) (map_zero e) }

/-- Two-point evaluation `QuadExt A h →ₐ[k] k × k` at a `k`-point `π : A →ₐ[k] k` where `π h = a²`. -/
def quadExtEvalTwo {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (π : A →ₐ[k] k) {h : A} (a : kˣ) (ha : a.1 ^ 2 = π h) :
    let _ : Algebra k (QuadExt A h) := ((algebraMap A (QuadExt A h)).comp (algebraMap k A)).toAlgebra
    QuadExt A h →ₐ[k] k × k :=
  let _ : Algebra k (QuadExt A h) := ((algebraMap A (QuadExt A h)).comp (algebraMap k A)).toAlgebra
  { toFun := fun z => (π z.fst + a.1 * π z.snd, π z.fst - a.1 * π z.snd)
    map_one' := by simp
    map_mul' := fun x y => by
      ext <;> dsimp <;> simp only [map_add, map_mul, ← ha] <;> ring
    map_zero' := by simp
    map_add' := fun x y => by ext <;> dsimp <;> rw [map_add, map_add] <;> ring
    commutes' := fun r => by ext <;> simp }

lemma quadExtEvalTwo_surjective {k A : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    [CommRing A] [Algebra k A] (π : A →ₐ[k] k) {h : A} (a : kˣ) (ha : a.1 ^ 2 = π h) :
    Function.Surjective (quadExtEvalTwo π a ha) := fun ⟨c₁, c₂⟩ => by
  refine ⟨⟨algebraMap k A ((c₁ + c₂) / 2), algebraMap k A ((a⁻¹ : kˣ).1 * ((c₁ - c₂) / 2))⟩, ?_⟩
  ext <;> dsimp [quadExtEvalTwo] <;> rw [π.commutes, π.commutes] <;>
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  · have hw : a.1 * (a⁻¹ : kˣ).1 = 1 := Units.mul_inv a
    calc (c₁ + c₂) / 2 + a.1 * ((a⁻¹ : kˣ).1 * ((c₁ - c₂) / 2))
        = (c₁ + c₂) / 2 + (a.1 * (a⁻¹ : kˣ).1) * ((c₁ - c₂) / 2) := by ring
      _ = c₁ := by rw [hw, one_mul]; field_simp [h2]; ring
  · have hw : a.1 * (a⁻¹ : kˣ).1 = 1 := Units.mul_inv a
    calc (c₁ + c₂) / 2 - a.1 * ((a⁻¹ : kˣ).1 * ((c₁ - c₂) / 2))
        = (c₁ + c₂) / 2 - (a.1 * (a⁻¹ : kˣ).1) * ((c₁ - c₂) / 2) := by ring
      _ = c₂ := by rw [hw, one_mul]; field_simp [h2]; ring

/-- `QuadExt (A₁ ×_k A₂) h ≃ₐ[k] (QuadExt A₁ h₁) ×_{k × k} (QuadExt A₂ h₂)` when `π₁ h₁ = a²` and `2 ≠ 0`. -/
def quadExtAlgFiberProdEquiv {k A₁ A₂ : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    [CommRing A₁] [CommRing A₂] [Algebra k A₁] [Algebra k A₂]
    (π₁ : A₁ →ₐ[k] k) (π₂ : A₂ →ₐ[k] k) (h : AlgFiberProd π₁ π₂) (a : kˣ) (ha : a.1 ^ 2 = π₁ h.1.1) :
    let _ : Algebra k (QuadExt (AlgFiberProd π₁ π₂) h) :=
      ((algebraMap (AlgFiberProd π₁ π₂) _).comp (algebraMap k (AlgFiberProd π₁ π₂))).toAlgebra
    let _ : Algebra k (QuadExt A₁ h.1.1) := ((algebraMap A₁ _).comp (algebraMap k A₁)).toAlgebra
    let _ : Algebra k (QuadExt A₂ h.1.2) := ((algebraMap A₂ _).comp (algebraMap k A₂)).toAlgebra
    QuadExt (AlgFiberProd π₁ π₂) h ≃ₐ[k]
      AlgFiberProd (quadExtEvalTwo π₁ a ha) (quadExtEvalTwo π₂ a (ha.trans h.2)) :=
  let _ : Algebra k (QuadExt (AlgFiberProd π₁ π₂) h) :=
    ((algebraMap (AlgFiberProd π₁ π₂) _).comp (algebraMap k (AlgFiberProd π₁ π₂))).toAlgebra
  let _ : Algebra k (QuadExt A₁ h.1.1) := ((algebraMap A₁ _).comp (algebraMap k A₁)).toAlgebra
  let _ : Algebra k (QuadExt A₂ h.1.2) := ((algebraMap A₂ _).comp (algebraMap k A₂)).toAlgebra
  { toFun := fun z => ⟨(⟨z.fst.1.1, z.snd.1.1⟩, ⟨z.fst.1.2, z.snd.1.2⟩), by
      ext <;> dsimp [quadExtEvalTwo] <;> rw [z.fst.2, z.snd.2]⟩
    invFun := fun p =>
      have h1 : π₁ p.1.1.fst + a.1 * π₁ p.1.1.snd = π₂ p.1.2.fst + a.1 * π₂ p.1.2.snd :=
        congrArg Prod.fst p.2
      have h2' : π₁ p.1.1.fst - a.1 * π₁ p.1.1.snd = π₂ p.1.2.fst - a.1 * π₂ p.1.2.snd :=
        congrArg Prod.snd p.2
      have hfst : π₁ p.1.1.fst = π₂ p.1.2.fst := mul_left_cancel₀ h2 (by linear_combination h1 + h2')
      have hsnd : π₁ p.1.1.snd = π₂ p.1.2.snd :=
        mul_left_cancel₀ (mul_ne_zero h2 a.ne_zero) (by linear_combination h1 - h2')
      ⟨⟨(p.1.1.fst, p.1.2.fst), hfst⟩, ⟨(p.1.1.snd, p.1.2.snd), hsnd⟩⟩
    left_inv := fun z => QuadExt.ext (Subtype.ext (Prod.ext rfl rfl)) (Subtype.ext (Prod.ext rfl rfl))
    right_inv := fun p => Subtype.ext (Prod.ext (QuadExt.ext rfl rfl) (QuadExt.ext rfl rfl))
    map_mul' := fun x y => Subtype.ext (Prod.ext (QuadExt.ext rfl rfl) (QuadExt.ext rfl rfl))
    map_add' := fun x y => Subtype.ext (Prod.ext (QuadExt.ext rfl rfl) (QuadExt.ext rfl rfl))
    commutes' := fun r => Subtype.ext (Prod.ext (QuadExt.ext rfl rfl) (QuadExt.ext rfl rfl)) }

/-- Transport `AlgFiberProd` along algebra isomorphisms `e₁ : D₁ ≃ₐ[k] D₁'` and `e₂ : D₂ ≃ₐ[k] D₂'`. -/
def algFiberProdCongr {k D₁ D₂ D₁' D₂' E : Type u} [Field k]
    [CommRing D₁] [CommRing D₂] [CommRing D₁'] [CommRing D₂'] [CommRing E]
    [Algebra k D₁] [Algebra k D₂] [Algebra k D₁'] [Algebra k D₂'] [Algebra k E]
    {π₁ : D₁ →ₐ[k] E} {π₂ : D₂ →ₐ[k] E} {π₁' : D₁' →ₐ[k] E} {π₂' : D₂' →ₐ[k] E}
    (e₁ : D₁ ≃ₐ[k] D₁') (e₂ : D₂ ≃ₐ[k] D₂')
    (h₁ : ∀ x, π₁' (e₁ x) = π₁ x) (h₂ : ∀ y, π₂' (e₂ y) = π₂ y) :
    AlgFiberProd π₁ π₂ ≃ₐ[k] AlgFiberProd π₁' π₂' where
  toFun p := ⟨(e₁ p.1.1, e₂ p.1.2), by show π₁' (e₁ p.1.1) = π₂' (e₂ p.1.2); rw [h₁, h₂]; exact p.2⟩
  invFun q := ⟨(e₁.symm q.1.1, e₂.symm q.1.2), by
    show π₁ (e₁.symm q.1.1) = π₂ (e₂.symm q.1.2)
    rw [← h₁ (e₁.symm q.1.1), ← h₂ (e₂.symm q.1.2), e₁.apply_symm_apply, e₂.apply_symm_apply]; exact q.2⟩
  left_inv p := Subtype.ext (Prod.ext (e₁.symm_apply_apply _) (e₂.symm_apply_apply _))
  right_inv q := Subtype.ext (Prod.ext (e₁.apply_symm_apply _) (e₂.apply_symm_apply _))
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul e₁ _ _) (map_mul e₂ _ _))
  map_add' _ _ := Subtype.ext (Prod.ext (map_add e₁ _ _) (map_add e₂ _ _))
  commutes' r := Subtype.ext (Prod.ext (e₁.commutes r) (e₂.commutes r))

lemma algEquiv_tmul_one_mul {O k R A : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing R] [Algebra O R] [CommRing A] [Algebra k A]
    (e : let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (R ⊗[O] k) ≃ₐ[k] A)
    {a b c : R} (hc : c = a * b) :
    e (c ⊗ₜ[O] (1 : k)) = e (a ⊗ₜ[O] (1 : k)) * e (b ⊗ₜ[O] (1 : k)) := by
  let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  have htm : c ⊗ₜ[O] (1 : k) = (a ⊗ₜ[O] (1 : k)) * (b ⊗ₜ[O] (1 : k)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hc]
  rw [htm, map_mul]

def tensorQuadEquivLeft
    {O k RBase RCov : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    {hA : RBase} (eQuad : RCov ≃ₐ[O] QuadExt RBase hA) :
    let _ : Algebra k (RCov ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt RBase hA ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    (RCov ⊗[O] k) ≃ₐ[k] (QuadExt RBase hA ⊗[O] k) :=
  let _ : Algebra k (RCov ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (QuadExt RBase hA ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.congr eQuad AlgEquiv.refl).toRingEquiv)
    (fun r => by
      change Algebra.TensorProduct.map eQuad.toAlgHom (AlgHom.id O k) (1 ⊗ₜ[O] r) = 1 ⊗ₜ r
      rw [Algebra.TensorProduct.map_tmul, map_one]; rfl)

lemma tensorQuadEquivLeft_tmul_one
    {O k RBase RCov : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    {hA : RBase} (eQuad : RCov ≃ₐ[O] QuadExt RBase hA) (x : RCov) :
    tensorQuadEquivLeft eQuad (x ⊗ₜ[O] (1 : k)) = (eQuad x) ⊗ₜ[O] (1 : k) := by
  change Algebra.TensorProduct.map eQuad.toAlgHom (AlgHom.id O k) (x ⊗ₜ[O] (1 : k)) = _
  rw [Algebra.TensorProduct.map_tmul]; rfl

def coverQuadChartEquiv
    {O k RBase RCov A : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    [CommRing A] [Algebra k A]
    {hA : RBase} {hBar : A} {u : Aˣ}
    (eQuad : RCov ≃ₐ[O] QuadExt RBase hA)
    (eBase :
      let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (RBase ⊗[O] k) ≃ₐ[k] A)
    (he : eBase (hA ⊗ₜ[O] (1 : k)) = u.1 ^ 2 * hBar) :
    let _ : Algebra k (RCov ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt A hBar) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
    (RCov ⊗[O] k) ≃ₐ[k] QuadExt A hBar :=
  let _ : Algebra k (RCov ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (QuadExt RBase hA ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (QuadExt A hBar) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
  (tensorQuadEquivLeft eQuad).trans
    ((quadExtTensorRingEquiv O k RBase hA).trans
      ((quadExtMapEquiv eBase he).trans
        (quadExtRescaleEquiv (k := k) u hBar)))

lemma coverQuadChartEquiv_tmul_one
    {O k RBase RCov A : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    [CommRing A] [Algebra k A]
    {hA : RBase} {hBar : A} {u : Aˣ}
    (eQuad : RCov ≃ₐ[O] QuadExt RBase hA)
    (eBase :
      let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (RBase ⊗[O] k) ≃ₐ[k] A)
    (he : eBase (hA ⊗ₜ[O] (1 : k)) = u.1 ^ 2 * hBar) (x : RCov) :
    coverQuadChartEquiv eQuad eBase he (x ⊗ₜ[O] (1 : k)) =
      ⟨eBase ((eQuad x).fst ⊗ₜ[O] (1 : k)), u.1 * eBase ((eQuad x).snd ⊗ₜ[O] (1 : k))⟩ := by
  dsimp only [coverQuadChartEquiv, AlgEquiv.trans_apply]
  rw [tensorQuadEquivLeft_tmul_one, quadExtTensorRingEquiv_tmul]
  rfl

lemma coverQuadChartEquiv_tmul_one_eq
    {O k RBase RCov A : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    [CommRing A] [Algebra k A]
    {hA : RBase} {hBar : A} {u : Aˣ}
    (eQuad : RCov ≃ₐ[O] QuadExt RBase hA)
    (eBase :
      let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (RBase ⊗[O] k) ≃ₐ[k] A)
    (he : eBase (hA ⊗ₜ[O] (1 : k)) = u.1 ^ 2 * hBar)
    (x : RCov) {a b : RBase} {uVal : A}
    (ha : (eQuad x).fst = a) (hb : (eQuad x).snd = b) (hu : u.1 = uVal) :
    coverQuadChartEquiv eQuad eBase he (x ⊗ₜ[O] (1 : k)) =
      ⟨eBase (a ⊗ₜ[O] (1 : k)), uVal * eBase (b ⊗ₜ[O] (1 : k))⟩ := by
  rw [coverQuadChartEquiv_tmul_one, ha, hb, hu]

def coverAnEvenChartEquiv
    {O k RBase RCov AU AV : Type u} [CommRing O] [Field k] [Algebra O k]
    (h2 : (2 : k) ≠ 0)
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    [CommRing AU] [Algebra k AU] [CommRing AV] [Algebra k AV]
    {πU : AU →ₐ[k] k} {πV : AV →ₐ[k] k}
    {hA : RBase} {hFP : AlgFiberProd πU πV} {hU_bar : AU} {hV_bar : AV}
    {a : kˣ} {uP : AUˣ} {uC : AVˣ}
    (evP : let _ : Algebra k (QuadExt AU hU_bar) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      QuadExt AU hU_bar →ₐ[k] k × k)
    (evC : let _ : Algebra k (QuadExt AV hV_bar) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      QuadExt AV hV_bar →ₐ[k] k × k)
    (eQuad : RCov ≃ₐ[O] QuadExt RBase hA)
    (eBase :
      let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (RBase ⊗[O] k) ≃ₐ[k] AlgFiberProd πU πV)
    (he : eBase (hA ⊗ₜ[O] (1 : k)) = hFP)
    (ha_sq : a.1 ^ 2 = πU hFP.1.1)
    (hP_eq : hFP.1.1 = uP.1 ^ 2 * hU_bar)
    (hC_eq : hFP.1.2 = uC.1 ^ 2 * hV_bar)
    (h1 : let _ : Algebra k (QuadExt AU hFP.1.1) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      ∀ z : QuadExt AU hFP.1.1, evP ⟨z.fst, uP.1 * z.snd⟩ = quadExtEvalTwo πU a ha_sq z)
    (h2_ev : let _ : Algebra k (QuadExt AV hFP.1.2) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      ∀ z : QuadExt AV hFP.1.2, evC ⟨z.fst, uC.1 * z.snd⟩ = quadExtEvalTwo πV a (ha_sq.trans hFP.2) z) :
    let _ : Algebra k (RCov ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (QuadExt AU hU_bar) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
    let _ : Algebra k (QuadExt AV hV_bar) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
    (RCov ⊗[O] k) ≃ₐ[k] AlgFiberProd evP evC :=
  let _ : Algebra k (RCov ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (QuadExt RBase hA ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra k (QuadExt AU hFP.1.1) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
  let _ : Algebra k (QuadExt AV hFP.1.2) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
  let _ : Algebra k (QuadExt AU hU_bar) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
  let _ : Algebra k (QuadExt AV hV_bar) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
  let eL : QuadExt AU hFP.1.1 ≃ₐ[k] QuadExt AU hU_bar :=
    (quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := AU)) hP_eq).trans
      (quadExtRescaleEquiv (k := k) uP hU_bar)
  let eR : QuadExt AV hFP.1.2 ≃ₐ[k] QuadExt AV hV_bar :=
    (quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := AV)) hC_eq).trans
      (quadExtRescaleEquiv (k := k) uC hV_bar)
  (tensorQuadEquivLeft eQuad).trans
    ((quadExtTensorRingEquiv O k RBase hA).trans
      ((quadExtMapEquiv eBase he).trans
        ((quadExtAlgFiberProdEquiv h2 πU πV hFP a ha_sq).trans
          (algFiberProdCongr eL eR h1 h2_ev))))

lemma coverAnEvenChartEquiv_tmul_one_fst
    {O k RBase RCov AU AV : Type u} [CommRing O] [Field k] [Algebra O k]
    (h2 : (2 : k) ≠ 0)
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    [CommRing AU] [Algebra k AU] [CommRing AV] [Algebra k AV]
    {πU : AU →ₐ[k] k} {πV : AV →ₐ[k] k}
    {hA : RBase} {hFP : AlgFiberProd πU πV} {hU_bar : AU} {hV_bar : AV}
    {a : kˣ} {uP : AUˣ} {uC : AVˣ}
    (evP : let _ : Algebra k (QuadExt AU hU_bar) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      QuadExt AU hU_bar →ₐ[k] k × k)
    (evC : let _ : Algebra k (QuadExt AV hV_bar) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      QuadExt AV hV_bar →ₐ[k] k × k)
    (eQuad : RCov ≃ₐ[O] QuadExt RBase hA)
    (eBase :
      let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (RBase ⊗[O] k) ≃ₐ[k] AlgFiberProd πU πV)
    (he : eBase (hA ⊗ₜ[O] (1 : k)) = hFP)
    (ha_sq : a.1 ^ 2 = πU hFP.1.1)
    (hP_eq : hFP.1.1 = uP.1 ^ 2 * hU_bar)
    (hC_eq : hFP.1.2 = uC.1 ^ 2 * hV_bar)
    (h1 : let _ : Algebra k (QuadExt AU hFP.1.1) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      ∀ z : QuadExt AU hFP.1.1, evP ⟨z.fst, uP.1 * z.snd⟩ = quadExtEvalTwo πU a ha_sq z)
    (h2_ev : let _ : Algebra k (QuadExt AV hFP.1.2) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      ∀ z : QuadExt AV hFP.1.2, evC ⟨z.fst, uC.1 * z.snd⟩ = quadExtEvalTwo πV a (ha_sq.trans hFP.2) z)
    (x : RCov) :
    (coverAnEvenChartEquiv h2 evP evC eQuad eBase he ha_sq hP_eq hC_eq h1 h2_ev (x ⊗ₜ[O] (1 : k))).1.1 =
      ⟨(eBase ((eQuad x).fst ⊗ₜ[O] (1 : k))).1.1, uP.1 * (eBase ((eQuad x).snd ⊗ₜ[O] (1 : k))).1.1⟩ := by
  dsimp only [coverAnEvenChartEquiv, AlgEquiv.trans_apply]
  rw [tensorQuadEquivLeft_tmul_one, quadExtTensorRingEquiv_tmul]
  rfl

lemma coverAnEvenChartEquiv_tmul_one_fst_eq
    {O k RBase RCov AU AV : Type u} [CommRing O] [Field k] [Algebra O k]
    (h2 : (2 : k) ≠ 0)
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    [CommRing AU] [Algebra k AU] [CommRing AV] [Algebra k AV]
    {πU : AU →ₐ[k] k} {πV : AV →ₐ[k] k}
    {hA : RBase} {hFP : AlgFiberProd πU πV} {hU_bar : AU} {hV_bar : AV}
    {a : kˣ} {uP : AUˣ} {uC : AVˣ}
    (evP : let _ : Algebra k (QuadExt AU hU_bar) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      QuadExt AU hU_bar →ₐ[k] k × k)
    (evC : let _ : Algebra k (QuadExt AV hV_bar) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      QuadExt AV hV_bar →ₐ[k] k × k)
    (eQuad : RCov ≃ₐ[O] QuadExt RBase hA)
    (eBase :
      let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (RBase ⊗[O] k) ≃ₐ[k] AlgFiberProd πU πV)
    (he : eBase (hA ⊗ₜ[O] (1 : k)) = hFP)
    (ha_sq : a.1 ^ 2 = πU hFP.1.1)
    (hP_eq : hFP.1.1 = uP.1 ^ 2 * hU_bar)
    (hC_eq : hFP.1.2 = uC.1 ^ 2 * hV_bar)
    (h1 : let _ : Algebra k (QuadExt AU hFP.1.1) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      ∀ z : QuadExt AU hFP.1.1, evP ⟨z.fst, uP.1 * z.snd⟩ = quadExtEvalTwo πU a ha_sq z)
    (h2_ev : let _ : Algebra k (QuadExt AV hFP.1.2) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      ∀ z : QuadExt AV hFP.1.2, evC ⟨z.fst, uC.1 * z.snd⟩ = quadExtEvalTwo πV a (ha_sq.trans hFP.2) z)
    (x : RCov) {a₀ b₀ : RBase} {uVal : AU}
    (ha : (eQuad x).fst = a₀) (hb : (eQuad x).snd = b₀) (hu : uP.1 = uVal) :
    (coverAnEvenChartEquiv h2 evP evC eQuad eBase he ha_sq hP_eq hC_eq h1 h2_ev (x ⊗ₜ[O] (1 : k))).1.1 =
      ⟨(eBase (a₀ ⊗ₜ[O] (1 : k))).1.1, uVal * (eBase (b₀ ⊗ₜ[O] (1 : k))).1.1⟩ := by
  rw [coverAnEvenChartEquiv_tmul_one_fst, ha, hb, hu]

lemma coverAnEvenChartEquiv_tmul_one_snd
    {O k RBase RCov AU AV : Type u} [CommRing O] [Field k] [Algebra O k]
    (h2 : (2 : k) ≠ 0)
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    [CommRing AU] [Algebra k AU] [CommRing AV] [Algebra k AV]
    {πU : AU →ₐ[k] k} {πV : AV →ₐ[k] k}
    {hA : RBase} {hFP : AlgFiberProd πU πV} {hU_bar : AU} {hV_bar : AV}
    {a : kˣ} {uP : AUˣ} {uC : AVˣ}
    (evP : let _ : Algebra k (QuadExt AU hU_bar) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      QuadExt AU hU_bar →ₐ[k] k × k)
    (evC : let _ : Algebra k (QuadExt AV hV_bar) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      QuadExt AV hV_bar →ₐ[k] k × k)
    (eQuad : RCov ≃ₐ[O] QuadExt RBase hA)
    (eBase :
      let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (RBase ⊗[O] k) ≃ₐ[k] AlgFiberProd πU πV)
    (he : eBase (hA ⊗ₜ[O] (1 : k)) = hFP)
    (ha_sq : a.1 ^ 2 = πU hFP.1.1)
    (hP_eq : hFP.1.1 = uP.1 ^ 2 * hU_bar)
    (hC_eq : hFP.1.2 = uC.1 ^ 2 * hV_bar)
    (h1 : let _ : Algebra k (QuadExt AU hFP.1.1) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      ∀ z : QuadExt AU hFP.1.1, evP ⟨z.fst, uP.1 * z.snd⟩ = quadExtEvalTwo πU a ha_sq z)
    (h2_ev : let _ : Algebra k (QuadExt AV hFP.1.2) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      ∀ z : QuadExt AV hFP.1.2, evC ⟨z.fst, uC.1 * z.snd⟩ = quadExtEvalTwo πV a (ha_sq.trans hFP.2) z)
    (x : RCov) :
    (coverAnEvenChartEquiv h2 evP evC eQuad eBase he ha_sq hP_eq hC_eq h1 h2_ev (x ⊗ₜ[O] (1 : k))).1.2 =
      ⟨(eBase ((eQuad x).fst ⊗ₜ[O] (1 : k))).1.2, uC.1 * (eBase ((eQuad x).snd ⊗ₜ[O] (1 : k))).1.2⟩ := by
  dsimp only [coverAnEvenChartEquiv, AlgEquiv.trans_apply]
  rw [tensorQuadEquivLeft_tmul_one, quadExtTensorRingEquiv_tmul]
  rfl

lemma coverAnEvenChartEquiv_tmul_one_snd_eq
    {O k RBase RCov AU AV : Type u} [CommRing O] [Field k] [Algebra O k]
    (h2 : (2 : k) ≠ 0)
    [CommRing RBase] [Algebra O RBase] [CommRing RCov] [Algebra O RCov]
    [CommRing AU] [Algebra k AU] [CommRing AV] [Algebra k AV]
    {πU : AU →ₐ[k] k} {πV : AV →ₐ[k] k}
    {hA : RBase} {hFP : AlgFiberProd πU πV} {hU_bar : AU} {hV_bar : AV}
    {a : kˣ} {uP : AUˣ} {uC : AVˣ}
    (evP : let _ : Algebra k (QuadExt AU hU_bar) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      QuadExt AU hU_bar →ₐ[k] k × k)
    (evC : let _ : Algebra k (QuadExt AV hV_bar) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      QuadExt AV hV_bar →ₐ[k] k × k)
    (eQuad : RCov ≃ₐ[O] QuadExt RBase hA)
    (eBase :
      let _ : Algebra k (RBase ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
      (RBase ⊗[O] k) ≃ₐ[k] AlgFiberProd πU πV)
    (he : eBase (hA ⊗ₜ[O] (1 : k)) = hFP)
    (ha_sq : a.1 ^ 2 = πU hFP.1.1)
    (hP_eq : hFP.1.1 = uP.1 ^ 2 * hU_bar)
    (hC_eq : hFP.1.2 = uC.1 ^ 2 * hV_bar)
    (h1 : let _ : Algebra k (QuadExt AU hFP.1.1) := ((algebraMap AU _).comp (algebraMap k AU)).toAlgebra
      ∀ z : QuadExt AU hFP.1.1, evP ⟨z.fst, uP.1 * z.snd⟩ = quadExtEvalTwo πU a ha_sq z)
    (h2_ev : let _ : Algebra k (QuadExt AV hFP.1.2) := ((algebraMap AV _).comp (algebraMap k AV)).toAlgebra
      ∀ z : QuadExt AV hFP.1.2, evC ⟨z.fst, uC.1 * z.snd⟩ = quadExtEvalTwo πV a (ha_sq.trans hFP.2) z)
    (x : RCov) {a₀ b₀ : RBase} {uVal : AV}
    (ha : (eQuad x).fst = a₀) (hb : (eQuad x).snd = b₀) (hu : uC.1 = uVal) :
    (coverAnEvenChartEquiv h2 evP evC eQuad eBase he ha_sq hP_eq hC_eq h1 h2_ev (x ⊗ₜ[O] (1 : k))).1.2 =
      ⟨(eBase (a₀ ⊗ₜ[O] (1 : k))).1.2, uVal * (eBase (b₀ ⊗ₜ[O] (1 : k))).1.2⟩ := by
  rw [coverAnEvenChartEquiv_tmul_one_snd, ha, hb, hu]

/-- Any point whose stalk completion is an integral domain CANNOT be a nodal point. -/
lemma not_isNodalPoint_of_isDomain_completion {k : Type u} [Field k] {X : Scheme.{u}} {x : X}
    (hdom : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x))) :
    ¬ IsNodalPoint k X x := by
  rintro ⟨e⟩
  let eFP := e.trans (mvPowerSeriesQuotXY_ringEquiv_fiberProd k)
  let z₁ : powerSeriesFiberProd k := ⟨(PowerSeries.X, 0), by
    change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) = PowerSeries.constantCoeff 0
    simp⟩
  let z₂ : powerSeriesFiberProd k := ⟨(0, PowerSeries.X), by
    change PowerSeries.constantCoeff (0 : PowerSeries k) = PowerSeries.constantCoeff PowerSeries.X
    simp⟩
  have hz₁ : z₁ ≠ 0 := fun h0 => PowerSeries.X_ne_zero (congrArg (fun q : powerSeriesFiberProd k => q.1.1) h0)
  have hz₂ : z₂ ≠ 0 := fun h0 => PowerSeries.X_ne_zero (congrArg (fun q : powerSeriesFiberProd k => q.1.2) h0)
  have hmul : eFP.symm z₁ * eFP.symm z₂ = 0 := by
    rw [← map_mul, show z₁ * z₂ = 0 from Subtype.ext (Prod.ext (mul_zero _) (zero_mul _)), map_zero]
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact hz₁ (eFP.symm.injective (h1.trans (map_zero _).symm))
  · exact hz₂ (eFP.symm.injective (h2.trans (map_zero _).symm))

lemma not_isNodalPoint_of_isSmoothPoint {k : Type u} [Field k] {X : Scheme.{u}} {x : X}
    (hs : IsSmoothPoint k X x) : ¬ IsNodalPoint k X x := by
  obtain ⟨e⟩ := hs
  exact not_isNodalPoint_of_isDomain_completion (Function.Injective.isDomain e.toRingHom e.injective)

lemma not_isNodalPoint_of_isField_stalk {k : Type u} [Field k] {X : Scheme.{u}} {x : X}
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = ⊥) : ¬ IsNodalPoint k X x := by
  let R := X.presheaf.stalk x
  let 𝔪 := IsLocalRing.maximalIdeal R
  have hbot_prime : (⊥ : Ideal R).IsPrime := hmax ▸ (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  have _ : IsDomain (R ⧸ 𝔪) := Ideal.Quotient.isDomain 𝔪
  let φ : AdicCompletion 𝔪 R →+* (R ⧸ 𝔪) := (AdicCompletion.evalOneₐ 𝔪).toRingHom
  have hφ_inj : Function.Injective φ := fun a b hab => by
    refine AdicCompletion.ext_evalₐ fun n => ?_
    cases n with
    | zero =>
      have htop : 𝔪 ^ 0 = ⊤ := (pow_zero 𝔪).trans Ideal.one_eq_top
      have _ : Subsingleton (R ⧸ 𝔪 ^ 0) := by
        rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
      exact Subsingleton.elim _ _
    | succ m =>
      have h1 : AdicCompletion.evalₐ 𝔪 1 a = AdicCompletion.evalₐ 𝔪 1 b := by
        have hfac_inj : Function.Injective (Ideal.Quotient.factor (show 𝔪 ^ 1 ≤ 𝔪 by simp)) := by
          intro u v huv
          obtain ⟨ru, rfl⟩ := Ideal.Quotient.mk_surjective u
          obtain ⟨rv, rfl⟩ := Ideal.Quotient.mk_surjective v
          rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at huv
          rw [Ideal.Quotient.eq, pow_one]; exact huv
        exact hfac_inj hab
      have hpow_inj : Function.Injective (Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le m))) := by
        intro u v huv
        obtain ⟨ru, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨rv, rfl⟩ := Ideal.Quotient.mk_surjective v
        rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at huv
        rw [Ideal.Quotient.eq]
        change ru - rv ∈ 𝔪 ^ (m + 1)
        rw [show 𝔪 = ⊥ from hmax, Ideal.bot_pow (Nat.succ_ne_zero m), Ideal.mem_bot]
        rwa [pow_one, show 𝔪 = ⊥ from hmax, Ideal.mem_bot] at huv
      exact hpow_inj ((factorPow_evalₐ 𝔪 (Nat.succ_le_succ (Nat.zero_le m)) a).trans
        (h1.trans (factorPow_evalₐ 𝔪 (Nat.succ_le_succ (Nat.zero_le m)) b).symm))
  exact not_isNodalPoint_of_isDomain_completion (Function.Injective.isDomain φ hφ_inj)

lemma quadExt_loc_poly_isReduced {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) {d h : k[X]}
    (hd : d ≠ 0) (hh : h ≠ 0) :
    IsReduced (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)) := by
  have hsub : Submonoid.powers d ≤ nonZeroDivisors k[X] := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hd)
  have _ : IsDomain (Localization.Away d) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away d) hsub
  have h2A : (2 : Localization.Away d) ≠ 0 := fun h0 => h2 (by
    have h1 : algebraMap k[X] (Localization.Away d) (Polynomial.C (2 : k)) =
        algebraMap k[X] (Localization.Away d) (Polynomial.C (0 : k)) := by
      rw [map_zero, map_zero, map_ofNat, map_ofNat]; exact h0
    exact Polynomial.C_injective (IsLocalization.injective (Localization.Away d) hsub h1))
  have hhA : algebraMap k[X] (Localization.Away d) h ≠ 0 := fun h0 =>
    hh (IsLocalization.injective (Localization.Away d) hsub (h0.trans (map_zero _).symm))
  exact quadExt_isReduced_of_domain h2A hhA

end SpecialFibreCoverHelpers

end SimplyBranched.Conductors.DDMM
