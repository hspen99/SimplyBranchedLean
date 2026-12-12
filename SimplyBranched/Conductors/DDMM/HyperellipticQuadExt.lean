/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticModelDef

/-!
# Explicit Quadratic Extension Carrier `QuadExt A h`

Defines the explicit quadratic ring `QuadExt A h` (carrier `A × A` for `A[Y] / (Y² - h)`),
avoiding `Polynomial.algebra` diamonds and `IsScalarTower` synthesis issues, together with:

* `QuadExt A h`: `CommRing`, `Algebra A`, square-root generator `quadExtGen`, conjugation
  involution `quadExtConj`, and `A`-linear equivalence `quadExtLinearEquivProd : QuadExt A h ≃ₗ[A] A × A`.
* `hyperellipticEquivQuadExt`: `HyperellipticAffineRing c f ≃ₐ[K[X]] QuadExt K[X] (C c * f)`.
* `hyperelliptic_span` and `hyperellipticX_mem_nonZeroDivisors`.
* `exists_hyperellipticAwayEquivQuadExt`: localization away from `hyperellipticX c g` as
  `QuadExt (Localization.Away X) (C c * g)`.
-/

@[expose] public section

namespace SimplyBranched.Conductors.DDMM

open Polynomial

universe u

/-! ## Section 1: Explicit Quadratic Extension Ring `QuadExt A h` -/

/-- Explicit carrier for the quadratic extension `A[Y] / (Y² - h)` with multiplication
`(a₁, b₁) * (a₂, b₂) = (a₁ a₂ + h b₁ b₂, a₁ b₂ + b₁ a₂)`. -/
@[ext]
structure QuadExt (A : Type u) (h : A) where
  fst : A
  snd : A

section QuadExtInstances

variable {A : Type u} [CommRing A] {h : A}

instance instZeroQuadExt : Zero (QuadExt A h) := ⟨⟨0, 0⟩⟩
instance instOneQuadExt : One (QuadExt A h) := ⟨⟨1, 0⟩⟩
instance instAddQuadExt : Add (QuadExt A h) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNegQuadExt : Neg (QuadExt A h) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance instSubQuadExt : Sub (QuadExt A h) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instMulQuadExt : Mul (QuadExt A h) :=
  ⟨fun x y => ⟨x.fst * y.fst + h * x.snd * y.snd, x.fst * y.snd + x.snd * y.fst⟩⟩
instance instNatCastQuadExt : NatCast (QuadExt A h) := ⟨fun n => ⟨(n : A), 0⟩⟩
instance instIntCastQuadExt : IntCast (QuadExt A h) := ⟨fun n => ⟨(n : A), 0⟩⟩

@[simp] lemma quadExt_zero_fst : (0 : QuadExt A h).fst = 0 := rfl
@[simp] lemma quadExt_zero_snd : (0 : QuadExt A h).snd = 0 := rfl
@[simp] lemma quadExt_one_fst : (1 : QuadExt A h).fst = 1 := rfl
@[simp] lemma quadExt_one_snd : (1 : QuadExt A h).snd = 0 := rfl
@[simp] lemma quadExt_add_fst (x y : QuadExt A h) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma quadExt_add_snd (x y : QuadExt A h) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma quadExt_neg_fst (x : QuadExt A h) : (-x).fst = -x.fst := rfl
@[simp] lemma quadExt_neg_snd (x : QuadExt A h) : (-x).snd = -x.snd := rfl
@[simp] lemma quadExt_sub_fst (x y : QuadExt A h) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma quadExt_sub_snd (x y : QuadExt A h) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma quadExt_mul_fst (x y : QuadExt A h) :
    (x * y).fst = x.fst * y.fst + h * x.snd * y.snd := rfl
@[simp] lemma quadExt_mul_snd (x y : QuadExt A h) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl
@[simp] lemma quadExt_natCast_fst (n : ℕ) : ((n : QuadExt A h)).fst = (n : A) := rfl
@[simp] lemma quadExt_natCast_snd (n : ℕ) : ((n : QuadExt A h)).snd = 0 := rfl
@[simp] lemma quadExt_intCast_fst (n : ℤ) : ((n : QuadExt A h)).fst = (n : A) := rfl
@[simp] lemma quadExt_intCast_snd (n : ℤ) : ((n : QuadExt A h)).snd = 0 := rfl

instance instCommRingQuadExt : CommRing (QuadExt A h) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := Sub.sub
  mul := (· * ·)
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  natCast := Nat.cast
  intCast := Int.cast
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.cast_negSucc]
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Canonical inclusion `A →+* QuadExt A h`, sending `a ↦ ⟨a, 0⟩`. -/
def quadExtBaseMap (h : A) : A →+* QuadExt A h where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance instAlgebraQuadExt : Algebra A (QuadExt A h) := (quadExtBaseMap h).toAlgebra

@[simp] lemma quadExt_algebraMap_fst (a : A) : (algebraMap A (QuadExt A h) a).fst = a := rfl
@[simp] lemma quadExt_algebraMap_snd (a : A) : (algebraMap A (QuadExt A h) a).snd = 0 := rfl
@[simp] lemma quadExt_smul_fst (a : A) (x : QuadExt A h) : (a • x).fst = a * x.fst := by
  change (⟨a, 0⟩ * x).fst = a * x.fst; simp
@[simp] lemma quadExt_smul_snd (a : A) (x : QuadExt A h) : (a • x).snd = a * x.snd := by
  change (⟨a, 0⟩ * x).snd = a * x.snd; simp

/-- The canonical square-root generator `⟨0, 1⟩` of `QuadExt A h`. -/
def quadExtGen (h : A) : QuadExt A h := ⟨0, 1⟩

lemma quadExtGen_sq (h : A) : quadExtGen h ^ 2 = algebraMap A (QuadExt A h) h := by
  ext <;> simp [quadExtGen, sq]

/-- The `A`-algebra conjugation involution `⟨a, b⟩ ↦ ⟨a, -b⟩` on `QuadExt A h`. -/
def quadExtConj (h : A) : QuadExt A h ≃ₐ[A] QuadExt A h where
  toFun x := ⟨x.fst, -x.snd⟩
  invFun x := ⟨x.fst, -x.snd⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by ext <;> simp; ring
  map_add' x y := by ext <;> simp; ring
  commutes' a := by ext <;> simp

@[simp] lemma quadExtConj_fst (x : QuadExt A h) : (quadExtConj h x).fst = x.fst := rfl
@[simp] lemma quadExtConj_snd (x : QuadExt A h) : (quadExtConj h x).snd = -x.snd := rfl

/-- The canonical `A`-linear equivalence `QuadExt A h ≃ₗ[A] A × A`. -/
def quadExtLinearEquivProd (h : A) : QuadExt A h ≃ₗ[A] A × A where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by ext <;> simp

end QuadExtInstances

/-! ## Section 2: Identification of `HyperellipticAffineRing` and its `X`-Localization -/

/-- Canonical `K[X]`-algebra equivalence
`HyperellipticAffineRing c f ≃ₐ[K[X]] QuadExt K[X] (C c * f)`. -/
noncomputable def hyperellipticEquivQuadExt {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    HyperellipticAffineRing c f ≃ₐ[Polynomial K] QuadExt (Polynomial K) (Polynomial.C c * f) where
  toFun := hyperellipticLift c f (quadExtGen (Polynomial.C c * f)) (quadExtGen_sq _)
  invFun p :=
    algebraMap (Polynomial K) (HyperellipticAffineRing c f) p.fst +
      algebraMap (Polynomial K) (HyperellipticAffineRing c f) p.snd * hyperellipticY c f
  left_inv u := by
    let ψ := hyperellipticLift c f (quadExtGen (Polynomial.C c * f)) (quadExtGen_sq _)
    have hψY : ψ (hyperellipticY c f) = quadExtGen (Polynomial.C c * f) :=
      hyperellipticLift_Y c f _ _
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective u
    let q : Polynomial (Polynomial K) := Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * f)
    have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
    have hq_deg : q.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    have hq_ne_one : q ≠ 1 := by
      intro h1
      have hd := congrArg Polynomial.natDegree h1
      rw [hq_deg, Polynomial.natDegree_one] at hd
      omega
    let R := P %ₘ q
    let Q := P /ₘ q
    have hdiv : R + q * Q = P := Polynomial.modByMonic_add_div P q
    have hR_deg : R.natDegree < 2 := by
      rw [← hq_deg]; exact Polynomial.natDegree_modByMonic_lt P hq_monic hq_ne_one
    have hR_sum : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
      have hs := Polynomial.as_sum_range_C_mul_X_pow' R hR_deg
      simpa [Finset.sum_range_succ, Finset.sum_range_zero] using hs
    have hq_mk : hyperellipticMk c f q = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
    have hP_mk : hyperellipticMk c f P =
        algebraMap (Polynomial K) (HyperellipticAffineRing c f) (R.coeff 0) +
          algebraMap (Polynomial K) (HyperellipticAffineRing c f) (R.coeff 1) *
            hyperellipticY c f := by
      calc hyperellipticMk c f P
          = hyperellipticMk c f (R + q * Q) := by rw [hdiv]
        _ = hyperellipticMk c f R + hyperellipticMk c f q * hyperellipticMk c f Q := by
              rw [map_add, map_mul]
        _ = hyperellipticMk c f R := by rw [hq_mk, zero_mul, add_zero]
        _ = hyperellipticMk c f (Polynomial.C (R.coeff 0) +
              Polynomial.C (R.coeff 1) * Polynomial.X) := by rw [← hR_sum]
        _ = algebraMap (Polynomial K) (HyperellipticAffineRing c f) (R.coeff 0) +
              algebraMap (Polynomial K) (HyperellipticAffineRing c f) (R.coeff 1) *
                hyperellipticY c f := by rw [map_add, map_mul]; rfl
    change algebraMap (Polynomial K) _ (ψ (hyperellipticMk c f P)).fst +
        algebraMap (Polynomial K) _ (ψ (hyperellipticMk c f P)).snd * hyperellipticY c f =
      hyperellipticMk c f P
    rw [hP_mk, map_add, map_mul, ψ.commutes, ψ.commutes, hψY]
    simp [quadExtGen]
  right_inv p := by
    let ψ := hyperellipticLift c f (quadExtGen (Polynomial.C c * f)) (quadExtGen_sq _)
    have hψY : ψ (hyperellipticY c f) = quadExtGen (Polynomial.C c * f) :=
      hyperellipticLift_Y c f _ _
    change ψ (algebraMap (Polynomial K) _ p.fst +
      algebraMap (Polynomial K) _ p.snd * hyperellipticY c f) = p
    rw [map_add, map_mul, ψ.commutes, ψ.commutes, hψY]
    apply QuadExt.ext <;> simp [quadExtGen]
  map_mul' := (hyperellipticLift c f (quadExtGen (Polynomial.C c * f)) (quadExtGen_sq _)).map_mul
  map_add' := (hyperellipticLift c f (quadExtGen (Polynomial.C c * f)) (quadExtGen_sq _)).map_add
  commutes' := (hyperellipticLift c f (quadExtGen (Polynomial.C c * f)) (quadExtGen_sq _)).commutes

lemma hyperelliptic_span {K : Type u} [Field K] (c : K) (f : Polynomial K)
    (r : HyperellipticAffineRing c f) :
    ∃ p q : Polynomial K,
      r = algebraMap (Polynomial K) (HyperellipticAffineRing c f) p +
        algebraMap (Polynomial K) (HyperellipticAffineRing c f) q * hyperellipticY c f := by
  let e := hyperellipticEquivQuadExt c f
  refine ⟨(e r).fst, (e r).snd, ?_⟩
  exact (e.symm_apply_apply r).symm

lemma hyperellipticX_mem_nonZeroDivisors {K : Type u} [Field K] (c : K) (f : Polynomial K) :
    hyperellipticX c f ∈ nonZeroDivisors (HyperellipticAffineRing c f) := by
  rw [mem_nonZeroDivisors_iff]
  have hright : ∀ r : HyperellipticAffineRing c f, r * hyperellipticX c f = 0 → r = 0 := by
    intro r hr
    let e := hyperellipticEquivQuadExt c f
    apply e.injective
    have h0 : e (r * hyperellipticX c f) = 0 := by rw [hr, map_zero]
    rw [map_mul] at h0
    have heX : e (hyperellipticX c f) = algebraMap (Polynomial K) _ Polynomial.X := e.commutes _
    rw [heX] at h0
    have h1 : (e r).fst * Polynomial.X = 0 := by
      have := congrArg QuadExt.fst h0; simpa using this
    have h2 : (e r).snd * Polynomial.X = 0 := by
      have := congrArg QuadExt.snd h0; simpa using this
    rw [map_zero]
    apply QuadExt.ext
    · exact (mul_eq_zero.mp h1).resolve_right Polynomial.X_ne_zero
    · exact (mul_eq_zero.mp h2).resolve_right Polynomial.X_ne_zero
  exact ⟨fun r hr => hright r (by rw [mul_comm]; exact hr), hright⟩

/-- Existence of a ring equivalence identifying `(HyperellipticAffineRing c g)[X⁻¹]` with
`QuadExt (Localization.Away X) (C c * g)`, sending `p ↦ ⟨p, 0⟩` and `Y ↦ ⟨0, 1⟩`. -/
lemma exists_hyperellipticAwayEquivQuadExt {K : Type u} [Field K] (c : K) (g : Polynomial K) :
    let R := HyperellipticAffineRing c g
    let L_u := Localization.Away (Polynomial.X : Polynomial K)
    let h_u : L_u := algebraMap (Polynomial K) L_u (Polynomial.C c * g)
    ∃ e : Localization.Away (hyperellipticX c g) ≃+* QuadExt L_u h_u,
      (∀ p : Polynomial K,
        e (algebraMap R (Localization.Away (hyperellipticX c g))
            (algebraMap (Polynomial K) R p)) =
          ⟨algebraMap (Polynomial K) L_u p, 0⟩) ∧
      e (algebraMap R (Localization.Away (hyperellipticX c g)) (hyperellipticY c g)) =
        ⟨0, 1⟩ := by
  intro R L_u h_u
  let j_K : Polynomial K →+* QuadExt L_u h_u :=
    (quadExtBaseMap h_u).comp (algebraMap (Polynomial K) L_u)
  let _ : Algebra (Polynomial K) (QuadExt L_u h_u) := j_K.toAlgebra
  have hgen_sq : (quadExtGen h_u) ^ 2 =
      algebraMap (Polynomial K) (QuadExt L_u h_u) (Polynomial.C c * g) :=
    quadExtGen_sq h_u
  let α : R →+* QuadExt L_u h_u := (hyperellipticLift c g (quadExtGen h_u) hgen_sq).toRingHom
  have hα_base : ∀ p : Polynomial K,
      α (algebraMap (Polynomial K) R p) = ⟨algebraMap (Polynomial K) L_u p, 0⟩ := fun p =>
    (hyperellipticLift c g (quadExtGen h_u) hgen_sq).commutes p
  have hα_Y : α (hyperellipticY c g) = ⟨0, 1⟩ := hyperellipticLift_Y c g _ _
  have hα_unit : IsUnit (α (hyperellipticX c g)) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨⟨IsLocalization.Away.invSelf (Polynomial.X : Polynomial K), 0⟩, ?_⟩
    change α (algebraMap (Polynomial K) R Polynomial.X) * _ = 1
    rw [hα_base Polynomial.X]
    apply QuadExt.ext
    · simp [IsLocalization.Away.mul_invSelf]
    · simp
  let toFunHom : Localization.Away (hyperellipticX c g) →+* QuadExt L_u h_u :=
    IsLocalization.Away.lift (hyperellipticX c g) hα_unit
  let base_hom : Polynomial K →+* Localization.Away (hyperellipticX c g) :=
    (algebraMap R (Localization.Away (hyperellipticX c g))).comp (algebraMap (Polynomial K) R)
  have hbase_unit : IsUnit (base_hom Polynomial.X) :=
    IsLocalization.Away.algebraMap_isUnit (hyperellipticX c g)
  let ι_L : L_u →+* Localization.Away (hyperellipticX c g) :=
    IsLocalization.Away.lift (Polynomial.X : Polynomial K) hbase_unit
  let Y_loc : Localization.Away (hyperellipticX c g) :=
    algebraMap R (Localization.Away (hyperellipticX c g)) (hyperellipticY c g)
  have hY_sq : Y_loc ^ 2 = ι_L h_u := by
    dsimp only [Y_loc, h_u, ι_L]
    rw [← map_pow, hyperellipticY_sq]
    exact (IsLocalization.Away.lift_eq (Polynomial.X : Polynomial K) hbase_unit
      (Polynomial.C c * g)).symm
  let invFunHom : QuadExt L_u h_u →+* Localization.Away (hyperellipticX c g) :=
    { toFun := fun x => ι_L x.fst + ι_L x.snd * Y_loc
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [quadExt_mul_fst, quadExt_mul_snd, map_add, map_mul]
        rw [← hY_sq]
        ring
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [quadExt_add_fst, quadExt_add_snd, map_add]; ring }
  have hleft_comp : invFunHom.comp toFunHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (hyperellipticX c g))
    apply RingHom.ext
    intro r
    obtain ⟨p, q, rfl⟩ := hyperelliptic_span c g r
    simp only [RingHom.comp_apply, RingHom.id_apply, map_add, map_mul]
    have h1 : ∀ a : Polynomial K,
        invFunHom (toFunHom (algebraMap R _ (algebraMap (Polynomial K) R a))) =
          algebraMap R _ (algebraMap (Polynomial K) R a) := fun a => by
      dsimp only [toFunHom]
      rw [IsLocalization.Away.lift_eq, hα_base]
      change ι_L (algebraMap (Polynomial K) L_u a) + ι_L 0 * Y_loc = _
      dsimp only [ι_L]
      rw [map_zero, zero_mul, add_zero, IsLocalization.Away.lift_eq]
      rfl
    have h2 : invFunHom (toFunHom (algebraMap R _ (hyperellipticY c g))) =
        algebraMap R _ (hyperellipticY c g) := by
      dsimp only [toFunHom]
      rw [IsLocalization.Away.lift_eq, hα_Y]
      change ι_L 0 + ι_L 1 * Y_loc = Y_loc
      rw [map_zero, map_one, zero_add, one_mul]
    rw [h1 p, h1 q, h2]
  have hto_ιL : toFunHom.comp ι_L = quadExtBaseMap h_u := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply]
    dsimp only [ι_L]
    rw [IsLocalization.Away.lift_eq]
    change toFunHom (algebraMap R _ (algebraMap (Polynomial K) R a)) =
      ⟨algebraMap (Polynomial K) L_u a, 0⟩
    dsimp only [toFunHom]
    rw [IsLocalization.Away.lift_eq, hα_base]
  have hright_comp : toFunHom.comp invFunHom = RingHom.id (QuadExt L_u h_u) := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change toFunHom (ι_L x.fst + ι_L x.snd * Y_loc) = x
    rw [map_add, map_mul]
    have hf1 : toFunHom (ι_L x.fst) = ⟨x.fst, 0⟩ :=
      congrArg (fun f : L_u →+* QuadExt L_u h_u => f x.fst) hto_ιL
    have hf2 : toFunHom (ι_L x.snd) = ⟨x.snd, 0⟩ :=
      congrArg (fun f : L_u →+* QuadExt L_u h_u => f x.snd) hto_ιL
    have hfY : toFunHom Y_loc = ⟨0, 1⟩ := by
      dsimp only [Y_loc, toFunHom]
      rw [IsLocalization.Away.lift_eq, hα_Y]
    rw [hf1, hf2, hfY]
    apply QuadExt.ext <;> simp
  let e : Localization.Away (hyperellipticX c g) ≃+* QuadExt L_u h_u :=
    { toFun := toFunHom
      invFun := invFunHom
      left_inv := fun z => congrArg (fun f : Localization.Away (hyperellipticX c g) →+* _ => f z)
        hleft_comp
      right_inv := fun x => congrArg (fun f : QuadExt L_u h_u →+* QuadExt L_u h_u => f x)
        hright_comp
      map_mul' := toFunHom.map_mul
      map_add' := toFunHom.map_add }
  refine ⟨e, fun p => ?_, ?_⟩
  · change toFunHom (algebraMap R _ (algebraMap (Polynomial K) R p)) = _
    dsimp only [toFunHom]
    rw [IsLocalization.Away.lift_eq, hα_base]
  · change toFunHom (algebraMap R _ (hyperellipticY c g)) = _
    dsimp only [toFunHom]
    rw [IsLocalization.Away.lift_eq, hα_Y]

end SimplyBranched.Conductors.DDMM
