/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreBaseCharts

/-! # Annulus Special-Fibre Base Change, Factorizations, and Scaling Matching
Establishes `evalLocAt` and `chartBaseAnEquiv : ringAn t ⊗[𝒪_L] k̄ ≃ₐ[k̄] AlgFiberProd (evalLocAt α) (evalLocAt 0)`. -/

@[expose] public noncomputable section
namespace SimplyBranched.Conductors.DDMM
open Classical SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial TensorProduct IntermediateField
universe u
section AbstractAnHelpers

private lemma ringHom_map_pow {R S : Type u} [Semiring R] [Semiring S] (φ : R →+* S) (x : R)
    (n : ℕ) : φ (x ^ n) = φ x ^ n := map_pow φ x n

private lemma polyTranslationEquiv_X {F : Type u} [Field F] (γ : F) :
    polyTranslationEquiv γ Polynomial.X = Polynomial.X + Polynomial.C γ := Polynomial.aeval_X _

private lemma polyTranslationEquiv_C {F : Type u} [Field F] (γ c : F) :
    polyTranslationEquiv γ (Polynomial.C c) = Polynomial.C c := Polynomial.aeval_C _ c

private lemma aeval_one_sub_C_mul_X {k T : Type u} [CommRing k] [CommRing T] [Algebra k T]
    (v : T) (c : k) :
    Polynomial.aeval v (1 - Polynomial.C c * Polynomial.X) = 1 - algebraMap k T c * v := by
  rw [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]

private lemma subalg_hom_triple_prod {O F B : Type u} [CommRing O] [CommRing F] [CommRing B]
    [Algebra O F] {A : Subalgebra O F} (φ : A →+* B) (u v : A) (fC : O → B) (uB vB : B)
    (hC : ∀ c : O, φ (algebraMap O A c) = fC c) (hu : φ u = uB) (hv : φ v = vB)
    {ι₁ ι₂ ι₃ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
    (c₁ : ι₁ → O) (c₂ : ι₂ → O) (c₃ : ι₃ → O) :
    φ ((∏ i ∈ s₁, (1 - algebraMap O A (c₁ i) * v)) *
       (∏ i ∈ s₂, (u - algebraMap O A (c₂ i))) *
       (∏ i ∈ s₃, (1 + algebraMap O A (c₃ i) * u))) =
      (∏ i ∈ s₁, (1 - fC (c₁ i) * vB)) *
      (∏ i ∈ s₂, (uB - fC (c₂ i))) *
      (∏ i ∈ s₃, (1 + fC (c₃ i) * uB)) := by
  rw [φ.map_mul, φ.map_mul, map_prod, map_prod, map_prod]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact Finset.prod_congr rfl fun i _ => by rw [φ.map_sub, φ.map_one, φ.map_mul, hC, hv]
  · exact Finset.prod_congr rfl fun i _ => by rw [φ.map_sub, hu, hC]
  · exact Finset.prod_congr rfl fun i _ => by rw [φ.map_add, φ.map_one, φ.map_mul, hC, hu]

lemma polyTranslationEquiv_eval_neg {F : Type u} [Field F] (α : F) (q : F[X]) :
    (polyTranslationEquiv (-α) q).eval α = q.coeff 0 := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Polynomial.eval_add, Polynomial.coeff_add, ha, hb]
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyTranslationEquiv_C,
      polyTranslationEquiv_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, add_neg_cancel,
      Polynomial.coeff_C_mul_X_pow]
    cases m <;> simp

lemma aeval_mul_eq_zero_of_uv {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    {α : k} {uT vT : T} (huv : uT * vT = 0) {p q : k[X]}
    (hp : p.eval α = 0) (hq : q.eval 0 = 0) :
    Polynomial.aeval (uT + algebraMap k T α) p * Polynomial.aeval vT q = 0 := by
  obtain ⟨p', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hp
  obtain ⟨q', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq
  rw [map_mul, map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_X, Polynomial.aeval_C, map_zero, sub_zero, add_sub_cancel_right]
  calc (uT * Polynomial.aeval (uT + algebraMap k T α) p') * (vT * Polynomial.aeval vT q')
      = (uT * vT) * (Polynomial.aeval (uT + algebraMap k T α) p' * Polynomial.aeval vT q') := by ring
    _ = 0 := by rw [huv, zero_mul]

private lemma aeval_uv_kill_combine {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    {α c : k} {uT vT : T} (huv : uT * vT = 0) {pU pv pV : k[X]}
    (hpU : pU.eval α = c) (hpv : pv.eval 0 = 1) (hpV : pV = Polynomial.C c * pv) :
    Polynomial.aeval (uT + algebraMap k T α) pU + Polynomial.aeval vT pV -
      algebraMap k T (pU.eval α) = Polynomial.aeval vT pv * Polynomial.aeval (uT + algebraMap k T α) pU := by
  rw [hpU, hpV]
  have hkill := aeval_mul_eq_zero_of_uv (α := α) huv (p := pU - Polynomial.C c) (q := pv - 1)
    (by rw [Polynomial.eval_sub, Polynomial.eval_C, hpU, sub_self])
    (by rw [Polynomial.eval_sub, Polynomial.eval_one, hpv, sub_self])
  rw [map_mul, Polynomial.aeval_C]
  simp only [map_sub, Polynomial.aeval_C, map_one] at hkill
  linear_combination -hkill

/-- Abstract `k`-algebra hom `R ⊗[O] k →ₐ[k] B` induced by a ring hom `f : R →+* B` compatible
with `O →+* k →+* B`, keeping all rings opaque to avoid concrete `TensorProduct` timeouts. -/
def tensorLeftLift {O k R B : Type u} [CommRing O] [CommRing k] [CommRing R] [CommRing B]
    [Algebra O k] [Algebra O R] [Algebra k B]
    (f : R →+* B) (hcomm : ∀ r : O, f (algebraMap O R r) = algebraMap k B (algebraMap O k r)) :
    let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    (R ⊗[O] k) →ₐ[k] B :=
  let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  let algOB : Algebra O B := ((algebraMap k B).comp (algebraMap O k)).toAlgebra
  let _ : Algebra O B := algOB
  let fAlg : R →ₐ[O] B := { toRingHom := f, commutes' := hcomm }
  let gAlg : k →ₐ[O] B := { toRingHom := algebraMap k B, commutes' := fun _ => rfl }
  let liftO : (R ⊗[O] k) →ₐ[O] B :=
    Algebra.TensorProduct.lift fAlg gAlg (fun _ _ => Commute.all _ _)
  { toRingHom := liftO.toRingHom
    commutes' := fun c => by
      change liftO (1 ⊗ₜ[O] c) = algebraMap k B c
      dsimp only [liftO]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl }

private lemma tensorLeftLift_tmul_one {O k R B : Type u} [CommRing O] [CommRing k] [CommRing R]
    [CommRing B] [Algebra O k] [Algebra O R] [Algebra k B]
    (f : R →+* B) (hcomm : ∀ r : O, f (algebraMap O R r) = algebraMap k B (algebraMap O k r))
    (x : R) :
    tensorLeftLift f hcomm (x ⊗ₜ[O] (1 : k)) = f x := by
  let _ : Algebra O B := ((algebraMap k B).comp (algebraMap O k)).toAlgebra
  let fAlg : R →ₐ[O] B := { toRingHom := f, commutes' := hcomm }
  let gAlg : k →ₐ[O] B := { toRingHom := algebraMap k B, commutes' := fun _ => rfl }
  have h : tensorLeftLift f hcomm (x ⊗ₜ[O] (1 : k)) =
      Algebra.TensorProduct.lift fAlg gAlg (fun _ _ => Commute.all _ _) (x ⊗ₜ[O] (1 : k)) := rfl
  rw [h, Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

lemma tensor_algebraMap_tmul_one {O k R : Type u} [CommRing O] [CommRing k] [CommRing R]
    [Algebra O k] [Algebra O R] (r : O) :
    let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    (algebraMap O R r) ⊗ₜ[O] (1 : k) = algebraMap k (R ⊗[O] k) (algebraMap O k r) := by
  intro _
  rw [show algebraMap O R r = r • (1 : R) by rw [Algebra.smul_def, mul_one],
    TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

lemma tensor_adjoin3_induction {O k F : Type u} [CommRing O] [CommRing k] [CommRing F]
    [Algebra O k] [Algebra O F] (u v w wInv : F)
    (hw : w ∈ Algebra.adjoin O ({u, v, wInv} : Set F)) (hw_inv : w * wInv = 1) :
    let _ : Algebra k (Algebra.adjoin O ({u, v, wInv} : Set F) ⊗[O] k) :=
      Algebra.TensorProduct.rightAlgebra
    let A := Algebra.adjoin O ({u, v, wInv} : Set F)
    let T := A ⊗[O] k
    let uT : T := (⟨u, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : A) ⊗ₜ[O] (1 : k)
    let vT : T := (⟨v, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ : A) ⊗ₜ[O] (1 : k)
    let wT : T := (⟨w, hw⟩ : A) ⊗ₜ[O] (1 : k)
    ∀ (P : T → Prop), (∀ x y, P x → P y → P (x + y)) → (∀ x y, P x → P y → P (x * y)) →
      (∀ c : k, P (algebraMap k T c)) → P uT → P vT → (∀ wi : T, wT * wi = 1 → P wi) →
      ∀ x : T, P x := by
  intro _ A T uT vT wT P hadd hmul halg hu hv hwInv x
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    have htm : a ⊗ₜ[O] c = (a ⊗ₜ[O] (1 : k)) * algebraMap k T c := by
      change a ⊗ₜ[O] c = (a ⊗ₜ[O] (1 : k)) * ((1 : A) ⊗ₜ[O] c)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [htm]; refine hmul _ _ ?_ (halg c)
    have hsub : ∀ y : F, ∀ hy : y ∈ A, P ((⟨y, hy⟩ : A) ⊗ₜ[O] (1 : k)) := fun y hy => by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · rintro g (rfl | rfl | rfl)
        · exact hu
        · exact hv
        · exact hwInv _ (by
            have h1 : ∀ hg : g ∈ A, (⟨w, hw⟩ : A) * ⟨g, hg⟩ = 1 :=
              fun _ => Subtype.ext hw_inv
            dsimp only [wT]
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, h1]; rfl)
      · intro r
        change P ((algebraMap O A r) ⊗ₜ[O] (1 : k))
        rw [tensor_algebraMap_tmul_one]; exact halg (algebraMap O k r)
      · intro y₁ y₂ hy₁ hy₂ h1 h2
        have ha : (⟨y₁ + y₂, add_mem hy₁ hy₂⟩ : A) ⊗ₜ[O] (1 : k) =
            (⟨y₁, hy₁⟩ : A) ⊗ₜ[O] (1 : k) + (⟨y₂, hy₂⟩ : A) ⊗ₜ[O] (1 : k) :=
          TensorProduct.add_tmul (⟨y₁, hy₁⟩ : A) ⟨y₂, hy₂⟩ (1 : k)
        rw [ha]; exact hadd _ _ h1 h2
      · intro y₁ y₂ hy₁ hy₂ h1 h2
        have hm : (⟨y₁ * y₂, mul_mem hy₁ hy₂⟩ : A) ⊗ₜ[O] (1 : k) =
            ((⟨y₁, hy₁⟩ : A) ⊗ₜ[O] (1 : k)) * ((⟨y₂, hy₂⟩ : A) ⊗ₜ[O] (1 : k)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
        rw [hm]; exact hmul _ _ h1 h2
    exact hsub a.1 a.2
  | add y₁ y₂ h₁ h₂ => exact hadd _ _ h₁ h₂

lemma locAway_lift_eq_of_pre {R₀ R AU AV E : Type u} [CommRing R₀] [CommRing R] [CommRing AU]
    [CommRing AV] [Field E] [Algebra R₀ R] (d : R₀) [IsLocalization.Away d R]
    (mU : R₀ →+* AU) (mV : R₀ →+* AV) (hU : IsUnit (mU d)) (hV : IsUnit (mV d))
    (evU : AU →+* E) (evV : AV →+* E) (hpre : ∀ y : R₀, evU (mU y) = evV (mV y))
    (hd_ne : evU (mU d) ≠ 0) (a : R) :
    evU (IsLocalization.Away.lift d hU a) = evV (IsLocalization.Away.lift d hV a) := by
  let fU : R →+* AU := IsLocalization.Away.lift d hU
  let fV : R →+* AV := IsLocalization.Away.lift d hV
  obtain ⟨x, yd, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) a
  obtain ⟨n, hn⟩ := yd.2; have hn' : (yd : R₀) = d ^ n := hn.symm
  have hmkU : evU (fU (IsLocalization.mk' R x yd)) * evU (fU (algebraMap R₀ R (yd : R₀))) =
      evU (fU (algebraMap R₀ R x)) := by
    rw [← evU.map_mul, ← fU.map_mul]; exact congrArg (fun z => evU (fU z)) (IsLocalization.mk'_spec R x yd)
  have hmkV : evV (fV (IsLocalization.mk' R x yd)) * evV (fV (algebraMap R₀ R (yd : R₀))) =
      evV (fV (algebraMap R₀ R x)) := by
    rw [← evV.map_mul, ← fV.map_mul]; exact congrArg (fun z => evV (fV z)) (IsLocalization.mk'_spec R x yd)
  have hU_x : fU (algebraMap R₀ R x) = mU x := IsLocalization.Away.lift_eq d hU x
  have hU_d : fU (algebraMap R₀ R (yd : R₀)) = mU (yd : R₀) := IsLocalization.Away.lift_eq d hU (yd : R₀)
  have hV_x : fV (algebraMap R₀ R x) = mV x := IsLocalization.Away.lift_eq d hV x
  have hV_d : fV (algebraMap R₀ R (yd : R₀)) = mV (yd : R₀) := IsLocalization.Away.lift_eq d hV (yd : R₀)
  rw [hU_x, hU_d] at hmkU; rw [hV_x, hV_d] at hmkV
  have hu_ne : evU (mU (yd : R₀)) ≠ 0 := by
    rw [hn', ringHom_map_pow mU, ringHom_map_pow evU]; exact pow_ne_zero n hd_ne
  apply mul_right_cancel₀ hu_ne
  change evU (fU (IsLocalization.mk' R x yd)) * evU (mU (yd : R₀)) =
    evV (fV (IsLocalization.mk' R x yd)) * evU (mU (yd : R₀))
  rw [hmkU, hpre x, ← hmkV, hpre (yd : R₀)]

/-- Abstract `k`-algebra hom `R ⊗[O] k →ₐ[k] AlgFiberProd evU evV` obtained by lifting compatible
ring homs from `R₀` to its localization `R = R₀[1/d]` and base-changing to `k`. -/
def locAwayFiberProdLift {O k R₀ R AU AV : Type u} [CommRing O] [Field k] [CommRing R₀] [CommRing R]
    [CommRing AU] [CommRing AV] [Algebra O k] [Algebra O R₀] [Algebra O R] [Algebra R₀ R]
    [Algebra k AU] [Algebra k AV]
    (htower : ∀ r : O, algebraMap R₀ R (algebraMap O R₀ r) = algebraMap O R r)
    (d : R₀) [IsLocalization.Away d R] (evU : AU →ₐ[k] k) (evV : AV →ₐ[k] k)
    (mU : R₀ →+* AU) (mV : R₀ →+* AV) (hU : IsUnit (mU d)) (hV : IsUnit (mV d))
    (hpre : ∀ y : R₀, evU (mU y) = evV (mV y)) (hd_ne : evU (mU d) ≠ 0)
    (hmU_comm : ∀ r : O, mU (algebraMap O R₀ r) = algebraMap k AU (algebraMap O k r))
    (hmV_comm : ∀ r : O, mV (algebraMap O R₀ r) = algebraMap k AV (algebraMap O k r)) :
    let _ : Algebra k (R ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    (R ⊗[O] k) →ₐ[k] AlgFiberProd evU evV :=
  let fU : R →+* AU := IsLocalization.Away.lift d hU
  let fV : R →+* AV := IsLocalization.Away.lift d hV
  have heq : ∀ a : R, evU (fU a) = evV (fV a) :=
    locAway_lift_eq_of_pre d mU mV hU hV evU.toRingHom evV.toRingHom hpre hd_ne
  let fR : R →+* AlgFiberProd evU evV :=
    { toFun := fun a => ⟨(fU a, fV a), heq a⟩
      map_one' := Subtype.ext (Prod.ext fU.map_one fV.map_one)
      map_mul' := fun x y => Subtype.ext (Prod.ext (fU.map_mul x y) (fV.map_mul x y))
      map_zero' := Subtype.ext (Prod.ext fU.map_zero fV.map_zero)
      map_add' := fun x y => Subtype.ext (Prod.ext (fU.map_add x y) (fV.map_add x y)) }
  tensorLeftLift (O := O) (k := k) (R := R) (B := AlgFiberProd evU evV) fR (fun r =>
    Subtype.ext (Prod.ext
      (by change IsLocalization.Away.lift d hU (algebraMap O R r) = _; rw [← htower r, IsLocalization.Away.lift_eq d hU, hmU_comm r]; rfl)
      (by change IsLocalization.Away.lift d hV (algebraMap O R r) = _; rw [← htower r, IsLocalization.Away.lift_eq d hV, hmV_comm r]; rfl)))

private lemma locAwayFiberProdLift_tmul_one_eq {O k R₀ R AU AV : Type u} [CommRing O] [Field k]
    [CommRing R₀] [CommRing R] [CommRing AU] [CommRing AV] [Algebra O k] [Algebra O R₀]
    [Algebra O R] [Algebra R₀ R] [Algebra k AU] [Algebra k AV]
    {htower : ∀ r : O, algebraMap R₀ R (algebraMap O R₀ r) = algebraMap O R r}
    {d : R₀} [IsLocalization.Away d R] {evU : AU →ₐ[k] k} {evV : AV →ₐ[k] k}
    {mU : R₀ →+* AU} {mV : R₀ →+* AV} {hU : IsUnit (mU d)} {hV : IsUnit (mV d)}
    {hpre : ∀ y : R₀, evU (mU y) = evV (mV y)} {hd_ne : evU (mU d) ≠ 0}
    {hmU_comm : ∀ r : O, mU (algebraMap O R₀ r) = algebraMap k AU (algebraMap O k r)}
    {hmV_comm : ∀ r : O, mV (algebraMap O R₀ r) = algebraMap k AV (algebraMap O k r)}
    (x : R₀) (y : R) (hxy : algebraMap R₀ R x = y) :
    (locAwayFiberProdLift htower d evU evV mU mV hU hV hpre hd_ne hmU_comm hmV_comm
      (y ⊗ₜ[O] (1 : k))).1 = (mU x, mV x) := by
  subst hxy; dsimp only [locAwayFiberProdLift]; rw [tensorLeftLift_tmul_one]
  exact Prod.ext (IsLocalization.Away.lift_eq d hU x) (IsLocalization.Away.lift_eq d hV x)

lemma algFiberProd_poly_isLoc_gen {k : Type u} [Field k] (α : k) {dU dV : k[X]}
    (hU : dU.eval α ≠ 0) (hV : dV.eval 0 ≠ 0) (heq : dU.eval α = dV.eval 0)
    (evU : let _ : Algebra k (Localization.Away dU) :=
        ((algebraMap k[X] (Localization.Away dU)).comp Polynomial.C).toAlgebra
      Localization.Away dU →ₐ[k] k)
    (evV : let _ : Algebra k (Localization.Away dV) :=
        ((algebraMap k[X] (Localization.Away dV)).comp Polynomial.C).toAlgebra
      Localization.Away dV →ₐ[k] k)
    (hevU_map : ∀ p : k[X], evU (algebraMap k[X] (Localization.Away dU) p) = p.eval α)
    (hevV_map : ∀ p : k[X], evV (algebraMap k[X] (Localization.Away dV) p) = p.eval 0) :
    let AU := Localization.Away dU; let AV := Localization.Away dV
    let _ : Algebra k AU := ((algebraMap k[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra k AV := ((algebraMap k[X] AV).comp Polynomial.C).toAlgebra
    let FP_poly := AlgFiberProd (Polynomial.aeval (R := k) α) (Polynomial.aeval (R := k) (0 : k))
    let FP := AlgFiberProd evU evV
    let toFP : FP_poly →+* FP :=
      { toFun := fun p => ⟨(algebraMap k[X] AU p.1.1, algebraMap k[X] AV p.1.2), by
          rw [mem_algFiberProd, hevU_map, hevV_map]; exact p.2⟩
        map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
        map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
        map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
        map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)) }
    let _ : Algebra FP_poly FP := toFP.toAlgebra
    IsLocalization.Away (⟨(dU, dV), heq⟩ : FP_poly) FP := by
  intro AU AV _ _ FP_poly FP toFP _
  have hdU_ne : dU ≠ 0 := fun h0 => hU (by rw [h0]; simp)
  have hdV_ne : dV ≠ 0 := fun h0 => hV (by rw [h0]; simp)
  have hmk_pow : ∀ (d : k[X]) (z : Localization.Away d) (p : k[X]) (y : Submonoid.powers d)
      (n₁ n : ℕ) (hy : (y : k[X]) = d ^ n₁) (hle : n₁ ≤ n)
      (hz : IsLocalization.mk' (Localization.Away d) p y = z),
      z * algebraMap k[X] (Localization.Away d) d ^ n =
        algebraMap k[X] (Localization.Away d) (p * d ^ (n - n₁)) :=
    fun d z p y n₁ n hy hle hz => by
      rw [← hz, show n = n₁ + (n - n₁) by omega, pow_add, ← mul_assoc, ← map_pow, ← hy,
        IsLocalization.mk'_spec (Localization.Away d) p y, ← map_pow, ← map_mul,
        Nat.add_sub_cancel_left]
  refine IsLocalization.Away.mk (S := FP) (⟨(dU, dV), heq⟩ : FP_poly) ?_ ?_ ?_
  · refine isUnit_iff_exists_inv.mpr ?_
    obtain ⟨uU, huU⟩ := IsLocalization.Away.algebraMap_isUnit (S := AU) dU
    obtain ⟨uV, huV⟩ := IsLocalization.Away.algebraMap_isUnit (S := AV) dV
    have hev_inv : evU (uU⁻¹ : AUˣ).1 = evV (uV⁻¹ : AVˣ).1 := by
      have h1 : dU.eval α * evU (uU⁻¹ : AUˣ).1 = 1 := by
        rw [← hevU_map dU, ← map_mul, ← huU, Units.mul_inv, map_one]
      have h2 : dU.eval α * evV (uV⁻¹ : AVˣ).1 = 1 := by
        rw [heq, ← hevV_map dV, ← map_mul, ← huV, Units.mul_inv, map_one]
      exact mul_left_cancel₀ hU (h1.trans h2.symm)
    refine ⟨⟨((uU⁻¹ : AUˣ).1, (uV⁻¹ : AVˣ).1), hev_inv⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change algebraMap k[X] AU dU * (uU⁻¹ : AUˣ).1 = 1; rw [← huU, Units.mul_inv]
    · change algebraMap k[X] AV dV * (uV⁻¹ : AVˣ).1 = 1; rw [← huV, Units.mul_inv]
  · intro z
    obtain ⟨p₁, y₁, hz₁⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers dU) z.1.1; obtain ⟨n₁, hn₁⟩ := y₁.2
    obtain ⟨p₂, y₂, hz₂⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers dV) z.1.2; obtain ⟨n₂, hn₂⟩ := y₂.2
    let n := max n₁ n₂
    have hq₁_spec := hmk_pow dU z.1.1 p₁ y₁ n₁ n hn₁.symm (le_max_left n₁ n₂) hz₁
    have hq₂_spec := hmk_pow dV z.1.2 p₂ y₂ n₂ n hn₂.symm (le_max_right n₁ n₂) hz₂
    have hev_q : (p₁ * dU ^ (n - n₁)).eval α = (p₂ * dV ^ (n - n₂)).eval 0 := by
      have h1 := congrArg evU hq₁_spec; have h2 := congrArg evV hq₂_spec
      rw [map_mul, map_pow, hevU_map, hevU_map] at h1; rw [map_mul, map_pow, hevV_map, hevV_map] at h2
      rw [← h1, ← h2, z.2, heq]
    exact ⟨n, ⟨(p₁ * dU ^ (n - n₁), p₂ * dV ^ (n - n₂)), hev_q⟩, Subtype.ext (Prod.ext hq₁_spec hq₂_spec)⟩
  · intro a b hab
    have hsubU : Submonoid.powers dU ≤ nonZeroDivisors k[X] := by rintro _ ⟨m, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hdU_ne)
    have hsubV : Submonoid.powers dV ≤ nonZeroDivisors k[X] := by rintro _ ⟨m, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hdV_ne)
    have heq1 := IsLocalization.injective AU hsubU (congrArg (fun q : FP => q.1.1) hab)
    have heq2 := IsLocalization.injective AV hsubV (congrArg (fun q : FP => q.1.2) hab)
    exact ⟨0, by rw [pow_zero, one_mul, one_mul]; exact Subtype.ext (Prod.ext heq1 heq2)⟩

/-- Abstract `k`-algebra isomorphism `T ≃ₐ[k] AlgFiberProd evU evV` for a nodal-chart ring `T`
generated by `uT, vT, wT⁻¹` with `uT * vT = 0`, keeping `k` and `T` opaque so elaboration stays fast. -/
def fiberProdChartEquiv {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    (α : k) {dU dV : k[X]} (hU : dU.eval α ≠ 0) (hV : dV.eval 0 ≠ 0) (heq : dU.eval α = dV.eval 0)
    (evU : let _ : Algebra k (Localization.Away dU) :=
        ((algebraMap k[X] (Localization.Away dU)).comp Polynomial.C).toAlgebra
      Localization.Away dU →ₐ[k] k)
    (evV : let _ : Algebra k (Localization.Away dV) :=
        ((algebraMap k[X] (Localization.Away dV)).comp Polynomial.C).toAlgebra
      Localization.Away dV →ₐ[k] k)
    (hevU_map : ∀ p : k[X], evU (algebraMap k[X] (Localization.Away dU) p) = p.eval α)
    (hevV_map : ∀ p : k[X], evV (algebraMap k[X] (Localization.Away dV) p) = p.eval 0)
    (fwd : let _ : Algebra k (Localization.Away dU) :=
        ((algebraMap k[X] (Localization.Away dU)).comp Polynomial.C).toAlgebra
      let _ : Algebra k (Localization.Away dV) :=
        ((algebraMap k[X] (Localization.Away dV)).comp Polynomial.C).toAlgebra
      T →ₐ[k] AlgFiberProd evU evV)
    (uT vT wT : T) (huTvT : uT * vT = 0) (hwT_unit : IsUnit wT)
    (hfw_u : (fwd uT).1 = (algebraMap k[X] (Localization.Away dU) (Polynomial.X - Polynomial.C α), 0))
    (hfw_v : (fwd vT).1 = (0, algebraMap k[X] (Localization.Away dV) Polynomial.X))
    (hfw_w : (fwd wT).1 = (algebraMap k[X] (Localization.Away dU) dU, algebraMap k[X] (Localization.Away dV) dV))
    (hwT_eq : Polynomial.aeval (uT + algebraMap k T α) dU + Polynomial.aeval vT dV -
        algebraMap k T (dU.eval α) = wT)
    (hgen : ∀ (P : T → Prop), (∀ x y, P x → P y → P (x + y)) → (∀ x y, P x → P y → P (x * y)) →
      (∀ c : k, P (algebraMap k T c)) → P uT → P vT → (∀ wInv : T, wT * wInv = 1 → P wInv) → ∀ x, P x) :
    let _ : Algebra k (Localization.Away dU) := ((algebraMap k[X] (Localization.Away dU)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (Localization.Away dV) := ((algebraMap k[X] (Localization.Away dV)).comp Polynomial.C).toAlgebra
    T ≃ₐ[k] AlgFiberProd evU evV := by
  intro _ _
  let AU := Localization.Away dU; let AV := Localization.Away dV
  let FP := AlgFiberProd evU evV
  let FP_poly := AlgFiberProd (Polynomial.aeval (R := k) α) (Polynomial.aeval (R := k) (0 : k))
  let xT : T := uT + algebraMap k T α
  let mU_T : k[X] →ₐ[k] T := Polynomial.aeval xT; let mV_T : k[X] →ₐ[k] T := Polynomial.aeval vT
  let liftPoly : FP_poly →ₐ[k] T :=
    { toFun := fun p => mU_T p.1.1 + mV_T p.1.2 - algebraMap k T (p.1.1.eval α)
      map_one' := by simp [mU_T, mV_T]
      map_mul' := fun a b => by
        let ca := a.1.1.eval α; let cb := b.1.1.eval α
        have ha2 : a.1.2.eval 0 = ca := a.2.symm
        have hb2 : b.1.2.eval 0 = cb := b.2.symm
        have h1 := aeval_mul_eq_zero_of_uv (α := α) huTvT (p := a.1.1 - Polynomial.C ca)
          (q := b.1.2 - Polynomial.C cb) (by simp [ca]) (by simp [hb2])
        have h2 := aeval_mul_eq_zero_of_uv (α := α) huTvT (p := b.1.1 - Polynomial.C cb)
          (q := a.1.2 - Polynomial.C ca) (by simp [cb]) (by simp [ha2])
        simp only [Subalgebra.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul, Polynomial.eval_mul]
        simp only [map_sub, Polynomial.aeval_C] at h1 h2
        dsimp only [mU_T, mV_T, xT]; dsimp only [ca, cb] at h1 h2
        linear_combination -(h1 + h2)
      map_zero' := by simp [mU_T, mV_T]
      map_add' := fun a b => by
        simp only [Subalgebra.coe_add, Prod.fst_add, Prod.snd_add, map_add, Polynomial.eval_add]; ring
      commutes' := fun c => by simp [mU_T, mV_T] }
  let wPair : FP_poly := ⟨(dU, dV), heq⟩
  let toFP : FP_poly →+* FP :=
    { toFun := fun p => ⟨(algebraMap k[X] AU p.1.1, algebraMap k[X] AV p.1.2), by
        rw [mem_algFiberProd, hevU_map, hevV_map]; exact p.2⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)) }
  let _ : Algebra FP_poly FP := toFP.toAlgebra
  have _ : IsLocalization.Away wPair FP := algFiberProd_poly_isLoc_gen α hU hV heq evU evV hevU_map hevV_map
  have hwPair_u : IsUnit (liftPoly.toRingHom wPair) := by
    change IsUnit (liftPoly wPair)
    rw [show liftPoly wPair = wT from hwT_eq]
    exact hwT_unit
  let inv : FP →ₐ[k] T :=
    { toRingHom := IsLocalization.Away.lift wPair (g := liftPoly.toRingHom) hwPair_u
      commutes' := fun c => by
        change IsLocalization.Away.lift wPair (g := liftPoly.toRingHom) hwPair_u
          (algebraMap FP_poly FP (algebraMap k FP_poly c)) = _
        rw [IsLocalization.Away.lift_eq]; exact liftPoly.commutes c }
  have hinv_alg : ∀ q : FP_poly, inv (algebraMap FP_poly FP q) = liftPoly q :=
    fun q => IsLocalization.Away.lift_eq wPair hwPair_u q
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · have hxT_fwd : fwd xT = ⟨(algebraMap k[X] AU Polynomial.X, algebraMap k AV α), by
        rw [mem_algFiberProd, hevU_map, Polynomial.eval_X, AlgHom.commutes]; rfl⟩ := by
      dsimp only [xT]; rw [map_add, AlgHom.commutes]; apply Subtype.ext; apply Prod.ext
      · change (fwd uT).1.1 + algebraMap k[X] AU (Polynomial.C α) = _
        rw [congrArg Prod.fst hfw_u, map_sub, sub_add_cancel]
      · change (fwd uT).1.2 + algebraMap k AV α = _
        rw [congrArg Prod.snd hfw_u, zero_add]
    have hvT_fwd : fwd vT = ⟨(0, algebraMap k[X] AV Polynomial.X), by
        rw [mem_algFiberProd, map_zero, hevV_map, Polynomial.eval_X]⟩ := Subtype.ext hfw_v
    have hU_fwd : ∀ r : k[X], fwd (mU_T r) = ⟨(algebraMap k[X] AU r, algebraMap k AV (r.eval α)), by
        rw [mem_algFiberProd, hevU_map, AlgHom.commutes]; rfl⟩ := fun r => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [map_add, map_add, ha, hb]; apply Subtype.ext; apply Prod.ext
        · change algebraMap k[X] AU a + algebraMap k[X] AU b = algebraMap k[X] AU (a + b); rw [map_add]
        · change algebraMap k AV (a.eval α) + algebraMap k AV (b.eval α) = algebraMap k AV ((a + b).eval α)
          rw [Polynomial.eval_add, map_add]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          map_mul, map_pow, AlgHom.commutes, hxT_fwd]; apply Subtype.ext; apply Prod.ext
        · change algebraMap k AU c * (algebraMap k[X] AU Polynomial.X) ^ m = algebraMap k[X] AU (Polynomial.C c * Polynomial.X ^ m)
          rw [map_mul, map_pow]; rfl
        · change algebraMap k AV c * (algebraMap k AV α) ^ m = algebraMap k AV ((Polynomial.C c * Polynomial.X ^ m).eval α)
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
    have hV_fwd : ∀ r : k[X], fwd (mV_T r) = ⟨(algebraMap k AU (r.eval 0), algebraMap k[X] AV r), by
        rw [mem_algFiberProd, AlgHom.commutes, hevV_map]; rfl⟩ := fun r => by
      induction r using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [map_add, map_add, ha, hb]; apply Subtype.ext; apply Prod.ext
        · change algebraMap k AU (a.eval 0) + algebraMap k AU (b.eval 0) = algebraMap k AU ((a + b).eval 0)
          rw [Polynomial.eval_add, map_add]
        · change algebraMap k[X] AV a + algebraMap k[X] AV b = algebraMap k[X] AV (a + b); rw [map_add]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          map_mul, map_pow, AlgHom.commutes, hvT_fwd]; apply Subtype.ext; apply Prod.ext
        · change algebraMap k AU c * (0 : AU) ^ m = algebraMap k AU ((Polynomial.C c * Polynomial.X ^ m).eval 0)
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          cases m <;> simp
        · change algebraMap k AV c * (algebraMap k[X] AV Polynomial.X) ^ m = algebraMap k[X] AV (Polynomial.C c * Polynomial.X ^ m)
          rw [map_mul, map_pow]; rfl
    have hpoly : ∀ q : FP_poly, fwd (inv (algebraMap FP_poly FP q)) = algebraMap FP_poly FP q := fun q => by
      rw [hinv_alg q]; change fwd (mU_T q.1.1 + mV_T q.1.2 - algebraMap k T (q.1.1.eval α)) = _
      rw [map_sub, map_add, hU_fwd, hV_fwd, AlgHom.commutes]; apply Subtype.ext; apply Prod.ext
      · change algebraMap k[X] AU q.1.1 + algebraMap k AU (q.1.2.eval 0) - algebraMap k AU (q.1.1.eval α) = algebraMap k[X] AU q.1.1
        rw [show q.1.2.eval 0 = q.1.1.eval α from q.2.symm, add_sub_cancel_right]
      · change algebraMap k AV (q.1.1.eval α) + algebraMap k[X] AV q.1.2 - algebraMap k AV (q.1.1.eval α) = algebraMap k[X] AV q.1.2; ring
    apply AlgHom.ext; intro z; change fwd (inv z) = z
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj wPair z
    apply ((IsLocalization.Away.algebraMap_isUnit wPair).pow n).mul_right_cancel
    rw [← map_pow] at hp ⊢
    calc fwd (inv z) * algebraMap FP_poly FP (wPair ^ n)
        = fwd (inv z) * fwd (inv (algebraMap FP_poly FP (wPair ^ n))) := by rw [hpoly (wPair ^ n)]
      _ = fwd (inv (z * algebraMap FP_poly FP (wPair ^ n))) := by rw [← map_mul, ← map_mul]
      _ = fwd (inv (algebraMap FP_poly FP p)) := by rw [hp]
      _ = algebraMap FP_poly FP p := hpoly p
      _ = z * algebraMap FP_poly FP (wPair ^ n) := hp.symm
  · apply AlgHom.ext
    refine hgen (fun x => (inv.comp fwd) x = x)
      (fun x y hx hy => by change inv (fwd (x + y)) = x + y; rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy)
      (fun x y hx hy => by change inv (fwd (x * y)) = x * y; rw [map_mul, map_mul]; exact congrArg₂ (· * ·) hx hy)
      (fun c => by change inv (fwd (algebraMap k T c)) = _; rw [AlgHom.commutes, AlgHom.commutes]) ?_ ?_ ?_
    · change inv (fwd uT) = uT
      let uPair : FP_poly := ⟨(Polynomial.X - Polynomial.C α, 0), by rw [mem_algFiberProd]; simp⟩
      have hu_eq : fwd uT = algebraMap FP_poly FP uPair := by
        apply Subtype.ext; change (fwd uT).1 = (algebraMap k[X] AU (Polynomial.X - Polynomial.C α), algebraMap k[X] AV 0)
        rw [map_zero]; exact hfw_u
      rw [hu_eq, hinv_alg uPair]
      change mU_T (Polynomial.X - Polynomial.C α) + mV_T 0 - algebraMap k T ((Polynomial.X - Polynomial.C α).eval α) = uT
      simp [mU_T, mV_T, xT]
    · change inv (fwd vT) = vT
      let vPair : FP_poly := ⟨(0, Polynomial.X), by rw [mem_algFiberProd]; simp⟩
      have hv_eq : fwd vT = algebraMap FP_poly FP vPair := by
        apply Subtype.ext; change (fwd vT).1 = (algebraMap k[X] AU 0, algebraMap k[X] AV Polynomial.X)
        rw [map_zero]; exact hfw_v
      rw [hv_eq, hinv_alg vPair]
      change mU_T 0 + mV_T Polynomial.X - algebraMap k T ((0 : k[X]).eval α) = vT
      simp [mU_T, mV_T]
    · intro wInv hwInv; change inv (fwd wInv) = wInv
      have hinv_w : inv (fwd wT) = wT := by
        rw [show fwd wT = algebraMap FP_poly FP wPair from Subtype.ext hfw_w, hinv_alg wPair]
        exact hwT_eq
      apply hwT_unit.mul_left_cancel
      calc wT * inv (fwd wInv) = inv (fwd wT) * inv (fwd wInv) := by rw [hinv_w]
        _ = inv (fwd (wT * wInv)) := by rw [← map_mul, ← map_mul]
        _ = wT * wInv := by rw [hwInv, map_one, map_one]

end AbstractAnHelpers

section EvalLocAtSection

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] {L : IntermediateField K (NormedAlgCl K)}

/-- Evaluation at `α : k̄` on `Localization.Away d` when `d.eval α ≠ 0`. -/
def evalLocAt (α : residueAlgCl L) {d : (residueAlgCl L)[X]} (hd : d.eval α ≠ 0) :
    let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
      ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    Localization.Away d →ₐ[residueAlgCl L] residueAlgCl L :=
  let _ : Algebra (residueAlgCl L) (Localization.Away d) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
  { toRingHom := IsLocalization.Away.lift d (g := Polynomial.evalRingHom α) (isUnit_iff_ne_zero.mpr hd)
    commutes' := fun c => by
      change IsLocalization.Away.lift d _ (algebraMap (residueAlgCl L)[X] _ (Polynomial.C c)) = c
      rw [IsLocalization.Away.lift_eq]; simp }

lemma evalLocAt_algebraMap (α : residueAlgCl L) {d : (residueAlgCl L)[X]} (hd : d.eval α ≠ 0)
    (p : (residueAlgCl L)[X]) :
    evalLocAt α hd (algebraMap (residueAlgCl L)[X] (Localization.Away d) p) = p.eval α :=
  IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr hd) p

lemma algFiberProd_poly_isLoc (α : residueAlgCl L) {dU dV : (residueAlgCl L)[X]}
    (hU : dU.eval α ≠ 0) (hV : dV.eval 0 ≠ 0) (heq : dU.eval α = dV.eval 0) :
    let AU := Localization.Away dU; let AV := Localization.Away dV
    let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    let FP_poly := AlgFiberProd (Polynomial.aeval (R := residueAlgCl L) α)
      (Polynomial.aeval (R := residueAlgCl L) (0 : residueAlgCl L))
    let FP := AlgFiberProd (evalLocAt α hU) (evalLocAt 0 hV)
    let toFP : FP_poly →+* FP :=
      { toFun := fun p => ⟨(algebraMap _ AU p.1.1, algebraMap _ AV p.1.2), by
          rw [mem_algFiberProd, evalLocAt_algebraMap, evalLocAt_algebraMap]; exact p.2⟩
        map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
        map_mul' := fun _ _ => Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))
        map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
        map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)) }
    let _ : Algebra FP_poly FP := toFP.toAlgebra
    IsLocalization.Away (⟨(dU, dV), heq⟩ : FP_poly) FP :=
  algFiberProd_poly_isLoc_gen α hU hV heq (evalLocAt α hU) (evalLocAt 0 hV)
    (evalLocAt_algebraMap α hU) (evalLocAt_algebraMap 0 hV)

end EvalLocAtSection

section SpecialFibreAnBase

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] {L : IntermediateField K (NormedAlgCl K)}
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-! ## Section 1: Factored Annulus Base Change `ringAn t ⊗[𝒪_L] k̄` -/

lemma norm_anExtCoeff_lt_one (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∈ polyRootSetIn L f) (hns : r ∉ (parentProper f t).1) :
    ‖(ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r)‖ < 1 := by
  let s := parentProper f t
  have hts := (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
  rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth ϖ hϖ f s]
  exact (div_lt_one (lt_of_lt_of_le (clusterDiam_pos f s)
    (clusterDiam_lt_norm_sub_ext f s (hts (finsetCenter_mem t.1.2.1.2.1)) hr hns).le)).mpr
    (clusterDiam_lt_norm_sub_ext f s (hts (finsetCenter_mem t.1.2.1.2.1)) hr hns)

lemma norm_anSubCoeff_le_one (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∈ (parentProper f t).1) :
    ‖(r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)‖ ≤ 1 := by
  let s := parentProper f t
  rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth ϖ hϖ f s]
  exact (div_le_one (clusterDiam_pos f s)).mpr (norm_sub_le_clusterDiam f s hr
    ((Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
      (finsetCenter_mem t.1.2.1.2.1)))

abbrev anCoeffIn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (r : t.1.1) :
    normRingOfIntegers L :=
  ⟨rootOffset ϖ hϖ f t.1 r.1, mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f t.1 r.2)⟩

abbrev anCoeffSib (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (r : ↥((parentProper f t).1 \ t.1.1)) : normRingOfIntegers L :=
  ⟨(r.1 - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t),
    mem_normRingOfIntegers_iff.mpr (norm_anSubCoeff_le_one ϖ hϖ f t (Finset.mem_sdiff.mp r.2).1)⟩

abbrev anCoeffExt (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (r : ↥((polyRootSetIn L f) \ (parentProper f t).1)) : normRingOfIntegers L :=
  ⟨(ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r.1),
    mem_normRingOfIntegers_iff.mpr (norm_anExtCoeff_lt_one ϖ hϖ f t
      (Finset.mem_sdiff.mp r.2).1 (Finset.mem_sdiff.mp r.2).2).le⟩

private lemma resBar_anCoeffExt_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (r : ↥((polyRootSetIn L f) \ (parentProper f t).1)) :
    resBar L (anCoeffExt ϖ hϖ f t r) = 0 :=
  (resBar_eq_zero_iff _).mpr (norm_anExtCoeff_lt_one ϖ hϖ f t
    (Finset.mem_sdiff.mp r.2).1 (Finset.mem_sdiff.mp r.2).2)

private lemma resBar_anSubCoeff_neg (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (r : ↥((parentProper f t).1 \ t.1.1)) :
    let s := parentProper f t;
    -(resBar L (anCoeffSib ϖ hϖ f t r)) =
      childCenterBar ϖ hϖ f s t.1.1 - resBar L ⟨rootOffset ϖ hϖ f s r.1,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩ := by
  intro s; have hch_t := isChildCluster_clusterParent t.1.2.1 t.2
  rw [childCenterBar_eq_rootOffsetBar ϖ hϖ f s hch_t (finsetCenter_mem t.1.2.1.2.1),
    ← (resBar L).map_sub, ← map_neg (resBar L)]
  congr 1; apply Subtype.ext
  change -((r.1 - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) =
    rootOffset ϖ hϖ f s (finsetCenter t.1.1) - rootOffset ϖ hϖ f s r.1
  dsimp only [rootOffset]; rw [← sub_div, ← neg_div]; congr 1; ring

def anShiftU (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (resFieldL L)[X] →+* (residueAlgCl L)[X] :=
  (polyTranslationEquiv (-childCenterBar ϖ hϖ f (parentProper f t) t.1.1)).toRingHom.comp
    (Polynomial.mapRingHom (algebraMap (resFieldL L) (residueAlgCl L)))

def anLiftV : (resFieldL L)[X] →+* (residueAlgCl L)[X] :=
  Polynomial.mapRingHom (algebraMap (resFieldL L) (residueAlgCl L))

lemma anShiftU_evAnPreU_u (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) =
      Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) := by
  have h1 : ringAnPreNF ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = (Polynomial.X, 0) :=
    ringAnPreNF_eq_of ϖ hϖ f t (by simp)
  dsimp only [evAnPreU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; rw [h1]
  dsimp only [anShiftU, RingHom.comp_apply]
  rw [Polynomial.map_X, Polynomial.coe_mapRingHom, Polynomial.map_X]
  change polyTranslationEquiv (-childCenterBar ϖ hϖ f (parentProper f t) t.1.1) Polynomial.X = _
  rw [polyTranslationEquiv_X, Polynomial.C_neg, sub_eq_add_neg]

lemma anShiftU_evAnPreU_v (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t
      ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩) = 0 := by
  have h1 : ringAnPreNF ϖ hϖ f t
      ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ = (0, 1) :=
    ringAnPreNF_eq_of ϖ hϖ f t (by simp)
  dsimp only [evAnPreU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h1, Polynomial.map_zero, (anShiftU ϖ hϖ f t).map_zero]

lemma anShiftU_evAnPreU_C (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (c : normRingOfIntegers L) :
    anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t (algebraMap (normRingOfIntegers L) _ c)) = Polynomial.C (resBar L c) := by
  have h1 : ringAnPreNF ϖ hϖ f t (algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t) c) = (Polynomial.C c, 0) :=
    ringAnPreNF_eq_of ϖ hϖ f t (by simp)
  dsimp only [evAnPreU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; rw [h1, Polynomial.map_C]
  dsimp only [anShiftU, RingHom.comp_apply]; rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
  change polyTranslationEquiv _ (Polynomial.C (resBar L c)) = Polynomial.C (resBar L c)
  exact polyTranslationEquiv_C _ _

lemma anLiftV_evAnPreV_u (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anLiftV (L := L) (evAnPreV ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) = 0 := by
  have h1 : ringAnPreNF ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = (Polynomial.X, 0) :=
    ringAnPreNF_eq_of ϖ hϖ f t (by simp)
  dsimp only [evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; rw [h1]; dsimp only [anLiftV]
  rw [Polynomial.coeff_X_zero, Polynomial.C_0, mul_zero, add_zero, Polynomial.map_zero, map_zero]

lemma anLiftV_evAnPreV_v (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anLiftV (L := L) (evAnPreV ϖ hϖ f t
      ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩) = Polynomial.X := by
  have h1 : ringAnPreNF ϖ hϖ f t
      ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ = (0, 1) :=
    ringAnPreNF_eq_of ϖ hϖ f t (by simp)
  dsimp only [evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; rw [h1]; dsimp only [anLiftV]
  rw [Polynomial.coeff_zero, Polynomial.C_0, zero_add, mul_one, Polynomial.map_X,
    Polynomial.coe_mapRingHom, Polynomial.map_X]

lemma anLiftV_evAnPreV_C (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (c : normRingOfIntegers L) :
    anLiftV (L := L) (evAnPreV ϖ hϖ f t (algebraMap (normRingOfIntegers L) _ c)) = Polynomial.C (resBar L c) := by
  have h1 : ringAnPreNF ϖ hϖ f t (algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t) c) = (Polynomial.C c, 0) :=
    ringAnPreNF_eq_of ϖ hϖ f t (by simp)
  dsimp only [evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; rw [h1]; dsimp only [anLiftV]
  rw [Polynomial.coeff_C_zero, mul_zero, add_zero, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]; rfl

lemma denomAn_factor_ringAnPre (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let s := parentProper f t
    (⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩ : ringAnPre ϖ hϖ f t) =
      (∏ r ∈ t.1.1.attach, (1 - algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t)
        (anCoeffIn ϖ hϖ f t r) *
        ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩)) *
      (∏ r ∈ (s.1 \ t.1.1).attach, (⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ -
        algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t) (anCoeffSib ϖ hϖ f t r))) *
      (∏ r ∈ ((polyRootSetIn L f) \ s.1).attach, (1 + algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t)
        (anCoeffExt ϖ hϖ f t r) *
        ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)) := by
  intro s; apply Subtype.ext
  let valHom : ringAnPre ϖ hϖ f t →+* RatFunc L := (ringAnPre ϖ hϖ f t).val.toRingHom
  have hval := subalg_hom_triple_prod valHom
    ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    (fun c => ratC (c : L)) (uCoord ϖ hϖ f t) (vCoord ϖ hϖ f t) (fun _ => rfl) rfl rfl
    t.1.1.attach (s.1 \ t.1.1).attach ((polyRootSetIn L f) \ s.1).attach
    (anCoeffIn ϖ hϖ f t) (anCoeffSib ϖ hϖ f t) (anCoeffExt ϖ hϖ f t)
  refine Eq.trans ?_ hval.symm
  dsimp only [denomAn]
  rw [← Finset.prod_attach t.1.1, ← Finset.prod_attach (s.1 \ t.1.1),
    ← Finset.prod_attach ((polyRootSetIn L f) \ s.1)]

private lemma denomAn_ringHom_eval (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {B : Type u} [CommRing B] (φ : ringAnPre ϖ hϖ f t →+* B)
    (fC : normRingOfIntegers L → B) (uB vB : B)
    (hC : ∀ c : normRingOfIntegers L, φ (algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t) c) = fC c)
    (hu : φ ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = uB)
    (hv : φ ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ = vB) :
    let s := parentProper f t
    φ ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩ =
      (∏ r ∈ t.1.1.attach, (1 - fC (anCoeffIn ϖ hϖ f t r) * vB)) *
      (∏ r ∈ (s.1 \ t.1.1).attach, (uB - fC (anCoeffSib ϖ hϖ f t r))) *
      (∏ r ∈ ((polyRootSetIn L f) \ s.1).attach, (1 + fC (anCoeffExt ϖ hϖ f t r) * uB)) :=
  let s := parentProper f t
  (congrArg φ (denomAn_factor_ringAnPre ϖ hϖ f t)).trans
    (subalg_hom_triple_prod φ
      ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
      ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
      fC uB vB hC hu hv
      t.1.1.attach (s.1 \ t.1.1).attach ((polyRootSetIn L f) \ s.1).attach
      (anCoeffIn ϖ hϖ f t) (anCoeffSib ϖ hϖ f t) (anCoeffExt ϖ hϖ f t))

lemma anShiftU_evAnPreU_denomAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩) =
      denomAnUxBar ϖ hϖ f t := by
  let s := parentProper f t
  let φU : ringAnPre ϖ hϖ f t →+* (residueAlgCl L)[X] := (anShiftU ϖ hϖ f t).comp (evAnPreU ϖ hϖ f t)
  have hfac := denomAn_ringHom_eval ϖ hϖ f t φU (fun c => Polynomial.C (resBar L c))
    (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s t.1.1)) 0
    (anShiftU_evAnPreU_C ϖ hϖ f t) (anShiftU_evAnPreU_u ϖ hϖ f t) (anShiftU_evAnPreU_v ϖ hϖ f t)
  refine hfac.trans ?_
  rw [Finset.prod_eq_one (s := t.1.1.attach) (fun _ _ => by rw [mul_zero, sub_zero]), one_mul]
  rw [Finset.prod_eq_one (s := ((polyRootSetIn L f) \ s.1).attach) (fun r _ => by
    rw [resBar_anCoeffExt_zero ϖ hϖ f t r, Polynomial.C_0, zero_mul, add_zero]), mul_one]
  dsimp only [denomAnUxBar]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [sub_sub, ← Polynomial.C_add]; congr 1; congr 1
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2
  rw [childCenterBar_eq_rootOffsetBar ϖ hϖ f s hch_t (finsetCenter_mem t.1.2.1.2.1), ← (resBar L).map_add]
  congr 1; apply Subtype.ext
  change rootOffset ϖ hϖ f s (finsetCenter t.1.1) +
      (r.1 - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s = rootOffset ϖ hϖ f s r.1
  dsimp only [rootOffset]; rw [← add_div]; congr 1; ring

lemma anLiftV_evAnPreV_denomAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anLiftV (L := L) (evAnPreV ϖ hϖ f t ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩) =
      denomAnVBar ϖ hϖ f t := by
  let s := parentProper f t
  let φV : ringAnPre ϖ hϖ f t →+* (residueAlgCl L)[X] := (anLiftV (L := L)).comp (evAnPreV ϖ hϖ f t)
  have hfac := denomAn_ringHom_eval ϖ hϖ f t φV (fun c => Polynomial.C (resBar L c)) 0 Polynomial.X
    (anLiftV_evAnPreV_C ϖ hϖ f t) (anLiftV_evAnPreV_u ϖ hϖ f t) (anLiftV_evAnPreV_v ϖ hϖ f t)
  refine hfac.trans ?_
  rw [Finset.prod_eq_one (s := ((polyRootSetIn L f) \ s.1).attach)
    (fun _ _ => by rw [mul_zero, add_zero]), mul_one, mul_comm]
  dsimp only [denomAnVBar, anNodeConstBar]
  refine congrArg (· * _) ?_
  rw [map_prod Polynomial.C]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [zero_sub, ← Polynomial.C_neg]
  exact congrArg Polynomial.C (resBar_anSubCoeff_neg ϖ hϖ f t r)

lemma anShiftU_eval_eq_anLiftV_eval (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (y : ringAnPre ϖ hϖ f t) :
    (anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t y)).eval
        (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) =
      (anLiftV (L := L) (evAnPreV ϖ hϖ f t y)).eval 0 := by
  have hconst : (evAnPreU ϖ hϖ f t y).coeff 0 = (evAnPreV ϖ hϖ f t y).coeff 0 := by
    dsimp only [evAnPreU, evAnPreV, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_add,
      Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero]
  have h1 : Polynomial.eval (childCenterBar ϖ hϖ f (parentProper f t) t.1.1)
        (anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t y)) =
      algebraMap (resFieldL L) (residueAlgCl L) ((evAnPreU ϖ hϖ f t y).coeff 0) := by
    dsimp only [anShiftU, RingHom.comp_apply]; rw [Polynomial.coe_mapRingHom]
    change (polyTranslationEquiv (-childCenterBar ϖ hϖ f (parentProper f t) t.1.1) _).eval _ = _
    rw [polyTranslationEquiv_eval_neg, Polynomial.coeff_map]
  rw [h1, ← Polynomial.coeff_zero_eq_eval_zero]; dsimp only [anLiftV]
  rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, hconst]

def chartBaseAnFwd (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let s := parentProper f t; let α := childCenterBar ϖ hϖ f s t.1.1
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t); let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    have hU : (denomAnUxBar ϖ hϖ f t).eval α ≠ 0 := by rw [denomAnUxBar_eval_center]; exact anNodeConstBar_ne_zero ϖ hϖ f t
    have hV : (denomAnVBar ϖ hϖ f t).eval 0 ≠ 0 := by rw [denomAnVBar_eval_zero]; exact anNodeConstBar_ne_zero ϖ hϖ f t
    (ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L) →ₐ[residueAlgCl L] AlgFiberProd (evalLocAt α hU) (evalLocAt 0 hV) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let s := parentProper f t; let α := childCenterBar ϖ hϖ f s t.1.1
  let AU := Localization.Away (denomAnUxBar ϖ hϖ f t); let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
  let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
  have hU : (denomAnUxBar ϖ hϖ f t).eval α ≠ 0 := by rw [denomAnUxBar_eval_center]; exact anNodeConstBar_ne_zero ϖ hϖ f t
  have hV : (denomAnVBar ϖ hϖ f t).eval 0 ≠ 0 := by rw [denomAnVBar_eval_zero]; exact anNodeConstBar_ne_zero ϖ hϖ f t
  let _ : Algebra (ringAnPre ϖ hϖ f t) (ringAn ϖ hϖ f t) := (Subalgebra.inclusion (ringAnPre_le_ringAn ϖ hϖ f t)).toAlgebra
  have _ := ringAn_isLoc_ringAnPre ϖ hϖ f t
  let dAn : ringAnPre ϖ hϖ f t := ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩
  let mU : ringAnPre ϖ hϖ f t →+* AU := (algebraMap (residueAlgCl L)[X] AU).comp ((anShiftU ϖ hϖ f t).comp (evAnPreU ϖ hϖ f t))
  let mV : ringAnPre ϖ hϖ f t →+* AV := (algebraMap (residueAlgCl L)[X] AV).comp ((anLiftV (L := L)).comp (evAnPreV ϖ hϖ f t))
  have hU_unit : IsUnit (mU dAn) := by
    change IsUnit (algebraMap (residueAlgCl L)[X] AU (anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t dAn)))
    rw [anShiftU_evAnPreU_denomAn]; exact IsLocalization.Away.algebraMap_isUnit _
  have hV_unit : IsUnit (mV dAn) := by
    change IsUnit (algebraMap (residueAlgCl L)[X] AV (anLiftV (evAnPreV ϖ hϖ f t dAn)))
    rw [anLiftV_evAnPreV_denomAn]; exact IsLocalization.Away.algebraMap_isUnit _
  locAwayFiberProdLift (O := normRingOfIntegers L) (k := residueAlgCl L)
    (R₀ := ringAnPre ϖ hϖ f t) (R := ringAn ϖ hϖ f t) (AU := AU) (AV := AV)
    (fun _ => rfl) dAn (evalLocAt α hU) (evalLocAt 0 hV) mU mV hU_unit hV_unit
    (fun y => (evalLocAt_algebraMap α hU (anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t y))).trans
      ((anShiftU_eval_eq_anLiftV_eval ϖ hϖ f t y).trans
        (evalLocAt_algebraMap 0 hV (anLiftV (L := L) (evAnPreV ϖ hϖ f t y))).symm))
    (by change evalLocAt α hU (algebraMap (residueAlgCl L)[X] AU (anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t dAn))) ≠ 0
        rw [evalLocAt_algebraMap, anShiftU_evAnPreU_denomAn]; exact hU)
    (fun r => congrArg (algebraMap (residueAlgCl L)[X] AU) (anShiftU_evAnPreU_C ϖ hϖ f t r))
    (fun r => congrArg (algebraMap (residueAlgCl L)[X] AV) (anLiftV_evAnPreV_C ϖ hϖ f t r))

lemma chartBaseAnFwd_tmul_one (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (x : ringAnPre ϖ hϖ f t) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    (chartBaseAnFwd ϖ hϖ f t ((⟨x.1, ringAnPre_le_ringAn ϖ hϖ f t x.2⟩ : ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1 =
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)) (anShiftU ϖ hϖ f t (evAnPreU ϖ hϖ f t x)),
       algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)) (anLiftV (L := L) (evAnPreV ϖ hϖ f t x))) := by
  intro _
  let _ : Algebra (ringAnPre ϖ hϖ f t) (ringAn ϖ hϖ f t) := (Subalgebra.inclusion (ringAnPre_le_ringAn ϖ hϖ f t)).toAlgebra
  have _ := ringAn_isLoc_ringAnPre ϖ hϖ f t
  let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnUxBar ϖ hϖ f t)) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t))).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnVBar ϖ hϖ f t)) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t))).comp Polynomial.C).toAlgebra
  dsimp only [chartBaseAnFwd]; exact locAwayFiberProdLift_tmul_one_eq x _ rfl

lemma chartBaseAnFwd_u (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let s := parentProper f t; let α := childCenterBar ϖ hϖ f s t.1.1
    (chartBaseAnFwd ϖ hϖ f t
      ((⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L]
        (1 : residueAlgCl L))).1 =
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)) (Polynomial.X - Polynomial.C α), 0) :=
  (chartBaseAnFwd_tmul_one ϖ hϖ f t ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩).trans
    (Prod.ext
      (congrArg (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)))
        (anShiftU_evAnPreU_u ϖ hϖ f t))
      ((congrArg (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)))
        (anLiftV_evAnPreV_u ϖ hϖ f t)).trans (map_zero _)))

lemma chartBaseAnFwd_v (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    (chartBaseAnFwd ϖ hϖ f t
      ((⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ :
        ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1 =
      (0, algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)) Polynomial.X) :=
  (chartBaseAnFwd_tmul_one ϖ hϖ f t
    ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩).trans
    (Prod.ext
      ((congrArg (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)))
        (anShiftU_evAnPreU_v ϖ hϖ f t)).trans (map_zero _))
      (congrArg (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)))
        (anLiftV_evAnPreV_v ϖ hϖ f t)))

lemma chartBaseAnFwd_denomAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    (chartBaseAnFwd ϖ hϖ f t
      ((⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ :
        ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1 =
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)) (denomAnUxBar ϖ hϖ f t),
       algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)) (denomAnVBar ϖ hϖ f t)) :=
  (chartBaseAnFwd_tmul_one ϖ hϖ f t ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAnPre ϖ hϖ f t⟩).trans
    (Prod.ext
      (congrArg (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)))
        (anShiftU_evAnPreU_denomAn ϖ hϖ f t))
      (congrArg (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)))
        (anLiftV_evAnPreV_denomAn ϖ hϖ f t)))

lemma chartBaseAn_uT_mul_vT (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let T := ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L
    let uT : T := (⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
    let vT : T := (⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
    uT * vT = 0 := by
  intro _ T uT vT; let s := parentProper f t
  dsimp only [uT, vT]; rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hlt_d : clusterDepth ϖ hϖ f s < clusterDepth ϖ hϖ f t.1 :=
    clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1
  let d_diff : ℕ := (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s).toNat
  have hd_pos : 1 ≤ d_diff := by dsimp [d_diff]; omega
  have huv_eq : (⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringAn ϖ hϖ f t) *
      ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ =
      algebraMap (normRingOfIntegers L) _ (ϖ ^ d_diff) := by
    apply Subtype.ext; change uCoord ϖ hϖ f t * vCoord ϖ hϖ f t = ratC ((ϖ : L) ^ d_diff)
    rw [uCoord_mul_vCoord, show clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s = (d_diff : ℤ) by dsimp [d_diff]; omega, zpow_natCast]
  rw [huv_eq, show algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (ϖ ^ d_diff) = (ϖ ^ d_diff) • 1 by
    rw [Algebra.smul_def, mul_one], TensorProduct.smul_tmul]
  have hϖ0 : resBar L ϖ = 0 := (resBar_eq_zero_iff ϖ).mpr
    (mem_maximalIdeal_normRingOfIntegers_iff.mp (hϖ.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)))
  change (1 : ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L] (resBar L (ϖ ^ d_diff) * (1 : residueAlgCl L)) = 0
  rw [map_pow, hϖ0, zero_pow (by omega), zero_mul, TensorProduct.tmul_zero]

private lemma aeval_X_sub_C_shift {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    (u : T) (α c b : k) (h : -b = α - c) :
    u - algebraMap k T b = Polynomial.aeval (u + algebraMap k T α) (Polynomial.X - Polynomial.C c) := by
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, add_sub_assoc,
    ← (algebraMap k T).map_sub, ← h, (algebraMap k T).map_neg, sub_eq_add_neg]

private lemma chartBaseAn_wT_prod_eq (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    let s := parentProper f t; let α := childCenterBar ϖ hϖ f s t.1.1
    let T := ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L
    let uT : T := (⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
    let vT : T := (⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
    let wT : T := (⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
    let pv : (residueAlgCl L)[X] := ∏ r ∈ t.1.1.attach,
      (1 - Polynomial.C (resBar L (anCoeffIn ϖ hϖ f t r)) * Polynomial.X)
    wT = Polynomial.aeval vT pv * Polynomial.aeval (uT + algebraMap (residueAlgCl L) T α) (denomAnUxBar ϖ hϖ f t) := by
  intro _ _ s α T uT vT wT pv
  let ιAn : ringAnPre ϖ hϖ f t →+* ringAn ϖ hϖ f t := (Subalgebra.inclusion (ringAnPre_le_ringAn ϖ hϖ f t)).toRingHom
  let ψ : ringAnPre ϖ hϖ f t →+* T :=
    (Algebra.TensorProduct.includeLeft (R := normRingOfIntegers L) (S := normRingOfIntegers L)
      (A := ringAn ϖ hϖ f t) (B := residueAlgCl L)).toRingHom.comp ιAn
  have hψ_alg : ∀ a : normRingOfIntegers L, ψ (algebraMap (normRingOfIntegers L) (ringAnPre ϖ hϖ f t) a) =
      algebraMap (residueAlgCl L) T (resBar L a) := fun a =>
    tensor_algebraMap_tmul_one (O := normRingOfIntegers L) (k := residueAlgCl L) (R := ringAn ϖ hϖ f t) a
  have hfac := denomAn_ringHom_eval ϖ hϖ f t ψ
    (fun c => algebraMap (residueAlgCl L) T (resBar L c)) uT vT hψ_alg rfl rfl
  have h3 : (∏ r ∈ ((polyRootSetIn L f) \ s.1).attach,
      (1 + algebraMap (residueAlgCl L) T (resBar L (anCoeffExt ϖ hϖ f t r)) * uT)) = 1 :=
    Finset.prod_eq_one fun r _ => by
      rw [resBar_anCoeffExt_zero ϖ hϖ f t r, (algebraMap (residueAlgCl L) T).map_zero, zero_mul, add_zero]
  refine hfac.trans ((congrArg (_ * ·) h3).trans ((mul_one _).trans ?_))
  refine congrArg₂ (· * ·)
    ((Finset.prod_congr rfl fun r _ => (aeval_one_sub_C_mul_X vT _).symm).trans
      (map_prod (Polynomial.aeval (R := residueAlgCl L) vT) _ _).symm)
    ((Finset.prod_congr rfl fun r _ => aeval_X_sub_C_shift uT α _ _ (resBar_anSubCoeff_neg ϖ hϖ f t r)).trans
      (map_prod (Polynomial.aeval (R := residueAlgCl L) (uT + algebraMap (residueAlgCl L) T α)) _ _).symm)

lemma chartBaseAn_wT_lift_eq (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L) :=
      Algebra.TensorProduct.rightAlgebra
    let s := parentProper f t; let α := childCenterBar ϖ hϖ f s t.1.1
    let T := ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L
    let uT : T := (⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
    let vT : T := (⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
    let wT : T := (⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
    Polynomial.aeval (uT + algebraMap (residueAlgCl L) T α) (denomAnUxBar ϖ hϖ f t) +
      Polynomial.aeval vT (denomAnVBar ϖ hϖ f t) -
      algebraMap (residueAlgCl L) T ((denomAnUxBar ϖ hϖ f t).eval α) = wT := by
  intro _ _ s α T uT vT wT
  have hpv0 : (∏ r ∈ t.1.1.attach, (1 - Polynomial.C (resBar L (anCoeffIn ϖ hϖ f t r)) * Polynomial.X)).eval 0 = 1 := by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_one fun r _ => by simp
  exact (aeval_uv_kill_combine (k := residueAlgCl L) (T := T)
      (chartBaseAn_uT_mul_vT ϖ hϖ f t) (denomAnUxBar_eval_center ϖ hϖ f t) hpv0 rfl).trans
    (chartBaseAn_wT_prod_eq ϖ hϖ f t).symm

/-- Exact base change `ringAn t ⊗[𝒪_L] k̄ ≃ₐ[k̄] AlgFiberProd (evalLocAt α_{s, t}) (evalLocAt 0)`. -/
def chartBaseAnEquiv (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L) (ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let s := parentProper f t; let α := childCenterBar ϖ hϖ f s t.1.1
    let AU := Localization.Away (denomAnUxBar ϖ hϖ f t); let AV := Localization.Away (denomAnVBar ϖ hϖ f t)
    let _ : Algebra (residueAlgCl L) AU := ((algebraMap (residueAlgCl L)[X] AU).comp Polynomial.C).toAlgebra
    let _ : Algebra (residueAlgCl L) AV := ((algebraMap (residueAlgCl L)[X] AV).comp Polynomial.C).toAlgebra
    have hU : (denomAnUxBar ϖ hϖ f t).eval α ≠ 0 := by rw [denomAnUxBar_eval_center]; exact anNodeConstBar_ne_zero ϖ hϖ f t
    have hV : (denomAnVBar ϖ hϖ f t).eval 0 ≠ 0 := by rw [denomAnVBar_eval_zero]; exact anNodeConstBar_ne_zero ϖ hϖ f t
    (ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L) ≃ₐ[residueAlgCl L] AlgFiberProd (evalLocAt α hU) (evalLocAt 0 hV) :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L) (ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let s := parentProper f t; let α := childCenterBar ϖ hϖ f s t.1.1
  let T := ringAn ϖ hϖ f t ⊗[normRingOfIntegers L] residueAlgCl L
  have hU : (denomAnUxBar ϖ hϖ f t).eval α ≠ 0 := by rw [denomAnUxBar_eval_center]; exact anNodeConstBar_ne_zero ϖ hϖ f t
  have hV : (denomAnVBar ϖ hϖ f t).eval 0 ≠ 0 := by rw [denomAnVBar_eval_zero]; exact anNodeConstBar_ne_zero ϖ hϖ f t
  have heq_w : (denomAnUxBar ϖ hϖ f t).eval α = (denomAnVBar ϖ hϖ f t).eval 0 := by rw [denomAnUxBar_eval_center, denomAnVBar_eval_zero]
  let uT : T := (⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
  let vT : T := (⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
  let wT : T := (⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ : ringAn ϖ hϖ f t) ⊗ₜ 1
  have hwT_unit : IsUnit wT :=
    (isUnit_iff_exists_inv.mpr ⟨⟨(denomAn ϖ hϖ f t)⁻¹,
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩,
      Subtype.ext (mul_inv_cancel₀ (denomAn_ne_zero ϖ hϖ f t))⟩).map
      (Algebra.TensorProduct.includeLeft (R := normRingOfIntegers L) (S := normRingOfIntegers L)
        (A := ringAn ϖ hϖ f t) (B := residueAlgCl L)).toMonoidHom
  fiberProdChartEquiv (k := residueAlgCl L) (T := T) α hU hV heq_w
    (evalLocAt α hU) (evalLocAt 0 hV) (evalLocAt_algebraMap α hU) (evalLocAt_algebraMap 0 hV)
    (chartBaseAnFwd ϖ hϖ f t) uT vT wT (chartBaseAn_uT_mul_vT ϖ hϖ f t) hwT_unit
    (chartBaseAnFwd_u ϖ hϖ f t) (chartBaseAnFwd_v ϖ hϖ f t) (chartBaseAnFwd_denomAn ϖ hϖ f t)
    (chartBaseAn_wT_lift_eq ϖ hϖ f t)
    (tensor_adjoin3_induction (O := normRingOfIntegers L) (k := residueAlgCl L) (F := RatFunc L)
      (uCoord ϖ hϖ f t) (vCoord ϖ hϖ f t) (denomAn ϖ hϖ f t) (denomAn ϖ hϖ f t)⁻¹
      (ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t))
      (mul_inv_cancel₀ (denomAn_ne_zero ϖ hϖ f t)))

lemma chartBaseAnEquiv_u (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    (chartBaseAnEquiv ϖ hϖ f t
      ((⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L]
        (1 : residueAlgCl L))).1 =
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t))
        (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) t.1.1)), 0) :=
  chartBaseAnFwd_u ϖ hϖ f t

lemma chartBaseAnEquiv_v (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    (chartBaseAnEquiv ϖ hϖ f t
      ((⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ :
        ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1 =
      (0, algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)) Polynomial.X) :=
  chartBaseAnFwd_v ϖ hϖ f t

lemma chartBaseAnEquiv_denomAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    (chartBaseAnEquiv ϖ hϖ f t
      ((⟨denomAn ϖ hϖ f t, ringAnPre_le_ringAn ϖ hϖ f t (denomAn_mem_ringAnPre ϖ hϖ f t)⟩ :
        ringAn ϖ hϖ f t) ⊗ₜ[normRingOfIntegers L] (1 : residueAlgCl L))).1 =
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t)) (denomAnUxBar ϖ hϖ f t),
       algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t)) (denomAnVBar ϖ hϖ f t)) :=
  chartBaseAnFwd_denomAn ϖ hϖ f t

end SpecialFibreAnBase

end SimplyBranched.Conductors.DDMM
