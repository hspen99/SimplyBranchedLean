/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreAnOddChart

/-!
# Smooth vs Nodal Stalk Classification for `QuadExt` and `AlgFiberProd` Charts

Establishes the complete local stalk classification on every special-fibre chart ring:
1. `quadExt_loc_poly_dvr_at_maximal` and `quadExt_loc_poly_nonmaximal_maxIdeal_bot`:
   on `QuadExt (Localization.Away d) g` (`g` separable nonzero, `d ≠ 0`), every maximal localization
   is a DVR with residue field `k`, and every non-maximal localization is a field.
2. `algFiberProd_away_atPrime_left`: for any prime `P` of `AlgFiberProd π₁ π₂` with `x ∈ ker π₁`
   and `(x, 0) ∉ P`, constructs a prime `P₁` of `D₁` with `P = P₁.comap proj₁`, `P.IsMaximal ↔ P₁.IsMaximal`,
   and `Localization.AtPrime P ≃+* Localization.AtPrime P₁` over `k`.
3. `algFiberProd1_quadExt_stalk_dichotomy` and `algFiberProd2_quadExt_stalk_dichotomy`:
   on any 1-node or 2-node `AlgFiberProd` of two `QuadExt (Localization.Away dᵢ) gᵢ`, the nodal ideals
   have `RingFiberProd`-of-DVRs stalks (`IsNodalPoint`), every other maximal ideal has a DVR stalk
   with residue field `k` (`IsSmoothPoint`), and every non-maximal prime has a field stalk (`¬ IsNodalPoint`)!
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreSmoothStalks

/-! ## Section 0: Small Abstract Transport Helpers -/

/-- Mapping `P.primeCompl` along a ring isomorphism `e : R ≃+* S` yields `(P.map e).primeCompl`. -/
lemma primeCompl_map_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (P : Ideal R) [P.IsPrime] [(Ideal.map e.toRingHom P).IsPrime] :
    Submonoid.map e.toMonoidHom P.primeCompl = (Ideal.map e.toRingHom P).primeCompl := by
  ext x
  constructor
  · rintro ⟨a, ha, hax⟩ hm
    obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hm
    have hab : e b = e a := by
      change e b = x at hba
      change e a = x at hax
      exact hba.trans hax.symm
    have hba' : b = a := e.injective hab
    rw [← hba'] at ha
    exact ha hb
  · intro hx
    refine ⟨e.symm x, fun hm => hx ?_, e.apply_symm_apply x⟩
    have hmem : e (e.symm x) ∈ Ideal.map e.toRingHom P := Ideal.mem_map_of_mem e.toRingHom hm
    rwa [e.apply_symm_apply x] at hmem

/-- Mapping an ideal along `e` and then along `e.symm` recovers the original ideal. -/
lemma ideal_map_symm_map_eq {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I) = I := by
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R :=
    RingHom.ext fun z => e.symm_apply_apply z
  rw [Ideal.map_map, hcomp, Ideal.map_id]

/-- Mapping an ideal along a ring isomorphism preserves maximality. -/
lemma isMaximal_map_iff_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    I.IsMaximal ↔ (Ideal.map e.toRingHom I).IsMaximal :=
  ⟨fun h => by
    have _ : I.IsMaximal := h
    exact Ideal.map_isMaximal_of_equiv e,
   fun h => by
    have _ : (Ideal.map e.toRingHom I).IsMaximal := h
    have h1 : Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I) = I :=
      ideal_map_symm_map_eq e I
    rw [← h1]
    exact Ideal.map_isMaximal_of_equiv e.symm⟩

/-- Localizations at equal prime ideals are ring-isomorphic. -/
def locAtPrimeEquivOfEq {R : Type u} [CommRing R] {P Q : Ideal R} [P.IsPrime] [Q.IsPrime]
    (hEq : P = Q) : Localization.AtPrime P ≃+* Localization.AtPrime Q :=
  have hpm : Submonoid.map (RingEquiv.refl R).toMonoidHom P.primeCompl = Q.primeCompl := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      change z = y at hzy
      subst hzy
      change z ∉ Q
      rw [← hEq]
      exact hz
    · intro hy
      exact ⟨y, by change y ∉ P; rw [hEq]; exact hy, rfl⟩
  IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime Q)
    (RingEquiv.refl R) hpm

/-- If an ideal `P` of `A × A` contains `(1, 0)`, then `P = (P.map snd).comap snd`. -/
lemma comap_snd_map_of_mem_one_zero {A : Type u} [CommRing A]
    (P : Ideal (A × A)) (h10 : (1, (0 : A)) ∈ P) :
    P = Ideal.comap (RingHom.snd A A) (Ideal.map (RingHom.snd A A) P) := by
  ext ⟨x, y⟩
  change (x, y) ∈ P ↔ y ∈ Ideal.map (RingHom.snd A A) P
  rw [Ideal.mem_map_iff_of_surjective (RingHom.snd A A) Prod.snd_surjective]
  constructor
  · intro hxy; exact ⟨(x, y), hxy, rfl⟩
  · rintro ⟨⟨x', y'⟩, hxy', hy'⟩
    change y' = y at hy'
    subst hy'
    have hx : (x - x', (0 : A)) ∈ P := by
      have hmul : (x - x', (0 : A)) = (x - x', 0) * (1, 0) := by ext <;> simp
      rw [hmul]
      exact P.mul_mem_left (x - x', 0) h10
    have hsum : (x, y') = (x', y') + (x - x', 0) := by ext <;> simp
    rw [hsum]
    exact P.add_mem hxy' hx

/-- If a prime ideal `P` of `A × A` contains `(1, 0)`, then `P.map snd` is prime in `A`. -/
lemma isPrime_map_snd_of_mem_one_zero {A : Type u} [CommRing A]
    (P : Ideal (A × A)) [hP : P.IsPrime] (h10 : (1, (0 : A)) ∈ P) :
    (Ideal.map (RingHom.snd A A) P).IsPrime := by
  have hcomap := comap_snd_map_of_mem_one_zero P h10
  refine ⟨fun htop => hP.ne_top (by rw [hcomap, htop, Ideal.comap_top]), fun {a b} hab => ?_⟩
  have hmem : (0, a) * (0, b) ∈ P := by
    rw [hcomap, Ideal.mem_comap]
    exact hab
  rcases hP.mem_or_mem hmem with ha | hb
  · exact Or.inl (Ideal.mem_map_of_mem (RingHom.snd A A) ha)
  · exact Or.inr (Ideal.mem_map_of_mem (RingHom.snd A A) hb)

/-- Rescaling `QuadExt A h₁ ≃ₐ[k] QuadExt A h₂` whenever `h₁ = u² * h₂` for `u : Aˣ`. -/
def quadExtRescaleOfEq {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {h₁ h₂ : A} (u : Aˣ) (heq : h₁ = u.1 ^ 2 * h₂) :
    let _ : Algebra k (QuadExt A h₁) := ((algebraMap A (QuadExt A h₁)).comp (algebraMap k A)).toAlgebra
    let _ : Algebra k (QuadExt A h₂) := ((algebraMap A (QuadExt A h₂)).comp (algebraMap k A)).toAlgebra
    QuadExt A h₁ ≃ₐ[k] QuadExt A h₂ :=
  let _ : Algebra k (QuadExt A h₁) := ((algebraMap A (QuadExt A h₁)).comp (algebraMap k A)).toAlgebra
  let _ : Algebra k (QuadExt A h₂) := ((algebraMap A (QuadExt A h₂)).comp (algebraMap k A)).toAlgebra
  { toFun := fun z => ⟨z.fst, u.1 * z.snd⟩
    invFun := fun z => ⟨z.fst, (u⁻¹ : Aˣ).1 * z.snd⟩
    left_inv := fun z => QuadExt.ext rfl (by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul])
    right_inv := fun z => QuadExt.ext rfl (by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul])
    map_mul' := fun x y => QuadExt.ext
      (by
        change x.fst * y.fst + h₁ * x.snd * y.snd =
          x.fst * y.fst + h₂ * (u.1 * x.snd) * (u.1 * y.snd)
        have h : ∀ a b c d : A, a * c + h₁ * b * d = a * c + h₂ * (u.1 * b) * (u.1 * d) :=
          fun a b c d => by rw [heq]; ring
        exact h x.fst x.snd y.fst y.snd)
      (by dsimp; ring)
    map_add' := fun x y => QuadExt.ext rfl (by dsimp; ring)
    commutes' := fun r => QuadExt.ext rfl (by simp) }

/-- For any nonzero constant `c0 : k` over algebraically closed `k` with `2 ≠ 0`,
`QuadExt (Localization.Away d) (C c0)` is `k`-algebra isomorphic to `Localization.Away d × Localization.Away d`. -/
def quadExt_away_const_equiv_prod {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (d : k[X]) {c0 : k} (hc0 : c0 ≠ 0) :
    let A := Localization.Away d
    let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
    let B := QuadExt A (algebraMap k[X] A (Polynomial.C c0))
    let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
    B ≃ₐ[k] A × A := by
  intro A _ B _
  let hb_ex := IsAlgClosed.exists_pow_nat_eq c0 (by norm_num : 0 < 2)
  let b : k := hb_ex.choose
  have hb : b ^ 2 = c0 := hb_ex.choose_spec
  have hb_ne : b ≠ 0 := fun h0 => hc0 (by rw [← hb, h0]; norm_num)
  let ub : Aˣ := Units.map (algebraMap k A).toMonoidHom (Units.mk0 b hb_ne)
  have hbg : algebraMap k[X] A (Polynomial.C c0) = ub.1 ^ 2 * (1 : A) := by
    rw [mul_one, ← hb]
    change algebraMap k A (b ^ 2) = (algebraMap k A b) ^ 2
    rw [map_pow]
  have h2A : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap k A) 2]
    exact (isUnit_iff_ne_zero.mpr h2).map (algebraMap k A)
  let _ : Algebra k (QuadExt A (1 : A)) :=
    ((algebraMap A (QuadExt A (1 : A))).comp (algebraMap k A)).toAlgebra
  let e1 : B ≃ₐ[k] QuadExt A (1 : A) :=
    quadExtRescaleOfEq (k := k) (A := A)
      (h₁ := algebraMap k[X] A (Polynomial.C c0)) (h₂ := (1 : A)) ub hbg
  let e2 : QuadExt A (1 : A) ≃ₐ[k] A × A :=
    AlgEquiv.ofRingEquiv (f := (quadExtOneEquivProd h2A).toRingEquiv) (fun r => by
      change (algebraMap k A r + 0, algebraMap k A r - 0) = (algebraMap k A r, algebraMap k A r)
      ext <;> simp)
  exact e1.trans e2

/-- Given `eProd : B ≃ₐ[k] A × A` and a prime ideal `P : Ideal B`, either `eProd` or `eProd` composed
with `RingEquiv.prodComm` maps `P` to a prime of `A × A` containing `(1, 0)`. -/
lemma exists_algEquiv_prod_mem_one_zero {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (eProd : B ≃ₐ[k] A × A) (P : Ideal B) [P.IsPrime] :
    ∃ eP : B ≃ₐ[k] A × A, (1, (0 : A)) ∈ Ideal.map eP.toRingEquiv.toRingHom P := by
  let PP : Ideal (A × A) := Ideal.map eProd.toRingEquiv.toRingHom P
  have hPP : PP.IsPrime := Ideal.map_isPrime_of_equiv eProd.toRingEquiv
  have hmul : ((1 : A), (0 : A)) * ((0 : A), (1 : A)) = (0 : A × A) :=
    Prod.ext (mul_zero 1) (zero_mul 1)
  have h0 : ((1 : A), (0 : A)) * ((0 : A), (1 : A)) ∈ PP := by
    rw [hmul]
    exact PP.zero_mem
  rcases hPP.mem_or_mem h0 with h10 | h01
  · exact ⟨eProd, h10⟩
  · let eComm : A × A ≃+* A × A := RingEquiv.prodComm
    let eSwap : B ≃ₐ[k] A × A :=
      eProd.trans (AlgEquiv.ofRingEquiv (f := eComm) (fun _ => rfl))
    refine ⟨eSwap, ?_⟩
    have hmap : Ideal.map eSwap.toRingEquiv.toRingHom P = Ideal.map eComm.toRingHom PP := by
      have hcomp : eSwap.toRingEquiv.toRingHom = eComm.toRingHom.comp eProd.toRingEquiv.toRingHom :=
        RingHom.ext fun _ => rfl
      rw [hcomp, ← Ideal.map_map]
    rw [hmap]
    exact Ideal.mem_map_of_mem eComm.toRingHom h01

/-- Transport `(IsDomain, IsDiscreteValuationRing, surjective k ↠ ResidueField)` along a `k`-compatible
ring isomorphism between local rings. -/
lemma dvr_and_surj_residue_of_ringEquiv {k R S : Type u} [Field k] [CommRing R] [CommRing S]
    [IsLocalRing R] [Algebra k R] [Algebra k S]
    [IsDomain R] [IsDomain S] [IsDiscreteValuationRing S]
    (e : R ≃+* S) (he_k : ∀ r : k, e (algebraMap k R r) = algebraMap k S r)
    (hsurj : Function.Surjective ((IsLocalRing.residue S).comp (algebraMap k S))) :
    IsDomain R ∧ IsDiscreteValuationRing R ∧
      Function.Surjective ((IsLocalRing.residue R).comp (algebraMap k R)) := by
  have _ : IsPrincipalIdealRing R :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  have hnf : IsLocalRing.maximalIdeal R ≠ ⊥ := fun hbot => by
    have hm := map_maximalIdeal_of_ringEquiv e
    rw [hbot, Ideal.map_bot] at hm
    exact IsDiscreteValuationRing.not_a_field' hm
  refine ⟨inferInstance, ⟨hnf⟩, fun q => ?_⟩
  let eRes := IsLocalRing.ResidueField.mapEquiv e
  obtain ⟨r, hr⟩ := hsurj (eRes q)
  refine ⟨r, eRes.injective ?_⟩
  have _ : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm e.symm_apply_apply
  calc eRes ((IsLocalRing.residue R).comp (algebraMap k R) r)
      = IsLocalRing.ResidueField.map e.toRingHom (IsLocalRing.residue R (algebraMap k R r)) := rfl
    _ = IsLocalRing.residue S (e (algebraMap k R r)) :=
        IsLocalRing.ResidueField.map_residue e.toRingHom (algebraMap k R r)
    _ = IsLocalRing.residue S (algebraMap k S r) := by rw [he_k r]
    _ = eRes q := hr

/-! ## Section 1: Uniform Smooth/Field Stalk Criteria for `QuadExt (Localization.Away d) g` -/

/-- Localization of `A × A` at any prime `P` containing `(1, 0)` is isomorphic to `Localization.AtPrime (P.map snd)`. -/
lemma localization_atPrime_prod_snd {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (P : Ideal (A × A)) [P.IsPrime] (h10 : (1, (0 : A)) ∈ P) :
    let P₂ : Ideal A := Ideal.map (RingHom.snd A A) P
    let _ : P₂.IsPrime := isPrime_map_snd_of_mem_one_zero P h10
    (P.IsMaximal ↔ P₂.IsMaximal) ∧
      ∃ e : Localization.AtPrime P ≃+* Localization.AtPrime P₂,
        ∀ r : k, e (algebraMap (A × A) (Localization.AtPrime P) (algebraMap k (A × A) r)) =
          algebraMap A (Localization.AtPrime P₂) (algebraMap k A r) := by
  intro P₂ _
  have hcomap := comap_snd_map_of_mem_one_zero P h10
  have hquot : ((A × A) ⧸ P) ≃+* (A ⧸ P₂) := by
    let φ : A × A →+* (A ⧸ P₂) := (Ideal.Quotient.mk P₂).comp (RingHom.snd A A)
    have hsurj : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp Prod.snd_surjective
    have hker : RingHom.ker φ = P := by
      ext ⟨x, y⟩
      rw [RingHom.mem_ker, hcomap, Ideal.mem_comap]
      change Ideal.Quotient.mk P₂ y = 0 ↔ y ∈ P₂
      exact Ideal.Quotient.eq_zero_iff_mem
    exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  constructor
  · rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact hquot.toMulEquiv.isField_congr
  · let φ : A × A →+* Localization.AtPrime P₂ := (algebraMap A (Localization.AtPrime P₂)).comp (RingHom.snd A A)
    let _ : Algebra (A × A) (Localization.AtPrime P₂) := φ.toAlgebra
    have _ : IsLocalization.AtPrime (Localization.AtPrime P₂) P := by
      refine (isLocalization_iff P.primeCompl (Localization.AtPrime P₂)).mpr ⟨?_, ?_, ?_⟩
      · rintro ⟨⟨x, y⟩, hxy⟩
        have hy : y ∈ P₂.primeCompl := fun hm => hxy (by rw [hcomap]; exact hm)
        exact IsLocalization.map_units (Localization.AtPrime P₂) ⟨y, hy⟩
      · intro z
        obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq P₂.primeCompl z
        have h0s : (0, s) ∈ P.primeCompl := fun hm => hs (by rw [hcomap] at hm; exact hm)
        refine ⟨((0, a), ⟨(0, s), h0s⟩), ?_⟩
        exact IsLocalization.mk'_spec (Localization.AtPrime P₂) a ⟨s, hs⟩
      · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
        obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.eq_iff_exists P₂.primeCompl (Localization.AtPrime P₂)).mp heq
        have h0s : (0, s) ∈ P.primeCompl := fun hm => hs (by rw [hcomap] at hm; exact hm)
        refine ⟨⟨(0, s), h0s⟩, ?_⟩
        ext
        · change (0 : A) * x₁ = 0 * x₂
          rw [zero_mul, zero_mul]
        · exact hsy
    let e : Localization.AtPrime P ≃+* Localization.AtPrime P₂ :=
      (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (Localization.AtPrime P₂)).toRingEquiv
    refine ⟨e, fun r => ?_⟩
    exact (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (Localization.AtPrime P₂)).commutes
      (algebraMap k (A × A) r)

/-- Any separable `g : k[X]` of degree `≥ 1` over algebraically closed `k` rescales `QuadExt (Away d) g`
to `Localization.Away d` of `HyperellipticAffineRing 1 gMon` for a monic separable `gMon` of degree `≥ 1`. -/
lemma quadExt_away_equiv_monic_hyper {k : Type u} [Field k] [IsAlgClosed k]
    {d g : k[X]} (hg_sep : g.Separable) (hdeg : 1 ≤ g.natDegree) :
    let A := Localization.Away d
    let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
    let B := QuadExt A (algebraMap k[X] A g)
    let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
    ∃ (gMon : k[X]), gMon.Monic ∧ gMon.Separable ∧ 1 ≤ gMon.natDegree ∧
      Nonempty (let R := HyperellipticAffineRing 1 gMon
                let S := Localization.Away (algebraMap k[X] R d)
                let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
                B ≃ₐ[k] S) := by
  intro A _ B _
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq g.leadingCoeff (by norm_num : 0 < 2)
  have hb_ne : b ≠ 0 := fun h0 => hlc_ne (by rw [← hb, h0]; norm_num)
  let gMon : k[X] := Polynomial.C g.leadingCoeff⁻¹ * g
  have hgMon_mon : gMon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  have hgMon_sep : gMon.Separable := by
    obtain ⟨u, v, huv⟩ := hg_sep
    refine ⟨Polynomial.C g.leadingCoeff * u, Polynomial.C g.leadingCoeff * v, ?_⟩
    have hderiv : Polynomial.derivative gMon = Polynomial.C g.leadingCoeff⁻¹ * Polynomial.derivative g := by
      dsimp only [gMon]
      exact Polynomial.derivative_C_mul g.leadingCoeff⁻¹ g
    rw [hderiv]
    dsimp only [gMon]
    calc Polynomial.C g.leadingCoeff * u * (Polynomial.C g.leadingCoeff⁻¹ * g) +
          Polynomial.C g.leadingCoeff * v * (Polynomial.C g.leadingCoeff⁻¹ * Polynomial.derivative g)
        = (Polynomial.C g.leadingCoeff * Polynomial.C g.leadingCoeff⁻¹) * (u * g + v * Polynomial.derivative g) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul, huv]
  have hgMon_deg : 1 ≤ gMon.natDegree := by rwa [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)]
  let ub : Aˣ := Units.map (algebraMap k A).toMonoidHom (Units.mk0 b hb_ne)
  have hg_eq : algebraMap k[X] A g = ub.1 ^ 2 * algebraMap k[X] A gMon := by
    change algebraMap k[X] A g =
      (algebraMap k[X] A (Polynomial.C b)) ^ 2 * algebraMap k[X] A (Polynomial.C g.leadingCoeff⁻¹ * g)
    rw [← map_pow, ← map_mul, ← map_pow Polynomial.C, hb, ← mul_assoc, ← map_mul Polynomial.C,
      mul_inv_cancel₀ hlc_ne, map_one Polynomial.C, one_mul]
  let _ : Algebra k (QuadExt A (algebraMap k[X] A gMon)) :=
    ((algebraMap A (QuadExt A (algebraMap k[X] A gMon))).comp (algebraMap k A)).toAlgebra
  let e1 : B ≃ₐ[k] QuadExt A (algebraMap k[X] A gMon) :=
    quadExtRescaleOfEq (k := k) (A := A)
      (h₁ := algebraMap k[X] A g) (h₂ := algebraMap k[X] A gMon) ub hg_eq
  let R := HyperellipticAffineRing 1 gMon
  let S := Localization.Away (algebraMap k[X] R d)
  let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  let e2 : QuadExt A (algebraMap k[X] A gMon) ≃ₐ[k] S := quadExtAwayEquiv gMon d
  exact ⟨gMon, hgMon_mon, hgMon_sep, hgMon_deg, ⟨e1.trans e2⟩⟩

/-- Every maximal localization of `QuadExt (Localization.Away d) g` (`g` separable nonzero, `d ≠ 0`) is a domain. -/
lemma isDomain_locAtPrime_quadExt_away {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d g : k[X]} (hd : d ≠ 0) (hg_ne : g ≠ 0) (hg_sep : g.Separable)
    (𝔪 : Ideal (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g))) [𝔪.IsMaximal] :
    IsDomain (Localization.AtPrime 𝔪) := by
  let A := Localization.Away d
  let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
  let B := QuadExt A (algebraMap k[X] A g)
  let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  by_cases hdeg : 1 ≤ g.natDegree
  · obtain ⟨gMon, hgMon_mon, hgMon_sep, hgMon_deg, ⟨eAll⟩⟩ :=
      quadExt_away_equiv_monic_hyper (d := d) hg_sep hdeg
    let R := HyperellipticAffineRing 1 gMon
    let B' := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k B' := ((algebraMap R B').comp (algebraMap k R)).toAlgebra
    let 𝔪' : Ideal B' := Ideal.map eAll.toRingEquiv.toRingHom 𝔪
    have _ : 𝔪'.IsMaximal := Ideal.map_isMaximal_of_equiv eAll.toRingEquiv
    have _ : IsDomain (Localization.AtPrime 𝔪') :=
      isDomain_locAtPrime_away_hyper h2 hgMon_mon hgMon_sep hgMon_deg hd 𝔪'
    have hpm := primeCompl_map_of_ringEquiv eAll.toRingEquiv 𝔪
    let eLoc : Localization.AtPrime 𝔪 ≃+* Localization.AtPrime 𝔪' :=
      IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪')
        eAll.toRingEquiv hpm
    exact Function.Injective.isDomain eLoc.toRingHom eLoc.injective
  · have hg0 : g.natDegree = 0 := by omega
    obtain ⟨c0, rfl⟩ := Polynomial.natDegree_eq_zero.mp hg0
    have hc0 : c0 ≠ 0 := fun h0 => hg_ne (by rw [h0, map_zero])
    let eProd : B ≃ₐ[k] A × A := quadExt_away_const_equiv_prod h2 d hc0
    obtain ⟨eP, h10⟩ := exists_algEquiv_prod_mem_one_zero eProd 𝔪
    let 𝔪P : Ideal (A × A) := Ideal.map eP.toRingEquiv.toRingHom 𝔪
    have _ : 𝔪P.IsMaximal := Ideal.map_isMaximal_of_equiv eP.toRingEquiv
    have hpm := primeCompl_map_of_ringEquiv eP.toRingEquiv 𝔪
    let eLocP : Localization.AtPrime 𝔪 ≃+* Localization.AtPrime 𝔪P :=
      IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪P)
        eP.toRingEquiv hpm
    obtain ⟨hmax_iff, eSnd, _⟩ := localization_atPrime_prod_snd (k := k) 𝔪P h10
    let 𝔪₂ : Ideal A := Ideal.map (RingHom.snd A A) 𝔪P
    have _ : 𝔪₂.IsPrime := isPrime_map_snd_of_mem_one_zero 𝔪P h10
    have _ : 𝔪₂.IsMaximal := hmax_iff.mp inferInstance
    have _ : IsDomain (Localization.AtPrime 𝔪₂) := isDomain_locAtPrime_away_poly hd 𝔪₂
    let eAll : Localization.AtPrime 𝔪 ≃+* Localization.AtPrime 𝔪₂ := eLocP.trans eSnd
    exact Function.Injective.isDomain eAll.toRingHom eAll.injective

/-- If `B ≃ₐ[k] Localization.Away d × Localization.Away d` (`d ≠ 0`), then for any maximal ideal `𝔪` of `B`,
`Localization.AtPrime 𝔪` is a DVR with surjective residue map `k ↠ k(𝔪)`. -/
lemma dvr_and_surj_residue_of_algEquiv_prod_away {k B : Type u} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] {d : k[X]} (hd : d ≠ 0)
    (eProd : let _ : Algebra k (Localization.Away d) :=
               ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
             B ≃ₐ[k] Localization.Away d × Localization.Away d)
    (𝔪 : Ideal B) [𝔪.IsMaximal] [IsDomain (Localization.AtPrime 𝔪)] :
    let _ : Algebra k (Localization.AtPrime 𝔪) :=
      ((algebraMap B (Localization.AtPrime 𝔪)).comp (algebraMap k B)).toAlgebra
    IsDomain (Localization.AtPrime 𝔪) ∧ IsDiscreteValuationRing (Localization.AtPrime 𝔪) ∧
      Function.Surjective ((IsLocalRing.residue (Localization.AtPrime 𝔪)).comp (algebraMap k (Localization.AtPrime 𝔪))) := by
  intro _
  let A := Localization.Away d
  let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
  obtain ⟨eP, h10⟩ := exists_algEquiv_prod_mem_one_zero eProd 𝔪
  let 𝔪P : Ideal (A × A) := Ideal.map eP.toRingEquiv.toRingHom 𝔪
  have _ : 𝔪P.IsMaximal := Ideal.map_isMaximal_of_equiv eP.toRingEquiv
  have hpm := primeCompl_map_of_ringEquiv eP.toRingEquiv 𝔪
  let eLocP : Localization.AtPrime 𝔪 ≃+* Localization.AtPrime 𝔪P :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪P)
      eP.toRingEquiv hpm
  obtain ⟨hmax_iff, eSnd, heSnd_k⟩ := localization_atPrime_prod_snd (k := k) 𝔪P h10
  let 𝔪₂ : Ideal A := Ideal.map (RingHom.snd A A) 𝔪P
  have _ : 𝔪₂.IsPrime := isPrime_map_snd_of_mem_one_zero 𝔪P h10
  have _ : 𝔪₂.IsMaximal := hmax_iff.mp inferInstance
  have hA := isDVR_and_surj_residue_of_loc_poly hd 𝔪₂
  have _ : IsDomain (Localization.AtPrime 𝔪₂) := hA.1
  have _ : IsDiscreteValuationRing (Localization.AtPrime 𝔪₂) := hA.2.1
  let _ : Algebra k (Localization.AtPrime 𝔪₂) :=
    ((algebraMap A (Localization.AtPrime 𝔪₂)).comp (algebraMap k A)).toAlgebra
  let eAll : Localization.AtPrime 𝔪 ≃+* Localization.AtPrime 𝔪₂ := eLocP.trans eSnd
  have heAll_k : ∀ r : k,
      eAll (algebraMap k (Localization.AtPrime 𝔪) r) = algebraMap k (Localization.AtPrime 𝔪₂) r := fun r => by
    change eSnd (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪P)
      eP.toRingEquiv hpm (algebraMap B (Localization.AtPrime 𝔪) (algebraMap k B r))) =
      algebraMap A (Localization.AtPrime 𝔪₂) (algebraMap k A r)
    rw [IsLocalization.ringEquivOfRingEquiv_eq hpm (algebraMap k B r)]
    change eSnd (algebraMap (A × A) (Localization.AtPrime 𝔪P) (eP (algebraMap k B r))) = _
    rw [eP.commutes r]
    exact heSnd_k r
  exact dvr_and_surj_residue_of_ringEquiv eAll heAll_k hA.2.2

/-- For ANY separable nonzero `g : k[X]` (degree `0` or `≥ 1`) and `d ≠ 0` over an algebraically
closed field `k` with `2 ≠ 0`, every maximal localization of `QuadExt (Localization.Away d) g` is
a DVR with surjective residue map `k ↠ k(𝔪)`. -/
lemma quadExt_loc_poly_dvr_at_maximal {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d g : k[X]} (hd : d ≠ 0) (hg_ne : g ≠ 0) (hg_sep : g.Separable)
    (𝔪 : Ideal (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g))) [𝔪.IsMaximal] :
    let A := Localization.Away d
    let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
    let B := QuadExt A (algebraMap k[X] A g)
    let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
    let _ : Algebra k (Localization.AtPrime 𝔪) := ((algebraMap B (Localization.AtPrime 𝔪)).comp (algebraMap k B)).toAlgebra
    let _ : IsDomain (Localization.AtPrime 𝔪) := isDomain_locAtPrime_quadExt_away h2 hd hg_ne hg_sep 𝔪
    IsDomain (Localization.AtPrime 𝔪) ∧ IsDiscreteValuationRing (Localization.AtPrime 𝔪) ∧
      Function.Surjective ((IsLocalRing.residue (Localization.AtPrime 𝔪)).comp (algebraMap k (Localization.AtPrime 𝔪))) := by
  intro A _ B _ _ _
  by_cases hdeg : 1 ≤ g.natDegree
  · obtain ⟨gMon, hgMon_mon, hgMon_sep, hgMon_deg, ⟨eQ⟩⟩ :=
      quadExt_away_equiv_monic_hyper (d := d) hg_sep hdeg
    let R := HyperellipticAffineRing 1 gMon
    let B' := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k B' := ((algebraMap R B').comp (algebraMap k R)).toAlgebra
    let 𝔪' : Ideal B' := Ideal.map eQ.toRingEquiv.toRingHom 𝔪
    have _ : 𝔪'.IsMaximal := Ideal.map_isMaximal_of_equiv eQ.toRingEquiv
    have h1 := isDVR_and_surj_residue_of_loc_hyper h2 hgMon_mon hgMon_sep hgMon_deg hd 𝔪'
    have hpm := primeCompl_map_of_ringEquiv eQ.toRingEquiv 𝔪
    let eLoc : Localization.AtPrime 𝔪 ≃+* Localization.AtPrime 𝔪' :=
      IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪')
        eQ.toRingEquiv hpm
    let _ : Algebra k (Localization.AtPrime 𝔪') :=
      ((algebraMap B' (Localization.AtPrime 𝔪')).comp (algebraMap k B')).toAlgebra
    have heLoc_k : ∀ r : k,
        eLoc (algebraMap k (Localization.AtPrime 𝔪) r) = algebraMap k (Localization.AtPrime 𝔪') r := fun r => by
      change IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime 𝔪) (Localization.AtPrime 𝔪')
        eQ.toRingEquiv hpm (algebraMap B (Localization.AtPrime 𝔪) (algebraMap k B r)) =
        algebraMap B' (Localization.AtPrime 𝔪') (algebraMap k B' r)
      rw [IsLocalization.ringEquivOfRingEquiv_eq hpm (algebraMap k B r)]
      exact congrArg (algebraMap B' (Localization.AtPrime 𝔪')) (eQ.commutes r)
    have _ : IsDomain (Localization.AtPrime 𝔪') := h1.1
    have _ : IsDiscreteValuationRing (Localization.AtPrime 𝔪') := h1.2.1
    exact dvr_and_surj_residue_of_ringEquiv eLoc heLoc_k h1.2.2
  · have hg0 : g.natDegree = 0 := by omega
    obtain ⟨c0, rfl⟩ := Polynomial.natDegree_eq_zero.mp hg0
    have hc0 : c0 ≠ 0 := fun h0 => hg_ne (by rw [h0, map_zero])
    let eProd : B ≃ₐ[k] A × A := quadExt_away_const_equiv_prod h2 d hc0
    exact dvr_and_surj_residue_of_algEquiv_prod_away hd eProd 𝔪

/-- If `B ≃ₐ[k] Localization.Away d × Localization.Away d` (`d ≠ 0`), then for any non-maximal prime `P`
of `B`, the maximal ideal of `Localization.AtPrime P` is `⊥`. -/
lemma nonmaximal_maxIdeal_bot_of_algEquiv_prod_away {k B : Type u} [Field k]
    [CommRing B] [Algebra k B] {d : k[X]} (hd : d ≠ 0)
    (eProd : let _ : Algebra k (Localization.Away d) :=
               ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
             B ≃ₐ[k] Localization.Away d × Localization.Away d)
    (P : Ideal B) [P.IsPrime] (hnot : ¬ P.IsMaximal) :
    IsLocalRing.maximalIdeal (Localization.AtPrime P) = ⊥ := by
  let A := Localization.Away d
  let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
  have hsubA : Submonoid.powers d ≤ nonZeroDivisors k[X] := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hd)
  have _ : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A hsubA
  have _ : IsDedekindDomain A := IsLocalization.isDedekindDomain k[X] hsubA A
  obtain ⟨eP, h10⟩ := exists_algEquiv_prod_mem_one_zero eProd P
  let PP : Ideal (A × A) := Ideal.map eP.toRingEquiv.toRingHom P
  have _ : PP.IsPrime := Ideal.map_isPrime_of_equiv eP.toRingEquiv
  have hnotP : ¬ PP.IsMaximal := fun hm =>
    hnot ((isMaximal_map_iff_of_ringEquiv eP.toRingEquiv P).mpr hm)
  have hpm := primeCompl_map_of_ringEquiv eP.toRingEquiv P
  let eLocP : Localization.AtPrime P ≃+* Localization.AtPrime PP :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime PP)
      eP.toRingEquiv hpm
  obtain ⟨hmax_iff, eSnd, _⟩ := localization_atPrime_prod_snd (k := k) PP h10
  let P₂ : Ideal A := Ideal.map (RingHom.snd A A) PP
  have hP₂_prime : P₂.IsPrime := isPrime_map_snd_of_mem_one_zero PP h10
  have _ : P₂.IsPrime := hP₂_prime
  have hP₂_bot : P₂ = ⊥ := by
    by_contra hne
    exact hnotP (hmax_iff.mpr (Ring.DimensionLEOne.maximalOfPrime hne hP₂_prime))
  have hbot2 : IsLocalRing.maximalIdeal (Localization.AtPrime P₂) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact (congrArg (Ideal.map (algebraMap A (Localization.AtPrime P₂))) hP₂_bot).trans Ideal.map_bot
  let eAll : Localization.AtPrime P ≃+* Localization.AtPrime P₂ := eLocP.trans eSnd
  have hm := map_maximalIdeal_of_ringEquiv eAll.symm
  rw [hbot2, Ideal.map_bot] at hm
  exact hm

/-- Every non-maximal prime localization of `QuadExt (Localization.Away d) g` has trivial maximal ideal
(i.e. is a field), so no generic point can be nodal. -/
lemma quadExt_loc_poly_nonmaximal_maxIdeal_bot {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d g : k[X]} (hd : d ≠ 0) (hg_ne : g ≠ 0) (hg_sep : g.Separable)
    (P : Ideal (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g))) [P.IsPrime]
    (hnot : ¬ P.IsMaximal) :
    IsLocalRing.maximalIdeal (Localization.AtPrime P) = ⊥ := by
  let A := Localization.Away d
  let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
  let B := QuadExt A (algebraMap k[X] A g)
  let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  by_cases hdeg : 1 ≤ g.natDegree
  · obtain ⟨gMon, hgMon_mon, hgMon_sep, hgMon_deg, ⟨eAll⟩⟩ :=
      quadExt_away_equiv_monic_hyper (d := d) hg_sep hdeg
    let R := HyperellipticAffineRing 1 gMon
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    have _ : IsDedekindDomain R :=
      hyperellipticAffineRing_isDedekindDomain h2 hgMon_mon hgMon_sep hgMon_deg
    have hdR_ne : algebraMap k[X] R d ≠ 0 := fun h0 => hd (by
      have h1 := congrArg (fun z => (hyperellipticEquivQuadExt 1 gMon z).fst) h0
      rw [(hyperellipticEquivQuadExt 1 gMon).commutes d, map_zero] at h1
      exact h1)
    have hsubR : Submonoid.powers (algebraMap k[X] R d) ≤ nonZeroDivisors R := by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hdR_ne)
    have _ : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hsubR
    have _ : IsDedekindDomain S := IsLocalization.isDedekindDomain R hsubR S
    have _ : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_ringEquiv eAll.toRingEquiv
    have hPbot : P = ⊥ := by
      by_contra hne
      exact hnot (Ring.DimensionLEOne.maximalOfPrime hne ‹P.IsPrime›)
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact (congrArg (Ideal.map (algebraMap B (Localization.AtPrime P))) hPbot).trans Ideal.map_bot
  · have hg0 : g.natDegree = 0 := by omega
    obtain ⟨c0, rfl⟩ := Polynomial.natDegree_eq_zero.mp hg0
    have hc0 : c0 ≠ 0 := fun h0 => hg_ne (by rw [h0, map_zero])
    let eProd : B ≃ₐ[k] A × A := quadExt_away_const_equiv_prod h2 d hc0
    exact nonmaximal_maxIdeal_bot_of_algEquiv_prod_away hd eProd P hnot

/-! ## Section 2: `AlgFiberProd` Non-Nodal Localization & Smooth/Nodal Dichotomies -/

/-- Swap isomorphism `AlgFiberProd π₁ π₂ ≃ₐ[k] AlgFiberProd π₂ π₁`. -/
def algFiberProdSwap {k D₁ D₂ E : Type u} [Field k] [CommRing D₁] [CommRing D₂] [CommRing E]
    [Algebra k D₁] [Algebra k D₂] [Algebra k E] (π₁ : D₁ →ₐ[k] E) (π₂ : D₂ →ₐ[k] E) :
    AlgFiberProd π₁ π₂ ≃ₐ[k] AlgFiberProd π₂ π₁ where
  toFun z := ⟨(z.1.2, z.1.1), z.2.symm⟩
  invFun z := ⟨(z.1.2, z.1.1), z.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- At any prime `P` of `AlgFiberProd π₁ π₂` not containing `(x, 0)` (with `π₁ x = 0`),
`Localization.AtPrime P` is isomorphic over `k` to `Localization.AtPrime P₁` of `D₁`,
with `P.IsMaximal ↔ P₁.IsMaximal`. -/
lemma algFiberProd_away_atPrime_left {k D₁ D₂ E : Type u} [Field k]
    [CommRing D₁] [CommRing D₂] [CommRing E] [Algebra k D₁] [Algebra k D₂] [Algebra k E]
    [Module.Finite k E]
    (π₁ : D₁ →ₐ[k] E) (π₂ : D₂ →ₐ[k] E) (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    (P : Ideal (AlgFiberProd π₁ π₂)) [hP : P.IsPrime]
    {x : D₁} (hx : π₁ x = 0) (hf : (⟨(x, 0), by simp [hx]⟩ : AlgFiberProd π₁ π₂) ∉ P) :
    ∃ (P₁ : Ideal D₁) (_ : P₁.IsPrime),
      (P.IsMaximal ↔ P₁.IsMaximal) ∧
      P = Ideal.comap ((RingHom.fst D₁ D₂).comp (AlgFiberProd π₁ π₂).val.toRingHom) P₁ ∧
      ∃ e : Localization.AtPrime P ≃+* Localization.AtPrime P₁,
        ∀ r : k, e (algebraMap (AlgFiberProd π₁ π₂) (Localization.AtPrime P) (algebraMap k _ r)) =
          algebraMap D₁ (Localization.AtPrime P₁) (algebraMap k D₁ r) := by
  let FP := AlgFiberProd π₁ π₂
  let f : FP := ⟨(x, 0), by change π₁ x = π₂ 0; rw [hx, map_zero]⟩
  let lift1 : D₁ → FP := fun d => ⟨(x * d, 0), by change π₁ (x * d) = π₂ 0; rw [map_mul, hx, zero_mul, map_zero]⟩
  let P₁ : Ideal D₁ :=
    { carrier := { d | lift1 d ∈ P }
      add_mem' := fun {a b} ha hb => by
        have h : lift1 (a + b) = lift1 a + lift1 b :=
          Subtype.ext (Prod.ext (mul_add x a b) (add_zero (0 : D₂)).symm)
        change lift1 (a + b) ∈ P
        rw [h]
        exact P.add_mem ha hb
      zero_mem' := by
        have h : lift1 0 = 0 := Subtype.ext (Prod.ext (mul_zero x) rfl)
        change lift1 0 ∈ P
        rw [h]
        exact P.zero_mem
      smul_mem' := fun c {a} ha => by
        have h : f * lift1 (c * a) = lift1 c * lift1 a :=
          Subtype.ext (Prod.ext
            (by change x * (x * (c * a)) = (x * c) * (x * a); ring)
            (by change (0 : D₂) * 0 = 0 * 0; rfl))
        have hmem : f * lift1 (c * a) ∈ P := by
          rw [h]
          exact P.mul_mem_left (lift1 c) ha
        change lift1 (c * a) ∈ P
        exact (hP.mem_or_mem hmem).resolve_left hf }
  have hP₁_prime : P₁.IsPrime := by
    refine ⟨fun htop => hf ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : D₁) ∈ P₁ := by rw [htop]; exact Submodule.mem_top
      have h1' : lift1 1 ∈ P := h1
      have hfeq : f = lift1 1 := Subtype.ext (Prod.ext (mul_one x).symm rfl)
      change f ∈ P
      rw [hfeq]
      exact h1'
    · have h : lift1 a * lift1 b = f * lift1 (a * b) :=
        Subtype.ext (Prod.ext
          (by change (x * a) * (x * b) = x * (x * (a * b)); ring)
          (by change (0 : D₂) * 0 = 0 * 0; rfl))
      have hmem : lift1 a * lift1 b ∈ P := by
        rw [h]
        exact P.mul_mem_left f hab
      exact hP.mem_or_mem hmem
  have _ : P₁.IsPrime := hP₁_prime
  let proj₁ : FP →+* D₁ := (RingHom.fst D₁ D₂).comp FP.val.toRingHom
  have hcomap : P = Ideal.comap proj₁ P₁ := by
    ext z
    rw [Ideal.mem_comap]
    change z ∈ P ↔ lift1 z.1.1 ∈ P
    have h : lift1 z.1.1 = f * z :=
      Subtype.ext (Prod.ext rfl (by change (0 : D₂) = 0 * z.1.2; exact (zero_mul z.1.2).symm))
    rw [h]
    exact ⟨fun hz => P.mul_mem_left f hz, fun hfz => (hP.mem_or_mem hfz).resolve_left hf⟩
  let _ : Algebra FP (D₁ × D₂) := FP.val.toAlgebra
  have _ : Module.Finite FP (D₁ × D₂) := algFiberProd_module_finite π₁ π₂ hsurj₁ hsurj₂
  let _ : Algebra FP D₁ := proj₁.toAlgebra
  have _ : Module.Finite FP D₁ := by
    let p₁ : (D₁ × D₂) →ₗ[FP] D₁ :=
      { toFun := Prod.fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_surjective p₁ Prod.fst_surjective
  have hint₁ : proj₁.IsIntegral := (Algebra.IsIntegral.of_finite FP D₁).isIntegral
  have hmax_iff : P.IsMaximal ↔ P₁.IsMaximal := by
    constructor
    · intro hmax
      exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap proj₁ hint₁ P₁ (hcomap ▸ hmax)
    · intro hmax
      rw [hcomap]; exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal proj₁ hint₁ P₁
  let φ : FP →+* Localization.AtPrime P₁ := (algebraMap D₁ (Localization.AtPrime P₁)).comp proj₁
  let _ : Algebra FP (Localization.AtPrime P₁) := φ.toAlgebra
  have _ : IsLocalization.AtPrime (Localization.AtPrime P₁) P := by
    refine (isLocalization_iff P.primeCompl (Localization.AtPrime P₁)).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hs1 : s.1.1 ∈ P₁.primeCompl := fun hm => hs (by rw [hcomap]; exact hm)
      exact IsLocalization.map_units (Localization.AtPrime P₁) ⟨s.1.1, hs1⟩
    · intro z
      obtain ⟨a₁, ⟨s₁, hs₁⟩, rfl⟩ := IsLocalization.exists_mk'_eq P₁.primeCompl z
      have hxs : lift1 s₁ ∈ P.primeCompl := hs₁
      refine ⟨(lift1 a₁, ⟨lift1 s₁, hxs⟩), ?_⟩
      change IsLocalization.mk' (Localization.AtPrime P₁) a₁ ⟨s₁, hs₁⟩ *
        algebraMap D₁ (Localization.AtPrime P₁) (x * s₁) =
        algebraMap D₁ (Localization.AtPrime P₁) (x * a₁)
      rw [map_mul, map_mul,
        mul_comm (algebraMap D₁ (Localization.AtPrime P₁) x) (algebraMap D₁ (Localization.AtPrime P₁) s₁),
        ← mul_assoc, IsLocalization.mk'_spec, mul_comm]
    · intro a b hab
      obtain ⟨⟨s₁, hs₁⟩, hsab⟩ := (IsLocalization.eq_iff_exists P₁.primeCompl (Localization.AtPrime P₁)).mp hab
      refine ⟨⟨lift1 s₁, hs₁⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (x * s₁) * a.1.1 = (x * s₁) * b.1.1
        change s₁ * a.1.1 = s₁ * b.1.1 at hsab
        rw [mul_assoc, mul_assoc, hsab]
      · change (0 : D₂) * a.1.2 = 0 * b.1.2
        rw [zero_mul, zero_mul]
  let e : Localization.AtPrime P ≃+* Localization.AtPrime P₁ :=
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (Localization.AtPrime P₁)).toRingEquiv
  refine ⟨P₁, hP₁_prime, hmax_iff, hcomap, e, fun r => ?_⟩
  exact (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (Localization.AtPrime P₁)).commutes
    (algebraMap k FP r)

/-- Symmetric right-side version of `algFiberProd_away_atPrime_left` via `algFiberProdSwap`. -/
lemma algFiberProd_away_atPrime_right {k D₁ D₂ E : Type u} [Field k]
    [CommRing D₁] [CommRing D₂] [CommRing E] [Algebra k D₁] [Algebra k D₂] [Algebra k E]
    [Module.Finite k E]
    (π₁ : D₁ →ₐ[k] E) (π₂ : D₂ →ₐ[k] E) (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    (P : Ideal (AlgFiberProd π₁ π₂)) [P.IsPrime]
    {y : D₂} (hy : π₂ y = 0) (hf : (⟨(0, y), by simp [hy]⟩ : AlgFiberProd π₁ π₂) ∉ P) :
    ∃ (P₂ : Ideal D₂) (_ : P₂.IsPrime),
      (P.IsMaximal ↔ P₂.IsMaximal) ∧
      Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime P₂) := by
  let eSw := algFiberProdSwap π₁ π₂
  let P' : Ideal (AlgFiberProd π₂ π₁) := Ideal.map eSw.toRingEquiv.toRingHom P
  have _ : P'.IsPrime := Ideal.map_isPrime_of_equiv eSw.toRingEquiv
  have hf' : (⟨(y, 0), by change π₂ y = π₁ 0; rw [hy, map_zero]⟩ : AlgFiberProd π₂ π₁) ∉ P' :=
    fun hm => hf (by
      obtain ⟨a, ha, hae⟩ := (Ideal.mem_map_iff_of_surjective eSw.toRingEquiv.toRingHom eSw.surjective).mp hm
      have hae' : eSw a = eSw ⟨(0, y), by change π₁ 0 = π₂ y; rw [map_zero, hy]⟩ := hae
      have ha_eq : a = ⟨(0, y), by change π₁ 0 = π₂ y; rw [map_zero, hy]⟩ := eSw.injective hae'
      rw [← ha_eq]
      exact ha)
  have hpm := primeCompl_map_of_ringEquiv eSw.toRingEquiv P
  let eLocSw : Localization.AtPrime P ≃+* Localization.AtPrime P' :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime P')
      eSw.toRingEquiv hpm
  obtain ⟨P₂, hP₂, hmax_iff', _, e₂, _⟩ :=
    algFiberProd_away_atPrime_left π₂ π₁ hsurj₂ hsurj₁ P' hy hf'
  have hmax_sw : P.IsMaximal ↔ P'.IsMaximal := isMaximal_map_iff_of_ringEquiv eSw.toRingEquiv P
  exact ⟨P₂, hP₂, hmax_sw.trans hmax_iff', ⟨eLocSw.trans e₂⟩⟩

/-- If `X.presheaf.stalk x ≃+* Localization.AtPrime Q` for a prime `Q` of `QuadExt (Away d) g`
with `Pmax ↔ Q.IsMaximal`, then `x` is never nodal and is smooth whenever `Pmax` holds. -/
lemma stalk_not_nodal_and_smooth_of_quadExt_loc {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d g : k[X]} (hd : d ≠ 0) (hg : g ≠ 0) (hg_sep : g.Separable)
    {X : Scheme.{u}} {x : X}
    (Q : Ideal (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g))) [Q.IsPrime]
    {Pmax : Prop} (hmax_iff : Pmax ↔ Q.IsMaximal)
    (eQ : X.presheaf.stalk x ≃+* Localization.AtPrime Q) :
    ¬ IsNodalPoint k X x ∧ (Pmax → IsSmoothPoint k X x) := by
  have hsm : Pmax → IsSmoothPoint k X x := fun hmax => by
    have _ : Q.IsMaximal := hmax_iff.mp hmax
    let A := Localization.Away d
    let _ : Algebra k A := ((algebraMap k[X] A).comp Polynomial.C).toAlgebra
    let B := QuadExt A (algebraMap k[X] A g)
    let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
    let _ : Algebra k (Localization.AtPrime Q) :=
      ((algebraMap B (Localization.AtPrime Q)).comp (algebraMap k B)).toAlgebra
    have hD := quadExt_loc_poly_dvr_at_maximal h2 hd hg hg_sep Q
    have _ : IsDomain (Localization.AtPrime Q) := hD.1
    have _ : IsDiscreteValuationRing (Localization.AtPrime Q) := hD.2.1
    exact isSmoothPoint_of_dvr_stalk eQ hD.2.2
  refine ⟨?_, hsm⟩
  by_cases hmax : Pmax
  · exact not_isNodalPoint_of_isSmoothPoint (hsm hmax)
  · have hnotQ : ¬ Q.IsMaximal := fun h => hmax (hmax_iff.mpr h)
    have hbotQ := quadExt_loc_poly_nonmaximal_maxIdeal_bot h2 hd hg hg_sep Q hnotQ
    have hm := map_maximalIdeal_of_ringEquiv eQ.symm
    rw [hbotQ, Ideal.map_bot] at hm
    exact not_isNodalPoint_of_isField_stalk hm

/-- Complete smooth/nodal stalk dichotomy for a 1-node `AlgFiberProd` of two `QuadExt (Away dᵢ) gᵢ`. -/
lemma algFiberProd1_quadExt_stalk_dichotomy {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d₁ g₁ d₂ g₂ : k[X]} (hd₁ : d₁ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₁_sep : g₁.Separable)
    (hd₂ : d₂ ≠ 0) (hg₂ : g₂ ≠ 0) (hg₂_sep : g₂.Separable)
    (π₁ : let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁)) :=
            ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁) →ₐ[k] k)
    (π₂ : let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂)) :=
            ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂) →ₐ[k] k)
    {X : Scheme.{u}} {x : X} (P : PrimeSpectrum (AlgFiberProd π₁ π₂))
    (eStalk : X.presheaf.stalk x ≃+* Localization.AtPrime P.asIdeal) :
    (P.asIdeal = nodeIdeal1 π₁ π₂ → IsNodalPoint k X x) ∧
    (P.asIdeal ≠ nodeIdeal1 π₁ π₂ →
      ¬ IsNodalPoint k X x ∧ (P.asIdeal.IsMaximal → IsSmoothPoint k X x)) := by
  let A₁ := Localization.Away d₁; let A₂ := Localization.Away d₂
  let _ : Algebra k A₁ := ((algebraMap k[X] A₁).comp Polynomial.C).toAlgebra
  let _ : Algebra k A₂ := ((algebraMap k[X] A₂).comp Polynomial.C).toAlgebra
  let D₁ := QuadExt A₁ (algebraMap k[X] A₁ g₁); let D₂ := QuadExt A₂ (algebraMap k[X] A₂ g₂)
  let _ : Algebra k D₁ := ((algebraMap A₁ D₁).comp (algebraMap k A₁)).toAlgebra
  let _ : Algebra k D₂ := ((algebraMap A₂ D₂).comp (algebraMap k A₂)).toAlgebra
  have hsurj₁ : Function.Surjective π₁ := fun r => ⟨algebraMap k D₁ r, π₁.commutes r⟩
  have hsurj₂ : Function.Surjective π₂ := fun r => ⟨algebraMap k D₂ r, π₂.commutes r⟩
  constructor
  · intro hEq
    let I₁ : Ideal D₁ := RingHom.ker π₁.toRingHom
    let I₂ : Ideal D₂ := RingHom.ker π₂.toRingHom
    have _ : I₁.IsMaximal := RingHom.ker_isMaximal_of_surjective π₁.toRingHom hsurj₁
    have _ : I₂.IsMaximal := RingHom.ker_isMaximal_of_surjective π₂.toRingHom hsurj₂
    have hD1 := quadExt_loc_poly_dvr_at_maximal h2 hd₁ hg₁ hg₁_sep I₁
    have hD2 := quadExt_loc_poly_dvr_at_maximal h2 hd₂ hg₂ hg₂_sep I₂
    have _ : IsDomain (Localization.AtPrime I₁) := hD1.1
    have _ : IsDiscreteValuationRing (Localization.AtPrime I₁) := hD1.2.1
    have _ : IsDomain (Localization.AtPrime I₂) := hD2.1
    have _ : IsDiscreteValuationRing (Localization.AtPrime I₂) := hD2.2.1
    let _ : Algebra k (Localization.AtPrime I₁) := ((algebraMap D₁ _).comp (algebraMap k D₁)).toAlgebra
    let _ : Algebra k (Localization.AtPrime I₂) := ((algebraMap D₂ _).comp (algebraMap k D₂)).toAlgebra
    let p₁ : Localization.AtPrime I₁ →+* k := IsLocalization.lift (M := I₁.primeCompl)
      (g := π₁.toRingHom) (fun s => isUnit_iff_ne_zero.mpr (fun h0 => s.2 (RingHom.mem_ker.mpr h0)))
    let p₂ : Localization.AtPrime I₂ →+* k := IsLocalization.lift (M := I₂.primeCompl)
      (g := π₂.toRingHom) (fun s => isUnit_iff_ne_zero.mpr (fun h0 => s.2 (RingHom.mem_ker.mpr h0)))
    have hker₁ : RingHom.ker p₁ = IsLocalRing.maximalIdeal (Localization.AtPrime I₁) := by
      have hsurj : Function.Surjective p₁ := fun r => ⟨algebraMap k _ r, by
        change IsLocalization.lift _ (algebraMap D₁ _ (algebraMap k D₁ r)) = r
        rw [IsLocalization.lift_eq]; exact π₁.commutes r⟩
      have _ : (RingHom.ker p₁).IsMaximal := RingHom.ker_isMaximal_of_surjective p₁ hsurj
      exact IsLocalRing.eq_maximalIdeal ‹_›
    have hker₂ : RingHom.ker p₂ = IsLocalRing.maximalIdeal (Localization.AtPrime I₂) := by
      have hsurj : Function.Surjective p₂ := fun r => ⟨algebraMap k _ r, by
        change IsLocalization.lift _ (algebraMap D₂ _ (algebraMap k D₂ r)) = r
        rw [IsLocalization.lift_eq]; exact π₂.commutes r⟩
      have _ : (RingHom.ker p₂).IsMaximal := RingHom.ker_isMaximal_of_surjective p₂ hsurj
      exact IsLocalRing.eq_maximalIdeal ‹_›
    have hsec₁ : ∀ r : k, p₁ (algebraMap k (Localization.AtPrime I₁) r) = r := fun r => by
      change IsLocalization.lift _ (algebraMap D₁ _ (algebraMap k D₁ r)) = r
      rw [IsLocalization.lift_eq]; exact π₁.commutes r
    have hsec₂ : ∀ r : k, p₂ (algebraMap k (Localization.AtPrime I₂) r) = r := fun r => by
      change IsLocalization.lift _ (algebraMap D₂ _ (algebraMap k D₂ r)) = r
      rw [IsLocalization.lift_eq]; exact π₂.commutes r
    have _ : (nodeIdeal1 π₁ π₂).IsMaximal := nodeIdeal1_isMaximal π₁ π₂
    let eEq : Localization.AtPrime P.asIdeal ≃+* Localization.AtPrime (nodeIdeal1 π₁ π₂) :=
      locAtPrimeEquivOfEq hEq
    exact isNodalPoint_of_fiberProd_stalk hker₁ hker₂ hsec₁ hsec₂
      ((eStalk.trans eEq).trans (algFiberProd1_atNode_equiv π₁ π₂))
  · intro hne
    rcases algFiberProd1_exists_away_of_ne π₁ π₂ hne with ⟨x₁, hx₁, hf₁⟩ | ⟨y₂, hy₂, hf₂⟩
    · obtain ⟨P₁, _, hmax_iff, _, e₁, _⟩ :=
        algFiberProd_away_atPrime_left π₁ π₂ hsurj₁ hsurj₂ P.asIdeal hx₁ hf₁
      exact stalk_not_nodal_and_smooth_of_quadExt_loc h2 hd₁ hg₁ hg₁_sep P₁ hmax_iff (eStalk.trans e₁)
    · obtain ⟨P₂, _, hmax_iff, ⟨e₂⟩⟩ :=
        algFiberProd_away_atPrime_right π₁ π₂ hsurj₁ hsurj₂ P.asIdeal hy₂ hf₂
      exact stalk_not_nodal_and_smooth_of_quadExt_loc h2 hd₂ hg₂ hg₂_sep P₂ hmax_iff (eStalk.trans e₂)

/-- Complete smooth/nodal stalk dichotomy for a 2-node `AlgFiberProd` of two `QuadExt (Away dᵢ) gᵢ`. -/
lemma algFiberProd2_quadExt_stalk_dichotomy {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d₁ g₁ d₂ g₂ : k[X]} (hd₁ : d₁ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₁_sep : g₁.Separable)
    (hd₂ : d₂ ≠ 0) (hg₂ : g₂ ≠ 0) (hg₂_sep : g₂.Separable)
    (π₁ : let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁)) :=
            ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁) →ₐ[k] k × k)
    (π₂ : let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂)) :=
            ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂) →ₐ[k] k × k)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    {X : Scheme.{u}} {x : X} (P : PrimeSpectrum (AlgFiberProd π₁ π₂))
    (eStalk : X.presheaf.stalk x ≃+* Localization.AtPrime P.asIdeal) :
    (∀ b : Bool, P.asIdeal = nodeIdeal2 π₁ π₂ b → IsNodalPoint k X x) ∧
    (P.asIdeal ≠ nodeIdeal2 π₁ π₂ false → P.asIdeal ≠ nodeIdeal2 π₁ π₂ true →
      ¬ IsNodalPoint k X x ∧ (P.asIdeal.IsMaximal → IsSmoothPoint k X x)) := by
  let A₁ := Localization.Away d₁; let A₂ := Localization.Away d₂
  let _ : Algebra k A₁ := ((algebraMap k[X] A₁).comp Polynomial.C).toAlgebra
  let _ : Algebra k A₂ := ((algebraMap k[X] A₂).comp Polynomial.C).toAlgebra
  let D₁ := QuadExt A₁ (algebraMap k[X] A₁ g₁); let D₂ := QuadExt A₂ (algebraMap k[X] A₂ g₂)
  let _ : Algebra k D₁ := ((algebraMap A₁ D₁).comp (algebraMap k A₁)).toAlgebra
  let _ : Algebra k D₂ := ((algebraMap A₂ D₂).comp (algebraMap k A₂)).toAlgebra
  constructor
  · intro b hEq
    let proj : k × k →+* k := if b then RingHom.snd k k else RingHom.fst k k
    let φ₁ : D₁ →+* k := proj.comp π₁.toRingHom
    let φ₂ : D₂ →+* k := proj.comp π₂.toRingHom
    let I₁ : Ideal D₁ := RingHom.ker φ₁
    let I₂ : Ideal D₂ := RingHom.ker φ₂
    have hφ₁_surj : Function.Surjective φ₁ := fun r => ⟨algebraMap k D₁ r, by cases b <;> simp [φ₁, proj]⟩
    have hφ₂_surj : Function.Surjective φ₂ := fun r => ⟨algebraMap k D₂ r, by cases b <;> simp [φ₂, proj]⟩
    have _ : I₁.IsMaximal := RingHom.ker_isMaximal_of_surjective φ₁ hφ₁_surj
    have _ : I₂.IsMaximal := RingHom.ker_isMaximal_of_surjective φ₂ hφ₂_surj
    have hD1 := quadExt_loc_poly_dvr_at_maximal h2 hd₁ hg₁ hg₁_sep I₁
    have hD2 := quadExt_loc_poly_dvr_at_maximal h2 hd₂ hg₂ hg₂_sep I₂
    have _ : IsDomain (Localization.AtPrime I₁) := hD1.1
    have _ : IsDiscreteValuationRing (Localization.AtPrime I₁) := hD1.2.1
    have _ : IsDomain (Localization.AtPrime I₂) := hD2.1
    have _ : IsDiscreteValuationRing (Localization.AtPrime I₂) := hD2.2.1
    let _ : Algebra k (Localization.AtPrime I₁) := ((algebraMap D₁ _).comp (algebraMap k D₁)).toAlgebra
    let _ : Algebra k (Localization.AtPrime I₂) := ((algebraMap D₂ _).comp (algebraMap k D₂)).toAlgebra
    let p₁ : Localization.AtPrime I₁ →+* k := IsLocalization.lift (M := I₁.primeCompl)
      (g := φ₁) (fun s => isUnit_iff_ne_zero.mpr (fun h0 => s.2 (RingHom.mem_ker.mpr h0)))
    let p₂ : Localization.AtPrime I₂ →+* k := IsLocalization.lift (M := I₂.primeCompl)
      (g := φ₂) (fun s => isUnit_iff_ne_zero.mpr (fun h0 => s.2 (RingHom.mem_ker.mpr h0)))
    have hsec₁ : ∀ r : k, p₁ (algebraMap k (Localization.AtPrime I₁) r) = r := fun r => by
      change IsLocalization.lift _ (algebraMap D₁ _ (algebraMap k D₁ r)) = r
      rw [IsLocalization.lift_eq]; cases b <;> simp [φ₁, proj]
    have hsec₂ : ∀ r : k, p₂ (algebraMap k (Localization.AtPrime I₂) r) = r := fun r => by
      change IsLocalization.lift _ (algebraMap D₂ _ (algebraMap k D₂ r)) = r
      rw [IsLocalization.lift_eq]; cases b <;> simp [φ₂, proj]
    have hker₁ : RingHom.ker p₁ = IsLocalRing.maximalIdeal (Localization.AtPrime I₁) := by
      have _ : (RingHom.ker p₁).IsMaximal := RingHom.ker_isMaximal_of_surjective p₁ (fun r => ⟨algebraMap k _ r, hsec₁ r⟩)
      exact IsLocalRing.eq_maximalIdeal ‹_›
    have hker₂ : RingHom.ker p₂ = IsLocalRing.maximalIdeal (Localization.AtPrime I₂) := by
      have _ : (RingHom.ker p₂).IsMaximal := RingHom.ker_isMaximal_of_surjective p₂ (fun r => ⟨algebraMap k _ r, hsec₂ r⟩)
      exact IsLocalRing.eq_maximalIdeal ‹_›
    have _ : (nodeIdeal2 π₁ π₂ b).IsMaximal := nodeIdeal2_isMaximal π₁ π₂ hsurj₁ hsurj₂ b
    let eEq : Localization.AtPrime P.asIdeal ≃+* Localization.AtPrime (nodeIdeal2 π₁ π₂ b) :=
      locAtPrimeEquivOfEq hEq
    exact isNodalPoint_of_fiberProd_stalk hker₁ hker₂ hsec₁ hsec₂
      ((eStalk.trans eEq).trans (algFiberProd2_atNode_equiv π₁ π₂ hsurj₁ hsurj₂ b))
  · intro hneF hneT
    rcases algFiberProd2_exists_away_of_ne π₁ π₂ hsurj₁ hsurj₂ hneF hneT with ⟨x₁, hx₁, hf₁⟩ | ⟨y₂, hy₂, hf₂⟩
    · obtain ⟨P₁, _, hmax_iff, _, e₁, _⟩ :=
        algFiberProd_away_atPrime_left π₁ π₂ hsurj₁ hsurj₂ P.asIdeal hx₁ hf₁
      exact stalk_not_nodal_and_smooth_of_quadExt_loc h2 hd₁ hg₁ hg₁_sep P₁ hmax_iff (eStalk.trans e₁)
    · obtain ⟨P₂, _, hmax_iff, ⟨e₂⟩⟩ :=
        algFiberProd_away_atPrime_right π₁ π₂ hsurj₁ hsurj₂ P.asIdeal hy₂ hf₂
      exact stalk_not_nodal_and_smooth_of_quadExt_loc h2 hd₂ hg₂ hg₂_sep P₂ hmax_iff (eStalk.trans e₂)

end SpecialFibreSmoothStalks

end SimplyBranched.Conductors.DDMM
