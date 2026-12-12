/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterTreeCover

/-!
# Generic-Fibre Chart Helpers for `ℋ`

Helper lemmas supporting `ClusterCoverGeneric`:
1. `isOpenImmersion_of_openCover_injective`: an injective morphism locally an open immersion on an
   open cover is an open immersion.
2. `isIntegrallyClosed_stalk_of_smoothCurve`: every stalk of a `SmoothCurve k` is integrally closed.
3. `hyperellipticTensorEquiv` and `hyperellipticEquivQuadSubalgebra`: base-change and `QuadExt`
   identifications of `HyperellipticAffineRing c_L f_L`.
4. `coverRingL_sm_isLoc_quadA1`: proves `coverRingL (s^{sm})` is `IsLocalization.Away` of
   `quadExtSubalgebra (p1A1Ring L)` at `∏_{r ∈ R \ singChildRoots s} (x - r)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField TensorProduct

universe u

section GenericHelpers

/-- If `f : X ⟶ Y` is injective on points and `𝒰.f i ≫ f` is an open immersion for every chart `i`
of an open cover `𝒰` of `X`, then `f` is an open immersion. -/
lemma isOpenImmersion_of_openCover_injective {X Y : Scheme.{u}} (𝒰 : X.OpenCover) (f : X ⟶ Y)
    (hloc : ∀ i, IsOpenImmersion (𝒰.f i ≫ f)) (hinj : Function.Injective f.base) :
    IsOpenImmersion f := by
  have hopen : IsOpenMap f.base := by
    intro U hU
    have hEq : f.base '' U = ⋃ i : 𝒰.I₀, (𝒰.f i ≫ f).base '' ((𝒰.f i).base ⁻¹' U) := by
      ext y; simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨x, hxU, rfl⟩
        obtain ⟨i, w, rfl⟩ := 𝒰.exists_eq x
        exact ⟨i, w, hxU, rfl⟩
      · rintro ⟨i, w, hwU, rfl⟩
        exact ⟨(𝒰.f i).base w, hwU, rfl⟩
    rw [hEq]
    exact isOpen_iUnion fun i => by
      have _ : IsOpenImmersion (𝒰.f i ≫ f) := hloc i
      exact (𝒰.f i ≫ f).isOpenEmbedding.isOpenMap _ ((𝒰.f i).continuous.isOpen_preimage U hU)
  have hemb : Topology.IsOpenEmbedding f.base :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous hinj hopen
  have _ : ∀ x : X, IsIso (f.stalkMap x) := fun x => by
    obtain ⟨i, w, rfl⟩ := 𝒰.exists_eq x
    have h_comp_iso : IsIso ((𝒰.f i ≫ f).stalkMap w) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp (hloc i)).2 w
    have _ : IsIso ((𝒰.f i).stalkMap w) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp (𝒰.map_prop i)).2 w
    have hcomp : (𝒰.f i ≫ f).stalkMap w = f.stalkMap ((𝒰.f i).base w) ≫ (𝒰.f i).stalkMap w :=
      Scheme.Hom.stalkMap_comp (𝒰.f i) f w
    have _ : IsIso (f.stalkMap ((𝒰.f i).base w) ≫ (𝒰.f i).stalkMap w) := hcomp ▸ h_comp_iso
    exact IsIso.of_isIso_comp_right (f.stalkMap ((𝒰.f i).base w)) ((𝒰.f i).stalkMap w)
  exact IsOpenImmersion.of_isIso_stalkMap f hemb

/-- Every stalk of a `SmoothCurve k` is integrally closed. -/
lemma isIntegrallyClosed_stalk_of_smoothCurve {k : Type u} [Field k] (C : SmoothCurve k)
    (x : C.toScheme) : IsIntegrallyClosed (C.toScheme.presheaf.stalk x) := by
  have _ : IsIntegral C.toScheme := SimplyBranched.smoothCurve_isIntegral C
  have hnorm : IsNormal C.toScheme := isNormal_of_smooth_over_field C.str
  let i := C.toScheme.affineCover.idx x
  let U : C.toScheme.Opens := (C.toScheme.affineCover.f i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (C.toScheme.affineCover.f i)
  have hxU : x ∈ U := C.toScheme.affineCover.covers x
  have _ : Nonempty U := ⟨⟨x, hxU⟩⟩
  have _ : IsDomain Γ(C.toScheme, U) := IsIntegral.component_integral U
  have _ : IsIntegrallyClosed Γ(C.toScheme, U) :=
    (@isNormal_iff_forall_affineOpen_normal C.toScheme _).mp hnorm ⟨U, hU⟩ ⟨⟨x, hxU⟩⟩
  let _ : Algebra Γ(C.toScheme, U) (C.toScheme.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk C.toScheme.presheaf ⟨x, hxU⟩
  have _ : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.IsPrime := (hU.primeIdealOf ⟨x, hxU⟩).isPrime
  have _ : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (C.toScheme.presheaf.stalk x) :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  exact isIntegrallyClosed_of_isLocalization (C.toScheme.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl_le_nonZeroDivisors

lemma polyEquivP1A1Ring_coe {F : Type u} [Field F] (r : F[X]) :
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

private lemma p1A1Ring_finsetProd_coe {F : Type*} [Field F] (S : Finset F) :
    ((∏ r ∈ S, (⟨ratX F, Algebra.subset_adjoin (Set.mem_singleton _)⟩ -
        algebraMap F (p1A1Ring F) r) : p1A1Ring F) : RatFunc F) =
      ∏ r ∈ S, (ratX F - ratC r) := by
  rw [SubmonoidClass.coe_finsetProd]
  exact Finset.prod_congr rfl fun _ _ => by rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap]; rfl

private lemma isIntegral_baseChangeLoc_of_isIntegral {R L' F E : Type u}
    [CommRing R] [CommRing L'] [CommRing F] [CommRing E]
    [Algebra R L'] [Algebra R F] [Algebra L' F] [IsScalarTower R L' F]
    [Algebra R E] [Algebra L' E] [Algebra F E]
    [IsScalarTower R L' E] [IsScalarTower R F E] [IsScalarTower L' F E]
    (A : Subalgebra R F) (B : Subalgebra R E)
    (hB_int : ∀ a : B, IsIntegral A a.1)
    {x : E} (hx : x ∈ subalgebraBaseChangeLoc (L := L') B) :
    IsIntegral (subalgebraBaseChangeLoc (L := L') A) x := by
  let AL := subalgebraBaseChangeLoc (L := L') A
  refine Algebra.adjoin_induction
    (fun a ha => ?_)
    (fun r => ?_)
    (fun _ _ _ _ h1 h2 => h1.add h2)
    (fun _ _ _ _ h1 h2 => h1.mul h2) hx
  · obtain ⟨q, hq_mon, hq_ev⟩ := hB_int ⟨a, ha⟩
    refine ⟨q.map (subalgebraBaseChangeLocIncl (L := L') A), hq_mon.map _, ?_⟩
    have hcomm : (algebraMap AL E).comp (subalgebraBaseChangeLocIncl (L := L') A) = algebraMap A E :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.eval₂_map, hcomm]
    exact hq_ev
  · have hr : algebraMap L' E r = algebraMap AL E (algebraMap L' AL r) := by
      change algebraMap L' E r = algebraMap F E (algebraMap L' F r)
      exact IsScalarTower.algebraMap_apply L' F E r
    rw [hr]
    exact isIntegral_algebraMap

private lemma isIntegral_mul_pow_of_isIntegral_away_commRing {R F E : Type u}
    [CommRing R] [Field F] [CommRing E]
    [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    {A A' : Subalgebra R F} (hAA' : A ≤ A') (h : A)
    (hloc : let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra; IsLocalization.Away h A')
    {x : E} (hx : ∃ p : A'[X], p.Monic ∧ Polynomial.eval₂ ((algebraMap F E).comp A'.val.toRingHom) x p = 0) :
    ∃ k : ℕ, IsIntegral A ((algebraMap F E (h : F)) ^ k * x) := by
  let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra
  have _ : IsLocalization.Away h A' := hloc
  obtain ⟨p, hp, hev⟩ := hx
  have hclear : ∃ k : ℕ, ∀ i ≤ p.natDegree, (h : F) ^ k * (p.coeff i : F) ∈ A := by
    have hcoeff : ∀ i : Fin (p.natDegree + 1), ∃ n : ℕ, (h : F) ^ n * (p.coeff i.1 : F) ∈ A := fun i => by
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := A') h (p.coeff i.1)
      refine ⟨n, ?_⟩
      have ha' : (p.coeff i.1 : F) * (h : F) ^ n = (a : F) := by
        have := congrArg (algebraMap A' F) ha
        rw [map_mul, map_pow] at this
        exact this
      rw [mul_comm, ha']
      exact a.2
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
    have hdeg_eq : q.natDegree = d := le_antisymm hdeg_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_d]
  refine ⟨q, hq_mon, ?_⟩
  have hev_q : Polynomial.aeval ((algebraMap F E (h : F)) ^ k * x) q =
      (algebraMap F E (h : F)) ^ (k * d) * Polynomial.eval₂ ((algebraMap F E).comp A'.val.toRingHom) x p := by
    dsimp only [q]
    rw [map_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.aeval_monomial, mul_pow, ← pow_mul, mul_comm k i]
    change algebraMap F E ((h : F) ^ (k * (d - i)) * (p.coeff i : F)) *
      ((algebraMap F E (h : F)) ^ (i * k) * x ^ i) =
      (algebraMap F E (h : F)) ^ (k * d) * (algebraMap F E (p.coeff i : F) * x ^ i)
    rw [map_mul, map_pow]
    have hexp : k * (d - i) + i * k = k * d := by
      rw [mul_comm i k, ← mul_add, Nat.sub_add_cancel hi_le]
    calc (algebraMap F E (h : F)) ^ (k * (d - i)) * algebraMap F E (p.coeff i : F) *
          ((algebraMap F E (h : F)) ^ (i * k) * x ^ i)
        = ((algebraMap F E (h : F)) ^ (k * (d - i)) * (algebraMap F E (h : F)) ^ (i * k)) *
          (algebraMap F E (p.coeff i : F) * x ^ i) := by ring
      _ = (algebraMap F E (h : F)) ^ (k * (d - i) + i * k) * (algebraMap F E (p.coeff i : F) * x ^ i) := by rw [pow_add]
      _ = _ := by rw [hexp]
  rw [← Polynomial.aeval_def, hev_q, hev, mul_zero]

private lemma isLocalization_away_of_integral_over_away {L' F E : Type u}
    [Field L'] [Field F] [CommRing E] [Algebra L' F] [Algebra L' E] [Algebra F E] [IsScalarTower L' F E]
    {A A' : Subalgebra L' F} (hAA' : A ≤ A') (h_s : A) (h_s_ne : (h_s : F) ≠ 0)
    (hloc_A : let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra; IsLocalization.Away h_s A')
    {B B' : Subalgebra L' E} (hBB' : B ≤ B')
    (hB_h : B) (hh_eq : (hB_h : E) = algebraMap F E h_s.1)
    (hA'_B' : ∀ a : A', algebraMap F E a.1 ∈ B')
    (hB'_int : ∀ x ∈ B', ∃ p : A'[X], p.Monic ∧ Polynomial.eval₂ ((algebraMap F E).comp A'.val.toRingHom) x p = 0)
    (hB_ic : ∀ x : E, IsIntegral A x → x ∈ B) :
    let _ : Algebra B B' := (Subalgebra.inclusion hBB').toAlgebra
    IsLocalization.Away hB_h B' := by
  intro _
  let _ : Algebra A A' := (Subalgebra.inclusion hAA').toAlgebra
  have _ : IsLocalization.Away h_s A' := hloc_A
  have hunit : IsUnit (algebraMap B B' hB_h) := by
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := A') h_s
    have hm : ((u : A') : F) * (((u⁻¹ : A'ˣ) : A') : F) = 1 := by
      have := congrArg (fun z : A' => (z : F)) u.mul_inv
      rwa [Subalgebra.coe_mul, Subalgebra.coe_one] at this
    have huF : ((u : A') : F) = (h_s : F) := congrArg Subtype.val hu
    rw [huF] at hm
    have huv : (((u⁻¹ : A'ˣ) : A') : F) = (h_s : F)⁻¹ := eq_inv_of_mul_eq_one_right hm
    have hinv_mem : algebraMap F E (h_s : F)⁻¹ ∈ B' := by
      rw [← huv]; exact hA'_B' ((u⁻¹ : A'ˣ) : A')
    let v : B' := ⟨algebraMap F E (h_s : F)⁻¹, hinv_mem⟩
    have hmul : algebraMap B B' hB_h * v = 1 := Subtype.ext (by
      change (hB_h : E) * algebraMap F E (h_s : F)⁻¹ = 1
      rw [hh_eq, ← map_mul, mul_inv_cancel₀ h_s_ne, map_one])
    exact ⟨⟨algebraMap B B' hB_h, v, hmul, by rw [mul_comm, hmul]⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact hunit.pow n
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := isIntegral_mul_pow_of_isIntegral_away_commRing hAA' h_s hloc_A (hB'_int x hx)
    have hmul_B : (hB_h : E) ^ k * x ∈ B := by rw [hh_eq]; exact hB_ic _ hk
    refine ⟨(⟨(hB_h : E) ^ k * x, hmul_B⟩, ⟨hB_h ^ k, k, rfl⟩), Subtype.ext ?_⟩
    change x * ((hB_h ^ k : B) : E) = (hB_h : E) ^ k * x
    rw [Subalgebra.coe_pow, mul_comm]
  · intro a b hab
    refine ⟨1, ?_⟩
    have hEq : a = b := Subtype.ext (congrArg (fun z : B' => (z : E)) hab)
    rw [hEq]

/-- Abstract base-change ring isomorphism `HyperellipticAffineRing c f ⊗[K'] L' ≃+* HyperellipticAffineRing c_L f_L`
over opaque fields `K'`, `L'`. -/
def hyperellipticTensorEquivAux {K' L' : Type u} [Field K'] [Field L'] [Algebra K' L']
    (c : K') (f : K'[X]) :
    (HyperellipticAffineRing c f ⊗[K'] L') ≃+*
      HyperellipticAffineRing (algebraMap K' L' c) (f.map (algebraMap K' L')) := by
  let cL := algebraMap K' L' c
  let fL := f.map (algebraMap K' L')
  let baseL : K'[X] →+* HyperellipticAffineRing cL fL :=
    (algebraMap L'[X] (HyperellipticAffineRing cL fL)).comp (Polynomial.mapRingHom (algebraMap K' L'))
  let _ : Algebra K'[X] (HyperellipticAffineRing cL fL) := baseL.toAlgebra
  let _ : Algebra K' (HyperellipticAffineRing cL fL) :=
    ((algebraMap L' (HyperellipticAffineRing cL fL)).comp (algebraMap K' L')).toAlgebra
  have _ : IsScalarTower K' L' (HyperellipticAffineRing cL fL) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hy_sq : hyperellipticY cL fL ^ 2 = algebraMap K'[X] (HyperellipticAffineRing cL fL) (Polynomial.C c * f) := by
    rw [hyperellipticY_sq]; change _ = algebraMap L'[X] _ ((Polynomial.C c * f).map (algebraMap K' L'))
    rw [Polynomial.map_mul, Polynomial.map_C]
  let toL : HyperellipticAffineRing c f →ₐ[K'] HyperellipticAffineRing cL fL :=
    { toRingHom := (hyperellipticLift c f (hyperellipticY cL fL) hy_sq).toRingHom
      commutes' := fun a => by
        change (hyperellipticLift c f (hyperellipticY cL fL) hy_sq) (algebraMap K'[X] _ (Polynomial.C a)) = _
        rw [AlgHom.commutes]
        change algebraMap L'[X] (HyperellipticAffineRing cL fL) ((Polynomial.C a).map (algebraMap K' L')) = _
        rw [Polynomial.map_C]; rfl }
  let fwd : (HyperellipticAffineRing c f ⊗[K'] L') →ₐ[K'] HyperellipticAffineRing cL fL :=
    Algebra.TensorProduct.lift toL ((Algebra.ofId L' (HyperellipticAffineRing cL fL)).restrictScalars K')
      (fun _ _ => Commute.all _ _)
  let polyLToTensor : L'[X] →+* (HyperellipticAffineRing c f ⊗[K'] L') :=
    Polynomial.eval₂RingHom (Algebra.TensorProduct.includeRight (R := K') (A := HyperellipticAffineRing c f) (B := L')).toRingHom
      (hyperellipticX c f ⊗ₜ[K'] (1 : L'))
  have hpolyL_C : ∀ a : L', polyLToTensor (Polynomial.C a) = (1 : HyperellipticAffineRing c f) ⊗ₜ[K'] a :=
    fun a => Polynomial.eval₂_C _ _
  have hpolyL_X : polyLToTensor Polynomial.X = hyperellipticX c f ⊗ₜ[K'] (1 : L') :=
    Polynomial.eval₂_X _ _
  have hpolyL_add : ∀ p q : L'[X], polyLToTensor (p + q) = polyLToTensor p + polyLToTensor q :=
    polyLToTensor.map_add'
  have hpolyL_mul : ∀ p q : L'[X], polyLToTensor (p * q) = polyLToTensor p * polyLToTensor q :=
    polyLToTensor.map_mul'
  have hpolyL_pow : ∀ (p : L'[X]) (n : ℕ), polyLToTensor (p ^ n) = polyLToTensor p ^ n := fun p n => by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact polyLToTensor.map_one'
    | succ k ih => rw [pow_succ, pow_succ, hpolyL_mul, ih]
  have hpoly_map : ∀ q : K'[X], polyLToTensor (q.map (algebraMap K' L')) =
      (algebraMap K'[X] (HyperellipticAffineRing c f) q) ⊗ₜ[K'] (1 : L') := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [Polynomial.map_add, hpolyL_add, map_add, TensorProduct.add_tmul, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, hpolyL_mul, hpolyL_pow,
        hpolyL_C, hpolyL_X, map_mul, map_pow]
      have h1 : (1 : HyperellipticAffineRing c f) ⊗ₜ[K'] algebraMap K' L' a =
          algebraMap K' (HyperellipticAffineRing c f) a ⊗ₜ[K'] (1 : L') := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rw [h1]
      have hpow : (hyperellipticX c f ⊗ₜ[K'] (1 : L')) ^ n = (hyperellipticX c f ^ n) ⊗ₜ[K'] (1 : L') := by
        induction n with
        | zero => rfl
        | succ m ih => rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [hpow, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl
  let algLX : Algebra L'[X] (HyperellipticAffineRing c f ⊗[K'] L') :=
    polyLToTensor.toAlgebra' fun r x => mul_comm (polyLToTensor r) x
  let _ : Algebra L'[X] (HyperellipticAffineRing c f ⊗[K'] L') := algLX
  have hy_t_sq : (hyperellipticY c f ⊗ₜ[K'] (1 : L')) ^ 2 =
      @algebraMap L'[X] (HyperellipticAffineRing c f ⊗[K'] L') _ _ algLX (Polynomial.C cL * fL) := by
    have hcf : Polynomial.C cL * fL = (Polynomial.C c * f).map (algebraMap K' L') := by
      rw [Polynomial.map_mul, Polynomial.map_C]
    change (hyperellipticY c f ⊗ₜ[K'] (1 : L')) ^ 2 = polyLToTensor (Polynomial.C cL * fL)
    rw [hcf, hpoly_map, sq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← sq, hyperellipticY_sq]
  let bwd : HyperellipticAffineRing cL fL →+* (HyperellipticAffineRing c f ⊗[K'] L') :=
    (hyperellipticLift cL fL (hyperellipticY c f ⊗ₜ[K'] (1 : L')) hy_t_sq).toRingHom
  have hfwd_add : ∀ u v, fwd (u + v) = fwd u + fwd v := fwd.toRingHom.map_add'
  have hfwd_mul : ∀ u v, fwd (u * v) = fwd u * fwd v := fwd.toRingHom.map_mul'
  have hfwd_pow : ∀ u (n : ℕ), fwd (u ^ n) = fwd u ^ n := fun u n => by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact fwd.toRingHom.map_one'
    | succ m ih => rw [pow_succ, pow_succ, hfwd_mul, ih]
  have htoL_add : ∀ u v, toL (u + v) = toL u + toL v := toL.toRingHom.map_add'
  have htoL_mul : ∀ u v, toL (u * v) = toL u * toL v := toL.toRingHom.map_mul'
  have hbwd_add : ∀ u v, bwd (u + v) = bwd u + bwd v := bwd.map_add'
  have hbwd_mul : ∀ u v, bwd (u * v) = bwd u * bwd v := bwd.map_mul'
  refine RingEquiv.ofRingHom fwd.toRingHom bwd ?_ ?_
  · ext x
    obtain ⟨p, q, rfl⟩ : ∃ p q : L'[X], x = algebraMap L'[X] _ p + algebraMap L'[X] _ q * hyperellipticY cL fL :=
      ⟨(hyperellipticEquivQuadExt cL fL x).fst, (hyperellipticEquivQuadExt cL fL x).snd,
        ((hyperellipticEquivQuadExt cL fL).symm_apply_apply x).symm⟩
    change fwd (bwd (algebraMap L'[X] _ p + algebraMap L'[X] _ q * hyperellipticY cL fL)) = _
    rw [hbwd_add, hbwd_mul, hfwd_add, hfwd_mul]
    have hpoly_fwd : ∀ r : L'[X], fwd (bwd (algebraMap L'[X] _ r)) = algebraMap L'[X] _ r := fun r => by
      rw [show bwd (algebraMap L'[X] _ r) = polyLToTensor r from (hyperellipticLift cL fL _ _).commutes r]
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [hpolyL_add, hfwd_add, map_add, ha, hb]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, hpolyL_mul, hpolyL_pow,
          hpolyL_C, hpolyL_X, hfwd_mul, hfwd_pow, map_mul, map_pow]
        have h1 : fwd ((1 : HyperellipticAffineRing c f) ⊗ₜ[K'] a) = algebraMap L' _ a := by
          dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
        have h2 : fwd (hyperellipticX c f ⊗ₜ[K'] (1 : L')) = hyperellipticX cL fL := by
          dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
          change (hyperellipticLift c f (hyperellipticY cL fL) hy_sq) (algebraMap K'[X] _ Polynomial.X) = _
          rw [AlgHom.commutes]
          change algebraMap L'[X] (HyperellipticAffineRing cL fL) (Polynomial.X.map (algebraMap K' L')) = _
          rw [Polynomial.map_X]; rfl
        rw [h1, h2]; rfl
    have hy_fwd : fwd (bwd (hyperellipticY cL fL)) = hyperellipticY cL fL := by
      have h1 : bwd (hyperellipticY cL fL) = hyperellipticY c f ⊗ₜ[K'] 1 := hyperellipticLift_Y cL fL _ _
      rw [h1]; dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      exact hyperellipticLift_Y c f (hyperellipticY cL fL) hy_sq
    rw [hpoly_fwd p, hpoly_fwd q, hy_fwd]; rfl
  · apply RingHom.ext; intro z
    change bwd (fwd z) = z
    induction z using TensorProduct.inductionOn with
    | tmul x a =>
      rw [show x ⊗ₜ[K'] a = (x ⊗ₜ[K'] (1 : L')) * ((1 : HyperellipticAffineRing c f) ⊗ₜ[K'] a) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], hfwd_mul, hbwd_mul]
      have hx : bwd (fwd (x ⊗ₜ[K'] (1 : L'))) = x ⊗ₜ[K'] (1 : L') := by
        have hfwd : fwd (x ⊗ₜ[K'] (1 : L')) = toL x := by
          dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rw [hfwd]
        obtain ⟨p, q, rfl⟩ : ∃ p q : K'[X], x = algebraMap K'[X] _ p + algebraMap K'[X] _ q * hyperellipticY c f :=
          ⟨(hyperellipticEquivQuadExt c f x).fst, (hyperellipticEquivQuadExt c f x).snd,
            ((hyperellipticEquivQuadExt c f).symm_apply_apply x).symm⟩
        rw [htoL_add, htoL_mul, hbwd_add, hbwd_mul, TensorProduct.add_tmul]
        have hp : bwd (toL (algebraMap K'[X] _ p)) = algebraMap K'[X] _ p ⊗ₜ[K'] 1 := by
          have h1 : toL (algebraMap K'[X] _ p) = algebraMap L'[X] _ (p.map (algebraMap K' L')) :=
            (hyperellipticLift c f (hyperellipticY cL fL) hy_sq).commutes p
          rw [h1, show bwd (algebraMap L'[X] _ (p.map (algebraMap K' L'))) = polyLToTensor (p.map (algebraMap K' L')) from
            (hyperellipticLift cL fL _ _).commutes (p.map (algebraMap K' L'))]
          exact hpoly_map p
        have hq : bwd (toL (algebraMap K'[X] _ q)) = algebraMap K'[X] _ q ⊗ₜ[K'] 1 := by
          have h1 : toL (algebraMap K'[X] _ q) = algebraMap L'[X] _ (q.map (algebraMap K' L')) :=
            (hyperellipticLift c f (hyperellipticY cL fL) hy_sq).commutes q
          rw [h1, show bwd (algebraMap L'[X] _ (q.map (algebraMap K' L'))) = polyLToTensor (q.map (algebraMap K' L')) from
            (hyperellipticLift cL fL _ _).commutes (q.map (algebraMap K' L'))]
          exact hpoly_map q
        have hy : bwd (toL (hyperellipticY c f)) = hyperellipticY c f ⊗ₜ[K'] 1 := by
          have h1 : toL (hyperellipticY c f) = hyperellipticY cL fL :=
            hyperellipticLift_Y c f (hyperellipticY cL fL) hy_sq
          rw [h1]; exact hyperellipticLift_Y cL fL (hyperellipticY c f ⊗ₜ[K'] 1) hy_t_sq
        rw [hp, hq, hy, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have ha : bwd (fwd ((1 : HyperellipticAffineRing c f) ⊗ₜ[K'] a)) =
          (1 : HyperellipticAffineRing c f) ⊗ₜ[K'] a := by
        have hfwd : fwd ((1 : HyperellipticAffineRing c f) ⊗ₜ[K'] a) = algebraMap L' _ a := by
          dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
        have hC : algebraMap L' (HyperellipticAffineRing cL fL) a =
            algebraMap L'[X] (HyperellipticAffineRing cL fL) (Polynomial.C a) := rfl
        rw [hfwd, hC, show bwd (algebraMap L'[X] _ (Polynomial.C a)) = polyLToTensor (Polynomial.C a) from
          (hyperellipticLift cL fL _ _).commutes (Polynomial.C a), hpolyL_C]
      rw [hx, ha]
    | add x y hx hy => rw [hfwd_add, hbwd_add, hx, hy]

@[simp] lemma hyperellipticTensorEquivAux_tmul_one {K' L' : Type u} [Field K'] [Field L'] [Algebra K' L']
    (c : K') (f : K'[X]) (q : K'[X]) :
    hyperellipticTensorEquivAux (L' := L') c f
        ((algebraMap K'[X] (HyperellipticAffineRing c f) q) ⊗ₜ[K'] (1 : L')) =
      algebraMap L'[X] (HyperellipticAffineRing (algebraMap K' L' c) (f.map (algebraMap K' L')))
        (q.map (algebraMap K' L')) := by
  let cL := algebraMap K' L' c
  let fL := f.map (algebraMap K' L')
  let baseL : K'[X] →+* HyperellipticAffineRing cL fL :=
    (algebraMap L'[X] (HyperellipticAffineRing cL fL)).comp (Polynomial.mapRingHom (algebraMap K' L'))
  let _ : Algebra K'[X] (HyperellipticAffineRing cL fL) := baseL.toAlgebra
  let _ : Algebra K' (HyperellipticAffineRing cL fL) :=
    ((algebraMap L' (HyperellipticAffineRing cL fL)).comp (algebraMap K' L')).toAlgebra
  have _ : IsScalarTower K' L' (HyperellipticAffineRing cL fL) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hy_sq : hyperellipticY cL fL ^ 2 = algebraMap K'[X] (HyperellipticAffineRing cL fL) (Polynomial.C c * f) := by
    rw [hyperellipticY_sq]; change _ = algebraMap L'[X] _ ((Polynomial.C c * f).map (algebraMap K' L'))
    rw [Polynomial.map_mul, Polynomial.map_C]
  dsimp only [hyperellipticTensorEquivAux]
  rw [RingEquiv.ofRingHom_apply]
  change Algebra.TensorProduct.lift _ _ _ ((algebraMap K'[X] _ q) ⊗ₜ[K'] (1 : L')) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  exact AlgHom.commutes (hyperellipticLift c f (hyperellipticY cL fL) hy_sq) q

@[simp] lemma hyperellipticTensorEquivAux_one_tmul {K' L' : Type u} [Field K'] [Field L'] [Algebra K' L']
    (c : K') (f : K'[X]) (a : L') :
    hyperellipticTensorEquivAux (L' := L') c f ((1 : HyperellipticAffineRing c f) ⊗ₜ[K'] a) =
      algebraMap L' (HyperellipticAffineRing (algebraMap K' L' c) (f.map (algebraMap K' L'))) a := by
  let cL := algebraMap K' L' c
  let fL := f.map (algebraMap K' L')
  let _ : Algebra K' (HyperellipticAffineRing cL fL) :=
    ((algebraMap L' (HyperellipticAffineRing cL fL)).comp (algebraMap K' L')).toAlgebra
  have _ : IsScalarTower K' L' (HyperellipticAffineRing cL fL) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  dsimp only [hyperellipticTensorEquivAux]
  rw [RingEquiv.ofRingHom_apply]
  change Algebra.TensorProduct.lift _ _ _ ((1 : HyperellipticAffineRing c f) ⊗ₜ[K'] a) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl

@[simp] lemma hyperellipticTensorEquivAux_Y_tmul_one {K' L' : Type u} [Field K'] [Field L'] [Algebra K' L']
    (c : K') (f : K'[X]) :
    hyperellipticTensorEquivAux (L' := L') c f (hyperellipticY c f ⊗ₜ[K'] (1 : L')) =
      hyperellipticY (algebraMap K' L' c) (f.map (algebraMap K' L')) := by
  let cL := algebraMap K' L' c
  let fL := f.map (algebraMap K' L')
  let baseL : K'[X] →+* HyperellipticAffineRing cL fL :=
    (algebraMap L'[X] (HyperellipticAffineRing cL fL)).comp (Polynomial.mapRingHom (algebraMap K' L'))
  let _ : Algebra K'[X] (HyperellipticAffineRing cL fL) := baseL.toAlgebra
  let _ : Algebra K' (HyperellipticAffineRing cL fL) :=
    ((algebraMap L' (HyperellipticAffineRing cL fL)).comp (algebraMap K' L')).toAlgebra
  have _ : IsScalarTower K' L' (HyperellipticAffineRing cL fL) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hy_sq : hyperellipticY cL fL ^ 2 = algebraMap K'[X] (HyperellipticAffineRing cL fL) (Polynomial.C c * f) := by
    rw [hyperellipticY_sq]; change _ = algebraMap L'[X] _ ((Polynomial.C c * f).map (algebraMap K' L'))
    rw [Polynomial.map_mul, Polynomial.map_C]
  dsimp only [hyperellipticTensorEquivAux]
  rw [RingEquiv.ofRingHom_apply]
  change Algebra.TensorProduct.lift _ _ _ (hyperellipticY c f ⊗ₜ[K'] (1 : L')) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  exact hyperellipticLift_Y c f (hyperellipticY cL fL) hy_sq

@[simp] lemma hyperellipticTensorEquivAux_add_mul_Y_tmul_one {K' L' : Type u}
    [Field K'] [Field L'] [Algebra K' L'] (c : K') (f : K'[X]) (p q : K'[X]) :
    hyperellipticTensorEquivAux (L' := L') c f
        ((algebraMap K'[X] (HyperellipticAffineRing c f) p +
          algebraMap K'[X] (HyperellipticAffineRing c f) q * hyperellipticY c f) ⊗ₜ[K'] (1 : L')) =
      algebraMap L'[X] (HyperellipticAffineRing (algebraMap K' L' c) (f.map (algebraMap K' L')))
        (p.map (algebraMap K' L')) +
      algebraMap L'[X] (HyperellipticAffineRing (algebraMap K' L' c) (f.map (algebraMap K' L')))
        (q.map (algebraMap K' L')) *
        hyperellipticY (algebraMap K' L' c) (f.map (algebraMap K' L')) := by
  rw [TensorProduct.add_tmul, (hyperellipticTensorEquivAux (L' := L') c f).map_add,
    hyperellipticTensorEquivAux_tmul_one,
    show (algebraMap K'[X] (HyperellipticAffineRing c f) q * hyperellipticY c f) ⊗ₜ[K'] (1 : L') =
      (algebraMap K'[X] (HyperellipticAffineRing c f) q ⊗ₜ[K'] (1 : L')) *
        (hyperellipticY c f ⊗ₜ[K'] (1 : L')) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one],
    (hyperellipticTensorEquivAux (L' := L') c f).map_mul,
    hyperellipticTensorEquivAux_tmul_one, hyperellipticTensorEquivAux_Y_tmul_one]

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  (c : K) (f : K[X])

/-- Base-change ring isomorphism `HyperellipticAffineRing c f ⊗[K] L ≃+* HyperellipticAffineRing c_L f_L`. -/
def hyperellipticTensorEquiv :
    (HyperellipticAffineRing c f ⊗[K] L) ≃+*
      HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L)) :=
  hyperellipticTensorEquivAux (L' := L) c f

omit [FiniteDimensional K L] in
lemma fRat_mem_p1A1Ring :
    fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈ p1A1Ring L := by
  rw [fRat_eq_algebraMap, ← polyEquivP1A1Ring_coe]
  exact (polyEquivP1A1Ring L _).2

/-- Ring isomorphism `HyperellipticAffineRing c_L f_L ≃+* quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring c f)`. -/
def hyperellipticEquivQuadSubalgebra :
    HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L)) ≃+*
      quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f) := by
  have hf_eq : polyEquivP1A1Ring L (Polynomial.C (algebraMap K L c) * f.map (algebraMap K L)) =
      ⟨fRat (algebraMap K L c) (f.map (algebraMap K L)), fRat_mem_p1A1Ring (L := L) c f⟩ := by
    apply Subtype.ext
    change ((polyEquivP1A1Ring L (Polynomial.C (algebraMap K L c) * f.map (algebraMap K L)) :
        p1A1Ring L) : RatFunc L) = fRat (algebraMap K L c) (f.map (algebraMap K L))
    rw [polyEquivP1A1Ring_coe, fRat_eq_algebraMap]
  exact (hyperellipticEquivQuadExt (algebraMap K L c) (f.map (algebraMap K L))).toRingEquiv.trans
    ((quadExtEquiv (polyEquivP1A1Ring L).toRingEquiv _).trans
      ((quadExtCongr hf_eq).trans (quadExtEquivSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f))))

private lemma isIntegral_quadExt_of_mem_div {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    {h : F} {A : Subalgebra R F} {g : F} (hg_ne : g ≠ 0) (hsq : g ^ 2 * h ∈ A)
    {x : QuadExt F h} (h1 : x.fst ∈ A) (h2 : x.snd / g ∈ A) :
    IsIntegral A x := by
  let a0 : A := ⟨x.fst, h1⟩
  let b : A := ⟨x.snd / g, h2⟩
  let d : A := ⟨g ^ 2 * h, hsq⟩
  refine ⟨(Polynomial.X - Polynomial.C a0) ^ 2 - Polynomial.C (b ^ 2 * d), ?_, ?_⟩
  · refine ((Polynomial.monic_X_sub_C a0).pow 2).sub_of_left ?_
    rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [sq]
    apply QuadExt.ext
    · change (x.fst - x.fst) * (x.fst - x.fst) + h * (x.snd - 0) * (x.snd - 0) -
        ((x.snd / g) ^ 2 * (g ^ 2 * h)) = 0
      field_simp [hg_ne]; ring
    · change (x.fst - x.fst) * (x.snd - 0) + (x.snd - 0) * (x.fst - x.fst) - 0 = 0
      ring

private lemma quadExtSubalgebra_le_baseChangeLoc_quadCover {R L' F : Type u}
    [CommRing R] [Field L'] [Field F]
    [Algebra R L'] [Algebra R F] [Algebra L' F] [IsScalarTower R L' F]
    {h : F} {A0 : Subalgebra L' F} (hh0 : h ∈ A0)
    {A : Subalgebra R F} {B : Subalgebra R (QuadExt F h)}
    (ϖ : R) (hlocL : IsLocalization.Away ϖ L') (hϖ_ne : algebraMap R L' ϖ ≠ 0)
    (β : L')
    (hA0_le : A0 ≤ subalgebraBaseChangeLoc (L := L') A)
    (hB_mem : ∀ z : QuadExt F h, z.fst ∈ A → z.snd / (algebraMap L' F β)⁻¹ ∈ A → z ∈ B) :
    quadExtSubalgebra A0 hh0 ≤ subalgebraBaseChangeLoc (L := L') B := by
  intro x hx
  let AL := subalgebraBaseChangeLoc (L := L') A
  let _ : Algebra A AL := (subalgebraBaseChangeLocIncl (L := L') A).toAlgebra
  have _ : IsLocalization.Away (algebraMap R A ϖ) AL :=
    isLocalization_away_subalgebraBaseChangeLoc hlocL A
  have h1 : x.fst ∈ AL := hA0_le hx.1
  have h2 : x.snd / (algebraMap L' F β)⁻¹ ∈ AL := by
    rw [div_inv_eq_mul]
    exact mul_mem (hA0_le hx.2) (AL.algebraMap_mem β)
  obtain ⟨n₁, a₁, ha₁⟩ := IsLocalization.Away.surj (S := AL) (algebraMap R A ϖ) ⟨x.fst, h1⟩
  obtain ⟨n₂, a₂, ha₂⟩ := IsLocalization.Away.surj (S := AL)
    (algebraMap R A ϖ) ⟨x.snd / (algebraMap L' F β)⁻¹, h2⟩
  have hmul_in : (algebraMap R (QuadExt F h) ϖ) ^ (n₁ + n₂) * x ∈ B := by
    have hϖ_pow : (algebraMap R (QuadExt F h) ϖ) ^ (n₁ + n₂) * x =
        ⟨(algebraMap R F ϖ) ^ (n₁ + n₂) * x.fst, (algebraMap R F ϖ) ^ (n₁ + n₂) * x.snd⟩ := by
      have h0 : algebraMap R (QuadExt F h) ϖ = algebraMap F (QuadExt F h) (algebraMap R F ϖ) :=
        IsScalarTower.algebraMap_apply R F (QuadExt F h) ϖ
      rw [h0, ← map_pow]
      apply QuadExt.ext
      · rw [quadExt_mul_fst, quadExt_algebraMap_fst, quadExt_algebraMap_snd, mul_zero, zero_mul, add_zero]
      · rw [quadExt_mul_snd, quadExt_algebraMap_fst, quadExt_algebraMap_snd, zero_mul, add_zero]
    rw [hϖ_pow]
    refine hB_mem _ ?_ ?_
    · have ha1' : x.fst * (algebraMap R F ϖ) ^ n₁ = a₁.1 := by
        have := congrArg Subtype.val ha₁
        rwa [Subalgebra.coe_mul, Subalgebra.coe_pow] at this
      change (algebraMap R F ϖ) ^ (n₁ + n₂) * x.fst ∈ A
      rw [pow_add, mul_comm ((algebraMap R F ϖ) ^ n₁), mul_assoc,
        mul_comm ((algebraMap R F ϖ) ^ n₁), ha1']
      exact mul_mem (pow_mem (A.algebraMap_mem ϖ) n₂) a₁.2
    · have ha2' : (x.snd / (algebraMap L' F β)⁻¹) * (algebraMap R F ϖ) ^ n₂ = a₂.1 := by
        have := congrArg Subtype.val ha₂
        rwa [Subalgebra.coe_mul, Subalgebra.coe_pow] at this
      change ((algebraMap R F ϖ) ^ (n₁ + n₂) * x.snd) / (algebraMap L' F β)⁻¹ ∈ A
      rw [mul_div_assoc, pow_add, mul_assoc, mul_comm ((algebraMap R F ϖ) ^ n₂), ha2']
      exact mul_mem (pow_mem (A.algebraMap_mem ϖ) n₁) a₂.2
  have hx_eq : x = algebraMap L' (QuadExt F h) (((algebraMap R L' ϖ) ^ (n₁ + n₂))⁻¹) *
      ((algebraMap R (QuadExt F h) ϖ) ^ (n₁ + n₂) * x) := by
    have hu : algebraMap L' (QuadExt F h) (((algebraMap R L' ϖ) ^ (n₁ + n₂))⁻¹) *
        (algebraMap R (QuadExt F h) ϖ) ^ (n₁ + n₂) = 1 := by
      rw [IsScalarTower.algebraMap_apply R L' (QuadExt F h) ϖ,
        ← map_pow (algebraMap L' (QuadExt F h)), ← map_mul,
        inv_mul_cancel₀ (pow_ne_zero _ hϖ_ne), map_one]
    rw [← mul_assoc, hu, one_mul]
  rw [hx_eq]
  exact mul_mem ((subalgebraBaseChangeLoc (L := L') B).algebraMap_mem _)
    (le_subalgebraBaseChangeLoc B hmul_in)

private lemma quadA1_le_coverRingL_sm {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : ProperCluster L f) :
    quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f) ≤
      subalgebraBaseChangeLoc (L := L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
          (Sum.inr (Sum.inl s))) :=
  quadExtSubalgebra_le_baseChangeLoc_quadCover
    (fRat_mem_p1A1Ring (L := L) c f)
    (A := ringSm ϖ hϖ f s)
    (B := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
    ϖ (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ)
    (fun h0 => hϖ.ne_zero (Subtype.ext h0))
    (S.β s)
    (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s)
    (fun _ h1 h2 => ⟨h1, h2⟩)

private lemma chartRingL_sm_le_coverRingL_sm {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : ProperCluster L f) (a : chartRingL ϖ hϖ f hR2 (Sum.inr (Sum.inl s))) :
    algebraMap (RatFunc L) (CoverAmbientField L c f) a.1 ∈
      subalgebraBaseChangeLoc (L := L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
          (Sum.inr (Sum.inl s))) := by
  let B_cover := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))
  exact Algebra.adjoin_induction
    (fun y hy => le_subalgebraBaseChangeLoc B_cover
      (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (Sum.inr (Sum.inl s)) ⟨y, hy⟩).2)
    (fun r => (subalgebraBaseChangeLoc (L := L) B_cover).algebraMap_mem r)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) a.2

private lemma isIntegral_baseChangeLoc_quadCover {R L' F : Type u}
    [CommRing R] [Field L'] [Field F]
    [Algebra R L'] [Algebra R F] [Algebra L' F] [IsScalarTower R L' F]
    {h : F} (A : Subalgebra R F) (B : Subalgebra R (QuadExt F h))
    {g : F} (hg_ne : g ≠ 0) (hsq : g ^ 2 * h ∈ A)
    (hB_mem : ∀ a : B, a.1.fst ∈ A ∧ a.1.snd / g ∈ A)
    {x : QuadExt F h} (hx : x ∈ subalgebraBaseChangeLoc (L := L') B) :
    ∃ p : (subalgebraBaseChangeLoc (L := L') A)[X], p.Monic ∧
      Polynomial.eval₂ ((algebraMap F (QuadExt F h)).comp (subalgebraBaseChangeLoc (L := L') A).val.toRingHom) x p = 0 := by
  let AL := subalgebraBaseChangeLoc (L := L') A
  let _ : Algebra AL (QuadExt F h) := ((algebraMap F (QuadExt F h)).comp AL.val.toRingHom).toAlgebra
  change IsIntegral AL x
  refine Algebra.adjoin_induction
    (fun a ha => ?_)
    (fun r => ?_)
    (fun _ _ _ _ h1 h2 => h1.add h2)
    (fun _ _ _ _ h1 h2 => h1.mul h2) hx
  · have hm := hB_mem ⟨a, ha⟩
    let a0 : AL := ⟨a.fst, le_subalgebraBaseChangeLoc A hm.1⟩
    let b : AL := ⟨a.snd / g, le_subalgebraBaseChangeLoc A hm.2⟩
    let d : AL := ⟨g ^ 2 * h, le_subalgebraBaseChangeLoc A hsq⟩
    refine ⟨(Polynomial.X - Polynomial.C a0) ^ 2 - Polynomial.C (b ^ 2 * d), ?_, ?_⟩
    · refine ((Polynomial.monic_X_sub_C a0).pow 2).sub_of_left ?_
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [sq]
      apply QuadExt.ext
      · change (a.fst - a.fst) * (a.fst - a.fst) + h * (a.snd - 0) * (a.snd - 0) -
          ((a.snd / g) ^ 2 * (g ^ 2 * h)) = 0
        field_simp [hg_ne]; ring
      · change (a.fst - a.fst) * (a.snd - 0) + (a.snd - 0) * (a.fst - a.fst) - 0 = 0
        ring
  · have hr : algebraMap L' (QuadExt F h) r = algebraMap AL (QuadExt F h) (algebraMap L' AL r) :=
      IsScalarTower.algebraMap_apply L' F (QuadExt F h) r
    rw [hr]
    exact isIntegral_algebraMap

private lemma coverRingSm_sq_mem_chartRing {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : ProperCluster L f) :
    (ratC (S.β s))⁻¹ ^ 2 * fRat (algebraMap K L c) (f.map (algebraMap K L)) ∈
      chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) := by
  change _ ∈ ringSm ϖ hϖ f s
  rw [coverRingSm_sq_eq (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s]
  exact mul_mem (ringSmPre_le_ringSm ϖ hϖ f s (singPolySm_mem_ringSmPre ϖ hϖ f s))
    (ringSmPre_le_ringSm ϖ hϖ f s (denomSm_mem_ringSmPre ϖ hϖ f s))

private lemma coverRing_sm_mem_components {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : ProperCluster L f)
    (a : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (Sum.inr (Sum.inl s))) :
    a.1.fst ∈ chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) ∧
    a.1.snd / (ratC (S.β s))⁻¹ ∈ chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) :=
  ⟨a.2.1, a.2.2⟩

private lemma isLocalization_away_quadCover_baseChangeLoc {R L' F : Type u}
    [CommRing R] [Field L'] [Field F]
    [Algebra R L'] [Algebra R F] [Algebra L' F] [IsScalarTower R L' F]
    {h : F} {A₀ : Subalgebra L' F} (A : Subalgebra R F)
    (hAA' : A₀ ≤ subalgebraBaseChangeLoc (L := L') A) (h_s : A₀) (h_s_ne : (h_s : F) ≠ 0)
    (hloc_A : let _ : Algebra A₀ (subalgebraBaseChangeLoc (L := L') A) := (Subalgebra.inclusion hAA').toAlgebra;
      IsLocalization.Away h_s (subalgebraBaseChangeLoc (L := L') A))
    {B₀ : Subalgebra L' (QuadExt F h)} (B : Subalgebra R (QuadExt F h))
    (hBB' : B₀ ≤ subalgebraBaseChangeLoc (L := L') B)
    (hB_h : B₀) (hh_eq : (hB_h : QuadExt F h) = algebraMap F (QuadExt F h) h_s.1)
    (hA'_B' : ∀ a : subalgebraBaseChangeLoc (L := L') A,
      algebraMap F (QuadExt F h) a.1 ∈ subalgebraBaseChangeLoc (L := L') B)
    {g : F} (hg_ne : g ≠ 0) (hsq : g ^ 2 * h ∈ A)
    (hB_mem : ∀ a : B, a.1.fst ∈ A ∧ a.1.snd / g ∈ A)
    (hB_ic : ∀ x : QuadExt F h, IsIntegral A₀ x → x ∈ B₀) :
    let _ : Algebra B₀ (subalgebraBaseChangeLoc (L := L') B) := (Subalgebra.inclusion hBB').toAlgebra
    IsLocalization.Away hB_h (subalgebraBaseChangeLoc (L := L') B) :=
  isLocalization_away_of_integral_over_away hAA' h_s h_s_ne hloc_A hBB' hB_h hh_eq hA'_B'
    (fun _ hx => isIntegral_baseChangeLoc_quadCover A B hg_ne hsq hB_mem hx) hB_ic

private lemma coverRingL_sm_isLoc_quadA1_aux {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : ProperCluster L f) :
    let B_A1 : Subalgebra L (CoverAmbientField L c f) := quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)
    let hA1 : B_A1 := ⟨algebraMap (RatFunc L) (CoverAmbientField L c f)
        (∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s, (ratX L - ratC r)),
      prod_mem fun r _ => sub_mem (Algebra.subset_adjoin (Set.mem_singleton _)) ((p1A1Ring L).algebraMap_mem r),
      zero_mem _⟩
    let B' := subalgebraBaseChangeLoc (L := L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
    let _ : Algebra B_A1 B' :=
      (Subalgebra.inclusion (quadA1_le_coverRingL_sm (p := p) c f ϖ hϖ hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 s)).toAlgebra
    IsLocalization.Away hA1 B' := by
  intro B_A1 hA1 B' _
  have hf_deg : 1 ≤ f.natDegree := by have := polyRootSetIn_card L hf_sep hf_splits; omega
  let h_s : p1A1Ring L := ∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s,
    (⟨ratX L, Algebra.subset_adjoin (Set.mem_singleton _)⟩ - algebraMap L (p1A1Ring L) r)
  have h_s_coe : (h_s : RatFunc L) =
      ∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s, (ratX L - ratC r) :=
    p1A1Ring_finsetProd_coe _
  have h_s_ne : (h_s : RatFunc L) ≠ 0 := by
    rw [h_s_coe]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => ratX_sub_ratC_ne_zero r
  have hh_eq : (hA1 : CoverAmbientField L c f) =
      algebraMap (RatFunc L) (CoverAmbientField L c f) h_s.1 :=
    congrArg (algebraMap (RatFunc L) (CoverAmbientField L c f)) h_s_coe.symm
  exact isLocalization_away_quadCover_baseChangeLoc
    (R := normRingOfIntegers L) (L' := L) (F := RatFunc L)
    (h := fRat (algebraMap K L c) (f.map (algebraMap K L)))
    (A₀ := p1A1Ring L)
    (chartRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s)))
    (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 s) h_s h_s_ne (chartRingL_sm_isLoc_p1A1Ring ϖ hϖ f hR2 s)
    (B₀ := B_A1)
    (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
    (quadA1_le_coverRingL_sm (p := p) c f ϖ hϖ hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 s)
    hA1 hh_eq
    (chartRingL_sm_le_coverRingL_sm (p := p) c f ϖ hϖ hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 s)
    (inv_ne_zero ((_root_.map_ne_zero _).mpr (S.β_ne s)))
    (coverRingSm_sq_mem_chartRing c f ϖ hϖ S hf_mon hf_sep hf_splits hR2 s)
    (coverRing_sm_mem_components c f ϖ hϖ hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 s)
    (fun x hx => mem_quadExt_p1A1Ring_of_isIntegral (p := p) c f hp hc hf_mon hf_sep hf_deg x hx)

/-- Every `x ∈ quadExtSubalgebra (p1A1Ring L)` lies in `coverRingL (s^{sm})` and `coverRingL (s^{sm})`
is `IsLocalization.Away` of `quadExtSubalgebra (p1A1Ring L)` at `∏_{r ∈ R \ singChildRoots s} (x - r)`. -/
lemma coverRingL_sm_isLoc_quadA1 {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [IsDiscreteValuationRing (normRingOfIntegers L)]
    (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
    (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (s : ProperCluster L f) :
    let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
    let DHL := (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL
    let B_A1 : Subalgebra L (CoverAmbientField L c f) := quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)
    let hA1 : B_A1 := ⟨algebraMap (RatFunc L) (CoverAmbientField L c f)
        (∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s, (ratX L - ratC r)),
      prod_mem fun r _ => sub_mem (Algebra.subset_adjoin (Set.mem_singleton _)) ((p1A1Ring L).algebraMap_mem r),
      zero_mem _⟩
    ∃ hle : B_A1 ≤ DHL.A (Sum.inr (Sum.inl s)),
      let _ : Algebra B_A1 (DHL.A (Sum.inr (Sum.inl s))) := (Subalgebra.inclusion hle).toAlgebra
      IsLocalization.Away hA1 (DHL.A (Sum.inr (Sum.inl s))) :=
  ⟨quadA1_le_coverRingL_sm (p := p) c f ϖ hϖ hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 s,
    coverRingL_sm_isLoc_quadA1_aux (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s⟩

end GenericHelpers

end SimplyBranched.Conductors.DDMM
