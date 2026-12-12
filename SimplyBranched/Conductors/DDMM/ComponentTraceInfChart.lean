/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ComponentTraceAlg
public import StacksFrontier.AlgebraicGeometry.UnitsBoundaryValuations.FreeRank

/-!
# Infinity Affine Chart of a Smooth Hyperelliptic Curve

Constructs `ctHyperellipticInfPoly f` and proves `exists_hyperellipticInfChart`:
given `IsHyperellipticAffineModel π c f` with `(2 : k) ≠ 0`, the preimage `π⁻¹(InfOpen)` is
isomorphic over `InfSpecIso k` to `Spec (HyperellipticAffineRing c (ctHyperellipticInfPoly f))`,
with infinity coordinate `W` restricting on the overlap to `Y · U^d` (`d = (f.natDegree + 1) / 2`).
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-- The reversed polynomial `f_∞(U) = U^{2d} · f(U⁻¹)` where `d = (f.natDegree + 1) / 2`. -/
def ctHyperellipticInfPoly {k : Type u} [Field k] (f : Polynomial k) : Polynomial k :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (f.coeff i) * Polynomial.X ^ (2 * ((f.natDegree + 1) / 2) - i)

lemma ctHyperellipticInfPoly_eval_zero_of_even {k : Type u} [Field k] {f : Polynomial k}
    (hf : f.Monic) (heven : Even f.natDegree) : (ctHyperellipticInfPoly f).eval 0 = 1 := by
  obtain ⟨d, hd⟩ := heven
  have h2d : 2 * ((f.natDegree + 1) / 2) = f.natDegree := by omega
  rw [ctHyperellipticInfPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single f.natDegree]
  · simp [h2d, hf.coeff_natDegree]
  · intro i hi hne; rw [Finset.mem_range] at hi
    simp [zero_pow (by omega : 2 * ((f.natDegree + 1) / 2) - i ≠ 0)]
  · intro hmem; exact absurd (Finset.self_mem_range_succ _) hmem

lemma ctHyperellipticInfPoly_eq_X_mul_of_odd {k : Type u} [Field k] {f : Polynomial k}
    (hf : f.Monic) (hodd : Odd f.natDegree) :
    ∃ h : Polynomial k, ctHyperellipticInfPoly f = Polynomial.X * h ∧ h.eval 0 = 1 := by
  obtain ⟨d, hd⟩ := hodd
  have h2d : 2 * ((f.natDegree + 1) / 2) = f.natDegree + 1 := by omega
  let h : Polynomial k := ∑ i ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (f.coeff i) * Polynomial.X ^ (f.natDegree - i)
  refine ⟨h, ?_, ?_⟩
  · rw [ctHyperellipticInfPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show 2 * ((f.natDegree + 1) / 2) - i = (f.natDegree - i) + 1 by omega, pow_succ]; ring
  · rw [Polynomial.eval_finsetSum, Finset.sum_eq_single f.natDegree]
    · simp [hf.coeff_natDegree]
    · intro i hi hne; rw [Finset.mem_range] at hi
      simp [zero_pow (by omega : f.natDegree - i ≠ 0)]
    · intro hmem; exact absurd (Finset.self_mem_range_succ _) hmem

/-- Reversal helper: for `a * b = 1` in a `k`-algebra and `p.natDegree ≤ K`, constructs `p'` with
`aeval b p' = aeval a p * b^K` and `p' = 0 → p = 0`. -/
lemma exists_revPoly_mul_pow {k : Type u} [Field k] {A : Type*} [CommRing A] [Algebra k A]
    {a b : A} (hab : a * b = 1) (p : Polynomial k) (K : ℕ) (hK : p.natDegree ≤ K) :
    ∃ p' : Polynomial k,
      Polynomial.aeval b p' = Polynomial.aeval a p * b ^ K ∧ (p' = 0 → p = 0) := by
  let p' : Polynomial k := ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i) * Polynomial.X ^ (K - i)
  refine ⟨p', ?_, fun hp'0 => ?_⟩
  · rw [map_sum, Polynomial.aeval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
    rw [mul_assoc]; congr 1
    have hsplit : b ^ K = b ^ i * b ^ (K - i) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hsplit, ← mul_assoc, ← mul_pow, hab, one_pow, one_mul]
  · ext i
    by_cases hi : i < p.natDegree + 1
    · have hc : p'.coeff (K - i) = p.coeff i := by
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j hj hne; rw [Finset.mem_range] at hj
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
        · intro hm; exact absurd (Finset.mem_range.mpr hi) hm
      rw [hp'0, Polynomial.coeff_zero] at hc; exact hc.symm
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma aeval_ctHyperellipticInfPoly_eq {k : Type u} [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (f : Polynomial k) {x u : A} (hxu : x * u = 1) :
    Polynomial.aeval u (ctHyperellipticInfPoly f) =
      Polynomial.aeval x f * u ^ (2 * ((f.natDegree + 1) / 2)) := by
  rw [ctHyperellipticInfPoly, map_sum, Polynomial.aeval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
  rw [mul_assoc]; congr 1
  have hsplit : u ^ (2 * ((f.natDegree + 1) / 2)) =
      u ^ i * u ^ (2 * ((f.natDegree + 1) / 2) - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hsplit, ← mul_assoc, ← mul_pow, hxu, one_pow, one_mul]

private lemma X_dvd_of_X_sq_dvd_sq_mul_infPoly {k : Type u} [Field k] {f : Polynomial k}
    (hf : f.Monic) {q : Polynomial k} (hdvd : Polynomial.X ^ 2 ∣ q ^ 2 * ctHyperellipticInfPoly f) :
    Polynomial.X ∣ q := by
  rw [Polynomial.X_dvd_iff]
  rcases Nat.even_or_odd f.natDegree with he | ho
  · obtain ⟨r, hr⟩ := hdvd
    have hev := congrArg (Polynomial.eval 0) hr
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      ctHyperellipticInfPoly_eval_zero_of_even hf he, mul_one, zero_pow (by decide : 2 ≠ 0),
      zero_mul] at hev
    exact (Polynomial.coeff_zero_eq_eval_zero q).trans (eq_zero_of_pow_eq_zero hev)
  · obtain ⟨h, hh, hh0⟩ := ctHyperellipticInfPoly_eq_X_mul_of_odd hf ho
    obtain ⟨r, hr⟩ := hdvd; rw [hh] at hr
    have hcancel : q ^ 2 * h = Polynomial.X * r :=
      mul_left_cancel₀ Polynomial.X_ne_zero (by linear_combination hr)
    have hev := congrArg (Polynomial.eval 0) hcancel
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hh0,
      mul_one, zero_mul] at hev
    exact (Polynomial.coeff_zero_eq_eval_zero q).trans (eq_zero_of_pow_eq_zero hev)

/-- An element of `B[u⁻¹]` integral over a normal domain `B` lies in `B`. -/
lemma mem_range_of_isIntegral_away {B B_loc : Type u} [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] [CommRing B_loc] [Algebra B B_loc] {u : B} (hu : u ≠ 0)
    [IsLocalization.Away u B_loc] {z : B_loc} (hz : IsIntegral B z) :
    ∃ w : B, algebraMap B B_loc w = z := by
  let K := FractionRing B
  let toK : B_loc →ₐ[B] K := IsLocalization.Away.liftAlgHom (f := Algebra.ofId B K) u
    (IsLocalization.map_units K ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩)
  have htoK_inj : Function.Injective toK := by
    intro a b hab
    obtain ⟨⟨a', sa⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) a
    obtain ⟨⟨b', sb⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) b
    have ha : toK (IsLocalization.mk' B_loc a' sa) *
        algebraMap B K sa.1 = algebraMap B K a' := by
      rw [← AlgHom.commutes toK, ← map_mul, IsLocalization.mk'_spec]; exact AlgHom.commutes toK a'
    have hb : toK (IsLocalization.mk' B_loc b' sb) *
        algebraMap B K sb.1 = algebraMap B K b' := by
      rw [← AlgHom.commutes toK, ← map_mul, IsLocalization.mk'_spec]; exact AlgHom.commutes toK b'
    have hmul : algebraMap B K (sb.1 * a') = algebraMap B K (sa.1 * b') := by
      rw [map_mul, map_mul, ← ha, ← hb, hab]; ring
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap B B_loc) (IsFractionRing.injective B K hmul)
  obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hz.map toK)
  exact ⟨w, htoK_inj (by rw [AlgHom.commutes, hw])⟩

private lemma poly_dvd_of_mul_eq_algebraMap {k : Type u} [Field k] {B : Type u} [CommRing B]
    [IsDomain B] [Algebra (Polynomial k) B] (hinj : Function.Injective (algebraMap (Polynomial k) B))
    {z : B} (hz : IsIntegral (Polynomial k) z) {q p : Polynomial k} (hq : q ≠ 0)
    (heq : algebraMap (Polynomial k) B q * z = algebraMap (Polynomial k) B p) : q ∣ p := by
  let K := FractionRing (Polynomial k)
  let L := FractionRing B
  let φ : K →+* L := IsFractionRing.map (K := K) (L := L) (j := algebraMap (Polynomial k) B) hinj
  have hφ_alg : ∀ a : Polynomial k, φ (algebraMap (Polynomial k) K a) =
      algebraMap B L (algebraMap (Polynomial k) B a) := fun a => IsLocalization.map_eq _ a
  have hqK : algebraMap (Polynomial k) K q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) K)).mpr hq
  have hqL : algebraMap B L (algebraMap (Polynomial k) B q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr ((map_ne_zero_iff _ hinj).mpr hq)
  let x : K := algebraMap (Polynomial k) K p / algebraMap (Polynomial k) K q
  have hφx : φ x = algebraMap B L z := by
    rw [map_div₀, hφ_alg p, hφ_alg q, ← heq, map_mul, mul_div_cancel_left₀ _ hqL]
  have hx_int : IsIntegral (Polynomial k) x := by
    obtain ⟨P, hP_monic, hP_eval⟩ := hz
    refine ⟨P, hP_monic, φ.injective ?_⟩
    have hcomp : φ.comp (algebraMap (Polynomial k) K) =
        (algebraMap B L).comp (algebraMap (Polynomial k) B) := RingHom.ext hφ_alg
    rw [map_zero, Polynomial.hom_eval₂, hcomp, hφx, ← Polynomial.hom_eval₂, hP_eval, map_zero]
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp inferInstance hx_int
  exact ⟨r, IsFractionRing.injective (Polynomial k) K (by rw [map_mul, hr, mul_div_cancel₀ _ hqK])⟩

/-- Scalar compatibility on a chart `U ≅ Spec k[X]` over `Spec k`. -/
lemma chart_C_eq_str_res {k : Type u} [Field k] {C : SmoothCurve k}
    (π : CurveCover k C (projectiveLine k)) {U : (projectiveLine k).toScheme.Opens}
    (eU : U.toScheme ≅ Spec (.of k[X]))
    (heU : eU.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      U.ι ≫ (projectiveLine k).str) (a : k) :
    ((Scheme.ΓSpecIso (.of k[X])).inv ≫ eU.hom.appTop ≫ U.topIso.hom ≫ π.toHom.app U)
      (Polynomial.C a) =
      C.toScheme.presheaf.map (homOfLE le_top).op
        (C.str.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) := by
  have hc := congrArg (fun g => (Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ U.topIso.hom ≫
    π.toHom.app U) heU
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at hc
  rw [← Category.assoc (Scheme.ΓSpecIso (.of k)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k k[X])),
    Category.assoc] at hc
  have hU : U.ι.appTop ≫ U.topIso.hom =
      (projectiveLine k).toScheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    rw [Scheme.Opens.ι_appTop]
    change (projectiveLine k).toScheme.presheaf.map _ ≫
      (projectiveLine k).toScheme.presheaf.map _ = _
    rw [← Functor.map_comp]; rfl
  have hnat : (projectiveLine k).toScheme.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫
      π.toHom.app U = π.toHom.appTop ≫ C.toScheme.presheaf.map (homOfLE le_top).op :=
    π.toHom.naturality (homOfLE (le_top : U ≤ ⊤)).op
  rw [← Category.assoc U.ι.appTop, hU, hnat,
    ← Category.assoc (projectiveLine k).str.appTop, ← Scheme.Hom.comp_appTop, π.over] at hc
  exact congrArg (fun φ => φ.hom a) hc

/-- **Infinity affine chart of a smooth hyperelliptic curve.** -/
theorem exists_hyperellipticInfChart {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {C : SmoothCurve k} (π : CurveCover k C (projectiveLine k)) (c : k) (f : Polynomial k)
    (hmodel : IsHyperellipticAffineModel π c f) :
    let U0 : (projectiveLine k).toScheme.Opens := A1Open (Spec (.of k))
    let U1 : (projectiveLine k).toScheme.Opens := InfOpen (Spec (.of k))
    let V0 := π.toHom ⁻¹ᵁ U0
    let V1 := π.toHom ⁻¹ᵁ U1
    ∃ (e0 : V0.toScheme ≅ Spec (.of (HyperellipticAffineRing c f)))
      (e1 : V1.toScheme ≅ Spec (.of (HyperellipticAffineRing c (ctHyperellipticInfPoly f)))),
      (e0.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap (Polynomial k) (HyperellipticAffineRing c f))) =
        π.toHom.resLE U0 V0 le_rfl ≫ (A1SpecIso k).hom) ∧
      (e1.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap (Polynomial k) (HyperellipticAffineRing c (ctHyperellipticInfPoly f)))) =
        π.toHom.resLE U1 V1 le_rfl ≫ (InfSpecIso k).hom) ∧
      (C.toScheme.presheaf.map (homOfLE (inf_le_right : V0 ⊓ V1 ≤ V1)).op
          (V1.topIso.hom (e1.hom.appTop
            ((Scheme.ΓSpecIso (.of (HyperellipticAffineRing c (ctHyperellipticInfPoly f)))).inv
              (hyperellipticY c (ctHyperellipticInfPoly f))))) =
        C.toScheme.presheaf.map (homOfLE (inf_le_left : V0 ⊓ V1 ≤ V0)).op
          (V0.topIso.hom (e0.hom.appTop
            ((Scheme.ΓSpecIso (.of (HyperellipticAffineRing c f))).inv (hyperellipticY c f)))) *
        (C.toScheme.presheaf.map (homOfLE (inf_le_right : V0 ⊓ V1 ≤ V1)).op
          (π.toHom.app U1 (InfCoord k))) ^ ((f.natDegree + 1) / 2)) := by
  intro U0 U1 V0 V1
  obtain ⟨hc, hf_monic, -, -, ⟨⟨e0, he0⟩⟩⟩ := hmodel
  have hU0aff : IsAffineOpen U0 := isAffineOpen_A1Open k
  have hU1aff : IsAffineOpen U1 := isAffineOpen_InfOpen k
  have haff_hom : IsAffineHom π.toHom := @IsFinite.toIsAffineHom _ _ π.toHom π.finite
  have hV0aff : IsAffineOpen V0 := @IsAffineHom.isAffine_preimage _ _ π.toHom haff_hom U0 hU0aff
  have hV1aff : IsAffineOpen V1 := @IsAffineHom.isAffine_preimage _ _ π.toHom haff_hom U1 hU1aff
  have hU01_sup : U0 ⊔ U1 = ⊤ := A1Open_sup_InfOpen_eq_top k
  have _ : Nonempty V1 := by
    have hnot := (notMem_A1Open_iff_eq_infinity (K := k) (Ω := k) (infinityPoint k).1
      (by rw [(infinityPoint k).2]; exact (Spec.map_id _).symm)).mpr
      (by rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, Spec.map_id, Category.id_comp])
    have huniv : (infinityPoint k).1.base (SimplyBranched.Padic.specFieldPoint k) ∈ U0 ⊔ U1 := by
      rw [hU01_sup]; trivial
    obtain ⟨x, hx⟩ := Surjective.surj (f := π.toHom)
      ((infinityPoint k).1.base (SimplyBranched.Padic.specFieldPoint k))
    exact ⟨⟨x, show π.toHom.base x ∈ U1 by
      rw [hx]; exact (TopologicalSpace.Opens.mem_sup.mp huniv).resolve_left hnot⟩⟩
  have _ : Nonempty V0 := by
    obtain ⟨p0⟩ : Nonempty (Spec (.of k[X])) := inferInstance
    obtain ⟨x, hx⟩ := Surjective.surj (f := π.toHom) (((A1SpecIso k).inv ≫ U0.ι).base p0)
    exact ⟨⟨x, show π.toHom.base x ∈ U0 by rw [hx]; exact ((A1SpecIso k).inv.base p0).2⟩⟩
  have _ : Nonempty (V0 ⊓ V1 : C.toScheme.Opens) := by
    obtain ⟨⟨z0, hz0⟩⟩ := ‹Nonempty V0›
    obtain ⟨⟨z1, hz1⟩⟩ := ‹Nonempty V1›
    obtain ⟨z, hz⟩ := PreirreducibleSpace.isPreirreducible_univ (X := C.toScheme) V0 V1 V0.2 V1.2
      ⟨z0, trivial, hz0⟩ ⟨z1, trivial, hz1⟩
    exact ⟨⟨z, hz.2⟩⟩
  have hint_C : IsIntegral C.toScheme := SimplyBranched.smoothCurve_isIntegral C
  have hnorm_C : IsNormal C.toScheme := isNormal_of_smooth_over_field C.str
  have _ : IsDomain Γ(C.toScheme, V0) := @IsIntegral.component_integral C.toScheme hint_C V0 ‹Nonempty V0›
  have _ : IsDomain Γ(C.toScheme, V1) := @IsIntegral.component_integral C.toScheme hint_C V1 ‹Nonempty V1›
  have _ : IsDomain Γ(C.toScheme, V0 ⊓ V1) :=
    @IsIntegral.component_integral C.toScheme hint_C (V0 ⊓ V1) ‹Nonempty (V0 ⊓ V1 : C.toScheme.Opens)›
  have _ : IsIntegrallyClosed Γ(C.toScheme, V1) :=
    (@isNormal_iff_forall_affineOpen_normal C.toScheme hint_C).mp hnorm_C ⟨V1, hV1aff⟩ ‹Nonempty V1›
  let B0 := Γ(C.toScheme, V0); let B1 := Γ(C.toScheme, V1); let B01 := Γ(C.toScheme, V0 ⊓ V1)
  let R0 := HyperellipticAffineRing c f
  let fInf := ctHyperellipticInfPoly f
  let R1 := HyperellipticAffineRing c fInf
  let d := (f.natDegree + 1) / 2
  let eR0 : R0 ≃+* B0 :=
    ((Scheme.ΓSpecIso (.of R0)).symm ≪≫ schemeIsoAppTop e0 ≪≫ V0.topIso).commRingCatIsoToRingEquiv
  let _ : Algebra k[X] B0 :=
    ((Scheme.ΓSpecIso (.of k[X])).inv ≫ (A1SpecIso k).hom.appTop ≫ U0.topIso.hom ≫
      π.toHom.app U0).hom.toAlgebra
  let _ : Algebra k[X] B1 :=
    ((Scheme.ΓSpecIso (.of k[X])).inv ≫ (InfSpecIso k).hom.appTop ≫ U1.topIso.hom ≫
      π.toHom.app U1).hom.toAlgebra
  let _ : Algebra k B1 := ((algebraMap k[X] B1).comp Polynomial.C).toAlgebra
  have _ : IsScalarTower k k[X] B1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let x0 : B0 := π.toHom.app U0 (A1Coord k)
  let u1 : B1 := π.toHom.app U1 (InfCoord k)
  let y0 : B0 := eR0 (hyperellipticY c f)
  have hx0_eq : algebraMap k[X] B0 Polynomial.X = x0 := rfl
  have hu1_eq : algebraMap k[X] B1 Polynomial.X = u1 := rfl
  have heR0_alg : ∀ p : k[X], eR0 (algebraMap k[X] R0 p) = algebraMap k[X] B0 p := fun p => by
    let eA1 : ↑U0 ≅ Spec (.of k[X]) := A1SpecIso k
    let e0' : ↑V0 ≅ Spec (.of R0) := e0
    have he0' : e0'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] R0)) =
        π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom := he0
    have hcomp := congrArg (fun g => (Scheme.ΓSpecIso (.of k[X])).inv ≫ g.appTop ≫ V0.topIso.hom) he0'
    simp only [Scheme.Hom.comp_appTop, Category.assoc] at hcomp
    have htop0 : (π.toHom.resLE U0 V0 le_rfl).appTop ≫ V0.topIso.hom =
        U0.topIso.hom ≫ π.toHom.app U0 := by
      rw [opens_topIso_hom_appTop_eq le_rfl (π.toHom.resLE U0 V0 le_rfl)
        (Scheme.Hom.resLE_comp_ι π.toHom le_rfl), Scheme.Hom.appLE_eq_app]
    rw [← Category.assoc (Scheme.ΓSpecIso (.of k[X])).inv,
      ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k[X] R0)),
      Category.assoc, htop0] at hcomp
    exact congrArg (fun φ => φ.hom p) hcomp
  let eR0Alg : R0 ≃ₐ[k[X]] B0 := AlgEquiv.ofRingEquiv (f := eR0) heR0_alg
  have hy0_sq : y0 ^ 2 = algebraMap k[X] B0 (Polynomial.C c * f) := by
    change eR0Alg (hyperellipticY c f) ^ 2 = _
    rw [← map_pow, hyperellipticY_sq, AlgEquiv.commutes]
  have hbo0 : V0 ⊓ V1 = C.toScheme.basicOpen x0 :=
    (congrArg (π.toHom ⁻¹ᵁ ·) (A1Open_inf_InfOpen_eq_basicOpen_A1Coord k :
      U0 ⊓ U1 = (projectiveLine k).toScheme.basicOpen (A1Coord k))).trans
      (Scheme.preimage_basicOpen π.toHom (A1Coord k))
  have hbo1 : V0 ⊓ V1 = C.toScheme.basicOpen u1 :=
    (congrArg (π.toHom ⁻¹ᵁ ·) (A1Open_inf_InfOpen_eq_basicOpen_InfCoord k :
      U0 ⊓ U1 = (projectiveLine k).toScheme.basicOpen (InfCoord k))).trans
      (Scheme.preimage_basicOpen π.toHom (InfCoord k))
  let res0 : B0 →+* B01 := (C.toScheme.presheaf.map (homOfLE (inf_le_left : V0 ⊓ V1 ≤ V0)).op).hom
  let res1 : B1 →+* B01 := (C.toScheme.presheaf.map (homOfLE (inf_le_right : V0 ⊓ V1 ≤ V1)).op).hom
  let _ : Algebra B0 B01 := res0.toAlgebra
  let _ : Algebra B1 B01 := res1.toAlgebra
  let _ : Algebra k B01 := (res1.comp (algebraMap k B1)).toAlgebra
  have _ : IsScalarTower k B1 B01 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsLocalization.Away x0 B01 :=
    hV0aff.isLocalization_of_eq_basicOpen x0 (homOfLE (inf_le_left : V0 ⊓ V1 ≤ V0)) hbo0
  have _ : IsLocalization.Away u1 B01 :=
    hV1aff.isLocalization_of_eq_basicOpen u1 (homOfLE (inf_le_right : V0 ⊓ V1 ≤ V1)) hbo1
  have hxu : res0 x0 * res1 u1 = 1 := by
    have hP1 : (projectiveLine k).toScheme.presheaf.map
          (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op (A1Coord k) *
        (projectiveLine k).toScheme.presheaf.map
          (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op (InfCoord k) = 1 :=
      A1Coord_mul_InfCoord_eq_one k
    have h1 := congrArg (π.toHom.app (U0 ⊓ U1)).hom hP1
    rw [map_mul, map_one] at h1
    have hn0 : (π.toHom.app (U0 ⊓ U1)).hom
        ((projectiveLine k).toScheme.presheaf.map
          (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op (A1Coord k)) = res0 x0 :=
      congrArg (fun φ => φ.hom (A1Coord k))
        (π.toHom.naturality (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op)
    have hn1 : (π.toHom.app (U0 ⊓ U1)).hom
        ((projectiveLine k).toScheme.presheaf.map
          (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op (InfCoord k)) = res1 u1 :=
      congrArg (fun φ => φ.hom (InfCoord k))
        (π.toHom.naturality (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op)
    rw [hn0, hn1] at h1; exact h1
  have hu1_ne : u1 ≠ 0 := fun h0 => by simp [h0] at hxu
  have hx0_ne : x0 ≠ 0 := fun h0 => by simp [h0] at hxu
  have hres0_inj : Function.Injective res0 := IsLocalization.injective B01 fun _ hy => by
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hx0_ne)
  have hres1_inj : Function.Injective res1 := IsLocalization.injective B01 fun _ hy => by
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hu1_ne)
  have hres0_k : ∀ a : k, res0 (algebraMap k[X] B0 (Polynomial.C a)) =
      res1 (algebraMap k[X] B1 (Polynomial.C a)) := fun a => by
    have h0 : algebraMap k[X] B0 (Polynomial.C a) =
        C.toScheme.presheaf.map (homOfLE le_top).op
          (C.str.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) :=
      chart_C_eq_str_res π (A1SpecIso k) (ddmmA1SpecIso_hom_over k) a
    have h1 : algebraMap k[X] B1 (Polynomial.C a) =
        C.toScheme.presheaf.map (homOfLE le_top).op
          (C.str.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) :=
      chart_C_eq_str_res π (InfSpecIso k) (InfSpecIso_hom_over k) a
    rw [h0, h1]
    change (C.toScheme.presheaf.map _ ≫ C.toScheme.presheaf.map _) _ =
      (C.toScheme.presheaf.map _ ≫ C.toScheme.presheaf.map _) _
    rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  have haev0 : ∀ p : k[X], res0 (algebraMap k[X] B0 p) = Polynomial.aeval (res0 x0) p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hx0_eq]
      rw [hres0_k a]; rfl
  have haev1 : ∀ p : k[X], res1 (algebraMap k[X] B1 p) = Polynomial.aeval (res1 u1) p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, hu1_eq]; rfl
  -- Step 1: Lift `w01 = res0 y0 * (res1 u1)^d` to `w1 ∈ B1` by normality of `B1`.
  let w01 : B01 := res0 y0 * (res1 u1) ^ d
  have hw01_sq : w01 ^ 2 = res1 (algebraMap k[X] B1 (Polynomial.C c * fInf)) := by
    calc w01 ^ 2
        = res0 (y0 ^ 2) * (res1 u1) ^ (2 * d) := by
            dsimp only [w01]; rw [mul_pow, ← map_pow, ← pow_mul, mul_comm d 2]
      _ = res1 (algebraMap k[X] B1 (Polynomial.C c)) *
            (Polynomial.aeval (res0 x0) f * (res1 u1) ^ (2 * d)) := by
            rw [hy0_sq, map_mul, map_mul, hres0_k c, haev0 f, mul_assoc]
      _ = res1 (algebraMap k[X] B1 (Polynomial.C c * fInf)) := by
            rw [← aeval_ctHyperellipticInfPoly_eq f hxu, ← haev1 fInf, map_mul, map_mul]
  have hw01_int : IsIntegral B1 w01 :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (algebraMap k[X] B1 (Polynomial.C c * fInf)),
      Polynomial.monic_X_pow_sub_C _ (by decide), by
        simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C, show algebraMap B1 B01 = res1 from rfl, hw01_sq]⟩
  obtain ⟨w1, hw1⟩ : ∃ w1 : B1, res1 w1 = w01 :=
    mem_range_of_isIntegral_away (B := B1) (B_loc := B01) hu1_ne hw01_int
  have hw1_sq : w1 ^ 2 = algebraMap k[X] B1 (Polynomial.C c * fInf) :=
    hres1_inj (by rw [map_pow, hw1, hw01_sq])
  let ι : R1 →ₐ[k[X]] B1 := hyperellipticLift c fInf w1 hw1_sq
  have hι_Y : ι (hyperellipticY c fInf) = w1 := hyperellipticLift_Y c fInf w1 hw1_sq
  have hι_alg : ∀ p : k[X], ι (algebraMap k[X] R1 p) = algebraMap k[X] B1 p := fun p => ι.commutes p
  have hpoly_inj : Function.Injective (algebraMap k[X] B1) := fun p q hpq => by
    obtain ⟨r', hr', hr'0⟩ := exists_revPoly_mul_pow (mul_comm (res0 x0) _ ▸ hxu) (p - q)
      (p - q).natDegree le_rfl
    have h0 : res0 (algebraMap k[X] B0 r') = 0 := by
      rw [haev0, hr', map_sub, ← haev1, ← haev1, hpq, sub_self, zero_mul]
    have hr'z : r' = 0 := hyperelliptic_algebraMap_injective c f (eR0Alg.injective (by
      change eR0Alg (algebraMap k[X] R0 r') = eR0Alg (algebraMap k[X] R0 0)
      rw [AlgEquiv.commutes, map_zero, map_zero]
      exact hres0_inj (h0.trans (map_zero res0).symm)))
    exact sub_eq_zero.mp (hr'0 hr'z)
  -- Step 2: `ι` is injective.
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]; intro r hr
    rw [hyperelliptic_eq_add_mul_Y c fInf r] at hr ⊢
    set a := (hyperellipticBasis c fInf).repr r 0
    set b := (hyperellipticBasis c fInf).repr r 1
    have h1 : algebraMap k[X] B1 a + algebraMap k[X] B1 b * w1 = 0 := by
      change ι (algebraMap k[X] R1 a + algebraMap k[X] R1 b * hyperellipticY c fInf) = 0 at hr
      rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hyperellipticLift_Y] at hr
      exact hr
    let M := max a.natDegree (b.natDegree + d)
    obtain ⟨a', ha', ha'0⟩ := exists_revPoly_mul_pow (mul_comm (res0 x0) _ ▸ hxu) a M (le_max_left _ _)
    obtain ⟨b', hb', hb'0⟩ := exists_revPoly_mul_pow (mul_comm (res0 x0) _ ▸ hxu) b (M - d) (by omega)
    have h01 : res0 (algebraMap k[X] B0 a' + algebraMap k[X] B0 b' * y0) = 0 := by
      have hres1_0 : res1 (algebraMap k[X] B1 a + algebraMap k[X] B1 b * w1) * (res0 x0) ^ M = 0 := by
        rw [h1, map_zero, zero_mul]
      rw [map_add, map_mul, hw1, add_mul] at hres1_0
      rw [map_add, map_mul, haev0, haev0, ha', hb', ← haev1, ← haev1]
      have hpow : (res1 u1) ^ d * (res0 x0) ^ M = (res0 x0) ^ (M - d) := by
        have hsp : (res0 x0) ^ M = (res0 x0) ^ d * (res0 x0) ^ (M - d) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_trans (Nat.le_add_left d _) (le_max_right _ _))]
        rw [hsp, ← mul_assoc, ← mul_pow, mul_comm (res1 u1), hxu, one_pow, one_mul]
      convert hres1_0 using 1; dsimp only [w01]
      rw [← hpow]; ring
    have h00 : algebraMap k[X] B0 a' + algebraMap k[X] B0 b' * y0 = 0 :=
      hres0_inj (h01.trans (map_zero res0).symm)
    have hR0_eq : algebraMap k[X] (HyperellipticAffineRing c f) a' +
        algebraMap k[X] (HyperellipticAffineRing c f) b' * hyperellipticY c f = 0 :=
      eR0Alg.injective (by
        rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, map_zero]
        exact h00)
    obtain ⟨ha'z, hb'z⟩ := hyperelliptic_coords_inj c f (a₂ := 0) (b₂ := 0)
      (by simpa [map_zero, zero_mul, add_zero] using hR0_eq)
    rw [ha'0 ha'z, hb'0 hb'z]
    simp
  -- Step 3: `ι` is surjective.
  have hB1_fin : Module.Finite k[X] B1 := by
    let eψ := (Scheme.ΓSpecIso (.of k[X])).symm ≪≫ schemeIsoAppTop (InfSpecIso k) ≪≫ U1.topIso
    have hψ_fin : eψ.hom.hom.Finite :=
      RingHom.Finite.of_surjective eψ.hom.hom eψ.commRingCatIsoToRingEquiv.surjective
    have happ_fin : (π.toHom.app U1).hom.Finite :=
      @IsFinite.finite_app _ _ π.toHom π.finite U1 hU1aff
    have hfin : (eψ.hom ≫ π.toHom.app U1).hom.Finite :=
      RingHom.Finite.comp happ_fin hψ_fin
    have heq : (eψ.hom ≫ π.toHom.app U1).hom = algebraMap k[X] B1 := by
      dsimp only [eψ, Iso.trans_hom, Iso.symm_hom, schemeIsoAppTop]
      simp only [Category.assoc]; rfl
    rw [heq] at hfin
    exact RingHom.finite_algebraMap.mp hfin
  have hB1_int : Algebra.IsIntegral k[X] B1 := Algebra.IsIntegral.of_finite k[X] B1
  let σ0 : B0 ≃ₐ[k[X]] B0 := eR0Alg.symm.trans ((hyperellipticInvolution c f).trans eR0Alg)
  have hσ0_x0 : σ0 x0 = x0 := σ0.commutes Polynomial.X
  have hσ0_y0 : σ0 y0 = -y0 := by
    change eR0Alg (hyperellipticInvolution c f (eR0Alg.symm (eR0Alg (hyperellipticY c f)))) = -y0
    rw [AlgEquiv.symm_apply_apply, hyperellipticInvolution_Y, map_neg]; rfl
  let σ01 : B01 →+* B01 := IsLocalization.map B01 σ0.toRingHom (by
    intro y hy
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    rw [Submonoid.mem_comap, map_pow]
    exact (Submonoid.mem_powers_iff _ _).mpr ⟨n, by change x0 ^ n = σ0 x0 ^ n; rw [hσ0_x0]⟩)
  have hσ01_res0 : ∀ z : B0, σ01 (res0 z) = res0 (σ0 z) := fun z => IsLocalization.map_eq _ z
  have hσ01_u1 : σ01 (res1 u1) = res1 u1 := by
    have hm : res0 x0 * σ01 (res1 u1) = 1 := by
      rw [← hσ0_x0, ← hσ01_res0, ← map_mul, hxu, map_one]
    calc σ01 (res1 u1) = (res1 u1 * res0 x0) * σ01 (res1 u1) := by
          rw [mul_comm (res1 u1) (res0 x0), hxu, one_mul]
      _ = res1 u1 := by rw [mul_assoc, hm, mul_one]
  have hσ01_kX : ∀ p : k[X], σ01 (res1 (algebraMap k[X] B1 p)) =
      res1 (algebraMap k[X] B1 p) := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, hu1_eq, hσ01_u1]
      rw [← hres0_k a, hσ01_res0, σ0.commutes]
  have hσ01_w01 : σ01 w01 = -w01 := by
    dsimp only [w01]; rw [map_mul, map_pow, hσ01_res0, hσ0_y0, map_neg, hσ01_u1, neg_mul]
  have hstep : ∀ z' : B1, ∀ r : R1, u1 * z' = ι r → ∃ r₁ : R1, z' = ι r₁ := fun z' r hr => by
    set a := (hyperellipticBasis c fInf).repr r 0
    set b := (hyperellipticBasis c fInf).repr r 1
    have hrz : u1 * z' = algebraMap k[X] B1 a + algebraMap k[X] B1 b * w1 := by
      have hr' : u1 * z' = ι (algebraMap k[X] R1 a + algebraMap k[X] R1 b * hyperellipticY c fInf) := by
        rw [hr]; exact congrArg ι (hyperelliptic_eq_add_mul_Y c fInf r)
      rw [hr', map_add, map_mul, hι_alg, hι_alg, hι_Y]
    have hσz_int : IsIntegral B1 (σ01 (res1 z')) := by
      obtain ⟨P, hP_m, hP_e⟩ := hB1_int.isIntegral z'
      refine ⟨P.map (algebraMap k[X] B1), hP_m.map _, ?_⟩
      have hcomp : (σ01.comp res1).comp (algebraMap k[X] B1) = res1.comp (algebraMap k[X] B1) :=
        RingHom.ext hσ01_kX
      rw [Polynomial.eval₂_map]
      change P.eval₂ (res1.comp (algebraMap k[X] B1)) ((σ01.comp res1) z') = 0
      rw [← hcomp, ← Polynomial.hom_eval₂, hP_e, map_zero]
    obtain ⟨z'', hz''⟩ : ∃ z'' : B1, res1 z'' = σ01 (res1 z') :=
      mem_range_of_isIntegral_away (B := B1) (B_loc := B01) hu1_ne hσz_int
    have hsum : algebraMap k[X] B1 Polynomial.X * (z' + z'') =
        algebraMap k[X] B1 (Polynomial.C 2 * a) := by
      apply hres1_inj
      rw [hu1_eq, map_mul, map_add, hz'', mul_add, ← map_mul, hrz, map_add, map_mul, hw1]
      have hmul2 : res1 u1 * σ01 (res1 z') =
          res1 (algebraMap k[X] B1 a) - res1 (algebraMap k[X] B1 b) * w01 := by
        rw [← hσ01_u1, ← map_mul, ← map_mul, hrz, map_add, map_mul, map_add, map_mul,
          hσ01_kX, hσ01_kX, hw1, hσ01_w01, mul_neg, sub_eq_add_neg]
      rw [hmul2, map_mul, map_mul, show Polynomial.C (2 : k) = 2 from map_ofNat Polynomial.C 2,
        map_ofNat, map_ofNat]
      ring
    have ha_dvd : Polynomial.X ∣ a := by
      obtain ⟨t, ht⟩ := poly_dvd_of_mul_eq_algebraMap hpoly_inj (hB1_int.isIntegral (z' + z''))
        Polynomial.X_ne_zero hsum
      refine ⟨Polynomial.C (2 : k)⁻¹ * t, ?_⟩
      have h2' := congrArg (fun p => Polynomial.C (2 : k)⁻¹ * p) ht
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ h2, map_one, one_mul, mul_left_comm] at h2'
      exact h2'
    obtain ⟨a₁, ha₁⟩ := ha_dvd
    have hrem : u1 * (z' - algebraMap k[X] B1 a₁) = algebraMap k[X] B1 b * w1 := by
      rw [mul_sub, hrz, ha₁, map_mul, hu1_eq]; ring
    have hsq : algebraMap k[X] B1 (Polynomial.X ^ 2) * (z' - algebraMap k[X] B1 a₁) ^ 2 =
        algebraMap k[X] B1 (Polynomial.C c * (b ^ 2 * fInf)) := by
      rw [map_pow, hu1_eq, ← mul_pow, hrem, mul_pow, hw1_sq, ← map_pow, ← map_mul]
      exact congrArg (algebraMap k[X] B1) (by ring)
    have hb_dvd : Polynomial.X ∣ b := by
      obtain ⟨t, ht⟩ := poly_dvd_of_mul_eq_algebraMap hpoly_inj
        (hB1_int.isIntegral ((z' - algebraMap k[X] B1 a₁) ^ 2))
        (pow_ne_zero 2 Polynomial.X_ne_zero) hsq
      refine X_dvd_of_X_sq_dvd_sq_mul_infPoly hf_monic ⟨Polynomial.C c⁻¹ * t, ?_⟩
      have hc' := congrArg (fun p => Polynomial.C c⁻¹ * p) ht
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one, one_mul, mul_left_comm] at hc'
      exact hc'
    obtain ⟨b₁, hb₁⟩ := hb_dvd
    refine ⟨algebraMap k[X] R1 a₁ + algebraMap k[X] R1 b₁ * hyperellipticY c fInf, ?_⟩
    apply mul_left_cancel₀ hu1_ne
    rw [hrz, ha₁, hb₁, map_add ι, map_mul ι, hι_alg, hι_alg, hι_Y, map_mul, map_mul, hu1_eq]; ring
  have hι_surj : Function.Surjective ι := fun z => by
    obtain ⟨⟨b0, ⟨s0, hs0⟩⟩, hb0⟩ := IsLocalization.mk'_surjective (Submonoid.powers x0) (res1 z)
    obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs0
    have hbz : res1 z * (res0 x0) ^ m = res0 b0 := by
      have hspec := IsLocalization.mk'_spec' B01 b0 ⟨x0 ^ m, hs0⟩
      dsimp only at hb0
      rw [hb0] at hspec
      change res0 (x0 ^ m) * res1 z = res0 b0 at hspec
      rw [map_pow, mul_comm] at hspec
      exact hspec
    have hz_eq : res1 z = res0 b0 * (res1 u1) ^ m := by
      calc res1 z = res1 z * ((res0 x0) ^ m * (res1 u1) ^ m) := by
            rw [← mul_pow, hxu, one_pow, mul_one]
        _ = (res1 z * (res0 x0) ^ m) * (res1 u1) ^ m := by ring
        _ = res0 b0 * (res1 u1) ^ m := by rw [hbz]
    set p := (hyperellipticBasis c f).repr (eR0Alg.symm b0) 0
    set q := (hyperellipticBasis c f).repr (eR0Alg.symm b0) 1
    have hb0_dec : b0 = algebraMap k[X] B0 p + algebraMap k[X] B0 q * y0 := by
      have h := congrArg eR0Alg (hyperelliptic_eq_add_mul_Y c f (eR0Alg.symm b0))
      rw [AlgEquiv.apply_symm_apply, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes] at h
      exact h
    let K := max p.natDegree (q.natDegree + d)
    obtain ⟨p', hp', -⟩ := exists_revPoly_mul_pow hxu p K (le_max_left _ _)
    obtain ⟨q', hq', -⟩ := exists_revPoly_mul_pow hxu q (K - d) (by omega)
    have hex : ∃ r : R1, u1 ^ K * z = ι r := by
      refine ⟨(algebraMap k[X] R1 p' + algebraMap k[X] R1 q' * hyperellipticY c fInf) *
        algebraMap k[X] R1 (Polynomial.X ^ m), hres1_inj ?_⟩
      rw [map_mul res1, map_pow res1, map_mul ι, map_add ι, map_mul ι,
        hι_alg, hι_alg, hι_alg, hι_Y, map_pow (algebraMap k[X] B1), hu1_eq,
        map_mul res1, map_add res1, map_mul res1, map_pow res1,
        haev1, haev1, hp', hq', ← haev0, ← haev0, hw1, hz_eq, hb0_dec, map_add, map_mul]
      have hpowK : (res1 u1) ^ (K - d) * (res1 u1) ^ d = (res1 u1) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel (le_trans (Nat.le_add_left d _) (le_max_right _ _))]
      dsimp only [w01]
      rw [← hpowK]; ring
    suffices ∀ N : ℕ, ∀ z₀ : B1, (∃ r : R1, u1 ^ N * z₀ = ι r) → ∃ r : R1, z₀ = ι r from
      (this K z hex).imp fun r hr => hr.symm
    intro N; induction N with
    | zero => intro z₀ ⟨r, hr⟩; exact ⟨r, by simpa using hr⟩
    | succ N ih =>
      intro z₀ ⟨r, hr⟩
      obtain ⟨r₁, hr₁⟩ := hstep (u1 ^ N * z₀) r (by rw [← mul_assoc, ← pow_succ', hr])
      exact ih z₀ ⟨r₁, hr₁⟩
  -- Step 4: Package `ι` as `e1 : V1.toScheme ≅ Spec (.of R1)`.
  let ιEquiv : R1 ≃ₐ[k[X]] B1 := AlgEquiv.ofBijective ι ⟨hι_inj, hι_surj⟩
  let e1 : V1.toScheme ≅ Spec (.of R1) :=
    hV1aff.isoSpec ≪≫ Scheme.Spec.mapIso ιEquiv.toRingEquiv.toCommRingCatIso.op
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of B1)).inv ≫ hV1aff.isoSpec.hom.appTop ≫ V1.topIso.hom =
      𝟙 (CommRingCat.of B1) := by
    rw [hV1aff.isoSpec_hom_appTop, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Scheme.ΓSpecIso (CommRingCat.of B1)).inv_hom_id
  have he1_hom : e1.hom =
      hV1aff.isoSpec.hom ≫ Spec.map ιEquiv.toRingEquiv.toCommRingCatIso.hom := rfl
  refine ⟨e0, e1, he0, ?_, ?_⟩
  · let eInf : ↑U1 ≅ Spec (.of k[X]) := InfSpecIso k
    have hV1_app : (hV1aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k[X] B1))) = π.toHom.resLE U1 V1 le_rfl ≫ eInf.hom := by
      apply ext_of_isAffine
      have htop1 : (π.toHom.resLE U1 V1 le_rfl).appTop ≫ V1.topIso.hom =
          U1.topIso.hom ≫ π.toHom.app U1 := by
        rw [opens_topIso_hom_appTop_eq le_rfl (π.toHom.resLE U1 V1 le_rfl)
          (Scheme.Hom.resLE_comp_ι π.toHom le_rfl), Scheme.Hom.appLE_eq_app]
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
        ← cancel_mono V1.topIso.hom, Category.assoc, Category.assoc, htop1]
      rw [← cancel_epi (Scheme.ΓSpecIso (.of k[X])).inv,
        ← Category.assoc (Scheme.ΓSpecIso (.of k[X])).inv,
        ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k[X] B1)),
        Category.assoc, hiso, Category.comp_id]
      rfl
    change e1.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] R1)) =
      π.toHom.resLE U1 V1 le_rfl ≫ eInf.hom
    rw [← hV1_app, he1_hom, Category.assoc, ← Spec.map_comp]
    exact congrArg (hV1aff.isoSpec.hom ≫ Spec.map ·)
      (CommRingCat.hom_ext (RingHom.ext fun p => ιEquiv.commutes p))
  · have hV1_W : V1.topIso.hom (e1.hom.appTop ((Scheme.ΓSpecIso (.of R1)).inv
        (hyperellipticY c fInf))) = w1 := by
      have hmor : (Scheme.ΓSpecIso (.of R1)).inv ≫ e1.hom.appTop ≫ V1.topIso.hom =
          ιEquiv.toRingEquiv.toCommRingCatIso.hom := by
        rw [he1_hom, Scheme.Hom.comp_appTop, Category.assoc,
          ← Category.assoc (Scheme.ΓSpecIso (.of R1)).inv,
          ← Scheme.ΓSpecIso_inv_naturality ιEquiv.toRingEquiv.toCommRingCatIso.hom,
          Category.assoc, hiso, Category.comp_id]
      exact (congrArg (fun φ => φ.hom (hyperellipticY c fInf)) hmor).trans hι_Y
    rw [hV1_W]; exact hw1

end SimplyBranched.Conductors.DDMM
