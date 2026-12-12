/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ComponentTraceFixedPtSetup

/-!
# Shared Fixed-Point Helpers and Even-Degree Algebraic Reductions

Provides:
1. Shared helpers `odd_order_fixes_subset_pair`, `appLE_mem_primeIdealOf_iff`,
   `res_mem_primeIdealOf_iff`, `infChartAlgEquiv`, `infChartAlgEquiv_X`,
   `hyperellipticEvalZero`, `hyperellipticEvalZero_X`, `hyperellipticEvalZero_Y`,
   `hyperelliptic_mod_X`, `hyperelliptic_mod_X_equiv`, `ideal_span_unit_mul_eq`,
   `hyperellipticQuotXSqEquiv`.
2. Pure-ring even-degree reductions `even_w_sub_mem_u_of_mem_primes`, `even_w_sub_mem_u_sq`,
   and `finrank_away_quot_u_sq_eq_four`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-! ## Section 1: Shared Helpers -/

/-- A bijection `σ` of odd order `n` preserving a subset of `{a, b}` fixes every element of it. -/
lemma odd_order_fixes_subset_pair {α : Type*} (σ : α → α) (hbij : Function.Bijective σ)
    {n : ℕ} (hodd : Odd n) (hpow : ∀ x, σ^[n] x = x) {S : Set α} (hS : ∀ x ∈ S, σ x ∈ S)
    {a b : α} (hsub : S ⊆ {a, b}) {x : α} (hx : x ∈ S) : σ x = x := by
  by_contra hne
  have hmem : σ x ∈ ({a, b} : Set α) := hsub (hS x hx)
  have hxmem : x ∈ ({a, b} : Set α) := hsub hx
  have hxy : σ (σ x) = x := by
    have h2 : σ (σ x) ∈ ({a, b} : Set α) := hsub (hS (σ x) (hS x hx))
    rcases hxmem with rfl | rfl
    · have hσx : σ x = b := hmem.resolve_left hne
      rw [hσx] at h2 ⊢
      exact h2.resolve_right fun hbb => hne (hσx.trans (hbij.1 (hσx.trans hbb.symm)).symm)
    · have hσx : σ x = a := hmem.resolve_right hne
      rw [hσx] at h2 ⊢
      exact h2.resolve_left fun haa => hne (hσx.trans (hbij.1 (hσx.trans haa.symm)).symm)
  have hiter : ∀ k : ℕ, σ^[2 * k] x = x ∧ σ^[2 * k + 1] x = σ x := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have h2k : σ^[2 * k + 2] x = x := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply', ih.2, hxy]
      refine ⟨by simpa [Nat.mul_add] using h2k, ?_⟩
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Function.iterate_succ_apply', h2k]
  obtain ⟨k, rfl⟩ := hodd
  exact hne ((hiter k).2.symm.trans (hpow x))

/-- Under `φ.base x = x` with `x ∈ V' ≤ V1 ⊓ φ⁻¹(V1)`, `φ.appLE` pulls back
`V'.2.primeIdealOf x` to `V1.2.primeIdealOf x`. -/
lemma appLE_mem_primeIdealOf_iff {X : Scheme.{u}} (φ : X ⟶ X)
    (V1 V' : X.affineOpens) (hV'1 : V'.1 ≤ V1.1) (hV'φ : V'.1 ≤ φ ⁻¹ᵁ V1.1)
    {x : X} (hx : x ∈ V'.1) (hfix : φ.base x = x) (s : Γ(X, V1.1)) :
    φ.appLE V1.1 V'.1 hV'φ s ∈ (V'.2.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      s ∈ (V1.2.primeIdealOf ⟨x, hV'1 hx⟩).asIdeal := by
  rw [← not_iff_not, ← mem_basicOpen_iff_notMem_primeIdealOf V'.2 ⟨x, hx⟩ _,
    ← mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨x, hV'1 hx⟩ _,
    Scheme.basicOpen_appLE φ V'.1 V1.1 hV'φ s]
  simp only [TopologicalSpace.Opens.mem_inf, Scheme.Hom.mem_preimage, hx, true_and, hfix]

/-- Restriction along `V' ≤ V1` pulls back `V'.2.primeIdealOf x` to `V1.2.primeIdealOf x`. -/
lemma res_mem_primeIdealOf_iff {X : Scheme.{u}}
    (V1 V' : X.affineOpens) (hV'1 : V'.1 ≤ V1.1) {x : X} (hx : x ∈ V'.1) (s : Γ(X, V1.1)) :
    X.presheaf.map (homOfLE hV'1).op s ∈ (V'.2.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      s ∈ (V1.2.primeIdealOf ⟨x, hV'1 hx⟩).asIdeal := by
  rw [← not_iff_not, ← mem_basicOpen_iff_notMem_primeIdealOf V'.2 ⟨x, hx⟩ _,
    ← mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨x, hV'1 hx⟩ _, Scheme.basicOpen_res]
  simp only [TopologicalSpace.Opens.mem_inf, hx, true_and]

/-- `k`-algebra isomorphism `HyperellipticAffineRing c fInf ≃ₐ[k] Γ(C, V1)` from `e1`. -/
def infChartAlgEquiv {k : Type u} [Field k]
    {C : SmoothCurve k} (π : CurveCover k C (projectiveLine k)) (c : k) (f : Polynomial k)
    (e1 : (π.toHom ⁻¹ᵁ InfOpen (Spec (.of k))).toScheme ≅
      Spec (.of (HyperellipticAffineRing c (ctHyperellipticInfPoly f))))
    (he1 : e1.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k[X] (HyperellipticAffineRing c (ctHyperellipticInfPoly f)))) =
      π.toHom.resLE (InfOpen (Spec (.of k))) (π.toHom ⁻¹ᵁ InfOpen (Spec (.of k))) le_rfl ≫
        (InfSpecIso k).hom) :
    let V1 := π.toHom ⁻¹ᵁ InfOpen (Spec (.of k))
    let _ : Algebra k Γ(C.toScheme, V1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appTop ≫
        C.toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    HyperellipticAffineRing c (ctHyperellipticInfPoly f) ≃ₐ[k] Γ(C.toScheme, V1) :=
  let V1 := π.toHom ⁻¹ᵁ InfOpen (Spec (.of k))
  let _ : Algebra k Γ(C.toScheme, V1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appTop ≫
      C.toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  let R1 := HyperellipticAffineRing c (ctHyperellipticInfPoly f)
  let e1' : V1.toScheme ≅ Spec (.of R1) := e1
  let eRing : R1 ≃+* Γ(C.toScheme, V1) :=
    ((Scheme.ΓSpecIso (.of R1)).symm ≪≫ schemeIsoAppTop e1' ≪≫ V1.topIso).commRingCatIsoToRingEquiv
  AlgEquiv.ofRingEquiv (f := eRing) fun a => by
    let P1 := (projectiveLine k).toScheme
    let U1 : P1.Opens := InfOpen (Spec (.of k))
    let eInf : U1.toScheme ≅ Spec (.of k[X]) := InfSpecIso k
    have heInf_over : eInf.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
        U1.ι ≫ (projectiveLine k).str := InfSpecIso_hom_over k
    have he1' : e1'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] R1)) =
        π.toHom.resLE U1 V1 le_rfl ≫ eInf.hom := he1
    have h1 := congrArg (fun g : V1.toScheme ⟶ Spec (.of k[X]) =>
      V1.topIso.hom (g.appTop ((Scheme.ΓSpecIso (.of k[X])).inv (Polynomial.C a)))) he1'
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1
    rw [specMap_appTop_ΓSpecIso_inv] at h1
    change V1.topIso.hom (e1'.hom.appTop ((Scheme.ΓSpecIso (.of R1)).inv
      (algebraMap k[X] R1 (Polynomial.C a)))) = _ at h1
    change eRing (algebraMap k R1 a) = algebraMap k Γ(C.toScheme, V1) a
    have hlhs : eRing (algebraMap k R1 a) =
        V1.topIso.hom (e1'.hom.appTop ((Scheme.ΓSpecIso (.of R1)).inv (algebraMap k[X] R1 (Polynomial.C a)))) :=
      rfl
    rw [hlhs, h1]
    have hres : (π.toHom.resLE U1 V1 le_rfl).appTop ≫ V1.topIso.hom =
        U1.topIso.hom ≫ π.toHom.app U1 :=
      (opens_topIso_hom_appTop_eq le_rfl (π.toHom.resLE U1 V1 le_rfl)
        (Scheme.Hom.resLE_comp_ι π.toHom le_rfl)).trans
        (congrArg (U1.topIso.hom ≫ ·) (Scheme.Hom.appLE_eq_app π.toHom (U := U1)))
    have hstep1 := congrArg (fun φ => φ (eInf.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv (Polynomial.C a)))) hres
    simp only [CommRingCat.comp_apply] at hstep1
    rw [hstep1]
    have hC : U1.topIso.hom (eInf.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv (Polynomial.C a))) =
        P1.presheaf.map (homOfLE le_top).op
          ((projectiveLine k).str.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) := by
      have hinf := congrArg (fun g : U1.toScheme ⟶ Spec (.of k) =>
        U1.topIso.hom (g.appTop ((Scheme.ΓSpecIso (.of k)).inv a))) heInf_over
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hinf
      rw [specMap_appTop_ΓSpecIso_inv] at hinf
      refine hinf.trans ?_
      change (U1.ι.appTop ≫ U1.topIso.hom) ((projectiveLine k).str.appTop _) = _
      rw [opens_ι_appTop_comp_topIso_hom]
    rw [hC]
    have hnat := congrArg (fun φ => φ ((projectiveLine k).str.appTop ((Scheme.ΓSpecIso (.of k)).inv a)))
      (π.toHom.naturality (homOfLE (le_top : U1 ≤ ⊤)).op)
    simp only [CommRingCat.comp_apply] at hnat
    rw [hnat]
    change C.toScheme.presheaf.map (homOfLE le_top).op
        ((π.toHom ≫ (projectiveLine k).str).appTop ((Scheme.ΓSpecIso (.of k)).inv a)) = _
    rw [π.over]; rfl

/-- Under `infChartAlgEquiv`, `hyperellipticX` maps to `π.toHom.app U1 (InfCoord k)`. -/
lemma infChartAlgEquiv_X {k : Type u} [Field k]
    {C : SmoothCurve k} (π : CurveCover k C (projectiveLine k)) (c : k) (f : Polynomial k)
    (e1 : (π.toHom ⁻¹ᵁ InfOpen (Spec (.of k))).toScheme ≅
      Spec (.of (HyperellipticAffineRing c (ctHyperellipticInfPoly f))))
    (he1 : e1.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k[X] (HyperellipticAffineRing c (ctHyperellipticInfPoly f)))) =
      π.toHom.resLE (InfOpen (Spec (.of k))) (π.toHom ⁻¹ᵁ InfOpen (Spec (.of k))) le_rfl ≫
        (InfSpecIso k).hom) :
    infChartAlgEquiv π c f e1 he1 (hyperellipticX c (ctHyperellipticInfPoly f)) =
      π.toHom.app (InfOpen (Spec (.of k))) (InfCoord k) := by
  let P1 := (projectiveLine k).toScheme
  let U1 : P1.Opens := InfOpen (Spec (.of k))
  let eInf : U1.toScheme ≅ Spec (.of k[X]) := InfSpecIso k
  let V1 := π.toHom ⁻¹ᵁ U1
  let R1 := HyperellipticAffineRing c (ctHyperellipticInfPoly f)
  let e1' : V1.toScheme ≅ Spec (.of R1) := e1
  have he1' : e1'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] R1)) =
      π.toHom.resLE U1 V1 le_rfl ≫ eInf.hom := he1
  have h1 := congrArg (fun g : V1.toScheme ⟶ Spec (.of k[X]) =>
    V1.topIso.hom (g.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X))) he1'
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1
  rw [specMap_appTop_ΓSpecIso_inv] at h1
  change V1.topIso.hom (e1'.hom.appTop ((Scheme.ΓSpecIso (.of R1)).inv
    (algebraMap k[X] R1 Polynomial.X))) = _ at h1
  change V1.topIso.hom (e1'.hom.appTop ((Scheme.ΓSpecIso (.of R1)).inv
    (algebraMap k[X] R1 Polynomial.X))) = _
  rw [h1]
  have hres : (π.toHom.resLE U1 V1 le_rfl).appTop ≫ V1.topIso.hom =
      U1.topIso.hom ≫ π.toHom.app U1 := by
    rw [opens_topIso_hom_appTop_eq le_rfl (π.toHom.resLE U1 V1 le_rfl)
      (Scheme.Hom.resLE_comp_ι π.toHom le_rfl), Scheme.Hom.appLE_eq_app]
  have hstep := congrArg (fun φ => φ (eInf.hom.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X))) hres
  simp only [CommRingCat.comp_apply] at hstep
  exact hstep

/-- Evaluation map `HyperellipticAffineRing c g →ₐ[k] k` at `x ↦ 0, y ↦ γ` when `γ ^ 2 = c * g.eval 0`. -/
def hyperellipticEvalZero {k : Type u} [Field k] (c : k) (g : Polynomial k) (γ : k)
    (hγ : γ ^ 2 = c * g.eval 0) :
    HyperellipticAffineRing c g →ₐ[k] k :=
  let _ : Algebra k[X] k := (Polynomial.evalRingHom (0 : k)).toAlgebra
  have hy : γ ^ 2 = algebraMap k[X] k (Polynomial.C c * g) := by
    change γ ^ 2 = Polynomial.eval 0 (Polynomial.C c * g)
    rw [Polynomial.eval_mul, Polynomial.eval_C]; exact hγ
  let f : HyperellipticAffineRing c g →ₐ[k[X]] k := hyperellipticLift c g γ hy
  { toRingHom := f.toRingHom
    commutes' := fun a => by
      change f (algebraMap k[X] (HyperellipticAffineRing c g) (Polynomial.C a)) = a
      rw [f.commutes]; change Polynomial.eval 0 (Polynomial.C a) = a; simp }

lemma hyperellipticEvalZero_X {k : Type u} [Field k] (c : k) (g : Polynomial k) (γ : k)
    (hγ : γ ^ 2 = c * g.eval 0) :
    hyperellipticEvalZero c g γ hγ (hyperellipticX c g) = 0 := by
  let _ : Algebra k[X] k := (Polynomial.evalRingHom (0 : k)).toAlgebra
  have hy : γ ^ 2 = algebraMap k[X] k (Polynomial.C c * g) := by
    change γ ^ 2 = Polynomial.eval 0 (Polynomial.C c * g)
    rw [Polynomial.eval_mul, Polynomial.eval_C]; exact hγ
  change (hyperellipticLift c g γ hy) (algebraMap k[X] _ Polynomial.X) = 0
  rw [AlgHom.commutes]
  change Polynomial.eval 0 Polynomial.X = 0; simp

lemma hyperellipticEvalZero_Y {k : Type u} [Field k] (c : k) (g : Polynomial k) (γ : k)
    (hγ : γ ^ 2 = c * g.eval 0) :
    hyperellipticEvalZero c g γ hγ (hyperellipticY c g) = γ := by
  let _ : Algebra k[X] k := (Polynomial.evalRingHom (0 : k)).toAlgebra
  have hy : γ ^ 2 = algebraMap k[X] k (Polynomial.C c * g) := by
    change γ ^ 2 = Polynomial.eval 0 (Polynomial.C c * g)
    rw [Polynomial.eval_mul, Polynomial.eval_C]; exact hγ
  exact hyperellipticLift_Y c g γ hy

/-- Every `r ∈ HyperellipticAffineRing c g` satisfies `r - (a + b * y) ∈ Ideal.span {x}` for some `a, b : k`. -/
lemma hyperelliptic_mod_X {k : Type u} [Field k] (c : k) (g : Polynomial k)
    (r : HyperellipticAffineRing c g) :
    ∃ a b : k, r - (algebraMap k _ a + algebraMap k _ b * hyperellipticY c g) ∈
      Ideal.span ({hyperellipticX c g} : Set (HyperellipticAffineRing c g)) := by
  rw [hyperelliptic_eq_add_mul_Y c g r]
  set q1 := (hyperellipticBasis c g).repr r 0
  set q2 := (hyperellipticBasis c g).repr r 1
  refine ⟨q1.eval 0, q2.eval 0, ?_⟩
  obtain ⟨p1, hp1⟩ := Polynomial.dvd_iff_isRoot.mpr (show (q1 - Polynomial.C (q1.eval 0)).IsRoot 0 by
    simp [Polynomial.IsRoot])
  obtain ⟨p2, hp2⟩ := Polynomial.dvd_iff_isRoot.mpr (show (q2 - Polynomial.C (q2.eval 0)).IsRoot 0 by
    simp [Polynomial.IsRoot])
  have h1 : q1 - Polynomial.C (q1.eval 0) = Polynomial.X * p1 := by simpa using hp1
  have h2 : q2 - Polynomial.C (q2.eval 0) = Polynomial.X * p2 := by simpa using hp2
  have heq : (algebraMap k[X] _ q1 + algebraMap k[X] _ q2 * hyperellipticY c g) -
      (algebraMap k _ (q1.eval 0) + algebraMap k _ (q2.eval 0) * hyperellipticY c g) =
      hyperellipticX c g * (algebraMap k[X] _ p1 + algebraMap k[X] _ p2 * hyperellipticY c g) := by
    have hq1 : algebraMap k[X] (HyperellipticAffineRing c g) q1 - algebraMap k _ (q1.eval 0) =
        hyperellipticX c g * algebraMap k[X] _ p1 := by
      change algebraMap k[X] _ q1 - algebraMap k[X] _ (Polynomial.C (q1.eval 0)) = _
      rw [← map_sub, h1, map_mul]; rfl
    have hq2 : algebraMap k[X] (HyperellipticAffineRing c g) q2 - algebraMap k _ (q2.eval 0) =
        hyperellipticX c g * algebraMap k[X] _ p2 := by
      change algebraMap k[X] _ q2 - algebraMap k[X] _ (Polynomial.C (q2.eval 0)) = _
      rw [← map_sub, h2, map_mul]; rfl
    calc (algebraMap k[X] _ q1 + algebraMap k[X] _ q2 * hyperellipticY c g) -
          (algebraMap k _ (q1.eval 0) + algebraMap k _ (q2.eval 0) * hyperellipticY c g)
        = (algebraMap k[X] _ q1 - algebraMap k _ (q1.eval 0)) +
          (algebraMap k[X] _ q2 - algebraMap k _ (q2.eval 0)) * hyperellipticY c g := by ring
      _ = hyperellipticX c g * algebraMap k[X] _ p1 +
          (hyperellipticX c g * algebraMap k[X] _ p2) * hyperellipticY c g := by rw [hq1, hq2]
      _ = hyperellipticX c g * (algebraMap k[X] _ p1 + algebraMap k[X] _ p2 * hyperellipticY c g) := by ring
  rw [heq]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- Transported version of `hyperelliptic_mod_X` along a `k`-algebra equivalence. -/
lemma hyperelliptic_mod_X_equiv {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]
    (c : k) (g : Polynomial k) (e : HyperellipticAffineRing c g ≃ₐ[k] B) (z : B) :
    ∃ a1 a2 : k, z - (algebraMap k B a1 + algebraMap k B a2 * e (hyperellipticY c g)) ∈
      Ideal.span ({e (hyperellipticX c g)} : Set B) := by
  obtain ⟨a1, a2, hmod⟩ := hyperelliptic_mod_X c g (e.symm z)
  refine ⟨a1, a2, ?_⟩
  have hm := Ideal.mem_map_of_mem e.toRingHom hmod
  rw [Ideal.map_span, Set.image_singleton] at hm
  change e (e.symm z - (algebraMap k _ a1 + algebraMap k _ a2 * hyperellipticY c g)) ∈
    Ideal.span ({e (hyperellipticX c g)} : Set B) at hm
  rw [map_sub, map_add, map_mul, e.apply_symm_apply, e.commutes, e.commutes] at hm
  exact hm

/-- Multiplying a principal ideal generator by a unit leaves the ideal unchanged (no `IsDomain` needed). -/
lemma ideal_span_unit_mul_eq {S : Type*} [CommRing S] {c x : S} (hc : IsUnit c) :
    Ideal.span ({c * x} : Set S) = Ideal.span ({x} : Set S) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ rfl
    exact Ideal.mul_mem_left _ c (Ideal.subset_span (Set.mem_singleton x))
  · rintro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    have hmem : ((hc.unit⁻¹ : Sˣ) : S) * (c * x) ∈ Ideal.span ({c * x} : Set S) :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton (c * x)))
    rwa [← mul_assoc, hc.val_inv_mul, one_mul] at hmem

/-- `k`-linear equivalence `HyperellipticAffineRing c g ⧸ (x^2) ≃ₗ[k] (k[X]/(X^2)) × (k[X]/(X^2))`. -/
def hyperellipticQuotXSqEquiv {k : Type u} [Field k] (c : k) (g : Polynomial k) :
    (HyperellipticAffineRing c g ⧸ Ideal.span ({hyperellipticX c g ^ 2} : Set _)) ≃ₗ[k]
      ((k[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set k[X])) ×
       (k[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set k[X]))) := by
  let R := HyperellipticAffineRing c g
  let Q := k[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set k[X])
  let I : Ideal R := Ideal.span ({hyperellipticX c g ^ 2} : Set R)
  let mkQ : k[X] →ₗ[k] Q := (Ideal.Quotient.mkₐ k (Ideal.span ({Polynomial.X ^ 2} : Set k[X]))).toLinearMap
  let B := hyperellipticBasis c g
  let fwd0 : R →ₗ[k] Q × Q :=
    { toFun := fun r => (mkQ (B.repr r 0), mkQ (B.repr r 1))
      map_add' := fun r1 r2 => by apply Prod.ext <;> simp [map_add]
      map_smul' := fun a r => by
        have hsm : ∀ i, B.repr (a • r) i = a • B.repr r i := fun i => by
          rw [Algebra.smul_def, show algebraMap k R a = algebraMap k[X] R (Polynomial.C a) from rfl,
            ← Algebra.smul_def, map_smul]
          change Polynomial.C a * B.repr r i = a • B.repr r i
          rw [Algebra.smul_def]; rfl
        apply Prod.ext
        · change mkQ (B.repr (a • r) 0) = a • mkQ (B.repr r 0)
          rw [hsm 0, map_smul]
        · change mkQ (B.repr (a • r) 1) = a • mkQ (B.repr r 1)
          rw [hsm 1, map_smul] }
  have hker : I.restrictScalars k ≤ LinearMap.ker fwd0 := by
    intro r hr
    change r ∈ I at hr
    rw [Ideal.mem_span_singleton] at hr
    obtain ⟨d, rfl⟩ := hr
    rw [LinearMap.mem_ker]
    have hx2 : hyperellipticX c g ^ 2 = algebraMap k[X] R (Polynomial.X ^ 2) := by
      rw [map_pow]; rfl
    set d0 := (hyperellipticBasis c g).repr d 0
    set d1 := (hyperellipticBasis c g).repr d 1
    have hd := hyperelliptic_eq_add_mul_Y c g d
    have hprod : hyperellipticX c g ^ 2 * d =
        algebraMap k[X] R (Polynomial.X ^ 2 * d0) +
        algebraMap k[X] R (Polynomial.X ^ 2 * d1) * hyperellipticY c g := by
      rw [hx2, hd, map_mul, map_mul]; ring
    have hrepr : B.repr (hyperellipticX c g ^ 2 * d) 0 = Polynomial.X ^ 2 * d0 ∧
        B.repr (hyperellipticX c g ^ 2 * d) 1 = Polynomial.X ^ 2 * d1 := by
      have hrec := (B.sum_repr (hyperellipticX c g ^ 2 * d)).symm
      rw [Fin.sum_univ_two, hyperellipticBasis_zero, hyperellipticBasis_one,
        Algebra.smul_def, mul_one, Algebra.smul_def] at hrec
      exact hyperelliptic_coords_inj c g (hrec.symm.trans hprod)
    ext
    · change mkQ (B.repr (hyperellipticX c g ^ 2 * d) 0) = 0
      rw [hrepr.1]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    · change mkQ (B.repr (hyperellipticX c g ^ 2 * d) 1) = 0
      rw [hrepr.2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
  let fwd : (R ⧸ I) →ₗ[k] Q × Q := Submodule.liftQ (I.restrictScalars k) fwd0 hker
  let inv0 : k[X] × k[X] →ₗ[k] R ⧸ I :=
    { toFun := fun p => Ideal.Quotient.mk I
        (algebraMap k[X] R p.1 + algebraMap k[X] R p.2 * hyperellipticY c g)
      map_add' := fun p q => by
        rw [← map_add]
        congr 1
        rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
        ring
      map_smul' := fun a p => by
        change Ideal.Quotient.mkₐ k I
            (algebraMap k[X] R (a • p.1) + algebraMap k[X] R (a • p.2) * hyperellipticY c g) =
          a • Ideal.Quotient.mkₐ k I
            (algebraMap k[X] R p.1 + algebraMap k[X] R p.2 * hyperellipticY c g)
        rw [← map_smul]
        congr 1
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          show algebraMap k k[X] a = Polynomial.C a from rfl, map_mul, map_mul]
        change algebraMap k R a * algebraMap k[X] R p.1 +
            (algebraMap k R a * algebraMap k[X] R p.2) * hyperellipticY c g =
          algebraMap k R a * (algebraMap k[X] R p.1 + algebraMap k[X] R p.2 * hyperellipticY c g)
        ring }
  let inv1 : Q →ₗ[k] R ⧸ I := Submodule.liftQ ((Ideal.span ({Polynomial.X ^ 2} : Set k[X])).restrictScalars k)
    (inv0.comp (LinearMap.inl k k[X] k[X])) (by
      intro p hp
      change p ∈ Ideal.span ({Polynomial.X ^ 2} : Set k[X]) at hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨d, rfl⟩ := hp
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk I
        (algebraMap k[X] R (Polynomial.X ^ 2 * d) + algebraMap k[X] R 0 * hyperellipticY c g) = 0
      rw [map_zero, zero_mul, add_zero, map_mul,
        show algebraMap k[X] R (Polynomial.X ^ 2) = hyperellipticX c g ^ 2 from by rw [map_pow]; rfl]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (I.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _))))
  let inv2 : Q →ₗ[k] R ⧸ I := Submodule.liftQ ((Ideal.span ({Polynomial.X ^ 2} : Set k[X])).restrictScalars k)
    (inv0.comp (LinearMap.inr k k[X] k[X])) (by
      intro p hp
      change p ∈ Ideal.span ({Polynomial.X ^ 2} : Set k[X]) at hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨d, rfl⟩ := hp
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk I
        (algebraMap k[X] R 0 + algebraMap k[X] R (Polynomial.X ^ 2 * d) * hyperellipticY c g) = 0
      rw [map_zero, zero_add, show algebraMap k[X] R (Polynomial.X ^ 2 * d) * hyperellipticY c g =
          hyperellipticX c g ^ 2 * (algebraMap k[X] R d * hyperellipticY c g) from by
        rw [map_mul, show algebraMap k[X] R (Polynomial.X ^ 2) = hyperellipticX c g ^ 2 from by rw [map_pow]; rfl, mul_assoc]]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (I.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _))))
  let inv : Q × Q →ₗ[k] R ⧸ I := inv1.coprod inv2
  refine LinearEquiv.ofLinearMap fwd inv ?_ ?_
  · apply LinearMap.prod_ext
    · apply LinearMap.ext; intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hrepr : B.repr (algebraMap k[X] R p + algebraMap k[X] R 0 * hyperellipticY c g) 0 = p ∧
          B.repr (algebraMap k[X] R p + algebraMap k[X] R 0 * hyperellipticY c g) 1 = 0 := by
        have hrec := (B.sum_repr (algebraMap k[X] R p + algebraMap k[X] R 0 * hyperellipticY c g)).symm
        rw [Fin.sum_univ_two, hyperellipticBasis_zero, hyperellipticBasis_one,
          Algebra.smul_def, mul_one, Algebra.smul_def] at hrec
        exact hyperelliptic_coords_inj c g hrec.symm
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.id_apply, inv,
        LinearMap.coprod_apply, map_zero, add_zero]
      change (mkQ (B.repr (algebraMap k[X] R p + algebraMap k[X] R 0 * hyperellipticY c g) 0),
              mkQ (B.repr (algebraMap k[X] R p + algebraMap k[X] R 0 * hyperellipticY c g) 1)) =
        (Ideal.Quotient.mk _ p, 0)
      rw [hrepr.1, hrepr.2, map_zero]; rfl
    · apply LinearMap.ext; intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hrepr : B.repr (algebraMap k[X] R 0 + algebraMap k[X] R p * hyperellipticY c g) 0 = 0 ∧
          B.repr (algebraMap k[X] R 0 + algebraMap k[X] R p * hyperellipticY c g) 1 = p := by
        have hrec := (B.sum_repr (algebraMap k[X] R 0 + algebraMap k[X] R p * hyperellipticY c g)).symm
        rw [Fin.sum_univ_two, hyperellipticBasis_zero, hyperellipticBasis_one,
          Algebra.smul_def, mul_one, Algebra.smul_def] at hrec
        exact hyperelliptic_coords_inj c g hrec.symm
      simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.id_apply, inv,
        LinearMap.coprod_apply, map_zero, zero_add]
      change (mkQ (B.repr (algebraMap k[X] R 0 + algebraMap k[X] R p * hyperellipticY c g) 0),
              mkQ (B.repr (algebraMap k[X] R 0 + algebraMap k[X] R p * hyperellipticY c g) 1)) =
        (0, Ideal.Quotient.mk _ p)
      rw [hrepr.1, hrepr.2, map_zero]; rfl
  · apply LinearMap.ext; intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (algebraMap k[X] R (B.repr r 0) + algebraMap k[X] R 0 * hyperellipticY c g) +
        Ideal.Quotient.mk I (algebraMap k[X] R 0 + algebraMap k[X] R (B.repr r 1) * hyperellipticY c g) =
      Ideal.Quotient.mk I r
    rw [map_zero (algebraMap k[X] R), zero_mul, add_zero, zero_add, ← map_add]
    congr 1
    have hrec := B.sum_repr r
    rw [Fin.sum_univ_two, hyperellipticBasis_zero, hyperellipticBasis_one,
      Algebra.smul_def, mul_one, Algebra.smul_def] at hrec
    exact hrec

/-! ## Section 2: Pure-Ring Algebraic Reductions for the Even-Degree Case -/

/-- If `w' - w` lies in both primes `Qp` (where `u = 0, w = γ`) and `Qn` (where `u = 0, w = -γ`)
in the localization `S` away from `s1 = 1 + b * u1`, then `w' - w ∈ Ideal.span {u}`. -/
lemma even_w_sub_mem_u_of_mem_primes {k : Type u} [Field k]
    {c b γ : k} (h2 : (2 : k) ≠ 0) (hγ_ne : γ ≠ 0) (fInf : Polynomial k)
    {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    [Algebra B S] [IsScalarTower k B S]
    (eR1 : HyperellipticAffineRing c fInf ≃ₐ[k] B)
    (r_map : B →ₐ[k] S) (hr_eq : ∀ x, r_map x = algebraMap B S x)
    (s1 : B) (hs1 : s1 = 1 + algebraMap k B b * eR1 (hyperellipticX c fInf))
    [IsLocalization.Away s1 S]
    (Qp Qn : Ideal S) [Qp.IsPrime] [Qn.IsPrime]
    {w' : S}
    (hww_Qp : w' - r_map (eR1 (hyperellipticY c fInf)) ∈ Qp)
    (hww_Qn : w' - r_map (eR1 (hyperellipticY c fInf)) ∈ Qn)
    (hu_Qp : r_map (eR1 (hyperellipticX c fInf)) ∈ Qp)
    (hu_Qn : r_map (eR1 (hyperellipticX c fInf)) ∈ Qn)
    (hwp_Qp : r_map (eR1 (hyperellipticY c fInf)) - algebraMap k S γ ∈ Qp)
    (hwn_Qn : r_map (eR1 (hyperellipticY c fInf)) + algebraMap k S γ ∈ Qn) :
    w' - r_map (eR1 (hyperellipticY c fInf)) ∈
      Ideal.span ({r_map (eR1 (hyperellipticX c fInf))} : Set S) := by
  let u1 : B := eR1 (hyperellipticX c fInf)
  let w1 : B := eR1 (hyperellipticY c fInf)
  let u : S := r_map u1
  let w : S := r_map w1
  obtain ⟨N, a, ha⟩ := IsLocalization.Away.surj s1 (w' - w)
  have ha' : (w' - w) * r_map s1 ^ N = r_map a := by rw [hr_eq, hr_eq]; exact ha
  obtain ⟨c0, c1, hmod_V1⟩ := hyperelliptic_mod_X_equiv c fInf eR1 a
  have hmod' : r_map a - (algebraMap k S c0 + algebraMap k S c1 * w) ∈ Ideal.span ({u} : Set S) := by
    have hm := Ideal.mem_map_of_mem r_map.toRingHom hmod_V1
    rw [Ideal.map_span, Set.image_singleton] at hm
    change r_map (a - (algebraMap k B c0 + algebraMap k B c1 * w1)) ∈ Ideal.span ({r_map u1} : Set S) at hm
    rw [map_sub, map_add, map_mul, r_map.commutes, r_map.commutes] at hm
    exact hm
  have hs1_mod : r_map s1 ^ N - 1 ∈ Ideal.span ({u} : Set S) := by
    have hs1_sub : r_map s1 - 1 = algebraMap k S b * u := by
      rw [hs1]; dsimp only [u, u1]; rw [map_add, map_one, map_mul, r_map.commutes]; ring
    obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (r_map s1) 1 N
    rw [one_pow, hs1_sub] at hd
    rw [hd]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
  have hww_mod : (w' - w) - (algebraMap k S c0 + algebraMap k S c1 * w) ∈ Ideal.span ({u} : Set S) := by
    have heq : (w' - w) - (algebraMap k S c0 + algebraMap k S c1 * w) =
        (r_map a - (algebraMap k S c0 + algebraMap k S c1 * w)) - (w' - w) * (r_map s1 ^ N - 1) := by
      calc (w' - w) - (algebraMap k S c0 + algebraMap k S c1 * w)
          = ((w' - w) * r_map s1 ^ N - (algebraMap k S c0 + algebraMap k S c1 * w)) -
            (w' - w) * (r_map s1 ^ N - 1) := by ring
        _ = (r_map a - (algebraMap k S c0 + algebraMap k S c1 * w)) -
            (w' - w) * (r_map s1 ^ N - 1) := by rw [ha']
    rw [heq]
    exact Ideal.sub_mem _ hmod' (Ideal.mul_mem_left _ _ hs1_mod)
  have hc_pos : c0 + c1 * γ = 0 := by
    by_contra hne
    have h1 : algebraMap k S c0 + algebraMap k S c1 * w ∈ Qp := by
      have hm := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu_Qp) hww_mod
      have hsub := Qp.sub_mem (hww_Qp : w' - w ∈ Qp) hm
      rwa [show (w' - w) - ((w' - w) - (algebraMap k S c0 + algebraMap k S c1 * w)) =
        algebraMap k S c0 + algebraMap k S c1 * w by ring] at hsub
    have hval : algebraMap k S (c0 + c1 * γ) ∈ Qp := by
      have heq : algebraMap k S (c0 + c1 * γ) =
          (algebraMap k S c0 + algebraMap k S c1 * w) - algebraMap k S c1 * (w - algebraMap k S γ) := by
        rw [map_add, map_mul]; ring
      rw [heq]; exact Qp.sub_mem h1 (Qp.mul_mem_left _ hwp_Qp)
    exact (inferInstance : Qp.IsPrime).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hval ((Ne.isUnit hne).map (algebraMap k S)))
  have hc_neg : c0 - c1 * γ = 0 := by
    by_contra hne
    have h1 : algebraMap k S c0 + algebraMap k S c1 * w ∈ Qn := by
      have hm := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu_Qn) hww_mod
      have hsub := Qn.sub_mem (hww_Qn : w' - w ∈ Qn) hm
      rwa [show (w' - w) - ((w' - w) - (algebraMap k S c0 + algebraMap k S c1 * w)) =
        algebraMap k S c0 + algebraMap k S c1 * w by ring] at hsub
    have hval : algebraMap k S (c0 - c1 * γ) ∈ Qn := by
      have heq : algebraMap k S (c0 - c1 * γ) =
          (algebraMap k S c0 + algebraMap k S c1 * w) - algebraMap k S c1 * (w + algebraMap k S γ) := by
        rw [map_sub, map_mul]; ring
      rw [heq]; exact Qn.sub_mem h1 (Qn.mul_mem_left _ hwn_Qn)
    exact (inferInstance : Qn.IsPrime).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hval ((Ne.isUnit hne).map (algebraMap k S)))
  have hc0 : c0 = 0 := by
    have hsum : 2 * c0 = 0 := by linear_combination hc_pos + hc_neg
    exact (mul_eq_zero.mp hsum).resolve_left h2
  have hc1 : c1 = 0 := by
    have h1 : c1 * γ = 0 := by rw [hc0, zero_add] at hc_pos; exact hc_pos
    exact (mul_eq_zero.mp h1).resolve_right hγ_ne
  simpa [hc0, hc1] using hww_mod

/-- Upgrades `w' - w ∈ (u)` to `w' - w ∈ (u^2)` using `(w' - w)(w' + w) = c (fInf(u') - fInf(u)) ∈ (u^2)`. -/
lemma even_w_sub_mem_u_sq {k : Type u} [Field k] {c : k} (h2 : (2 : k) ≠ 0) (hc : c ≠ 0)
    (fInf g1 : Polynomial k) (hg1 : fInf = 1 + Polynomial.X * g1)
    {S : Type u} [CommRing S] [Algebra k S] {u w u' w' : S}
    (hspan_u2 : Ideal.span ({u' - u} : Set S) = Ideal.span ({u ^ 2} : Set S))
    (hw_sq : w ^ 2 = algebraMap k S c * Polynomial.aeval u fInf)
    (hw'_sq : w' ^ 2 = algebraMap k S c * Polynomial.aeval u' fInf)
    (hww_mem_u : w' - w ∈ Ideal.span ({u} : Set S)) :
    w' - w ∈ Ideal.span ({u ^ 2} : Set S) := by
  have hprod_mem : (w' - w) * (w' + w) ∈ Ideal.span ({u ^ 2} : Set S) := by
    have heq : (w' - w) * (w' + w) = algebraMap k S c * (Polynomial.aeval u' fInf - Polynomial.aeval u fInf) := by
      calc (w' - w) * (w' + w) = w' ^ 2 - w ^ 2 := by ring
        _ = algebraMap k S c * (Polynomial.aeval u' fInf - Polynomial.aeval u fInf) := by
            rw [hw'_sq, hw_sq]; ring
    rw [heq]
    obtain ⟨d, hd⟩ := sub_dvd_aeval_sub fInf u' u
    rw [hd]
    have hu'_mem : u' - u ∈ Ideal.span ({u ^ 2} : Set S) := by
      rw [← hspan_u2]; exact Ideal.subset_span (Set.mem_singleton _)
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right d _ hu'_mem)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hww_mem_u
  have hsum_eq : w' + w = 2 * w + u * d := by
    calc w' + w = 2 * w + (w' - w) := by ring
      _ = 2 * w + u * d := by rw [hd]
  let z : S := 4 * algebraMap k S c * Polynomial.aeval u g1 - d ^ 2 * u
  have h4w : (w' + w) * (2 * w - u * d) = 4 * algebraMap k S c + u * z := by
    rw [hsum_eq]
    calc (2 * w + u * d) * (2 * w - u * d) = 4 * w ^ 2 - d ^ 2 * u ^ 2 := by ring
      _ = 4 * (algebraMap k S c * Polynomial.aeval u (1 + Polynomial.X * g1)) - d ^ 2 * u ^ 2 := by
          rw [hw_sq, ← hg1]
      _ = 4 * (algebraMap k S c * (1 + u * Polynomial.aeval u g1)) - d ^ 2 * u ^ 2 := by
          rw [map_add, map_one, map_mul, Polynomial.aeval_X]
      _ = 4 * algebraMap k S c + u * z := by dsimp only [z]; ring
  have hinv_mod : (w' + w) * ((2 * w - u * d) * (4 * algebraMap k S c - u * z)) =
      algebraMap k S ((4 * c) ^ 2) - u ^ 2 * z ^ 2 := by
    calc (w' + w) * ((2 * w - u * d) * (4 * algebraMap k S c - u * z))
        = ((w' + w) * (2 * w - u * d)) * (4 * algebraMap k S c - u * z) := by ring
      _ = (4 * algebraMap k S c + u * z) * (4 * algebraMap k S c - u * z) := by rw [h4w]
      _ = (4 * algebraMap k S c) ^ 2 - u ^ 2 * z ^ 2 := by ring
      _ = algebraMap k S ((4 * c) ^ 2) - u ^ 2 * z ^ 2 := by
          rw [map_pow, map_mul, map_ofNat]
  have hmul_mem : algebraMap k S ((4 * c) ^ 2) * (w' - w) ∈ Ideal.span ({u ^ 2} : Set S) := by
    have h1 := Ideal.mul_mem_right ((2 * w - u * d) * (4 * algebraMap k S c - u * z)) _ hprod_mem
    rw [mul_assoc, hinv_mod, mul_sub] at h1
    have h2' : (w' - w) * (u ^ 2 * z ^ 2) ∈ Ideal.span ({u ^ 2} : Set S) := by
      rw [show (w' - w) * (u ^ 2 * z ^ 2) = u ^ 2 * ((w' - w) * z ^ 2) by ring]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have h3 := Ideal.add_mem _ h1 h2'
    simpa [mul_comm] using h3
  have h4c_ne : (4 * c) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2) hc)
  have hunit : IsUnit (algebraMap k S ((4 * c) ^ 2)) := (Ne.isUnit h4c_ne).map (algebraMap k S)
  simpa [← mul_assoc, hunit.val_inv_mul] using
    Ideal.mul_mem_left _ ((hunit.unit⁻¹ : Sˣ) : S) hmul_mem

/-- Computes `finrank k (S ⧸ (u^2)) = 4` when `S = B[1 / (1 + b * u1)]` and `B ≃ₐ[k] HyperellipticAffineRing c fInf`. -/
lemma finrank_away_quot_u_sq_eq_four {k : Type u} [Field k] (c b : k) (fInf : Polynomial k)
    {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
    [Algebra B S] [IsScalarTower k B S]
    (eR1 : HyperellipticAffineRing c fInf ≃ₐ[k] B)
    (r_map : B →ₐ[k] S) (hr_eq : ∀ x, r_map x = algebraMap B S x)
    (s1 : B) (hs1 : s1 = 1 + algebraMap k B b * eR1 (hyperellipticX c fInf))
    [IsLocalization.Away s1 S] :
    Module.finrank k (S ⧸ Ideal.span ({r_map (eR1 (hyperellipticX c fInf)) ^ 2} : Set S)) = 4 := by
  let R1 := HyperellipticAffineRing c fInf
  let u1 : B := eR1 (hyperellipticX c fInf)
  let u : S := r_map u1
  let I1 : Ideal R1 := Ideal.span ({hyperellipticX c fInf ^ 2} : Set R1)
  let Iu : Ideal S := Ideal.span ({u ^ 2} : Set S)
  let fwd_R1 : R1 →ₐ[k] S ⧸ Iu := (Ideal.Quotient.mkₐ k Iu).comp (r_map.comp eR1.toAlgHom)
  let fwd : (R1 ⧸ I1) →ₐ[k] (S ⧸ Iu) := Ideal.Quotient.liftₐ I1 fwd_R1 (by
    intro r hr
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hr
    change Ideal.Quotient.mk Iu (r_map (eR1 (hyperellipticX c fInf ^ 2 * d))) = 0
    rw [map_mul, map_pow, map_mul, map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
  let g_V1 : B →ₐ[k] (R1 ⧸ I1) := (Ideal.Quotient.mkₐ k I1).comp eR1.symm.toAlgHom
  have hs1_unit_Q : IsUnit (g_V1 s1) := by
    let inv_s : R1 ⧸ I1 := Ideal.Quotient.mk I1 (1 - algebraMap k R1 b * hyperellipticX c fInf)
    refine isUnit_iff_exists_inv.mpr ⟨inv_s, ?_⟩
    change Ideal.Quotient.mk I1 (eR1.symm s1) * Ideal.Quotient.mk I1 (1 - algebraMap k R1 b * hyperellipticX c fInf) = 1
    have hs1_R1 : eR1.symm s1 = 1 + algebraMap k R1 b * hyperellipticX c fInf := by
      rw [hs1, map_add, map_one, map_mul, eR1.symm.commutes, eR1.symm_apply_apply]
    rw [hs1_R1, ← map_mul, show (1 + algebraMap k R1 b * hyperellipticX c fInf) *
      (1 - algebraMap k R1 b * hyperellipticX c fInf) =
      1 - algebraMap k R1 (b ^ 2) * hyperellipticX c fInf ^ 2 by rw [map_pow]; ring]
    rw [map_sub, map_one, map_mul]
    have h0 : Ideal.Quotient.mk I1 (hyperellipticX c fInf ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [h0, mul_zero, sub_zero]
  let bwd_S : S →ₐ[k] (R1 ⧸ I1) := IsLocalization.Away.liftAlgHom (S := S) (f := g_V1) s1 hs1_unit_Q
  have hbwd_S_eq : ∀ x : B, bwd_S (algebraMap B S x) = g_V1 x :=
    fun x => IsLocalization.Away.lift_eq s1 (g := g_V1.toRingHom) hs1_unit_Q x
  let bwd : (S ⧸ Iu) →ₐ[k] (R1 ⧸ I1) := Ideal.Quotient.liftₐ Iu bwd_S (by
    intro s hs
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hs
    rw [map_mul, map_pow]
    have hu0 : bwd_S u ^ 2 = 0 := by
      dsimp only [u]; rw [hr_eq, hbwd_S_eq]
      change Ideal.Quotient.mk I1 (eR1.symm u1) ^ 2 = 0
      rw [← map_pow, show eR1.symm u1 = hyperellipticX c fInf from eR1.symm_apply_apply _]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hu0, zero_mul])
  let eQ : (S ⧸ Iu) ≃ₐ[k] (R1 ⧸ I1) := AlgEquiv.ofAlgHom bwd fwd
    (by
      apply Ideal.Quotient.algHom_ext k; apply AlgHom.ext; intro r
      change bwd_S (r_map (eR1 r)) = Ideal.Quotient.mk I1 r
      rw [hr_eq, hbwd_S_eq]
      change Ideal.Quotient.mk I1 (eR1.symm (eR1 r)) = _
      rw [eR1.symm_apply_apply])
    (by
      apply Ideal.Quotient.algHom_ext k
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers s1)
      apply RingHom.ext; intro x
      change fwd (bwd_S (algebraMap B S x)) = Ideal.Quotient.mk Iu (algebraMap B S x)
      rw [hbwd_S_eq, ← hr_eq]
      change Ideal.Quotient.mk Iu (r_map (eR1 (eR1.symm x))) = Ideal.Quotient.mk Iu (r_map x)
      rw [eR1.apply_symm_apply])
  rw [LinearEquiv.finrank_eq (eQ.toLinearEquiv.trans (hyperellipticQuotXSqEquiv c fInf))]
  have hX2_ne : (Polynomial.X ^ 2 : k[X]) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hfin2 : Module.finrank k (k[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set k[X])) = 2 := by
    rw [finrank_poly_quot_span hX2_ne, Polynomial.natDegree_X_pow]
  have _ : Module.Finite k (k[X] ⧸ Ideal.span ({Polynomial.X ^ 2} : Set k[X])) :=
    Module.finite_of_finrank_pos (by rw [hfin2]; omega)
  rw [Module.finrank_prod, hfin2]

end SimplyBranched.Conductors.DDMM
