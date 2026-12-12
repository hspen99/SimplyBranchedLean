/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ComponentTraceFixedPtEvenHelpers

/-!
# Fixed-Point Intersection Number: Even-Degree Case (`V(φ) = 4`)

Provides:
1. `even_inf_fibre_subset_pair`: the `u1 = 0` fibre over `∞` on `V1` is contained in `{x_pos, x_neg}`.
2. `hyperelliptic_fixedPointIntersection_even`: when `b ≠ 0` and `Even f.natDegree`,
   `CurveGraph.fixedPointIntersection C.str hdim φ.hom hφ_over = 4`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-- On the infinity chart `V1` of an even-degree hyperelliptic curve (`fInf = 1 + X * g1`,
`γ ^ 2 = c`), the fibre `{x ∈ V1 | u1 ∈ primeIdealOf x}` is contained in `{x_pos, x_neg}`. -/
private lemma even_inf_fibre_subset_pair {k : Type u} [Field k] {C : SmoothCurve k}
    (V1 : C.toScheme.affineOpens) [Algebra k Γ(C.toScheme, V1.1)]
    {c γ : k} (hγ : γ ^ 2 = c) (fInf g1 : Polynomial k)
    (hg1 : fInf = 1 + Polynomial.X * g1)
    (eR1 : HyperellipticAffineRing c fInf ≃ₐ[k] Γ(C.toScheme, V1.1))
    (hw1_sq : eR1 (hyperellipticY c fInf) ^ 2 =
      algebraMap k Γ(C.toScheme, V1.1) c * Polynomial.aeval (eR1 (hyperellipticX c fInf)) fInf)
    (ev_pos ev_neg : Γ(C.toScheme, V1.1) →ₐ[k] k)
    (hev_pos_u1 : ev_pos (eR1 (hyperellipticX c fInf)) = 0)
    (hev_neg_u1 : ev_neg (eR1 (hyperellipticX c fInf)) = 0)
    (hev_pos_w1 : ev_pos (eR1 (hyperellipticY c fInf)) = γ)
    (hev_neg_w1 : ev_neg (eR1 (hyperellipticY c fInf)) = -γ) :
    {x : C.toScheme | ∃ hx : x ∈ V1.1,
        eR1 (hyperellipticX c fInf) ∈ (V1.2.primeIdealOf ⟨x, hx⟩).asIdeal} ⊆
      {V1.2.fromSpec.base ⟨RingHom.ker ev_pos.toRingHom, RingHom.ker_isPrime _⟩,
       V1.2.fromSpec.base ⟨RingHom.ker ev_neg.toRingHom, RingHom.ker_isPrime _⟩} := by
  let u1 := eR1 (hyperellipticX c fInf)
  let w1 := eR1 (hyperellipticY c fInf)
  let P_pos : PrimeSpectrum Γ(C.toScheme, V1.1) := ⟨RingHom.ker ev_pos.toRingHom, RingHom.ker_isPrime _⟩
  let P_neg : PrimeSpectrum Γ(C.toScheme, V1.1) := ⟨RingHom.ker ev_neg.toRingHom, RingHom.ker_isPrime _⟩
  rintro x ⟨hx1, hu1_Q⟩
  let Q := V1.2.primeIdealOf ⟨x, hx1⟩
  have hprod : (w1 - algebraMap k _ γ) * (w1 + algebraMap k _ γ) ∈ Q.asIdeal := by
    have heq : (w1 - algebraMap k _ γ) * (w1 + algebraMap k _ γ) =
        algebraMap k _ c * u1 * Polynomial.aeval u1 g1 := by
      calc (w1 - algebraMap k _ γ) * (w1 + algebraMap k _ γ)
          = w1 ^ 2 - (algebraMap k _ γ) ^ 2 := by ring
        _ = algebraMap k _ c * Polynomial.aeval u1 (1 + Polynomial.X * g1) - algebraMap k _ (γ ^ 2) := by
            rw [hw1_sq, ← hg1, map_pow]
        _ = algebraMap k _ c * (1 + u1 * Polynomial.aeval u1 g1) - algebraMap k _ c := by
            rw [map_add, map_one, map_mul, Polynomial.aeval_X, hγ]
        _ = algebraMap k _ c * u1 * Polynomial.aeval u1 g1 := by ring
    rw [heq]
    exact Q.asIdeal.mul_mem_right _ (Q.asIdeal.mul_mem_left _ hu1_Q)
  have hfrom : x = V1.2.fromSpec.base Q := (V1.2.fromSpec_primeIdealOf ⟨x, hx1⟩).symm
  rcases Q.isPrime.mem_or_mem hprod with hpos | hneg
  · left; rw [hfrom]; congr 1
    have hle : P_pos.asIdeal ≤ Q.asIdeal := by
      intro z hz
      obtain ⟨a1, a2, hmod'⟩ := hyperelliptic_mod_X_equiv c fInf eR1 z
      have hev0 : a1 + a2 * γ = 0 := by
        have hz0 : ev_pos z = 0 := hz
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmod'
        have hsub := congrArg ev_pos hd
        simp only [map_sub, map_add, map_mul, AlgHom.commutes, hz0, hev_pos_u1, hev_pos_w1,
          zero_mul, zero_sub, neg_eq_zero] at hsub
        exact hsub
      have hdiff : algebraMap k Γ(C.toScheme, V1.1) a1 + algebraMap k _ a2 * w1 =
          algebraMap k _ a2 * (w1 - algebraMap k _ γ) := by
        have ha1 : a1 = -(a2 * γ) := eq_neg_of_add_eq_zero_left hev0
        rw [ha1, map_neg, map_mul]; ring
      have h1 : z - (algebraMap k _ a1 + algebraMap k _ a2 * w1) ∈ Q.asIdeal :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu1_Q) hmod'
      have h2' : algebraMap k _ a1 + algebraMap k _ a2 * w1 ∈ Q.asIdeal := by
        rw [hdiff]; exact Q.asIdeal.mul_mem_left _ hpos
      simpa using Q.asIdeal.add_mem h1 h2'
    have hmax : P_pos.asIdeal.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective ev_pos.toRingHom fun a => ⟨algebraMap k _ a, ev_pos.commutes a⟩
    exact PrimeSpectrum.ext (hmax.eq_of_le Q.isPrime.ne_top hle).symm
  · right; rw [hfrom]; congr 1
    have hle : P_neg.asIdeal ≤ Q.asIdeal := by
      intro z hz
      obtain ⟨a1, a2, hmod'⟩ := hyperelliptic_mod_X_equiv c fInf eR1 z
      have hev0 : a1 + a2 * (-γ) = 0 := by
        have hz0 : ev_neg z = 0 := hz
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmod'
        have hsub := congrArg ev_neg hd
        simp only [map_sub, map_add, map_mul, AlgHom.commutes, hz0, hev_neg_u1, hev_neg_w1,
          zero_mul, zero_sub, neg_eq_zero] at hsub
        exact hsub
      have hdiff : algebraMap k Γ(C.toScheme, V1.1) a1 + algebraMap k _ a2 * w1 =
          algebraMap k _ a2 * (w1 + algebraMap k _ γ) := by
        have ha1 : a1 = a2 * γ := by linear_combination hev0
        rw [ha1, map_mul]; ring
      have h1 : z - (algebraMap k _ a1 + algebraMap k _ a2 * w1) ∈ Q.asIdeal :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu1_Q) hmod'
      have h2' : algebraMap k _ a1 + algebraMap k _ a2 * w1 ∈ Q.asIdeal := by
        rw [hdiff]; exact Q.asIdeal.mul_mem_left _ hneg
      simpa using Q.asIdeal.add_mem h1 h2'
    have hmax : P_neg.asIdeal.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective ev_neg.toRingHom fun a => ⟨algebraMap k _ a, ev_neg.commutes a⟩
    exact PrimeSpectrum.ext (hmax.eq_of_le Q.isPrime.ne_top hle).symm

/-- When `b ≠ 0` and `Even f.natDegree`, `V(φ) = 4`. -/
theorem hyperelliptic_fixedPointIntersection_even {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {k : Type u} [Field k] [IsAlgClosed k] [CharP k p]
    {C : SmoothCurve k} (π : CurveCover k C (projectiveLine k)) (c : k) (f : Polynomial k)
    (hmodel : IsHyperellipticAffineModel π c f)
    (φ : C.toScheme ≅ C.toScheme)
    (ψ : (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme)
    (ψ_A1 : Polynomial k ≃ₐ[k] Polynomial k)
    (hφ_over : φ.hom ≫ C.str = C.str)
    (hψ_over : ψ.hom ≫ (projectiveLine k).str = (projectiveLine k).str)
    (hcomm : φ.hom ≫ π.toHom = π.toHom ≫ ψ.hom)
    (hψ_A1 : (A1Open (Spec (.of k))).ι ≫ ψ.hom =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom ψ_A1.toRingHom) ≫
        (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι)
    (hp_ord : ∃ m : ℕ, (isoPow φ (p ^ m)).hom = 𝟙 C.toScheme)
    {b : k} (hb : b ≠ 0) (hψ_X : ψ_A1 Polynomial.X = Polynomial.X + Polynomial.C b)
    (heven : Even f.natDegree) :
    let _ : IsCurve k C.str := smoothCurve_isCurve C
    CurveGraph.fixedPointIntersection C.str (IsCurve.topologicalKrullDim_eq_one (f := C.str)).le
      φ.hom hφ_over = 4 := by
  intro _
  have h2 : (2 : k) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have ⟨hc, hf_monic, _, _, _⟩ := hmodel
  obtain ⟨m, hm⟩ := hp_ord
  obtain ⟨-, e1, -, he1, -⟩ := exists_hyperellipticInfChart h2 π c f hmodel
  have hmoved := exists_moved_point_of_b_ne_zero π φ ψ ψ_A1 hcomm hψ_A1 hb hψ_X
  have : Stacks.Divisors.IsPullbackDefined (CurveGraph.graph C.str φ.hom hφ_over)
      (CurveGraph.diagonalDivisor C.str) :=
    CurveGraph.isPullbackDefined_graph_diagonalDivisor C.str φ.hom hφ_over hmoved
  rw [CurveGraph.fixedPointIntersection_eq_finrank C.str
    (IsCurve.topologicalKrullDim_eq_one (f := C.str)).le φ.hom hφ_over]
  have : IsAffineHom π.toHom := @IsFinite.toIsAffineHom _ _ π.toHom π.finite
  let P1 := (projectiveLine k).toScheme
  let U1 : P1.affineOpens := ⟨InfOpen (Spec (.of k)), isAffineOpen_InfOpen k⟩
  let V1 : C.toScheme.affineOpens := ⟨π.toHom ⁻¹ᵁ U1.1, U1.2.preimage π.toHom⟩
  let uCoord : Γ(P1, U1.1) := InfCoord k
  let fInf := ctHyperellipticInfPoly f
  let R1 := HyperellipticAffineRing c fInf
  let _ : Algebra k Γ(P1, U1.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (projectiveLine k).str.appTop ≫
      P1.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  let _ : Algebra k Γ(C.toScheme, V1.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appTop ≫
      C.toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  let eR1 : R1 ≃ₐ[k] Γ(C.toScheme, V1.1) := infChartAlgEquiv π c f e1 he1
  let sU : Γ(P1, U1.1) := 1 + algebraMap k Γ(P1, U1.1) b * uCoord
  let W_U : P1.Opens := P1.basicOpen sU
  have hW_U_le : W_U ≤ U1.1 := P1.basicOpen_le sU
  obtain ⟨hW_U, hψ_rel⟩ :
      ∃ hW : W_U ≤ ψ.hom ⁻¹ᵁ U1.1,
        ψ.hom.appLE U1.1 W_U hW uCoord * P1.presheaf.map (homOfLE hW_U_le).op sU =
          P1.presheaf.map (homOfLE hW_U_le).op uCoord :=
    psi_on_infOpen_basicOpen ψ ψ_A1 hψ_over hψ_A1 hb hψ_X
  let u1 : Γ(C.toScheme, V1.1) := eR1 (hyperellipticX c fInf)
  let w1 : Γ(C.toScheme, V1.1) := eR1 (hyperellipticY c fInf)
  have hu1_eq : u1 = π.toHom.app U1.1 uCoord := infChartAlgEquiv_X π c f e1 he1
  let s1 : Γ(C.toScheme, V1.1) := 1 + algebraMap k Γ(C.toScheme, V1.1) b * u1
  have hs1_eq : s1 = π.toHom.app U1.1 sU := by
    dsimp only [s1, sU]
    rw [map_add, map_one, map_mul, hu1_eq]
    congr 2
    have hnat := congrArg (fun φ => φ ((projectiveLine k).str.appTop ((Scheme.ΓSpecIso (.of k)).inv b)))
      (π.toHom.naturality (homOfLE (le_top : U1.1 ≤ ⊤)).op)
    simp only [CommRingCat.comp_apply] at hnat
    change C.toScheme.presheaf.map (homOfLE le_top).op (C.str.appTop _) = _
    rw [← π.over, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact (congrArg (fun m => C.toScheme.presheaf.map m _) (Subsingleton.elim _ _)).trans hnat.symm
  let V' : C.toScheme.affineOpens := ⟨C.toScheme.basicOpen s1, V1.2.basicOpen s1⟩
  have hV'1 : V'.1 ≤ V1.1 := C.toScheme.basicOpen_le s1
  have hV'_eq_pre : V'.1 = π.toHom ⁻¹ᵁ W_U := by
    dsimp only [V', W_U]; rw [hs1_eq, Scheme.preimage_basicOpen]
  have hV'φ : V'.1 ≤ φ.hom ⁻¹ᵁ V1.1 := by
    rw [hV'_eq_pre]
    intro x hx
    change π.toHom.base (φ.hom.base x) ∈ U1.1
    have h1 := congrArg (fun g : C.toScheme ⟶ P1 => g.base x) hcomm
    change π.toHom.base (φ.hom.base x) = ψ.hom.base (π.toHom.base x) at h1
    rw [h1]; exact hW_U hx
  have hsupp : ((CurveGraph.fixedPointLocus C.str φ.hom hφ_over).support : Set C.toScheme) ⊆ V'.1 := by
    intro z hz
    obtain ⟨-, hy1, hu_mem⟩ :=
      fixedPointLocus_support_subset_inf π c f hmodel φ ψ ψ_A1 hφ_over hcomm hψ_A1 hb hψ_X hz
    rw [hV'_eq_pre]
    change π.toHom.base z ∈ W_U
    rw [mem_basicOpen_iff_notMem_primeIdealOf U1.2 ⟨π.toHom.base z, hy1⟩ sU]
    intro hsU_mem
    have hu_mem' : uCoord ∈ (U1.2.primeIdealOf ⟨π.toHom.base z, hy1⟩).asIdeal := hu_mem
    have h1_mem : (1 : Γ(P1, U1.1)) ∈ (U1.2.primeIdealOf ⟨π.toHom.base z, hy1⟩).asIdeal := by
      simpa [sU] using Ideal.sub_mem _ hsU_mem
        (Ideal.mul_mem_left _ (algebraMap k Γ(P1, U1.1) b) hu_mem')
    exact (U1.2.primeIdealOf ⟨π.toHom.base z, hy1⟩).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  let _ : Algebra k Γ(C.toScheme, V'.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appTop ≫
      C.toScheme.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  let _ : Algebra k Γ((CurveGraph.fixedPointLocus C.str φ.hom hφ_over).subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫
      ((CurveGraph.fixedPointLocus C.str φ.hom hφ_over).subschemeι ≫ C.str).appTop).hom.toAlgebra
  let eZ := subschemeGlobalSectionsEquivQuotient C.str (CurveGraph.fixedPointLocus C.str φ.hom hφ_over)
    V' hsupp
  rw [LinearEquiv.finrank_eq eZ.toLinearEquiv]
  let S := Γ(C.toScheme, V'.1)
  let _ : Algebra Γ(C.toScheme, V1.1) S := (C.toScheme.presheaf.map (homOfLE hV'1).op).hom.toAlgebra
  have : IsScalarTower k Γ(C.toScheme, V1.1) S :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change (C.toScheme.presheaf.map (homOfLE le_top).op) (C.str.appTop _) =
        (C.toScheme.presheaf.map (homOfLE le_top).op ≫ C.toScheme.presheaf.map (homOfLE hV'1).op)
          (C.str.appTop _)
      rw [← Functor.map_comp]
      exact congrArg (fun m => C.toScheme.presheaf.map m _) (Subsingleton.elim _ _)
  have : IsLocalization.Away s1 S := V1.2.isLocalization_basicOpen s1
  let r_map : Γ(C.toScheme, V1.1) →ₐ[k] S :=
    { toRingHom := (C.toScheme.presheaf.map (homOfLE hV'1).op).hom
      commutes' := fun a => by
        change (C.toScheme.presheaf.map (homOfLE le_top).op ≫
            C.toScheme.presheaf.map (homOfLE hV'1).op) (C.str.appTop _) =
          C.toScheme.presheaf.map (homOfLE le_top).op (C.str.appTop _)
        rw [← Functor.map_comp]
        exact congrArg (fun m => C.toScheme.presheaf.map m _) (Subsingleton.elim _ _) }
  let φ_map : Γ(C.toScheme, V1.1) →ₐ[k] S :=
    { toRingHom := (φ.hom.appLE V1.1 V'.1 hV'φ).hom
      commutes' := fun a => by
        change (C.toScheme.presheaf.map (homOfLE le_top).op ≫ φ.hom.appLE V1.1 V'.1 hV'φ)
            (C.str.appTop _) =
          C.toScheme.presheaf.map (homOfLE le_top).op (C.str.appTop _)
        rw [Scheme.Hom.map_appLE]
        change (C.str.appTop ≫ φ.hom.appTop ≫ C.toScheme.presheaf.map (homOfLE le_top).op) _ = _
        rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hφ_over]; rfl }
  let u : S := r_map u1
  let w : S := r_map w1
  let u' : S := φ_map u1
  let w' : S := φ_map w1
  have hIZ_eq : (CurveGraph.fixedPointLocus C.str φ.hom hφ_over).ideal V' =
      Ideal.span ({u' - u, w' - w} : Set S) := by
    rw [fixedPointLocus_ideal_on_chart φ hφ_over V1 V' hV'1 hV'φ]
    exact ideal_span_sub_hyperelliptic c fInf eR1 r_map φ_map
  -- Relation `u' * (1 + b * u) = u` and `Ideal.span {u' - u} = Ideal.span {u ^ 2}`.
  have hu'_rel : u' * (1 + algebraMap k S b * u) = u := by
    have hnat_ψ := congrArg (π.toHom.appLE W_U V'.1 (le_of_eq hV'_eq_pre)) hψ_rel
    rw [map_mul] at hnat_ψ
    have hlhs1 : π.toHom.appLE W_U V'.1 (le_of_eq hV'_eq_pre) (ψ.hom.appLE U1.1 W_U hW_U uCoord) = u' := by
      change (ψ.hom.appLE U1.1 W_U hW_U ≫ π.toHom.appLE W_U V'.1 (le_of_eq hV'_eq_pre)) uCoord =
        φ.hom.appLE V1.1 V'.1 hV'φ u1
      rw [hu1_eq]
      change (ψ.hom.appLE U1.1 W_U hW_U ≫ π.toHom.appLE W_U V'.1 (le_of_eq hV'_eq_pre)) uCoord =
        (π.toHom.app U1.1 ≫ φ.hom.appLE V1.1 V'.1 hV'φ) uCoord
      have hfg : ∀ {f g : C.toScheme ⟶ P1} (h : f = g)
          (e₁ : V'.1 ≤ f ⁻¹ᵁ U1.1) (e₂ : V'.1 ≤ g ⁻¹ᵁ U1.1),
          f.appLE U1.1 V'.1 e₁ = g.appLE U1.1 V'.1 e₂ := by rintro f _ rfl _ _; rfl
      rw [Scheme.Hom.appLE_comp_appLE, ← Scheme.Hom.comp_appLE φ.hom π.toHom U1.1 V'.1 hV'φ]
      exact congrArg (fun m => m uCoord) (hfg hcomm.symm _ hV'φ)
    have hlhs2 : π.toHom.appLE W_U V'.1 (le_of_eq hV'_eq_pre)
        (P1.presheaf.map (homOfLE hW_U_le).op sU) = 1 + algebraMap k S b * u := by
      change (P1.presheaf.map (homOfLE hW_U_le).op ≫ π.toHom.appLE W_U V'.1 (le_of_eq hV'_eq_pre)) sU = _
      rw [Scheme.Hom.map_appLE]
      change r_map (π.toHom.app U1.1 sU) = _
      rw [← hs1_eq]; dsimp only [s1, u]; rw [map_add, map_one, map_mul, r_map.commutes]
    have hrhs : π.toHom.appLE W_U V'.1 (le_of_eq hV'_eq_pre)
        (P1.presheaf.map (homOfLE hW_U_le).op uCoord) = u := by
      change (P1.presheaf.map (homOfLE hW_U_le).op ≫ π.toHom.appLE W_U V'.1 (le_of_eq hV'_eq_pre)) uCoord = _
      rw [Scheme.Hom.map_appLE]
      change r_map (π.toHom.app U1.1 uCoord) = _
      rw [← hu1_eq]
    rw [hlhs1, hlhs2, hrhs] at hnat_ψ; exact hnat_ψ
  have ht_unit : IsUnit (1 + algebraMap k S b * u) := by
    have h1 : r_map s1 = 1 + algebraMap k S b * u := by
      dsimp only [s1, u]; rw [map_add, map_one, map_mul, r_map.commutes]
    rw [← h1]; exact IsLocalization.Away.algebraMap_isUnit s1
  let tInv : S := ((ht_unit.unit⁻¹ : Sˣ) : S)
  have ht_inv : (1 + algebraMap k S b * u) * tInv = 1 := ht_unit.mul_val_inv
  have hu'eq : u' = u * tInv := by
    calc u' = u' * ((1 + algebraMap k S b * u) * tInv) := by rw [ht_inv, mul_one]
      _ = (u' * (1 + algebraMap k S b * u)) * tInv := by ring
      _ = u * tInv := by rw [hu'_rel]
  have hu'_sub_u : u' - u = -(algebraMap k S b) * tInv * u ^ 2 := by
    calc u' - u = u * tInv - u * ((1 + algebraMap k S b * u) * tInv) := by rw [hu'eq, ht_inv, mul_one]
      _ = -(algebraMap k S b) * tInv * u ^ 2 := by ring
  have hspan_u2 : Ideal.span ({u' - u} : Set S) = Ideal.span ({u ^ 2} : Set S) := by
    have hunit_coeff : IsUnit (-(algebraMap k S b) * tInv) :=
      (((Ne.isUnit hb).map (algebraMap k S)).neg).mul ht_unit.unit⁻¹.isUnit
    rw [hu'_sub_u]; exact ideal_span_unit_mul_eq hunit_coeff
  -- Factor `fInf = 1 + X * g1`, pick `γ : k` with `γ ^ 2 = c`, and obtain `w1^2 = c * fInf(u1)`.
  have hfInf0 : fInf.eval 0 = 1 := ctHyperellipticInfPoly_eval_zero_of_even hf_monic heven
  obtain ⟨g1, hg1⟩ : ∃ g1 : k[X], fInf = 1 + Polynomial.X * g1 := by
    obtain ⟨g1, hg1⟩ := Polynomial.dvd_iff_isRoot.mpr (show (fInf - 1).IsRoot 0 by
      simp [Polynomial.IsRoot, hfInf0])
    refine ⟨g1, ?_⟩
    have : fInf - 1 = Polynomial.X * g1 := by simpa using hg1
    calc fInf = 1 + (fInf - 1) := by ring
      _ = 1 + Polynomial.X * g1 := by rw [this]
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c zero_lt_two
  have hγ_ne : γ ≠ 0 := fun h0 => hc (by rw [← hγ, h0]; norm_num)
  have hw1_sq : w1 ^ 2 = algebraMap k Γ(C.toScheme, V1.1) c * Polynomial.aeval u1 fInf := by
    have hsq := congrArg eR1 (hyperellipticY_sq c fInf)
    rw [map_pow, map_mul, map_mul] at hsq
    have hf : eR1 (algebraMap k[X] R1 fInf) = Polynomial.aeval u1 fInf := by
      have h1 : (eR1.toAlgHom.comp (IsScalarTower.toAlgHom k k[X] R1)) = Polynomial.aeval u1 := by
        apply Polynomial.algHom_ext
        change eR1 (hyperellipticX c fInf) = Polynomial.aeval u1 Polynomial.X
        rw [Polynomial.aeval_X]
      exact AlgHom.congr_fun h1 fInf
    have hc' : eR1 (algebraMap k[X] R1 (Polynomial.C c)) = algebraMap k Γ(C.toScheme, V1.1) c :=
      eR1.commutes c
    rw [hc', hf] at hsq
    exact hsq
  -- Construct the two points `x_pos, x_neg ∈ V' ⊆ V1` over `∞` and show `φ` fixes both.
  let ev_pos : Γ(C.toScheme, V1.1) →ₐ[k] k :=
    (hyperellipticEvalZero c fInf γ (by rw [hfInf0, mul_one, hγ])).comp eR1.symm.toAlgHom
  let ev_neg : Γ(C.toScheme, V1.1) →ₐ[k] k :=
    (hyperellipticEvalZero c fInf (-γ) (by rw [hfInf0, mul_one, neg_sq, hγ])).comp eR1.symm.toAlgHom
  let P_pos : PrimeSpectrum Γ(C.toScheme, V1.1) := ⟨RingHom.ker ev_pos.toRingHom, RingHom.ker_isPrime _⟩
  let P_neg : PrimeSpectrum Γ(C.toScheme, V1.1) := ⟨RingHom.ker ev_neg.toRingHom, RingHom.ker_isPrime _⟩
  let x_pos : C.toScheme := V1.2.fromSpec.base P_pos
  let x_neg : C.toScheme := V1.2.fromSpec.base P_neg
  have hx_pos_V1 : x_pos ∈ V1.1 := (V1.2.isoSpec.inv.base P_pos).2
  have hx_neg_V1 : x_neg ∈ V1.1 := (V1.2.isoSpec.inv.base P_neg).2
  have hP_pos_eq : V1.2.primeIdealOf ⟨x_pos, hx_pos_V1⟩ = P_pos := by
    change (V1.2.isoSpec.inv ≫ V1.2.isoSpec.hom).base P_pos = P_pos
    rw [Iso.inv_hom_id]; rfl
  have hP_neg_eq : V1.2.primeIdealOf ⟨x_neg, hx_neg_V1⟩ = P_neg := by
    change (V1.2.isoSpec.inv ≫ V1.2.isoSpec.hom).base P_neg = P_neg
    rw [Iso.inv_hom_id]; rfl
  have hev_pos_u1 : ev_pos u1 = 0 := by simp [ev_pos, u1, hyperellipticEvalZero_X]
  have hev_neg_u1 : ev_neg u1 = 0 := by simp [ev_neg, u1, hyperellipticEvalZero_X]
  have hev_pos_w1 : ev_pos w1 = γ := by simp [ev_pos, w1, hyperellipticEvalZero_Y]
  have hev_neg_w1 : ev_neg w1 = -γ := by simp [ev_neg, w1, hyperellipticEvalZero_Y]
  have hx_pos_V' : x_pos ∈ V'.1 := by
    rw [mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨x_pos, hx_pos_V1⟩ s1, hP_pos_eq]
    change ev_pos s1 ≠ 0; simp [s1, hev_pos_u1]
  have hx_neg_V' : x_neg ∈ V'.1 := by
    rw [mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨x_neg, hx_neg_V1⟩ s1, hP_neg_eq]
    change ev_neg s1 ≠ 0; simp [s1, hev_neg_u1]
  let F : Set C.toScheme := {x | ∃ hx : x ∈ V1.1, u1 ∈ (V1.2.primeIdealOf ⟨x, hx⟩).asIdeal}
  have hx_pos_F : x_pos ∈ F := ⟨hx_pos_V1, by rw [hP_pos_eq]; exact hev_pos_u1⟩
  have hx_neg_F : x_neg ∈ F := ⟨hx_neg_V1, by rw [hP_neg_eq]; exact hev_neg_u1⟩
  have hF_sub : F ⊆ {x_pos, x_neg} :=
    even_inf_fibre_subset_pair V1 hγ fInf g1 hg1 eR1 hw1_sq ev_pos ev_neg
      hev_pos_u1 hev_neg_u1 hev_pos_w1 hev_neg_w1
  have hF_inv : ∀ x ∈ F, φ.hom.base x ∈ F := by
    rintro x ⟨hx1, hu1_Q⟩
    have hxV' : x ∈ V'.1 := by
      rw [mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨x, hx1⟩ s1]
      intro hs1_mem
      have h1_mem : (1 : Γ(C.toScheme, V1.1)) ∈ (V1.2.primeIdealOf ⟨x, hx1⟩).asIdeal := by
        simpa [s1] using Ideal.sub_mem _ hs1_mem
          (Ideal.mul_mem_left _ (algebraMap k Γ(C.toScheme, V1.1) b) hu1_Q)
      exact (V1.2.primeIdealOf ⟨x, hx1⟩).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    refine ⟨hV'φ hxV', ?_⟩
    by_contra hu1_nmem
    have hmem : φ.hom.base x ∈ C.toScheme.basicOpen u1 :=
      (mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨φ.hom.base x, hV'φ hxV'⟩ u1).mpr hu1_nmem
    have hmem' : x ∈ C.toScheme.basicOpen u' := by
      change x ∈ C.toScheme.basicOpen (φ.hom.appLE V1.1 V'.1 hV'φ u1)
      rw [Scheme.basicOpen_appLE]; exact ⟨hxV', hmem⟩
    have hu'_nmem : u' ∉ (V'.2.primeIdealOf ⟨x, hxV'⟩).asIdeal :=
      (mem_basicOpen_iff_notMem_primeIdealOf V'.2 ⟨x, hxV'⟩ u').mp hmem'
    have hu_mem : u ∈ (V'.2.primeIdealOf ⟨x, hxV'⟩).asIdeal :=
      (res_mem_primeIdealOf_iff V1 V' hV'1 hxV' u1).mpr hu1_Q
    exact hu'_nmem (hu'eq ▸ Ideal.mul_mem_right tInv _ hu_mem)
  have hpow_base : ∀ x : C.toScheme, (φ.hom.base)^[p ^ m] x = x := by
    have hiter : ∀ r : ℕ, ∀ x : C.toScheme, (φ.hom.base)^[r] x = (isoPow φ r).hom.base x := by
      intro r; induction r with
      | zero => intro x; rfl
      | succ r ih => intro x; rw [Function.iterate_succ_apply]; exact ih (φ.hom.base x)
    intro x; rw [hiter (p ^ m) x, hm]; rfl
  have hodd : Odd (p ^ m) := (Nat.Prime.odd_of_ne_two Fact.out (by omega)).pow
  have hx_pos_fix : φ.hom.base x_pos = x_pos :=
    odd_order_fixes_subset_pair φ.hom.base (ConcreteCategory.bijective_of_isIso φ.hom.base)
      hodd hpow_base hF_inv hF_sub hx_pos_F
  have hx_neg_fix : φ.hom.base x_neg = x_neg :=
    odd_order_fixes_subset_pair φ.hom.base (ConcreteCategory.bijective_of_isIso φ.hom.base)
      hodd hpow_base hF_inv hF_sub hx_neg_F
  -- Show `w' - w ∈ Ideal.span {u}` and upgrade to `Ideal.span {u ^ 2}`.
  let Qp := V'.2.primeIdealOf ⟨x_pos, hx_pos_V'⟩
  let Qn := V'.2.primeIdealOf ⟨x_neg, hx_neg_V'⟩
  have hwp_in : w1 - algebraMap k _ γ ∈ (V1.2.primeIdealOf ⟨x_pos, hx_pos_V1⟩).asIdeal := by
    rw [hP_pos_eq]; change ev_pos (w1 - algebraMap k _ γ) = 0
    rw [map_sub, hev_pos_w1, ev_pos.commutes]; exact sub_self γ
  have hwn_in : w1 + algebraMap k _ γ ∈ (V1.2.primeIdealOf ⟨x_neg, hx_neg_V1⟩).asIdeal := by
    rw [hP_neg_eq]; change ev_neg (w1 + algebraMap k _ γ) = 0
    rw [map_add, hev_neg_w1, ev_neg.commutes]; exact neg_add_cancel γ
  have hwp_Qp : w - algebraMap k S γ ∈ Qp.asIdeal := by
    have h := (res_mem_primeIdealOf_iff V1 V' hV'1 hx_pos_V' _).mpr hwp_in
    change r_map (w1 - algebraMap k _ γ) ∈ Qp.asIdeal at h
    rwa [map_sub, r_map.commutes] at h
  have hwn_Qn : w + algebraMap k S γ ∈ Qn.asIdeal := by
    have h := (res_mem_primeIdealOf_iff V1 V' hV'1 hx_neg_V' _).mpr hwn_in
    change r_map (w1 + algebraMap k _ γ) ∈ Qn.asIdeal at h
    rwa [map_add, r_map.commutes] at h
  have hww_Qp : w' - w ∈ Qp.asIdeal := by
    have h1 : w' - algebraMap k S γ ∈ Qp.asIdeal := by
      have h := (appLE_mem_primeIdealOf_iff φ.hom V1 V' hV'1 hV'φ hx_pos_V' hx_pos_fix _).mpr hwp_in
      change φ_map (w1 - algebraMap k _ γ) ∈ Qp.asIdeal at h
      rwa [map_sub, φ_map.commutes] at h
    simpa using Qp.asIdeal.sub_mem h1 hwp_Qp
  have hww_Qn : w' - w ∈ Qn.asIdeal := by
    have h1 : w' + algebraMap k S γ ∈ Qn.asIdeal := by
      have h := (appLE_mem_primeIdealOf_iff φ.hom V1 V' hV'1 hV'φ hx_neg_V' hx_neg_fix _).mpr hwn_in
      change φ_map (w1 + algebraMap k _ γ) ∈ Qn.asIdeal at h
      rwa [map_add, φ_map.commutes] at h
    simpa using Qn.asIdeal.sub_mem h1 hwn_Qn
  have hu_Qp : u ∈ Qp.asIdeal :=
    (res_mem_primeIdealOf_iff V1 V' hV'1 hx_pos_V' u1).mpr (by rw [hP_pos_eq]; exact hev_pos_u1)
  have hu_Qn : u ∈ Qn.asIdeal :=
    (res_mem_primeIdealOf_iff V1 V' hV'1 hx_neg_V' u1).mpr (by rw [hP_neg_eq]; exact hev_neg_u1)
  have _ := Qp.isPrime
  have _ := Qn.isPrime
  have hww_mem_u : w' - w ∈ Ideal.span ({u} : Set S) :=
    even_w_sub_mem_u_of_mem_primes h2 hγ_ne fInf eR1 r_map (fun _ => rfl) s1 rfl
      Qp.asIdeal Qn.asIdeal hww_Qp hww_Qn hu_Qp hu_Qn hwp_Qp hwn_Qn
  have hw_sq : w ^ 2 = algebraMap k S c * Polynomial.aeval u fInf := by
    have h := congrArg r_map hw1_sq
    rw [map_pow, map_mul, r_map.commutes, ← Polynomial.aeval_algHom_apply] at h; exact h
  have hw'_sq : w' ^ 2 = algebraMap k S c * Polynomial.aeval u' fInf := by
    have h := congrArg φ_map hw1_sq
    rw [map_pow, map_mul, φ_map.commutes, ← Polynomial.aeval_algHom_apply] at h; exact h
  have hww_mem_u2 : w' - w ∈ Ideal.span ({u ^ 2} : Set S) :=
    even_w_sub_mem_u_sq h2 hc fInf g1 hg1 hspan_u2 hw_sq hw'_sq hww_mem_u
  have hIZ_u2 : (CurveGraph.fixedPointLocus C.str φ.hom hφ_over).ideal V' =
      Ideal.span ({u ^ 2} : Set S) := by
    rw [hIZ_eq]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ (rfl | rfl)
      · rw [← hspan_u2]; exact Ideal.subset_span (Set.mem_singleton _)
      · exact hww_mem_u2
    · rintro _ rfl
      have hmem : u ^ 2 ∈ Ideal.span ({u' - u} : Set S) := by
        rw [hspan_u2]; exact Ideal.subset_span (Set.mem_singleton _)
      exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem
  rw [hIZ_u2, finrank_away_quot_u_sq_eq_four c b fInf eR1 r_map (fun _ => rfl) s1 rfl]
  norm_num

end SimplyBranched.Conductors.DDMM
