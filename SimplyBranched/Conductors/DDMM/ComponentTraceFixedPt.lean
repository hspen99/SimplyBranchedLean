/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ComponentTraceFixedPtOddHelpers

/-!
# Fixed-Point Intersection Number: Odd-Degree Case and Combined Theorem

Provides:
1. `hyperelliptic_fixedPointIntersection_odd`: when `b ≠ 0` and `Odd f.natDegree`,
   `CurveGraph.fixedPointIntersection C.str hdim φ.hom hφ_over = 3`.
2. `hyperelliptic_fixedPointIntersection_of_b_ne_zero`: when `b ≠ 0`,
   `CurveGraph.fixedPointIntersection C.str hdim φ.hom hφ_over = 4 - (f.natDegree % 2 : ℤ)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-! ## Section 1: Geometric Helpers for the Odd-Degree Case -/

/-- Right-iterated composition `f^n` of an endomorphism (`f^(n+1) = f^n ≫ f`). -/
private def stalkHomPow {C : Type*} [Category C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => stalkHomPow f n ≫ f

/-- At a fixed point `x0 ∈ V' ≤ V1 ⊓ φ⁻¹(V1)` of an automorphism `φ` of order dividing `p ^ m`,
the induced stalk endomorphism `αHom : O_{C, x0} ⟶ O_{C, x0}` has `α^[p ^ m] = id` and
intertwines `germ (r_map y)` with `germ (φ_map y)`. -/
private lemma stalk_isoPow_action {C : Scheme.{u}} (φ : C ≅ C) {n : ℕ}
    (hpow : (isoPow φ n).hom = 𝟙 C)
    (V1 V' : C.affineOpens) (hV'1 : V'.1 ≤ V1.1) (hV'φ : V'.1 ≤ φ.hom ⁻¹ᵁ V1.1)
    {x0 : C} (hx0_V' : x0 ∈ V'.1) (hx0_fix : φ.hom x0 = x0) :
    (∀ z : C.presheaf.stalk x0,
      ((C.presheaf.stalkCongr (.of_eq hx0_fix.symm)).hom ≫ φ.hom.stalkMap x0).hom^[n] z = z) ∧
      (∀ y : Γ(C, V1.1),
        ((C.presheaf.stalkCongr (.of_eq hx0_fix.symm)).hom ≫ φ.hom.stalkMap x0).hom
          ((C.presheaf.germ V'.1 x0 hx0_V').hom (C.presheaf.map (homOfLE hV'1).op y)) =
          (C.presheaf.germ V'.1 x0 hx0_V').hom (φ.hom.appLE V1.1 V'.1 hV'φ y)) := by
  let O := C.presheaf.stalk x0
  let αHom : O ⟶ O := (C.presheaf.stalkCongr (.of_eq hx0_fix.symm)).hom ≫ φ.hom.stalkMap x0
  let α : O →+* O := αHom.hom
  let germ : Γ(C, V'.1) →+* O := (C.presheaf.germ V'.1 x0 hx0_V').hom
  have hpow_stalk : ∀ r : ℕ, ∃ hr : (isoPow φ r).hom x0 = x0,
      (C.presheaf.stalkCongr (.of_eq hr.symm)).hom ≫ (isoPow φ r).hom.stalkMap x0 =
        stalkHomPow αHom r := by
    intro r
    induction r with
    | zero =>
      refine ⟨rfl, ?_⟩
      change (C.presheaf.stalkCongr (.of_eq rfl)).hom ≫ Scheme.Hom.stalkMap (𝟙 C) x0 = 𝟙 O
      exact ((congrArg (_ ≫ ·) (Scheme.Hom.stalkMap_id C x0)).trans (Category.comp_id _)).trans
        (C.presheaf.stalkSpecializes_refl x0)
    | succ r ih =>
      obtain ⟨hr, hst⟩ := ih
      have hsucc : (isoPow φ (r + 1)).hom x0 = x0 := by
        change (isoPow φ r).hom (φ.hom x0) = x0
        rw [hx0_fix, hr]
      refine ⟨hsucc, ?_⟩
      change (C.presheaf.stalkCongr (.of_eq hsucc.symm)).hom ≫
          (φ.hom ≫ (isoPow φ r).hom).stalkMap x0 = stalkHomPow αHom r ≫ αHom
      have hpt := Scheme.Hom.stalkMap_congr_point (isoPow φ r).hom (φ.hom x0) x0 hx0_fix
      have hpt' : (isoPow φ r).hom.stalkMap (φ.hom x0) =
          (C.presheaf.stalkCongr (.of_eq (congrArg (isoPow φ r).hom hx0_fix))).hom ≫
            (isoPow φ r).hom.stalkMap x0 ≫
            (C.presheaf.stalkCongr (.of_eq hx0_fix.symm)).hom := by
        rw [← Category.assoc, ← hpt, Category.assoc]
        exact (Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·)
            ((C.presheaf.stalkSpecializes_comp (Specializes.of_eq hx0_fix)
              (Specializes.of_eq hx0_fix.symm)).trans
              (C.presheaf.stalkSpecializes_refl (φ.hom x0))).symm)
      have hcongr : (C.presheaf.stalkCongr (.of_eq hsucc.symm)).hom ≫
          (C.presheaf.stalkCongr (.of_eq (congrArg (isoPow φ r).hom hx0_fix))).hom =
          (C.presheaf.stalkCongr (.of_eq hr.symm)).hom :=
        C.presheaf.stalkSpecializes_comp
          (Specializes.of_eq (congrArg (isoPow φ r).hom hx0_fix).symm)
          (Specializes.of_eq hsucc)
      calc (C.presheaf.stalkCongr (.of_eq hsucc.symm)).hom ≫
            (φ.hom ≫ (isoPow φ r).hom).stalkMap x0
          = (C.presheaf.stalkCongr (.of_eq hsucc.symm)).hom ≫
              ((isoPow φ r).hom.stalkMap (φ.hom x0) ≫ φ.hom.stalkMap x0) :=
            congrArg (_ ≫ ·) (Scheme.Hom.stalkMap_comp φ.hom (isoPow φ r).hom x0)
        _ = (C.presheaf.stalkCongr (.of_eq hsucc.symm)).hom ≫
              (((C.presheaf.stalkCongr (.of_eq (congrArg (isoPow φ r).hom hx0_fix))).hom ≫
                (isoPow φ r).hom.stalkMap x0 ≫
                (C.presheaf.stalkCongr (.of_eq hx0_fix.symm)).hom) ≫ φ.hom.stalkMap x0) :=
            congrArg (fun g => (C.presheaf.stalkCongr (.of_eq hsucc.symm)).hom ≫
              (g ≫ φ.hom.stalkMap x0)) hpt'
        _ = (((C.presheaf.stalkCongr (.of_eq hsucc.symm)).hom ≫
              (C.presheaf.stalkCongr (.of_eq (congrArg (isoPow φ r).hom hx0_fix))).hom) ≫
              (isoPow φ r).hom.stalkMap x0) ≫ αHom :=
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))).trans
              (Category.assoc _ _ _)
        _ = stalkHomPow αHom r ≫ αHom := by rw [hcongr, hst]
  have hα_iter : ∀ (r : ℕ) (z : O), (stalkHomPow αHom r).hom z = α^[r] z := by
    intro r z
    induction r generalizing z with
    | zero => rfl
    | succ r ih =>
      change α ((stalkHomPow αHom r).hom z) = α^[r + 1] z
      rw [Function.iterate_succ_apply', ih z]
  refine ⟨fun z => ?_, fun y => ?_⟩
  · obtain ⟨hn, hst⟩ := hpow_stalk n
    have hid : stalkHomPow αHom n = 𝟙 O := by
      refine hst.symm.trans ?_
      refine (congrArg (_ ≫ ·) (Scheme.Hom.stalkMap_congr_hom (isoPow φ n).hom (𝟙 C) hpow x0)).trans ?_
      refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Scheme.Hom.stalkMap_id C x0)).trans (Category.comp_id _))).trans ?_
      exact (C.presheaf.stalkSpecializes_comp (Specializes.of_eq (by rw [hpow]))
        (Specializes.of_eq hn)).trans (C.presheaf.stalkSpecializes_refl x0)
    rw [← hα_iter, hid]; rfl
  · have h1' : C.presheaf.germ V1.1 x0 (hV'1 hx0_V') ≫ αHom =
        φ.hom.appLE V1.1 V'.1 hV'φ ≫ C.presheaf.germ V'.1 x0 hx0_V' := by
      dsimp only [αHom]
      have hφx : φ.hom x0 ∈ V1.1 := hx0_fix.symm ▸ hV'1 hx0_V'
      rw [← Category.assoc]
      have hsp : C.presheaf.germ V1.1 x0 (hV'1 hx0_V') ≫
          (C.presheaf.stalkCongr (.of_eq hx0_fix.symm)).hom =
          C.presheaf.germ V1.1 (φ.hom x0) hφx :=
        C.presheaf.germ_stalkSpecializes (hV'1 hx0_V') (Specializes.of_eq hx0_fix)
      rw [hsp, Scheme.Hom.germ_stalkMap]
      change φ.hom.app V1.1 ≫ C.presheaf.germ (φ.hom ⁻¹ᵁ V1.1) x0 hφx =
        (φ.hom.app V1.1 ≫ C.presheaf.map (homOfLE hV'φ).op) ≫
          C.presheaf.germ V'.1 x0 hx0_V'
      rw [Category.assoc, TopCat.Presheaf.germ_res]
    have h2' := congrArg (fun f => f y) h1'
    simp only [CommRingCat.comp_apply] at h2'
    have hres : C.presheaf.germ V1.1 x0 (hV'1 hx0_V') y =
        germ (C.presheaf.map (homOfLE hV'1).op y) := by
      change _ = (C.presheaf.map (homOfLE hV'1).op ≫ C.presheaf.germ V'.1 x0 hx0_V') y
      rw [TopCat.Presheaf.germ_res]
    rw [← hres]; exact h2'

/-- The unique point `x0` over `∞` in the odd-degree case (`u1 = w1 = 0`) is fixed by `φ`. -/
private lemma odd_unique_inf_point_fixed {k : Type u} [Field k] {C : SmoothCurve k}
    (φ : C.toScheme ≅ C.toScheme)
    (V1 V' : C.toScheme.affineOpens) (hV'1 : V'.1 ≤ V1.1) (hV'φ : V'.1 ≤ φ.hom ⁻¹ᵁ V1.1)
    [Algebra k Γ(C.toScheme, V1.1)]
    (c : k) (fInf h : Polynomial k)
    (eR1 : HyperellipticAffineRing c fInf ≃ₐ[k] Γ(C.toScheme, V1.1))
    (hw1_sq : eR1 (hyperellipticY c fInf) ^ 2 =
      algebraMap k Γ(C.toScheme, V1.1) c *
        (eR1 (hyperellipticX c fInf) * Polynomial.aeval (eR1 (hyperellipticX c fInf)) h))
    (ev0 : Γ(C.toScheme, V1.1) →ₐ[k] k)
    (hev0_u1 : ev0 (eR1 (hyperellipticX c fInf)) = 0)
    (hev0_w1 : ev0 (eR1 (hyperellipticY c fInf)) = 0)
    (hx0_V' : V1.2.fromSpec.base ⟨RingHom.ker ev0.toRingHom, RingHom.ker_isPrime _⟩ ∈ V'.1)
    {tInv : Γ(C.toScheme, V'.1)}
    (hu'eq : φ.hom.appLE V1.1 V'.1 hV'φ (eR1 (hyperellipticX c fInf)) =
      C.toScheme.presheaf.map (homOfLE hV'1).op (eR1 (hyperellipticX c fInf)) * tInv) :
    φ.hom.base (V1.2.fromSpec.base ⟨RingHom.ker ev0.toRingHom, RingHom.ker_isPrime _⟩) =
      V1.2.fromSpec.base ⟨RingHom.ker ev0.toRingHom, RingHom.ker_isPrime _⟩ := by
  let u1 := eR1 (hyperellipticX c fInf)
  let w1 := eR1 (hyperellipticY c fInf)
  let P0 : PrimeSpectrum Γ(C.toScheme, V1.1) := ⟨RingHom.ker ev0.toRingHom, RingHom.ker_isPrime _⟩
  let x0 : C.toScheme := V1.2.fromSpec.base P0
  have hx0_V1 : x0 ∈ V1.1 := (V1.2.isoSpec.inv.base P0).2
  have hP0_eq : V1.2.primeIdealOf ⟨x0, hx0_V1⟩ = P0 := by
    change (V1.2.isoSpec.inv ≫ V1.2.isoSpec.hom).base P0 = P0
    rw [Iso.inv_hom_id]; rfl
  have hmem_V1 : φ.hom.base x0 ∈ V1.1 := hV'φ hx0_V'
  have hu1_in : u1 ∈ (V1.2.primeIdealOf ⟨φ.hom.base x0, hmem_V1⟩).asIdeal := by
    by_contra hu1_nmem
    have hmem : φ.hom.base x0 ∈ C.toScheme.basicOpen u1 :=
      (mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨φ.hom.base x0, hmem_V1⟩ u1).mpr hu1_nmem
    have hmem' : x0 ∈ C.toScheme.basicOpen (φ.hom.appLE V1.1 V'.1 hV'φ u1) := by
      rw [Scheme.basicOpen_appLE]; exact ⟨hx0_V', hmem⟩
    have hu'_nmem : φ.hom.appLE V1.1 V'.1 hV'φ u1 ∉ (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal :=
      (mem_basicOpen_iff_notMem_primeIdealOf V'.2 ⟨x0, hx0_V'⟩ _).mp hmem'
    have hu_in : C.toScheme.presheaf.map (homOfLE hV'1).op u1 ∈ (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal :=
      (res_mem_primeIdealOf_iff V1 V' hV'1 hx0_V' u1).mpr (by rw [hP0_eq]; exact hev0_u1)
    exact hu'_nmem (hu'eq ▸ Ideal.mul_mem_right tInv _ hu_in)
  let Q := V1.2.primeIdealOf ⟨φ.hom.base x0, hmem_V1⟩
  have hw1_in : w1 ∈ Q.asIdeal := by
    have hw1_sq_in : w1 ^ 2 ∈ Q.asIdeal := by
      rw [hw1_sq]
      exact Q.asIdeal.mul_mem_left _ (Q.asIdeal.mul_mem_right _ hu1_in)
    exact Q.isPrime.mem_of_pow_mem 2 hw1_sq_in
  have hle : P0.asIdeal ≤ Q.asIdeal := by
    intro z hz
    obtain ⟨a1, a2, hmod'⟩ := hyperelliptic_mod_X_equiv c fInf eR1 z
    have ha1 : a1 = 0 := by
      have hz0 : ev0 z = 0 := hz
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmod'
      have hsub := congrArg ev0 hd
      simp only [map_sub, map_add, map_mul, AlgHom.commutes, hz0, hev0_u1, hev0_w1,
        zero_mul, mul_zero, add_zero, zero_sub, neg_eq_zero] at hsub
      exact hsub
    have h1' : z - (algebraMap k _ a1 + algebraMap k _ a2 * w1) ∈ Q.asIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu1_in) hmod'
    have h2' : algebraMap k _ a1 + algebraMap k _ a2 * w1 ∈ Q.asIdeal := by
      rw [ha1, map_zero, zero_add]; exact Q.asIdeal.mul_mem_left _ hw1_in
    simpa using Q.asIdeal.add_mem h1' h2'
  have hmax : P0.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev0.toRingHom fun a => ⟨algebraMap k _ a, ev0.commutes a⟩
  have hQeq : Q = P0 := PrimeSpectrum.ext (hmax.eq_of_le Q.isPrime.ne_top hle).symm
  calc φ.hom.base x0 = V1.2.fromSpec.base Q := (V1.2.fromSpec_primeIdealOf ⟨φ.hom.base x0, hmem_V1⟩).symm
    _ = x0 := by rw [hQeq]

/-! ## Section 2: Odd-Degree Case (`V(φ) = 3`) -/

/-- When `b ≠ 0` and `Odd f.natDegree`, `V(φ) = 3`. -/
theorem hyperelliptic_fixedPointIntersection_odd {p : ℕ} [Fact p.Prime] (hp : 2 < p)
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
    (hodd_deg : Odd f.natDegree) :
    let _ : IsCurve k C.str := smoothCurve_isCurve C
    CurveGraph.fixedPointIntersection C.str (IsCurve.topologicalKrullDim_eq_one (f := C.str)).le
      φ.hom hφ_over = 3 := by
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
  obtain ⟨h, hfInf_eq, hh0⟩ := ctHyperellipticInfPoly_eq_X_mul_of_odd hf_monic hodd_deg
  obtain ⟨h1, hh1⟩ : ∃ h1 : k[X], h = 1 + Polynomial.X * h1 := by
    obtain ⟨h1, hh1⟩ := Polynomial.dvd_iff_isRoot.mpr (show (h - 1).IsRoot 0 by
      simp [Polynomial.IsRoot, hh0])
    refine ⟨h1, ?_⟩
    have : h - 1 = Polynomial.X * h1 := by simpa using hh1
    calc h = 1 + (h - 1) := by ring
      _ = 1 + Polynomial.X * h1 := by rw [this]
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
  let t1 : Γ(C.toScheme, V1.1) := 1 + algebraMap k Γ(C.toScheme, V1.1) b * u1
  let s1 : Γ(C.toScheme, V1.1) := t1 * Polynomial.aeval u1 h
  have ht1_eq : t1 = π.toHom.app U1.1 sU := by
    dsimp only [t1, sU]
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
  have hV'_le_pre : V'.1 ≤ π.toHom ⁻¹ᵁ W_U := by
    dsimp only [V', W_U, s1]
    rw [Scheme.basicOpen_mul, Scheme.preimage_basicOpen, ← ht1_eq]
    exact inf_le_left
  have hV'φ : V'.1 ≤ φ.hom ⁻¹ᵁ V1.1 := fun x hx => by
    change π.toHom.base (φ.hom.base x) ∈ U1.1
    have h1' := congrArg (fun g : C.toScheme ⟶ P1 => g.base x) hcomm
    change π.toHom.base (φ.hom.base x) = ψ.hom.base (π.toHom.base x) at h1'
    rw [h1']; exact hW_U (hV'_le_pre hx)
  -- Support of `fixedPointLocus` lies in `V'`.
  have hsupp : ((CurveGraph.fixedPointLocus C.str φ.hom hφ_over).support : Set C.toScheme) ⊆ V'.1 := by
    intro z hz
    obtain ⟨-, hy1, hu_mem⟩ :=
      fixedPointLocus_support_subset_inf π c f hmodel φ ψ ψ_A1 hφ_over hcomm hψ_A1 hb hψ_X hz
    have hu_mem' : uCoord ∈ (U1.2.primeIdealOf ⟨π.toHom.base z, hy1⟩).asIdeal := hu_mem
    have hu1_mem : u1 ∈ (V1.2.primeIdealOf ⟨z, hy1⟩).asIdeal := by
      by_contra hu1_nmem
      have hmem : z ∈ C.toScheme.basicOpen u1 :=
        (mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨z, hy1⟩ u1).mpr hu1_nmem
      rw [hu1_eq, ← Scheme.preimage_basicOpen] at hmem
      exact (mem_basicOpen_iff_notMem_primeIdealOf U1.2 ⟨π.toHom.base z, hy1⟩ uCoord).mp
        hmem hu_mem'
    change z ∈ C.toScheme.basicOpen s1
    rw [mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨z, hy1⟩ s1]
    intro hs1_mem
    let Q := V1.2.primeIdealOf ⟨z, hy1⟩
    rcases Q.isPrime.mem_or_mem hs1_mem with ht_mem | hh_mem
    · have h1_mem : (1 : Γ(C.toScheme, V1.1)) ∈ Q.asIdeal := by
        simpa [t1] using Ideal.sub_mem _ ht_mem
          (Ideal.mul_mem_left _ (algebraMap k Γ(C.toScheme, V1.1) b) hu1_mem)
      exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    · have hh_eq : Polynomial.aeval u1 h = 1 + u1 * Polynomial.aeval u1 h1 := by
        rw [hh1, map_add, map_one, map_mul, Polynomial.aeval_X]
      have h1_mem : (1 : Γ(C.toScheme, V1.1)) ∈ Q.asIdeal := by
        rw [hh_eq] at hh_mem
        simpa using Ideal.sub_mem _ hh_mem (Ideal.mul_mem_right (Polynomial.aeval u1 h1) _ hu1_mem)
      exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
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
  -- Relation `u' * (1 + b * u) = u` and units `t = 1 + b * u`, `aeval u h`.
  have hu'_rel : u' * (1 + algebraMap k S b * u) = u := by
    have hnat_ψ := congrArg (π.toHom.appLE W_U V'.1 hV'_le_pre) hψ_rel
    rw [map_mul] at hnat_ψ
    have hlhs1 : π.toHom.appLE W_U V'.1 hV'_le_pre (ψ.hom.appLE U1.1 W_U hW_U uCoord) = u' := by
      change (ψ.hom.appLE U1.1 W_U hW_U ≫ π.toHom.appLE W_U V'.1 hV'_le_pre) uCoord =
        φ.hom.appLE V1.1 V'.1 hV'φ u1
      rw [hu1_eq]
      change (ψ.hom.appLE U1.1 W_U hW_U ≫ π.toHom.appLE W_U V'.1 hV'_le_pre) uCoord =
        (π.toHom.app U1.1 ≫ φ.hom.appLE V1.1 V'.1 hV'φ) uCoord
      have hfg : ∀ {f g : C.toScheme ⟶ P1} (h : f = g)
          (e₁ : V'.1 ≤ f ⁻¹ᵁ U1.1) (e₂ : V'.1 ≤ g ⁻¹ᵁ U1.1),
          f.appLE U1.1 V'.1 e₁ = g.appLE U1.1 V'.1 e₂ := by rintro f _ rfl _ _; rfl
      rw [Scheme.Hom.appLE_comp_appLE, ← Scheme.Hom.comp_appLE φ.hom π.toHom U1.1 V'.1 hV'φ]
      exact congrArg (fun m => m uCoord) (hfg hcomm.symm _ hV'φ)
    have hlhs2 : π.toHom.appLE W_U V'.1 hV'_le_pre
        (P1.presheaf.map (homOfLE hW_U_le).op sU) = 1 + algebraMap k S b * u := by
      change (P1.presheaf.map (homOfLE hW_U_le).op ≫ π.toHom.appLE W_U V'.1 hV'_le_pre) sU = _
      rw [Scheme.Hom.map_appLE]
      change r_map (π.toHom.app U1.1 sU) = _
      rw [← ht1_eq]; dsimp only [t1, u]; rw [map_add, map_one, map_mul, r_map.commutes]
    have hrhs : π.toHom.appLE W_U V'.1 hV'_le_pre
        (P1.presheaf.map (homOfLE hW_U_le).op uCoord) = u := by
      change (P1.presheaf.map (homOfLE hW_U_le).op ≫ π.toHom.appLE W_U V'.1 hV'_le_pre) uCoord = _
      rw [Scheme.Hom.map_appLE]
      change r_map (π.toHom.app U1.1 uCoord) = _
      rw [← hu1_eq]
    rw [hlhs1, hlhs2, hrhs] at hnat_ψ; exact hnat_ψ
  have ht_unit : IsUnit (1 + algebraMap k S b * u) := by
    have h1' : r_map t1 = 1 + algebraMap k S b * u := by
      dsimp only [t1, u]; rw [map_add, map_one, map_mul, r_map.commutes]
    rw [← h1']
    exact IsLocalization.Away.isUnit_of_dvd (S := S) s1 (dvd_mul_right t1 (Polynomial.aeval u1 h))
  let tInv : S := ((ht_unit.unit⁻¹ : Sˣ) : S)
  have ht_inv : (1 + algebraMap k S b * u) * tInv = 1 := ht_unit.mul_val_inv
  have hhu_unit : IsUnit (Polynomial.aeval u h) := by
    have h1' : r_map (Polynomial.aeval u1 h) = Polynomial.aeval u h :=
      (Polynomial.aeval_algHom_apply r_map u1 h).symm
    rw [← h1']
    exact IsLocalization.Away.isUnit_of_dvd (S := S) s1 (dvd_mul_left (Polynomial.aeval u1 h) t1)
  let huInv : S := ((hhu_unit.unit⁻¹ : Sˣ) : S)
  have hhu_inv : Polynomial.aeval u h * huInv = 1 := hhu_unit.mul_val_inv
  have hu'eq : u' = u * tInv := by
    calc u' = u' * ((1 + algebraMap k S b * u) * tInv) := by rw [ht_inv, mul_one]
      _ = (u' * (1 + algebraMap k S b * u)) * tInv := by ring
      _ = u * tInv := by rw [hu'_rel]
  have hu'_sub_u : u' - u = -(algebraMap k S b) * tInv * u ^ 2 := by
    calc u' - u = u * tInv - u * ((1 + algebraMap k S b * u) * tInv) := by rw [hu'eq, ht_inv, mul_one]
      _ = -(algebraMap k S b) * tInv * u ^ 2 := by ring
  -- Hyperelliptic equation: `w^2 = c * u * h(u)`, hence `u = c⁻¹ * huInv * w^2` and `(u' - u) = (w^4)`.
  have hw1_sq : w1 ^ 2 = algebraMap k Γ(C.toScheme, V1.1) c * (u1 * Polynomial.aeval u1 h) := by
    have hsq := congrArg eR1 (hyperellipticY_sq c fInf)
    rw [map_pow, map_mul, map_mul] at hsq
    have hf : eR1 (algebraMap k[X] R1 fInf) = Polynomial.aeval u1 fInf := by
      have h1' : (eR1.toAlgHom.comp (IsScalarTower.toAlgHom k k[X] R1)) = Polynomial.aeval u1 := by
        apply Polynomial.algHom_ext
        change eR1 (hyperellipticX c fInf) = Polynomial.aeval u1 Polynomial.X
        rw [Polynomial.aeval_X]
      exact AlgHom.congr_fun h1' fInf
    have hc' : eR1 (algebraMap k[X] R1 (Polynomial.C c)) = algebraMap k Γ(C.toScheme, V1.1) c :=
      eR1.commutes c
    have hf_eval : Polynomial.aeval u1 fInf = u1 * Polynomial.aeval u1 h := by
      dsimp only [fInf]; rw [hfInf_eq, map_mul, Polynomial.aeval_X]
    rw [hc', hf, hf_eval] at hsq
    exact hsq
  have hw_sq : w ^ 2 = algebraMap k S c * (u * Polynomial.aeval u h) := by
    have h1' := congrArg r_map hw1_sq
    rw [map_pow, map_mul, map_mul, r_map.commutes, ← Polynomial.aeval_algHom_apply] at h1'; exact h1'
  have hw'_sq : w' ^ 2 = algebraMap k S c * (u' * Polynomial.aeval u' h) := by
    have h1' := congrArg φ_map hw1_sq
    rw [map_pow, map_mul, map_mul, φ_map.commutes, ← Polynomial.aeval_algHom_apply] at h1'; exact h1'
  have hu_eq_w2 : u = algebraMap k S c⁻¹ * huInv * w ^ 2 := by
    calc u = (algebraMap k S c⁻¹ * algebraMap k S c) * (u * (Polynomial.aeval u h * huInv)) := by
            rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, hhu_inv, mul_one]
      _ = algebraMap k S c⁻¹ * huInv * (algebraMap k S c * (u * Polynomial.aeval u h)) := by ring
      _ = algebraMap k S c⁻¹ * huInv * w ^ 2 := by rw [← hw_sq]
  have hspan_w4 : Ideal.span ({u' - u} : Set S) = Ideal.span ({w ^ 4} : Set S) := by
    have hunit_u : IsUnit (-(algebraMap k S b) * tInv * (algebraMap k S c⁻¹ * huInv) ^ 2) :=
      ((((Ne.isUnit hb).map (algebraMap k S)).neg).mul ht_unit.unit⁻¹.isUnit).mul
        ((((Ne.isUnit (inv_ne_zero hc)).map (algebraMap k S)).mul hhu_unit.unit⁻¹.isUnit).pow 2)
    have hrew : u' - u = (-(algebraMap k S b) * tInv * (algebraMap k S c⁻¹ * huInv) ^ 2) * w ^ 4 := by
      rw [hu'_sub_u, hu_eq_w2]; ring
    rw [hrew]; exact ideal_span_unit_mul_eq hunit_u
  -- Unique point `x0 ∈ V'` over `∞` (where `u1 = w1 = 0`), fixed by `φ`.
  have hfInf0 : fInf.eval 0 = 0 := by
    dsimp only [fInf]; rw [hfInf_eq, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  let ev0 : Γ(C.toScheme, V1.1) →ₐ[k] k :=
    (hyperellipticEvalZero c fInf 0 (by rw [hfInf0, mul_zero]; norm_num)).comp eR1.symm.toAlgHom
  have hev0_u1 : ev0 u1 = 0 := by simp [ev0, u1, hyperellipticEvalZero_X]
  have hev0_w1 : ev0 w1 = 0 := by simp [ev0, w1, hyperellipticEvalZero_Y]
  have hev0_s1 : ev0 s1 = 1 := by
    dsimp only [s1, t1]
    rw [map_mul, map_add, map_one, map_mul, ev0.commutes, hev0_u1, mul_zero, add_zero, one_mul,
      ← Polynomial.aeval_algHom_apply, hev0_u1, hh1, map_add, map_one, map_mul,
      Polynomial.aeval_X, zero_mul, add_zero]
  let P0 : PrimeSpectrum Γ(C.toScheme, V1.1) := ⟨RingHom.ker ev0.toRingHom, RingHom.ker_isPrime _⟩
  let x0 : C.toScheme := V1.2.fromSpec.base P0
  have hx0_V1 : x0 ∈ V1.1 := (V1.2.isoSpec.inv.base P0).2
  have hP0_eq : V1.2.primeIdealOf ⟨x0, hx0_V1⟩ = P0 := by
    change (V1.2.isoSpec.inv ≫ V1.2.isoSpec.hom).base P0 = P0
    rw [Iso.inv_hom_id]; rfl
  have hx0_V' : x0 ∈ V'.1 := by
    rw [mem_basicOpen_iff_notMem_primeIdealOf V1.2 ⟨x0, hx0_V1⟩ s1, hP0_eq]
    change ev0 s1 ≠ 0; rw [hev0_s1]; exact one_ne_zero
  have hx0_fix : φ.hom.base x0 = x0 :=
    odd_unique_inf_point_fixed φ V1 V' hV'1 hV'φ c fInf h eR1 hw1_sq ev0 hev0_u1 hev0_w1 hx0_V' hu'eq
  -- `S` is an integrally closed domain, so `w' = w * q` with `q^2 = tInv * huInv * h(u')`.
  have hnorm_C : IsNormal C.toScheme := isNormal_of_smooth_over_field C.str
  have hint_C : IsIntegral C.toScheme := SimplyBranched.smoothCurve_isIntegral C
  have _ : IsDomain S := @IsIntegral.component_integral C.toScheme hint_C V'.1 ⟨⟨x0, hx0_V'⟩⟩
  have _ : IsDomain Γ(C.toScheme, V1.1) :=
    @IsIntegral.component_integral C.toScheme hint_C V1.1 ⟨⟨x0, hx0_V1⟩⟩
  have _ : IsIntegrallyClosed S :=
    (@isNormal_iff_forall_affineOpen_normal C.toScheme hint_C).mp hnorm_C V' ⟨⟨x0, hx0_V'⟩⟩
  have hs1_ne : s1 ≠ 0 := fun h0 => one_ne_zero (by rw [← hev0_s1, h0, map_zero])
  have hr_inj : Function.Injective r_map :=
    IsLocalization.injective S (by
      intro y hy
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs1_ne))
  have hw_ne : w ≠ 0 := fun h0 =>
    hyperellipticY_ne_zero c fInf
      (eR1.injective ((hr_inj (h0.trans (map_zero r_map).symm)).trans (map_zero eR1).symm))
  have hw'_sq_v : w' ^ 2 = w ^ 2 * (tInv * huInv * Polynomial.aeval u' h) := by
    calc w' ^ 2 = algebraMap k S c * (u' * Polynomial.aeval u' h) := hw'_sq
      _ = algebraMap k S c * (u * tInv * Polynomial.aeval u' h) := by rw [hu'eq]
      _ = algebraMap k S c * (u * (Polynomial.aeval u h * huInv) * tInv * Polynomial.aeval u' h) := by
          rw [hhu_inv, mul_one]
      _ = (algebraMap k S c * (u * Polynomial.aeval u h)) * (tInv * huInv * Polynomial.aeval u' h) := by ring
      _ = w ^ 2 * (tInv * huInv * Polynomial.aeval u' h) := by rw [← hw_sq]
  obtain ⟨q, hq_mul, hq_sq⟩ := odd_exists_ratio_of_sq_mul hw_ne hw'_sq_v
  -- Lift `ev0` to `ev0_S : S →ₐ[k] k` with `ker ev0_S = Ideal.span {w} = primeIdealOf x0`.
  have hev0_s1_unit : IsUnit (ev0 s1) := by rw [hev0_s1]; exact isUnit_one
  let ev0_S : S →ₐ[k] k := IsLocalization.Away.liftAlgHom (S := S) (f := ev0) s1 hev0_s1_unit
  have hev0_S_r : ∀ a : Γ(C.toScheme, V1.1), ev0_S (r_map a) = ev0 a :=
    fun a => IsLocalization.Away.lift_eq s1 (g := ev0.toRingHom) hev0_s1_unit a
  have hev0_S_w : ev0_S w = 0 := by rw [hev0_S_r, hev0_w1]
  have hu_mem_w : u ∈ Ideal.span ({w} : Set S) := by
    rw [hu_eq_w2, sq, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hker_ev0_S : RingHom.ker ev0_S.toRingHom = Ideal.span ({w} : Set S) :=
    odd_ker_ev0_S_eq_span_w c b fInf h h1 hh1 eR1 r_map (fun _ => rfl) s1 rfl ev0_S hev0_S_w hu_mem_w
  have hP0'_eq : (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal = Ideal.span ({w} : Set S) := by
    rw [← hker_ev0_S]
    ext z
    obtain ⟨N, a, ha⟩ := IsLocalization.Away.surj s1 z
    have ha' : z * r_map s1 ^ N = r_map a := ha
    have hs1_nmem : r_map s1 ^ N ∉ (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal := by
      intro hmem
      have hs1_in : r_map s1 ∈ (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal :=
        (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).isPrime.mem_of_pow_mem N hmem
      have hs1_V1 : s1 ∈ P0.asIdeal := by
        rw [← hP0_eq]; exact (res_mem_primeIdealOf_iff V1 V' hV'1 hx0_V' s1).mp hs1_in
      exact one_ne_zero (hev0_s1.symm.trans hs1_V1)
    have hz_iff : z ∈ (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal ↔
        r_map a ∈ (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal := by
      constructor
      · intro hz; rw [← ha']; exact Ideal.mul_mem_right _ _ hz
      · intro ha_in
        rw [← ha'] at ha_in
        exact ((V'.2.primeIdealOf ⟨x0, hx0_V'⟩).isPrime.mem_or_mem ha_in).resolve_right hs1_nmem
    have hev_eq : ev0_S z = ev0 a := by
      have h1' := congrArg ev0_S ha'
      rw [map_mul, map_pow, hev0_S_r, hev0_S_r, hev0_s1, one_pow, mul_one] at h1'
      exact h1'
    refine hz_iff.trans ((res_mem_primeIdealOf_iff V1 V' hV'1 hx0_V' a).trans ?_)
    rw [hP0_eq]
    change ev0 a = 0 ↔ ev0_S z = 0
    rw [hev_eq]
  obtain ⟨e4, he4⟩ := odd_q_sq_sub_one_expansion c b h ht_inv hhu_inv hu_eq_w2 hspan_w4 hq_sq
  -- Show `q - 1 ∈ Ideal.span {w}` via the stalk action at `x0`.
  have hq_sub1_mem : q - 1 ∈ Ideal.span ({w} : Set S) := by
    rw [← hker_ev0_S]
    change ev0_S (q - 1) = 0
    have hq_sq_ev : ev0_S q ^ 2 = 1 := by
      have h1' := congrArg ev0_S he4
      simp only [map_sub, map_pow, map_one, map_add, map_mul, hev0_S_w, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero] at h1'
      exact sub_eq_zero.mp h1'
    rcases sq_eq_one_iff.mp hq_sq_ev with hpos | hneg
    · rw [map_sub, hpos, map_one, sub_self]
    · exfalso
      let O := C.toScheme.presheaf.stalk x0
      let germ : S →+* O := (C.toScheme.presheaf.germ V'.1 x0 hx0_V').hom
      let _ : Algebra S O := C.toScheme.presheaf.algebra_section_stalk (⟨x0, hx0_V'⟩ : V'.1)
      have _ : IsLocalization.AtPrime O (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal :=
        V'.2.isLocalization_stalk ⟨x0, hx0_V'⟩
      have hprime_le_nzd : (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal.primeCompl ≤ nonZeroDivisors S := by
        intro s hs
        exact mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ Ideal.zero_mem _)
      have hgerm_inj : Function.Injective germ := IsLocalization.injective O hprime_le_nzd
      have _ : IsDomain O := IsLocalization.isDomain_of_le_nonZeroDivisors O hprime_le_nzd
      obtain ⟨hα_pm, hα_germ⟩ := stalk_isoPow_action φ hm V1 V' hV'1 hV'φ hx0_V' hx0_fix
      let αHom : O ⟶ O := (C.toScheme.presheaf.stalkCongr (.of_eq hx0_fix.symm)).hom ≫ φ.hom.stalkMap x0
      let ev_stalk : O →+* k := IsLocalization.lift (M := (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal.primeCompl)
        (S := O) (g := ev0_S.toRingHom) (by
          rintro ⟨y, hy⟩
          exact Ne.isUnit fun h0 => hy (by rw [hP0'_eq, ← hker_ev0_S]; exact h0))
      have hev_germ : ∀ z : S, ev_stalk (germ z) = ev0_S z := fun z => IsLocalization.lift_eq _ z
      have hmax_eq : IsLocalRing.maximalIdeal O = Ideal.span ({germ w} : Set O) := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (V'.2.primeIdealOf ⟨x0, hx0_V'⟩).asIdeal O,
          hP0'_eq, Ideal.map_span, Set.image_singleton]
        rfl
      have hker_ev_stalk : RingHom.ker ev_stalk = Ideal.span ({germ w} : Set O) := by
        rw [← hmax_eq]
        refine ((IsLocalRing.maximalIdeal.isMaximal O).eq_of_le ?_ ?_).symm
        · intro htop
          have h1_mem : (1 : O) ∈ RingHom.ker ev_stalk := htop ▸ trivial
          have h1_eq : ev_stalk 1 = 0 := h1_mem
          rw [map_one] at h1_eq; exact one_ne_zero h1_eq
        · rw [hmax_eq, Ideal.span_le, Set.singleton_subset_iff]
          change ev_stalk (germ w) = 0; rw [hev_germ, hev0_S_w]
      have hα_w0 : αHom.hom (germ w) = germ w * germ q := by
        have h1' := hα_germ w1
        change αHom.hom (germ w) = germ w' at h1'
        rw [h1', hq_mul, map_mul]
      exact odd_stalk_order_contradiction hp m h2 αHom.hom hα_pm ev_stalk
        (fun h0 => hw_ne (hgerm_inj (h0.trans (map_zero _).symm)))
        (by rw [hev_germ, hev0_S_w]) hker_ev_stalk hα_w0 (by rw [hev_germ, hneg])
  -- Prove `Ideal.span {u' - u, w' - w} = Ideal.span {w ^ 3}` and compute `finrank = 3`.
  have hlam_unit : IsUnit (-(algebraMap k S b) * algebraMap k S c⁻¹ * tInv * huInv) :=
    ((((Ne.isUnit hb).map (algebraMap k S)).neg).mul ((Ne.isUnit (inv_ne_zero hc)).map (algebraMap k S))).mul
      ht_unit.unit⁻¹.isUnit |>.mul hhu_unit.unit⁻¹.isUnit
  have hIZ_w3 : (CurveGraph.fixedPointLocus C.str φ.hom hφ_over).ideal V' =
      Ideal.span ({w ^ 3} : Set S) := by
    rw [hIZ_eq]
    exact odd_ideal_eq_span_w_cube h2 hlam_unit hspan_w4 hq_mul he4 hq_sub1_mem
  rw [hIZ_w3, odd_finrank_quot_w_cube_eq_three hc fInf h h1 hfInf_eq hh1 eR1 r_map (fun _ => rfl)
    s1 rfl hw_sq hu_eq_w2]
  norm_num

/-! ## Section 3: Combined Fixed-Point Intersection Theorem (`b ≠ 0`) -/

/-- When `ψ_A1 X = X + C b` with `b ≠ 0` and `p > 2`, the fixed-point intersection number of `φ` is
`V(φ) = 4 - (f.natDegree % 2 : ℤ)` (`4` if `deg f` is even, `3` if `deg f` is odd). -/
theorem hyperelliptic_fixedPointIntersection_of_b_ne_zero {p : ℕ} [Fact p.Prime] (hp : 2 < p)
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
    {b : k} (hb : b ≠ 0) (hψ_X : ψ_A1 Polynomial.X = Polynomial.X + Polynomial.C b) :
    let _ : IsCurve k C.str := smoothCurve_isCurve C
    CurveGraph.fixedPointIntersection C.str (IsCurve.topologicalKrullDim_eq_one (f := C.str)).le
      φ.hom hφ_over = 4 - (f.natDegree % 2 : ℤ) := by
  intro _
  rcases Nat.even_or_odd f.natDegree with heven | hodd
  · have hV := hyperelliptic_fixedPointIntersection_even hp π c f hmodel φ ψ ψ_A1 hφ_over hψ_over
      hcomm hψ_A1 hp_ord hb hψ_X heven
    dsimp only at hV
    rw [hV]
    have hmod : f.natDegree % 2 = 0 := Nat.even_iff.mp heven
    omega
  · have hV := hyperelliptic_fixedPointIntersection_odd hp π c f hmodel φ ψ ψ_A1 hφ_over hψ_over
      hcomm hψ_A1 hp_ord hb hψ_X hodd
    dsimp only at hV
    rw [hV]
    have hmod : f.natDegree % 2 = 1 := Nat.odd_iff.mp hodd
    omega

end SimplyBranched.Conductors.DDMM
