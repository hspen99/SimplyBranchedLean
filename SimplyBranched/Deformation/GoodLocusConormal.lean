/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.GoodLocusBridge

/-!
# Spencer Lemma 2.9 Part I: Local Conormal Exact Sequence and `Ext¹` Quotient

This module establishes the canonical `u_b`-dependent conormal exact sequence
`0 → R_C -(a ↦ a • d u_b)→ Ω[R_C / Ω] → Ω[R_C / R_D] → 0` at each closed point `z` of a
smooth curve cover over an algebraically closed field `Ω` of characteristic zero, the local
quotient equivalence `SimplyBranched.extOneStalkEquivQuot`, and its scaling law under changing the
branch uniformizer `u' = r • u + O(u²)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

open SimplyBranched.Deformation SimplyBranched.CurveCover

namespace SimplyBranched

attribute [local instance] HasDerivedCategory.standard

/-! ### Section 1: Branch uniformizers and canonical `u_b`-dependent conormal sequence -/

section LocalConormalAndExt

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  {C D : SmoothCurve Ω} (π : CurveCover Ω C D)

/-- Packaged local ramification data at a closed point `z : C.toScheme`, extracted from
`Deformation.ramification_local_dichotomy`. -/
structure RamificationLocalData (z : C.toScheme) (hz : z ≠ genericPoint C.toScheme) where
  idx : ℕ
  one_le : 1 ≤ idx
  mem_support_iff : z ∈ (Deformation.ramificationIdealOfHom π.toHom).supportSet ↔ 2 ≤ idx
  simple_iff :
    ∀ r : (Deformation.ramificationIdealOfHom π.toHom).subscheme,
      (Deformation.ramificationIdealOfHom π.toHom).subschemeι.base r = z →
      (UnramifiedAt ((Deformation.ramificationIdealOfHom π.toHom).subschemeι ≫ C.str) r ↔ idx = 2)
  ramificationIdx_eq :
    let hb := Deformation.curveCover_map_ne_genericPoint π hz
    ∀ a_pt : π.fibrePts (Deformation.canonicalClosedGeomPoint D hb),
      (pullback.fst π.toHom (Deformation.canonicalClosedGeomPoint D hb).toHom).base a_pt = z →
      π.ramificationIdx (Deformation.canonicalClosedGeomPoint D hb) a_pt = idx

/-- Canonical `RamificationLocalData` witness at a closed point `z : C.toScheme`. -/
def ramificationLocalData (z : C.toScheme) (hz : z ≠ genericPoint C.toScheme) :
    RamificationLocalData π z hz :=
  let h := Deformation.ramification_local_dichotomy π hz
  { idx := h.choose
    one_le := h.choose_spec.1
    mem_support_iff := h.choose_spec.2.1
    simple_iff := h.choose_spec.2.2.1
    ramificationIdx_eq := h.choose_spec.2.2.2 }

/-- The ramification index `e_z ≥ 1` at any closed point `z : C.toScheme`, from `lemma_2_5`. -/
def ramificationIdxAt (z : C.toScheme) (hz : z ≠ genericPoint C.toScheme) : ℕ :=
  (ramificationLocalData π z hz).idx

/-- Every closed point of `C` has ramification index `e_z ≥ 1`. -/
theorem ramificationIdxAt_ge_one (z : C.toScheme) (hz : z ≠ genericPoint C.toScheme) :
    1 ≤ ramificationIdxAt π z hz :=
  (ramificationLocalData π z hz).one_le

/-- A closed point `z` lies in the ramification support iff its ramification index is at least `2`. -/
theorem ramificationIdxAt_ge_two_iff (z : C.toScheme) (hz : z ≠ genericPoint C.toScheme) :
    z ∈ ramificationSupportFinset π ↔ 2 ≤ ramificationIdxAt π z hz := by
  rw [mem_ramificationSupportFinset_iff]
  exact (ramificationLocalData π z hz).mem_support_iff

/-- Every point in `ramificationSupportFinset π` has ramification index at least `2`. -/
theorem ramificationIdxAt_ge_two_of_mem (z : ramificationSupportFinset π) :
    2 ≤ ramificationIdxAt π z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π z.2) :=
  (ramificationIdxAt_ge_two_iff π z.1 _).mp z.2

/-- A chosen uniformizer `u_b` in the DVR `𝒪_{D, b}` at a closed point `b : D.toScheme`, shared by
every ramification point in the fibre over `b`. -/
def branchUniformizer (D : SmoothCurve Ω) (b : D.toScheme) (hb : b ≠ genericPoint D.toScheme) :
    D.toScheme.presheaf.stalk b :=
  let _instDVR : IsDiscreteValuationRing (D.toScheme.presheaf.stalk b) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint D hb
  (@IsDiscreteValuationRing.exists_irreducible (D.toScheme.presheaf.stalk b) _ _ _instDVR).choose

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem irreducible_branchUniformizer (D : SmoothCurve Ω) (b : D.toScheme)
    (hb : b ≠ genericPoint D.toScheme) : Irreducible (branchUniformizer D b hb) :=
  let _instDVR : IsDiscreteValuationRing (D.toScheme.presheaf.stalk b) :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint D hb
  (@IsDiscreteValuationRing.exists_irreducible (D.toScheme.presheaf.stalk b) _ _ _instDVR).choose_spec

/-- Scalar tower `Ω → 𝒪_{D, π(z)} → 𝒪_{C, z}` on stalks. -/
theorem smoothCurve_stalkScalarTower {k₀ : Type u} [Field k₀] {C₀ D₀ : SmoothCurve k₀}
    (π₀ : CurveCover k₀ C₀ D₀) (z : C₀.toScheme) :
    @IsScalarTower k₀ (D₀.toScheme.presheaf.stalk (π₀.toHom.base z))
      (C₀.toScheme.presheaf.stalk z)
      (Deformation.smoothCurveStalkAlgebra D₀ (π₀.toHom.base z)).toSMul
      (Deformation.schemeStalkAlgebra π₀.toHom z).toSMul
      (Deformation.smoothCurveStalkAlgebra C₀ z).toSMul :=
  @IsScalarTower.of_algebraMap_eq _ _ _ _ _ _
    (Deformation.smoothCurveStalkAlgebra D₀ (π₀.toHom.base z))
    (Deformation.schemeStalkAlgebra π₀.toHom z)
    (Deformation.smoothCurveStalkAlgebra C₀ z) fun c => by
    let c_D : Γ(D₀.toScheme, ⊤) :=
      (D₀.str.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv.hom c)
    have h_str : C₀.str.appLE ⊤ ⊤ le_top = D₀.str.appLE ⊤ ⊤ le_top ≫ π₀.toHom.appLE ⊤ ⊤ le_top :=
      (congrArg (fun f => f.appLE ⊤ ⊤ le_top) π₀.over.symm).trans
        (Scheme.Hom.appLE_comp_appLE π₀.toHom D₀.str ⊤ ⊤ ⊤ le_top le_top).symm
    have hc1 : (C₀.str.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv.hom c) =
        (π₀.toHom.appLE ⊤ ⊤ le_top).hom c_D :=
      congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of k₀)).inv.hom c)) h_str
    change (C₀.toScheme.presheaf.germ ⊤ z trivial).hom
        ((C₀.str.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv.hom c)) =
      (π₀.toHom.stalkMap z).hom (D₀.toScheme.presheaf.germ ⊤ (π₀.toHom.base z) trivial c_D)
    rw [hc1]
    dsimp only [Scheme.Hom.appLE]
    exact (TopCat.Presheaf.germ_res_apply C₀.toScheme.presheaf
        (homOfLE (le_top : ⊤ ≤ π₀.toHom ⁻¹ᵁ ⊤)) z trivial ((π₀.toHom.app ⊤).hom c_D)).trans
      (Scheme.Hom.germ_stalkMap_apply π₀.toHom ⊤ z trivial c_D).symm

omit [CharZero Ω] [IsAlgClosed Ω] in
/-- Decompose a unit of a DVR with residue field `Ω` as `(r : Ω) • 1 + c * ϖ` with `r : Ωˣ`. -/
theorem dvr_unit_residue_decomp {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {ϖ : R} (hϖ : Irreducible ϖ) (u : Rˣ) :
    ∃ (r : Ωˣ) (c : R), (u : R) = (r : Ω) • (1 : R) + c * ϖ := by
  obtain ⟨r₀, hr₀⟩ := hres.2 (IsLocalRing.residue R (u : R))
  have hr_ne0 : r₀ ≠ 0 := by
    intro h0
    subst h0
    rw [map_zero] at hr₀
    have hmem : (u : R) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.Quotient.eq_zero_iff_mem.mp hr₀.symm
    exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit hmem
  let r : Ωˣ := Units.mk0 r₀ hr_ne0
  have hsub : (u : R) - algebraMap Ω R (r : Ω) ∈ IsLocalRing.maximalIdeal R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue R _ = 0
    rw [map_sub]
    have hcomp : IsLocalRing.residue R (algebraMap Ω R (r : Ω)) =
        algebraMap Ω (IsLocalRing.ResidueField R) (r : Ω) := rfl
    rw [hcomp, show (r : Ω) = r₀ from rfl, hr₀, sub_self]
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hsub
  obtain ⟨c, hc⟩ := hsub
  refine ⟨r, c, ?_⟩
  have h1 : (u : R) = algebraMap Ω R (r : Ω) + ϖ * c := eq_add_of_sub_eq' hc
  rw [h1, Algebra.algebraMap_eq_smul_one, mul_comm]

omit [CharZero Ω] [IsAlgClosed Ω] in
/-- Any two uniformizers `ϖ, ϖ'` of a DVR with residue field `Ω` satisfy
`ϖ' = (s : Ω) • ϖ + c * ϖ ^ 2` for some `s : Ωˣ` and `c : R`. -/
theorem dvr_uniformizer_change_decomp {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R)))
    {ϖ ϖ' : R} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') :
    ∃ (s : Ωˣ) (c : R), ϖ' = (s : Ω) • ϖ + c * ϖ ^ 2 := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ hϖ'
  obtain ⟨s, c, hc⟩ := dvr_unit_residue_decomp hres hϖ u
  refine ⟨s, c, ?_⟩
  calc ϖ' = ϖ * (u : R) := hu.symm
    _ = ϖ * ((s : Ω) • (1 : R) + c * ϖ) := by rw [hc]
    _ = (s : Ω) • ϖ + c * ϖ ^ 2 := by
        rw [mul_add, mul_smul_comm, mul_one, ← mul_assoc, mul_comm ϖ c, mul_assoc, ← sq]

/-- Local valuation exponent of an irreducible element `u` of `𝒪_{D, π(z)}` equals `ramificationIdxAt π z hz`. -/
theorem associated_pow_ramificationIdxAt {z : C.toScheme} (hz : z ≠ genericPoint C.toScheme)
    {u : D.toScheme.presheaf.stalk (π.toHom.base z)} (hu : Irreducible u)
    {ϖ : C.toScheme.presheaf.stalk z} (hϖ : Irreducible ϖ) :
    let hy := Deformation.curveCover_map_ne_genericPoint π hz
    let _instDVR_C : IsDiscreteValuationRing (C.toScheme.presheaf.stalk z) :=
      Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
    let _instDVR_D : IsDiscreteValuationRing (D.toScheme.presheaf.stalk (π.toHom.base z)) :=
      Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint D hy
    let _alg_f := Deformation.schemeStalkAlgebra π.toHom z
    ∃ w : (C.toScheme.presheaf.stalk z)ˣ,
      _alg_f.algebraMap u * (w : C.toScheme.presheaf.stalk z) = ϖ ^ ramificationIdxAt π z hz := by
  intro hy _instDVR_C _instDVR_D _alg_f
  have hiny : _alg_f.algebraMap u ≠ 0 :=
    fun h0 => hu.ne_zero (Deformation.stalkMap_injective_of_curveCover π z (h0.trans (map_zero _).symm))
  obtain ⟨e', w, hute⟩ := @IsDiscreteValuationRing.associated_pow_irreducible
    (C.toScheme.presheaf.stalk z) _ _ _instDVR_C _ hiny ϖ hϖ
  have hresC := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra C hz
  have hram := (ramificationLocalData π z hz).ramificationIdx_eq
  have he_eq : e' = ramificationIdxAt π z hz :=
    @Deformation.lemma_2_5_local_e_eq Ω _ _ _ C D π z hy _instDVR_C _instDVR_D _alg_f rfl
      (Deformation.smoothCurveStalkAlgebra C z) rfl hresC ϖ hϖ u hu e' w hute
      (ramificationIdxAt π z hz) hram
  exact ⟨w, he_eq ▸ hute⟩

/-- The canonical `u`-dependent conormal short complex at a closed point `z : C.toScheme`:
`0 ⟶ R_z -(a ↦ a • D(ι u))⟶ Ω[R_z / Ω] -(map)⟶ Ω[R_z / B_b] ⟶ 0`. -/
def localConormalShortComplex {z : C.toScheme} (_hz : z ≠ genericPoint C.toScheme)
    (u : D.toScheme.presheaf.stalk (π.toHom.base z)) :
    let R_z := C.toScheme.presheaf.stalk z
    let _alg_f := Deformation.schemeStalkAlgebra π.toHom z
    let _algΩC := Deformation.smoothCurveStalkAlgebra C z
    let _algΩD := Deformation.smoothCurveStalkAlgebra D (π.toHom.base z)
    let _tower := smoothCurve_stalkScalarTower π z
    ShortComplex (ModuleCat.{u} R_z) :=
  let R_z := C.toScheme.presheaf.stalk z
  let B_b := D.toScheme.presheaf.stalk (π.toHom.base z)
  let _alg_f := Deformation.schemeStalkAlgebra π.toHom z
  let _algΩC := Deformation.smoothCurveStalkAlgebra C z
  let _algΩD := Deformation.smoothCurveStalkAlgebra D (π.toHom.base z)
  let _tower := smoothCurve_stalkScalarTower π z
  ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R_z Ω[R_z ⁄ Ω]
      (KaehlerDifferential.D Ω R_z (algebraMap B_b R_z u))))
    (ModuleCat.ofHom (KaehlerDifferential.map Ω B_b R_z R_z))
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
      change (KaehlerDifferential.map Ω B_b R_z R_z)
          (r • KaehlerDifferential.D Ω R_z (algebraMap B_b R_z u)) = 0
      rw [(KaehlerDifferential.map Ω B_b R_z R_z).map_smul, KaehlerDifferential.map_D,
        Algebra.algebraMap_self, RingHom.id_apply,
        (KaehlerDifferential.D B_b R_z).map_algebraMap, smul_zero])

/-- Explicit expansion `e_KC (D(ι u)) = (v_z : R_zˣ) * ϖ ^ (e_z - 1)` for `u` irreducible. -/
theorem kaehlerEquiv_D_branchUniformizer {z : C.toScheme} (hz : z ≠ genericPoint C.toScheme)
    (u : D.toScheme.presheaf.stalk (π.toHom.base z)) (hu : Irreducible u)
    (ϖ : C.toScheme.presheaf.stalk z) (hϖ : Irreducible ϖ)
    (e_KC : let _instAlg := Deformation.smoothCurveStalkAlgebra C z
      Ω[C.toScheme.presheaf.stalk z ⁄ Ω] ≃ₗ[C.toScheme.presheaf.stalk z] C.toScheme.presheaf.stalk z) :
    let R_z := C.toScheme.presheaf.stalk z
    let _alg_f := Deformation.schemeStalkAlgebra π.toHom z
    let _algΩC := Deformation.smoothCurveStalkAlgebra C z
    ∃ v_z : R_zˣ,
      e_KC (KaehlerDifferential.D Ω R_z (_alg_f.algebraMap u)) =
        (v_z : R_z) * ϖ ^ (ramificationIdxAt π z hz - 1) := by
  intro R_z _alg_f _algΩC
  let B_b := D.toScheme.presheaf.stalk (π.toHom.base z)
  let hy := Deformation.curveCover_map_ne_genericPoint π hz
  let _instDVR_C : IsDiscreteValuationRing R_z :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
  let _instDVR_D : IsDiscreteValuationRing B_b :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint D hy
  let _algΩD := Deformation.smoothCurveStalkAlgebra D (π.toHom.base z)
  let _tower := smoothCurve_stalkScalarTower π z
  have hresC := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra C hz
  have hu_ϖ : IsUnit (e_KC (KaehlerDifferential.D Ω R_z ϖ)) :=
    Deformation.isUnit_kaehlerEquiv_irreducible hresC e_KC hϖ
  obtain ⟨w, hute⟩ := associated_pow_ramificationIdxAt π hz hu hϖ
  let he1 := ramificationIdxAt_ge_one π z hz
  let e := ramificationIdxAt π z hz
  let w' : R_zˣ := w⁻¹
  have hute' : _alg_f.algebraMap u = (w' : R_z) * ϖ ^ e := by
    calc _alg_f.algebraMap u
        = _alg_f.algebraMap u * ((w : R_z) * (w' : R_z)) := by rw [Units.mul_inv, mul_one]
      _ = (_alg_f.algebraMap u * (w : R_z)) * (w' : R_z) := (mul_assoc _ _ _).symm
      _ = (w' : R_z) * ϖ ^ e := by rw [hute, mul_comm]
  have hD_comp : KaehlerDifferential.D Ω R_z (_alg_f.algebraMap u) =
      ϖ ^ (e - 1) • (((e : ℕ) : R_z) • (w' : R_z) • KaehlerDifferential.D Ω R_z ϖ +
        ϖ • KaehlerDifferential.D Ω R_z (w' : R_z)) := by
    have h1 : (w' : R_z) • (((e : ℕ) : R_z) • ϖ ^ (e - 1) • KaehlerDifferential.D Ω R_z ϖ) =
        ϖ ^ (e - 1) • (((e : ℕ) : R_z) • (w' : R_z) • KaehlerDifferential.D Ω R_z ϖ) := by
      rw [smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
    have h2 : (ϖ ^ e) • KaehlerDifferential.D Ω R_z (w' : R_z) =
        ϖ ^ (e - 1) • (ϖ • KaehlerDifferential.D Ω R_z (w' : R_z)) := by
      rw [show ϖ ^ e = ϖ ^ (e - 1) * ϖ from by rw [← pow_succ, Nat.sub_add_cancel he1], mul_smul]
    rw [hute', Derivation.leibniz, (KaehlerDifferential.D Ω R_z).leibniz_pow ϖ e,
      ← Nat.cast_smul_eq_nsmul R_z e, h1, h2, ← smul_add]
  have hv_unit : IsUnit (((e : ℕ) : R_z) * (w' : R_z) * e_KC (KaehlerDifferential.D Ω R_z ϖ) +
      ϖ * e_KC (KaehlerDifferential.D Ω R_z (w' : R_z))) := by
    have hu_e : IsUnit ((e : ℕ) : R_z) := by
      rw [← map_natCast (algebraMap Ω R_z)]
      exact (Ne.isUnit (Nat.cast_ne_zero.mpr (by omega))).map _
    have hv0 : IsUnit (((e : ℕ) : R_z) * (w' : R_z) * e_KC (KaehlerDifferential.D Ω R_z ϖ)) :=
      (hu_e.mul w'.isUnit).mul hu_ϖ
    have hm0 : ϖ * e_KC (KaehlerDifferential.D Ω R_z (w' : R_z)) ∈ IsLocalRing.maximalIdeal R_z :=
      (IsLocalRing.maximalIdeal R_z).mul_mem_right _ (hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl)
    refine IsLocalRing.notMem_maximalIdeal.mp fun hadd =>
      IsLocalRing.notMem_maximalIdeal.mpr hv0 ?_
    have hsub := (IsLocalRing.maximalIdeal R_z).sub_mem hadd hm0
    rw [add_sub_cancel_right] at hsub
    exact hsub
  obtain ⟨v_z, hv_z⟩ := hv_unit
  refine ⟨v_z, ?_⟩
  rw [hD_comp, e_KC.map_smul, map_add, e_KC.map_smul, e_KC.map_smul, e_KC.map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hv_z, mul_comm]

/-- `localConormalShortComplex` is short exact whenever `u` is a uniformizer of `𝒪_{D, π(z)}`. -/
theorem localConormalShortComplex_shortExact {z : C.toScheme} (hz : z ≠ genericPoint C.toScheme)
    (u : D.toScheme.presheaf.stalk (π.toHom.base z)) (hu : Irreducible u) :
    (localConormalShortComplex π hz u).ShortExact := by
  let hy := Deformation.curveCover_map_ne_genericPoint π hz
  let R_z := C.toScheme.presheaf.stalk z
  let B_b := D.toScheme.presheaf.stalk (π.toHom.base z)
  let _instDVR_C : IsDiscreteValuationRing R_z :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint C hz
  let _instDVR_D : IsDiscreteValuationRing B_b :=
    Deformation.isDiscreteValuationRing_stalk_of_ne_genericPoint D hy
  let _alg_f := Deformation.schemeStalkAlgebra π.toHom z
  let _algΩC := Deformation.smoothCurveStalkAlgebra C z
  let _algΩD := Deformation.smoothCurveStalkAlgebra D (π.toHom.base z)
  let _tower := smoothCurve_stalkScalarTower π z
  obtain ⟨e_KC⟩ := Deformation.smoothCurve_stalk_kaehlerEquivSelf C z
  obtain ⟨e_KD⟩ := Deformation.smoothCurve_stalk_kaehlerEquivSelf D (π.toHom.base z)
  have hresD := Deformation.smoothCurve_residueFieldBijective_of_stalkAlgebra D hy
  obtain ⟨u_d, hud⟩ := Deformation.isUnit_kaehlerEquiv_irreducible hresD e_KD hu
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R_z
  obtain ⟨v_z, hv_z⟩ := kaehlerEquiv_D_branchUniformizer π hz u hu ϖ hϖ e_KC
  let α_stalk : R_z →ₗ[R_z] Ω[R_z ⁄ Ω] :=
    (KaehlerDifferential.mapBaseChange Ω B_b R_z).comp
      ((TensorProduct.AlgebraTensorModule.rid B_b R_z R_z).symm.trans
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_z _) e_KD.symm)).toLinearMap
  have hα_val : α_stalk (algebraMap B_b R_z (u_d : B_b)) =
      KaehlerDifferential.D Ω R_z (algebraMap B_b R_z u) := by
    dsimp only [α_stalk]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      show (TensorProduct.AlgebraTensorModule.rid B_b R_z R_z).symm (algebraMap B_b R_z (u_d : B_b)) =
        (algebraMap B_b R_z (u_d : B_b)) ⊗ₜ[B_b] (1 : B_b) from (LinearEquiv.symm_apply_eq _).mpr (by simp),
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
      ← mul_one (algebraMap B_b R_z (u_d : B_b)), ← Algebra.smul_def, TensorProduct.smul_tmul,
      ← e_KD.symm.map_smul, smul_eq_mul, mul_one, hud, e_KD.symm_apply_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    change ∀ ω : Ω[R_z ⁄ Ω], KaehlerDifferential.map Ω B_b R_z R_z ω = 0 →
      ∃ r : R_z, r • KaehlerDifferential.D Ω R_z (algebraMap B_b R_z u) = ω
    intro ω hω
    obtain ⟨t, ht⟩ := (KaehlerDifferential.exact_mapBaseChange_map Ω B_b R_z ω).mp hω
    have ht' : ∃ y : R_z, α_stalk y = ω := by
      dsimp only [α_stalk]
      let e_comp := (TensorProduct.AlgebraTensorModule.rid B_b R_z R_z).symm.trans
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_z _) e_KD.symm)
      refine ⟨e_comp.symm t, ?_⟩
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e_comp.apply_symm_apply, ht]
    obtain ⟨y, hy⟩ := ht'
    let ud_R : R_zˣ := Units.map (algebraMap B_b R_z : B_b →* R_z) u_d
    refine ⟨(ud_R⁻¹ : R_zˣ) * y, ?_⟩
    rw [← hα_val, ← map_smul, smul_eq_mul, show ((ud_R⁻¹ : R_zˣ) * y) * algebraMap B_b R_z (u_d : B_b) =
        y * ((ud_R : R_z) * (ud_R⁻¹ : R_zˣ)) from by change _ * (ud_R : R_z) = _; ring,
      Units.mul_inv, mul_one, hy]
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (LinearMap.toSpanSingleton R_z Ω[R_z ⁄ Ω]
      (KaehlerDifferential.D Ω R_z (algebraMap B_b R_z u)))
    intro a b hab
    have hsub : (a - b) • KaehlerDifferential.D Ω R_z (algebraMap B_b R_z u) = 0 := by
      change a • KaehlerDifferential.D Ω R_z (algebraMap B_b R_z u) =
        b • KaehlerDifferential.D Ω R_z (algebraMap B_b R_z u) at hab
      rw [sub_smul, hab, sub_self]
    have h0 := congrArg e_KC hsub
    rw [e_KC.map_smul, map_zero, hv_z, smul_eq_mul, mul_eq_zero] at h0
    have hnz : (v_z : R_z) * ϖ ^ (ramificationIdxAt π z hz - 1) ≠ 0 :=
      mul_ne_zero v_z.ne_zero (pow_ne_zero _ hϖ.ne_zero)
    exact sub_eq_zero.mp (h0.resolve_right hnz)
  · rw [ModuleCat.epi_iff_surjective]
    exact KaehlerDifferential.map_surjective Ω B_b R_z

/-- Helper: quotient identification `Ext¹_{R_z}(X₃, R_z) ≃ₗ[Ω] R_z ⧸ (m_z)` for a short exact
sequence `0 → R_z -(· • d_u)→ X₂ → X₃ → 0` with `e₂ : X₂ ≃ₗ[R_z] R_z` and `e₂ d_u = v_z * m_z`. -/
def extOneStalkEquivQuot_of {Ω : Type u} [Field Ω] {R_z : Type u} [CommRing R_z]
    [algRz : Algebra Ω R_z] [linRz : Linear Ω (ModuleCat.{u} R_z)]
    (hlinRz : linRz = @ModuleCat.linearOverField Ω inferInstance R_z inferInstance algRz)
    (m_z : R_z) {X₂ X₃ : ModuleCat.{u} R_z}
    (e₂ : X₂ ≃ₗ[R_z] R_z) (d_u : X₂) (g : X₂ ⟶ X₃)
    (hw : ModuleCat.ofHom (LinearMap.toSpanSingleton R_z X₂ d_u) ≫ g = 0)
    (hS : (ShortComplex.mk (ModuleCat.ofHom (LinearMap.toSpanSingleton R_z X₂ d_u)) g hw).ShortExact)
    (v_z : R_zˣ) (hv_z : e₂ d_u = (v_z : R_z) * m_z) :
    LinearEquivOn Ω
      (extModuleOfLinear linRz X₃ (ModuleCat.of R_z R_z) 1)
      (idealQuotientModuleOf algRz (Ideal.span {m_z})) := by
  let S_u := ShortComplex.mk (ModuleCat.ofHom (LinearMap.toSpanSingleton R_z X₂ d_u)) g hw
  have hproj_X2 : Module.Projective R_z S_u.X₂ := Module.Projective.of_equiv' e₂.symm
  have hExt_proj : ∀ ζ : Abelian.Ext.{u} S_u.X₂ (ModuleCat.of R_z R_z) 1, ζ = 0 :=
    fun _ => Abelian.Ext.eq_zero_of_projective _
  let eHomFun : @LinearMap Ω Ω _ _ (RingHom.id Ω)
      (S_u.X₁ ⟶ ModuleCat.of R_z R_z) R_z _ _
      (@Linear.homModule Ω _ (ModuleCat.{u} R_z) _ _ linRz S_u.X₁ (ModuleCat.of R_z R_z))
      algRz.toModule :=
    @LinearMap.mk Ω Ω _ _ (RingHom.id Ω)
      (S_u.X₁ ⟶ ModuleCat.of R_z R_z) R_z _ _
      (@Linear.homModule Ω _ (ModuleCat.{u} R_z) _ _ linRz S_u.X₁ (ModuleCat.of R_z R_z))
      algRz.toModule
      { toFun := fun φ => φ.hom 1
        map_add' := fun _ _ => rfl }
      (fun c φ => by
        rw [RingHom.id_apply]
        have hsm : (@HSMul.hSMul Ω (S_u.X₁ ⟶ ModuleCat.of R_z R_z) _
            (@instHSMul _ _ (@Linear.homModule Ω _ (ModuleCat.{u} R_z) _ _ linRz
              S_u.X₁ (ModuleCat.of R_z R_z)).toSMul) c φ).hom 1 =
            (algRz.algebraMap c) • (φ.hom 1) := by
          rw [hlinRz]
          rfl
        exact hsm.trans (by rw [smul_eq_mul, ← Algebra.smul_def]))
  let eHom : LinearEquivOn Ω
      (@Linear.homModule Ω _ (ModuleCat.{u} R_z) _ _ linRz S_u.X₁ (ModuleCat.of R_z R_z))
      algRz.toModule :=
    @LinearEquiv.mk Ω Ω _ _ (RingHom.id Ω) (RingHom.id Ω) _ _
      (S_u.X₁ ⟶ ModuleCat.of R_z R_z) R_z _ _
      (@Linear.homModule Ω _ (ModuleCat.{u} R_z) _ _ linRz S_u.X₁ (ModuleCat.of R_z R_z))
      algRz.toModule
      eHomFun
      (fun r => ModuleCat.ofHom (LinearMap.lsmul R_z R_z r))
      (fun φ => by
        refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
        change (φ.hom 1) * r = φ.hom r
        rw [mul_comm, ← smul_eq_mul, ← φ.hom.map_smul, smul_eq_mul, mul_one])
      (fun r => mul_one r)
  have hrng : ∀ r : R_z,
      (∃ φ : S_u.X₂ ⟶ ModuleCat.of R_z R_z, eHom (S_u.f ≫ φ) = r) ↔
        r ∈ (Ideal.span {m_z}).restrictScalars Ω := by
    intro r
    change _ ↔ r ∈ Ideal.span {m_z}
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨φ, rfl⟩
      let φ₀ : R_z →ₗ[R_z] R_z := φ.hom.comp e₂.symm.toLinearMap
      have hφ : φ.hom d_u = φ₀ 1 * e₂ d_u := by
        have h1 : e₂.symm (e₂ d_u) = d_u := e₂.symm_apply_apply _
        dsimp [φ₀]
        conv_lhs => rw [← h1]
        have h2 : φ.hom (e₂.symm (e₂ d_u)) = (e₂ d_u) • φ.hom (e₂.symm 1) := by
          rw [← φ.hom.map_smul, ← e₂.symm.map_smul, smul_eq_mul, mul_one]
        rw [h2, smul_eq_mul, mul_comm]
      refine ⟨(v_z : R_z) * φ₀ 1, ?_⟩
      change φ.hom ((LinearMap.toSpanSingleton R_z X₂ d_u) 1) = _
      rw [LinearMap.toSpanSingleton_apply, one_smul, hφ, hv_z]
      ring
    · rintro ⟨c, rfl⟩
      refine ⟨ModuleCat.ofHom ((LinearMap.lsmul R_z R_z (c * (v_z⁻¹ : R_zˣ))).comp e₂.toLinearMap), ?_⟩
      change (c * (v_z⁻¹ : R_zˣ)) * e₂ ((LinearMap.toSpanSingleton R_z X₂ d_u) 1) = _
      rw [LinearMap.toSpanSingleton_apply, one_smul, hv_z]
      calc (c * (v_z⁻¹ : R_zˣ)) * ((v_z : R_z) * m_z)
          = (m_z * c) * ((v_z⁻¹ : R_zˣ) * (v_z : R_z)) := by ring
        _ = m_z * c := by rw [Units.inv_mul, mul_one]
  let e_sub := Deformation.quotEquivExtOneOfShortExact hS (ModuleCat.of R_z R_z) hExt_proj
    eHom ((Ideal.span {m_z}).restrictScalars Ω) hrng
  exact e_sub.symm.trans (idealQuotientSubmoduleEquiv _)

theorem extOneStalkEquivQuot_of_symm_mk {Ω : Type u} [Field Ω] {R_z : Type u} [CommRing R_z]
    [algRz : Algebra Ω R_z] [linRz : Linear Ω (ModuleCat.{u} R_z)]
    (hlinRz : linRz = @ModuleCat.linearOverField Ω inferInstance R_z inferInstance algRz)
    (m_z : R_z) {X₂ X₃ : ModuleCat.{u} R_z}
    (e₂ : X₂ ≃ₗ[R_z] R_z) (d_u : X₂) (g : X₂ ⟶ X₃)
    (hw : ModuleCat.ofHom (LinearMap.toSpanSingleton R_z X₂ d_u) ≫ g = 0)
    (hS : (ShortComplex.mk (ModuleCat.ofHom (LinearMap.toSpanSingleton R_z X₂ d_u)) g hw).ShortExact)
    (v_z : R_zˣ) (hv_z : e₂ d_u = (v_z : R_z) * m_z) (r : R_z) :
    (extOneStalkEquivQuot_of hlinRz m_z e₂ d_u g hw hS v_z hv_z).symm
        (Ideal.Quotient.mk (Ideal.span {m_z}) r) =
      hS.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul R_z R_z r)))
        (add_zero 1) := by
  have hid := @idealQuotientSubmoduleEquiv_symm_mk Ω R_z _ _ algRz (Ideal.span {m_z}) r
  dsimp only [extOneStalkEquivQuot_of, LinearEquiv.symm_trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  rw [hid]
  exact quotEquivExtOneOfShortExact_mk hS (ModuleCat.of R_z R_z) _ _ _ _ r

/-- Canonical `u`-dependent `Ω`-linear equivalence
`Ext¹_{R_z}(Ω[R_z / B_b], R_z) ≃ₗ[Ω] R_z ⧸ Ideal.span {ϖ ^ (e_z - 1)}`. -/
def extOneStalkEquivQuot {z : C.toScheme} (hz : z ≠ genericPoint C.toScheme)
    (u : D.toScheme.presheaf.stalk (π.toHom.base z)) (hu : Irreducible u)
    (ϖ : C.toScheme.presheaf.stalk z) (hϖ : Irreducible ϖ) :
    let R_z := C.toScheme.presheaf.stalk z
    let B_b := D.toScheme.presheaf.stalk (π.toHom.base z)
    let _alg_f := Deformation.schemeStalkAlgebra π.toHom z
    let _algΩC := Deformation.smoothCurveStalkAlgebra C z
    LinearEquivOn Ω
      (moduleCatExtModuleOfAlgebra _algΩC
        (ModuleCat.of R_z Ω[R_z ⁄ B_b]) (ModuleCat.of R_z R_z) 1)
      (idealQuotientModuleOf _algΩC
        (Ideal.span {ϖ ^ (ramificationIdxAt π z hz - 1)})) := by
  intro R_z B_b _alg_f _algΩC
  let _algΩD := Deformation.smoothCurveStalkAlgebra D (π.toHom.base z)
  let _tower := smoothCurve_stalkScalarTower π z
  let S_u := localConormalShortComplex π hz u
  have hS_u : S_u.ShortExact := localConormalShortComplex_shortExact π hz u hu
  let e_KC := (Deformation.smoothCurve_stalk_kaehlerEquivSelf C z).some
  let hkv := kaehlerEquiv_D_branchUniformizer π hz u hu ϖ hϖ e_KC
  exact @extOneStalkEquivQuot_of Ω _ R_z _ _algΩC
    (@ModuleCat.linearOverField Ω inferInstance R_z inferInstance _algΩC) rfl
    (ϖ ^ (ramificationIdxAt π z hz - 1)) (ModuleCat.of R_z Ω[R_z ⁄ Ω])
    (ModuleCat.of R_z Ω[R_z ⁄ B_b]) e_KC
    (KaehlerDifferential.D Ω R_z (_alg_f.algebraMap u)) S_u.g S_u.zero hS_u
    hkv.choose hkv.choose_spec

theorem extOneStalkEquivQuot_symm_mk {z : C.toScheme} (hz : z ≠ genericPoint C.toScheme)
    (u : D.toScheme.presheaf.stalk (π.toHom.base z)) (hu : Irreducible u)
    (ϖ : C.toScheme.presheaf.stalk z) (hϖ : Irreducible ϖ)
    (r : C.toScheme.presheaf.stalk z) :
    (extOneStalkEquivQuot π hz u hu ϖ hϖ).symm
        (Ideal.Quotient.mk (Ideal.span {ϖ ^ (ramificationIdxAt π z hz - 1)}) r) =
      (localConormalShortComplex_shortExact π hz u hu).extClass.comp
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.lsmul _ _ r))) (add_zero 1) := by
  let R_z := C.toScheme.presheaf.stalk z
  let _alg_f := Deformation.schemeStalkAlgebra π.toHom z
  let _algΩC := Deformation.smoothCurveStalkAlgebra C z
  let _algΩD := Deformation.smoothCurveStalkAlgebra D (π.toHom.base z)
  let _tower := smoothCurve_stalkScalarTower π z
  let S_u := localConormalShortComplex π hz u
  have hS_u : S_u.ShortExact := localConormalShortComplex_shortExact π hz u hu
  let e_KC := (Deformation.smoothCurve_stalk_kaehlerEquivSelf C z).some
  let hkv := kaehlerEquiv_D_branchUniformizer π hz u hu ϖ hϖ e_KC
  exact @extOneStalkEquivQuot_of_symm_mk Ω _ R_z _ _algΩC
    (@ModuleCat.linearOverField Ω inferInstance R_z inferInstance _algΩC) rfl
    (ϖ ^ (ramificationIdxAt π z hz - 1)) (ModuleCat.of R_z Ω[R_z ⁄ Ω])
    _ e_KC (KaehlerDifferential.D Ω R_z (_alg_f.algebraMap u)) S_u.g S_u.zero hS_u
    hkv.choose hkv.choose_spec r

/-- Helper: algebraic differential relation `D(ι u') = δ_u • D(ι u)` and `δ_u ≡ r (mod ϖ^{e-1})`. -/
theorem extOneStalkEquivQuot_change_branchUniformizer_aux
    {Ω B_b R_z : Type u} [Field Ω] [CommRing B_b] [CommRing R_z]
    [alg_f : Algebra B_b R_z] [algΩC : Algebra Ω R_z]
    (e : ℕ) (he1 : 1 ≤ e)
    (u u' : R_z) (r : Ωˣ) (c_u : B_b)
    (huu' : u' = algΩC.algebraMap (r : Ω) * u + alg_f.algebraMap c_u * u ^ 2)
    (ϖ : R_z) (w' v_z : R_zˣ)
    (hute' : u = (w' : R_z) * ϖ ^ e)
    (e_KC : Ω[R_z ⁄ Ω] ≃ₗ[R_z] R_z)
    (hv_z : e_KC (KaehlerDifferential.D Ω R_z u) = (v_z : R_z) * ϖ ^ (e - 1)) :
    let c' : R_z := e_KC (KaehlerDifferential.D Ω R_z (alg_f.algebraMap c_u))
    let δ_u : R_z := algΩC.algebraMap (r : Ω) + 2 * (alg_f.algebraMap c_u) * u +
      (w' : R_z) ^ 2 * c' * (v_z⁻¹ : R_zˣ) * ϖ ^ (e + 1)
    KaehlerDifferential.D Ω R_z u' = δ_u • KaehlerDifferential.D Ω R_z u ∧
      δ_u - algΩC.algebraMap (r : Ω) ∈ Ideal.span {ϖ ^ (e - 1)} := by
  intro c' δ_u
  refine ⟨?_, ?_⟩
  · apply e_KC.injective
    rw [huu', map_add, Derivation.leibniz, Derivation.leibniz,
      (KaehlerDifferential.D Ω R_z).map_algebraMap (r : Ω), smul_zero, add_zero,
      (KaehlerDifferential.D Ω R_z).leibniz_pow _ 2, ← Nat.cast_smul_eq_nsmul R_z 2,
      map_add, e_KC.map_smul, map_add,
      e_KC.map_smul, e_KC.map_smul, e_KC.map_smul, e_KC.map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hv_z, show e_KC (KaehlerDifferential.D Ω R_z (alg_f.algebraMap c_u)) = c' from rfl,
      show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    have hpow : ϖ ^ (e + 1) * ϖ ^ (e - 1) = ϖ ^ (2 * e) := by
      rw [← pow_add, show (e + 1) + (e - 1) = 2 * e by omega]
    have hR : e_KC (δ_u • KaehlerDifferential.D Ω R_z u) =
        δ_u * ((v_z : R_z) * ϖ ^ (e - 1)) := by
      rw [e_KC.map_smul, hv_z, smul_eq_mul]
    have h_u_sq : u ^ 2 = (w' : R_z) ^ 2 * ϖ ^ (2 * e) := by
      rw [hute', mul_pow, ← pow_mul, show e * 2 = 2 * e by ring]
    have h_term : ((w' : R_z) ^ 2 * c' * (v_z⁻¹ : R_zˣ) * ϖ ^ (e + 1)) *
        ((v_z : R_z) * ϖ ^ (e - 1)) = (w' : R_z) ^ 2 * ϖ ^ (2 * e) * c' := by
      calc ((w' : R_z) ^ 2 * c' * (v_z⁻¹ : R_zˣ) * ϖ ^ (e + 1)) * ((v_z : R_z) * ϖ ^ (e - 1))
          = ((w' : R_z) ^ 2 * c') * ((v_z⁻¹ : R_zˣ) * (v_z : R_z)) *
              (ϖ ^ (e + 1) * ϖ ^ (e - 1)) := by ring
        _ = (w' : R_z) ^ 2 * ϖ ^ (2 * e) * c' := by
            rw [Units.inv_mul, mul_one, hpow]
            ring
    rw [hR]
    dsimp only [δ_u]
    rw [add_mul, add_mul, h_term, h_u_sq]
    simp only [Nat.cast_ofNat]
    ring
  · have hdiff : δ_u - algΩC.algebraMap (r : Ω) =
        ϖ ^ (e - 1) * (2 * (alg_f.algebraMap c_u) * (w' : R_z) * ϖ +
          (w' : R_z) ^ 2 * c' * (v_z⁻¹ : R_zˣ) * ϖ ^ 2) := by
      have hp1 : ϖ ^ (e - 1) * ϖ = ϖ ^ e := by
        rw [mul_comm, ← pow_succ', Nat.sub_add_cancel he1]
      have hp2 : ϖ ^ (e - 1) * ϖ ^ 2 = ϖ ^ (e + 1) := by
        rw [← pow_add, show e - 1 + 2 = e + 1 by omega]
      dsimp only [δ_u]
      rw [hute', add_assoc, add_sub_cancel_left, mul_add]
      congr 1
      · calc 2 * alg_f.algebraMap c_u * ((w' : R_z) * ϖ ^ e)
            = 2 * alg_f.algebraMap c_u * (w' : R_z) * (ϖ ^ (e - 1) * ϖ) := by rw [hp1]; ring
          _ = ϖ ^ (e - 1) * (2 * alg_f.algebraMap c_u * (w' : R_z) * ϖ) := by ring
      · calc (w' : R_z) ^ 2 * c' * (v_z⁻¹ : R_zˣ) * ϖ ^ (e + 1)
            = (w' : R_z) ^ 2 * c' * (v_z⁻¹ : R_zˣ) * (ϖ ^ (e - 1) * ϖ ^ 2) := by rw [hp2]
          _ = ϖ ^ (e - 1) * ((w' : R_z) ^ 2 * c' * (v_z⁻¹ : R_zˣ) * ϖ ^ 2) := by ring
    rw [hdiff, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _

set_option backward.isDefEq.respectTransparency false in
/-- Scaling law under change of branch uniformizer `u' = (r : Ω) • u + c_u * u ^ 2` (`r : Ωˣ`)
at a ramified closed point `z` (`2 ≤ e_z`): `extOneStalkEquivQuot` scales by `r`. -/
theorem extOneStalkEquivQuot_change_branchUniformizer {z : C.toScheme} (hz : z ≠ genericPoint C.toScheme)
    (he2 : 2 ≤ ramificationIdxAt π z hz)
    (u u' : D.toScheme.presheaf.stalk (π.toHom.base z)) (hu : Irreducible u) (hu' : Irreducible u')
    (r : Ωˣ) (c_u : D.toScheme.presheaf.stalk (π.toHom.base z))
    (huu' : u' = @HSMul.hSMul Ω _ _
      (@instHSMul _ _ (Deformation.smoothCurveStalkAlgebra D (π.toHom.base z)).toSMul) (r : Ω) u +
      c_u * u ^ 2)
    (ϖ : C.toScheme.presheaf.stalk z) (hϖ : Irreducible ϖ)
    (ξ : Abelian.Ext.{u}
      (ModuleCat.of (C.toScheme.presheaf.stalk z)
        (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom.base z))
          (C.toScheme.presheaf.stalk z) _ _ (Deformation.schemeStalkAlgebra π.toHom z)))
      (ModuleCat.of (C.toScheme.presheaf.stalk z) (C.toScheme.presheaf.stalk z)) 1) :
    extOneStalkEquivQuot π hz u' hu' ϖ hϖ ξ =
      @HSMul.hSMul Ω _ _
        (@instHSMul _ _ (idealQuotientModuleOf (Deformation.smoothCurveStalkAlgebra C z)
          (Ideal.span {ϖ ^ (ramificationIdxAt π z hz - 1)})).toSMul)
        (r : Ω) (extOneStalkEquivQuot π hz u hu ϖ hϖ ξ) := by
  let R_z := C.toScheme.presheaf.stalk z
  let B_b := D.toScheme.presheaf.stalk (π.toHom.base z)
  let _alg_f := Deformation.schemeStalkAlgebra π.toHom z
  let _algΩC := Deformation.smoothCurveStalkAlgebra C z
  let _algΩD := Deformation.smoothCurveStalkAlgebra D (π.toHom.base z)
  let _tower := smoothCurve_stalkScalarTower π z
  let e_KC := (Deformation.smoothCurve_stalk_kaehlerEquivSelf C z).some
  obtain ⟨v_z, hv_z⟩ := kaehlerEquiv_D_branchUniformizer π hz u hu ϖ hϖ e_KC
  obtain ⟨w, hute⟩ := associated_pow_ramificationIdxAt π hz hu hϖ
  let e := ramificationIdxAt π z hz
  let w' : R_zˣ := w⁻¹
  have hute' : _alg_f.algebraMap u = (w' : R_z) * ϖ ^ e := by
    calc _alg_f.algebraMap u
        = _alg_f.algebraMap u * ((w : R_z) * (w' : R_z)) := by rw [Units.mul_inv, mul_one]
      _ = (_alg_f.algebraMap u * (w : R_z)) * (w' : R_z) := (mul_assoc _ _ _).symm
      _ = (w' : R_z) * ϖ ^ e := by rw [hute, mul_comm]
  have hu'_map : _alg_f.algebraMap u' =
      _algΩC.algebraMap (r : Ω) * _alg_f.algebraMap u +
        _alg_f.algebraMap c_u * (_alg_f.algebraMap u) ^ 2 := by
    rw [huu', map_add, map_mul, map_pow]
    congr 1
    change _alg_f.algebraMap (@HSMul.hSMul Ω B_b B_b (@instHSMul _ _ _algΩD.toSMul) (r : Ω) u) =
      _algΩC.algebraMap (r : Ω) * _alg_f.algebraMap u
    rw [@Algebra.smul_def Ω B_b _ _ _algΩD (r : Ω) u, map_mul, _tower.algebraMap_eq]
    rfl
  obtain ⟨hD_rel, hδ_mod⟩ := @extOneStalkEquivQuot_change_branchUniformizer_aux Ω B_b R_z _ _ _
    _alg_f _algΩC e (by omega) (_alg_f.algebraMap u) (_alg_f.algebraMap u')
    r c_u hu'_map ϖ w' v_z hute' e_KC hv_z
  let c' : R_z := e_KC (@KaehlerDifferential.D Ω R_z _ _ _algΩC (_alg_f.algebraMap c_u))
  let δ_u : R_z :=
    _algΩC.algebraMap (r : Ω) + 2 * (_alg_f.algebraMap c_u) * (_alg_f.algebraMap u) +
      (w' : R_z) ^ 2 * c' * (v_z⁻¹ : R_zˣ) * ϖ ^ (e + 1)
  let q := extOneStalkEquivQuot π hz u hu ϖ hϖ ξ
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective q
  have hξ_eq : ξ = (extOneStalkEquivQuot π hz u hu ϖ hϖ).symm (Ideal.Quotient.mk _ a) := by
    rw [ha]
    exact ((extOneStalkEquivQuot π hz u hu ϖ hϖ).symm_apply_apply ξ).symm
  have hnat_ext := CategoryTheory.ShortComplex.ShortExact.extClass_naturality
    (localConormalShortComplex_shortExact π hz u' hu')
    (localConormalShortComplex_shortExact π hz u hu)
    (ShortComplex.homMk (ModuleCat.ofHom (LinearMap.lsmul R_z R_z δ_u)) (𝟙 _) (𝟙 _)
      (by
        dsimp only [localConormalShortComplex]
        refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
        change (δ_u * t) • @KaehlerDifferential.D Ω R_z _ _ _algΩC (_alg_f.algebraMap u) =
          t • @KaehlerDifferential.D Ω R_z _ _ _algΩC (_alg_f.algebraMap u')
        rw [hD_rel, smul_smul, mul_comm])
      (by
        dsimp only [localConormalShortComplex]
        rw [Category.id_comp, Category.comp_id]))
  dsimp only [ShortComplex.homMk] at hnat_ext
  rw [Abelian.Ext.mk₀_id_comp] at hnat_ext
  have hsymm_eq : (extOneStalkEquivQuot π hz u' hu' ϖ hϖ).symm (Ideal.Quotient.mk _ (δ_u * a)) =
      (extOneStalkEquivQuot π hz u hu ϖ hϖ).symm (Ideal.Quotient.mk _ a) := by
    rw [extOneStalkEquivQuot_symm_mk, extOneStalkEquivQuot_symm_mk]
    have hmul_hom : ModuleCat.ofHom (LinearMap.lsmul R_z R_z (δ_u * a)) =
        ModuleCat.ofHom (LinearMap.lsmul R_z R_z δ_u) ≫
          ModuleCat.ofHom (LinearMap.lsmul R_z R_z a) := by
      refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
      change (δ_u * a) * t = a * (δ_u * t)
      ring
    rw [hmul_hom, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (add_zero 1), hnat_ext]
  have hmk_eq : Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) (δ_u * a) =
      @HSMul.hSMul Ω _ _ (@instHSMul _ _ (idealQuotientModuleOf _algΩC _).toSMul)
        (r : Ω) (Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) a) := by
    have hsm : @HSMul.hSMul Ω _ _ (@instHSMul _ _ (idealQuotientModuleOf _algΩC _).toSMul)
        (r : Ω) (Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) a) =
        (idealQuotientAlgebraOf _algΩC (Ideal.span {ϖ ^ (e - 1)})).algebraMap (r : Ω) *
          Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) a :=
      @Algebra.smul_def Ω (R_z ⧸ Ideal.span {ϖ ^ (e - 1)}) _ _
        (idealQuotientAlgebraOf _algΩC _) (r : Ω) (Ideal.Quotient.mk _ a)
    rw [hsm]
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) (δ_u * a) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) (_algΩC.algebraMap (r : Ω)) *
        Ideal.Quotient.mk (Ideal.span {ϖ ^ (e - 1)}) a
    rw [← map_mul, Ideal.Quotient.eq, ← sub_mul]
    exact Ideal.mul_mem_right a _ hδ_mod
  calc extOneStalkEquivQuot π hz u' hu' ϖ hϖ ξ
      = extOneStalkEquivQuot π hz u' hu' ϖ hϖ
          ((extOneStalkEquivQuot π hz u hu ϖ hϖ).symm (Ideal.Quotient.mk _ a)) := by rw [← hξ_eq]
    _ = extOneStalkEquivQuot π hz u' hu' ϖ hϖ
          ((extOneStalkEquivQuot π hz u' hu' ϖ hϖ).symm (Ideal.Quotient.mk _ (δ_u * a))) := by
        rw [hsymm_eq]
    _ = Ideal.Quotient.mk _ (δ_u * a) := (extOneStalkEquivQuot π hz u' hu' ϖ hϖ).apply_symm_apply _
    _ = @HSMul.hSMul Ω _ _ (@instHSMul _ _ (idealQuotientModuleOf _algΩC _).toSMul) (r : Ω) q :=
        hmk_eq.trans (congrArg (fun x =>
          @HSMul.hSMul Ω _ _ (@instHSMul _ _ (idealQuotientModuleOf _algΩC _).toSMul) (r : Ω) x) ha)

end LocalConormalAndExt


end SimplyBranched
