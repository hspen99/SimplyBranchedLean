/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.Deformation.Definitions
public import SimplyBranched.Deformation.FormalSplitting
public import SimplyBranched.Deformation.FormalTrunc
public import SimplyBranched.Deformation.GoodLocus
public import SimplyBranched.Deformation.GoodLocusConormal
public import SimplyBranched.Deformation.MainTheoremGenericFibreCluster
public import SimplyBranched.Deformation.MainTheoremGenericFibreLocal
public import SimplyBranched.Deformation.MainTheoremGenericFibreTruncLift
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleAffineSpace
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

/-!
# Existence of local formal completion charts on a formal deformation

Constructs `LocalFormalChart π 𝒟_inf z` around every ramification point `z ∈ ramSupport π` of
a formal deformation `𝒟_inf : DeformationOver π (powerSeriesAug K)`:
1. Étale-local affine space factorization (`exists_affine_open_etale_affineSpace`) + relative
   dimension uniqueness gives `d = 1` and a local smooth coordinate `x_sec`.
2. Two-step infinitesimal lifting (`Algebra.FormallyEtale`) into `TruncRing (TruncRing Ω n) m`
   constructs `Φ_raw : Γ(C_psΩ, W) →+* PowerSeries (PowerSeries Ω)` compatible with the
   `t = 0` reduction `Φ₀_raw : 𝒪_{C_Ω, z} →+* PowerSeries Ω`.
3. `binomialSeries` Hensel `e`-th root extraction + `PowerSeries.substInvOfIsUnit` normalizes
   the branch coordinate pullback mod `t` to `X^e` and `varpi` mod `t` to `X + O(X^2)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace SimplyBranched.Deformation

section RedToBaseCΩ

private lemma q₀_comp_decompBaseMapKΩ (K : Type u) [Field K] :
    reductionPoint (powerSeriesAug (AlgebraicClosure K)) ≫ decompBaseMapKΩ K =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
        reductionPoint (powerSeriesAug K) := by
  dsimp only [reductionPoint, decompBaseMapKΩ]; rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun f => by
    change (PowerSeries.map (algebraMap K (AlgebraicClosure K)) f).constantCoeff =
      algebraMap K (AlgebraicClosure K) f.constantCoeff
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]))

set_option backward.isDefEq.respectTransparency false in
/-- Canonical closed immersion / reduction morphism `C ×_K Ω ⟶ C_{K[[t]]} ×_{K[[t]]} Ω[[t]]`. -/
def redToBaseCΩ {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) :
    (C.baseChange (AlgebraicClosure K)).toScheme ⟶ (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme :=
  let q₀_K := reductionPoint (powerSeriesAug K)
  let specKΩ := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  Limits.pullback.lift ((C.baseChange _).str ≫ reductionPoint (powerSeriesAug (AlgebraicClosure K)))
    (Limits.pullback.snd specKΩ C.str ≫ 𝒟_inf.redIso.inv ≫ Limits.pullback.snd q₀_K 𝒟_inf.C_A.str) (by
      have h1 : ((C.baseChange _).str ≫ reductionPoint (powerSeriesAug (AlgebraicClosure K))) ≫ decompBaseMapKΩ K =
          (Limits.pullback.snd specKΩ C.str ≫ C.str) ≫ q₀_K := by
        rw [Category.assoc, q₀_comp_decompBaseMapKΩ, ← Category.assoc]
        exact congrArg (· ≫ q₀_K) (Limits.pullback.condition (f := specKΩ) (g := C.str))
      have h2 : (𝒟_inf.redIso.inv ≫ Limits.pullback.snd q₀_K 𝒟_inf.C_A.str) ≫ 𝒟_inf.C_A.str = C.str ≫ q₀_K := by
        rw [Category.assoc, ← Limits.pullback.condition (f := q₀_K) (g := 𝒟_inf.C_A.str),
          ← Category.assoc, show Limits.pullback.fst q₀_K 𝒟_inf.C_A.str = (𝒟_inf.C_A.fibre q₀_K).str from rfl,
          ← 𝒟_inf.redIso_str, Iso.inv_hom_id_assoc]
      calc ((C.baseChange _).str ≫ reductionPoint (powerSeriesAug (AlgebraicClosure K))) ≫ decompBaseMapKΩ K
          = (Limits.pullback.snd specKΩ C.str ≫ C.str) ≫ q₀_K := h1
        _ = Limits.pullback.snd specKΩ C.str ≫ (𝒟_inf.redIso.inv ≫ Limits.pullback.snd q₀_K 𝒟_inf.C_A.str) ≫
              𝒟_inf.C_A.str := by rw [Category.assoc, ← h2]
        _ = _ := by simp only [Category.assoc])

set_option backward.isDefEq.respectTransparency false in
@[reassoc] lemma redToBaseCΩ_str {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) :
    redToBaseCΩ π 𝒟_inf ≫ (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str =
      (C.baseChange (AlgebraicClosure K)).str ≫ reductionPoint (powerSeriesAug (AlgebraicClosure K)) := by
  dsimp only [redToBaseCΩ]; exact Limits.pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc] lemma redToBaseCΩ_cov {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) :
    redToBaseCΩ π 𝒟_inf ≫ covToBaseDΩ π 𝒟_inf = (CurveCover.baseChange (AlgebraicClosure K) π).toHom := by
  let Ω := AlgebraicClosure K; let q₀_K := reductionPoint (powerSeriesAug K)
  let specKΩ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  apply Limits.pullback.hom_ext
  · have hcov : covToBaseDΩ π 𝒟_inf ≫ (D.baseChange Ω).str =
        (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C (R := Ω))) := by
      dsimp only [covToBaseDΩ]; rw [Category.assoc, projConstCurveBaseChangeΩ_str, ← Category.assoc, (𝒟_inf.cover.baseChange _).over]
    rw [Category.assoc, show Limits.pullback.fst specKΩ D.str = (D.baseChange Ω).str from rfl, hcov,
      ← Category.assoc, redToBaseCΩ_str, Category.assoc,
      show (PowerSeries.C (R := Ω)) = algebraMap Ω (PowerSeries Ω) from rfl,
      reductionPoint_comp_algebraMap, Category.comp_id]
    exact (CurveCover.baseChange Ω π).over.symm
  · have hproj : projConstCurveBaseChangeΩ D ≫ Limits.pullback.snd specKΩ D.str =
        Limits.pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫ Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str := by
      dsimp only [projConstCurveBaseChangeΩ]; exact Limits.pullback.lift_snd _ _ _
    have hcov_snd : covToBaseDΩ π 𝒟_inf ≫ Limits.pullback.snd specKΩ D.str =
        Limits.pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom ≫ Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str := by
      dsimp only [covToBaseDΩ, RelativeCurveCover.baseChange]; rw [Category.assoc, hproj, ← Category.assoc, Limits.pullback.lift_snd, Category.assoc]
    have hred_snd : redToBaseCΩ π 𝒟_inf ≫ Limits.pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str =
        Limits.pullback.snd specKΩ C.str ≫ 𝒟_inf.redIso.inv ≫ Limits.pullback.snd q₀_K 𝒟_inf.C_A.str := by
      dsimp only [redToBaseCΩ]; exact Limits.pullback.lift_snd _ _ _
    have hfib : (Limits.pullback.snd q₀_K 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom) ≫
          Limits.pullback.snd (baseSpecMap K (PowerSeries K)) D.str = 𝒟_inf.redIso.hom ≫ π.toHom := by
      have hfib_snd : Limits.pullback.snd q₀_K 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom =
          (𝒟_inf.cover.fibre q₀_K).toHom ≫ Limits.pullback.snd q₀_K (constCurve D (PowerSeries K)).str := by
        change _ = (𝒟_inf.cover.baseChange q₀_K).toHom ≫ _; dsimp only [RelativeCurveCover.baseChange]; exact (Limits.pullback.lift_snd _ _ _).symm
      rw [hfib_snd, Category.assoc]; exact 𝒟_inf.redIso_cover
    rw [Category.assoc, hcov_snd, ← Category.assoc, hred_snd, Category.assoc, Category.assoc,
      ← Category.assoc (Limits.pullback.snd q₀_K _), hfib, Iso.inv_hom_id_assoc]
    change _ = (CurveCover.baseChange Ω π).toHom ≫ Limits.pullback.snd specKΩ D.str
    dsimp only [CurveCover.baseChange]; exact (Limits.pullback.lift_snd _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private def redToBaseFibreIso {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) :
    (C.baseChange (AlgebraicClosure K)).toScheme ≅
      Limits.pullback (reductionPoint (powerSeriesAug (AlgebraicClosure K))) (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str :=
  let q₀_K := reductionPoint (powerSeriesAug K); let q₀_Ω := reductionPoint (powerSeriesAug (AlgebraicClosure K))
  let specKΩ := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))); let C_psΩ := 𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)
  let to_fib : Limits.pullback q₀_Ω C_psΩ.str ⟶ (𝒟_inf.C_A.fibre q₀_K).toScheme :=
    Limits.pullback.lift (Limits.pullback.fst q₀_Ω C_psΩ.str ≫ specKΩ)
      (Limits.pullback.snd q₀_Ω C_psΩ.str ≫ Limits.pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str)
      (by rw [Category.assoc, ← q₀_comp_decompBaseMapKΩ, ← Category.assoc,
            Limits.pullback.condition (f := q₀_Ω) (g := C_psΩ.str), Category.assoc, Category.assoc]
          exact congrArg (Limits.pullback.snd q₀_Ω C_psΩ.str ≫ ·) (Limits.pullback.condition (f := decompBaseMapKΩ K) (g := 𝒟_inf.C_A.str)))
  { hom := Limits.pullback.lift (C.baseChange _).str (redToBaseCΩ π 𝒟_inf) (redToBaseCΩ_str π 𝒟_inf).symm
    inv := Limits.pullback.lift (Limits.pullback.fst q₀_Ω C_psΩ.str) (to_fib ≫ 𝒟_inf.redIso.hom)
      (by rw [Category.assoc, 𝒟_inf.redIso_str]; exact (Limits.pullback.lift_fst _ _ _).symm)
    hom_inv_id := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]; exact Limits.pullback.lift_fst _ _ _
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp, ← Category.assoc]
        have hcomp : Limits.pullback.lift (C.baseChange _).str (redToBaseCΩ π 𝒟_inf)
            (redToBaseCΩ_str π 𝒟_inf).symm ≫ to_fib = Limits.pullback.snd specKΩ C.str ≫ 𝒟_inf.redIso.inv := by
          apply Limits.pullback.hom_ext
          · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, Limits.pullback.lift_fst,
              Category.assoc, show Limits.pullback.fst q₀_K 𝒟_inf.C_A.str = (𝒟_inf.C_A.fibre q₀_K).str from rfl,
              ← 𝒟_inf.redIso_str, Iso.inv_hom_id_assoc]
            exact Limits.pullback.condition (f := specKΩ) (g := C.str)
          · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd]
            dsimp only [redToBaseCΩ]; exact Limits.pullback.lift_snd _ _ _
        rw [hcomp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    inv_hom_id := by
      apply Limits.pullback.hom_ext
      · dsimp only [q₀_Ω, C_psΩ]
        have h_hom_fst : Limits.pullback.lift (C.baseChange _).str (redToBaseCΩ π 𝒟_inf)
            (redToBaseCΩ_str π 𝒟_inf).symm ≫
            Limits.pullback.fst (reductionPoint (powerSeriesAug (AlgebraicClosure K)))
              (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str = (C.baseChange _).str :=
          Limits.pullback.lift_fst _ _ _
        rw [Category.assoc, h_hom_fst, Category.id_comp]
        exact Limits.pullback.lift_fst _ _ _
      · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]; apply Limits.pullback.hom_ext
        · have h_inv_str : Limits.pullback.lift (Limits.pullback.fst q₀_Ω C_psΩ.str) (to_fib ≫ 𝒟_inf.redIso.hom)
              (by rw [Category.assoc, 𝒟_inf.redIso_str]; exact (Limits.pullback.lift_fst _ _ _).symm) ≫
              (C.baseChange (AlgebraicClosure K)).str = Limits.pullback.fst q₀_Ω C_psΩ.str :=
            Limits.pullback.lift_fst _ _ _
          have h_red_str : redToBaseCΩ π 𝒟_inf ≫ Limits.pullback.fst (decompBaseMapKΩ K) 𝒟_inf.C_A.str =
              (C.baseChange (AlgebraicClosure K)).str ≫ q₀_Ω := redToBaseCΩ_str π 𝒟_inf
          rw [Category.assoc, h_red_str, ← Category.assoc, h_inv_str]
          exact Limits.pullback.condition (f := q₀_Ω) (g := C_psΩ.str)
        · have hred_snd : redToBaseCΩ π 𝒟_inf ≫ Limits.pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str =
              Limits.pullback.snd specKΩ C.str ≫ 𝒟_inf.redIso.inv ≫ Limits.pullback.snd q₀_K 𝒟_inf.C_A.str := by
            dsimp only [redToBaseCΩ]; exact Limits.pullback.lift_snd _ _ _
          rw [Category.assoc, hred_snd, ← Category.assoc, Limits.pullback.lift_snd,
            Category.assoc, Iso.hom_inv_id_assoc]; exact Limits.pullback.lift_snd _ _ _ }

set_option backward.isDefEq.respectTransparency false in
lemma isPullback_redToBaseCΩ {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) :
    IsPullback (redToBaseCΩ π 𝒟_inf) (C.baseChange (AlgebraicClosure K)).str
      (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str (reductionPoint (powerSeriesAug (AlgebraicClosure K))) := by
  let e := redToBaseFibreIso π 𝒟_inf
  refine (IsPullback.of_hasPullback (reductionPoint (powerSeriesAug (AlgebraicClosure K)))
    (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str).flip.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, show redToBaseCΩ π 𝒟_inf = e.hom ≫ Limits.pullback.snd _ _ from
      (Limits.pullback.lift_snd _ _ _).symm, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, show (C.baseChange (AlgebraicClosure K)).str =
      e.hom ≫ Limits.pullback.fst _ _ from (Limits.pullback.lift_fst _ _ _).symm,
      ← Category.assoc, e.inv_hom_id, Category.id_comp]

instance isAffineHom_redToBaseCΩ {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) : IsAffineHom (redToBaseCΩ π 𝒟_inf) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (isPullback_redToBaseCΩ π 𝒟_inf).flip inferInstance

end RedToBaseCΩ

section LocalEtaleCharts

private def polyShiftEquiv {B : Type u} [CommRing B] (c : B) : Polynomial B ≃ₐ[B] Polynomial B :=
  let f : Polynomial B →+* Polynomial B := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C c)
  let g : Polynomial B →+* Polynomial B := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C c)
  have hgf : g.comp f = RingHom.id _ := Polynomial.ringHom_ext
    (fun a => by rw [RingHom.comp_apply, RingHom.id_apply]; dsimp only [f, g]; rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_C])
    (by rw [RingHom.comp_apply, RingHom.id_apply]; dsimp only [f, g]; rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_add_cancel])
  have hfg : f.comp g = RingHom.id _ := Polynomial.ringHom_ext
    (fun a => by rw [RingHom.comp_apply, RingHom.id_apply]; dsimp only [f, g]; rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_C])
    (by rw [RingHom.comp_apply, RingHom.id_apply]; dsimp only [f, g]; rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, add_sub_cancel_right])
  { toFun := f, invFun := g, left_inv := RingHom.congr_fun hgf, right_inv := RingHom.congr_fun hfg,
    map_mul' := f.map_mul, map_add' := f.map_add, commutes' := fun b => by simp [f] }

@[simp] private lemma polyShiftEquiv_C {B : Type u} [CommRing B] (c b : B) :
    polyShiftEquiv c (Polynomial.C b) = Polynomial.C b := by dsimp only [polyShiftEquiv]; simp

@[simp] private lemma polyShiftEquiv_X {B : Type u} [CommRing B] (c : B) :
    polyShiftEquiv c Polynomial.X = Polynomial.X + Polynomial.C c := by dsimp only [polyShiftEquiv]; simp

private def dvrConstRingHom {Ω R : Type u} [Field Ω] [CommRing R] [IsLocalRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R))) : R →+* Ω :=
  (RingEquiv.ofBijective (algebraMap Ω (IsLocalRing.ResidueField R)) hres).symm.toRingHom.comp (IsLocalRing.residue R)

private lemma dvrConstRingHom_eq {Ω R : Type u} [Field Ω] [CommRing R] [IsLocalRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R))) (r : R) :
    dvrConstRingHom hres r = dvrConst hres r := by
  apply (RingEquiv.ofBijective (algebraMap Ω (IsLocalRing.ResidueField R)) hres).injective
  dsimp only [dvrConstRingHom, RingHom.comp_apply]
  change (RingEquiv.ofBijective _ hres) ((RingEquiv.ofBijective _ hres).symm (IsLocalRing.residue R r)) = _
  rw [RingEquiv.apply_symm_apply]
  exact (hres.2 (IsLocalRing.residue R r)).choose_spec.symm

private lemma dvrConstRingHom_algebraMap {Ω R : Type u} [Field Ω] [CommRing R] [IsLocalRing R] [Algebra Ω R]
    (hres : Function.Bijective (algebraMap Ω (IsLocalRing.ResidueField R))) (c : Ω) :
    dvrConstRingHom hres (algebraMap Ω R c) = c := by
  change (RingEquiv.ofBijective _ hres).symm (IsLocalRing.residue R (algebraMap Ω R c)) = c
  rw [← IsLocalRing.ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply Ω R]
  exact (RingEquiv.ofBijective _ hres).symm_apply_apply c

set_option backward.isDefEq.respectTransparency false in
private lemma open_ι_comp_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) (W : X.Opens) :
    (W.ι ≫ f).appTop ≫ W.topIso.hom = f.appLE ⊤ W (le_top.trans (Scheme.Hom.preimage_top f).ge) := by
  have hι : W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv := by
    erw [Scheme.ofRestrict_appLE]; change X.presheaf.map _ = X.presheaf.map _; congr 1
  rw [← cancel_mono W.topIso.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← hι, Scheme.Hom.appLE_comp_appLE]
  exact (Scheme.Hom.appLE_eq_app (W.ι ≫ f) (U := ⊤)).symm

set_option backward.isDefEq.respectTransparency false in
private lemma germ_appLE_algebraMap {Ω : Type u} [Field Ω] (C' : SmoothCurve Ω)
    {W₀ : C'.toScheme.Opens} {z₀ : C'.toScheme} (hz₀ : z₀ ∈ W₀) (c : Ω) :
    (C'.toScheme.presheaf.germ W₀ z₀ hz₀).hom ((C'.str.appLE ⊤ W₀ le_top).hom
      ((Scheme.ΓSpecIso (.of Ω)).inv.hom c)) = (smoothCurveStalkAlgebra C' z₀).algebraMap c := by
  have hcomm : C'.str.appLE ⊤ W₀ le_top ≫ C'.toScheme.presheaf.germ W₀ z₀ hz₀ =
      C'.str.appLE ⊤ ⊤ le_top ≫ C'.toScheme.presheaf.Γgerm z₀ := by
    dsimp only [Scheme.Hom.appLE, TopCat.Presheaf.Γgerm]; rw [Category.assoc, Category.assoc]
    erw [C'.toScheme.presheaf.germ_res, C'.toScheme.presheaf.germ_res]
  exact RingHom.congr_fun (congrArg (fun k : CommRingCat.of Ω ⟶ C'.toScheme.presheaf.stalk z₀ => k.hom)
    (congrArg ((Scheme.ΓSpecIso (.of Ω)).inv ≫ ·) hcomm)) c

private lemma irreducible_of_formallyEtale_dvr {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (C' : SmoothCurve Ω)
    {W₀ : C'.toScheme.Opens} (hW₀ : IsAffineOpen W₀) {z₀ : C'.toScheme} (hz₀ : z₀ ∈ W₀)
    (hz₀_ne : z₀ ≠ genericPoint C'.toScheme) (α₀ : Polynomial Ω →+* Γ(C'.toScheme, W₀)) (hα₀ : α₀.Etale)
    (hα₀_C : ∀ c : Ω, (C'.toScheme.presheaf.germ W₀ z₀ hz₀).hom (α₀ (Polynomial.C c)) =
      (smoothCurveStalkAlgebra C' z₀).algebraMap c)
    (hx0 : @dvrConst Ω (C'.toScheme.presheaf.stalk z₀) _ _ _ (smoothCurveStalkAlgebra C' z₀)
      (smoothCurve_residueFieldBijective_of_stalkAlgebra C' hz₀_ne)
      ((C'.toScheme.presheaf.germ W₀ z₀ hz₀).hom (α₀ Polynomial.X)) = 0) :
    Irreducible ((C'.toScheme.presheaf.germ W₀ z₀ hz₀).hom (α₀ Polynomial.X)) := by
  let _ : Algebra Ω (C'.toScheme.presheaf.stalk z₀) := smoothCurveStalkAlgebra C' z₀
  let R_z := C'.toScheme.presheaf.stalk z₀; let res_z := (C'.toScheme.presheaf.germ W₀ z₀ hz₀).hom
  let bar_x : R_z := res_z (α₀ Polynomial.X)
  let _ : IsDiscreteValuationRing R_z := isDiscreteValuationRing_stalk_of_ne_genericPoint C' hz₀_ne
  have hresC := smoothCurve_residueFieldBijective_of_stalkAlgebra C' hz₀_ne
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible R_z
  let r₁ := dvrRem hresC hϖ₀ bar_x
  have hbx1 : bar_x = ϖ₀ * r₁ := by have h := dvrRem_spec hresC hϖ₀ bar_x; rw [hx0, map_zero, zero_add] at h; exact h
  let a := dvrConst hresC r₁; let r₂ := dvrRem hresC hϖ₀ r₁
  have hbx2 : bar_x = ϖ₀ * (algebraMap Ω R_z a + ϖ₀ * r₂) := by rw [hbx1, ← dvrRem_spec hresC hϖ₀ r₁]
  by_cases ha0 : a = 0
  · exfalso
    have hbx_sq : bar_x = ϖ₀ ^ 2 * r₂ := by rw [hbx2, ha0, map_zero, zero_add, ← mul_assoc, sq]
    let _ : Algebra (Polynomial Ω) Γ(C'.toScheme, W₀) := α₀.toAlgebra
    let _ : Algebra Γ(C'.toScheme, W₀) R_z := C'.toScheme.presheaf.algebra_section_stalk ⟨z₀, hz₀⟩
    let _ : Algebra (Polynomial Ω) R_z := (res_z.comp α₀).toAlgebra
    have _ : IsScalarTower (Polynomial Ω) Γ(C'.toScheme, W₀) R_z := IsScalarTower.of_algebraMap_eq' rfl
    have _ : Algebra.Etale (Polynomial Ω) Γ(C'.toScheme, W₀) :=
      (RingHom.etale_algebraMap (R := Polynomial Ω) (S := Γ(C'.toScheme, W₀))).mp hα₀
    have _ := hW₀.isLocalization_stalk ⟨z₀, hz₀⟩
    have _ : Algebra.FormallyEtale Γ(C'.toScheme, W₀) R_z :=
      Algebra.FormallyEtale.of_isLocalization ((hW₀.primeIdealOf ⟨z₀, hz₀⟩).asIdeal.primeCompl)
    have _ : Algebra.FormallyEtale (Polynomial Ω) R_z := Algebra.FormallyEtale.comp (Polynomial Ω) Γ(C'.toScheme, W₀) R_z
    let J : Ideal R_z := Ideal.span {ϖ₀ ^ 2}; let B := R_z ⧸ J
    let f₁ : R_z →ₐ[Polynomial Ω] B := Ideal.Quotient.mkₐ (Polynomial Ω) J
    have hcomm : ((Ideal.Quotient.mk J).comp ((algebraMap Ω R_z).comp (dvrConstRingHom hresC))).comp
        (res_z.comp α₀) = (Ideal.Quotient.mk J).comp (res_z.comp α₀) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply]; dsimp only [res_z]; rw [hα₀_C c, dvrConstRingHom_algebraMap]
      · simp only [RingHom.comp_apply]
        change Ideal.Quotient.mk J (algebraMap Ω R_z (dvrConstRingHom hresC bar_x)) = Ideal.Quotient.mk J bar_x
        rw [dvrConstRingHom_eq, hx0, map_zero, map_zero, hbx_sq,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ J (Ideal.subset_span (Set.mem_singleton _)))]
    let f₂ : R_z →ₐ[Polynomial Ω] B :=
      { (Ideal.Quotient.mk J).comp ((algebraMap Ω R_z).comp (dvrConstRingHom hresC)) with commutes' := RingHom.congr_fun hcomm }
    let I : Ideal B := Ideal.span {Ideal.Quotient.mk J ϖ₀}
    have hI2 : I ^ 2 = ⊥ := by
      rw [eq_bot_iff, Ideal.span_singleton_pow, ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), Ideal.span_singleton_zero]
    have hmod : (Ideal.Quotient.mkₐ (Polynomial Ω) I).comp f₁ = (Ideal.Quotient.mkₐ (Polynomial Ω) I).comp f₂ := AlgHom.ext fun r => by
      change Ideal.Quotient.mk I (Ideal.Quotient.mk J r) = Ideal.Quotient.mk I (Ideal.Quotient.mk J _)
      rw [Ideal.Quotient.eq, ← map_sub]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (dvrConst_sub_mem hresC hϖ₀ r)
      rw [RingHom.comp_apply, dvrConstRingHom_eq, hq, map_mul]
      exact Ideal.mul_mem_right _ I (Ideal.subset_span (Set.mem_singleton _))
    have hϖ0 : Ideal.Quotient.mk J (algebraMap Ω R_z (dvrConstRingHom hresC ϖ₀)) = 0 := by
      have hm : ϖ₀ ∈ IsLocalRing.maximalIdeal R_z := hϖ₀.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _)
      change Ideal.Quotient.mk J (algebraMap Ω R_z ((RingEquiv.ofBijective _ hresC).symm (IsLocalRing.residue R_z ϖ₀))) = 0
      rw [(IsLocalRing.residue_eq_zero_iff ϖ₀).mpr hm, map_zero, map_zero, map_zero]
    have hϖ_eq := AlgHom.congr_fun (Algebra.FormallyUnramified.comp_injective I hI2 hmod) ϖ₀
    dsimp only [B] at hϖ_eq
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
      change Ideal.Quotient.mk J ϖ₀ = 0; rw [← Ideal.Quotient.mkₐ_eq_mk (Polynomial Ω) J]
      simpa [f₁, f₂, hϖ0] using hϖ_eq))
    rcases mul_eq_zero.mp (show ϖ₀ * (1 - ϖ₀ * q) = 0 by rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← hq, sub_self]) with h0 | h1
    · exact hϖ₀.ne_zero h0
    · exact hϖ₀.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q, (sub_eq_zero.mp h1).symm⟩)
  · have hvarpi_res : IsLocalRing.residue R_z ϖ₀ = 0 :=
      (IsLocalRing.residue_eq_zero_iff ϖ₀).mpr (hϖ₀.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton _))
    have hu : IsUnit (algebraMap Ω R_z a + ϖ₀ * r₂) := IsLocalRing.notMem_maximalIdeal.mp fun hm => by
      have hz := (IsLocalRing.residue_eq_zero_iff _).mpr hm
      rw [map_add, map_mul, hvarpi_res, zero_mul, add_zero, ← IsLocalRing.ResidueField.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply Ω R_z] at hz
      exact ha0 (RingHom.injective (algebraMap Ω (IsLocalRing.ResidueField R_z)) (hz.trans (map_zero _).symm))
    change Irreducible bar_x; rw [hbx2]; exact (irreducible_mul_isUnit hu).mpr hϖ₀

set_option backward.isDefEq.respectTransparency false in
private def chartPolyHom {B : Type u} [CommRing B] {X : Scheme.{u}} (strX : X ⟶ Spec (.of B))
    {W : X.Opens} (hW : IsAffineOpen W) (π_W : W.toScheme ⟶ AffineSpace (ULift.{u} (Fin 1)) (Spec (.of B)))
    (hπ_W : Etale π_W) (hπ_W_over : π_W ≫ (AffineSpace (ULift.{u} (Fin 1)) (Spec (.of B)) ↘ Spec (.of B)) = W.ι ≫ strX) :
    { α : Polynomial B →+* Γ(X, W) // α.Etale ∧
      (∀ b : B, α (Polynomial.C b) = (strX.appLE ⊤ W (le_top.trans (Scheme.Hom.preimage_top strX).ge)).hom
        ((Scheme.ΓSpecIso (.of B)).inv.hom b)) ∧
      ∀ p : Polynomial B, α p = W.topIso.hom.hom
        ((π_W ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of B)).hom).appTop.hom
          ((Scheme.ΓSpecIso _).inv.hom
            ((let _ : Unique (ULift.{u} (Fin 1)) := ⟨⟨⟨0⟩⟩, fun ⟨i⟩ => congrArg ULift.up (Fin.eq_zero i)⟩
              (MvPolynomial.uniqueAlgEquiv B (ULift.{u} (Fin 1))).symm.toRingEquiv) p))) } := by
  let _ : Unique (ULift.{u} (Fin 1)) := ⟨⟨⟨0⟩⟩, fun ⟨i⟩ => congrArg ULift.up (Fin.eq_zero i)⟩
  let eA := AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of B)
  let eM := (MvPolynomial.uniqueAlgEquiv B (ULift.{u} (Fin 1))).symm.toRingEquiv
  let φ_hom := π_W ≫ eA.hom; have _ : IsAffine W.toScheme := hW; have _ : Etale π_W := hπ_W
  have _ : Etale φ_hom := Etale.etale_comp _ eA.hom
  let ψ : CommRingCat.of (Polynomial B) ⟶ .of Γ(X, W) :=
    CommRingCat.ofHom eM.toRingHom ≫ (Scheme.ΓSpecIso _).inv ≫ φ_hom.appTop ≫ W.topIso.hom
  refine ⟨ψ.hom, RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective eM.bijective)
    (RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso
        ((Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin 1)) B))).inv)))
      (RingHom.Etale.stableUnderComposition _ _ (by
        have ha := φ_hom.etale_appLE (isAffineOpen_top _)
          (by rw [Scheme.Hom.preimage_top]; exact isAffineOpen_top _) le_rfl
        rwa [Scheme.Hom.appLE_eq_app] at ha)
        (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso W.topIso.hom)))), fun b => ?_, fun _ => rfl⟩
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (MvPolynomial.C (σ := ULift.{u} (Fin 1)) (R := ↑(CommRingCat.of B))))
  have hφC : φ_hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := ULift.{u} (Fin 1)) (R := ↑(CommRingCat.of B)))) =
      W.ι ≫ strX := by
    rw [Category.assoc, show eA.hom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = _ from by
      rw [← AffineSpace.SpecIso_inv_over, Iso.hom_inv_id_assoc], hπ_W_over]
  have hstep := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hnat) b
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply] at hstep
  change W.topIso.hom.hom (φ_hom.appTop.hom ((Scheme.ΓSpecIso _).inv.hom (eM (Polynomial.C b)))) = _
  rw [show eM (Polynomial.C b) = (CommRingCat.ofHom (MvPolynomial.C (σ := ULift.{u} (Fin 1))
      (R := ↑(CommRingCat.of B)))).hom b by simp [eM], hstep,
    ← RingHom.comp_apply φ_hom.appTop.hom, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, hφC,
    ← RingHom.comp_apply W.topIso.hom.hom, ← CommRingCat.hom_comp, open_ι_comp_appTop]

set_option backward.isDefEq.respectTransparency false in
private structure EtalePolyChartData {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) (z : ramSupport π) where
  W : (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme.Opens
  hW : IsAffineOpen W
  hx₀W : (redToBaseCΩ π 𝒟_inf).base z.1 ∈ W
  hWV : W ≤ covToBaseDΩ π 𝒟_inf ⁻¹ᵁ (ramBranchChart π z).V
  hW₀ : IsAffineOpen ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ W)
  α : Polynomial (PowerSeries (AlgebraicClosure K)) →+* Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, W)
  hα : α.Etale
  α₀ : Polynomial (AlgebraicClosure K) →+* Γ((C.baseChange (AlgebraicClosure K)).toScheme, (redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ W)
  hα₀ : α₀.Etale
  hα_str : ∀ f : PowerSeries (AlgebraicClosure K), α (Polynomial.C f) =
    ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso _).inv.hom f)
  hα₀_str : ∀ c : AlgebraicClosure K, α₀ (Polynomial.C c) =
    ((C.baseChange (AlgebraicClosure K)).str.appLE ⊤ ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ W) le_top).hom ((Scheme.ΓSpecIso _).inv.hom c)
  hα_comp : ((redToBaseCΩ π 𝒟_inf).appLE W ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ W) le_rfl).hom.comp α =
    α₀.comp (Polynomial.mapRingHom (powerSeriesAug (AlgebraicClosure K)).toRingHom)
  ev₀ : Γ((C.baseChange (AlgebraicClosure K)).toScheme, (redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ W) →+* AlgebraicClosure K
  hev₀_C : ∀ c, ev₀ (α₀ (Polynomial.C c)) = c
  hev₀_X : ev₀ (α₀ Polynomial.X) = 0
  hev₀_stalk : ∀ s,
    let _ := smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1
    ev₀ s = dvrConst (smoothCurve_residueFieldBijective_of_stalkAlgebra
      (C.baseChange (AlgebraicClosure K)) (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2))
      (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hx₀W).hom s)
  hbar_x : Irreducible (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hx₀W).hom (α₀ Polynomial.X))

set_option backward.isDefEq.respectTransparency false in
private lemma nonempty_etale_poly_chart {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) (z : ramSupport π) :
    Nonempty (EtalePolyChartData π 𝒟_inf z) := by
  let Ω := AlgebraicClosure K; let C_Ω := C.baseChange Ω; let C_psΩ := 𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)
  let S_Ω : Scheme.{u} := Spec (.of (PowerSeries Ω)); let S₀ : Scheme.{u} := Spec (.of Ω)
  let q₀_Ω := reductionPoint (powerSeriesAug Ω); let x₀ := (redToBaseCΩ π 𝒟_inf).base z.1
  let _ : Smooth C_psΩ.str := C_psΩ.smoothRelDim.smooth
  have _ : SmoothOfRelativeDimension 1 C_psΩ.str := C_psΩ.smoothRelDim
  obtain ⟨d, U, hU, hx₀U, _, π_U, hπ_U, hπ_U_over⟩ := exists_affine_open_etale_affineSpace C_psΩ.str x₀
    ⊤ (isAffineOpen_top _) (Set.mem_univ _) (InfinitesimalLifting.smoothAt_of_smooth C_psΩ.str x₀)
  have hd : 1 = d := by
    have hrel1 : SmoothOfRelativeDimension (0 + 1) (U.ι ≫ C_psΩ.str) := inferInstance
    have hcomp : U.ι ≫ C_psΩ.str = (π_U ≫ (AffineSpace (ULift.{u} (Fin d)) (⊤ : S_Ω.Opens).toScheme ↘
        (⊤ : S_Ω.Opens).toScheme)) ≫ (⊤ : S_Ω.Opens).ι := by
      rw [hπ_U_over, Scheme.Hom.resLE_comp_ι]
    have hreld : SmoothOfRelativeDimension ((0 + d) + 0)
        ((π_U ≫ (AffineSpace (ULift.{u} (Fin d)) (⊤ : S_Ω.Opens).toScheme ↘ (⊤ : S_Ω.Opens).toScheme)) ≫
          (⊤ : S_Ω.Opens).ι) := by
      have _ : Etale π_U := hπ_U
      have _ : SmoothOfRelativeDimension (0 + d) (π_U ≫
          (AffineSpace (ULift.{u} (Fin d)) (⊤ : S_Ω.Opens).toScheme ↘ (⊤ : S_Ω.Opens).toScheme)) := inferInstance
      exact inferInstance
    rw [← hcomp] at hreld
    have h1d := SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension (n := 0 + 1) (m := (0 + d) + 0)
      (U.ι ≫ C_psΩ.str) ⟨x₀, hx₀U⟩
    omega
  subst hd
  have hx₀V : x₀ ∈ covToBaseDΩ π 𝒟_inf ⁻¹ᵁ (ramBranchChart π z).V := by
    change (covToBaseDΩ π 𝒟_inf).base ((redToBaseCΩ π 𝒟_inf).base z.1) ∈ (ramBranchChart π z).V
    rw [← Scheme.Hom.comp_apply, redToBaseCΩ_cov]; exact (ramBranchChart π z).hbV
  obtain ⟨W, hW, hx₀W, hW_sub⟩ := exists_isAffineOpen_mem_and_subset
    (U := U ⊓ covToBaseDΩ π 𝒟_inf ⁻¹ᵁ (ramBranchChart π z).V) ⟨hx₀U, hx₀V⟩
  have hWU : W ≤ U := le_trans hW_sub inf_le_left; have hWV := le_trans hW_sub inf_le_right
  let π_W : W.toScheme ⟶ AffineSpace (ULift.{u} (Fin 1)) S_Ω :=
    C_psΩ.toScheme.homOfLE hWU ≫ π_U ≫ AffineSpace.map (ULift.{u} (Fin 1)) (⊤ : S_Ω.Opens).ι
  have _ : Etale π_U := hπ_U
  have _ : Etale (AffineSpace.map (ULift.{u} (Fin 1)) (⊤ : S_Ω.Opens).ι) := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Etale) (AffineSpace.isPullback_map (n := ULift.{u} (Fin 1)) (⊤ : S_Ω.Opens).ι).flip inferInstance
  have hπ_W : Etale π_W := inferInstance
  have hπ_W_over : π_W ≫ (AffineSpace (ULift.{u} (Fin 1)) S_Ω ↘ S_Ω) = W.ι ≫ C_psΩ.str := by
    dsimp only [π_W]; rw [Category.assoc, Category.assoc, AffineSpace.map_over, ← Category.assoc π_U, hπ_U_over,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
  let W₀ := (redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ W; have hW₀ : IsAffineOpen W₀ := hW.preimage _
  let res_W := (redToBaseCΩ π 𝒟_inf).resLE W W₀ le_rfl
  have htop_hom : ∀ (S : Scheme.{u}), (⊤ : S.Opens).ι = S.topIso.hom := fun S => by
    rw [← Category.comp_id S.topIso.hom, ← Scheme.toIso_inv_ι S, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have h_outer : IsPullback res_W (W₀.ι ≫ C_Ω.str) (π_W ≫ (AffineSpace (ULift.{u} (Fin 1)) S_Ω ↘ S_Ω)) q₀_Ω := by
    rw [hπ_W_over]
    refine (Scheme.Hom.isPullback_resLE (isPullback_redToBaseCΩ π 𝒟_inf)
      (le_top.trans (Scheme.Hom.preimage_top q₀_Ω).ge) (le_top.trans (Scheme.Hom.preimage_top C_psΩ.str).ge)
      (by rw [Scheme.Hom.preimage_top, inf_top_eq])).of_iso (Iso.refl _) (Iso.refl _) S₀.topIso S_Ω.topIso
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by rw [← htop_hom S₀, Scheme.Hom.resLE_comp_ι, Iso.refl_hom, Category.id_comp])
      (by rw [← htop_hom S_Ω, Scheme.Hom.resLE_comp_ι, Iso.refl_hom, Category.id_comp])
      (by rw [← htop_hom S₀, ← htop_hom S_Ω, Scheme.Hom.resLE_comp_ι])
  let t := AffineSpace.isPullback_map (n := ULift.{u} (Fin 1)) q₀_Ω
  let π_W₀ := t.lift (res_W ≫ π_W) (W₀.ι ≫ C_Ω.str) (by rw [Category.assoc, h_outer.w])
  have hπ_W₀ : Etale π_W₀ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) (h_outer.of_bot' t) hπ_W
  obtain ⟨α_raw, hα_raw, hα_raw_str, hα_raw_eq⟩ := chartPolyHom C_psΩ.str hW π_W hπ_W hπ_W_over
  obtain ⟨α₀_raw, hα₀_raw, hα₀_raw_str, hα₀_raw_eq⟩ := chartPolyHom C_Ω.str hW₀ π_W₀ hπ_W₀ (t.lift_snd _ _ _)
  have h_raw_comp : ((redToBaseCΩ π 𝒟_inf).appLE W W₀ le_rfl).hom.comp α_raw =
      α₀_raw.comp (Polynomial.mapRingHom (powerSeriesAug Ω).toRingHom) := by
    let _ : Unique (ULift.{u} (Fin 1)) := ⟨⟨⟨0⟩⟩, fun ⟨i⟩ => congrArg ULift.up (Fin.eq_zero i)⟩
    let augΩ : ↑(CommRingCat.of (PowerSeries Ω)) →+* ↑(CommRingCat.of Ω) := (powerSeriesAug Ω).toRingHom
    let eA_Ω := AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of (PowerSeries Ω))
    let eA₀ := AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of Ω)
    let eM_Ω := (MvPolynomial.uniqueAlgEquiv (PowerSeries Ω) (ULift.{u} (Fin 1))).symm.toRingEquiv
    let eM₀ := (MvPolynomial.uniqueAlgEquiv Ω (ULift.{u} (Fin 1))).symm.toRingEquiv
    have hmap : π_W₀ ≫ eA₀.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map augΩ)) = res_W ≫ π_W ≫ eA_Ω.hom := by
      have hm : AffineSpace.map (ULift.{u} (Fin 1)) q₀_Ω ≫ eA_Ω.hom = eA₀.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.map augΩ)) := by
        dsimp only [eA_Ω, eA₀, q₀_Ω, reductionPoint]; rw [AffineSpace.map_SpecMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
      rw [← hm, ← Category.assoc, t.lift_fst, Category.assoc]
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.map (σ := ULift.{u} (Fin 1)) augΩ))
    have hring : (MvPolynomial.map augΩ).comp eM_Ω.toRingHom = eM₀.toRingHom.comp (Polynomial.mapRingHom augΩ) :=
      Polynomial.ringHom_ext (fun f => by simp [eM_Ω, eM₀]) (by simp [eM_Ω, eM₀])
    have hres_top : res_W.appTop ≫ W₀.topIso.hom = W.topIso.hom ≫ (redToBaseCΩ π 𝒟_inf).appLE W W₀ le_rfl :=
      (arrowResLEAppIso (redToBaseCΩ π 𝒟_inf) W W₀ le_rfl).hom.w.symm
    refine RingHom.ext fun p => ?_
    have hgoal : (Scheme.ΓSpecIso _).inv ≫ (π_W ≫ eA_Ω.hom).appTop ≫ W.topIso.hom ≫
        (redToBaseCΩ π 𝒟_inf).appLE W W₀ le_rfl =
        CommRingCat.ofHom (MvPolynomial.map augΩ) ≫ (Scheme.ΓSpecIso _).inv ≫
          (π_W₀ ≫ eA₀.hom).appTop ≫ W₀.topIso.hom := by
      rw [← hres_top, ← Category.assoc _ res_W.appTop, ← Scheme.Hom.comp_appTop,
        ← hmap, ← Category.assoc π_W₀, Scheme.Hom.comp_appTop,
        Category.assoc ((Spec.map _).appTop), ← Category.assoc _ (Spec.map _).appTop,
        ← hnat, Category.assoc]
    have hp := congrArg (fun k : CommRingCat.of (MvPolynomial (ULift.{u} (Fin 1)) ↑(CommRingCat.of (PowerSeries Ω))) ⟶ Γ(C_Ω.toScheme, W₀) =>
        k.hom (eM_Ω p)) hgoal
    change ((redToBaseCΩ π 𝒟_inf).appLE W W₀ le_rfl).hom (α_raw p) =
      α₀_raw (Polynomial.mapRingHom augΩ p)
    rw [hα_raw_eq, hα₀_raw_eq]
    change ((redToBaseCΩ π 𝒟_inf).appLE W W₀ le_rfl).hom (W.topIso.hom.hom ((π_W ≫ eA_Ω.hom).appTop.hom ((Scheme.ΓSpecIso _).inv.hom (eM_Ω p)))) =
      W₀.topIso.hom.hom ((π_W₀ ≫ eA₀.hom).appTop.hom ((Scheme.ΓSpecIso _).inv.hom (eM₀ (Polynomial.mapRingHom augΩ p))))
    rw [show eM₀ (Polynomial.mapRingHom augΩ p) = MvPolynomial.map augΩ (eM_Ω p) from (RingHom.congr_fun hring p).symm]
    exact hp
  let _ : Algebra Ω (C_Ω.toScheme.presheaf.stalk z.1) := smoothCurveStalkAlgebra C_Ω z.1
  have hz_ne := ne_genericPoint_of_mem_ramificationSupportFinset _ z.2
  have hresC := smoothCurve_residueFieldBijective_of_stalkAlgebra C_Ω hz_ne
  let res_z := (C_Ω.toScheme.presheaf.germ W₀ z.1 hx₀W).hom; let ev₀ := (dvrConstRingHom hresC).comp res_z
  let c₀ : Ω := ev₀ (α₀_raw Polynomial.X); let σ_Ω := polyShiftEquiv (-PowerSeries.C c₀); let σ₀ := polyShiftEquiv (-c₀)
  let α := α_raw.comp σ_Ω.toRingHom; let α₀ := α₀_raw.comp σ₀.toRingHom
  have hσ : σ₀.toRingHom.comp (Polynomial.mapRingHom (powerSeriesAug Ω).toRingHom) =
      (Polynomial.mapRingHom (powerSeriesAug Ω).toRingHom).comp σ_Ω.toRingHom := by
    refine Polynomial.ringHom_ext (fun f => ?_) ?_
    · change σ₀ ((Polynomial.C f).map _) = (σ_Ω (Polynomial.C f)).map _
      rw [Polynomial.map_C, polyShiftEquiv_C, polyShiftEquiv_C, Polynomial.map_C]
    · change σ₀ (Polynomial.X.map _) = (σ_Ω Polynomial.X).map _
      rw [Polynomial.map_X, polyShiftEquiv_X, polyShiftEquiv_X, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_C, map_neg (powerSeriesAug Ω).toRingHom,
        show (powerSeriesAug Ω).toRingHom (PowerSeries.C c₀) = c₀ from PowerSeries.constantCoeff_C c₀]
  have hα_comp : ((redToBaseCΩ π 𝒟_inf).appLE W W₀ le_rfl).hom.comp α =
      α₀.comp (Polynomial.mapRingHom (powerSeriesAug Ω).toRingHom) := by
    change (((redToBaseCΩ π 𝒟_inf).appLE W W₀ le_rfl).hom.comp α_raw).comp σ_Ω.toRingHom = _
    rw [h_raw_comp, RingHom.comp_assoc, ← hσ]; rfl
  have hα_str : ∀ f, α (Polynomial.C f) = (C_psΩ.str.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso _).inv.hom f) :=
    fun f => by change α_raw (σ_Ω (Polynomial.C f)) = _; rw [polyShiftEquiv_C]; exact hα_raw_str f
  have hα₀_str : ∀ c, α₀ (Polynomial.C c) = (C_Ω.str.appLE ⊤ W₀ le_top).hom ((Scheme.ΓSpecIso _).inv.hom c) :=
    fun c => by change α₀_raw (σ₀ (Polynomial.C c)) = _; rw [polyShiftEquiv_C]; exact hα₀_raw_str c
  have hev₀_C : ∀ c, ev₀ (α₀ (Polynomial.C c)) = c := fun c => by
    rw [hα₀_str c]; change dvrConstRingHom hresC (res_z _) = c; rw [germ_appLE_algebraMap C_Ω hx₀W c, dvrConstRingHom_algebraMap]
  have hev₀_X : ev₀ (α₀ Polynomial.X) = 0 := by
    change ev₀ (α₀_raw (σ₀ Polynomial.X)) = 0
    rw [polyShiftEquiv_X, map_add, map_add, show ev₀ (α₀_raw (Polynomial.C (-c₀))) = -c₀ by
      change dvrConstRingHom hresC (res_z (α₀_raw (Polynomial.C (-c₀)))) = -c₀
      rw [hα₀_raw_str]
      change dvrConstRingHom hresC (res_z ((C_Ω.str.appLE ⊤ W₀ le_top).hom _)) = -c₀
      rw [germ_appLE_algebraMap C_Ω hx₀W, dvrConstRingHom_algebraMap]]
    exact add_neg_cancel c₀
  exact ⟨⟨W, hW, hx₀W, hWV, hW₀, α, RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective σ_Ω.bijective) hα_raw,
    α₀, RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective σ₀.bijective) hα₀_raw,
    hα_str, hα₀_str, hα_comp, ev₀, hev₀_C, hev₀_X, fun s => (dvrConstRingHom_eq hresC (res_z s)).symm,
    irreducible_of_formallyEtale_dvr C_Ω hW₀ hx₀W hz_ne α₀
      (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective σ₀.bijective) hα₀_raw)
      (fun c => by rw [hα₀_str c]; exact germ_appLE_algebraMap C_Ω hx₀W c)
      (by rw [← dvrConstRingHom_eq hresC]; exact hev₀_X)⟩⟩

end LocalEtaleCharts

section LocalFormalChartMain

private lemma exists_pow_root_powerSeries {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {w₀ : PowerSeries Ω} (hw₀ : IsUnit w₀) {e : ℕ} (he : 0 < e) : ∃ v₀ : PowerSeries Ω, IsUnit v₀ ∧ v₀ ^ e = w₀ := by
  set c := w₀.constantCoeff; have hc : c ≠ 0 := (PowerSeries.isUnit_iff_constantCoeff.mp hw₀).ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c he
  let g : PowerSeries Ω := PowerSeries.C c⁻¹ * w₀ - 1
  have hg0 : g.constantCoeff = 0 := by simp [g, c, inv_mul_cancel₀ hc]
  have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hbin_pow : ∀ (k : ℕ) (r : ℚ), (PowerSeries.binomialSeries Ω r) ^ k = PowerSeries.binomialSeries Ω ((k : ℚ) * r) := by
    intro k; induction k with
    | zero => intro r; simp
    | succ k ih => intro r; rw [pow_succ, ih r, ← PowerSeries.binomialSeries_add, Nat.cast_succ, add_mul, one_mul]
  have he_pow : (PowerSeries.binomialSeries Ω ((e : ℚ)⁻¹)) ^ e = 1 + PowerSeries.X := by
    rw [hbin_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr he.ne')]
    simpa using (PowerSeries.binomialSeries_nat (A := Ω) (R := ℚ) 1)
  let b : PowerSeries Ω := (PowerSeries.substAlgHom hg) (PowerSeries.binomialSeries Ω ((e : ℚ)⁻¹))
  have hb_pow : b ^ e = PowerSeries.C c⁻¹ * w₀ := by rw [← map_pow, he_pow, map_add, map_one, PowerSeries.substAlgHom_X hg]; simp [g]
  have hb0 : b.constantCoeff = 1 := by
    dsimp only [b]; rw [PowerSeries.coe_substAlgHom hg]
    exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg0 _).trans (by simp)
  refine ⟨PowerSeries.C a * b, PowerSeries.isUnit_iff_constantCoeff.mpr ?_, ?_⟩
  · rw [map_mul, PowerSeries.constantCoeff_C, hb0, mul_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => hc (by rw [← ha, h0, zero_pow he.ne'])
  · rw [mul_pow, ← map_pow, ha, hb_pow, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

private lemma deformationSeries_eq_of_map_aug {Ω : Type u} [Field Ω] (e : ℕ)
    (F : PowerSeries (PowerSeries Ω)) (hF : F.map (powerSeriesAug Ω).toRingHom = PowerSeries.X ^ e) :
    ∃ (lam μ : Ω) (g₂ : PowerSeries Ω) (H : PowerSeries (PowerSeries Ω)), F = deformationSeries e lam μ g₂ H := by
  let lam := (F.coeff 0).coeff 1; let mu := (F.coeff 1).coeff 1
  let g₂ : PowerSeries Ω := PowerSeries.mk fun k => (F.coeff (k + 2)).coeff 1
  let H : PowerSeries (PowerSeries Ω) := PowerSeries.mk fun m => PowerSeries.mk fun n => (F.coeff m).coeff (n + 2)
  refine ⟨lam, mu, g₂, H, ?_⟩; ext m k; unfold deformationSeries; dsimp only
  set t : PowerSeries Ω := PowerSeries.X
  set g : PowerSeries Ω := PowerSeries.C lam + PowerSeries.C mu * PowerSeries.X + PowerSeries.X ^ 2 * g₂
  have hx_pow : ((PowerSeries.X ^ e : PowerSeries (PowerSeries Ω)).coeff m).coeff k =
      if k = 0 then (F.coeff m).coeff 0 else 0 := by
    have hpow : (PowerSeries.X ^ e : PowerSeries (PowerSeries Ω)) = (PowerSeries.X ^ e : PowerSeries Ω).map PowerSeries.C := by
      rw [map_pow, PowerSeries.map_X]
    rw [hpow, PowerSeries.coeff_map, PowerSeries.coeff_C, ← hF, PowerSeries.coeff_map]
    change (if k = 0 then (F.coeff m).constantCoeff else 0) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hgm : g.coeff m = (F.coeff m).coeff 1 := by
    dsimp only [g, lam, mu, g₂]
    rw [map_add, map_add, PowerSeries.coeff_C_mul, sq, mul_assoc]
    cases m with
    | zero => rw [PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_X, PowerSeries.coeff_zero_X_mul]; simp
    | succ m => cases m with
      | zero => rw [PowerSeries.coeff_succ_C, PowerSeries.coeff_one_X, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_zero_X_mul]; simp
      | succ k' => rw [PowerSeries.coeff_succ_C, PowerSeries.coeff_X, ite_eq_right_iff.mpr (fun _ => by omega), PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]; simp
  rw [map_add, map_add, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hx_pow,
    PowerSeries.coeff_map PowerSeries.C m g, show t ^ 2 * H.coeff m = t * (t * H.coeff m) by rw [sq, mul_assoc]]
  dsimp only [t]
  cases k with
  | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]; simp
  | succ k => cases k with
    | zero => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C, hgm,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]; simp
    | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_C, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul]; simp [H]

/-- A local formal chart `(W, Φ_C, varpi, lam_val, mu_val, g₂, H)` around a ramification point `z`. -/
structure LocalFormalChart {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) (z : ramSupport π) where
  W : (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme.Opens
  hW : IsAffineOpen W
  hWV : W ≤ covToBaseDΩ π 𝒟_inf ⁻¹ᵁ (ramBranchChart π z).V
  x_sec : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, W)
  Φ_C : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, W) →+* PowerSeries (PowerSeries (AlgebraicClosure K))
  hstr : ∀ f : PowerSeries (AlgebraicClosure K),
    Φ_C (((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).str.appLE ⊤ W le_top).hom
      ((Scheme.ΓSpecIso (.of (PowerSeries (AlgebraicClosure K)))).inv.hom f)) = PowerSeries.C f
  hx_sec : (PowerSeries.coeff 1 (Φ_C x_sec)).constantCoeff ≠ 0
  hloc_D : ∀ s : Γ((D.baseChange (AlgebraicClosure K)).toScheme, (ramBranchChart π z).V),
    s ∉ ((ramBranchChart π z).hV.primeIdealOf ⟨_, (ramBranchChart π z).hbV⟩).asIdeal →
    IsUnit (Φ_C (((covToBaseDΩ π 𝒟_inf).appLE _ W hWV).hom s))
  varpi : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1
  hvarpi : Irreducible varpi
  lam_val : AlgebraicClosure K
  mu_val : AlgebraicClosure K
  g₂ : PowerSeries (AlgebraicClosure K)
  H : PowerSeries (PowerSeries (AlgebraicClosure K))
  hcov_u : Φ_C (((covToBaseDΩ π 𝒟_inf).appLE _ W hWV).hom (ramBranchChart π z).u) =
    deformationSeries (ramificationIdxAt (CurveCover.baseChange (AlgebraicClosure K) π) z.1
      (ne_genericPoint_of_mem_ramificationSupportFinset _ z.2)) lam_val mu_val g₂ H
  hphi0_varpi : ∃ (hzW : (redToBaseCΩ π 𝒟_inf).base z.1 ∈ W)
      (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)),
      (∀ c : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap c) = PowerSeries.C c) ∧
      (∀ s : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, W),
        Φ₀ (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hzW).hom
          (((redToBaseCΩ π 𝒟_inf).appLE W ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ W) le_rfl).hom s)) =
          (Φ_C s).map (powerSeriesAug (AlgebraicClosure K)).toRingHom) ∧
      (Φ₀ varpi).constantCoeff = 0 ∧ PowerSeries.coeff 1 (Φ₀ varpi) = 1

private def psSubstRingHom {R : Type u} [CommRing R] {a : PowerSeries R} (ha : PowerSeries.HasSubst a) :
    PowerSeries R →+* PowerSeries R where
  toFun f := f.subst a
  map_one' := by rw [← PowerSeries.coe_substAlgHom ha, map_one]
  map_mul' f g := PowerSeries.subst_mul ha f g
  map_zero' := by rw [← PowerSeries.coe_substAlgHom ha, map_zero]
  map_add' f g := PowerSeries.subst_add ha f g

set_option backward.isDefEq.respectTransparency false in
/-- Existence of a local formal completion chart around every ramification point `z ∈ ramSupport π`. -/
theorem exists_localFormalChart {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (𝒟_inf : DeformationOver π (powerSeriesAug K)) (z : ramSupport π) :
    Nonempty (LocalFormalChart π 𝒟_inf z) := by
  let Ω := AlgebraicClosure K; let C_Ω := C.baseChange Ω; let D_Ω := D.baseChange Ω
  let π_Ω := CurveCover.baseChange Ω π; let C_psΩ := 𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)
  obtain ⟨d⟩ := nonempty_etale_poly_chart π 𝒟_inf z
  let W := d.W; let W₀ := (redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ W
  have hz₀W₀ : z.1 ∈ W₀ := d.hx₀W
  let R_z := C_Ω.toScheme.presheaf.stalk z.1
  let res_W₀ := ((redToBaseCΩ π 𝒟_inf).appLE W W₀ le_rfl).hom
  let res_z := (C_Ω.toScheme.presheaf.germ W₀ z.1 hz₀W₀).hom
  let res_D := ((covToBaseDΩ π 𝒟_inf).appLE (ramBranchChart π z).V W d.hWV).hom
  have hz_ne := ne_genericPoint_of_mem_ramificationSupportFinset π_Ω z.2
  have hresC := smoothCurve_residueFieldBijective_of_stalkAlgebra C_Ω hz_ne
  obtain ⟨Φ₀_raw, hΦ₀_C, hΦ₀_X, hΦ₀_cc⟩ := truncLiftOneDim d.α₀ d.hα₀ d.ev₀ d.hev₀_C d.hev₀_X
  let _ : Algebra Ω R_z := smoothCurveStalkAlgebra C_Ω z.1
  let _ := C_Ω.toScheme.presheaf.algebra_section_stalk (⟨z.1, hz₀W₀⟩ : W₀)
  have hloc_C := d.hW₀.isLocalization_stalk (⟨z.1, hz₀W₀⟩ : W₀)
  have hunit₀ : ∀ s : (d.hW₀.primeIdealOf (⟨z.1, hz₀W₀⟩ : W₀)).asIdeal.primeCompl, IsUnit (Φ₀_raw s.1) := fun s =>
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hΦ₀_cc, d.hev₀_stalk s.1, ← dvrConstRingHom_eq hresC]; exact (IsLocalization.map_units R_z s).map _)
  let Φ₀_stalk_raw : R_z →+* PowerSeries Ω :=
    IsLocalization.lift (M := (d.hW₀.primeIdealOf (⟨z.1, hz₀W₀⟩ : W₀)).asIdeal.primeCompl) (g := Φ₀_raw) hunit₀
  have hΦ₀_stalk : ∀ s, Φ₀_stalk_raw (res_z s) = Φ₀_raw s := fun s => IsLocalization.lift_eq _ s
  obtain ⟨Φ_raw, hΦ_C, hΦ_X, hΦ_aug⟩ := truncLiftTwoDim d.α d.hα (d.ev₀.comp res_W₀)
    (fun f => by rw [RingHom.comp_apply, ← RingHom.comp_apply res_W₀]; dsimp only [res_W₀, W₀]
                 rw [d.hα_comp, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, d.hev₀_C]; rfl)
    (by rw [RingHom.comp_apply, ← RingHom.comp_apply res_W₀]; dsimp only [res_W₀, W₀]
        rw [d.hα_comp, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, d.hev₀_X])
  have hΦ_aug_W : ∀ s, Φ₀_raw (res_W₀ s) = (Φ_raw s).map (powerSeriesAug Ω).toRingHom :=
    hΦ_aug (Φ₀_raw.comp res_W₀)
      (fun f => by rw [RingHom.comp_apply, ← RingHom.comp_apply res_W₀]; dsimp only [res_W₀, W₀]
                   rw [d.hα_comp, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, hΦ₀_C]; rfl)
      (by rw [RingHom.comp_apply, ← RingHom.comp_apply res_W₀]; dsimp only [res_W₀, W₀]
          rw [d.hα_comp, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, hΦ₀_X])
      (fun s => hΦ₀_cc (res_W₀ s))
  have hWV₀ : W₀ ≤ π_Ω.toHom ⁻¹ᵁ (ramBranchChart π z).V := fun w hw => by
    have hbase : π_Ω.toHom w = (covToBaseDΩ π 𝒟_inf) ((redToBaseCΩ π 𝒟_inf) w) := by
      rw [← Scheme.Hom.comp_apply, redToBaseCΩ_cov]
    change π_Ω.toHom w ∈ (ramBranchChart π z).V
    rw [hbase]; exact d.hWV hw
  have hres_D_stalk : ∀ s, res_z (res_W₀ (res_D s)) =
      (π_Ω.toHom.stalkMap z.1).hom ((D_Ω.toScheme.presheaf.germ _ _ (ramBranchChart π z).hbV).hom s) := fun s => by
    have hcomp_app : res_W₀ (res_D s) = (π_Ω.toHom.appLE (ramBranchChart π z).V W₀ hWV₀).hom s := by
      have happ := Scheme.Hom.appLE_comp_appLE (redToBaseCΩ π 𝒟_inf) (covToBaseDΩ π 𝒟_inf) (ramBranchChart π z).V W W₀ d.hWV le_rfl
      have hcongr : ∀ {f g : C_Ω.toScheme ⟶ D_Ω.toScheme} (h : f = g) {hf : W₀ ≤ f ⁻¹ᵁ _} {hg : W₀ ≤ g ⁻¹ᵁ _},
          (f.appLE _ W₀ hf).hom s = (g.appLE _ W₀ hg).hom s := fun h _ _ => by subst h; rfl
      exact (RingHom.congr_fun (congrArg (fun k : Γ(D_Ω.toScheme, (ramBranchChart π z).V) ⟶ Γ(C_Ω.toScheme, W₀) =>
        k.hom) happ) s).trans (hcongr (redToBaseCΩ_cov π 𝒟_inf))
    rw [hcomp_app]; dsimp only [res_z, Scheme.Hom.appLE]
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Category.assoc, C_Ω.toScheme.presheaf.germ_res,
      ← RingHom.comp_apply, ← CommRingCat.hom_comp,
      ← Scheme.Hom.germ_stalkMap π_Ω.toHom (ramBranchChart π z).V z.1 (ramBranchChart π z).hbV]
  let e := ramificationIdxAt π_Ω z.1 hz_ne
  have he_pos : 0 < e := by have := ramificationIdxAt_ge_two_of_mem π_Ω z; omega
  let bar_x : R_z := res_z (d.α₀ Polynomial.X)
  obtain ⟨w_C, hw_C⟩ := associated_pow_ramificationIdxAt (π := π_Ω) hz_ne (ramBranchChart π z).hu_irred d.hbar_x
  have hu_eq : (π_Ω.toHom.stalkMap z.1).hom (ramChartGerm π z) = ((w_C⁻¹ : R_zˣ) : R_z) * bar_x ^ e := by
    rw [← hw_C, mul_left_comm, Units.inv_mul, mul_one]; rfl
  let w₀ := Φ₀_stalk_raw ((w_C⁻¹ : R_zˣ) : R_z)
  obtain ⟨v₀, hv₀, hv₀_pow⟩ := exists_pow_root_powerSeries ((Units.isUnit (w_C⁻¹)).map Φ₀_stalk_raw) he_pos
  let P : PowerSeries Ω := v₀ * PowerSeries.X
  have hp1_eq : P.coeff 1 = v₀.constantCoeff := by
    rw [show P = PowerSeries.X * v₀ by rw [mul_comm], PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hp1 : IsUnit (P.coeff 1) := by rw [hp1_eq]; exact PowerSeries.isUnit_iff_constantCoeff.mp hv₀
  let Q := P.substInvOfIsUnit hp1
  have hQ0 : Q.constantCoeff = 0 := P.constantCoeff_substInvOfIsUnit hp1
  have hQ : PowerSeries.HasSubst Q := PowerSeries.HasSubst.substInvOfIsUnit P hp1
  have hQ_coeff1 : Q.coeff 1 = ((hp1.unit⁻¹ : Ωˣ) : Ω) := P.coeff_one_substInvOfIsUnit hp1
  have hprod1 : v₀.constantCoeff * Q.coeff 1 = 1 := by
    rw [← hp1_eq, ← hp1.unit_spec, hQ_coeff1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let Q_lift : PowerSeries (PowerSeries Ω) := Q.map PowerSeries.C
  have hQ_lift : PowerSeries.HasSubst Q_lift := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ0, map_zero])
  let Φ_C := (psSubstRingHom hQ_lift).comp Φ_raw
  let Φ₀ := (psSubstRingHom hQ).comp Φ₀_stalk_raw
  have hQ_map : Q_lift.map (powerSeriesAug Ω).toRingHom = Q := by
    ext k; dsimp only [Q_lift]; rw [PowerSeries.coeff_map, PowerSeries.coeff_map PowerSeries.C k]; exact PowerSeries.constantCoeff_C _
  have hcompat : ∀ s, Φ₀ (res_z (res_W₀ s)) = (Φ_C s).map (powerSeriesAug Ω).toRingHom := fun s => by
    change (Φ₀_stalk_raw (res_z (res_W₀ s))).subst Q = ((Φ_raw s).subst Q_lift).map (powerSeriesAug Ω).toRingHom
    rw [PowerSeries.map_subst hQ_lift]
    change (Φ₀_stalk_raw (res_z (res_W₀ s))).subst Q =
      ((Φ_raw s).map (powerSeriesAug Ω).toRingHom).subst (Q_lift.map (powerSeriesAug Ω).toRingHom)
    rw [hQ_map, hΦ₀_stalk, hΦ_aug_W]
  have hF_cov : (Φ_C (res_D (ramBranchChart π z).u)).map (powerSeriesAug Ω).toRingHom = PowerSeries.X ^ e := by
    rw [← hcompat (res_D (ramBranchChart π z).u), hres_D_stalk (ramBranchChart π z).u]
    change Φ₀ ((π_Ω.toHom.stalkMap z.1).hom (ramChartGerm π z)) = _
    rw [hu_eq, map_mul, map_pow]
    change psSubstRingHom hQ w₀ * (psSubstRingHom hQ (Φ₀_stalk_raw bar_x)) ^ e = _
    dsimp only [w₀]
    rw [hΦ₀_stalk, hΦ₀_X, ← hv₀_pow, map_pow, ← mul_pow, ← map_mul]
    exact congrArg (· ^ e) (P.subst_substInvOfIsUnit_right
      (show P.constantCoeff = 0 by dsimp only [P]; rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]) hp1)
  obtain ⟨lam_val, mu_val, g₂, H, hcov_u⟩ := deformationSeries_eq_of_map_aug e (Φ_C (res_D (ramBranchChart π z).u)) hF_cov
  let varpi := bar_x * (smoothCurveStalkAlgebra C_Ω z.1).algebraMap v₀.constantCoeff
  have hvarpi : Irreducible varpi := (irreducible_mul_isUnit
    ((Ne.isUnit (PowerSeries.isUnit_iff_constantCoeff.mp hv₀).ne_zero).map (smoothCurveStalkAlgebra C_Ω z.1).algebraMap)).mpr d.hbar_x
  have hΦ₀_c : ∀ c : Ω, Φ₀ ((smoothCurveStalkAlgebra C_Ω z.1).algebraMap c) = PowerSeries.C c := fun c => by
    change (Φ₀_stalk_raw _).subst Q = PowerSeries.C c
    rw [← germ_appLE_algebraMap C_Ω hz₀W₀ c, ← d.hα₀_str c, hΦ₀_stalk, hΦ₀_C c, PowerSeries.subst_C]
    exact PowerSeries.C_apply.symm
  have hΦ₀_bx : Φ₀ bar_x = Q := by
    change (Φ₀_stalk_raw bar_x).subst Q = Q
    rw [hΦ₀_stalk, hΦ₀_X]; exact PowerSeries.subst_X hQ
  refine ⟨⟨W, d.hW, d.hWV, d.α Polynomial.X, Φ_C, ?_, ?_, ?_, varpi, hvarpi, lam_val, mu_val, g₂, H, hcov_u,
    ⟨d.hx₀W, Φ₀, hΦ₀_c, hcompat, ?_, ?_⟩⟩⟩
  · intro f; change (Φ_raw _).subst Q_lift = PowerSeries.C f
    rw [← d.hα_str f, hΦ_C f, PowerSeries.subst_C]; exact PowerSeries.C_apply.symm
  · change (PowerSeries.coeff 1 ((Φ_raw (d.α Polynomial.X)).subst Q_lift)).constantCoeff ≠ 0
    rw [hΦ_X, PowerSeries.subst_X hQ_lift]; dsimp only [Q_lift]
    rw [PowerSeries.coeff_map PowerSeries.C 1 Q, PowerSeries.constantCoeff_C, hQ_coeff1]
    exact Units.ne_zero hp1.unit⁻¹
  · intro s hs
    let _ := D_Ω.toScheme.presheaf.algebra_section_stalk ⟨_, (ramBranchChart π z).hbV⟩
    have _ := (ramBranchChart π z).hV.isLocalization_stalk ⟨_, (ramBranchChart π z).hbV⟩
    have h2 : IsUnit (d.ev₀ (res_W₀ (res_D s))) := by
      rw [d.hev₀_stalk, ← dvrConstRingHom_eq hresC, hres_D_stalk s]
      exact ((IsLocalization.map_units (D_Ω.toScheme.presheaf.stalk _)
        (⟨s, hs⟩ : ((ramBranchChart π z).hV.primeIdealOf ⟨_, (ramBranchChart π z).hbV⟩).asIdeal.primeCompl)).map
        (π_Ω.toHom.stalkMap z.1).hom).map (dvrConstRingHom hresC)
    have h3 : ((Φ_raw (res_D s)).constantCoeff).constantCoeff = d.ev₀ (res_W₀ (res_D s)) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply (Φ_raw (res_D s))]
      change (powerSeriesAug Ω).toRingHom (PowerSeries.coeff 0 (Φ_raw (res_D s))) = _
      rw [← PowerSeries.coeff_map (powerSeriesAug Ω).toRingHom 0 (Φ_raw (res_D s)),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hΦ_aug_W, hΦ₀_cc]
    exact (PowerSeries.isUnit_iff_constantCoeff.mpr (PowerSeries.isUnit_iff_constantCoeff.mpr (h3 ▸ h2))).map
      (psSubstRingHom hQ_lift)
  · change (Φ₀ (bar_x * (smoothCurveStalkAlgebra C_Ω z.1).algebraMap v₀.constantCoeff)).constantCoeff = 0
    rw [map_mul, hΦ₀_c, hΦ₀_bx, map_mul, hQ0, zero_mul]
  · change PowerSeries.coeff 1 (Φ₀ (bar_x * (smoothCurveStalkAlgebra C_Ω z.1).algebraMap v₀.constantCoeff)) = 1
    rw [map_mul, hΦ₀_c, hΦ₀_bx, mul_comm, PowerSeries.coeff_C_mul, hprod1]

end LocalFormalChartMain

end SimplyBranched.Deformation
