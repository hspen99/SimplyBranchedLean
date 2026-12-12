/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticModelDef

/-!
# Infinity Chart and Overlap Transition on `ℙ¹_K`

Constructs the standard affine chart isomorphism `eInf : U_∞ ≅ Spec K[u]` around
`∞ = [0 : 1] ∈ ℙ¹_K`, proves that `U₀ ⊓ U_∞` is simultaneously the basic open of the `𝔸¹`-coordinate
`X` and of the `U_∞`-coordinate `u` with `X · u = 1` on `U₀ ⊓ U_∞`, and factors
`infinityGeomPoint K` through `U_∞` as the closed point `u = 0`:

* `proj_overlap_reciprocal`: integral-model `Proj` coordinate transition `σ₁₀ · σ₀₁ = 1`.
* `standardChart_coord_pullback`: uniform `i j : Fin 2` chart-over-`Spec K` and pullback of
  `Proj.awayToSection` along `toIntegralAtUniverse 1 (Spec K)`.
* `infinityGeomPoint_factorization`: factorization of `(infinityGeomPoint K).toHom` through `U_∞`
  at `u = 0`.
* `infChart_overlap_transition`: main chart-transition lemma used by `HyperellipticInfinity`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-! ## Section 1: Integral-Model `Proj` Overlap Reciprocal -/

lemma proj_overlap_reciprocal :
    let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) :=
      MvPolynomial.gradedAlgebra
    let 𝒜 := Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1
    let X0 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (0 : Fin 2)
    let X1 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (1 : Fin 2)
    let hX0 : X0 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 0
    let hX1 : X1 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 1
    let D0 := Proj.basicOpen 𝒜 X0
    let D1 := Proj.basicOpen 𝒜 X1
    let σ₁₀ := Proj.awayToSection 𝒜 X0
      (HomogeneousLocalization.Away.isLocalizationElem hX0 hX1)
    let σ₀₁ := Proj.awayToSection 𝒜 X1
      (HomogeneousLocalization.Away.isLocalizationElem hX1 hX0)
    D0 ⊓ D1 = (AlgebraicGeometry.Proj 𝒜).basicOpen σ₁₀ ∧
      D0 ⊓ D1 = (AlgebraicGeometry.Proj 𝒜).basicOpen σ₀₁ ∧
      ((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left : D0 ⊓ D1 ≤ D0)).op).hom σ₁₀ *
        ((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_right : D0 ⊓ D1 ≤ D1)).op).hom σ₀₁ = 1 := by
  intro _ 𝒜 X0 X1 hX0 hX1 D0 D1 σ₁₀ σ₀₁
  let t₁₀ := HomogeneousLocalization.Away.isLocalizationElem hX0 hX1
  let t₀₁ := HomogeneousLocalization.Away.isLocalizationElem hX1 hX0
  have hpart : ∀ (f g : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1)
      (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1),
      Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g =
        (AlgebraicGeometry.Proj 𝒜).basicOpen
          (Proj.awayToSection 𝒜 f (HomogeneousLocalization.Away.isLocalizationElem hf hg)) := by
    intro f g hf hg
    let Df := Proj.basicOpen 𝒜 f
    let Dg := Proj.basicOpen 𝒜 g
    let tfg := HomogeneousLocalization.Away.isLocalizationElem hf hg
    let σfg := Proj.awayToSection 𝒜 f tfg
    let e := Proj.basicOpenIsoSpec 𝒜 f hf one_pos
    let ι := Proj.awayι 𝒜 f hf one_pos
    have hι : e.inv ≫ Df.ι = ι := Proj.basicOpenIsoSpec_inv_ι 𝒜 f hf one_pos
    have hpre_eq : ι ⁻¹ᵁ (Df ⊓ Dg) = ι ⁻¹ᵁ (AlgebraicGeometry.Proj 𝒜).basicOpen σfg := by
      have h1 : ι ⁻¹ᵁ (Df ⊓ Dg) = PrimeSpectrum.basicOpen tfg := by
        rw [Scheme.Hom.preimage_inf]
        have htop : ι ⁻¹ᵁ Df = ⊤ := by
          dsimp only [Df]
          rw [← Proj.opensRange_awayι 𝒜 f hf one_pos]
          exact Scheme.Hom.preimage_opensRange ι
        rw [htop, top_inf_eq]
        exact Proj.awayι_preimage_basicOpen 𝒜 hf one_pos hg one_pos
      have h2 : ι ⁻¹ᵁ (AlgebraicGeometry.Proj 𝒜).basicOpen σfg = PrimeSpectrum.basicOpen tfg := by
        rw [Scheme.preimage_basicOpen]
        have hle : ι ⁻¹ᵁ Df = ⊤ := by
          dsimp only [Df]
          rw [← Proj.opensRange_awayι 𝒜 f hf one_pos]
          exact Scheme.Hom.preimage_opensRange ι
        have hres : ι.app Df σfg =
            (Spec (.of (HomogeneousLocalization.Away 𝒜 f))).presheaf.map (eqToHom hle).op
              (ι.appLE Df ⊤ hle.ge σfg) := by
          rw [← Scheme.Hom.appLE_eq_app ι (U := Df),
            ← Scheme.Hom.appLE_map ι (U := Df) (V := ⊤) (V' := ι ⁻¹ᵁ Df) hle.ge (eqToHom hle).op]
          rfl
        rw [hres, Scheme.basicOpen_res_eq]
        have happ : ι.appLE Df ⊤ hle.ge σfg =
            (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 f))).inv tfg := by
          have hcomp : ι.appLE Df ⊤ hle.ge = Df.topIso.inv ≫ e.inv.appTop := by
            have hDf_inv : Df.topIso.inv = Df.ι.appLE Df ⊤ Df.ι_preimage_self.ge := by
              erw [Scheme.ofRestrict_appLE]
              change (AlgebraicGeometry.Proj 𝒜).presheaf.map _ =
                (AlgebraicGeometry.Proj 𝒜).presheaf.map _
              congr 1
            have he_app : e.inv.appTop =
                e.inv.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) :=
              (Scheme.Hom.appLE_eq_app e.inv (U := ⊤)).symm
            rw [hDf_inv, he_app, Scheme.Hom.appLE_comp_appLE]
            exact appLE_eq_of_eq hι.symm _
          rw [hcomp, CommRingCat.comp_apply]
          have hσ : σfg = Df.topIso.hom (e.hom.appTop
              ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 f))).inv tfg)) := by
            have he_hom : e.hom.appTop =
                (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 f))).hom ≫
                  Proj.awayToSection 𝒜 f ≫ Df.topIso.inv := by
              have h1' : e.hom = Proj.basicOpenToSpec 𝒜 f :=
                Proj.basicOpenIsoSpec_hom 𝒜 f hf one_pos
              rw [h1']
              exact Proj.basicOpenToSpec_app_top 𝒜 f
            change σfg = Df.topIso.hom (e.hom.appTop ((Scheme.ΓSpecIso _).inv tfg))
            rw [he_hom, CommRingCat.comp_apply, CommRingCat.comp_apply,
              ← CommRingCat.comp_apply _ (Scheme.ΓSpecIso _).hom, Iso.inv_hom_id,
              CommRingCat.id_apply]
            change σfg = Df.topIso.hom (Df.topIso.inv ((Proj.awayToSection 𝒜 f) tfg))
            rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
          rw [hσ, ← CommRingCat.comp_apply _ Df.topIso.inv, Iso.hom_inv_id, CommRingCat.id_apply,
            ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id,
            Scheme.Hom.id_appTop, CommRingCat.id_apply]
        rw [happ, AlgebraicGeometry.basicOpen_eq_of_affine]
      exact h1.trans h2.symm
    have hsurj : ∀ x ∈ Df, ∃ y, ι.base y = x := by
      intro x hx
      have hx' : x ∈ ι.opensRange := by
        dsimp only [Df] at hx
        rw [Proj.opensRange_awayι 𝒜 f hf one_pos]; exact hx
      exact hx'
    ext x
    constructor
    · intro hx
      have hxDf : x ∈ Df := hx.1
      obtain ⟨y, rfl⟩ := hsurj x hxDf
      have hy1 : y ∈ ι ⁻¹ᵁ (Df ⊓ Dg) := hx
      rw [hpre_eq] at hy1
      exact hy1
    · intro hx
      have hxDf : x ∈ Df := Scheme.basicOpen_le _ _ hx
      obtain ⟨y, rfl⟩ := hsurj x hxDf
      have hy2 : y ∈ ι ⁻¹ᵁ (AlgebraicGeometry.Proj 𝒜).basicOpen σfg := hx
      rw [← hpre_eq] at hy2
      exact hy2
  refine ⟨hpart X0 X1 hX0 hX1, ?_, ?_⟩
  · rw [inf_comm]; exact hpart X1 X0 hX1 hX0
  · let D01 := Proj.basicOpen 𝒜 (X0 * X1)
    have hD01_eq : D01 = D0 ⊓ D1 := Proj.basicOpen_mul 𝒜 X0 X1
    let iso : (AlgebraicGeometry.Proj 𝒜).presheaf.obj (op (D0 ⊓ D1)) ≅
        (AlgebraicGeometry.Proj 𝒜).presheaf.obj (op D01) :=
      (AlgebraicGeometry.Proj 𝒜).presheaf.mapIso (eqToIso hD01_eq).op
    apply (ConcreteCategory.bijective_of_isIso iso.hom).1
    rw [map_mul, map_one]
    have hcomp_l : ((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left : D0 ⊓ D1 ≤ D0)).op ≫ iso.hom) =
        (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE (hD01_eq.le.trans inf_le_left)).op := by
      change (AlgebraicGeometry.Proj 𝒜).presheaf.map _ ≫
          (AlgebraicGeometry.Proj 𝒜).presheaf.map _ = _
      rw [← Functor.map_comp]; rfl
    have hcomp_r : ((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_right : D0 ⊓ D1 ≤ D1)).op ≫ iso.hom) =
        (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE (hD01_eq.le.trans inf_le_right)).op := by
      change (AlgebraicGeometry.Proj 𝒜).presheaf.map _ ≫
          (AlgebraicGeometry.Proj 𝒜).presheaf.map _ = _
      rw [← Functor.map_comp]; rfl
    have hl_eq : iso.hom (((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_left : D0 ⊓ D1 ≤ D0)).op) σ₁₀) =
        ((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (hD01_eq.le.trans inf_le_left)).op) σ₁₀ := by
      rw [← CommRingCat.comp_apply, hcomp_l]
    have hr_eq : iso.hom (((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (inf_le_right : D0 ⊓ D1 ≤ D1)).op) σ₀₁) =
        ((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (hD01_eq.le.trans inf_le_right)).op) σ₀₁ := by
      rw [← CommRingCat.comp_apply, hcomp_r]
    change iso.hom (((AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE inf_le_left).op) σ₁₀) *
        iso.hom (((AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE inf_le_right).op) σ₀₁) = 1
    rw [hl_eq, hr_eq]
    have hm1 := Proj.awayMap_awayToSection 𝒜 hX1 (f := X0) (x := X0 * X1) rfl
    have hm2 := Proj.awayMap_awayToSection 𝒜 hX0 (f := X1) (x := X0 * X1) (mul_comm X0 X1)
    have hl : ((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (hD01_eq.le.trans inf_le_left)).op) σ₁₀ =
        Proj.awayToSection 𝒜 (X0 * X1) (HomogeneousLocalization.awayMap 𝒜 hX1 rfl t₁₀) :=
      (congrArg (fun φ => φ t₁₀) hm1).symm
    have hr : ((AlgebraicGeometry.Proj 𝒜).presheaf.map
          (homOfLE (hD01_eq.le.trans inf_le_right)).op) σ₀₁ =
        Proj.awayToSection 𝒜 (X0 * X1)
          (HomogeneousLocalization.awayMap 𝒜 hX0 (mul_comm X0 X1) t₀₁) :=
      (congrArg (fun φ => φ t₀₁) hm2).symm
    rw [hl, hr, ← map_mul]
    suffices h_loc : HomogeneousLocalization.awayMap 𝒜 hX1 rfl t₁₀ *
        HomogeneousLocalization.awayMap 𝒜 hX0 (mul_comm X0 X1) t₀₁ = 1 by
      rw [h_loc, map_one]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
    have ht10_eq : t₁₀ = HomogeneousLocalization.mk
        ⟨1, ⟨X1, hX1⟩, ⟨X0 ^ 1, by rw [pow_one]; exact hX0⟩,
          (Submonoid.powers X0).pow_mem (Submonoid.mem_powers X0) 1⟩ := by
      apply HomogeneousLocalization.val_injective
      dsimp only [t₁₀, HomogeneousLocalization.Away.isLocalizationElem]
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk]
      simp [pow_one]
    have ht01_eq : t₀₁ = HomogeneousLocalization.mk
        ⟨1, ⟨X0, hX0⟩, ⟨X1 ^ 1, by rw [pow_one]; exact hX1⟩,
          (Submonoid.powers X1).pow_mem (Submonoid.mem_powers X1) 1⟩ := by
      apply HomogeneousLocalization.val_injective
      dsimp only [t₀₁, HomogeneousLocalization.Away.isLocalizationElem]
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk]
      simp [pow_one]
    rw [ht10_eq, ht01_eq,
      HomogeneousLocalization.val_awayMap_mk 𝒜 hX1 rfl 1 ⟨X1, hX1⟩ 1 (by rw [pow_one]; exact hX0),
      HomogeneousLocalization.val_awayMap_mk 𝒜 hX0 (mul_comm X0 X1) 1 ⟨X0, hX0⟩ 1
        (by rw [pow_one]; exact hX1)]
    rw [Localization.mk_mul,
      ← Localization.mk_one (M := Stacks.SectionsToProjectiveSpace.coordRing.{u} 1)
        (S := Submonoid.powers (X0 * X1)),
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, Submonoid.mk_mul_mk, mul_one, one_mul]
    ring

/-! ## Section 2: Standard Chart Coordinate Pullback -/

lemma standardChart_coord_pullback {K : Type u} [Field K] (i j : Fin 2) (hij : j ≠ i)
    (e : ULift.{u} (Fin 1) ≃ {k : Fin 2 // k ≠ i}) (he : e (ULift.up 0) = ⟨j, hij⟩) :
    let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) :=
      MvPolynomial.gradedAlgebra
    let 𝒜 := Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1
    let S := Spec (.of K)
    let U_i := projectiveSpaceOver.standardChart 1 S i
    let iso_i : U_i.toScheme ≅ Spec (.of (Polynomial K)) :=
      (projectiveSpaceOver.standardChartIso 1 i e S).symm ≪≫
        AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K) ≪≫
        Scheme.Spec.mapIso
          (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op
    iso_i.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
      U_i.ι ≫ (projectiveLine K).str ∧
    U_i.topIso.hom (iso_i.hom.appTop
        ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X)) =
      (projectiveSpaceOver.toIntegralAtUniverse 1 S).appLE
        (Proj.basicOpen 𝒜 (MvPolynomial.X i)) U_i le_rfl
        (Proj.awayToSection 𝒜 (MvPolynomial.X i)
          (HomogeneousLocalization.Away.isLocalizationElem
            (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 i)
            (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 j))) := by
  intro _ 𝒜 S U_i iso_i
  constructor
  · refine ((Iso.inv_comp_eq iso_i).mp ?_).symm
    let e_mv :=
      (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso
    calc iso_i.inv ≫ U_i.ι ≫ (projectiveLine K).str
        = Spec.map e_mv.inv ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).inv ≫
            ((projectiveSpaceOver.standardChartIso 1 i e S).hom ≫
              U_i.ι ≫ (projectiveSpaceOver 1 S ↘ S)) := by
            dsimp only [iso_i, projectiveLine, e_mv]
            simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.op_inv,
              Quiver.Hom.unop_op, Scheme.Spec_map, Category.assoc]
            rfl
      _ = Spec.map e_mv.inv ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).inv ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S) := by
            rw [projectiveSpaceOver.standardChartIso_hom_ι_over 1 i e S]
      _ = Spec.map e_mv.inv ≫
            Spec.map (CommRingCat.ofHom
              (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin 1)) K)) := by
            rw [AffineSpace.SpecIso_inv_over]
      _ = Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) := by
            rw [← Spec.map_comp]
            congr 1; apply CommRingCat.hom_ext; ext1 c
            exact (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).commutes c
  · let p : projectiveSpaceOver 1 S ⟶ AlgebraicGeometry.Proj 𝒜 :=
      projectiveSpaceOver.toIntegralAtUniverse 1 S
    let D_i : (AlgebraicGeometry.Proj 𝒜).Opens := Proj.basicOpen 𝒜 (MvPolynomial.X i)
    let hXi := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 i
    let hXj := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 j
    let t := HomogeneousLocalization.Away.isLocalizationElem hXi hXj
    have hcoord_mv : (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).hom.appTop
        ((Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K
            (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom.appTop
          ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X)) =
        AffineSpace.coord S (ULift.up 0) := by
      have hm1 : (Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K
            (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom.appTop
          ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X) =
          (Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin 1)) K))).inv
            (MvPolynomial.X (ULift.up 0)) := by
        dsimp only [Functor.mapIso_hom, Iso.op_hom, Quiver.Hom.unop_op, Scheme.Spec_map]
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
        dsimp only [RingEquiv.toCommRingCatIso]; congr 1
        exact (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).injective (by simp)
      rw [hm1, ← AffineSpace.SpecIso_inv_appTop_coord (n := ULift.{u} (Fin 1)) (.of K) (ULift.up 0),
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
      rfl
    have ht_eq : projectiveSpaceOver.chartRingEquiv 1 i e (MvPolynomial.X (ULift.up (0 : Fin 1))) =
        t := by
      apply HomogeneousLocalization.val_injective
      change (Stacks.AlgebraicGeometry.ProjPolyChart.chartHom (ULift.{u} ℤ) 1 i
        (MvPolynomial.rename e (MvPolynomial.X (ULift.up 0)))).val = t.val
      rw [MvPolynomial.rename_X, he, Stacks.AlgebraicGeometry.ProjPolyChart.chartHom_X]
      simp only [t, HomogeneousLocalization.Away.isLocalizationElem,
        Stacks.AlgebraicGeometry.ProjPolyChart.chartCoord,
        HomogeneousLocalization.Away.val_mk, pow_one]
    have hhom_eq : projectiveSpaceOver.chartRingHom 1 i e t =
        MvPolynomial.X (ULift.up (0 : Fin 1)) := by
      change (projectiveSpaceOver.chartRingEquiv 1 i e).symm t = _
      rw [← ht_eq, RingEquiv.symm_apply_apply]
    have hle_p : U_i ≤ p ⁻¹ᵁ D_i := le_rfl
    have hmor : (projectiveSpaceOver.standardChartIso 1 i e S).hom ≫ p.resLE D_i U_i hle_p =
        AffineSpace.toSpecMvPoly _ S ≫ (projectiveSpaceOver.chartIsoBasicOpen 1 i e).hom := by
      rw [← cancel_mono D_i.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc _ U_i.ι, projectiveSpaceOver.standardChartIso_hom_ι]
      change projectiveSpaceOver.affineChart 1 i e S ≫ p =
        AffineSpace.toSpecMvPoly _ S ≫ (projectiveSpaceOver.chartIsoBasicOpen 1 i e).hom ≫ D_i.ι
      exact projectiveSpaceOver.affineChart_toIntegralAtUniverse 1 i e S
    let eB := Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X i) hXi one_pos
    have hmor2 : p.resLE D_i U_i hle_p ≫ eB.hom =
        (projectiveSpaceOver.standardChartIso 1 i e S).inv ≫
          AffineSpace.toSpecMvPoly _ S ≫
          Spec.map (CommRingCat.ofHom (projectiveSpaceOver.chartRingHom 1 i e)) := by
      have hch : (projectiveSpaceOver.chartIsoBasicOpen 1 i e).hom ≫ eB.hom =
          Spec.map (CommRingCat.ofHom (projectiveSpaceOver.chartRingHom 1 i e)) := by
        dsimp only [projectiveSpaceOver.chartIsoBasicOpen, Iso.trans_hom, asIso_hom, Iso.symm_hom]
        rw [Category.assoc]
        change Spec.map _ ≫ eB.inv ≫ eB.hom = _
        rw [eB.inv_hom_id, Category.comp_id]
      calc p.resLE D_i U_i hle_p ≫ eB.hom
          = (projectiveSpaceOver.standardChartIso 1 i e S).inv ≫
              ((projectiveSpaceOver.standardChartIso 1 i e S).hom ≫
                p.resLE D_i U_i hle_p) ≫ eB.hom := by
              rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = (projectiveSpaceOver.standardChartIso 1 i e S).inv ≫
              (AffineSpace.toSpecMvPoly _ S ≫
                (projectiveSpaceOver.chartIsoBasicOpen 1 i e).hom) ≫ eB.hom := by
              rw [hmor]
        _ = (projectiveSpaceOver.standardChartIso 1 i e S).inv ≫
              AffineSpace.toSpecMvPoly _ S ≫
              (projectiveSpaceOver.chartIsoBasicOpen 1 i e).hom ≫ eB.hom := by
              rw [Category.assoc (AffineSpace.toSpecMvPoly _ S)]
        _ = _ := by rw [hch]
    have happ_eq := congrArg
      (fun φ : U_i.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))) =>
        U_i.topIso.hom (φ.appTop ((Scheme.ΓSpecIso _).inv t))) hmor2
    have hlhs : U_i.topIso.hom ((p.resLE D_i U_i hle_p ≫ eB.hom).appTop ((Scheme.ΓSpecIso _).inv t)) =
        p.appLE D_i U_i hle_p (Proj.awayToSection 𝒜 (MvPolynomial.X i) t) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have heB : eB.hom.appTop =
          (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 (MvPolynomial.X i) ≫ D_i.topIso.inv := by
        have h1' : eB.hom = Proj.basicOpenToSpec 𝒜 (MvPolynomial.X i) :=
          Proj.basicOpenIsoSpec_hom 𝒜 (MvPolynomial.X i) hXi one_pos
        rw [h1']; exact Proj.basicOpenToSpec_app_top 𝒜 (MvPolynomial.X i)
      rw [heB, CommRingCat.comp_apply, CommRingCat.comp_apply,
        ← CommRingCat.comp_apply _ (Scheme.ΓSpecIso _).hom, Iso.inv_hom_id, CommRingCat.id_apply]
      have htop :=
        opens_topIso_hom_appTop_eq hle_p (p.resLE D_i U_i hle_p) (Scheme.Hom.resLE_comp_ι p hle_p)
      have htop' :=
        congrArg (fun ψ => ψ (D_i.topIso.inv (Proj.awayToSection 𝒜 (MvPolynomial.X i) t))) htop
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at htop'
      rw [← CommRingCat.comp_apply _ D_i.topIso.hom, Iso.inv_hom_id, CommRingCat.id_apply] at htop'
      exact htop'
    have hrhs : U_i.topIso.hom (((projectiveSpaceOver.standardChartIso 1 i e S).inv ≫
          AffineSpace.toSpecMvPoly _ S ≫
          Spec.map (CommRingCat.ofHom (projectiveSpaceOver.chartRingHom 1 i e))).appTop
            ((Scheme.ΓSpecIso _).inv t)) =
        U_i.topIso.hom (iso_i.hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X)) := by
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, CommRingCat.comp_apply]
      have hspec : (Spec.map (CommRingCat.ofHom (projectiveSpaceOver.chartRingHom 1 i e))).appTop
            ((Scheme.ΓSpecIso _).inv t) =
          (Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin 1)) (ULift.{u} ℤ)))).inv
            (MvPolynomial.X (ULift.up 0)) := by
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
        exact congrArg
          (Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin 1)) (ULift.{u} ℤ)))).inv hhom_eq
      rw [hspec]
      change U_i.topIso.hom ((projectiveSpaceOver.standardChartIso 1 i e S).inv.appTop
          (AffineSpace.coord S (ULift.up 0))) = _
      rw [← hcoord_mv]
      rfl
    exact hrhs.symm.trans (happ_eq.symm.trans hlhs)

/-! ## Section 3: Factorization of `infinityGeomPoint K` through `U_∞` -/

lemma infinityGeomPoint_factorization {K : Type u} [Field K] :
    let S := Spec (.of K)
    let U_inf := (InfChart S).opensRange
    let U_1 := projectiveSpaceOver.standardChart 1 S 1
    let isoRange : U_inf.toScheme ≅ U_1.toScheme :=
      IsOpenImmersion.isoOfRangeEq U_inf.ι U_1.ι
        (by dsimp only [U_inf, U_1]; rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι,
          InfChart_opensRange])
    let eInf : U_inf.toScheme ≅ Spec (.of (Polynomial K)) :=
      isoRange ≪≫ (projectiveSpaceOver.standardChartIso 1 1 e1 S).symm ≪≫
        AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K) ≪≫
        Scheme.Spec.mapIso
          (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op
    ∃ g_inf_pt : Spec (.of (AlgebraicClosure K)) ⟶ U_inf.toScheme,
      g_inf_pt ≫ U_inf.ι = (infinityGeomPoint K).toHom ∧
      g_inf_pt ≫ eInf.hom = Spec.map (CommRingCat.ofHom
        ((algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom (0 : K)))) := by
  intro S U_inf U_1 isoRange eInf
  refine ⟨Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
      AffineSpace.homOfVector (𝟙 S) (fun _ => 0) ≫
      (projectiveSpaceOver.standardChartIso 1 1 e1 S).hom ≫ isoRange.inv, ?_, ?_⟩
  · have hiso_inv : isoRange.inv ≫ U_inf.ι = U_1.ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    rw [Category.assoc, Category.assoc, Category.assoc, hiso_inv,
      projectiveSpaceOver.standardChartIso_hom_ι]
    dsimp only [infinityGeomPoint, infinityPoint, GeomPoint.toHom]
    rfl
  · let f : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of (Polynomial K)) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
        AffineSpace.homOfVector (𝟙 S) (fun _ => 0) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).hom ≫
        (Scheme.Spec.mapIso
          (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom
    have hcancel : (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
        AffineSpace.homOfVector (𝟙 S) (fun _ => 0) ≫
        (projectiveSpaceOver.standardChartIso 1 1 e1 S).hom ≫ isoRange.inv) ≫ eInf.hom = f := by
      dsimp only [eInf, f]
      simp only [Iso.trans_hom, Category.assoc]
      rw [← Category.assoc isoRange.inv isoRange.hom, Iso.inv_hom_id, Category.id_comp,
        Iso.symm_hom, ← Category.assoc (projectiveSpaceOver.standardChartIso _ _ _ _).hom,
        Iso.hom_inv_id, Category.id_comp]
    rw [hcancel]
    apply AlgebraicGeometry.ext_to_Spec
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      have h_over : f ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
          Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := by
        dsimp only [f]
        have h1 : (Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K
              (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom ≫
            Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
            Spec.map (CommRingCat.ofHom
              (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin 1)) K)) := by
          dsimp only [Functor.mapIso_hom, Iso.op_hom, Quiver.Hom.unop_op, Scheme.Spec_map]
          rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext1 x
          exact (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).symm.commutes x
        rw [Category.assoc, Category.assoc, Category.assoc, h1,
          ← AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin 1)) (.of K),
          ← Category.assoc _ (AffineSpace.SpecIso _ _).inv, Iso.hom_inv_id, Category.id_comp,
          AffineSpace.homOfVector_over, Category.comp_id]
      have hC_nat : (Scheme.ΓSpecIso (.of (Polynomial K))).inv (Polynomial.C c) =
          (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))).appTop
            ((Scheme.ΓSpecIso (.of K)).inv c) :=
        congrArg (fun φ : CommRingCat.of K ⟶ Γ(Spec (.of (Polynomial K)), ⊤) => φ c)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)))
      have h_alg_nat : (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))).appTop
            ((Scheme.ΓSpecIso (.of K)).inv c) =
          (Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv (algebraMap K (AlgebraicClosure K) c) :=
        (congrArg (fun φ : CommRingCat.of K ⟶ Γ(Spec (.of (AlgebraicClosure K)), ⊤) => φ c)
          (Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).symm
      have h_eval_nat : (Spec.map (CommRingCat.ofHom
            ((algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom (0 : K))))).appTop
            ((Scheme.ΓSpecIso (.of (Polynomial K))).inv (Polynomial.C c)) =
          (Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv (algebraMap K (AlgebraicClosure K) c) := by
        have h := (congrArg
          (fun φ : CommRingCat.of (Polynomial K) ⟶ Γ(Spec (.of (AlgebraicClosure K)), ⊤) =>
            φ (Polynomial.C c))
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
            ((algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom (0 : K)))))).symm
        refine h.trans ?_
        rw [CommRingCat.comp_apply]
        dsimp [CommRingCat.ofHom, Polynomial.evalRingHom]
        rw [Polynomial.eval_C]
      change f.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv (Polynomial.C c)) =
        (Spec.map (CommRingCat.ofHom
          ((algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom (0 : K))))).appTop
          ((Scheme.ΓSpecIso (.of (Polynomial K))).inv (Polynomial.C c))
      rw [h_eval_nat, hC_nat, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h_over, h_alg_nat]
    · have hcoord_mv : (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).hom.appTop
          ((Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K
              (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom.appTop
            ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X)) =
          AffineSpace.coord S (ULift.up 0) := by
        have hm1 : (Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K
              (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op).hom.appTop
            ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X) =
            (Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin 1)) K))).inv
              (MvPolynomial.X (ULift.up 0)) := by
          dsimp only [Functor.mapIso_hom, Iso.op_hom, Quiver.Hom.unop_op, Scheme.Spec_map]
          rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
          dsimp only [RingEquiv.toCommRingCatIso]; congr 1
          exact (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).injective (by simp)
        rw [hm1,
          ← AffineSpace.SpecIso_inv_appTop_coord (n := ULift.{u} (Fin 1)) (.of K) (ULift.up 0),
          ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
        rfl
      change f.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X) =
        (Spec.map (CommRingCat.ofHom
          ((algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom (0 : K))))).appTop
          ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X)
      have h_lhs : f.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X) = 0 := by
        dsimp only [f]
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply,
          hcoord_mv, AffineSpace.homOfVector_appTop_coord, map_zero]
      have h_rhs : (Spec.map (CommRingCat.ofHom
            ((algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom (0 : K))))).appTop
            ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X) = 0 := by
        have h := (congrArg
          (fun φ : CommRingCat.of (Polynomial K) ⟶ Γ(Spec (.of (AlgebraicClosure K)), ⊤) =>
            φ Polynomial.X)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
            ((algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom (0 : K)))))).symm
        refine h.trans ?_
        rw [CommRingCat.comp_apply]
        dsimp [CommRingCat.ofHom, Polynomial.evalRingHom]
        rw [Polynomial.eval_X, map_zero, map_zero]
      rw [h_lhs, h_rhs]

/-! ## Section 4: Infinity Chart and Overlap Transition on `ℙ¹_K` -/

/-- The infinity chart `U_∞ := (InfChart (Spec K)).opensRange` is isomorphic to `Spec K[u]`
over `Spec K`, overlaps `A1Open (Spec K)` on the basic open `D(X) = D(u)` with `X · u = 1`,
and contains `infinityGeomPoint K` as the closed point `u = 0`. -/
theorem infChart_overlap_transition {K : Type u} [Field K] :
    let U₀ := A1Open (Spec (.of K))
    let U_inf := (InfChart (Spec (.of K))).opensRange
    ∃ (eInf : U_inf.toScheme ≅ Spec (.of (Polynomial K)))
      (g_inf_pt : Spec (.of (AlgebraicClosure K)) ⟶ U_inf.toScheme),
      let s_u : ↑((projectiveLine K).toScheme.presheaf.obj (op U_inf)) :=
        U_inf.topIso.hom (eInf.hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X))
      eInf.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
        U_inf.ι ≫ (projectiveLine K).str ∧
      U₀ ⊓ U_inf = (projectiveLine K).toScheme.basicOpen (A1Coord K) ∧
      U₀ ⊓ U_inf = (projectiveLine K).toScheme.basicOpen s_u ∧
      ((projectiveLine K).toScheme.presheaf.map
          (homOfLE (inf_le_left : U₀ ⊓ U_inf ≤ U₀)).op).hom (A1Coord K) *
        ((projectiveLine K).toScheme.presheaf.map
          (homOfLE (inf_le_right : U₀ ⊓ U_inf ≤ U_inf)).op).hom s_u = 1 ∧
      g_inf_pt ≫ U_inf.ι = (infinityGeomPoint K).toHom ∧
      g_inf_pt ≫ eInf.hom = Spec.map (CommRingCat.ofHom
        ((algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom (0 : K)))) := by
  intro U₀ U_inf
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  let 𝒜 := Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1
  let U_1 := projectiveSpaceOver.standardChart 1 (Spec (.of K)) 1
  have hUinf_eq : U_inf = U_1 := InfChart_opensRange (Spec (.of K))
  let isoRange : U_inf.toScheme ≅ U_1.toScheme :=
    IsOpenImmersion.isoOfRangeEq U_inf.ι U_1.ι
      (by dsimp only [U_inf, U_1]; rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι,
        InfChart_opensRange])
  let iso_1 : U_1.toScheme ≅ Spec (.of (Polynomial K)) :=
    (projectiveSpaceOver.standardChartIso 1 1 e1 (Spec (.of K))).symm ≪≫
      AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K) ≪≫
      Scheme.Spec.mapIso
        (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.symm.toCommRingCatIso.op
  let eInf : U_inf.toScheme ≅ Spec (.of (Polynomial K)) := isoRange ≪≫ iso_1
  obtain ⟨g_inf_pt, hg1, hg2⟩ := infinityGeomPoint_factorization (K := K)
  refine ⟨eInf, g_inf_pt, ?_⟩
  dsimp only [projectiveLine]
  have hp1 := proj_overlap_reciprocal.{u}
  have hp2_0 := standardChart_coord_pullback (K := K) 0 1 (by decide) e0 rfl
  have hp2_1 := standardChart_coord_pullback (K := K) 1 0 (by decide) e1 rfl
  let X0 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (0 : Fin 2)
  let X1 : Stacks.SectionsToProjectiveSpace.coordRing.{u} 1 := MvPolynomial.X (1 : Fin 2)
  let hX0 : X0 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 0
  let hX1 : X1 ∈ 𝒜 1 := Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one (ULift.{u} ℤ) 1 1
  let D0 := Proj.basicOpen 𝒜 X0
  let D1 := Proj.basicOpen 𝒜 X1
  let σ₁₀ := Proj.awayToSection 𝒜 X0 (HomogeneousLocalization.Away.isLocalizationElem hX0 hX1)
  let σ₀₁ := Proj.awayToSection 𝒜 X1 (HomogeneousLocalization.Away.isLocalizationElem hX1 hX0)
  let p : projectiveSpaceOver 1 (Spec (.of K)) ⟶ AlgebraicGeometry.Proj 𝒜 :=
    projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K))
  have hpD0 : p ⁻¹ᵁ D0 = U₀ := rfl
  have hpD1 : p ⁻¹ᵁ D1 = U_1 := rfl
  have hA1 : A1Coord K = p.appLE D0 U₀ hpD0.symm.le σ₁₀ := hp2_0.2
  have hs1 : U_1.topIso.hom (iso_1.hom.appTop
        ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X)) =
      p.appLE D1 U_1 hpD1.symm.le σ₀₁ := hp2_1.2
  have hiso_hom : isoRange.hom ≫ U_1.ι = U_inf.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hsu_res : U_inf.topIso.hom (eInf.hom.appTop
        ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X)) =
      ((projectiveSpaceOver 1 (Spec (.of K))).presheaf.map (homOfLE hUinf_eq.le).op).hom
        (p.appLE D1 U_1 hpD1.symm.le σ₀₁) := by
    have htop := opens_topIso_hom_appTop_eq
      (f := 𝟙 (projectiveSpaceOver 1 (Spec (.of K)))) (U := U_inf) (V := U_1) hUinf_eq.le
      isoRange.hom (by rw [Category.comp_id]; exact hiso_hom)
    have htop' := congrArg
      (fun ψ => ψ (iso_1.hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X))) htop
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at htop'
    have hid_app : Scheme.Hom.appLE (𝟙 (projectiveSpaceOver 1 (Spec (.of K))))
          U_1 U_inf hUinf_eq.le =
        (projectiveSpaceOver 1 (Spec (.of K))).presheaf.map (homOfLE hUinf_eq.le).op := by
      dsimp only [Scheme.Hom.appLE]
      erw [Scheme.Hom.id_app, Category.id_comp]
      rfl
    rw [hid_app] at htop'
    change U_inf.topIso.hom ((isoRange.hom ≫ iso_1.hom).appTop _) = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, htop', hs1]
  have hbo_A1 : (projectiveSpaceOver 1 (Spec (.of K))).basicOpen (A1Coord K) =
      p ⁻¹ᵁ (AlgebraicGeometry.Proj 𝒜).basicOpen σ₁₀ := by
    have hres : p.appLE D0 U₀ hpD0.symm.le =
        p.app D0 ≫ (projectiveSpaceOver 1 (Spec (.of K))).presheaf.map (eqToHom hpD0.symm).op := by
      rw [← Scheme.Hom.appLE_eq_app p (U := D0), Scheme.Hom.appLE_map]
    rw [hA1, hres, CommRingCat.comp_apply, Scheme.basicOpen_res_eq, Scheme.preimage_basicOpen]
  have hbo_s1 : (projectiveSpaceOver 1 (Spec (.of K))).basicOpen
        (p.appLE D1 U_1 hpD1.symm.le σ₀₁) =
      p ⁻¹ᵁ (AlgebraicGeometry.Proj 𝒜).basicOpen σ₀₁ := by
    have hres : p.appLE D1 U_1 hpD1.symm.le =
        p.app D1 ≫ (projectiveSpaceOver 1 (Spec (.of K))).presheaf.map (eqToHom hpD1.symm).op := by
      rw [← Scheme.Hom.appLE_eq_app p (U := D1), Scheme.Hom.appLE_map]
    rw [hres, CommRingCat.comp_apply, Scheme.basicOpen_res_eq, Scheme.preimage_basicOpen]
  refine ⟨?_, ?_, ?_, ?_, hg1, hg2⟩
  · calc eInf.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))
        = isoRange.hom ≫
            (iso_1.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))) := by
            dsimp only [eInf]; rw [Iso.trans_hom, Category.assoc]
      _ = isoRange.hom ≫ U_1.ι ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) :=
            hp2_1.1 ▸ rfl
      _ = U_inf.ι ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) := by
            rw [← Category.assoc, hiso_hom]
  · rw [hbo_A1, ← hp1.1, Scheme.Hom.preimage_inf, hpD0, hpD1, ← hUinf_eq]
  · rw [hsu_res, Scheme.basicOpen_res, hbo_s1, ← hp1.2.1,
      Scheme.Hom.preimage_inf, hpD0, hpD1, ← hUinf_eq]
    rw [inf_comm, ← inf_assoc, inf_idem]
  · have hle0 : U₀ ⊓ U_inf ≤ p ⁻¹ᵁ D0 := inf_le_left.trans hpD0.symm.le
    have hle1 : U₀ ⊓ U_inf ≤ p ⁻¹ᵁ D1 := (inf_le_right.trans hUinf_eq.le).trans hpD1.symm.le
    have hle01 : U₀ ⊓ U_inf ≤ p ⁻¹ᵁ (D0 ⊓ D1) := by
      rw [Scheme.Hom.preimage_inf]; exact le_inf hle0 hle1
    have hmor_f1 : p.appLE D0 U₀ hpD0.symm.le ≫
          (projectiveSpaceOver 1 (Spec (.of K))).presheaf.map
            (homOfLE (inf_le_left : U₀ ⊓ U_inf ≤ U₀)).op =
        (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE (inf_le_left : D0 ⊓ D1 ≤ D0)).op ≫
          p.appLE (D0 ⊓ D1) (U₀ ⊓ U_inf) hle01 := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have hf1 : ((projectiveSpaceOver 1 (Spec (.of K))).presheaf.map
            (homOfLE (inf_le_left : U₀ ⊓ U_inf ≤ U₀)).op).hom (A1Coord K) =
        (p.appLE (D0 ⊓ D1) (U₀ ⊓ U_inf) hle01).hom
          (((AlgebraicGeometry.Proj 𝒜).presheaf.map
            (homOfLE (inf_le_left : D0 ⊓ D1 ≤ D0)).op).hom σ₁₀) := by
      rw [hA1]
      exact congrArg (fun φ => φ.hom σ₁₀) hmor_f1
    have hmor_f2 : p.appLE D1 U_1 hpD1.symm.le ≫
          (projectiveSpaceOver 1 (Spec (.of K))).presheaf.map (homOfLE hUinf_eq.le).op ≫
          (projectiveSpaceOver 1 (Spec (.of K))).presheaf.map
            (homOfLE (inf_le_right : U₀ ⊓ U_inf ≤ U_inf)).op =
        (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE (inf_le_right : D0 ⊓ D1 ≤ D1)).op ≫
          p.appLE (D0 ⊓ D1) (U₀ ⊓ U_inf) hle01 := by
      have hmap_comp : (projectiveSpaceOver 1 (Spec (.of K))).presheaf.map
            (homOfLE hUinf_eq.le).op ≫
            (projectiveSpaceOver 1 (Spec (.of K))).presheaf.map
              (homOfLE (inf_le_right : U₀ ⊓ U_inf ≤ U_inf)).op =
          (projectiveSpaceOver 1 (Spec (.of K))).presheaf.map
            (homOfLE (inf_le_right.trans hUinf_eq.le)).op := by
        rw [← Functor.map_comp]; rfl
      rw [hmap_comp, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have hf2 : ((projectiveSpaceOver 1 (Spec (.of K))).presheaf.map
            (homOfLE (inf_le_right : U₀ ⊓ U_inf ≤ U_inf)).op).hom
          (U_inf.topIso.hom (eInf.hom.appTop
            ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X))) =
        (p.appLE (D0 ⊓ D1) (U₀ ⊓ U_inf) hle01).hom
          (((AlgebraicGeometry.Proj 𝒜).presheaf.map
            (homOfLE (inf_le_right : D0 ⊓ D1 ≤ D1)).op).hom σ₀₁) := by
      rw [hsu_res]
      exact congrArg (fun φ => φ.hom σ₀₁) hmor_f2
    have h12 : (p.appLE (D0 ⊓ D1) (U₀ ⊓ U_inf) hle01).hom
          (((AlgebraicGeometry.Proj 𝒜).presheaf.map
            (homOfLE (inf_le_left : D0 ⊓ D1 ≤ D0)).op).hom σ₁₀) *
        (p.appLE (D0 ⊓ D1) (U₀ ⊓ U_inf) hle01).hom
          (((AlgebraicGeometry.Proj 𝒜).presheaf.map
            (homOfLE (inf_le_right : D0 ⊓ D1 ≤ D1)).op).hom σ₀₁) = 1 := by
      rw [← map_mul, hp1.2.2, map_one]
    exact (congrArg₂ (· * ·) hf1 hf2).trans h12

end SimplyBranched.Conductors.DDMM
