/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.SimplyBranchedHelpers
public import SimplyBranched.FixedSource.CurveFoundations

/-!
# Openness of the Simply Branched Locus (Lemma 2.11)

This module proves Lemma 2.11 of arXiv:2607.24454 (`SimplyBranched.Deformation.isOpen_simplyBranched`
and `SimplyBranched.isOpen_simplyBranched`): for a finite cover `cov : RelativeCurveCover S X D`
of smooth proper relative curves over a locally Noetherian scheme `S` over a characteristic-zero
field `k`, the locus of points `s : S` whose fibre cover `cov.fibre (S.fromSpecResidueField s)` is
simply branched is open in `S`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open Stacks.Smooth Stacks.Sheaves.RingedSpaceDifferentials
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

section SimpleRamificationCriterion

/-- If `R` is a DVR over a field `Ω` with `Ω ≃ R / (ϖ)` and `Ω[R / Ω] ≃ₗ[R] R` via `e`, then
the differential `e (d ϖ)` is a unit in `R`. -/
theorem isUnit_kaehlerDifferential_uniformizer {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R] {ϖ : R} (hϖ : Irreducible ϖ)
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Ω R)))
    (e : Ω[R ⁄ Ω] ≃ₗ[R] R) :
    IsUnit (e (KaehlerDifferential.D Ω R ϖ)) := by
  let x₀ := e (KaehlerDifferential.D Ω R ϖ)
  let J : Ideal R := Ideal.span {x₀}
  have hstep : ∀ r : R, ∃ c : Ω, ∃ s : R, r = algebraMap Ω R c + ϖ * s := by
    intro r
    obtain ⟨c_res, hc_res⟩ := hres (IsLocalRing.residue R r)
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c_res
    have hdiff0 : IsLocalRing.residue R (r - algebraMap Ω R c) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hc_res.symm
    have hmem : r - algebraMap Ω R c ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.residue_eq_zero_iff _).mp hdiff0
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.mem_span_singleton] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨c, s, by linear_combination hs⟩
  have hle_smul : (⊤ : Submodule R (R ⧸ J)) ≤
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R (R ⧸ J)) := by
    intro q hq
    clear hq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨z, rfl⟩ := e.surjective r
    have hz_mem : z ∈ Submodule.span R (Set.range (KaehlerDifferential.D Ω R)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hz_mem using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨c, s, rfl⟩ := hstep r
      have hDr : KaehlerDifferential.D Ω R (algebraMap Ω R c + ϖ * s) =
          s • KaehlerDifferential.D Ω R ϖ + ϖ • KaehlerDifferential.D Ω R s := by
        rw [map_add, (KaehlerDifferential.D Ω R).map_algebraMap, zero_add, Derivation.leibniz,
          add_comm]
      rw [hDr, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul]
      change Ideal.Quotient.mk J (s * x₀ + ϖ * e (KaehlerDifferential.D Ω R s)) ∈
        IsLocalRing.maximalIdeal R • (⊤ : Submodule R (R ⧸ J))
      have hsx : Ideal.Quotient.mk J (s * x₀) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left J s (Ideal.subset_span rfl))
      rw [map_add, hsx, zero_add]
      have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal R := by
        rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
        exact Ideal.subset_span rfl
      change ϖ • Ideal.Quotient.mk J (e (KaehlerDifferential.D Ω R s)) ∈
        IsLocalRing.maximalIdeal R • (⊤ : Submodule R (R ⧸ J))
      exact Submodule.smul_mem_smul hϖ_mem trivial
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [LinearEquiv.map_smul]
      exact Submodule.smul_mem _ a hx
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
    (⊤ : Submodule R (R ⧸ J)) Module.Finite.fg_top hle_smul (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  have h1_mem : (1 : R) ∈ Ideal.span {x₀} := by
    have hmem : Ideal.Quotient.mk J 1 ∈ (⊥ : Submodule R (R ⧸ J)) := hbot ▸ trivial
    rw [Submodule.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp h1_mem
  exact isUnit_iff_exists_inv.mpr ⟨a, ha.symm⟩

/-- Every `CurveCover` over a field of characteristic zero is generically étale. -/
theorem curveCover_generic_etale {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} (π : CurveCover k C D) :
    ∀ y : GeomPoint D.toScheme,
      IsGenericPoint (y.toHom (default : Spec (.of y.field))) Set.univ → π.isEtaleAtGeomPoint y := by
  intro y hy x_pt
  let η_D := genericPoint D.toScheme
  have hy_eq : y.toHom.base default = η_D := hy.eq (genericPoint_spec D.toScheme)
  let q_C := pullback.fst π.toHom y.toHom
  let a := q_C.base x_pt
  have ha_map : π.toHom.base a = η_D := by
    have hc : (q_C ≫ π.toHom).base x_pt =
        y.toHom.base ((pullback.snd π.toHom y.toHom).base x_pt) := by
      rw [pullback.condition]; rfl
    change (q_C ≫ π.toHom).base x_pt = η_D
    rw [hc, show (pullback.snd π.toHom y.toHom).base x_pt = default from Subsingleton.elim _ _,
      hy_eq]
  have ha_gen : a = genericPoint C.toScheme := by
    by_contra hne
    exact (curveCover_map_ne_genericPoint π hne) ha_map
  obtain ⟨Z, hZ_fin, hZ_cl, -, hZ_sub⟩ := exists_finite_closed_kaehler_support_base π
  have hZ_ne : Z ≠ Set.univ := by
    intro huniv
    have instFinZ : Finite Z := hZ_fin.to_subtype
    exact (infinite_smoothCurve C).not_finite
      (Finite.of_equiv Z ((_root_.Set.equivOfEq huniv).trans (Equiv.Set.univ C.toScheme)))
  have ha_nmem : a ∉ Z := by
    intro haZ
    have huniv : Set.univ ⊆ Z := by
      rw [← @genericPoint_closure C.toScheme _ _
          (@AlgebraicGeometry.irreducibleSpace_of_isIntegral C.toScheme (smoothCurve_isIntegral C)),
        ← ha_gen]
      exact hZ_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr haZ)
    exact hZ_ne (Set.eq_univ_of_forall fun z => huniv trivial)
  have hsub := hZ_sub a ha_nmem
  have hfu_stalk : (π.toHom.stalkMap a).hom.FormallyUnramified := by
    let instAlg := schemeStalkAlgebra π.toHom a
    change (@algebraMap _ _ _ _ instAlg).FormallyUnramified
    rw [RingHom.formallyUnramified_algebraMap]
    exact (Algebra.formallyUnramified_iff _ _).mpr hsub
  have hur_C : UnramifiedAt π.toHom a :=
    (AlgebraicGeometry.unramifiedAt_iff_formallyUnramified_stalkMap π.toHom a).mpr hfu_stalk
  let x_pb : ↥(pullback π.toHom y.toHom) := x_pt
  have hur_F : UnramifiedAt (pullback.snd π.toHom y.toHom) x_pb :=
    (AlgebraicGeometry.unramifiedAt_isPullback_iff
      (IsPullback.of_hasPullback π.toHom y.toHom) x_pb).mpr hur_C
  have hlft_F : LocallyOfFiniteType (pullback.snd π.toHom y.toHom) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback π.toHom y.toHom) inferInstance
  have hfu_F : ((pullback.snd π.toHom y.toHom).stalkMap x_pb).hom.FormallyUnramified :=
    (AlgebraicGeometry.unramifiedAt_iff_formallyUnramified_stalkMap _ x_pb).mp hur_F
  let instAlgF := geomFibreStalkAlgebra π.toHom y x_pt
  let e_base := (Scheme.ΓSpecIso (.of y.field)).inv ≫
    (Spec (.of y.field)).presheaf.germ ⊤ ((pullback.snd π.toHom y.toHom).base x_pb)
      (Opens.mem_top _)
  have he_base_iso : IsIso e_base := by
    let p_base : Spec (.of y.field) := (pullback.snd π.toHom y.toHom).base x_pb
    have hp_iso : ∀ p : Spec (.of y.field),
        IsIso ((Scheme.ΓSpecIso (.of y.field)).inv ≫
          (Spec (.of y.field)).presheaf.germ ⊤ p (Opens.mem_top p)) := by
      intro p
      let p_cl : Spec (.of y.field) := IsLocalRing.closedPoint y.field
      obtain rfl : p = p_cl := Subsingleton.elim _ _
      rw [← AlgebraicGeometry.ΓSpecIso_hom_stalkClosedPointIso_inv, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
      infer_instance
    exact hp_iso p_base
  have he_bij : Function.Bijective e_base.hom := ConcreteCategory.bijective_of_isIso e_base
  have he_fu : e_base.hom.FormallyUnramified :=
    RingHom.FormallyUnramified.of_surjective he_bij.2
  have he_eft : e_base.hom.EssFiniteType :=
    (RingHom.FiniteType.of_surjective _ he_bij.2).essFiniteType
  have hstalk_eft : ((pullback.snd π.toHom y.toHom).stalkMap x_pb).hom.EssFiniteType :=
    AlgebraicGeometry.LocallyOfFiniteType.stalkMap (pullback.snd π.toHom y.toHom) x_pb
  have h_alg_eq : (@algebraMap y.field ((geomFibre π.toHom y).presheaf.stalk x_pt) _ _ instAlgF) =
      ((pullback.snd π.toHom y.toHom).stalkMap x_pb).hom.comp e_base.hom := by
    change ((Scheme.ΓSpecIso (.of y.field)).inv ≫ (pullback.snd π.toHom y.toHom).appTop ≫
      (geomFibre π.toHom y).presheaf.germ ⊤ x_pt (Opens.mem_top x_pt)).hom =
      (e_base ≫ (pullback.snd π.toHom y.toHom).stalkMap x_pb).hom
    congr 1
    dsimp only [e_base]
    rw [Category.assoc]
    congr 1
    exact ((pullback.snd π.toHom y.toHom).germ_stalkMap ⊤ x_pb (Opens.mem_top _)).symm
  have hfu_alg : Algebra.FormallyUnramified y.field ((geomFibre π.toHom y).presheaf.stalk x_pt) := by
    rw [← @RingHom.formallyUnramified_algebraMap _ _ _ _ instAlgF, h_alg_eq]
    exact he_fu.comp hfu_F
  have hess_alg : Algebra.EssFiniteType y.field ((geomFibre π.toHom y).presheaf.stalk x_pt) := by
    rw [← @RingHom.essFiniteType_algebraMap _ _ _ _ instAlgF, h_alg_eq]
    exact he_eft.comp hstalk_eft
  have hbij : Function.Bijective (algebraMap y.field ((geomFibre π.toHom y).presheaf.stalk x_pt)) :=
    Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing y.field _
  change Module.finrank y.field ((geomFibre π.toHom y).presheaf.stalk x_pt) = 1
  let e_alg : y.field ≃ₐ[y.field] ((geomFibre π.toHom y).presheaf.stalk x_pt) :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) hbij
  rw [← e_alg.toLinearEquiv.finrank_eq]
  exact Module.finrank_self y.field

/-- Top-level global sections map of `Spec.map φ ≫ R.fromSpecResidueField r`. -/
theorem specMap_fromSpecResidueField_appTop {Ω : Type u} [Field Ω]
    (R : Scheme.{u}) (r : R) (φ : R.residueField r ⟶ CommRingCat.of Ω) :
    (Spec.map φ ≫ R.fromSpecResidueField r).appTop =
      R.presheaf.germ ⊤ r (Opens.mem_top r) ≫
        R.residue r ≫ φ ≫ (Scheme.ΓSpecIso (.of Ω)).inv := by
  rw [Scheme.fromSpecResidueField, ← Category.assoc, ← Spec.map_comp,
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rw [show (homOfLE le_top : (⊤ : (Spec (R.presheaf.stalk r)).Opens) ⟶ ⊤) = 𝟙 ⊤ from
    Subsingleton.elim _ _]
  have hsub :
      (Scheme.ΓSpecIso (R.presheaf.stalk r)).inv ≫
          ((Spec (R.presheaf.stalk r)).presheaf.map (𝟙 ⊤).op ≫
            (Spec.map (R.residue r ≫ φ)).appTop) =
        R.residue r ≫ φ ≫ (Scheme.ΓSpecIso (.of Ω)).inv := by
    rw [← Category.assoc (Scheme.ΓSpecIso (R.presheaf.stalk r)).inv, op_id,
      CategoryTheory.Functor.map_id, Category.comp_id, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
  rw [Category.assoc, Category.assoc, hsub]

/-- Over an algebraically closed field `Ω`, any closed point `b` of a smooth curve `D` carries
a canonical geometric point `Spec Ω ⟶ D` factoring via an isomorphism through
`D.fromSpecResidueField b` and satisfying `f ≫ D.str = 𝟙 (Spec (.of Ω))`. -/
def canonicalClosedGeomPointHom {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (D : SmoothCurve Ω)
    {b : D.toScheme} (hb : b ≠ genericPoint D.toScheme) :
    { f : Spec (.of Ω) ⟶ D.toScheme //
      (∃ e : CommRingCat.of Ω ≅ D.toScheme.residueField b,
        f = Spec.map e.inv ≫ D.toScheme.fromSpecResidueField b) ∧
      f ≫ D.str = 𝟙 (Spec (.of Ω)) } :=
  let instAlgR := smoothCurveResidueFieldAlgebra D b
  let e_alg : Ω ≃ₐ[Ω] D.toScheme.residueField b :=
    AlgEquiv.ofBijective (Algebra.ofId Ω _) (algebraMap_bijective_residueField_of_isAlgClosed D hb)
  let e : CommRingCat.of Ω ≅ D.toScheme.residueField b := e_alg.toRingEquiv.toCommRingCatIso
  ⟨Spec.map e.inv ≫ D.toScheme.fromSpecResidueField b, ⟨e, rfl⟩, by
    apply AlgebraicGeometry.ext_of_isAffine
    have he_inv : e.hom ≫ e.inv = 𝟙 (CommRingCat.of Ω) := e.hom_inv_id
    have hcomp_R : D.str.appTop ≫ D.toScheme.presheaf.germ ⊤ b (Opens.mem_top b) ≫
        D.toScheme.residue b = (Scheme.ΓSpecIso (.of Ω)).hom ≫ e.hom := by
      rw [← Iso.inv_comp_eq]
      apply CommRingCat.hom_ext
      ext c
      change (smoothCurveResidueFieldAlgebra D b).algebraMap c = e_alg c
      exact (e_alg.commutes c).symm
    have hfrom_app : (Spec.map e.inv ≫ D.toScheme.fromSpecResidueField b).appTop =
        D.toScheme.presheaf.germ ⊤ b (Opens.mem_top b) ≫
          D.toScheme.residue b ≫ e.inv ≫ (Scheme.ΓSpecIso (.of Ω)).inv :=
      specMap_fromSpecResidueField_appTop D.toScheme b e.inv
    rw [Scheme.Hom.comp_appTop, hfrom_app,
      ← Category.assoc (D.toScheme.presheaf.germ ⊤ b (Opens.mem_top b)),
      ← Category.assoc D.str.appTop, hcomp_R, Category.assoc, e.hom_inv_id_assoc, Iso.hom_inv_id]
    rfl⟩

/-- Canonical `GeomPoint` over a closed point `b : D.toScheme` (`b ≠ η_D`). -/
def canonicalClosedGeomPoint {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (D : SmoothCurve Ω)
    {b : D.toScheme} (hb : b ≠ genericPoint D.toScheme) : GeomPoint D.toScheme :=
  ⟨Ω, (canonicalClosedGeomPointHom D hb).1⟩

/-- Any `GeomPoint D.toScheme` whose underlying point is `b ≠ genericPoint` has the exact same
étale / simple-branching properties as `canonicalClosedGeomPoint D hb`. -/
theorem geomPoint_properties_eq_canonical {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {C D : SmoothCurve Ω} (π : CurveCover Ω C D)
    {b : D.toScheme} (hb : b ≠ genericPoint D.toScheme) (y : GeomPoint D.toScheme)
    (hy : y.toHom.base (IsLocalRing.closedPoint y.field) = b) :
    let y₀ := canonicalClosedGeomPoint D hb
    (π.isEtaleAtGeomPoint y ↔ π.isEtaleAtGeomPoint y₀) ∧
      (π.isSimplyBranchedAt y ↔ π.isSimplyBranchedAt y₀) := by
  intro y₀
  obtain ⟨⟨e, he⟩, -⟩ := (canonicalClosedGeomPointHom D hb).2
  have hfac : y.toHom = Spec.map (D.toScheme.descResidueField (Scheme.stalkClosedPointTo y.toHom)) ≫
      D.toScheme.fromSpecResidueField (y.toHom.base (IsLocalRing.closedPoint y.field)) :=
    (D.toScheme.descResidueField_stalkClosedPointTo_fromSpecResidueField y.field y.toHom).symm
  let φ : Ω →+* y.field :=
    (D.toScheme.descResidueField (Scheme.stalkClosedPointTo y.toHom)).hom.comp
      ((D.toScheme.residueFieldCongr hy).inv.hom.comp e.hom.hom)
  have hfac_b : Spec.map (CommRingCat.ofHom φ) ≫ y₀.toHom = y.toHom := by
    change Spec.map (CommRingCat.ofHom φ) ≫ (canonicalClosedGeomPointHom D hb).1 = y.toHom
    rw [he, ← Category.assoc, ← Spec.map_comp]
    have hcomp_hom : e.inv ≫ CommRingCat.ofHom φ =
        (D.toScheme.residueFieldCongr hy).inv ≫
          D.toScheme.descResidueField (Scheme.stalkClosedPointTo y.toHom) := by
      have hφ_def : CommRingCat.ofHom φ = e.hom ≫ (D.toScheme.residueFieldCongr hy).inv ≫
          D.toScheme.descResidueField (Scheme.stalkClosedPointTo y.toHom) := rfl
      rw [hφ_def, e.inv_hom_id_assoc]
    rw [hcomp_hom, Spec.map_comp, Category.assoc,
      show (D.toScheme.residueFieldCongr hy).inv = (D.toScheme.residueFieldCongr hy.symm).hom from rfl,
      D.toScheme.residueFieldCongr_fromSpecResidueField hy.symm]
    exact hfac.symm
  let instAlg_y : Algebra Ω y.field := φ.toAlgebra
  have hext := @_root_.SimplyBranched.CurveCover.isEtale_and_isSimplyBranched_extension
    Ω _ C D π Ω y.field _ _ _ _ instAlg_y y₀.toHom
  have hy_gp : (⟨y.field, Spec.map (CommRingCat.ofHom (@algebraMap Ω y.field _ _ instAlg_y)) ≫
      y₀.toHom⟩ : GeomPoint D.toScheme) = y :=
    congrArg (fun h : Spec (.of y.field) ⟶ D.toScheme =>
      (⟨y.field, h⟩ : GeomPoint D.toScheme)) hfac_b
  dsimp only at hext
  rw [← hy_gp]
  exact ⟨hext.1.symm, hext.2.symm⟩

/-- For a DVR `R` over a field `Ω` with uniformizer `ϖ` and `Ω ≃ R / (ϖ)`, the `Ω`-vector space
`R ⧸ Ideal.span {ϖ ^ e}` has dimension `e`. -/
theorem finrank_quot_pow_uniformizer_eq {Ω R : Type u} [Field Ω] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra Ω R] {ϖ : R} (hϖ : Irreducible ϖ)
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Ω R)))
    (e : ℕ) :
    Module.finrank Ω (R ⧸ Ideal.span {ϖ ^ e}) = e := by
  by_cases he0 : e = 0
  · subst he0
    have htop : Ideal.span {(ϖ : R) ^ 0} = ⊤ := by simp
    rw [htop]
    have instSub : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  let I : Ideal R := Ideal.span {ϖ ^ e}
  let v : Fin e → (R ⧸ I) := fun i => Ideal.Quotient.mk I (ϖ ^ (i : ℕ))
  have hstep : ∀ r : R, ∃ c : Ω, ∃ s : R, r = algebraMap Ω R c + ϖ * s := by
    intro r
    obtain ⟨c_res, hc_res⟩ := hres (IsLocalRing.residue R r)
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c_res
    have hdiff0 : IsLocalRing.residue R (r - algebraMap Ω R c) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hc_res.symm
    have hmem : r - algebraMap Ω R c ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.residue_eq_zero_iff _).mp hdiff0
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.mem_span_singleton] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨c, s, by linear_combination hs⟩
  have hspan : ⊤ ≤ Submodule.span Ω (Set.range v) := by
    intro q _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hrep : ∀ k : ℕ, k ≤ e → ∀ x : R, ∃ (c : Fin k → Ω) (s : R),
        x = (∑ i : Fin k, algebraMap Ω R (c i) * ϖ ^ (i : ℕ)) + ϖ ^ k * s := by
      intro k
      induction k with
      | zero => intro _ x; exact ⟨Fin.elim0, x, by simp⟩
      | succ k ih =>
        intro hk x
        obtain ⟨c₀, s₀, hx⟩ := hstep x
        obtain ⟨c', s', hs₀⟩ := ih (Nat.le_of_succ_le hk) s₀
        refine ⟨Fin.cons c₀ c', s', ?_⟩
        rw [hx, hs₀, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ]
        have hsum_eq : (∑ i : Fin k, ϖ * (algebraMap Ω R (c' i) * ϖ ^ (i : ℕ))) =
            ∑ i : Fin k, algebraMap Ω R (c' i) * ϖ ^ (i.1 + 1) :=
          Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
        rw [mul_add, Finset.mul_sum, hsum_eq]
        simp only [pow_zero, mul_one, Fin.val_zero]
        ring
    obtain ⟨c, s, hr⟩ := hrep e le_rfl r
    have hmk : Ideal.Quotient.mk I r = ∑ i : Fin e, c i • v i := by
      have hs_mem : ϖ ^ e * s ∈ I := Ideal.mul_mem_right s I (Ideal.subset_span rfl)
      have hsub : r - ∑ i : Fin e, algebraMap Ω R (c i) * ϖ ^ (i : ℕ) = ϖ ^ e * s := by
        rw [hr]; ring
      have heq_q : Ideal.Quotient.mk I r =
          Ideal.Quotient.mk I (∑ i : Fin e, algebraMap Ω R (c i) * ϖ ^ (i : ℕ)) :=
        Ideal.Quotient.eq.mpr (hsub ▸ hs_mem)
      rw [heq_q, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change Ideal.Quotient.mk I (algebraMap Ω R (c i) * ϖ ^ (i : ℕ)) =
        c i • Ideal.Quotient.mk I (ϖ ^ (i : ℕ))
      rw [Algebra.smul_def]
      rfl
    rw [hmk]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ i : Fin e, algebraMap Ω R (c i) * ϖ ^ (i : ℕ)) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hc
      rw [map_mul]
      exact (Algebra.smul_def (c i) (v i)).symm
    rw [Ideal.mem_span_singleton] at hmem
    have hzero : ∀ k : ℕ, ∀ (hk : k < e), c ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        obtain ⟨q, hq⟩ := hmem
        have hk_sum : (∑ i : Fin e, algebraMap Ω R (c i) * ϖ ^ (i : ℕ)) =
            ϖ ^ k * (algebraMap Ω R (c ⟨k, hk⟩) +
              ϖ * ∑ i ∈ Finset.univ.filter (fun i : Fin e => k < i.1),
                algebraMap Ω R (c i) * ϖ ^ (i.1 - (k + 1))) := by
          have hsplit : (∑ i : Fin e, algebraMap Ω R (c i) * ϖ ^ (i : ℕ)) =
              (∑ i ∈ Finset.univ.filter (fun i : Fin e => (i : ℕ) < k),
                algebraMap Ω R (c i) * ϖ ^ (i : ℕ)) +
              algebraMap Ω R (c ⟨k, hk⟩) * ϖ ^ k +
              ∑ i ∈ Finset.univ.filter (fun i : Fin e => k < (i : ℕ)),
                algebraMap Ω R (c i) * ϖ ^ (i : ℕ) := by
            have hd1 : Finset.univ.filter (fun i : Fin e => (i : ℕ) ≤ k) =
                Finset.univ.filter (fun i : Fin e => (i : ℕ) < k) ∪ {⟨k, hk⟩} := by
              ext i; simp [Fin.ext_iff, Nat.le_iff_lt_or_eq, or_comm]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin e => (i : ℕ) ≤ k)]
            congr 1
            · rw [hd1, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
                Finset.sum_singleton]
            · congr 1; ext i; simp [not_le]
          have hzero_lt : (∑ i ∈ Finset.univ.filter (fun i : Fin e => (i : ℕ) < k),
              algebraMap Ω R (c i) * ϖ ^ (i : ℕ)) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [Finset.mem_filter] at hi
              rw [show c i = c ⟨i.1, i.2⟩ from rfl, ih i.1 hi.2 i.2, map_zero, zero_mul]
          rw [hsplit, hzero_lt, zero_add]
          have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin e => k < (i : ℕ)),
              algebraMap Ω R (c i) * ϖ ^ (i : ℕ)) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin e => k < (i : ℕ)),
                ϖ ^ k * (ϖ * (algebraMap Ω R (c i) * ϖ ^ (i.1 - (k + 1)))) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi
            have hexp : k + 1 + (i.1 - (k + 1)) = i.1 := Nat.add_sub_of_le hi.2
            calc algebraMap Ω R (c i) * ϖ ^ (i : ℕ)
                = algebraMap Ω R (c i) * (ϖ ^ (k + 1) * ϖ ^ (i.1 - (k + 1))) := by
                    rw [← pow_add, hexp]
              _ = ϖ ^ k * (ϖ * (algebraMap Ω R (c i) * ϖ ^ (i.1 - (k + 1)))) := by
                    rw [pow_succ]; ring
          rw [htail, ← Finset.mul_sum, ← Finset.mul_sum,
            mul_comm (algebraMap Ω R (c ⟨k, hk⟩)) (ϖ ^ k), ← mul_add]
        have hpe : ϖ ^ e = ϖ ^ k * ϖ ^ (e - k) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
        rw [hk_sum, hpe, mul_assoc] at hq
        have hcancel := mul_left_cancel₀ (pow_ne_zero k hϖ.ne_zero) hq
        have hdvd_sum : ϖ ∣ algebraMap Ω R (c ⟨k, hk⟩) +
            ϖ * ∑ i ∈ Finset.univ.filter (fun i : Fin e => k < i.1),
              algebraMap Ω R (c i) * ϖ ^ (i.1 - (k + 1)) := by
          rw [hcancel]
          obtain ⟨m, hm⟩ : ∃ m, e - k = m + 1 := ⟨e - k - 1, by omega⟩
          rw [hm, pow_succ', mul_assoc]
          exact dvd_mul_right _ _
        have hdvd_c : ϖ ∣ algebraMap Ω R (c ⟨k, hk⟩) :=
          (dvd_add_left (dvd_mul_right _ _)).mp hdvd_sum
        by_contra hc_ne
        exact hϖ.not_isUnit (isUnit_of_dvd_unit hdvd_c ((IsUnit.mk0 _ hc_ne).map _))
    intro i
    exact hzero i.1 i.2
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli (top_le_iff.mp hspan).ge)).trans
    (Fintype.card_fin e)

/-- Helper: `π.toHom` sends `genericPoint C` to `genericPoint D`, so `b ≠ genericPoint D`
implies every preimage `a` satisfies `a ≠ genericPoint C`. -/
theorem curveCover_preimage_ne_genericPoint {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) {a : C.toScheme} (hb : π.toHom.base a ≠ genericPoint D.toScheme) :
    a ≠ genericPoint C.toScheme := by
  let instIrrC : IrreducibleSpace C.toScheme :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral C.toScheme (smoothCurve_isIntegral C)
  let instIrrD : IrreducibleSpace D.toScheme :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral D.toScheme (smoothCurve_isIntegral D)
  intro ha
  apply hb
  obtain ⟨c, hc⟩ := (inferInstance : Surjective π.toHom).1 (genericPoint D.toScheme)
  have hsp : genericPoint C.toScheme ⤳ c := @genericPoint_specializes C.toScheme _ _ instIrrC c
  have hspD : π.toHom.base a ⤳ genericPoint D.toScheme := by
    rw [ha, ← hc]
    exact hsp.map π.toHom.continuous
  have hmem : genericPoint D.toScheme ∈ closure {π.toHom.base a} :=
    specializes_iff_mem_closure.mp hspD
  have huniv : Set.univ ⊆ closure {π.toHom.base a} := by
    rw [← @genericPoint_closure D.toScheme _ _ instIrrD]
    exact isClosed_closure.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem)
  have hgp : IsGenericPoint (π.toHom.base a) Set.univ := by
    rw [IsGenericPoint, Set.eq_univ_iff_forall]
    exact fun y => huniv trivial
  exact hgp.eq (@genericPoint_spec D.toScheme _ _ instIrrD)

/-- A stalk map of a scheme morphism that is an isomorphism is bijective on underlying rings. -/
lemma stalkMap_bijective_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    [IsIso (f.stalkMap x)] : Function.Bijective (f.stalkMap x).hom :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)

/-- Transport `finrank_quot_pow_uniformizer_eq` across an `Ω`-algebra ring isomorphism `R_C ⧸ I ≃+* S`. -/
lemma finrank_eq_of_quot_pow_uniformizer_alg {Ω R_C S : Type u} [Field Ω] [CommRing R_C]
    [IsDomain R_C] [IsDiscreteValuationRing R_C] [Algebra Ω R_C] [CommRing S] [instAlgS : Algebra Ω S]
    {t : R_C} (ht : Irreducible t)
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Ω R_C)))
    (e : ℕ) {I_rd : Ideal R_C} (hI : I_rd = Ideal.span {t ^ e})
    (e_ring : (R_C ⧸ I_rd) ≃+* S)
    (hcomm : ∀ c : Ω, e_ring (Ideal.Quotient.mk I_rd (algebraMap Ω R_C c)) = algebraMap Ω S c) :
    Module.finrank Ω S = e := by
  let e_alg : (R_C ⧸ I_rd) ≃ₐ[Ω] S := { e_ring with commutes' := hcomm }
  let e_quot_alg : (R_C ⧸ Ideal.span {t ^ e}) ≃ₐ[Ω] (R_C ⧸ I_rd) :=
    Ideal.quotientEquivAlgOfEq Ω hI.symm
  rw [← (e_quot_alg.trans e_alg).toLinearEquiv.finrank_eq]
  exact finrank_quot_pow_uniformizer_eq ht hres e

/-- Over an algebraically closed field `Ω` of characteristic zero, at any closed point `a` of `C`
with image `b = π a` in `D`, let `e ≥ 1` be the valuation of a uniformizer of `𝒪_{D, b}` in
`𝒪_{C, a}`. Then `a ∈ R_π ↔ 2 ≤ e`, `UnramifiedAt (R_π ⟶ Spec Ω) r ↔ e = 2`, and the ramification
index at the unique point over `a` in the canonical geometric fibre over `b` is `e`. -/
theorem ramification_local_dichotomy {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {C D : SmoothCurve Ω} (π : CurveCover Ω C D)
    {a : C.toScheme} (ha : a ≠ genericPoint C.toScheme) :
    let b := π.toHom.base a
    have hb : b ≠ genericPoint D.toScheme := curveCover_map_ne_genericPoint π ha
    ∃ (e : ℕ) (_he1 : 1 ≤ e),
      (a ∈ (ramificationIdealOfHom π.toHom).supportSet ↔ 2 ≤ e) ∧
      (∀ r : (ramificationIdealOfHom π.toHom).subscheme,
        (ramificationIdealOfHom π.toHom).subschemeι.base r = a →
        (UnramifiedAt ((ramificationIdealOfHom π.toHom).subschemeι ≫ C.str) r ↔ e = 2)) ∧
      (∀ a_pt : π.fibrePts (canonicalClosedGeomPoint D hb),
        (pullback.fst π.toHom (canonicalClosedGeomPoint D hb).toHom).base a_pt = a →
        π.ramificationIdx (canonicalClosedGeomPoint D hb) a_pt = e) := by
  intro b hb
  let R_D := D.toScheme.presheaf.stalk b
  let R_C := C.toScheme.presheaf.stalk a
  let instAlg_DC : Algebra R_D R_C := schemeStalkAlgebra π.toHom a
  have instDVR_D : IsDiscreteValuationRing R_D := isDiscreteValuationRing_stalk_of_ne_genericPoint D hb
  have instDVR_C : IsDiscreteValuationRing R_C := isDiscreteValuationRing_stalk_of_ne_genericPoint C ha
  let instAlg_ΩD : Algebra Ω R_D := smoothCurveStalkAlgebra D b
  let instAlg_ΩC : Algebra Ω R_C := smoothCurveStalkAlgebra C a
  have htower_stalk : IsScalarTower Ω R_D R_C := @smoothCurve_stalk_isScalarTower Ω _ C D π a
  have hflat : Module.Flat R_D R_C := AlgebraicGeometry.Flat.stalkMap π.toHom a
  have hinj_RD : Function.Injective (algebraMap R_D R_C) := by
    have hff : Module.FaithfullyFlat R_D R_C :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom R_D R_C _ _ _ _ _ hflat
        (inferInstance : IsLocalHom (π.toHom.stalkMap a).hom)
    exact @FaithfulSMul.algebraMap_injective R_D R_C _ _ _
      (@Module.FaithfullyFlat.faithfulSMul R_D R_C _ _ _ hff)
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible R_D
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R_C
  have hu_ne : algebraMap R_D R_C u ≠ 0 := fun h0 => hu.ne_zero (hinj_RD (h0.trans (map_zero _).symm))
  obtain ⟨e, w, hute⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hu_ne ht
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, mul_one] at hute
    have hum : u ∈ IsLocalRing.maximalIdeal R_D := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer u).mp hu]
      exact Ideal.subset_span rfl
    have hlocal : IsLocalHom (π.toHom.stalkMap a).hom := inferInstance
    have hu_unit0 : IsUnit u := hlocal.map_nonunit u (hute ▸ w.isUnit)
    exact IsLocalRing.notMem_maximalIdeal.mpr hu_unit0 hum
  have hres_alg_eq : ∀ (E : SmoothCurve Ω) (x : E.toScheme) (c : Ω),
      IsLocalRing.residue (E.toScheme.presheaf.stalk x)
        ((smoothCurveStalkAlgebra E x).algebraMap c) =
      (smoothCurveResidueFieldAlgebra E x).algebraMap c := by
    intro E x c
    have happ : E.str.appLE ⊤ ⊤ le_top = E.str.appTop :=
      Scheme.Hom.appLE_eq_app E.str
    change (E.toScheme.residue x).hom
      (((Scheme.ΓSpecIso (.of Ω)).inv ≫ E.str.appLE ⊤ ⊤ le_top ≫
        E.toScheme.presheaf.Γgerm x).hom c) =
      ((Scheme.ΓSpecIso (.of Ω)).inv ≫ E.str.appTop ≫ E.toScheme.Γevaluation x).hom c
    rw [happ]
    rfl
  have hresD : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Ω R_D)) := by
    let instAlg_resD := smoothCurveResidueFieldAlgebra D b
    have hbij := algebraMap_bijective_residueField_of_isAlgClosed D hb
    intro z
    obtain ⟨c, hc⟩ := hbij.2 z
    refine ⟨IsLocalRing.residue Ω c, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    exact (hres_alg_eq D b c).trans hc
  have hresC : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Ω R_C)) := by
    let instAlg_resC := smoothCurveResidueFieldAlgebra C a
    have hbij := algebraMap_bijective_residueField_of_isAlgClosed C ha
    intro z
    obtain ⟨c, hc⟩ := hbij.2 z
    refine ⟨IsLocalRing.residue Ω c, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    exact (hres_alg_eq C a c).trans hc
  obtain ⟨eD⟩ := smoothCurve_stalk_kaehlerEquivSelf D b
  obtain ⟨eC⟩ := smoothCurve_stalk_kaehlerEquivSelf C a
  have hu_unit : IsUnit (eD (KaehlerDifferential.D Ω R_D u)) :=
    isUnit_kaehlerDifferential_uniformizer hu hresD eD
  have ht_unit : IsUnit (eC (KaehlerDifferential.D Ω R_C t)) :=
    isUnit_kaehlerDifferential_uniformizer ht hresC eC
  let α : R_C →ₗ[R_C] Ω[R_C ⁄ Ω] :=
    (KaehlerDifferential.mapBaseChange Ω R_D R_C).comp
      ((TensorProduct.AlgebraTensorModule.rid R_D R_C R_C).symm.trans
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_C _) eD.symm)).toLinearMap
  let φ : R_C →ₗ[R_C] R_C := eC.toLinearMap.comp α
  let x₀ := eC (KaehlerDifferential.D Ω R_C t)
  let factor : R_C := (e : R_C) * (w : R_C) * x₀ + t * eC (KaehlerDifferential.D Ω R_C (w : R_C))
  have hfactor_unit : IsUnit factor := by
    apply (IsLocalRing.notMem_maximalIdeal).mp
    intro hmem
    have htm : t * eC (KaehlerDifferential.D Ω R_C (w : R_C)) ∈ IsLocalRing.maximalIdeal R_C := by
      have ht_mem : t ∈ IsLocalRing.maximalIdeal R_C := by
        rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht]
        exact Ideal.subset_span rfl
      exact Ideal.mul_mem_right _ _ ht_mem
    have hunit_mem : (e : R_C) * (w : R_C) * x₀ ∈ IsLocalRing.maximalIdeal R_C := by
      simpa [factor] using (IsLocalRing.maximalIdeal R_C).sub_mem hmem htm
    have he_ne : (e : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he_unit : IsUnit (e : R_C) := by
      simpa using ((IsUnit.mk0 (e : Ω) he_ne).map (algebraMap Ω R_C))
    have hprod_unit : IsUnit ((e : R_C) * (w : R_C) * x₀) :=
      (he_unit.mul w.isUnit).mul ht_unit
    exact IsLocalRing.notMem_maximalIdeal.mpr hprod_unit hunit_mem
  have hφ1 : φ 1 = (algebraMap R_D R_C ((hu_unit.unit⁻¹ : R_Dˣ) : R_D) * factor) * t ^ (e - 1) := by
    have heD1 : eD.symm 1 = ((hu_unit.unit⁻¹ : R_Dˣ) : R_D) • KaehlerDifferential.D Ω R_D u := by
      apply eD.injective
      rw [eD.apply_symm_apply, LinearEquiv.map_smul, smul_eq_mul]
      calc (1 : R_D) = ((hu_unit.unit⁻¹ * hu_unit.unit : R_Dˣ) : R_D) := by
            rw [inv_mul_cancel, Units.val_one]
        _ = ((hu_unit.unit⁻¹ : R_Dˣ) : R_D) * (hu_unit.unit : R_D) := rfl
        _ = ((hu_unit.unit⁻¹ : R_Dˣ) : R_D) * eD (KaehlerDifferential.D Ω R_D u) :=
            congrArg (((hu_unit.unit⁻¹ : R_Dˣ) : R_D) * ·) hu_unit.unit_spec
    have hα1 : α 1 = algebraMap R_D R_C ((hu_unit.unit⁻¹ : R_Dˣ) : R_D) •
        KaehlerDifferential.D Ω R_C (algebraMap R_D R_C u) := by
      dsimp only [α]
      change KaehlerDifferential.mapBaseChange Ω R_D R_C (1 ⊗ₜ[R_D] eD.symm 1) = _
      have hsm1 : (1 : R_C) ⊗ₜ[R_D]
          (((hu_unit.unit⁻¹ : R_Dˣ) : R_D) • KaehlerDifferential.D Ω R_D u) =
          (algebraMap R_D R_C ((hu_unit.unit⁻¹ : R_Dˣ) : R_D)) •
            ((1 : R_C) ⊗ₜ[R_D] KaehlerDifferential.D Ω R_D u) := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      rw [heD1, hsm1, LinearMap.map_smul, KaehlerDifferential.mapBaseChange_tmul,
        one_smul, KaehlerDifferential.map_D]
    have hD_ute : KaehlerDifferential.D Ω R_C (algebraMap R_D R_C u) =
        t ^ (e - 1) • (((e : R_C) * (w : R_C)) • KaehlerDifferential.D Ω R_C t +
          t • KaehlerDifferential.D Ω R_C (w : R_C)) := by
      rw [hute, Derivation.leibniz, Derivation.leibniz_pow]
      have hpow_split : t ^ e = t ^ (e - 1) * t := by
        calc t ^ e = t ^ (e - 1 + 1) := by rw [Nat.sub_add_cancel he1]
          _ = t ^ (e - 1) * t := pow_succ t (e - 1)
      have h1 : (w : R_C) • ((e : ℕ) • t ^ (e - 1) • KaehlerDifferential.D Ω R_C t) =
          t ^ (e - 1) • (((e : R_C) * (w : R_C)) • KaehlerDifferential.D Ω R_C t) := by
        rw [← Nat.cast_smul_eq_nsmul R_C, smul_smul, smul_smul, ← mul_smul]
        congr 1; ring
      have h2 : t ^ e • KaehlerDifferential.D Ω R_C (w : R_C) =
          t ^ (e - 1) • (t • KaehlerDifferential.D Ω R_C (w : R_C)) := by
        rw [hpow_split, mul_smul]
      rw [h1, h2, ← smul_add]
    dsimp only [φ]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hα1, hD_ute, LinearEquiv.map_smul,
      LinearEquiv.map_smul, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hsm : ((e : R_C) * (w : R_C)) • KaehlerDifferential.D Ω R_C t =
        ((e : R_C) * (w : R_C)) • KaehlerDifferential.D Ω R_C t := rfl
    change algebraMap R_D R_C ((hu_unit.unit⁻¹ : R_Dˣ) : R_D) *
        (t ^ (e - 1) * (((e : R_C) * (w : R_C)) * x₀ + t * eC (KaehlerDifferential.D Ω R_C (w : R_C)))) =
      (algebraMap R_D R_C ((hu_unit.unit⁻¹ : R_Dˣ) : R_D) * factor) * t ^ (e - 1)
    dsimp only [factor]
    ring
  have hunit_coeff : IsUnit (algebraMap R_D R_C ((hu_unit.unit⁻¹ : R_Dˣ) : R_D) * factor) :=
    ((hu_unit.unit⁻¹).isUnit.map (algebraMap R_D R_C)).mul hfactor_unit
  let ψ : R_C →ₗ[R_C] Ω[R_C ⁄ R_D] :=
    (KaehlerDifferential.map Ω R_D R_C R_C).comp eC.symm.toLinearMap
  have hψ_surj : Function.Surjective ψ := by
    have h1 : Function.Surjective (KaehlerDifferential.map Ω R_D R_C R_C) :=
      KaehlerDifferential.map_surjective Ω R_D R_C
    exact h1.comp eC.symm.surjective
  have hψ_ker : LinearMap.ker ψ = (Ideal.span {t ^ (e - 1)} : Submodule R_C R_C) := by
    rw [LinearMap.ker_comp]
    have hker_eq_range : LinearMap.ker (KaehlerDifferential.map Ω R_D R_C R_C) =
        LinearMap.range (KaehlerDifferential.mapBaseChange Ω R_D R_C) :=
      Submodule.ext fun z => KaehlerDifferential.exact_mapBaseChange_map Ω R_D R_C z
    have hrange : LinearMap.range (KaehlerDifferential.mapBaseChange Ω R_D R_C) =
        LinearMap.range α := by
      dsimp only [α]
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [hker_eq_range, hrange]
    ext z
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearMap.mem_range,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      have hzr : z = r * φ 1 := by
        calc z = eC (eC.symm z) := (eC.apply_symm_apply z).symm
          _ = eC (α r) := congrArg eC hr.symm
          _ = φ r := rfl
          _ = φ (r • 1) := by simp
          _ = r * φ 1 := by rw [φ.map_smul, smul_eq_mul]
      rw [hzr, hφ1]
      exact ⟨r * (algebraMap R_D R_C ((hu_unit.unit⁻¹ : R_Dˣ) : R_D) * factor), by ring⟩
    · rintro ⟨r, rfl⟩
      refine ⟨r * ((hunit_coeff.unit⁻¹ : R_Cˣ) : R_C), ?_⟩
      apply eC.injective
      rw [eC.apply_symm_apply]
      have hinv : ((hunit_coeff.unit⁻¹ : R_Cˣ) : R_C) * ((hunit_coeff.unit : R_Cˣ) : R_C) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc eC (α (r * ((hunit_coeff.unit⁻¹ : R_Cˣ) : R_C))) =
            φ ((r * ((hunit_coeff.unit⁻¹ : R_Cˣ) : R_C)) • 1) := by simp [φ]
        _ = (r * ((hunit_coeff.unit⁻¹ : R_Cˣ) : R_C)) * φ 1 := by
            rw [φ.map_smul, smul_eq_mul]
        _ = (r * ((hunit_coeff.unit⁻¹ : R_Cˣ) : R_C)) *
              (((hunit_coeff.unit : R_Cˣ) : R_C) * t ^ (e - 1)) := by rw [hφ1]; congr 2
        _ = r * (((hunit_coeff.unit⁻¹ : R_Cˣ) : R_C) * ((hunit_coeff.unit : R_Cˣ) : R_C)) *
              t ^ (e - 1) := by ring
        _ = t ^ (e - 1) * r := by rw [hinv, mul_one, mul_comm]
  let eΩ_quot : Ω[R_C ⁄ R_D] ≃ₗ[R_C] (R_C ⧸ Ideal.span {t ^ (e - 1)}) :=
    (ψ.quotKerEquivOfSurjective hψ_surj).symm.trans (Submodule.quotEquivOfEq _ _ hψ_ker)
  obtain ⟨U_S, V', W', haW', -, hWV', g, -, -, ⟨eQuotW⟩, hg_ideal⟩ :=
    exists_chart_ramificationIdeal_eq_span
      ({ toHom := π.toHom
         «over» := π.over
         finite := π.finite
         flat := π.flat
         lfp := π.lfp
         deg := π.deg
         deg_pos := π.deg_pos
         finrank_eq := π.finrank_eq } :
        RelativeCurveCover (Spec (.of Ω)) C.toRelativeSmoothCurve D.toRelativeSmoothCurve) a
  let V : D.toScheme.affineOpens := ⟨V'.1, V'.2⟩
  let W : C.toScheme.affineOpens := ⟨W'.1, W'.2⟩
  have haW : a ∈ (W : C.toScheme.Opens) := haW'
  have hWV : (W : C.toScheme.Opens) ≤ π.toHom ⁻¹ᵁ (V : D.toScheme.Opens) := hWV'
  let instAlg_W : Algebra Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) := algebraAppLE π.toHom hWV
  let instAlg_WD : Algebra Γ(D.toScheme, V.1) R_D :=
    D.toScheme.presheaf.algebra_section_stalk ⟨b, hWV haW⟩
  let instAlg_WC : Algebra Γ(C.toScheme, W.1) R_C :=
    C.toScheme.presheaf.algebra_section_stalk ⟨a, haW⟩
  let instAlg_WRC : Algebra Γ(D.toScheme, V.1) R_C :=
    ((algebraMap R_D R_C).comp (algebraMap Γ(D.toScheme, V.1) R_D)).toAlgebra
  have ht1 : IsScalarTower Γ(D.toScheme, V.1) R_D R_C := .of_algebraMap_eq fun _ => rfl
  have ht2 : IsScalarTower Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) R_C := .of_algebraMap_eq fun d => by
    change (π.toHom.stalkMap a).hom (D.toScheme.presheaf.germ V.1 _ _ d) =
      C.toScheme.presheaf.germ W.1 _ _ ((π.toHom.appLE V.1 W.1 hWV).hom d)
    exact (appLE_germ_apply π.toHom V.1 W.1 hWV a haW d).symm
  let pV := V.2.primeIdealOf ⟨b, hWV haW⟩
  let pW := W.2.primeIdealOf ⟨a, haW⟩
  let locD : IsLocalization pV.asIdeal.primeCompl R_D := V.2.isLocalization_stalk ⟨b, hWV haW⟩
  let locC : IsLocalization pW.asIdeal.primeCompl R_C := W.2.isLocalization_stalk ⟨a, haW⟩
  let eLoc : R_C ⊗[Γ(C.toScheme, W.1)] Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)] ≃ₗ[R_C]
      Ω[R_C ⁄ R_D] := @localizationKaehlerQuotient Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) R_D R_C
    _ _ _ _ instAlg_W instAlg_WD instAlg_WC instAlg_WRC instAlg_DC ht1 ht2
    pV.asIdeal.primeCompl locD pW.asIdeal.primeCompl locC
  have hft_cov : Algebra.FiniteType Γ(D.toScheme, V.1) Γ(C.toScheme, W.1) :=
    (RingHom.finiteType_algebraMap).mp (π.toHom.finiteType_appLE V.2 W.2 hWV)
  have hfinK : Module.Finite Γ(C.toScheme, W.1) Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)] :=
    KaehlerDifferential.finite _ _
  have hfinK' : Module.Finite R_C Ω[R_C ⁄ R_D] := Module.Finite.equiv eLoc
  let g' : Γ(C.toScheme, W.1) := g
  let eQuotW' : Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)] ≃ₗ[Γ(C.toScheme, W.1)]
      (Γ(C.toScheme, W.1) ⧸ Ideal.span {g'}) := eQuotW
  have hideal_map : ((ramificationIdealOfHom π.toHom).ideal W).map
      (C.toScheme.presheaf.germ W.1 a haW).hom = Ideal.span {t ^ (e - 1)} := by
    change (ramificationIdealOfHom π.toHom).ideal W = Ideal.span {g'} at hg_ideal
    rw [hg_ideal]
    have hbc0 : Ideal.map (algebraMap Γ(C.toScheme, W.1) R_C)
        (_root_.fittingIdeal (M := Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)]) 0) =
        _root_.fittingIdeal (M := TensorProduct Γ(C.toScheme, W.1) R_C Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)]) 0 :=
      ((fittingIdeal_basic_properties.{u, u, u, u} (R := Γ(C.toScheme, W.1)) (M := Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)])).2.2.1 R_C 0).symm
    have hfw : _root_.fittingIdeal (M := Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)]) 0 = Ideal.span {g'} := by
      rw [fittingIdeal_eq_of_linearEquiv_int eQuotW' 0]
      exact (fittingIdeal_basic_properties.{u, u, u, u} (R := Γ(C.toScheme, W.1)) (M := Γ(C.toScheme, W.1) ⧸ Ideal.span {g'})).2.2.2.2.2.2.2 (Ideal.span {g'})
    rw [← hfw]
    change Ideal.map (algebraMap Γ(C.toScheme, W.1) R_C)
      (_root_.fittingIdeal (M := Ω[Γ(C.toScheme, W.1) ⁄ Γ(D.toScheme, V.1)]) 0) = _
    rw [hbc0, fittingIdeal_eq_of_linearEquiv_int eLoc 0, fittingIdeal_eq_of_linearEquiv_int eΩ_quot 0]
    exact (fittingIdeal_basic_properties.{u, u, u, u} (R := R_C)
      (M := R_C ⧸ Ideal.span {t ^ (e - 1)})).2.2.2.2.2.2.2 (Ideal.span {t ^ (e - 1)})
  have hsupp_iff : a ∈ (ramificationIdealOfHom π.toHom).supportSet ↔ 2 ≤ e := by
    have hloc_iff : a ∈ (ramificationIdealOfHom π.toHom).supportSet ↔
        (ramificationIdealOfHom π.toHom).ideal W ≤ pW.asIdeal := by
      have hW_aff : IsAffineOpen W.1 := W.2
      have hz_iff : ∀ I : Ideal Γ(C.toScheme, W.1),
          a ∈ C.toScheme.zeroLocus (I : Set Γ(C.toScheme, W.1)) ↔ I ≤ pW.asIdeal := fun I => by
        rw [Scheme.mem_zeroLocus_iff]
        refine ⟨fun h f hf => ?_, fun h f hf ha_f => ?_⟩
        · have hpre : (pW : Spec Γ(C.toScheme, W.1)) ∉
              hW_aff.fromSpec ⁻¹ᵁ C.toScheme.basicOpen f := by
            intro hm
            change hW_aff.fromSpec.base (hW_aff.primeIdealOf ⟨a, haW⟩) ∈ C.toScheme.basicOpen f at hm
            rw [hW_aff.fromSpec_primeIdealOf ⟨a, haW⟩] at hm
            exact h f hf hm
          rw [hW_aff.fromSpec_preimage_basicOpen] at hpre
          change (pW : PrimeSpectrum Γ(C.toScheme, W.1)) ∉ PrimeSpectrum.basicOpen f at hpre
          simpa [PrimeSpectrum.mem_basicOpen] using hpre
        · have hpre : (pW : Spec Γ(C.toScheme, W.1)) ∈
              hW_aff.fromSpec ⁻¹ᵁ C.toScheme.basicOpen f := by
            change hW_aff.fromSpec.base (hW_aff.primeIdealOf ⟨a, haW⟩) ∈ C.toScheme.basicOpen f
            rw [hW_aff.fromSpec_primeIdealOf ⟨a, haW⟩]
            exact ha_f
          rw [hW_aff.fromSpec_preimage_basicOpen] at hpre
          change (pW : PrimeSpectrum Γ(C.toScheme, W.1)) ∈ PrimeSpectrum.basicOpen f at hpre
          rw [PrimeSpectrum.mem_basicOpen] at hpre
          exact hpre (h hf)
      constructor
      · intro hm
        exact (hz_iff _).mp ((Scheme.IdealSheafData.supportSet_subset_zeroLocus _ W) hm)
      · intro hle
        exact (Scheme.IdealSheafData.zeroLocus_inter_subset_supportSet _ W) ⟨(hz_iff _).mpr hle, haW⟩
    rw [hloc_iff]
    have hmap_ne_top : ((ramificationIdealOfHom π.toHom).ideal W ≤ pW.asIdeal) ↔
        ((ramificationIdealOfHom π.toHom).ideal W).map
          (C.toScheme.presheaf.germ W.1 a haW).hom ≠ ⊤ := by
      have hmax : (pW.asIdeal.map (C.toScheme.presheaf.germ W.1 a haW).hom) =
          IsLocalRing.maximalIdeal R_C :=
        @IsLocalization.AtPrime.map_eq_maximalIdeal Γ(C.toScheme, W.1) _ pW.asIdeal _ R_C _
          instAlg_WC locC _
      constructor
      · intro hle htop
        have hsub : Ideal.map (C.toScheme.presheaf.germ W.1 a haW).hom pW.asIdeal = ⊤ :=
          top_le_iff.mp (htop ▸ Ideal.map_mono hle)
        have hbot : IsLocalRing.maximalIdeal R_C = ⊤ := hmax ▸ hsub
        exact (IsLocalRing.maximalIdeal.isMaximal R_C).ne_top hbot
      · intro hne_top x hx
        by_contra hx_not
        have hunit : IsUnit (C.toScheme.presheaf.germ W.1 a haW x) :=
          @IsLocalization.map_units Γ(C.toScheme, W.1) _ pW.asIdeal.primeCompl R_C _
            instAlg_WC locC ⟨x, hx_not⟩
        let u_germ : R_Cˣ := hunit.unit
        have hu_spec : (u_germ : R_C) = C.toScheme.presheaf.germ W.1 a haW x := hunit.unit_spec
        have hmul := Ideal.mul_mem_left _ ((u_germ⁻¹ : R_Cˣ) : R_C)
          (Ideal.mem_map_of_mem (C.toScheme.presheaf.germ W.1 a haW).hom hx)
        change ((u_germ⁻¹ : R_Cˣ) : R_C) * C.toScheme.presheaf.germ W.1 a haW x ∈ _ at hmul
        rw [← hu_spec, show ((u_germ⁻¹ : R_Cˣ) : R_C) * (u_germ : R_C) = 1 from
          by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]] at hmul
        exact hne_top ((Ideal.eq_top_iff_one _).mpr hmul)
    rw [hmap_ne_top, hideal_map, ne_eq, Ideal.span_singleton_eq_top]
    constructor
    · intro hnot
      by_contra hlt
      have he_eq : e = 1 := by omega
      apply hnot
      rw [he_eq, Nat.sub_self, pow_zero]
      exact isUnit_one
    · intro h2 hunit
      have hpow : t ^ (e - 1) = t * t ^ (e - 2) := by
        calc t ^ (e - 1) = t ^ (1 + (e - 2)) := by congr 1; omega
          _ = t * t ^ (e - 2) := by rw [pow_add, pow_one]
      rw [hpow] at hunit
      exact ht.not_isUnit (isUnit_of_mul_isUnit_left hunit)
  refine ⟨e, he1, hsupp_iff, ?_, ?_⟩
  · intro r hr
    have ha_supp : a ∈ (ramificationIdealOfHom π.toHom).supportSet := by
      change a ∈ ((ramificationIdealOfHom π.toHom).support : Set C.toScheme)
      rw [← Scheme.IdealSheafData.range_subschemeι, ← hr]
      exact Set.mem_range_self r
    have he2 : 2 ≤ e := hsupp_iff.mp ha_supp
    let R_id := ramificationIdealOfHom π.toHom
    have hsurj_ker := subschemeι_stalk_surjective_ker R_id W r (hr.symm ▸ haW)
    have hr_W : R_id.subschemeι.base r ∈ W.1 := hr.symm ▸ haW
    let R_sub := R_id.subscheme
    let R_stalk := R_sub.presheaf.stalk r
    let hiso := (C.toScheme.presheaf.stalkCongr (.of_eq hr)).inv
    let φ_sub : R_C →+* R_stalk := (hiso ≫ R_id.subschemeι.stalkMap r).hom
    have hφ_surj : Function.Surjective φ_sub :=
      hsurj_ker.1.comp (ConcreteCategory.bijective_of_isIso hiso).2
    have hker_sub : RingHom.ker φ_sub = Ideal.span {t ^ (e - 1)} := by
      have hcongr : RingHom.ker (R_id.subschemeι.stalkMap r).hom =
          Ideal.map (C.toScheme.presheaf.germ W.1 _ hr_W).hom (R_id.ideal W) :=
        hsurj_ker.2
      have hgerm_hom : C.toScheme.presheaf.germ W.1 a haW ≫ hiso =
          C.toScheme.presheaf.germ W.1 _ hr_W := by
        dsimp only [hiso]
        rw [TopCat.Presheaf.stalkCongr_inv]
        exact TopCat.Presheaf.germ_stalkSpecializes C.toScheme.presheaf haW (Specializes.of_eq hr)
      have hgerm : ∀ g0 : Γ(C.toScheme, W.1),
          hiso.hom (C.toScheme.presheaf.germ W.1 a haW g0) =
            C.toScheme.presheaf.germ W.1 _ hr_W g0 := fun g0 =>
        congrArg (fun k : Γ(C.toScheme, W.1) ⟶ _ => k.hom g0) hgerm_hom
      have hiso_map : Ideal.map hiso.hom
          (Ideal.map (C.toScheme.presheaf.germ W.1 a haW).hom (R_id.ideal W)) =
          Ideal.map (C.toScheme.presheaf.germ W.1 _ hr_W).hom (R_id.ideal W) := by
        rw [Ideal.map_map]
        congr 1
        ext g0
        exact hgerm g0
      rw [← hideal_map]
      ext x
      simp only [φ_sub, RingHom.mem_ker, CommRingCat.hom_comp, RingHom.comp_apply]
      rw [← RingHom.mem_ker, hcongr, ← hiso_map]
      let e_iso : R_C ≃+* C.toScheme.presheaf.stalk (R_id.subschemeι.base r) :=
        RingEquiv.ofBijective hiso.hom (ConcreteCategory.bijective_of_isIso hiso)
      change e_iso x ∈ Ideal.map e_iso.toRingHom
          (Ideal.map (C.toScheme.presheaf.germ W.1 a haW).hom (R_id.ideal W)) ↔
        x ∈ Ideal.map (C.toScheme.presheaf.germ W.1 a haW).hom (R_id.ideal W)
      rw [Ideal.mem_map_iff_of_surjective e_iso.toRingHom e_iso.surjective]
      refine ⟨?_, fun hx => ⟨_, hx, rfl⟩⟩
      rintro ⟨y, hy, hyx⟩
      exact e_iso.injective hyx ▸ hy
    let instAlg_Ω_Rstalk : Algebra Ω R_stalk := (φ_sub.comp (algebraMap Ω R_C)).toAlgebra
    let q_spec := (Spec (.of Ω)).presheaf.germ ⊤ ((R_id.subschemeι ≫ C.str).base r)
      (Opens.mem_top _)
    let e_base := (Scheme.ΓSpecIso (.of Ω)).inv ≫ q_spec
    have he_base_iso : IsIso e_base := by
      let hp_iso : ∀ p : Spec (.of Ω),
          IsIso ((Scheme.ΓSpecIso (.of Ω)).inv ≫
            (Spec (.of Ω)).presheaf.germ ⊤ p (Opens.mem_top p)) := by
        intro p
        let p_cl : Spec (.of Ω) := IsLocalRing.closedPoint Ω
        obtain rfl : p = p_cl := Subsingleton.elim _ _
        rw [← AlgebraicGeometry.ΓSpecIso_hom_stalkClosedPointIso_inv, ← Category.assoc,
          Iso.inv_hom_id, Category.id_comp]
        infer_instance
      exact hp_iso _
    have he_base_fu : e_base.hom.FormallyUnramified :=
      RingHom.FormallyUnramified.of_surjective (ConcreteCategory.bijective_of_isIso e_base).2
    have hcomp_stalk : e_base ≫ (R_id.subschemeι ≫ C.str).stalkMap r =
        ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
          C.toScheme.presheaf.germ ⊤ a (Opens.mem_top a)) ≫
          (hiso ≫ R_id.subschemeι.stalkMap r) := by
      rw [Scheme.Hom.stalkMap_comp]; dsimp only [e_base, q_spec, hiso]
      change ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (Spec (.of Ω)).presheaf.germ ⊤ (C.str.base (R_id.subschemeι.base r)) _) ≫
        C.str.stalkMap (R_id.subschemeι.base r) ≫ R_id.subschemeι.stalkMap r = _
      have hgerm_s : C.toScheme.presheaf.germ ⊤ (R_id.subschemeι.base r) (Opens.mem_top _) =
          C.toScheme.presheaf.germ ⊤ a (Opens.mem_top a) ≫ (C.toScheme.presheaf.stalkCongr (.of_eq hr)).inv := by
        rw [TopCat.Presheaf.stalkCongr_inv]
        exact (TopCat.Presheaf.germ_stalkSpecializes C.toScheme.presheaf
          (Opens.mem_top a) (Specializes.of_eq hr)).symm
      rw [← Category.assoc, Category.assoc (Scheme.ΓSpecIso (.of Ω)).inv,
        ← appLE_germ C.str ⊤ ⊤ le_top (R_id.subschemeι.base r) (Opens.mem_top _), hgerm_s]
      simp only [Category.assoc]
    have h_alg_stalk_eq : (@algebraMap Ω R_stalk _ _ instAlg_Ω_Rstalk) =
        ((R_id.subschemeι ≫ C.str).stalkMap r).hom.comp e_base.hom := by
      have h1 : (@algebraMap Ω R_stalk _ _ instAlg_Ω_Rstalk) =
          (((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
            C.toScheme.presheaf.germ ⊤ a (Opens.mem_top a)) ≫
            (hiso ≫ R_id.subschemeι.stalkMap r)).hom := rfl
      rw [h1, ← hcomp_stalk]
      rfl
    have hur_iff : UnramifiedAt (R_id.subschemeι ≫ C.str) r ↔
        Algebra.FormallyUnramified Ω R_stalk := by
      rw [AlgebraicGeometry.unramifiedAt_iff_formallyUnramified_stalkMap,
        ← @RingHom.formallyUnramified_algebraMap Ω R_stalk _ _ instAlg_Ω_Rstalk, h_alg_stalk_eq]
      exact ⟨fun h => RingHom.FormallyUnramified.comp he_base_fu h,
        fun h => RingHom.FormallyUnramified.of_comp h⟩
    rw [hur_iff]
    constructor
    · intro hfu
      have he_base_eft : e_base.hom.EssFiniteType :=
        (RingHom.FiniteType.of_surjective _
          (ConcreteCategory.bijective_of_isIso e_base).2).essFiniteType
      have hstalk_eft : ((R_id.subschemeι ≫ C.str).stalkMap r).hom.EssFiniteType :=
        AlgebraicGeometry.LocallyOfFiniteType.stalkMap (R_id.subschemeι ≫ C.str) r
      have hess : Algebra.EssFiniteType Ω R_stalk := by
        rw [← @RingHom.essFiniteType_algebraMap Ω R_stalk _ _ instAlg_Ω_Rstalk, h_alg_stalk_eq]
        exact he_base_eft.comp hstalk_eft
      have hbij : Function.Bijective (@algebraMap Ω R_stalk _ _ instAlg_Ω_Rstalk) :=
        @Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing Ω R_stalk _ _
          instAlg_Ω_Rstalk hfu hess _ _
      let e_Ω : Ω ≃+* R_stalk := RingEquiv.ofBijective _ hbij
      have hpow0 : φ_sub t ^ (e - 1) = 0 := by
        rw [← map_pow, ← RingHom.mem_ker, hker_sub]
        exact Ideal.subset_span rfl
      have ht0 : φ_sub t = 0 := by
        apply e_Ω.symm.injective
        rw [map_zero]
        exact eq_zero_of_pow_eq_zero (n := e - 1) (by rw [← map_pow, hpow0, map_zero])
      have ht_ker : t ∈ Ideal.span {t ^ (e - 1)} := by
        rw [← hker_sub, RingHom.mem_ker]
        exact ht0
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ht_ker
      have hexp : t ^ (e - 1) = t * t ^ (e - 2) := by
        rw [show e - 1 = 1 + (e - 2) by omega, pow_add, pow_one]
      rw [hexp, mul_assoc] at hc
      have h1 : 1 = t ^ (e - 2) * c := mul_left_cancel₀ ht.ne_zero (by simpa using hc)
      have hu_pow : IsUnit (t ^ (e - 2)) := isUnit_iff_exists_inv.mpr ⟨c, h1.symm⟩
      by_contra hne2
      have hexp2 : t ^ (e - 2) = t * t ^ (e - 3) := by
        rw [show e - 2 = 1 + (e - 3) by omega, pow_add, pow_one]
      rw [hexp2] at hu_pow
      exact ht.not_isUnit (isUnit_of_mul_isUnit_left hu_pow)
    · intro he2
      have he1' : e - 1 = 1 := by omega
      have hker_max : RingHom.ker φ_sub = IsLocalRing.maximalIdeal R_C := by
        rw [hker_sub, he1', pow_one,
          (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht]
      let e_quot : (R_C ⧸ RingHom.ker φ_sub) ≃+* R_stalk :=
        RingHom.quotientKerEquivOfSurjective hφ_surj
      let e_res : C.toScheme.residueField a ≃+* R_stalk :=
        (Ideal.quotEquivOfEq hker_max.symm).trans e_quot
      have hcomp_res : (@algebraMap Ω R_stalk _ _ instAlg_Ω_Rstalk) =
          e_res.toRingHom.comp
            (@algebraMap Ω (C.toScheme.residueField a) _ _ (smoothCurveResidueFieldAlgebra C a)) := by
        ext c
        change φ_sub ((smoothCurveStalkAlgebra C a).algebraMap c) =
          e_res ((smoothCurveResidueFieldAlgebra C a).algebraMap c)
        rw [← hres_alg_eq C a c]
        change φ_sub _ = e_quot (Ideal.quotEquivOfEq hker_max.symm
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R_C)
            ((smoothCurveStalkAlgebra C a).algebraMap c)))
        rw [Ideal.quotEquivOfEq_mk]
        exact (RingHom.quotientKerEquivOfSurjective_apply_mk hφ_surj _).symm
      have hbij : Function.Bijective (@algebraMap Ω R_stalk _ _ instAlg_Ω_Rstalk) := by
        rw [hcomp_res]
        exact e_res.bijective.comp (algebraMap_bijective_residueField_of_isAlgClosed C ha)
      rw [← @RingHom.formallyUnramified_algebraMap Ω R_stalk _ _ instAlg_Ω_Rstalk]
      exact RingHom.FormallyUnramified.of_surjective hbij.2
  · intro a_pt ha_pt
    let y₀ := canonicalClosedGeomPoint D hb
    obtain ⟨⟨e₀, hy₀_fac⟩, hy₀_str⟩ := (canonicalClosedGeomPointHom D hb).2
    let q := D.toScheme.fromSpecResidueField b
    let iso_spec : Spec (.of y₀.field) ≅ Spec (D.toScheme.residueField b) :=
      Scheme.Spec.mapIso e₀.symm.op
    have hpb_fib : IsPullback (pullback.snd π.toHom y₀.toHom ≫ iso_spec.hom)
        (pullback.fst π.toHom y₀.toHom) q π.toHom := by
      refine (IsPullback.of_hasPullback π.toHom y₀.toHom).flip.of_iso
        (Iso.refl _) iso_spec (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) ?_ (by simp)
      change (canonicalClosedGeomPointHom D hb).1 =
        Spec.map e₀.inv ≫ D.toScheme.fromSpecResidueField b
      exact hy₀_fac
    let iso_fib : pullback π.toHom y₀.toHom ≅ pullback q π.toHom := hpb_fib.isoPullback
    let x_s : ↥(pullback q π.toHom) := iso_fib.hom.base a_pt
    have hx_s : (pullback.snd q π.toHom).base x_s = a := by
      change (iso_fib.hom ≫ pullback.snd q π.toHom).base a_pt = a
      rw [hpb_fib.isoPullback_hom_snd]
      exact ha_pt
    obtain ⟨e_stalk, he_stalk⟩ :=
      (stalk_fibre_equiv_quot_maximalIdeal π.toHom (s := b) rfl).2 x_s hx_s
    let I_rd := (IsLocalRing.maximalIdeal R_D).map (π.toHom.stalkMap a).hom
    have hI_eq : I_rd = Ideal.span {t ^ e} := by
      dsimp only [I_rd]
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer u).mp hu, Ideal.map_span,
        Set.image_singleton]
      change Ideal.span {algebraMap R_D R_C u} = Ideal.span {t ^ e}
      rw [hute, Ideal.span_singleton_eq_span_singleton]
      exact ⟨w⁻¹, by rw [mul_comm (w : R_C), mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
    let instAlg_fib := geomFibreStalkAlgebra π.toHom y₀ a_pt
    have h_stalk_iso : IsIso (iso_fib.hom.stalkMap a_pt) :=
      ((AlgebraicGeometry.isIso_iff_isIso_stalkMap iso_fib.hom).mp inferInstance).2 a_pt
    have hI_stalk : I_rd = (IsLocalRing.maximalIdeal (D.toScheme.presheaf.stalk b)).map
        ((D.toScheme.presheaf.stalkCongr (.of_eq (Eq.symm rfl))).hom ≫ π.toHom.stalkMap a).hom := by
      dsimp only [I_rd]
      rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
    let e_ring : (R_C ⧸ I_rd) ≃+* (geomFibre π.toHom y₀).presheaf.stalk a_pt :=
      (Ideal.quotEquivOfEq hI_stalk).trans
        (e_stalk.symm.trans (RingEquiv.ofBijective (iso_fib.hom.stalkMap a_pt).hom
          (@stalkMap_bijective_of_isIso _ _ iso_fib.hom a_pt h_stalk_iso)))
    have hcomm_ring : ∀ c : Ω,
        e_ring (Ideal.Quotient.mk I_rd (algebraMap Ω R_C c)) =
          (@algebraMap Ω _ _ _ instAlg_fib c) := by
      intro c
      have hmk := congrArg e_stalk.symm (he_stalk (algebraMap Ω R_C c))
      rw [e_stalk.symm_apply_apply] at hmk
      change (iso_fib.hom.stalkMap a_pt).hom
          (e_stalk.symm ((Ideal.quotEquivOfEq hI_stalk) (Ideal.Quotient.mk I_rd (algebraMap Ω R_C c)))) =
        (@algebraMap Ω _ _ _ instAlg_fib c)
      rw [Ideal.quotEquivOfEq_mk, ← hmk]
      have hcond_str :
          (pullback.snd π.toHom y₀.toHom : pullback π.toHom y₀.toHom ⟶ Spec (.of Ω)) =
            pullback.fst π.toHom y₀.toHom ≫ C.str := by
        let s_pb : pullback π.toHom y₀.toHom ⟶ Spec (.of Ω) := pullback.snd π.toHom y₀.toHom
        let y_hom : Spec (.of Ω) ⟶ D.toScheme := y₀.toHom
        have h1 : s_pb ≫ y_hom = pullback.fst π.toHom y₀.toHom ≫ π.toHom := pullback.condition.symm
        have h2 : y_hom ≫ D.str = 𝟙 (Spec (.of Ω)) := hy₀_str
        calc s_pb = s_pb ≫ 𝟙 (Spec (.of Ω)) := (Category.comp_id s_pb).symm
          _ = s_pb ≫ (y_hom ≫ D.str) := congrArg (s_pb ≫ ·) h2.symm
          _ = (s_pb ≫ y_hom) ≫ D.str := (Category.assoc s_pb y_hom D.str).symm
          _ = (pullback.fst π.toHom y₀.toHom ≫ π.toHom) ≫ D.str := congrArg (· ≫ D.str) h1
          _ = pullback.fst π.toHom y₀.toHom ≫ (π.toHom ≫ D.str) := Category.assoc _ _ _
          _ = pullback.fst π.toHom y₀.toHom ≫ C.str := congrArg (_ ≫ ·) π.over
      have hfst_fac : pullback.fst π.toHom y₀.toHom = iso_fib.hom ≫ pullback.snd q π.toHom :=
        hpb_fib.isoPullback_hom_snd.symm
      have happ_cond :
          @Scheme.Hom.appTop (pullback π.toHom y₀.toHom) (Spec (.of Ω))
            (pullback.snd π.toHom y₀.toHom : pullback π.toHom y₀.toHom ⟶ Spec (.of Ω)) =
          C.str.appTop ≫ (pullback.fst π.toHom y₀.toHom).appTop :=
        (congrArg (fun f : pullback π.toHom y₀.toHom ⟶ Spec (.of Ω) =>
          @Scheme.Hom.appTop (pullback π.toHom y₀.toHom) (Spec (.of Ω)) f) hcond_str).trans
          (Scheme.Hom.comp_appTop (pullback.fst π.toHom y₀.toHom) C.str)
      let a_pb : ↥(pullback π.toHom y₀.toHom) := a_pt
      have hgerm_iso : iso_fib.hom.appTop ≫
          (pullback π.toHom y₀.toHom).presheaf.germ ⊤ a_pb (Opens.mem_top a_pb) =
          (pullback q π.toHom).presheaf.germ ⊤ x_s (Opens.mem_top x_s) ≫
            iso_fib.hom.stalkMap a_pb :=
        (iso_fib.hom.germ_stalkMap ⊤ a_pb (Opens.mem_top a_pb)).symm
      have hgerm_snd : (pullback.snd q π.toHom).appTop ≫
          (pullback q π.toHom).presheaf.germ ⊤ x_s (Opens.mem_top x_s) =
          C.toScheme.presheaf.germ ⊤ ((pullback.snd q π.toHom).base x_s) (Opens.mem_top _) ≫
            (pullback.snd q π.toHom).stalkMap x_s :=
        ((pullback.snd q π.toHom).germ_stalkMap ⊤ x_s (Opens.mem_top x_s)).symm
      have hgerm_a : C.toScheme.presheaf.germ ⊤ ((pullback.snd q π.toHom).base x_s) (Opens.mem_top _) =
          C.toScheme.presheaf.germ ⊤ a (Opens.mem_top a) ≫ (C.toScheme.presheaf.stalkCongr (.of_eq hx_s)).inv := by
        rw [TopCat.Presheaf.stalkCongr_inv]
        exact (TopCat.Presheaf.germ_stalkSpecializes C.toScheme.presheaf
          (Opens.mem_top a) (Specializes.of_eq hx_s)).symm
      have hmap_eq : (Scheme.ΓSpecIso (.of Ω)).inv ≫
          (@Scheme.Hom.appTop (pullback π.toHom y₀.toHom) (Spec (.of Ω))
            (pullback.snd π.toHom y₀.toHom : pullback π.toHom y₀.toHom ⟶ Spec (.of Ω))) ≫
          (pullback π.toHom y₀.toHom).presheaf.germ ⊤ a_pb (Opens.mem_top a_pb) =
          ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫
            C.toScheme.presheaf.germ ⊤ a (Opens.mem_top a)) ≫
            ((C.toScheme.presheaf.stalkCongr (.of_eq hx_s)).inv ≫ (pullback.snd q π.toHom).stalkMap x_s) ≫
            iso_fib.hom.stalkMap a_pb := by
        calc (Scheme.ΓSpecIso (.of Ω)).inv ≫
              (@Scheme.Hom.appTop (pullback π.toHom y₀.toHom) (Spec (.of Ω))
                (pullback.snd π.toHom y₀.toHom : pullback π.toHom y₀.toHom ⟶ Spec (.of Ω))) ≫
              (pullback π.toHom y₀.toHom).presheaf.germ ⊤ a_pb (Opens.mem_top a_pb)
            = (Scheme.ΓSpecIso (.of Ω)).inv ≫
                (C.str.appTop ≫ (pullback.fst π.toHom y₀.toHom).appTop) ≫
                (pullback π.toHom y₀.toHom).presheaf.germ ⊤ a_pb (Opens.mem_top a_pb) := by
              rw [happ_cond]
          _ = (Scheme.ΓSpecIso (.of Ω)).inv ≫
                (C.str.appTop ≫ ((pullback.snd q π.toHom).appTop ≫ iso_fib.hom.appTop)) ≫
                (pullback π.toHom y₀.toHom).presheaf.germ ⊤ a_pb (Opens.mem_top a_pb) := by
              rw [hfst_fac, Scheme.Hom.comp_appTop]
          _ = (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫ (pullback.snd q π.toHom).appTop ≫
                (iso_fib.hom.appTop ≫ (pullback π.toHom y₀.toHom).presheaf.germ ⊤ a_pb (Opens.mem_top a_pb)) := by
              simp only [Category.assoc]
          _ = (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫ (pullback.snd q π.toHom).appTop ≫
                ((pullback q π.toHom).presheaf.germ ⊤ x_s (Opens.mem_top x_s) ≫ iso_fib.hom.stalkMap a_pb) :=
              congrArg (fun f => (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫ (pullback.snd q π.toHom).appTop ≫ f) hgerm_iso
          _ = (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫
                ((pullback.snd q π.toHom).appTop ≫ (pullback q π.toHom).presheaf.germ ⊤ x_s (Opens.mem_top x_s)) ≫
                iso_fib.hom.stalkMap a_pb := by
              simp only [Category.assoc]
          _ = (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫
                (C.toScheme.presheaf.germ ⊤ ((pullback.snd q π.toHom).base x_s) (Opens.mem_top _) ≫
                  (pullback.snd q π.toHom).stalkMap x_s) ≫
                iso_fib.hom.stalkMap a_pb :=
              congrArg (fun f => (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫ f ≫ iso_fib.hom.stalkMap a_pb) hgerm_snd
          _ = (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫
                ((C.toScheme.presheaf.germ ⊤ a (Opens.mem_top a) ≫ (C.toScheme.presheaf.stalkCongr (.of_eq hx_s)).inv) ≫
                  (pullback.snd q π.toHom).stalkMap x_s) ≫
                iso_fib.hom.stalkMap a_pb :=
              congrArg (fun f => (Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫
                (f ≫ (pullback.snd q π.toHom).stalkMap x_s) ≫ iso_fib.hom.stalkMap a_pb) hgerm_a
          _ = ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫
                C.toScheme.presheaf.germ ⊤ a (Opens.mem_top a)) ≫
                ((C.toScheme.presheaf.stalkCongr (.of_eq hx_s)).inv ≫ (pullback.snd q π.toHom).stalkMap x_s) ≫
                iso_fib.hom.stalkMap a_pb := by
              simp only [Category.assoc]
      have h_alg_ΩC : (@algebraMap Ω R_C _ _ instAlg_ΩC c) =
          ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appTop ≫
            C.toScheme.presheaf.germ ⊤ a (Opens.mem_top a)).hom c := by
        have happ : C.str.appLE ⊤ ⊤ le_top = C.str.appTop := Scheme.Hom.appLE_eq_app C.str
        change ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
          C.toScheme.presheaf.germ ⊤ a (Opens.mem_top a)).hom c = _
        rw [happ]
      have h_alg_fib : (@algebraMap Ω _ _ _ instAlg_fib c) =
          ((Scheme.ΓSpecIso (.of Ω)).inv ≫
            (@Scheme.Hom.appTop (pullback π.toHom y₀.toHom) (Spec (.of Ω))
              (pullback.snd π.toHom y₀.toHom : pullback π.toHom y₀.toHom ⟶ Spec (.of Ω))) ≫
            (pullback π.toHom y₀.toHom).presheaf.germ ⊤ a_pb (Opens.mem_top a_pb)).hom c := rfl
      rw [h_alg_ΩC, h_alg_fib]
      exact (congrArg (fun φ : CommRingCat.of Ω ⟶ (pullback π.toHom y₀.toHom).presheaf.stalk a_pb => φ.hom c) hmap_eq).symm
    change @Module.finrank Ω ((geomFibre π.toHom y₀).presheaf.stalk a_pt) _ _ instAlg_fib.toModule = e
    exact @finrank_eq_of_quot_pow_uniformizer_alg Ω R_C
      ((geomFibre π.toHom y₀).presheaf.stalk a_pt) _ _ _ _ instAlg_ΩC _ instAlg_fib
      t ht hresC e I_rd hI_eq e_ring hcomm_ring
theorem residueFieldMap_bijective_of_isFinite_spec {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {R : Scheme.{u}} (p_R : R ⟶ Spec (.of Ω)) [IsFinite p_R] (r : R) :
    Function.Bijective
      (((Scheme.ΓSpecIso (.of Ω)).inv ≫ p_R.appTop ≫ R.presheaf.germ ⊤ r trivial ≫
        R.residue r).hom) := by
  have haff : IsAffine R := isAffine_of_isAffineHom p_R
  let instAlg : Algebra Ω Γ(R, ⊤) := ((Scheme.ΓSpecIso (.of Ω)).inv ≫ p_R.appTop).hom.toAlgebra
  have hfin : Module.Finite Ω Γ(R, ⊤) := by
    have hm : RingHom.Finite p_R.appTop.hom := p_R.finite_appTop
    exact RingHom.finite_algebraMap.mp
      (RingHom.Finite.comp hm (Scheme.ΓSpecIso (.of Ω)).symm.commRingCatIsoToRingEquiv.finite)
  have hfin_alg : Algebra.IsIntegral Ω Γ(R, ⊤) := Algebra.IsIntegral.of_finite Ω Γ(R, ⊤)
  let instAlgR : Algebra Ω (R.residueField r) :=
    (((Scheme.ΓSpecIso (.of Ω)).inv ≫ p_R.appTop ≫ R.presheaf.germ ⊤ r trivial ≫
      R.residue r).hom).toAlgebra
  have hint_res : Algebra.IsIntegral Ω (R.residueField r) := ⟨fun x => by
    let haff_top := isAffineOpen_top R
    let pr := haff_top.primeIdealOf ⟨r, trivial⟩
    have hcomap_bot : pr.asIdeal.comap (algebraMap Ω Γ(R, ⊤)) = ⊥ :=
      (Ideal.eq_bot_or_top (pr.asIdeal.comap (algebraMap Ω Γ(R, ⊤)))).resolve_right
        (pr.isPrime.comap (algebraMap Ω Γ(R, ⊤))).ne_top
    have hmax : pr.asIdeal.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap Ω Γ(R, ⊤)) hfin_alg.isIntegral
        pr.asIdeal (hcomap_bot ▸ Ideal.bot_isMaximal)
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective x
    let instAlg_loc : Algebra Γ(R, ⊤) (R.presheaf.stalk r) :=
      R.presheaf.algebra_section_stalk (⟨r, trivial⟩ : (⊤ : R.Opens))
    let hloc_r : IsLocalization.AtPrime (R.presheaf.stalk r) pr.asIdeal :=
      haff_top.isLocalization_stalk ⟨r, trivial⟩
    obtain ⟨⟨a, u⟩, hy_eq⟩ :=
      @IsLocalization.mk'_surjective Γ(R, ⊤) _ pr.asIdeal.primeCompl (R.presheaf.stalk r) _
        instAlg_loc hloc_r y
    have hcoprime : Ideal.span {u.1} ⊔ pr.asIdeal = ⊤ := by
      by_contra hne
      have hle := hmax.eq_of_le hne le_sup_right
      exact u.2 (hle.symm.le (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton u.1))))
    have h1_sup : (1 : Γ(R, ⊤)) ∈ Ideal.span {u.1} ⊔ pr.asIdeal := by
      rw [hcoprime]
      trivial
    obtain ⟨w_u, hw_u, c_p, hc_p, hlin⟩ := Submodule.mem_sup.mp h1_sup
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hw_u
    have hdiff_mem : u.1 * v - 1 ∈ pr.asIdeal := by
      have heq : u.1 * v - 1 = -c_p := by linear_combination -hv + hlin
      exact heq ▸ pr.asIdeal.neg_mem hc_p
    have hr_top : r ∈ (⊤ : R.Opens) := Opens.mem_top r
    have hu_res : (R.residue r).hom (R.presheaf.germ ⊤ r hr_top (u.1 * v)) = 1 := by
      have hsub1 : (R.residue r).hom (R.presheaf.germ ⊤ r hr_top (u.1 * v - 1)) = 0 := by
        change IsLocalRing.residue (R.presheaf.stalk r) (R.presheaf.germ ⊤ r hr_top (u.1 * v - 1)) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        have hmap_max : pr.asIdeal.map (algebraMap Γ(R, ⊤) (R.presheaf.stalk r)) =
            IsLocalRing.maximalIdeal (R.presheaf.stalk r) :=
          IsLocalization.AtPrime.map_eq_maximalIdeal pr.asIdeal (R.presheaf.stalk r)
        rw [← hmap_max]
        exact Ideal.mem_map_of_mem _ hdiff_mem
      rwa [map_sub, map_sub, map_one, map_one, sub_eq_zero] at hsub1
    have hmul_y : (R.residue r).hom (R.presheaf.germ ⊤ r hr_top (a * v)) = x := by
      have hspec : algebraMap Γ(R, ⊤) (R.presheaf.stalk r) u.1 * y =
          algebraMap Γ(R, ⊤) (R.presheaf.stalk r) a := by
        rw [← hy_eq, IsLocalization.mk'_spec']
      have hres_spec := congrArg (fun z => (R.residue r).hom z *
          (R.residue r).hom (R.presheaf.germ ⊤ r hr_top v)) hspec
      simp only [RingHom.map_mul] at hres_spec
      change (R.residue r).hom (R.presheaf.germ ⊤ r hr_top u.1) * (R.residue r).hom y *
          (R.residue r).hom (R.presheaf.germ ⊤ r hr_top v) =
        (R.residue r).hom (R.presheaf.germ ⊤ r hr_top a) *
          (R.residue r).hom (R.presheaf.germ ⊤ r hr_top v) at hres_spec
      have hres_mul : (R.residue r).hom (R.presheaf.germ ⊤ r hr_top (u.1 * v)) *
          (R.residue r).hom y =
          (R.residue r).hom (R.presheaf.germ ⊤ r hr_top (a * v)) := by
        calc (R.residue r).hom (R.presheaf.germ ⊤ r hr_top (u.1 * v)) * (R.residue r).hom y
            = (R.residue r).hom (R.presheaf.germ ⊤ r hr_top u.1) *
                (R.residue r).hom (R.presheaf.germ ⊤ r hr_top v) * (R.residue r).hom y := by
              rw [map_mul, map_mul]
          _ = (R.residue r).hom (R.presheaf.germ ⊤ r hr_top u.1) * (R.residue r).hom y *
                (R.residue r).hom (R.presheaf.germ ⊤ r hr_top v) := by ring
          _ = (R.residue r).hom (R.presheaf.germ ⊤ r hr_top a) *
                (R.residue r).hom (R.presheaf.germ ⊤ r hr_top v) := hres_spec
          _ = (R.residue r).hom (R.presheaf.germ ⊤ r hr_top (a * v)) := by
              rw [← map_mul, ← map_mul]
      rw [hu_res, one_mul] at hres_mul
      exact hres_mul.symm.trans hy
    rw [← hmul_y]
    let φ_eval : Γ(R, ⊤) →ₐ[Ω] R.residueField r :=
      { toRingHom := (R.evaluation ⊤ r hr_top).hom
        commutes' := fun _ => rfl }
    exact (hfin_alg.isIntegral (a * v)).map φ_eval⟩
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- Over an algebraically closed field `Ω`, if `R` is finite over `Spec Ω` and `π_R : R ⟶ D`
intertwines `p_R : R ⟶ Spec Ω` and `dStr : D ⟶ Spec Ω`, then any `z : R ×_D R` with equal
projections `(fst z = snd z)` lies in the range of `pullback.diagonal π_R`. -/
theorem mem_range_diagonal_of_fst_eq_snd {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {R D : Scheme.{u}} (p_R : R ⟶ Spec (.of Ω)) (dStr : D ⟶ Spec (.of Ω)) [IsFinite p_R]
    (π_R : R ⟶ D) (hcomm : π_R ≫ dStr = p_R) {z : ↥(pullback π_R π_R)}
    (hz : (pullback.fst π_R π_R).base z = (pullback.snd π_R π_R).base z) :
    z ∈ Set.range (pullback.diagonal π_R).base := by
  let r := (pullback.fst π_R π_R).base z
  let b := π_R.base r
  obtain ⟨_, ⟨V, hV, rfl⟩, hbV, -⟩ :=
    D.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ b) isOpen_univ
  have hrV : r ∈ π_R ⁻¹ᵁ V := hbV
  obtain ⟨_, ⟨W_R, hWR, rfl⟩, hrW, hWV⟩ :=
    R.isBasis_affineOpens.exists_subset_of_mem_open hrV (π_R ⁻¹ᵁ V).2
  have hWR' : IsAffineOpen W_R := hWR
  have instAff_V : IsAffine (V : Scheme.{u}) := hV
  have instAff_WR : IsAffine (W_R : Scheme.{u}) := hWR'
  let P_W : (pullback π_R π_R).Opens :=
    (pullback.fst π_R π_R) ⁻¹ᵁ W_R ⊓ (pullback.snd π_R π_R) ⁻¹ᵁ W_R
  have hPW_aff : IsAffineOpen P_W :=
    IsAffine.of_isPullback (Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback π_R π_R)
      hWV hWV (UY := P_W) rfl)
  have hzPW : z ∈ P_W := ⟨hrW, by change (pullback.snd π_R π_R).base z ∈ W_R; rw [← hz]; exact hrW⟩
  have hpush : IsPushout (π_R.appLE V W_R hWV) (π_R.appLE V W_R hWV)
      ((pullback.fst π_R π_R).appLE W_R P_W inf_le_left)
      ((pullback.snd π_R π_R).appLE W_R P_W inf_le_right) :=
    ((AlgebraicGeometry.isIso_pushoutSection_iff (IsPullback.of_hasPullback π_R π_R)
      hWV hWV rfl).mp
      (AlgebraicGeometry.isIso_pushoutSection_of_isAffineOpen (IsPullback.of_hasPullback π_R π_R)
        hWV hWV rfl hV hWR hWR))
  let δ := pullback.diagonal π_R
  have hr_diag : W_R ≤ δ ⁻¹ᵁ P_W := fun x hx =>
    ⟨by change (δ ≫ pullback.fst π_R π_R).base x ∈ W_R; simpa [δ] using hx,
     by change (δ ≫ pullback.snd π_R π_R).base x ∈ W_R; simpa [δ] using hx⟩
  let P := pullback π_R π_R
  let κ_z := P.residueField z
  let κ_r := R.residueField r
  let Ω_to_r : CommRingCat.of Ω ⟶ κ_r :=
    (Scheme.ΓSpecIso (.of Ω)).inv ≫ p_R.appTop ≫ R.presheaf.germ ⊤ r (Opens.mem_top r) ≫ R.residue r
  have hbij_r : Function.Bijective Ω_to_r.hom := residueFieldMap_bijective_of_isFinite_spec p_R r
  let e_r : CommRingCat.of Ω ≅ κ_r :=
    (RingEquiv.ofBijective Ω_to_r.hom hbij_r).toCommRingCatIso
  let Ω_to_z : CommRingCat.of Ω ⟶ κ_z :=
    (Scheme.ΓSpecIso (.of Ω)).inv ≫ p_R.appTop ≫
      (pullback.fst π_R π_R).appTop ≫ P.presheaf.germ ⊤ z (Opens.mem_top z) ≫ P.residue z
  let φ₁ : Γ(P, P_W) ⟶ κ_z := P.evaluation P_W z hzPW
  let φ₂ : Γ(P, P_W) ⟶ κ_z :=
    δ.appLE P_W W_R hr_diag ≫ R.evaluation W_R r hrW ≫ e_r.inv ≫ Ω_to_z
  have hφ_eq : φ₁ = φ₂ := by
    have happ_id : ∀ (g : R ⟶ R) (hg : W_R ≤ g ⁻¹ᵁ W_R), g = 𝟙 R → g.appLE W_R W_R hg = 𝟙 _ := by
      intro g hg h
      subst h
      exact (Scheme.Hom.appLE_eq_app (𝟙 R) (U := W_R)).trans (Scheme.Hom.id_app W_R)
    apply hpush.hom_ext
    · rw [← Category.assoc]
      have hl : (pullback.fst π_R π_R).appLE W_R P_W inf_le_left ≫ δ.appLE P_W W_R hr_diag = 𝟙 _ := by
        rw [Scheme.Hom.appLE_comp_appLE]
        exact happ_id (δ ≫ pullback.fst π_R π_R) _ (pullback.diagonal_fst π_R)
      rw [hl, Category.id_comp]
      have hcomm1 : (pullback.fst π_R π_R).appLE W_R P_W inf_le_left ≫ P.evaluation P_W z hzPW =
          R.evaluation W_R r hrW ≫ (pullback.fst π_R π_R).residueFieldMap z := by
        rw [← P.germ_residue, ← Category.assoc,
          appLE_germ (pullback.fst π_R π_R) W_R P_W inf_le_left z hzPW,
          Category.assoc, ← Scheme.residue_residueFieldMap]
        rfl
      have hΩ_fst : Ω_to_r ≫ (pullback.fst π_R π_R).residueFieldMap z = Ω_to_z := by
        dsimp only [Ω_to_r, Ω_to_z]
        simp only [Category.assoc]
        congr 1; congr 1
        rw [Scheme.residue_residueFieldMap, ← Category.assoc (R.presheaf.germ ⊤ r _),
          (pullback.fst π_R π_R).germ_stalkMap ⊤ z (Opens.mem_top z)]
        rfl
      rw [hcomm1, ← hΩ_fst, ← Category.assoc e_r.inv, show e_r.inv ≫ Ω_to_r = 𝟙 κ_r from e_r.inv_hom_id,
        Category.id_comp]
    · rw [← Category.assoc]
      have hr : (pullback.snd π_R π_R).appLE W_R P_W inf_le_right ≫ δ.appLE P_W W_R hr_diag = 𝟙 _ := by
        rw [Scheme.Hom.appLE_comp_appLE]
        exact happ_id (δ ≫ pullback.snd π_R π_R) _ (pullback.diagonal_snd π_R)
      rw [hr, Category.id_comp]
      have hcomm2 : (pullback.snd π_R π_R).appLE W_R P_W inf_le_right ≫ P.evaluation P_W z hzPW =
          R.evaluation W_R r hrW ≫ (R.residueFieldCongr hz).hom ≫
            (pullback.snd π_R π_R).residueFieldMap z := by
        rw [← P.germ_residue, ← Category.assoc,
          appLE_germ (pullback.snd π_R π_R) W_R P_W inf_le_right z hzPW,
          Category.assoc, ← Scheme.residue_residueFieldMap]
        have hz_snd : (pullback.snd π_R π_R).base z ∈ W_R := by rw [← hz]; exact hrW
        have hgerm_s : R.presheaf.germ W_R r hrW ≫ (R.presheaf.stalkCongr (.of_eq hz)).hom =
            R.presheaf.germ W_R ((pullback.snd π_R π_R).base z) hz_snd := by
          rw [TopCat.Presheaf.stalkCongr_hom]
          exact TopCat.Presheaf.germ_stalkSpecializes R.presheaf hrW (Specializes.of_eq hz.symm)
        change (R.presheaf.germ W_R ((pullback.snd π_R π_R).base z) hz_snd ≫ R.residue _) ≫
            (pullback.snd π_R π_R).residueFieldMap z =
          (R.presheaf.germ W_R r hrW ≫ R.residue r) ≫ (R.residueFieldCongr hz).hom ≫ (pullback.snd π_R π_R).residueFieldMap z
        rw [← hgerm_s, Category.assoc (R.presheaf.germ W_R r hrW), ← R.residue_residueFieldCongr hz]
        simp only [Category.assoc]
        rfl
      have hΩ_snd : Ω_to_r ≫ (R.residueFieldCongr hz).hom ≫ (pullback.snd π_R π_R).residueFieldMap z = Ω_to_z := by
        dsimp only [Ω_to_r, Ω_to_z]; simp only [Category.assoc]
        have hp_top : p_R.appTop ≫ (pullback.snd π_R π_R).appTop = p_R.appTop ≫ (pullback.fst π_R π_R).appTop := by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]; congr 1
          rw [← hcomm, ← Category.assoc, ← pullback.condition, Category.assoc]
        have hgerm_top : R.presheaf.germ ⊤ r (Opens.mem_top r) ≫ (R.presheaf.stalkCongr (.of_eq hz)).hom =
            R.presheaf.germ ⊤ ((pullback.snd π_R π_R).base z) (Opens.mem_top _) := by
          rw [TopCat.Presheaf.stalkCongr_hom]
          exact TopCat.Presheaf.germ_stalkSpecializes R.presheaf (Opens.mem_top r)
            (Specializes.of_eq hz.symm)
        rw [← Category.assoc (R.residue r), R.residue_residueFieldCongr hz,
          Category.assoc (R.presheaf.stalkCongr (.of_eq hz)).hom, Scheme.residue_residueFieldMap,
          ← Category.assoc (R.presheaf.germ ⊤ r (Opens.mem_top r)), hgerm_top,
          ← Category.assoc (R.presheaf.germ ⊤ _ (Opens.mem_top _)), (pullback.snd π_R π_R).germ_stalkMap ⊤ z (Opens.mem_top z)]
        change (Scheme.ΓSpecIso (.of Ω)).inv ≫ (p_R.appTop ≫ (pullback.snd π_R π_R).appTop) ≫
            P.presheaf.germ ⊤ z (Opens.mem_top z) ≫ P.residue z = _
        rw [hp_top]; simp [Category.assoc]
      rw [hcomm2, ← hΩ_snd, ← Category.assoc e_r.inv, show e_r.inv ≫ Ω_to_r = 𝟙 κ_r from e_r.inv_hom_id,
        Category.id_comp]
  let q_z := hPW_aff.primeIdealOf ⟨z, hzPW⟩
  let p_r := hWR'.primeIdealOf ⟨r, hrW⟩
  have hpid : q_z = PrimeSpectrum.comap (δ.appLE P_W W_R hr_diag).hom p_r := by
    apply PrimeSpectrum.ext
    ext x
    change x ∈ q_z.asIdeal ↔ (δ.appLE P_W W_R hr_diag).hom x ∈ p_r.asIdeal
    have hx_q : x ∈ q_z.asIdeal ↔ φ₁.hom x = 0 := by
      change _ ↔ P.evaluation P_W z hzPW x = 0
      rw [P.evaluation_eq_zero_iff_notMem_basicOpen z hzPW x]
      have hmem_pre : (q_z : Spec Γ(P, P_W)) ∈ hPW_aff.fromSpec ⁻¹ᵁ P.basicOpen x ↔
          z ∈ P.basicOpen x := by
        change hPW_aff.fromSpec.base (hPW_aff.primeIdealOf ⟨z, hzPW⟩) ∈ P.basicOpen x ↔
          z ∈ P.basicOpen x
        rw [hPW_aff.fromSpec_primeIdealOf ⟨z, hzPW⟩]
      rw [← hmem_pre, hPW_aff.fromSpec_preimage_basicOpen]
      change x ∈ q_z.asIdeal ↔ (q_z : PrimeSpectrum Γ(P, P_W)) ∉ PrimeSpectrum.basicOpen x
      simp [PrimeSpectrum.mem_basicOpen]
    have hx_p : (δ.appLE P_W W_R hr_diag).hom x ∈ p_r.asIdeal ↔
        (δ.appLE P_W W_R hr_diag ≫ R.evaluation W_R r hrW).hom x = 0 := by
      change _ ↔ R.evaluation W_R r hrW ((δ.appLE P_W W_R hr_diag).hom x) = 0
      rw [R.evaluation_eq_zero_iff_notMem_basicOpen r hrW _]
      have hmem_pre : (p_r : Spec Γ(R, W_R)) ∈
          hWR'.fromSpec ⁻¹ᵁ R.basicOpen ((δ.appLE P_W W_R hr_diag).hom x) ↔
          r ∈ R.basicOpen ((δ.appLE P_W W_R hr_diag).hom x) := by
        change hWR'.fromSpec.base (hWR'.primeIdealOf ⟨r, hrW⟩) ∈ R.basicOpen _ ↔
          r ∈ R.basicOpen _
        rw [hWR'.fromSpec_primeIdealOf ⟨r, hrW⟩]
      rw [← hmem_pre, hWR'.fromSpec_preimage_basicOpen]
      change (δ.appLE P_W W_R hr_diag).hom x ∈ p_r.asIdeal ↔
        (p_r : PrimeSpectrum Γ(R, W_R)) ∉ PrimeSpectrum.basicOpen _
      simp [PrimeSpectrum.mem_basicOpen]
    rw [hx_q, hx_p, hφ_eq]
    dsimp only [φ₂]
    have hinj : Function.Injective (e_r.inv ≫ Ω_to_z).hom := RingHom.injective _
    rw [← Category.assoc (δ.appLE P_W W_R hr_diag), CommRingCat.hom_comp, RingHom.comp_apply]
    exact hinj.eq_iff' (map_zero _)
  have hfrom : hPW_aff.fromSpec q_z = δ.base (hWR'.fromSpec p_r) := by
    have hsp := AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec δ hPW_aff hWR' hr_diag
    rw [hpid]
    exact congrArg (fun k : Spec Γ(R, W_R) ⟶ P => k.base p_r) hsp
  rw [show z = ((⟨z, hzPW⟩ : P_W) : P) from rfl,
    ← hPW_aff.fromSpec_primeIdealOf ⟨z, hzPW⟩, hfrom]
  exact Set.mem_range_self _

/-- For any morphism `p_R : R ⟶ Spec (.of Ω)` and point `r : R`, if `e : .of Ω ≅ R.residueField r`
matches the induced map `(ΓSpecIso (.of Ω)).inv ≫ p_R.appTop ≫ germ ≫ residue`, then
`(Spec.map e.inv ≫ R.fromSpecResidueField r) ≫ p_R = 𝟙 (Spec (.of Ω))`. -/
theorem specMap_fromSpecResidueField_comp_eq_id {Ω : Type u} [Field Ω]
    {R : Scheme.{u}} (p_R : R ⟶ Spec (.of Ω)) (r : R)
    (e : CommRingCat.of Ω ≅ R.residueField r)
    (he : (Scheme.ΓSpecIso (.of Ω)).inv ≫ p_R.appTop ≫
      R.presheaf.germ ⊤ r (Opens.mem_top r) ≫ R.residue r = e.hom) :
    (Spec.map e.inv ≫ R.fromSpecResidueField r) ≫ p_R = 𝟙 (Spec (.of Ω)) := by
  apply AlgebraicGeometry.ext_of_isAffine
  have hcomp_R : p_R.appTop ≫ R.presheaf.germ ⊤ r (Opens.mem_top r) ≫ R.residue r =
      (Scheme.ΓSpecIso (.of Ω)).hom ≫ e.hom := by
    rw [← he, ← Category.assoc, Iso.hom_inv_id_assoc]
  have hfrom_app : (Spec.map e.inv ≫ R.fromSpecResidueField r).appTop =
      R.presheaf.germ ⊤ r (Opens.mem_top r) ≫ R.residue r ≫ e.inv ≫
        (Scheme.ΓSpecIso (.of Ω)).inv :=
    specMap_fromSpecResidueField_appTop R r e.inv
  rw [Scheme.Hom.comp_appTop, hfrom_app,
    ← Category.assoc (R.presheaf.germ ⊤ r (Opens.mem_top r)),
    ← Category.assoc p_R.appTop, hcomp_R, Category.assoc, e.hom_inv_id_assoc, Iso.hom_inv_id]
  rfl

/-- Rewriting `(germ ⊤ y) ≫ (residue y) ≫ (residueFieldCongr h).inv` along `h : x = y`. -/
@[reassoc]
theorem germ_residue_residueFieldCongr_inv (R : Scheme.{u}) {x y : R} (h : x = y)
    (hy : y ∈ (⊤ : R.Opens)) (hx : x ∈ (⊤ : R.Opens)) :
    R.presheaf.germ ⊤ y hy ≫ R.residue y ≫ (R.residueFieldCongr h).inv =
      R.presheaf.germ ⊤ x hx ≫ R.residue x := by
  subst h
  simp

/-- Any morphism `Spec Ω ⟶ D` landing at `b ≠ genericPoint D` and satisfying `f ≫ D.str = 𝟙`
equals `(canonicalClosedGeomPoint D hb).toHom`. -/
theorem eq_canonicalClosedGeomPoint_of_comp_str {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (D : SmoothCurve Ω) {b : D.toScheme} (hb : b ≠ genericPoint D.toScheme)
    (f : Spec (.of Ω) ⟶ D.toScheme) (hf_str : f ≫ D.str = 𝟙 (Spec (.of Ω)))
    (hf_pt : f.base (IsLocalRing.closedPoint Ω) = b) :
    f = (canonicalClosedGeomPoint D hb).toHom := by
  obtain ⟨⟨e, he⟩, hy₀_str⟩ := (canonicalClosedGeomPointHom D hb).2
  change f = (canonicalClosedGeomPointHom D hb).1
  let p_Ω : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  have hf_pt' : f.base p_Ω = b := hf_pt
  have hfac := (D.toScheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω f).symm
  have hf_app : f.appTop =
      D.toScheme.presheaf.germ ⊤ (f.base p_Ω) (Opens.mem_top _) ≫
        D.toScheme.residue _ ≫ D.toScheme.descResidueField (Scheme.stalkClosedPointTo f) ≫
          (Scheme.ΓSpecIso (.of Ω)).inv := by
    have h0 := congrArg Scheme.Hom.appTop hfac
    rw [specMap_fromSpecResidueField_appTop] at h0
    exact h0
  have he_hom : (Scheme.ΓSpecIso (.of Ω)).inv ≫ D.str.appTop ≫
      D.toScheme.presheaf.germ ⊤ b (Opens.mem_top b) ≫
        D.toScheme.residue b = e.hom := by
    have hy_app : ((Spec.map e.inv ≫ D.toScheme.fromSpecResidueField b) ≫ D.str).appTop =
        Scheme.Hom.appTop (𝟙 (Spec (.of Ω))) :=
      congrArg Scheme.Hom.appTop (he ▸ hy₀_str)
    rw [Scheme.Hom.comp_appTop, specMap_fromSpecResidueField_appTop] at hy_app
    have h2 := congrArg
      (fun k => (Scheme.ΓSpecIso (.of Ω)).inv ≫ k ≫ (Scheme.ΓSpecIso (.of Ω)).hom) hy_app
    simp only [Category.assoc, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id] at h2
    have h2' := congrArg (· ≫ e.hom) h2
    simpa only [Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp] using h2'
  have hcomp_str : e.hom ≫ (D.toScheme.residueFieldCongr hf_pt').inv ≫
      D.toScheme.descResidueField (Scheme.stalkClosedPointTo f) = 𝟙 (CommRingCat.of Ω) := by
    have h1 : (Scheme.ΓSpecIso (.of Ω)).inv ≫ D.str.appTop ≫ f.appTop ≫
        (Scheme.ΓSpecIso (.of Ω)).hom = 𝟙 (CommRingCat.of Ω) := by
      rw [← Category.assoc D.str.appTop, ← Scheme.Hom.comp_appTop, hf_str]
      simp
    rw [hf_app] at h1
    simp only [Category.assoc] at h1
    rw [Iso.inv_hom_id, Category.comp_id] at h1
    rw [← he_hom]
    simp only [Category.assoc, germ_residue_residueFieldCongr_inv_assoc D.toScheme hf_pt'
      (Opens.mem_top b) (Opens.mem_top _)]
    exact h1
  have heq_map : D.toScheme.descResidueField (Scheme.stalkClosedPointTo f) =
      (D.toScheme.residueFieldCongr hf_pt).hom ≫ e.inv := by
    have h2 := congrArg (e.inv ≫ ·) hcomp_str
    rw [← Category.assoc e.inv e.hom, e.inv_hom_id, Category.id_comp, Category.comp_id] at h2
    have h3 := congrArg ((D.toScheme.residueFieldCongr hf_pt).hom ≫ ·) h2
    rw [← Category.assoc (D.toScheme.residueFieldCongr hf_pt).hom, Iso.hom_inv_id,
      Category.id_comp] at h3
    exact h3
  rw [hfac, heq_map, Spec.map_comp, Category.assoc,
    D.toScheme.residueFieldCongr_fromSpecResidueField, ← he]

/-- Variant of `ramification_local_dichotomy` parameterized by an explicit target closed point
`b₀` with `π.toHom.base a = b₀`. -/
theorem ramification_local_dichotomy_over {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {C D : SmoothCurve Ω} (π : CurveCover Ω C D)
    {a : C.toScheme} (ha : a ≠ genericPoint C.toScheme)
    {b₀ : D.toScheme} (hb_eq : π.toHom.base a = b₀) (hb₀ : b₀ ≠ genericPoint D.toScheme) :
    ∃ (e : ℕ) (_he1 : 1 ≤ e),
      (a ∈ (ramificationIdealOfHom π.toHom).supportSet ↔ 2 ≤ e) ∧
      (∀ r : (ramificationIdealOfHom π.toHom).subscheme,
        (ramificationIdealOfHom π.toHom).subschemeι.base r = a →
        (UnramifiedAt ((ramificationIdealOfHom π.toHom).subschemeι ≫ C.str) r ↔ e = 2)) ∧
      (∀ a_pt : π.fibrePts (canonicalClosedGeomPoint D hb₀),
        (pullback.fst π.toHom (canonicalClosedGeomPoint D hb₀).toHom).base a_pt = a →
        π.ramificationIdx (canonicalClosedGeomPoint D hb₀) a_pt = e) := by
  subst hb_eq
  exact ramification_local_dichotomy π ha

end SimpleRamificationCriterion

section DistinctBranchPointsAndMain

/-- Any morphism into `Spec (X.residueField x)` followed by `fromSpecResidueField x` maps every
point to `x`. -/
lemma fromSpecResidueField_comp_apply {X : Scheme.{u}} {x : X} {K : CommRingCat.{u}}
    (φ : Spec K ⟶ Spec (X.residueField x)) (p : Spec K) :
    (φ ≫ X.fromSpecResidueField x).base p = x :=
  (Scheme.Hom.comp_apply φ (X.fromSpecResidueField x) p).trans
    (Scheme.fromSpecResidueField_apply x (φ p))

/-- Over an algebraically closed field `Ω` of characteristic zero, a `CurveCover Ω C D` is
simply branched iff `p_R : R_π ⟶ Spec Ω` is unramified everywhere and the diagonal
`R_π ⟶ R_π ×_D R_π` is surjective. -/
theorem isSimplyBranched_iff_ramification_unramified_and_injective {Ω : Type u} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] {C D : SmoothCurve Ω} (π : CurveCover Ω C D) :
    let R_id := ramificationIdealOfHom π.toHom
    let R := R_id.subscheme
    let ι_R := R_id.subschemeι
    let p_R := ι_R ≫ C.str
    let π_R := ι_R ≫ π.toHom
    π.IsSimplyBranched ↔
      (∀ r : R, UnramifiedAt p_R r) ∧ Set.range (pullback.diagonal π_R).base = Set.univ := by
  intro R_id R ι_R p_R π_R
  let instFinR : IsFinite p_R := by
    let cov_rel : RelativeCurveCover (Spec (.of Ω)) C.toRelativeSmoothCurve D.toRelativeSmoothCurve :=
      { toHom := π.toHom
        «over» := π.over
        finite := π.finite
        flat := π.flat
        lfp := π.lfp
        deg := π.deg
        deg_pos := π.deg_pos
        finrank_eq := π.finrank_eq }
    exact isFinite_ramificationSubscheme (𝟙 (Spec (.of Ω))) cov_rel
  have h_from : ∀ {X : Scheme.{u}} {x : X} {K : CommRingCat.{u}}
      (φ : Spec K ⟶ Spec (X.residueField x)) (p : Spec K),
      (φ ≫ X.fromSpecResidueField x).base p = x := fromSpecResidueField_comp_apply
  constructor
  · intro hsb
    refine ⟨?_, ?_⟩
    · intro r
      let a := ι_R.base r
      have ha_supp : a ∈ R_id.supportSet := by
        change a ∈ (R_id.support : Set C.toScheme)
        rw [← Scheme.IdealSheafData.range_subschemeι]; exact Set.mem_range_self r
      have ha_ne : a ≠ genericPoint C.toScheme := fun ha =>
        ramificationIdeal_curve_not_mem_genericPoint π (ha ▸ ha_supp)
      obtain ⟨e, _, hsupp_iff, hur_iff, hidx⟩ := ramification_local_dichotomy π ha_ne
      have he2 : 2 ≤ e := hsupp_iff.mp ha_supp
      have hb_ne : π.toHom.base a ≠ genericPoint D.toScheme :=
        curveCover_map_ne_genericPoint π ha_ne
      let y₀ := canonicalClosedGeomPoint D hb_ne
      obtain ⟨⟨e_b, he_b⟩, -⟩ := (canonicalClosedGeomPointHom D hb_ne).2
      change y₀.toHom = Spec.map e_b.inv ≫ D.toScheme.fromSpecResidueField _ at he_b
      have hmem_fib : a ∈ Set.range (pullback.fst π.toHom y₀.toHom).base := by
        rw [Scheme.Pullback.range_fst, he_b, Set.mem_preimage, Set.mem_range]
        exact ⟨default, h_from (Spec.map e_b.inv) default⟩
      obtain ⟨a_pt, ha_pt⟩ := hmem_fib
      have hram : π.ramificationIdx y₀ a_pt = e := hidx a_pt ha_pt
      have he_le2 : e ≤ 2 := by
        rcases hsb.fibre_dichotomy y₀ with het | ⟨_, hle⟩
        · have het_pt := het a_pt; omega
        · rcases hle a_pt with h1 | h2 <;> omega
      exact (hur_iff r rfl).mpr (by omega)
    · rw [Set.eq_univ_iff_forall]
      intro z
      apply mem_range_diagonal_of_fst_eq_snd p_R D.str π_R (by simp [π_R, p_R, π.over])
      let r₁ := (pullback.fst π_R π_R).base z
      let r₂ := (pullback.snd π_R π_R).base z
      let a₁ := ι_R.base r₁
      let a₂ := ι_R.base r₂
      have ha₁ : a₁ ∈ R_id.supportSet := by
        change a₁ ∈ (R_id.support : Set C.toScheme)
        rw [← Scheme.IdealSheafData.range_subschemeι]; exact Set.mem_range_self r₁
      have ha₂ : a₂ ∈ R_id.supportSet := by
        change a₂ ∈ (R_id.support : Set C.toScheme)
        rw [← Scheme.IdealSheafData.range_subschemeι]; exact Set.mem_range_self r₂
      have ha₁_ne : a₁ ≠ genericPoint C.toScheme := fun ha =>
        ramificationIdeal_curve_not_mem_genericPoint π (ha ▸ ha₁)
      have ha₂_ne : a₂ ≠ genericPoint C.toScheme := fun ha =>
        ramificationIdeal_curve_not_mem_genericPoint π (ha ▸ ha₂)
      have hb_eq : π.toHom.base a₁ = π.toHom.base a₂ := by
        change (pullback.fst π_R π_R ≫ π_R).base z = (pullback.snd π_R π_R ≫ π_R).base z
        rw [pullback.condition]
      have hb_ne : π.toHom.base a₁ ≠ genericPoint D.toScheme :=
        curveCover_map_ne_genericPoint π ha₁_ne
      let y₀ := canonicalClosedGeomPoint D hb_ne
      obtain ⟨⟨e_b, he_b⟩, -⟩ := (canonicalClosedGeomPointHom D hb_ne).2
      change y₀.toHom = Spec.map e_b.inv ≫ D.toScheme.fromSpecResidueField _ at he_b
      obtain ⟨e₁, _, hsupp₁, _, hidx₁⟩ := ramification_local_dichotomy_over π ha₁_ne rfl hb_ne
      obtain ⟨e₂, _, hsupp₂, _, hidx₂⟩ := ramification_local_dichotomy_over π ha₂_ne hb_eq.symm hb_ne
      have he₁ : 2 ≤ e₁ := hsupp₁.mp ha₁
      have he₂ : 2 ≤ e₂ := hsupp₂.mp ha₂
      obtain ⟨pt₁, hpt₁⟩ : a₁ ∈ Set.range (pullback.fst π.toHom y₀.toHom).base := by
        rw [Scheme.Pullback.range_fst, he_b, Set.mem_preimage, Set.mem_range]
        exact ⟨default, h_from (Spec.map e_b.inv) default⟩
      obtain ⟨pt₂, hpt₂⟩ : a₂ ∈ Set.range (pullback.fst π.toHom y₀.toHom).base := by
        rw [Scheme.Pullback.range_fst, he_b, Set.mem_preimage, Set.mem_range]
        exact ⟨default, (h_from (Spec.map e_b.inv) default).trans hb_eq⟩
      have hr₁ : π.ramificationIdx y₀ pt₁ = e₁ := hidx₁ pt₁ hpt₁
      have hr₂ : π.ramificationIdx y₀ pt₂ = e₂ := hidx₂ pt₂ hpt₂
      have hpt_eq : pt₁ = pt₂ := by
        rcases hsb.fibre_dichotomy y₀ with het | ⟨⟨x₀, _, huniq⟩, hle⟩
        · exact absurd (het pt₁) (by omega)
        · have hp1 : π.ramificationIdx y₀ pt₁ = 2 := by
            rcases hle pt₁ with h1 | h2 <;> omega
          have hp2 : π.ramificationIdx y₀ pt₂ = 2 := by
            rcases hle pt₂ with h1 | h2 <;> omega
          exact (huniq pt₁ hp1).trans (huniq pt₂ hp2).symm
      have ha_eq : a₁ = a₂ := by rw [← hpt₁, ← hpt₂, hpt_eq]
      exact (AlgebraicGeometry.IsPreimmersion.isEmbedding ι_R).injective ha_eq
  · rintro ⟨hur, hdiag⟩
    refine ⟨curveCover_generic_etale π, fun y => ?_⟩
    let p_y : Spec (.of y.field) := IsLocalRing.closedPoint y.field
    let b := y.toHom.base p_y
    by_cases hb : b = genericPoint D.toScheme
    · left
      apply curveCover_generic_etale π
      have hcl : p_y = (default : Spec (.of y.field)) := Subsingleton.elim _ _
      rw [← hcl]
      change IsGenericPoint b Set.univ
      rw [hb]
      exact genericPoint_spec D.toScheme
    · rw [(geomPoint_properties_eq_canonical π hb y rfl).1,
        (geomPoint_properties_eq_canonical π hb y rfl).2]
      let y₀ := canonicalClosedGeomPoint D hb
      obtain ⟨⟨e_b, he_b⟩, _⟩ := (canonicalClosedGeomPointHom D hb).2
      change y₀.toHom = Spec.map e_b.inv ≫ D.toScheme.fromSpecResidueField b at he_b
      have h_y₀ : ∀ x : Spec (.of Ω), y₀.toHom.base x = b := fun x =>
        (congrArg (fun k : Spec (.of Ω) ⟶ D.toScheme => k.base x) he_b).trans
          (h_from (Spec.map e_b.inv) x)
      by_cases hex : ∃ a₀ : C.toScheme, π.toHom.base a₀ = b ∧ a₀ ∈ R_id.supportSet
      · right
        obtain ⟨a₀, ha₀_map, ha₀_supp⟩ := hex
        have ha₀_ne : a₀ ≠ genericPoint C.toScheme := fun ha =>
          ramificationIdeal_curve_not_mem_genericPoint π (ha ▸ ha₀_supp)
        obtain ⟨r₀, hr₀⟩ : a₀ ∈ Set.range ι_R.base := by
          rw [Scheme.IdealSheafData.range_subschemeι]; exact ha₀_supp
        obtain ⟨e₀, _, _, hur₀, hidx₀⟩ := ramification_local_dichotomy_over π ha₀_ne ha₀_map hb
        have he₀ : e₀ = 2 := (hur₀ r₀ hr₀).mp (hur r₀)
        obtain ⟨pt₀, hpt₀⟩ : a₀ ∈ Set.range (pullback.fst π.toHom y₀.toHom).base := by
          rw [Scheme.Pullback.range_fst, he_b, Set.mem_preimage, Set.mem_range]
          exact ⟨default, (h_from (Spec.map e_b.inv) default).trans ha₀_map.symm⟩
        have hram₀ : π.ramificationIdx y₀ pt₀ = 2 := (hidx₀ pt₀ hpt₀).trans he₀
        have huniq_pt : ∀ pt : π.fibrePts y₀,
            (pullback.fst π.toHom y₀.toHom).base pt ∈ R_id.supportSet → pt = pt₀ := by
          intro pt hpt_supp
          let a := (pullback.fst π.toHom y₀.toHom).base pt
          have ha_map : π.toHom.base a = b := by
            have hpb : π.toHom.base a = y₀.toHom.base ((pullback.snd π.toHom y₀.toHom).base pt) := by
              change (pullback.fst π.toHom y₀.toHom ≫ π.toHom).base pt =
                (pullback.snd π.toHom y₀.toHom ≫ y₀.toHom).base pt
              rw [pullback.condition]
            exact hpb.trans (h_y₀ _)
          obtain ⟨r, hr⟩ : a ∈ Set.range ι_R.base := by
            rw [Scheme.IdealSheafData.range_subschemeι]; exact hpt_supp
          have hrr₀ : r = r₀ := by
            have hbij := residueFieldMap_bijective_of_isFinite_spec p_R r
            have hbij₀ := residueFieldMap_bijective_of_isFinite_spec p_R r₀
            let er : CommRingCat.of Ω ≅ R.residueField r :=
              (RingEquiv.ofBijective _ hbij).toCommRingCatIso
            let er₀ : CommRingCat.of Ω ≅ R.residueField r₀ :=
              (RingEquiv.ofBijective _ hbij₀).toCommRingCatIso
            let s_r : Spec (.of Ω) ⟶ R := Spec.map er.inv ≫ R.fromSpecResidueField r
            let s_r₀ : Spec (.of Ω) ⟶ R := Spec.map er₀.inv ≫ R.fromSpecResidueField r₀
            have hs_str : s_r ≫ p_R = 𝟙 (Spec (.of Ω)) :=
              specMap_fromSpecResidueField_comp_eq_id p_R r er rfl
            have hs₀_str : s_r₀ ≫ p_R = 𝟙 (Spec (.of Ω)) :=
              specMap_fromSpecResidueField_comp_eq_id p_R r₀ er₀ rfl
            have hs_D : s_r ≫ π_R = y₀.toHom := by
              refine eq_canonicalClosedGeomPoint_of_comp_str D hb (s_r ≫ π_R) ?_ ?_
              · rw [Category.assoc, show π_R ≫ D.str = p_R from by simp [π_R, p_R, π.over]]
                exact hs_str
              · let p_cl : Spec (.of Ω) := IsLocalRing.closedPoint Ω
                change π.toHom.base (ι_R.base (s_r.base p_cl)) = b
                rw [h_from (Spec.map er.inv) p_cl]
                exact hr.symm ▸ ha_map
            have hs₀_D : s_r₀ ≫ π_R = y₀.toHom := by
              refine eq_canonicalClosedGeomPoint_of_comp_str D hb (s_r₀ ≫ π_R) ?_ ?_
              · rw [Category.assoc, show π_R ≫ D.str = p_R from by simp [π_R, p_R, π.over]]
                exact hs₀_str
              · let p_cl : Spec (.of Ω) := IsLocalRing.closedPoint Ω
                change π.toHom.base (ι_R.base (s_r₀.base p_cl)) = b
                rw [h_from (Spec.map er₀.inv) p_cl]
                exact hr₀.symm ▸ ha₀_map
            let z_hom : Spec (.of Ω) ⟶ pullback π_R π_R :=
              pullback.lift s_r s_r₀ (hs_D.trans hs₀_D.symm)
            have hz_mem : z_hom.base default ∈ Set.range (pullback.diagonal π_R).base := by
              rw [hdiag]; trivial
            obtain ⟨r', hr'⟩ := hz_mem
            have h1 : (z_hom ≫ pullback.fst π_R π_R).base default = r' := by
              change (pullback.fst π_R π_R).base (z_hom.base default) = r'
              rw [← hr']; change (pullback.diagonal π_R ≫ pullback.fst π_R π_R).base r' = r'
              simp
            have h2 : (z_hom ≫ pullback.snd π_R π_R).base default = r' := by
              change (pullback.snd π_R π_R).base (z_hom.base default) = r'
              rw [← hr']; change (pullback.diagonal π_R ≫ pullback.snd π_R π_R).base r' = r'
              simp
            rw [pullback.lift_fst] at h1
            rw [pullback.lift_snd] at h2
            have hsr : s_r.base default = r := h_from (Spec.map er.inv) default
            have hsr₀ : s_r₀.base default = r₀ := h_from (Spec.map er₀.inv) default
            rw [hsr] at h1
            rw [hsr₀] at h2
            exact h1.trans h2.symm
          have ha_eq : a = a₀ := by rw [← hr, ← hr₀, hrr₀]
          let iso_spec : Spec (.of y₀.field) ≅ Spec (D.toScheme.residueField b) :=
            Scheme.Spec.mapIso e_b.symm.op
          have hpb_can : IsPullback (pullback.fst π.toHom y₀.toHom)
              (pullback.snd π.toHom y₀.toHom ≫ iso_spec.hom) π.toHom
              (D.toScheme.fromSpecResidueField b) := by
            refine (IsPullback.of_hasPullback π.toHom y₀.toHom).of_iso (Iso.refl _) (Iso.refl _)
              iso_spec (Iso.refl _) (by simp) (by simp) (by simp) ?_
            simp only [Iso.refl_hom, Category.comp_id]
            exact he_b
          have hpb_can_flip := hpb_can.flip
          let iso_fib := hpb_can_flip.isoPullback
          obtain ⟨⟨_, _, hu_uniq⟩, -⟩ :=
            stalk_fibre_equiv_quot_maximalIdeal π.toHom ha₀_map
          let pt_fib : ↥(pullback π.toHom y₀.toHom) := pt
          let pt₀_fib : ↥(pullback π.toHom y₀.toHom) := pt₀
          have hpt_u := hu_uniq (iso_fib.hom.base pt_fib) (by
            change (iso_fib.hom ≫ pullback.snd _ _).base pt_fib = a₀
            dsimp only [iso_fib]
            rw [hpb_can_flip.isoPullback_hom_snd]
            exact ha_eq)
          have hpt₀_u := hu_uniq (iso_fib.hom.base pt₀_fib) (by
            change (iso_fib.hom ≫ pullback.snd _ _).base pt₀_fib = a₀
            dsimp only [iso_fib]
            rw [hpb_can_flip.isoPullback_hom_snd]
            exact hpt₀)
          exact iso_fib.hom.homeomorph.injective (hpt_u.trans hpt₀_u.symm)
        refine ⟨⟨pt₀, hram₀, fun pt hpt2 => huniq_pt pt ?_⟩, fun pt => ?_⟩
        · let a := (pullback.fst π.toHom y₀.toHom).base pt
          have ha_map : π.toHom.base a = b := by
            have hpb : π.toHom.base a = y₀.toHom.base ((pullback.snd π.toHom y₀.toHom).base pt) := by
              change (pullback.fst π.toHom y₀.toHom ≫ π.toHom).base pt =
                (pullback.snd π.toHom y₀.toHom ≫ y₀.toHom).base pt
              rw [pullback.condition]
            exact hpb.trans (h_y₀ _)
          have ha_ne : a ≠ genericPoint C.toScheme := curveCover_preimage_ne_genericPoint π (ha_map ▸ hb)
          obtain ⟨e, _, hsupp, _, hidx⟩ := ramification_local_dichotomy_over π ha_ne ha_map hb
          rw [hsupp]
          have hram := hidx pt rfl
          omega
        · by_cases ha_supp : (pullback.fst π.toHom y₀.toHom).base pt ∈ R_id.supportSet
          · right; rw [huniq_pt pt ha_supp, hram₀]
          · left
            let a := (pullback.fst π.toHom y₀.toHom).base pt
            have ha_map : π.toHom.base a = b := by
              have hpb : π.toHom.base a = y₀.toHom.base ((pullback.snd π.toHom y₀.toHom).base pt) := by
                change (pullback.fst π.toHom y₀.toHom ≫ π.toHom).base pt =
                  (pullback.snd π.toHom y₀.toHom ≫ y₀.toHom).base pt
                rw [pullback.condition]
              exact hpb.trans (h_y₀ _)
            have ha_ne : a ≠ genericPoint C.toScheme := curveCover_preimage_ne_genericPoint π (ha_map ▸ hb)
            obtain ⟨e, he1, hsupp, _, hidx⟩ := ramification_local_dichotomy_over π ha_ne ha_map hb
            have hnot2 : ¬ 2 ≤ e := mt hsupp.mpr ha_supp
            rw [hidx pt rfl]
            omega
      · left
        intro pt
        let a := (pullback.fst π.toHom y₀.toHom).base pt
        have ha_map : π.toHom.base a = b := by
          have hpb : π.toHom.base a = y₀.toHom.base ((pullback.snd π.toHom y₀.toHom).base pt) := by
            change (pullback.fst π.toHom y₀.toHom ≫ π.toHom).base pt =
              (pullback.snd π.toHom y₀.toHom ≫ y₀.toHom).base pt
            rw [pullback.condition]
          exact hpb.trans (h_y₀ _)
        have ha_ne : a ≠ genericPoint C.toScheme := curveCover_preimage_ne_genericPoint π (ha_map ▸ hb)
        obtain ⟨e, he1, hsupp, _, hidx⟩ := ramification_local_dichotomy_over π ha_ne ha_map hb
        have ha_nsupp : a ∉ R_id.supportSet := fun hs => hex ⟨a, ha_map, hs⟩
        have hnot2 : ¬ 2 ≤ e := mt hsupp.mpr ha_nsupp
        rw [hidx pt rfl]
        omega

/-- Base-changing a fibre cover `cov.fibre q_s` along a field extension `κ →+* Ω` produces a cover
isomorphic to `cov.fibre (Spec.map (algebraMap κ Ω) ≫ q_s)`, hence preserves `IsSimplyBranched`. -/
lemma fibre_baseChange_isSimplyBranched_iff {S : Scheme.{u}} {X D : RelativeSmoothCurve S}
    (cov : RelativeCurveCover S X D) {κ Ω : Type u} [Field κ] [Field Ω] [Algebra κ Ω]
    (q_s : Spec (.of κ) ⟶ S) :
    let φ_Ω : Spec (.of Ω) ⟶ Spec (.of κ) := Spec.map (CommRingCat.ofHom (algebraMap κ Ω))
    (cov.fibre q_s).IsSimplyBranched ↔ (cov.fibre (φ_Ω ≫ q_s)).IsSimplyBranched := by
  intro φ_Ω
  let q_Ω : Spec (.of Ω) ⟶ S := φ_Ω ≫ q_s
  let cov_s := cov.fibre q_s; let cov_Ω := cov.fibre q_Ω
  have hpb_X : IsPullback (pullback.fst φ_Ω (X.fibre q_s).str)
      (pullback.snd φ_Ω (X.fibre q_s).str ≫ pullback.snd q_s X.str) q_Ω X.str :=
    IsPullback.paste_vert (IsPullback.of_hasPullback φ_Ω (X.fibre q_s).str) (IsPullback.of_hasPullback q_s X.str)
  have hpb_D : IsPullback (pullback.fst φ_Ω (D.fibre q_s).str)
      (pullback.snd φ_Ω (D.fibre q_s).str ≫ pullback.snd q_s D.str) q_Ω D.str :=
    IsPullback.paste_vert (IsPullback.of_hasPullback φ_Ω (D.fibre q_s).str) (IsPullback.of_hasPullback q_s D.str)
  let eX := hpb_X.isoPullback; let eD := hpb_D.isoPullback
  let f_Ω : pullback q_Ω X.str ⟶ pullback q_Ω D.str := cov_Ω.toHom
  let g_Ω : pullback φ_Ω (X.fibre q_s).str ⟶ pullback φ_Ω (D.fibre q_s).str := (cov_s.baseChange Ω).toHom
  have hcomm : eX.hom ≫ f_Ω = g_Ω ≫ eD.hom := by
    have hf_over : f_Ω ≫ pullback.fst q_Ω D.str = pullback.fst q_Ω X.str := cov_Ω.over
    have hg_over : g_Ω ≫ pullback.fst φ_Ω (D.fibre q_s).str = pullback.fst φ_Ω (X.fibre q_s).str :=
      (cov_s.baseChange Ω).over
    have hf_snd : f_Ω ≫ pullback.snd q_Ω D.str = pullback.snd q_Ω X.str ≫ cov.toHom :=
      (RelativeCurveCover.isPullback_baseChangeRelCover q_Ω cov).w.symm
    have hg_snd : g_Ω ≫ pullback.snd φ_Ω (D.fibre q_s).str =
        pullback.snd φ_Ω (X.fibre q_s).str ≫ cov_s.toHom := by
      dsimp only [g_Ω, CurveCover.baseChange]; exact pullback.map_snd _ _ _ _ _ _ _ _ _
    have h3 : cov_s.toHom ≫ pullback.snd q_s D.str = pullback.snd q_s X.str ≫ cov.toHom :=
      (RelativeCurveCover.isPullback_baseChangeRelCover q_s cov).w.symm
    apply pullback.hom_ext
    · rw [Category.assoc, hf_over, hpb_X.isoPullback_hom_fst, Category.assoc, hpb_D.isoPullback_hom_fst, hg_over]
    · have hsnd_step : (eX.hom ≫ f_Ω) ≫ pullback.snd q_Ω D.str =
          (g_Ω ≫ eD.hom) ≫ pullback.snd q_Ω D.str := by
        calc
          (eX.hom ≫ f_Ω) ≫ pullback.snd q_Ω D.str
              = eX.hom ≫ (f_Ω ≫ pullback.snd q_Ω D.str) := Category.assoc _ _ _
          _ = eX.hom ≫ (pullback.snd q_Ω X.str ≫ cov.toHom) := congrArg (eX.hom ≫ ·) hf_snd
          _ = (eX.hom ≫ pullback.snd q_Ω X.str) ≫ cov.toHom := (Category.assoc _ _ _).symm
          _ = (pullback.snd φ_Ω (X.fibre q_s).str ≫ pullback.snd q_s X.str) ≫ cov.toHom :=
            congrArg (· ≫ cov.toHom) hpb_X.isoPullback_hom_snd
          _ = pullback.snd φ_Ω (X.fibre q_s).str ≫ (pullback.snd q_s X.str ≫ cov.toHom) :=
            Category.assoc _ _ _
          _ = pullback.snd φ_Ω (X.fibre q_s).str ≫ (cov_s.toHom ≫ pullback.snd q_s D.str) :=
            congrArg (pullback.snd φ_Ω (X.fibre q_s).str ≫ ·) h3.symm
          _ = (pullback.snd φ_Ω (X.fibre q_s).str ≫ cov_s.toHom) ≫ pullback.snd q_s D.str :=
            (Category.assoc _ _ _).symm
          _ = (g_Ω ≫ pullback.snd φ_Ω (D.fibre q_s).str) ≫ pullback.snd q_s D.str :=
            congrArg (· ≫ pullback.snd q_s D.str) hg_snd.symm
          _ = g_Ω ≫ (pullback.snd φ_Ω (D.fibre q_s).str ≫ pullback.snd q_s D.str) :=
            Category.assoc _ _ _
          _ = g_Ω ≫ (eD.hom ≫ pullback.snd q_Ω D.str) :=
            congrArg (g_Ω ≫ ·) hpb_D.isoPullback_hom_snd.symm
          _ = (g_Ω ≫ eD.hom) ≫ pullback.snd q_Ω D.str := (Category.assoc _ _ _).symm
      exact hsnd_step
  have hcomm_symm : cov_Ω.toHom ≫ eD.symm.hom = eX.symm.hom ≫ (cov_s.baseChange Ω).toHom := by
    change f_Ω ≫ eD.inv = eX.inv ≫ g_Ω
    rw [Iso.comp_inv_eq, Category.assoc, ← hcomm, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [(CurveCover.isSimplyBranched_baseChange_iff Ω cov_s).symm]
  exact ⟨fun h => CurveCover.isSimplyBranched_of_isoCover (cov_s.baseChange Ω) cov_Ω eX eD hcomm.symm h,
    fun h => CurveCover.isSimplyBranched_of_isoCover cov_Ω (cov_s.baseChange Ω) eX.symm eD.symm hcomm_symm h⟩

/-- Over `U_1`, injectivity of `R_Ω ⟶ D_Ω` matches membership in `U_2`. -/
lemma isOpen_simplyBranched_diag_iff {S : Scheme.{u}} {X D : RelativeSmoothCurve S}
    (cov : RelativeCurveCover S X D) (U_1 : S.Opens)
    (hcomm_R : ((ramificationIdeal cov).subschemeι ≫ cov.toHom) ≫ D.str = (ramificationIdeal cov).subschemeι ≫ X.str)
    (hR1_le : ((ramificationIdeal cov).subschemeι ≫ X.str) ⁻¹ᵁ U_1 ≤ ((ramificationIdeal cov).subschemeι ≫ cov.toHom) ⁻¹ᵁ (D.str ⁻¹ᵁ U_1))
    {Ω : Type u} [Field Ω] (q_Ω : Spec (.of Ω) ⟶ S) (s : S)
    (hqΩ_range : Set.range q_Ω.base = {s}) (hfrom_Ω : q_Ω.base default = s) (hs1 : s ∈ (U_1 : Set S))
    (e_sub : (ramificationIdealOfHom (cov.fibre q_Ω).toHom).subscheme ≅ pullback (pullback.snd q_Ω X.str) (ramificationIdeal cov).subschemeι)
    (hqX : (e_sub.hom ≫ pullback.snd (pullback.snd q_Ω X.str) (ramificationIdeal cov).subschemeι) ≫
      (ramificationIdeal cov).subschemeι =
      (ramificationIdealOfHom (cov.fibre q_Ω).toHom).subschemeι ≫ pullback.snd q_Ω X.str)
    (hpb_R : IsPullback (e_sub.hom ≫ pullback.snd _ _)
      ((ramificationIdealOfHom (cov.fibre q_Ω).toHom).subschemeι ≫ (X.fibre q_Ω).str) ((ramificationIdeal cov).subschemeι ≫ X.str) q_Ω) :
    let R_id := ramificationIdeal cov; let p_R := R_id.subschemeι ≫ X.str; let π_R := R_id.subschemeι ≫ cov.toHom
    let R_1 := p_R ⁻¹ᵁ U_1; let D_1 := D.str ⁻¹ᵁ U_1; let π_R1' := π_R.resLE D_1 R_1 hR1_le
    let p_P1 := pullback.fst π_R1' π_R1' ≫ (p_R ∣_ U_1)
    let U_2_set : Set U_1.toScheme := (p_P1.base '' (Set.range (pullback.diagonal π_R1').base)ᶜ)ᶜ
    let cov_Ω := cov.fibre q_Ω; let π_R_Ω := (ramificationIdealOfHom cov_Ω.toHom).subschemeι ≫ cov_Ω.toHom
    Set.range (pullback.diagonal π_R_Ω).base = Set.univ ↔ (⟨s, hs1⟩ : U_1.toScheme) ∈ U_2_set := by
  intro R_id p_R π_R R_1 D_1 π_R1' p_P1 U_2_set cov_Ω π_R_Ω
  let R_id_Ω := ramificationIdealOfHom cov_Ω.toHom; let R_Ω := R_id_Ω.subscheme
  let ι_R_Ω := R_id_Ω.subschemeι; let p_R_Ω := ι_R_Ω ≫ (X.fibre q_Ω).str
  let ι_R := R_id.subschemeι; let q_R_Ω := e_sub.hom ≫ pullback.snd _ _
  let p_R1 := p_R ∣_ U_1; let P_1 := pullback π_R1' π_R1'; let d_str1 := D.str ∣_ U_1
  have hsub_U1 : Set.range q_Ω.base ⊆ Set.range U_1.ι.base := by rw [hqΩ_range, Scheme.Opens.range_ι]; exact Set.singleton_subset_iff.mpr hs1
  let q_Ω1 := IsOpenImmersion.lift U_1.ι q_Ω hsub_U1
  have hqΩ1_fac : q_Ω1 ≫ U_1.ι = q_Ω := IsOpenImmersion.lift_fac U_1.ι q_Ω hsub_U1
  have hqR_range : Set.range q_R_Ω.base ⊆ Set.range R_1.ι.base := fun r hr => by
    rw [Scheme.Opens.range_ι]; obtain ⟨r_Ω, rfl⟩ := hr; change p_R.base (q_R_Ω.base r_Ω) ∈ (U_1 : Set S)
    rw [← Scheme.Hom.comp_apply, hpb_R.w, Scheme.Hom.comp_apply, show q_Ω.base (p_R_Ω.base r_Ω) = s from by
      have hm := Set.mem_range_self (f := q_Ω.base) (p_R_Ω.base r_Ω); rwa [hqΩ_range, Set.mem_singleton_iff] at hm]; exact hs1
  let q_R1 := IsOpenImmersion.lift R_1.ι q_R_Ω hqR_range
  have hqR1_fac : q_R1 ≫ R_1.ι = q_R_Ω := IsOpenImmersion.lift_fac R_1.ι q_R_Ω hqR_range
  have hpb_R1 : IsPullback q_R1 p_R_Ω p_R1 q_Ω1 := by
    refine IsPullback.of_right ?_ (by
      rw [← cancel_mono U_1.ι, Category.assoc, AlgebraicGeometry.morphismRestrict_ι,
        Category.assoc p_R_Ω, hqΩ1_fac]
      change q_R1 ≫ R_1.ι ≫ p_R = p_R_Ω ≫ q_Ω
      rw [← Category.assoc, hqR1_fac]
      exact hpb_R.w) (isPullback_morphismRestrict p_R U_1).flip
    change IsPullback (q_R1 ≫ R_1.ι) p_R_Ω p_R (q_Ω1 ≫ U_1.ι); rw [hqR1_fac, hqΩ1_fac]; exact hpb_R
  have hD_range : Set.range (pullback.snd q_Ω D.str).base ⊆ Set.range D_1.ι.base := fun d hd => by
    rw [Scheme.Opens.range_ι]; obtain ⟨d_Ω, rfl⟩ := hd; change D.str.base ((pullback.snd q_Ω D.str).base d_Ω) ∈ (U_1 : Set S)
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, show q_Ω.base ((pullback.fst q_Ω D.str).base d_Ω) = s from by
      have hm := Set.mem_range_self (f := q_Ω.base) ((pullback.fst q_Ω D.str).base d_Ω); rwa [hqΩ_range, Set.mem_singleton_iff] at hm]; exact hs1
  let q_D1 : (D.fibre q_Ω).toScheme ⟶ D_1.toScheme :=
    IsOpenImmersion.lift D_1.ι (pullback.snd q_Ω D.str) hD_range
  have hqD1_fac : q_D1 ≫ D_1.ι = (pullback.snd q_Ω D.str : (D.fibre q_Ω).toScheme ⟶ D.toScheme) :=
    IsOpenImmersion.lift_fac D_1.ι (pullback.snd q_Ω D.str) hD_range
  have hpb_D1 : IsPullback q_D1 (D.fibre q_Ω).str d_str1 q_Ω1 := by
    refine IsPullback.of_right ?_ (by
      rw [← cancel_mono U_1.ι, Category.assoc, Category.assoc, hqΩ1_fac,
        AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc, hqD1_fac]
      exact pullback.condition.symm) (isPullback_morphismRestrict D.str U_1).flip
    change IsPullback (q_D1 ≫ D_1.ι) (D.fibre q_Ω).str D.str (q_Ω1 ≫ U_1.ι)
    rw [hqD1_fac, hqΩ1_fac]; exact (IsPullback.of_hasPullback q_Ω D.str).flip
  let P_Ω := pullback π_R_Ω π_R_Ω
  have hqR_D : q_R1 ≫ π_R1' = π_R_Ω ≫ q_D1 := by
    rw [← cancel_mono D_1.ι]
    have hL : (q_R1 ≫ π_R1') ≫ D_1.ι = q_R_Ω ≫ π_R := by
      rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hqR1_fac]
    have hR : (π_R_Ω ≫ q_D1) ≫ D_1.ι = π_R_Ω ≫ pullback.snd q_Ω D.str := by
      rw [Category.assoc, hqD1_fac]
    rw [hL, hR]
    have hpb_cov := (RelativeCurveCover.isPullback_baseChangeRelCover q_Ω cov).w
    dsimp only [π_R, π_R_Ω]
    exact ((Category.assoc q_R_Ω ι_R cov.toHom).symm.trans (congrArg (· ≫ cov.toHom) hqX)).trans
      ((Category.assoc ι_R_Ω (pullback.snd q_Ω X.str) cov.toHom).trans
        ((congrArg (ι_R_Ω ≫ ·) hpb_cov).trans (Category.assoc ι_R_Ω cov_Ω.toHom (pullback.snd q_Ω D.str)).symm))
  let q_P1 : P_Ω ⟶ P_1 := pullback.map π_R_Ω π_R_Ω π_R1' π_R1' q_R1 q_R1 q_D1 hqR_D.symm hqR_D.symm
  have hpi_str_Ω : π_R_Ω ≫ (D.fibre q_Ω).str = p_R_Ω := by dsimp only [π_R_Ω, p_R_Ω]; rw [Category.assoc, cov_Ω.over]
  have hp_eq_Ω : pullback.snd π_R_Ω π_R_Ω ≫ p_R_Ω = pullback.fst π_R_Ω π_R_Ω ≫ p_R_Ω := by
    rw [← hpi_str_Ω, ← Category.assoc, ← pullback.condition, Category.assoc]
  have hpb_P1 : IsPullback q_P1 (pullback.fst π_R_Ω π_R_Ω ≫ p_R_Ω) p_P1 q_Ω1 := by
    refine ⟨⟨by
      simp only [q_P1, p_P1, Category.assoc, pullback.lift_fst_assoc]
      rw [show p_R ∣_ U_1 = p_R1 from rfl, hpb_R1.w, Category.assoc]⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s_cone
      let r_fst := hpb_R1.lift (s_cone.fst ≫ pullback.fst π_R1' π_R1') s_cone.snd (by simpa [p_P1, Category.assoc] using s_cone.condition)
      let r_snd := hpb_R1.lift (s_cone.fst ≫ pullback.snd π_R1' π_R1') s_cone.snd (by
        have hcomp_p : pullback.snd π_R1' π_R1' ≫ p_R1 = p_P1 := by
          have h1 : π_R1' ≫ d_str1 = p_R1 := by
            rw [← cancel_mono U_1.ι, Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
              Category.assoc, AlgebraicGeometry.morphismRestrict_ι]
            rw [hcomm_R]
          rw [← h1, ← Category.assoc, ← pullback.condition, Category.assoc, h1]
        simpa [hcomp_p, Category.assoc] using s_cone.condition)
      exact pullback.lift r_fst r_snd (by
        apply hpb_D1.hom_ext
        · change r_fst ≫ (π_R_Ω ≫ q_D1) = r_snd ≫ (π_R_Ω ≫ q_D1)
          rw [← hqR_D, ← Category.assoc, ← Category.assoc, hpb_R1.lift_fst, hpb_R1.lift_fst,
            Category.assoc, Category.assoc, pullback.condition]
        · change r_fst ≫ (π_R_Ω ≫ (D.fibre q_Ω).str) = r_snd ≫ (π_R_Ω ≫ (D.fibre q_Ω).str)
          rw [hpi_str_Ω, hpb_R1.lift_snd, hpb_R1.lift_snd])
    · intro s_cone
      dsimp only
      apply pullback.hom_ext
      · rw [Category.assoc]
        have hfst_map : q_P1 ≫ pullback.fst π_R1' π_R1' = pullback.fst π_R_Ω π_R_Ω ≫ q_R1 :=
          pullback.lift_fst _ _ _
        rw [hfst_map, ← Category.assoc, pullback.lift_fst, hpb_R1.lift_fst]
      · rw [Category.assoc]
        have hsnd_map : q_P1 ≫ pullback.snd π_R1' π_R1' = pullback.snd π_R_Ω π_R_Ω ≫ q_R1 :=
          pullback.lift_snd _ _ _
        rw [hsnd_map, ← Category.assoc, pullback.lift_snd, hpb_R1.lift_fst]
    · intro s_cone
      dsimp only
      rw [← Category.assoc, pullback.lift_fst, hpb_R1.lift_snd]
    · intro s_cone m hm1 hm2
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        apply hpb_R1.hom_ext
        · have hfst_map : pullback.fst π_R_Ω π_R_Ω ≫ q_R1 = q_P1 ≫ pullback.fst π_R1' π_R1' :=
            (pullback.lift_fst _ _ _).symm
          rw [Category.assoc, hfst_map, ← Category.assoc m, hm1, hpb_R1.lift_fst]
        · rw [Category.assoc, hm2, hpb_R1.lift_snd]
      · rw [pullback.lift_snd]
        apply hpb_R1.hom_ext
        · have hsnd_map : pullback.snd π_R_Ω π_R_Ω ≫ q_R1 = q_P1 ≫ pullback.snd π_R1' π_R1' :=
            (pullback.lift_snd _ _ _).symm
          rw [Category.assoc, hsnd_map, ← Category.assoc m, hm1, hpb_R1.lift_fst]
        · rw [Category.assoc, hp_eq_Ω, hm2, hpb_R1.lift_snd]
  have hpb_diag : IsPullback q_R1 (pullback.diagonal π_R_Ω) (pullback.diagonal π_R1') q_P1 := by
    refine ⟨⟨by apply pullback.hom_ext <;> simp [q_P1]⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s_cone; exact s_cone.snd ≫ pullback.fst π_R_Ω π_R_Ω
    · intro s_cone; have h1 := congrArg (· ≫ pullback.fst π_R1' π_R1') s_cone.condition; simpa [q_P1, Category.assoc] using h1.symm
    · intro s_cone
      have h1 := congrArg (· ≫ pullback.fst π_R1' π_R1') s_cone.condition
      have h2 := congrArg (· ≫ pullback.snd π_R1' π_R1') s_cone.condition
      have heq_R : s_cone.snd ≫ pullback.fst π_R_Ω π_R_Ω = s_cone.snd ≫ pullback.snd π_R_Ω π_R_Ω := by
        apply hpb_R1.hom_ext; · simp only [q_P1, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h1 h2; exact h1.symm.trans h2
        · simp [Category.assoc, hp_eq_Ω]
      apply pullback.hom_ext <;> simp [heq_R]
    · intro s_cone m _ hm2; simpa [Category.assoc] using congrArg (· ≫ pullback.fst π_R_Ω π_R_Ω) hm2
  have hrange_P1 : Set.range q_P1.base = p_P1.base ⁻¹' {⟨s, hs1⟩} := by
    rw [← hpb_P1.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range hpb_P1.isoPullback.hom.base = Set.univ from hpb_P1.isoPullback.hom.homeomorph.range_eq_univ,
      Set.image_univ, Scheme.Pullback.range_fst]
    ext y; simp only [Set.mem_preimage, Set.mem_range]; constructor
    · rintro ⟨w, hw⟩; rw [← hw]; apply Subtype.ext; change U_1.ι.base (q_Ω1.base w) = s
      rw [← Scheme.Hom.comp_apply, hqΩ1_fac]; have hm := Set.mem_range_self (f := q_Ω.base) w; rwa [hqΩ_range, Set.mem_singleton_iff] at hm
    · intro hy; refine ⟨default, hy ▸ Subtype.ext ?_⟩; change U_1.ι.base (q_Ω1.base default) = s
      rw [← Scheme.Hom.comp_apply, hqΩ1_fac]; exact hfrom_Ω
  have hrange_diag : Set.range (pullback.diagonal π_R_Ω).base = q_P1.base ⁻¹' Set.range (pullback.diagonal π_R1').base := by
    rw [← hpb_diag.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range hpb_diag.isoPullback.hom.base = Set.univ from hpb_diag.isoPullback.hom.homeomorph.range_eq_univ,
      Set.image_univ, Scheme.Pullback.range_snd]
  constructor
  · intro hdiag_Ω ⟨z_1, hz1_not, hz1_eq⟩
    obtain ⟨z_Ω, rfl⟩ : z_1 ∈ Set.range q_P1.base := by rw [hrange_P1]; exact hz1_eq
    obtain ⟨r_Ω, rfl⟩ : z_Ω ∈ Set.range (pullback.diagonal π_R_Ω).base := by rw [hdiag_Ω]; trivial
    exact hz1_not ⟨q_R1.base r_Ω, by change (q_R1 ≫ pullback.diagonal π_R1').base r_Ω = _; rw [hpb_diag.w]; rfl⟩
  · intro hs1_u2; rw [Set.eq_univ_iff_forall]; intro z_Ω; rw [hrange_diag]; by_contra hnot; apply hs1_u2
    refine ⟨q_P1.base z_Ω, hnot, Subtype.ext ?_⟩; change U_1.ι.base (p_P1.base (q_P1.base z_Ω)) = s
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, hpb_P1.w, Category.assoc, hqΩ1_fac]
    have hm := Set.mem_range_self (f := q_Ω.base) ((pullback.fst π_R_Ω π_R_Ω ≫ p_R_Ω).base z_Ω); rwa [hqΩ_range, Set.mem_singleton_iff] at hm

/-- **Lemma 2.11** (Openness of the simply branched locus, inside `SimplyBranched.Deformation`). -/
theorem isOpen_simplyBranched {k : Type u} [Field k] [CharZero k]
    {S : Scheme.{u}} (sStr : S ⟶ Spec (.of k)) [IsLocallyNoetherian S]
    {X D : RelativeSmoothCurve S} (cov : RelativeCurveCover S X D) :
    IsOpen { s : S | (cov.fibre (S.fromSpecResidueField s)).IsSimplyBranched } := by
  let R_id := ramificationIdeal cov; let R := R_id.subscheme
  let ι_R := R_id.subschemeι; let p_R := ι_R ≫ X.str; let π_R := ι_R ≫ cov.toHom
  have instFinR : IsFinite p_R := isFinite_ramificationSubscheme sStr cov
  have instPropR : IsProper p_R := inferInstance
  let U_1_set : Set S := (p_R.base '' { r : R | ¬ UnramifiedAt p_R r })ᶜ
  have hU_1_open : IsOpen U_1_set := by
    rw [isOpen_compl_iff]; exact p_R.isClosedMap _ (AlgebraicGeometry.isOpen_setOf_unramifiedAt p_R).isClosed_compl
  let U_1 : S.Opens := ⟨U_1_set, hU_1_open⟩
  let D_1 : D.toScheme.Opens := D.str ⁻¹ᵁ U_1; let R_1 : R.Opens := p_R ⁻¹ᵁ U_1
  have hcomm_R : π_R ≫ D.str = p_R := by dsimp [π_R, p_R]; rw [Category.assoc, cov.over]
  have heq_R1 : R_1 = π_R ⁻¹ᵁ D_1 := by
    ext1; ext r; change p_R.base r ∈ U_1 ↔ D.str.base (π_R.base r) ∈ U_1; rw [← hcomm_R]; rfl
  have hR1_le : R_1 ≤ π_R ⁻¹ᵁ D_1 := heq_R1.le
  let π_R1' : R_1.toScheme ⟶ D_1.toScheme := π_R.resLE D_1 R_1 hR1_le
  let p_R1 : R_1.toScheme ⟶ U_1.toScheme := p_R ∣_ U_1
  have hur_R1 : Unramified (R_1.ι ≫ p_R) :=
    AlgebraicGeometry.unramified_ι_comp_of_forall_unramifiedAt p_R R_1 fun r hr => by by_contra hnot; exact hr ⟨r, hnot, rfl⟩
  have hfu_πR1' : FormallyUnramified π_R1' := by
    have hcomp_eq : π_R1' ≫ D_1.ι ≫ D.str = R_1.ι ≫ p_R := by
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hcomm_R]
    have hfu_comp : FormallyUnramified (π_R1' ≫ D_1.ι ≫ D.str) := by
      rw [hcomp_eq]; exact (AlgebraicGeometry.unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mp hur_R1 |>.2
    exact FormallyUnramified.of_comp π_R1' (D_1.ι ≫ D.str)
  have hmres_eq : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens),
      f ∣_ V = f.resLE V (f ⁻¹ᵁ V) le_rfl := by
    intro X Y f V; rw [← cancel_mono V.ι, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι]
  have hpb_pi : IsPullback R_1.ι π_R1' π_R D_1.ι := by
    have hres_pb : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens) (hU : U = f ⁻¹ᵁ V),
        IsPullback U.ι (f.resLE V U hU.le) f V.ι := by
      intro X Y f V U hU; subst hU; rw [← hmres_eq f V]; exact (isPullback_morphismRestrict f V).flip
    exact hres_pb π_R D_1 R_1 heq_R1
  have hlft_πR1' : LocallyOfFiniteType π_R1' := MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_pi inferInstance
  have hdiag_open : IsOpenImmersion (pullback.diagonal π_R1') := FormallyUnramified.isOpenImmersion_diagonal (f := π_R1')
  have hprop_πR1' : IsProper π_R1' := MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_pi inferInstance
  have hpb_pR1 : IsPullback R_1.ι p_R1 p_R U_1.ι := (isPullback_morphismRestrict p_R U_1).flip
  have hprop_pR1 : IsProper p_R1 := MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_pR1 inferInstance
  let P_1 := pullback π_R1' π_R1'; let p_P1 := pullback.fst π_R1' π_R1' ≫ p_R1
  have hprop_fst1 : IsProper (pullback.fst π_R1' π_R1') :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback π_R1' π_R1').flip hprop_πR1'
  have hprop_P1 : IsProper p_P1 := MorphismProperty.comp_mem @IsProper (pullback.fst π_R1' π_R1') p_R1 hprop_fst1 hprop_pR1
  let U_2_set : Set U_1.toScheme := (p_P1.base '' (Set.range (pullback.diagonal π_R1').base)ᶜ)ᶜ
  have hU_2_open : IsOpen U_2_set := by
    rw [isOpen_compl_iff]; exact p_P1.isClosedMap _ (IsOpenImmersion.isOpen_range _).isClosed_compl
  let U : Set S := U_1.ι.base '' U_2_set
  have hU_open : IsOpen U := U_1.ι.isOpenEmbedding.isOpenMap _ hU_2_open
  have heq_set : { s : S | (cov.fibre (S.fromSpecResidueField s)).IsSimplyBranched } = U := by
    ext s
    let κ : Type u := IsLocalRing.ResidueField (S.presheaf.stalk s); let Ω := AlgebraicClosure κ
    let instCharκ : CharZero κ := charZero_residueField_of_hom sStr s
    let instCharΩ : CharZero Ω := charZero_of_injective_ringHom (algebraMap κ Ω).injective
    let q_s := S.fromSpecResidueField s; let φ_Ω := Spec.map (CommRingCat.ofHom (algebraMap κ Ω))
    let q_Ω := φ_Ω ≫ q_s; let cov_s := cov.fibre q_s; let cov_Ω := cov.fibre q_Ω
    have hsb_Ω : cov_s.IsSimplyBranched ↔ cov_Ω.IsSimplyBranched :=
      fibre_baseChange_isSimplyBranched_iff cov q_s
    let R_id_Ω := ramificationIdealOfHom cov_Ω.toHom; let R_Ω := R_id_Ω.subscheme
    let ι_R_Ω := R_id_Ω.subschemeι; let p_R_Ω := ι_R_Ω ≫ (X.fibre q_Ω).str; let π_R_Ω := ι_R_Ω ≫ cov_Ω.toHom
    have hram_eq : R_id_Ω = R_id.comap (pullback.snd q_Ω X.str) := ramificationIdeal_baseChange_eq_comap q_Ω cov
    let e_sub : R_Ω ≅ pullback (pullback.snd q_Ω X.str) ι_R :=
      eqToIso (congrArg Scheme.IdealSheafData.subscheme hram_eq) ≪≫ R_id.comapIso (pullback.snd q_Ω X.str)
    let q_R_Ω : R_Ω ⟶ R := e_sub.hom ≫ pullback.snd _ _
    have hpb_R : IsPullback q_R_Ω p_R_Ω p_R q_Ω := by
      refine IsPullback.paste_vert ?_ (IsPullback.of_hasPullback q_Ω X.str).flip
      refine (IsPullback.of_hasPullback (pullback.snd q_Ω X.str) ι_R).flip.of_iso e_sub.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [q_R_Ω])
        (by
          change pullback.fst (pullback.snd q_Ω X.str) ι_R ≫ 𝟙 _ = e_sub.inv ≫ ι_R_Ω
          exact (Category.comp_id _).trans ((Iso.eq_inv_comp e_sub).mpr
            (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (R_id.comapIso_hom_fst (pullback.snd q_Ω X.str)))).trans
              (idealSheaf_eqToIso_hom_subschemeι hram_eq))))
        (by simp) (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
    have hqΩ_range : Set.range q_Ω.base = {s} := by
      ext y; simp only [q_Ω, Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨z, hz⟩ => hz ▸ Scheme.fromSpecResidueField_apply s (φ_Ω.base z), ?_⟩
      intro hy; exact ⟨default, hy.symm ▸ Scheme.fromSpecResidueField_apply s (φ_Ω.base default)⟩
    have hU1_iff : s ∈ U_1_set ↔ ∀ r_Ω : R_Ω, UnramifiedAt p_R_Ω r_Ω := by
      have hrange_R : Set.range q_R_Ω.base = p_R.base ⁻¹' {s} := by
        rw [← hpb_R.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          show Set.range hpb_R.isoPullback.hom.base = Set.univ from hpb_R.isoPullback.hom.homeomorph.range_eq_univ,
          Set.image_univ, Scheme.Pullback.range_fst, hqΩ_range]
      constructor
      · intro hs1 r_Ω; rw [AlgebraicGeometry.unramifiedAt_isPullback_iff hpb_R r_Ω]; by_contra hnot
        exact hs1 ⟨q_R_Ω.base r_Ω, hnot, by have hm := Set.mem_range_self (f := q_R_Ω.base) r_Ω; rwa [hrange_R] at hm⟩
      · intro hur ⟨r, hr_not, hrs⟩
        obtain ⟨r_Ω, rfl⟩ : r ∈ Set.range q_R_Ω.base := by rw [hrange_R]; exact hrs
        exact hr_not ((AlgebraicGeometry.unramifiedAt_isPullback_iff hpb_R r_Ω).mp (hur r_Ω))
    have hqX : q_R_Ω ≫ ι_R = ι_R_Ω ≫ pullback.snd q_Ω X.str := by
      calc q_R_Ω ≫ ι_R
          = e_sub.hom ≫ (pullback.snd (pullback.snd q_Ω X.str) ι_R ≫ ι_R) := Category.assoc _ _ _
        _ = e_sub.hom ≫ (pullback.fst (pullback.snd q_Ω X.str) ι_R ≫ pullback.snd q_Ω X.str) :=
            congrArg (e_sub.hom ≫ ·) pullback.condition.symm
        _ = (e_sub.hom ≫ pullback.fst (pullback.snd q_Ω X.str) ι_R) ≫ pullback.snd q_Ω X.str :=
            (Category.assoc _ _ _).symm
        _ = ι_R_Ω ≫ pullback.snd q_Ω X.str :=
            congrArg (fun f : R_Ω ⟶ pullback q_Ω X.str => f ≫ pullback.snd q_Ω X.str)
              (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (R_id.comapIso_hom_fst (pullback.snd q_Ω X.str)))).trans
                (idealSheaf_eqToIso_hom_subschemeι hram_eq))
    have hdiag_iff : ∀ hs1 : s ∈ U_1_set,
        (Set.range (pullback.diagonal π_R_Ω).base = Set.univ ↔ (⟨s, hs1⟩ : U_1.toScheme) ∈ U_2_set) := fun hs1 =>
      isOpen_simplyBranched_diag_iff cov U_1 hcomm_R hR1_le q_Ω s hqΩ_range
        (Scheme.fromSpecResidueField_apply s (φ_Ω.base default)) hs1 e_sub hqX hpb_R
    change cov_s.IsSimplyBranched ↔ s ∈ U
    have hsb_char := isSimplyBranched_iff_ramification_unramified_and_injective cov_Ω; dsimp only at hsb_char
    rw [hsb_Ω, hsb_char]
    exact ⟨fun ⟨hur_Ω, hdiag_Ω⟩ => let hs1 : s ∈ U_1_set := hU1_iff.mpr hur_Ω; ⟨⟨s, hs1⟩, (hdiag_iff hs1).mp hdiag_Ω, rfl⟩,
      fun ⟨⟨s', hs'⟩, hs'_u2, hs'_eq⟩ => by
        change U_1.ι.base ⟨s', hs'⟩ = s at hs'_eq; subst hs'_eq; exact ⟨hU1_iff.mp hs', (hdiag_iff hs').mpr hs'_u2⟩⟩
  rwa [heq_set]

end DistinctBranchPointsAndMain

end SimplyBranched.Deformation

namespace SimplyBranched

/-- **Lemma 2.11** (Openness of the simply branched locus, top-level wrapper for
`IncidenceVariety`). -/
theorem isOpen_simplyBranched {k : Type u} [Field k] [CharZero k]
    {S : Scheme.{u}} (sStr : S ⟶ Spec (.of k)) [IsLocallyNoetherian S]
    {X D : RelativeSmoothCurve S} (cov : RelativeCurveCover S X D) :
    IsOpen { s : S | (cov.fibre (S.fromSpecResidueField s)).IsSimplyBranched } :=
  SimplyBranched.Deformation.isOpen_simplyBranched sStr cov

end SimplyBranched