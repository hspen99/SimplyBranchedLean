/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterCoverGenSetup

/-!
# Generic-Fibre Factorization Helpers for `ℋ` and `curveBaseChange H L`

Provides the abstract categorical/scheme/subring-gluing helpers and the generic-fibre
factorization of `Spec (HyperellipticAffineRing c_L f_L) ⟶ curveBaseChange (projectiveLine K) L`
through `curveBaseChange H L` (equivariantly for the Galois action), supporting
`SimplyBranched.Conductors.DDMM.ClusterCoverGeneric`.
-/

@[expose] public noncomputable section
namespace SimplyBranched.Conductors.DDMM
open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField TensorProduct
universe u
/-! ## Section 1: Abstract Categorical, Scheme, and Algebraic Helpers -/
section AbstractGenericHelpers

lemma isPullback_pullbackMap_id {C : Type*} [Category C]
    {X Y Z S : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (s : S ⟶ Z)
    [HasPullback h s] [HasPullback g s] (h₁ : h ≫ 𝟙 Z = f ≫ g) (h₂ : s ≫ 𝟙 Z = 𝟙 S ≫ s) :
    IsPullback (pullback.fst h s) (pullback.map h s g s f (𝟙 S) (𝟙 Z) h₁ h₂) f (pullback.fst g s) := by
  have hfg : f ≫ g = h := h₁.symm.trans (Category.comp_id h)
  have houter : IsPullback (pullback.fst h s)
      (pullback.map h s g s f (𝟙 S) (𝟙 Z) h₁ h₂ ≫ pullback.snd g s) (f ≫ g) s := by
    rw [pullback.map_snd, Category.comp_id, hfg]; exact IsPullback.of_hasPullback h s
  exact houter.of_bot (pullback.map_fst _ _ _ _ _ _ _ _ _).symm (IsPullback.of_hasPullback g s)

lemma specMap_ringEquiv_comp_symm {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) = 𝟙 _ :=
  (spec_map_comp2_eq_one e.symm.toRingHom e.toRingHom (RingHom.id B) e.apply_symm_apply).trans (by rw [CommRingCat.ofHom_id, Spec.map_id])
lemma isIso_specMap_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  ⟨⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom), specMap_ringEquiv_comp_symm e, specMap_ringEquiv_comp_symm e.symm⟩⟩
private lemma isIso_specMap_tensorEquiv {K' L' A B : Type u}
    [CommRing K'] [CommRing L'] [CommRing A] [CommRing B] [Algebra K' L'] [Algebra K' A] (e : (A ⊗[K'] L') ≃+* B) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  ⟨⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom),
    (spec_map_comp2_eq_one e.symm.toRingHom e.toRingHom (RingHom.id B) e.apply_symm_apply).trans (by rw [CommRingCat.ofHom_id, Spec.map_id]),
    (spec_map_comp2_eq_one e.toRingHom e.symm.toRingHom (RingHom.id (A ⊗[K'] L')) e.symm_apply_apply).trans (by rw [CommRingCat.ofHom_id, Spec.map_id])⟩⟩

set_option backward.isDefEq.respectTransparency false in
private lemma a1SpecIso_baseChange_fst {K L : Type u} [Field K] [Field L] [Algebra K L] :
    (A1SpecIso L).inv ≫ (A1Open (Spec (.of L))).ι ≫ (projectiveLineBaseChangeIso (K := K) (L := L)).hom ≫
      pullback.fst (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K L))) ≫
        (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι := by
  apply pullback.hom_ext
  · change _ ≫ (projectiveLine K).str = _ ≫ (projectiveLine K).str
    simp only [Category.assoc]
    rw [pullback.condition (f := (projectiveLine K).str) (g := Spec.map (CommRingCat.ofHom (algebraMap K L))),
      ← Category.assoc (projectiveLineBaseChangeIso (K := K) (L := L)).hom (pullback.snd _ _),
      projectiveLineBaseChangeIso_over, ← Category.assoc (A1Open (Spec (.of L))).ι (projectiveLine L).str,
      ← ddmmA1SpecIso_hom_over L, ← ddmmA1SpecIso_hom_over K]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact spec_map_comp2_eq_comp2 (algebraMap K L) (algebraMap L L[X])
      (algebraMap K K[X]) (Polynomial.mapRingHom (algebraMap K L)) fun c => by
        change Polynomial.C (algebraMap K L c) = Polynomial.mapRingHom (algebraMap K L) (Polynomial.C c)
        rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
  · simp only [Category.assoc, projectiveLineBaseChangeIso_toIntegral]
    let u1 := ULift.{u} (Fin 1)
    let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) := MvPolynomial.gradedAlgebra
    let mvEq (F : Type u) [Field F] := (MvPolynomial.uniqueAlgEquiv F u1).toRingEquiv.toRingHom
    have hfac : ∀ (F : Type u) [Field F],
        (A1SpecIso F).inv ≫ (A1Open (Spec (.of F))).ι ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of F)) =
        Spec.map (CommRingCat.ofHom (mvEq F)) ≫ (AffineSpace.SpecIso u1 (.of F)).inv ≫
          AffineSpace.toSpecMvPoly u1 (Spec (.of F)) ≫ (projectiveSpaceOver.chartIsoBasicOpen 1 0 e0).hom ≫
          (Proj.basicOpen (Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1) (MvPolynomial.X 0)).ι := by
      intro F _; dsimp only [A1SpecIso, A1Open, mvEq]
      simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.op_inv, Quiver.Hom.unop_op, Scheme.Spec_map, Category.assoc]
      rw [← Category.assoc (projectiveSpaceOver.standardChartIso 1 0 e0 (Spec (.of F))).hom,
        projectiveSpaceOver.standardChartIso_hom_ι 1 0 e0 (Spec (.of F)),
        projectiveSpaceOver.affineChart_toIntegralAtUniverse 1 0 e0 (Spec (.of F))]; rfl
    rw [hfac L, hfac K]
    suffices h : Spec.map (CommRingCat.ofHom (mvEq L)) ≫ (AffineSpace.SpecIso u1 (.of L)).inv ≫
        AffineSpace.toSpecMvPoly u1 (Spec (.of L)) =
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K L))) ≫
        Spec.map (CommRingCat.ofHom (mvEq K)) ≫ (AffineSpace.SpecIso u1 (.of K)).inv ≫
        AffineSpace.toSpecMvPoly u1 (Spec (.of K)) by
      simpa only [Category.assoc] using congrArg (· ≫ (projectiveSpaceOver.chartIsoBasicOpen 1 0 e0).hom ≫
        (Proj.basicOpen (Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1) (MvPolynomial.X 0)).ι) h
    apply (AffineSpace.toSpecMvPolyIntEquiv u1).injective
    funext ⟨i⟩; fin_cases i
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp,
      AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp,
      AffineSpace.toSpecMvPolyIntEquiv_comp, ← AffineSpace.coord, ← AffineSpace.coord,
      AffineSpace.SpecIso_inv_appTop_coord, AffineSpace.SpecIso_inv_appTop_coord,
      ← CommRingCat.comp_apply _ (Spec.map (CommRingCat.ofHom (mvEq L))).appTop, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply, ← CommRingCat.comp_apply _ (Spec.map (CommRingCat.ofHom (mvEq K))).appTop,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply,
      ← CommRingCat.comp_apply _ (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K L)))).appTop,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    congr 1; simp [mvEq]

private lemma hyperellipticEquivQuadSubalgebra_val {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {L : IntermediateField K (NormedAlgCl K)} (c : K) (f : K[X])
    (u : HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))) :
    ((hyperellipticEquivQuadSubalgebra (L := L) c f u).1 : CoverAmbientField L c f) =
      ⟨algebraMap L[X] (RatFunc L) (hyperellipticEquivQuadExt _ _ u).fst,
       algebraMap L[X] (RatFunc L) (hyperellipticEquivQuadExt _ _ u).snd⟩ := by
  dsimp only [hyperellipticEquivQuadSubalgebra, RingEquiv.trans_apply]; refine QuadExt.ext ?_ ?_
  · change ((quadExtCongr _ (quadExtEquiv (polyEquivP1A1Ring L).toRingEquiv _ _)).fst : RatFunc L) = _
    rw [quadExtCongr_fst]; exact polyEquivP1A1Ring_coe _
  · change ((quadExtCongr _ (quadExtEquiv (polyEquivP1A1Ring L).toRingEquiv _ _)).snd : RatFunc L) = _
    rw [quadExtCongr_snd]; exact polyEquivP1A1Ring_coe _

lemma hyperellipticEquivQuadSubalgebra_algebraMap_poly {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {L : IntermediateField K (NormedAlgCl K)} (c : K) (f : K[X]) (q : L[X]) :
    ((hyperellipticEquivQuadSubalgebra (L := L) c f
        (algebraMap L[X] (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))) q)).1 :
        CoverAmbientField L c f) = ⟨algebraMap L[X] (RatFunc L) q, 0⟩ := by
  rw [hyperellipticEquivQuadSubalgebra_val, (hyperellipticEquivQuadExt _ _).commutes q]; exact QuadExt.ext rfl (map_zero _)

private lemma hyperellipticEquivQuadSubalgebra_algebraMap_L {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {L : IntermediateField K (NormedAlgCl K)} (c : K) (f : K[X]) (a : L) :
    ((hyperellipticEquivQuadSubalgebra (L := L) c f
        (algebraMap L (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))) a)).1 :
        CoverAmbientField L c f) = ⟨ratC a, 0⟩ := by
  have h := hyperellipticEquivQuadSubalgebra_algebraMap_poly (L := L) c f (algebraMap L L[X] a)
  rwa [← IsScalarTower.algebraMap_apply L L[X] (HyperellipticAffineRing _ _) a,
       ← IsScalarTower.algebraMap_apply L L[X] (RatFunc L) a] at h

private lemma hyperellipticEquivQuadExt_Y {F : Type u} [Field F] (c : F) (f : F[X]) :
    hyperellipticEquivQuadExt c f (hyperellipticY c f) = quadExtGen (Polynomial.C c * f) :=
  hyperellipticLift_Y c f (quadExtGen (Polynomial.C c * f)) (quadExtGen_sq (Polynomial.C c * f))

private lemma hyperellipticEquivQuadExt_add_mul_Y {F : Type u} [Field F] (c : F) (f : F[X]) (p q : F[X]) :
    hyperellipticEquivQuadExt c f
        (algebraMap F[X] (HyperellipticAffineRing c f) p + algebraMap F[X] (HyperellipticAffineRing c f) q * hyperellipticY c f) =
      ⟨p, q⟩ := by
  rw [map_add, map_mul, (hyperellipticEquivQuadExt c f).commutes p, (hyperellipticEquivQuadExt c f).commutes q, hyperellipticEquivQuadExt_Y]
  exact QuadExt.ext (by change p + (q * 0 + _ * 0 * 1) = p; ring) (by change 0 + (q * 1 + 0 * 0) = q; ring)

section SpecOpenCoverGlue

variable {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
  (D : SubringGlueData L' F) {A0 : Subalgebra L' F} {ι : Type u} (idx : ι → D.J)
  (hA0 : ∀ s : ι, A0 ≤ D.A (idx s)) (h : ι → A0)
  (hloc : ∀ s : ι, let _ : Algebra A0 (D.A (idx s)) := (Subalgebra.inclusion (hA0 s)).toAlgebra
    IsLocalization.Away (h s) (D.A (idx s)))
  (hcov : ∀ P : PrimeSpectrum A0, ∃ s : ι, h s ∉ P.asIdeal)

set_option backward.isDefEq.respectTransparency false in
lemma specOpenCover_glue_compat_sup (s₁ s₂ : ι) :
    let 𝒲 := specOpenCoverOfLocalizations (R := L') (F := F) (A := A0) (ι := ι)
      (fun s => D.A (idx s)) hA0 h hloc hcov
    pullback.fst (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι (idx s₁) = pullback.snd (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι (idx s₂) := by
  intro 𝒲
  let i₁ := idx s₁; let i₂ := idx s₂; let B12 : Subalgebra L' F := D.A i₁ ⊔ D.A i₂
  let inc1 : D.A i₁ →+* B12 := (Subalgebra.inclusion (le_sup_left : D.A i₁ ≤ B12)).toRingHom
  let inc2 : D.A i₂ →+* B12 := (Subalgebra.inclusion (le_sup_right : D.A i₂ ≤ B12)).toRingHom
  let P : Scheme.{u} := pullback (𝒲.f s₁) (𝒲.f s₂)
  let g12 : Spec (.of B12) ⟶ P :=
    pullback.lift (Spec.map (CommRingCat.ofHom inc1)) (Spec.map (CommRingCat.ofHom inc2))
      (spec_map_comp2_eq_comp2 (Subalgebra.inclusion (hA0 s₁)).toRingHom inc1
        (Subalgebra.inclusion (hA0 s₂)).toRingHom inc2 fun _ => Subtype.ext rfl)
  have hg_fst : g12 ≫ pullback.fst (𝒲.f s₁) (𝒲.f s₂) = Spec.map (CommRingCat.ofHom inc1) := pullback.lift_fst _ _ _
  have _ : IsOpenImmersion (𝒲.f s₁) := 𝒲.map_prop s₁; have _ : IsOpenImmersion (𝒲.f s₂) := 𝒲.map_prop s₂
  have _ : IsOpenImmersion g12 := by
    have h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom inc1)) := by
      let _ : Algebra (D.A i₁) B12 := (Subalgebra.inclusion (le_sup_left : D.A i₁ ≤ B12)).toAlgebra
      have _ : IsLocalization.Away (D.loc i₁ i₂) B12 := D.isLoc i₁ i₂; exact IsOpenImmersion.of_isLocalization (D.loc i₁ i₂)
    have _ : IsOpenImmersion (g12 ≫ pullback.fst (𝒲.f s₁) (𝒲.f s₂)) := hg_fst.symm ▸ h1
    exact IsOpenImmersion.of_comp _ (pullback.fst (𝒲.f s₁) (𝒲.f s₂))
  have _ : Nonempty (Spec (.of B12)) := ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B12)⟩
  have _ : Nonempty P := ⟨g12.base ⟨⊥, Ideal.isPrime_bot⟩⟩
  have _ : IrreducibleSpace P := irreducibleSpace_of_isOpenEmbedding (pullback.fst (𝒲.f s₁) (𝒲.f s₂) ≫ 𝒲.f s₁).isOpenEmbedding
  have _ : IsDominant g12 := isDominant_of_openImmersion_irreducible g12
  have _ : IsReduced P := isReduced_of_isOpenImmersion (pullback.fst (𝒲.f s₁) (𝒲.f s₂) ≫ 𝒲.f s₁)
  refine ext_of_isDominant_of_isSeparated D.str ?_ g12 ?_
  · have h1 : D.ι i₁ ≫ D.str = 𝒲.f s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap L' A0)) :=
      (D.ι_str i₁).trans (spec_map_comp2_eq_one (algebraMap L' A0)
        (Subalgebra.inclusion (hA0 s₁)).toRingHom (algebraMap L' (D.A i₁)) fun _ => Subtype.ext rfl).symm
    have h2 : D.ι i₂ ≫ D.str = 𝒲.f s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap L' A0)) :=
      (D.ι_str i₂).trans (spec_map_comp2_eq_one (algebraMap L' A0)
        (Subalgebra.inclusion (hA0 s₂)).toRingHom (algebraMap L' (D.A i₂)) fun _ => Subtype.ext rfl).symm
    rw [Category.assoc, Category.assoc, h1, h2, ← Category.assoc, ← Category.assoc, pullback.condition]
  · have hL : g12 ≫ pullback.fst (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι i₁ = D.toSchemeGlueData.f i₁ i₂ ≫ D.ι i₁ := by
      rw [← Category.assoc, pullback.lift_fst]; rfl
    have hR : g12 ≫ pullback.snd (𝒲.f s₁) (𝒲.f s₂) ≫ D.ι i₂ =
        D.toSchemeGlueData.t i₁ i₂ ≫ D.toSchemeGlueData.f i₂ i₁ ≫ D.ι i₂ := by
      rw [← Category.assoc, pullback.lift_snd, ← Category.assoc]
      exact congrArg (· ≫ D.ι i₂) (spec_map_comp2_eq_one
        (Subalgebra.inclusion (le_sup_left : D.A i₂ ≤ D.A i₂ ⊔ D.A i₁)).toRingHom
        (Subalgebra.inclusion (le_of_eq (sup_comm (D.A i₂) (D.A i₁)))).toRingHom inc2 fun _ => Subtype.ext rfl).symm
    exact hL.trans ((D.toSchemeGlueData.glue_condition i₁ i₂).symm.trans hR.symm)

lemma specOpenCover_glue_isOpenImmersion :
    let 𝒲 := specOpenCoverOfLocalizations (R := L') (F := F) (A := A0) (ι := ι)
      (fun s => D.A (idx s)) hA0 h hloc hcov
    IsOpenImmersion (𝒲.glueMorphisms (fun s => D.ι (idx s))
      (specOpenCover_glue_compat_sup D idx hA0 h hloc hcov)) := by
  intro 𝒲
  let φ : Spec (.of A0) ⟶ D.glued :=
    𝒲.glueMorphisms (fun s => D.ι (idx s)) (specOpenCover_glue_compat_sup D idx hA0 h hloc hcov)
  have hglue : ∀ s : ι, 𝒲.f s ≫ φ = D.ι (idx s) := fun s => 𝒲.ι_glueMorphisms _ _ s
  refine isOpenImmersion_of_openCover_injective 𝒲 φ (fun (s : ι) =>
    (hglue s).symm ▸ D.toSchemeGlueData.ι_isOpenImmersion (idx s)) ?_
  intro x₁ x₂ hx
  obtain ⟨(s₁ : ι), y₁, rfl⟩ := 𝒲.exists_eq x₁; obtain ⟨(s₂ : ι), y₂, rfl⟩ := 𝒲.exists_eq x₂
  have hy : (D.ι (idx s₁)).base y₁ = (D.ι (idx s₂)).base y₂ :=
    (congrArg (fun m : Spec (.of (D.A (idx s₁))) ⟶ D.glued => m.base y₁) (hglue s₁)).symm.trans <|
      hx.trans (congrArg (fun m : Spec (.of (D.A (idx s₂))) ⟶ D.glued => m.base y₂) (hglue s₂))
  let i₁ : D.toSchemeGlueData.J := idx s₁; let i₂ : D.toSchemeGlueData.J := idx s₂
  have hpb : IsPullback (D.toSchemeGlueData.f i₁ i₂)
      (D.toSchemeGlueData.t i₁ i₂ ≫ D.toSchemeGlueData.f i₂ i₁) (D.ι i₁) (D.ι i₂) :=
    ⟨⟨(D.toSchemeGlueData.glue_condition i₁ i₂).symm.trans (Category.assoc _ _ _).symm⟩,
      ⟨D.toSchemeGlueData.vPullbackConeIsLimit i₁ i₂⟩⟩
  obtain ⟨w, hw1, hw2⟩ := Scheme.exists_preimage_of_isPullback hpb y₁ y₂ hy
  have hcomm : D.toSchemeGlueData.f i₁ i₂ ≫ 𝒲.f s₁ =
      (D.toSchemeGlueData.t i₁ i₂ ≫ D.toSchemeGlueData.f i₂ i₁) ≫ 𝒲.f s₂ :=
    spec_map_comp2_eq_comp3 (Subalgebra.inclusion (hA0 s₁)).toRingHom
      (Subalgebra.inclusion (le_sup_left : D.A (idx s₁) ≤ D.A (idx s₁) ⊔ D.A (idx s₂))).toRingHom
      (Subalgebra.inclusion (hA0 s₂)).toRingHom
      (Subalgebra.inclusion (le_sup_left : D.A (idx s₂) ≤ D.A (idx s₂) ⊔ D.A (idx s₁))).toRingHom
      (Subalgebra.inclusion (le_of_eq (sup_comm (D.A (idx s₂)) (D.A (idx s₁))))).toRingHom fun _ => Subtype.ext rfl
  exact (congrArg (𝒲.f s₁).base hw1.symm).trans <|
    (congrArg (fun m : D.toSchemeGlueData.V (i₁, i₂) ⟶ Spec (.of A0) => m.base w) hcomm).trans
      (congrArg (𝒲.f s₂).base hw2)

lemma specOpenCover_glue_str_sup :
    let 𝒲 := specOpenCoverOfLocalizations (R := L') (F := F) (A := A0) (ι := ι)
      (fun s => D.A (idx s)) hA0 h hloc hcov
    𝒲.glueMorphisms (fun s => D.ι (idx s)) (specOpenCover_glue_compat_sup D idx hA0 h hloc hcov) ≫ D.str =
      Spec.map (CommRingCat.ofHom (algebraMap L' A0)) := by
  intro 𝒲; refine 𝒲.hom_ext _ _ fun (s : ι) => ?_
  have hglue : 𝒲.f s ≫ 𝒲.glueMorphisms (fun t => D.ι (idx t))
      (specOpenCover_glue_compat_sup D idx hA0 h hloc hcov) = D.ι (idx s) := 𝒲.ι_glueMorphisms _ _ s
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ D.str) hglue).trans <|
    (D.ι_str (idx s)).trans (spec_map_comp2_eq_one (algebraMap L' A0) (Subalgebra.inclusion (hA0 s)).toRingHom
      (algebraMap L' (D.A (idx s))) fun _ => Subtype.ext rfl).symm

end SpecOpenCoverGlue

def subalgebraBaseChangeLocMap {R L' F E : Type u}
    [CommRing R] [Field L'] [CommRing F] [CommRing E] [Algebra R L'] [Algebra R F] [Algebra L' F] [IsScalarTower R L' F]
    [Algebra R E] [Algebra L' E] [IsScalarTower R L' E]
    (ιFE : F →+* E) (hιFE_L : ∀ a : L', ιFE (algebraMap L' F a) = algebraMap L' E a)
    {A : Subalgebra R F} {B : Subalgebra R E} (φ : A →+* B) (hφ : ∀ x, (φ x : E) = ιFE x.1) :
    subalgebraBaseChangeLoc (L := L') A →+* subalgebraBaseChangeLoc (L := L') B :=
  { toFun := fun a => ⟨ιFE a.1, Algebra.adjoin_induction
      (fun z hz => by rw [← hφ ⟨z, hz⟩]; exact le_subalgebraBaseChangeLoc (L := L') B (φ ⟨z, hz⟩).2)
      (fun r => by rw [hιFE_L r]; exact (subalgebraBaseChangeLoc (L := L') B).algebraMap_mem r)
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) a.2⟩
    map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
    map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }

def subalgebraBaseChangeLocAut {R L' E : Type u}
    [CommRing R] [Field L'] [CommRing E] [Algebra R L'] [Algebra R E] [Algebra L' E] [IsScalarTower R L' E]
    (B : Subalgebra R E) (τ : E ≃+* E) (αL : L' ≃+* L')
    (hαL : ∀ a : L', τ (algebraMap L' E a) = algebraMap L' E (αL a)) (hB : ∀ x : E, x ∈ B → τ x ∈ B) :
    subalgebraBaseChangeLoc (L := L') B →+* subalgebraBaseChangeLoc (L := L') B :=
  { toFun := fun x => ⟨τ x.1, Algebra.adjoin_induction
      (fun z hz => le_subalgebraBaseChangeLoc (L := L') B (hB z hz))
      (fun a => by rw [hαL]; exact (subalgebraBaseChangeLoc (L := L') B).algebraMap_mem (αL a))
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) x.2⟩
    map_one' := Subtype.ext (map_one τ), map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _),
    map_zero' := Subtype.ext (map_zero τ), map_add' := fun _ _ => Subtype.ext (map_add τ _ _) }

lemma subringGlueData_ι_pullbackLocIso_inv_map {R L' F E : Type u}
    [CommRing R] [Field L'] [Field F] [Field E] [Algebra R L'] [Algebra R F] [Algebra L' F] [IsScalarTower R L' F]
    [Algebra R E] [Algebra L' E] [IsScalarTower R L' E]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L') (DM : SubringGlueData R F) (DH : SubringGlueData R E)
    (π : DH.glued ⟶ DM.glued) (hπ_str : π ≫ DM.str = DH.str) (iH : DH.J) (iM : DM.J)
    (ιFE : F →+* E) (hιFE_L : ∀ a : L', ιFE (algebraMap L' F a) = algebraMap L' E a)
    (φ : DM.A iM →+* DH.A iH) (hφ_val : ∀ x, (φ x : E) = ιFE x.1)
    (hπ_i : DH.ι iH ≫ π = Spec.map (CommRingCat.ofHom φ) ≫ DM.ι iM)
    (φL : (DM.baseChangeLoc hlocL).A iM →+* (DH.baseChangeLoc hlocL).A iH)
    (hφL_val : ∀ x, (φL x : E) = ιFE x.1) :
    (DH.baseChangeLoc hlocL).ι iH ≫ (DH.pullbackLocIso hlocL).inv ≫
      pullback.map DH.str (Spec.map (CommRingCat.ofHom (algebraMap R L')))
        DM.str (Spec.map (CommRingCat.ofHom (algebraMap R L')))
        π (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hπ_str]) (by simp) =
      Spec.map (CommRingCat.ofHom φL) ≫ (DM.baseChangeLoc hlocL).ι iM ≫ (DM.pullbackLocIso hlocL).inv := by
  rw [← Category.assoc, DH.ι_pullbackLocIso_inv hlocL iH, DM.ι_pullbackLocIso_inv hlocL iM]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [hπ_i, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ DM.ι iM) (spec_map_comp2_eq_comp2 φ (subalgebraBaseChangeLocIncl (L := L') (DH.A iH))
      (subalgebraBaseChangeLocIncl (L := L') (DM.A iM)) φL fun x =>
        Subtype.ext (by change (φ x : E) = (φL ⟨x.1, le_subalgebraBaseChangeLoc _ x.2⟩ : E); rw [hφ_val, hφL_val]))
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
    exact (spec_map_comp2_eq_one (algebraMap L' ((DM.baseChangeLoc hlocL).A iM)) φL
      (algebraMap L' ((DH.baseChangeLoc hlocL).A iH)) fun a => Subtype.ext (by
        change (φL (algebraMap L' _ a) : E) = algebraMap L' E a
        rw [hφL_val, Subalgebra.coe_algebraMap, hιFE_L])).symm

lemma subringGlueData_ι_pullbackLocIso_inv_gluedAut_fixed {R L' E : Type u}
    [CommRing R] [Field L'] [Field E] [Algebra R L'] [Algebra R E] [Algebra L' E] [IsScalarTower R L' E]
    {ϖ : R} (hlocL : IsLocalization.Away ϖ L') (D : SubringGlueData R E)
    (τ : E ≃+* E) (π : D.J ≃ D.J) (hτ : ∀ i : D.J, ∀ x : E, x ∈ D.A (π i) ↔ τ x ∈ D.A i)
    (αR : R ≃+* R) (αL : L' ≃+* L') (hαL : ∀ a : L', τ (algebraMap L' E a) = algebraMap L' E (αL a))
    (hstr : (D.gluedAut τ π hτ).hom ≫ D.str = D.str ≫ Spec.map (CommRingCat.ofHom αR.toRingHom))
    (hcommL : Spec.map (CommRingCat.ofHom (algebraMap R L')) ≫ Spec.map (CommRingCat.ofHom αR.toRingHom) =
      Spec.map (CommRingCat.ofHom αL.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R L')))
    (i0 : D.J) (hi0 : π i0 = i0) (gal_i0 : (D.baseChangeLoc hlocL).A i0 →+* (D.baseChangeLoc hlocL).A i0)
    (hgal_val : ∀ x, (gal_i0 x : E) = τ x.1) :
    (D.baseChangeLoc hlocL).ι i0 ≫ (D.pullbackLocIso hlocL).inv ≫
      pullback.map D.str (Spec.map (CommRingCat.ofHom (algebraMap R L')))
        D.str (Spec.map (CommRingCat.ofHom (algebraMap R L')))
        (D.gluedAut τ π hτ).hom (Spec.map (CommRingCat.ofHom αL.toRingHom))
        (Spec.map (CommRingCat.ofHom αR.toRingHom)) hstr.symm hcommL =
      Spec.map (CommRingCat.ofHom gal_i0) ≫ (D.baseChangeLoc hlocL).ι i0 ≫ (D.pullbackLocIso hlocL).inv := by
  rw [← Category.assoc, D.ι_pullbackLocIso_inv hlocL i0]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [D.ι_gluedAut_hom τ π hτ i0, ← Category.assoc, ← Category.assoc]
    have hspec : ∀ {j : D.J} (hj : j = i0)
        (f₁ : D.A j →+* (D.baseChangeLoc hlocL).A i0) (f₂ : D.A i0 →+* (D.baseChangeLoc hlocL).A i0),
        (∀ (x : D.A j) (y : D.A i0), (x : E) = (y : E) → (f₁ x : E) = (f₂ y : E)) →
        Spec.map (CommRingCat.ofHom f₁) ≫ D.ι j = Spec.map (CommRingCat.ofHom f₂) ≫ D.ι i0 := by
      intro j hj f₁ f₂ hf; subst hj
      exact congrArg (· ≫ D.ι j) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext (hf x x rfl))))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine hspec hi0 _ _ fun x y hxy => ?_
    change τ x.1 = (gal_i0 ⟨y.1, le_subalgebraBaseChangeLoc _ y.2⟩ : E); rw [hgal_val, hxy]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    exact spec_map_comp2_eq_comp2 αL.toRingHom (algebraMap L' ((D.baseChangeLoc hlocL).A i0))
      (algebraMap L' ((D.baseChangeLoc hlocL).A i0)) gal_i0 fun a => Subtype.ext (by
        change algebraMap L' E (αL a) = (gal_i0 (algebraMap L' _ a) : E)
        rw [hgal_val, Subalgebra.coe_algebraMap, hαL])

end AbstractGenericHelpers

/-! ## Section 2: Factorizations Through `curveBaseChange H L` -/

section GenericFactorH

def coverGen_tail {K L : Type u} [Field K] [Field L] [Algebra K L] :
    Spec (.of L[X]) ⟶ curveBaseChange (projectiveLine K) L :=
  (A1SpecIso L).inv ≫ (A1Open (Spec (.of L))).ι ≫ (projectiveLineBaseChangeIso (K := K) (L := L)).hom

def coverGen_f0 {K L : Type u} [Field K] [Field L] [Algebra K L] (c : K) (f : K[X]) :
    Spec (.of (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L)))) ⟶
      curveBaseChange (projectiveLine K) L :=
  Spec.map (CommRingCat.ofHom (algebraMap L[X] (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))))) ≫
    coverGen_tail (K := K) (L := L)

set_option backward.isDefEq.respectTransparency false in
lemma coverGen_f0_snd {K L : Type u} [Field K] [Field L] [Algebra K L] (c : K) (f : K[X]) :
    coverGen_f0 (L := L) c f ≫
      pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      Spec.map (CommRingCat.ofHom (algebraMap L[X] (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L L[X])) := by
  dsimp only [coverGen_f0, coverGen_tail]
  rw [Category.assoc, Category.assoc, Category.assoc, projectiveLineBaseChangeIso_over,
    ← ddmmA1SpecIso_hom_over L, ← Category.assoc (A1SpecIso L).inv, Iso.inv_hom_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
lemma ι_false_p1GlueIsoBaseChange {K L : Type u} [Field K] [Field L] [Algebra K L] :
    (p1GlueData L).ι ⟨false⟩ ≫ (p1GlueIsoBaseChange (K := K) (L := L)).hom =
      Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring L).toRingHom) ≫ coverGen_tail (K := K) (L := L) := by
  dsimp only [p1GlueIsoBaseChange, Iso.trans_hom, coverGen_tail]
  rw [← Category.assoc, ι_false_p1GlueIsoProjectiveLine L]; simp only [Category.assoc]

def coverGen_πHL {K L : Type u} [Field K] [Field L] [Algebra K L]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K)) :
    curveBaseChange H L ⟶ curveBaseChange (projectiveLine K) L :=
  pullback.map H.str _ (projectiveLine K).str _ π_H.toHom (𝟙 _) (𝟙 _) (by rw [Category.comp_id, π_H.over]) (by simp)

lemma coverGen_πHL_isFinite {K L : Type u} [Field K] [Field L] [Algebra K L]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K)) : IsFinite (coverGen_πHL (L := L) π_H) := by
  have _ : IsFinite π_H.toHom := π_H.finite
  exact MorphismProperty.of_isPullback (isPullback_pullbackMap_id π_H.toHom (projectiveLine K).str H.str
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) (by rw [Category.comp_id, π_H.over]) (by simp)) inferInstance

set_option backward.isDefEq.respectTransparency false in
lemma coverGen_eK_over {K : Type u} [Field K] {H : SmoothCurve K}
    (π_H : CurveCover K H (projectiveLine K)) (c : K) (f : K[X])
    (e_K : (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))).toScheme ≅ Spec (.of (HyperellipticAffineRing c f)))
    (he_K : e_K.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K[X] (HyperellipticAffineRing c f))) =
      π_H.toHom.resLE (A1Open (Spec (.of K))) (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))) le_rfl ≫ (A1SpecIso K).hom) :
    Spec.map (CommRingCat.ofHom (algebraMap K (HyperellipticAffineRing c f))) ≫ 𝟙 (Spec (.of K)) =
      (e_K.inv ≫ (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))).ι) ≫ H.str := by
  symm
  let U_K : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K))
  let W_K : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ U_K
  have hres : W_K.ι ≫ π_H.toHom = π_H.toHom.resLE U_K W_K le_rfl ≫ U_K.ι :=
    (π_H.toHom.resLE_comp_ι (U := U_K) (V := W_K) le_rfl).symm
  have he_inv : e_K.inv ≫ π_H.toHom.resLE U_K W_K le_rfl ≫ (A1SpecIso K).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (HyperellipticAffineRing c f))) := by
    rw [← he_K, Iso.inv_hom_id_assoc]
  rw [Category.comp_id, Category.assoc, ← π_H.over, ← Category.assoc W_K.ι, hres,
    Category.assoc (π_H.toHom.resLE U_K W_K le_rfl), ← ddmmA1SpecIso_hom_over K,
    ← Category.assoc (π_H.toHom.resLE U_K W_K le_rfl), ← Category.assoc e_K.inv, he_inv]
  exact spec_map_comp2_eq_one (algebraMap K K[X])
    (algebraMap K[X] (HyperellipticAffineRing c f)) (algebraMap K (HyperellipticAffineRing c f)) fun _ => rfl

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)}

def coverGen_galBA1 (c : K) (f : K[X]) (σ : L ≃ₐ[K] L) :
    quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f) ≃+*
      quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f) :=
  have hgal_A1 : ∀ (τ : L ≃ₐ[K] L) a, a ∈ p1A1Ring L → galRatFunc τ a ∈ p1A1Ring L := fun τ a ha =>
    Algebra.adjoin_induction
      (fun _ hy => by rw [Set.mem_singleton_iff.mp hy, galRatFunc_ratX]; exact Algebra.subset_adjoin (Set.mem_singleton _))
      (fun b => by change galRatFunc τ (ratC b) ∈ p1A1Ring L; rw [galRatFunc_ratC]; exact (p1A1Ring L).algebraMap_mem _)
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
      (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) ha
  { toFun := fun x => ⟨galQuadExt c f σ⁻¹ x.1, by rw [galQuadExt_fst]; exact hgal_A1 σ⁻¹ _ x.2.1, by rw [galQuadExt_snd]; exact hgal_A1 σ⁻¹ _ x.2.2⟩
    invFun := fun x => ⟨galQuadExt c f σ x.1, by rw [galQuadExt_fst]; exact hgal_A1 σ _ x.2.1, by rw [galQuadExt_snd]; exact hgal_A1 σ _ x.2.2⟩
    left_inv := fun x => Subtype.ext (by change ((galQuadExt c f σ⁻¹).trans (galQuadExt c f σ)) x.1 = x.1; rw [← galQuadExt_mul, mul_inv_cancel, galQuadExt_one]; rfl)
    right_inv := fun x => Subtype.ext (by change ((galQuadExt c f σ).trans (galQuadExt c f σ⁻¹)) x.1 = x.1; rw [← galQuadExt_mul, inv_mul_cancel, galQuadExt_one]; rfl)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }

lemma coverGen_B_A1_cover_hcov (c : K) (f : K[X]) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (P : PrimeSpectrum (quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f))) :
    ∃ s : ProperCluster L f,
      (⟨algebraMap (RatFunc L) (CoverAmbientField L c f) (∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s, (ratX L - ratC r)),
        prod_mem fun r _ => sub_mem (Algebra.subset_adjoin (Set.mem_singleton _)) ((p1A1Ring L).algebraMap_mem r),
        zero_mem _⟩ : quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)) ∉ P.asIdeal := by
  let B_A1 : Subalgebra L (CoverAmbientField L c f) := quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)
  let inclP1 : p1A1Ring L →+* B_A1 :=
    { toFun := fun a => ⟨algebraMap (RatFunc L) (CoverAmbientField L c f) a.1, a.2, zero_mem _⟩
      map_one' := Subtype.ext (QuadExt.ext rfl rfl), map_zero' := Subtype.ext (QuadExt.ext rfl rfl)
      map_mul' := fun a b => Subtype.ext (map_mul (algebraMap (RatFunc L) (CoverAmbientField L c f)) a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add (algebraMap (RatFunc L) (CoverAmbientField L c f)) a.1 b.1) }
  let P0 : PrimeSpectrum (p1A1Ring L) := PrimeSpectrum.comap inclP1 P
  let xA1 : p1A1Ring L := ⟨ratX L, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hprod_eq : ∀ S0 : Finset L, inclP1 (∏ r ∈ S0, (xA1 - algebraMap L (p1A1Ring L) r)) =
      ⟨algebraMap (RatFunc L) (CoverAmbientField L c f) (∏ r ∈ S0, (ratX L - ratC r)),
        prod_mem fun r _ => sub_mem (Algebra.subset_adjoin (Set.mem_singleton _)) ((p1A1Ring L).algebraMap_mem r), zero_mem _⟩ :=
    fun S0 => Subtype.ext (by
      change algebraMap (RatFunc L) (CoverAmbientField L c f) ((∏ r ∈ S0, (xA1 - algebraMap L (p1A1Ring L) r) : p1A1Ring L) : RatFunc L) = _
      congr 1; rw [SubmonoidClass.coe_finsetProd]
      exact Finset.prod_congr rfl fun _ _ => by rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap]; rfl)
  by_cases hex : ∃ r₀ ∈ polyRootSetIn L f, xA1 - algebraMap L (p1A1Ring L) r₀ ∈ P0.asIdeal
  · obtain ⟨r₀, hr₀, hr₀P⟩ := hex
    have hneR : ({r₀} : Finset L) ≠ polyRootSetIn L f := fun h => by have := congrArg Finset.card h; rw [Finset.card_singleton] at this; omega
    let s₀ : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) {r₀},
      (isChildCluster_clusterParent (isCluster_singleton hr₀) hneR).1, clusterParent_card_ge_two (isCluster_singleton hr₀) hneR⟩
    refine ⟨s₀, fun hmem => ?_⟩
    have hmem0 : (∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s₀, (xA1 - algebraMap L (p1A1Ring L) r)) ∈ P0.asIdeal := by
      change inclP1 _ ∈ P.asIdeal; rw [hprod_eq]; exact hmem
    obtain ⟨r, hr, hrP⟩ := (P0.isPrime.prod_mem_iff).mp hmem0
    have hr_ne : r ≠ r₀ := fun h => (Finset.mem_sdiff.mp hr).2
      ((mem_singChildRoots_iff f s₀).mpr (h ▸ isChildCluster_clusterParent (isCluster_singleton hr₀) hneR))
    have hdiff : algebraMap L (p1A1Ring L) (r₀ - r) ∈ P0.asIdeal := by
      have hsub := sub_mem hrP hr₀P
      rwa [show (xA1 - algebraMap L (p1A1Ring L) r) - (xA1 - algebraMap L (p1A1Ring L) r₀) =
        algebraMap L (p1A1Ring L) (r₀ - r) by rw [(algebraMap L (p1A1Ring L)).map_sub]; ring] at hsub
    exact P0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hdiff
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hr_ne.symm)).map (algebraMap L (p1A1Ring L))))
  · refine ⟨rootProper f hR2, fun hmem => ?_⟩
    have hmem0 : (∏ r ∈ (polyRootSetIn L f) \ singChildRoots f (rootProper f hR2), (xA1 - algebraMap L (p1A1Ring L) r)) ∈ P0.asIdeal := by
      change inclP1 _ ∈ P.asIdeal; rw [hprod_eq]; exact hmem
    obtain ⟨r, hr, hrP⟩ := (P0.isPrime.prod_mem_iff).mp hmem0; exact hex ⟨r, (Finset.mem_sdiff.mp hr).1, hrP⟩

def coverGen_galR (c : K) (f : K[X]) (σ : L ≃ₐ[K] L) :
    HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L)) ≃+*
      HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L)) :=
  (hyperellipticEquivQuadSubalgebra (L := L) c f).trans
    ((coverGen_galBA1 (L := L) c f σ).trans (hyperellipticEquivQuadSubalgebra (L := L) c f).symm)

lemma coverGen_galR_apply_val (c : K) (f : K[X]) (σ : L ≃ₐ[K] L)
    (u : HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))) :
    ((hyperellipticEquivQuadSubalgebra (L := L) c f (coverGen_galR (L := L) c f σ u)).1 : CoverAmbientField L c f) =
      galQuadExt c f σ⁻¹ ((hyperellipticEquivQuadSubalgebra (L := L) c f u).1) := by
  dsimp only [coverGen_galR, RingEquiv.trans_apply]
  rw [(hyperellipticEquivQuadSubalgebra (L := L) c f).apply_symm_apply]; rfl

private lemma galRatFunc_map_K (τ : L ≃ₐ[K] L) (r : K[X]) :
    galRatFunc τ (algebraMap L[X] (RatFunc L) (r.map (algebraMap K L))) =
      algebraMap L[X] (RatFunc L) (r.map (algebraMap K L)) := by
  change IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv τ.toRingEquiv)
    (algebraMap L[X] (RatFunc L) (r.map (algebraMap K L))) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]; congr 1
  change (r.map (algebraMap K L)).map τ.toRingEquiv.toRingHom = r.map (algebraMap K L)
  rw [Polynomial.map_map]; exact congrArg (fun φ => r.map φ) (RingHom.ext fun a => τ.commutes a)

lemma galQuadExt_algebraMap_L (c : K) (f : K[X]) (τ : L ≃ₐ[K] L) (a : L) :
    galQuadExt c f τ (algebraMap L (CoverAmbientField L c f) a) = algebraMap L (CoverAmbientField L c f) (τ a) := by
  change galQuadExt c f τ (algebraMap (RatFunc L) _ (ratC a)) = algebraMap (RatFunc L) _ (ratC (τ a))
  rw [galQuadExt_algebraMap_ratFunc, galRatFunc_ratC]

private lemma coverGen_galR_tmul_one (c : K) (f : K[X]) (σ : L ≃ₐ[K] L) (x : HyperellipticAffineRing c f) :
    hyperellipticTensorEquiv (L := L) c f (x ⊗ₜ[K] (1 : L)) =
      coverGen_galR (L := L) c f σ (hyperellipticTensorEquiv (L := L) c f (x ⊗ₜ[K] (1 : L))) := by
  let cL := algebraMap K L c; let fL := f.map (algebraMap K L)
  apply (hyperellipticEquivQuadSubalgebra (L := L) c f).injective; apply Subtype.ext; rw [coverGen_galR_apply_val]
  obtain ⟨p, q, rfl⟩ : ∃ p q : K[X], x = algebraMap K[X] _ p + algebraMap K[X] _ q * hyperellipticY c f :=
    ⟨(hyperellipticEquivQuadExt c f x).fst, (hyperellipticEquivQuadExt c f x).snd, ((hyperellipticEquivQuadExt c f).symm_apply_apply x).symm⟩
  have h1 : hyperellipticTensorEquiv (L := L) c f ((algebraMap K[X] _ p + algebraMap K[X] _ q * hyperellipticY c f) ⊗ₜ[K] (1 : L)) =
      algebraMap L[X] (HyperellipticAffineRing cL fL) (p.map (algebraMap K L)) +
      algebraMap L[X] (HyperellipticAffineRing cL fL) (q.map (algebraMap K L)) * hyperellipticY cL fL :=
    hyperellipticTensorEquivAux_add_mul_Y_tmul_one (L' := L) c f p q
  rw [h1, hyperellipticEquivQuadSubalgebra_val, hyperellipticEquivQuadExt_add_mul_Y]
  exact QuadExt.ext (by rw [galQuadExt_fst]; exact (galRatFunc_map_K (L := L) σ⁻¹ p).symm)
    (by rw [galQuadExt_snd]; exact (galRatFunc_map_K (L := L) σ⁻¹ q).symm)

private lemma coverGen_galR_one_tmul (c : K) (f : K[X]) (σ : L ≃ₐ[K] L) (a : L) :
    hyperellipticTensorEquiv (L := L) c f ((1 : HyperellipticAffineRing c f) ⊗ₜ[K] (σ⁻¹ a)) =
      coverGen_galR (L := L) c f σ (hyperellipticTensorEquiv (L := L) c f ((1 : HyperellipticAffineRing c f) ⊗ₜ[K] a)) := by
  let R_A1 := HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))
  rw [show hyperellipticTensorEquiv (L := L) c f ((1 : HyperellipticAffineRing c f) ⊗ₜ[K] (σ⁻¹ a)) = algebraMap L R_A1 (σ⁻¹ a) from
        hyperellipticTensorEquivAux_one_tmul (L' := L) c f (σ⁻¹ a),
      show hyperellipticTensorEquiv (L := L) c f ((1 : HyperellipticAffineRing c f) ⊗ₜ[K] a) = algebraMap L R_A1 a from
        hyperellipticTensorEquivAux_one_tmul (L' := L) c f a]
  apply (hyperellipticEquivQuadSubalgebra (L := L) c f).injective; apply Subtype.ext
  rw [coverGen_galR_apply_val, hyperellipticEquivQuadSubalgebra_algebraMap_L, hyperellipticEquivQuadSubalgebra_algebraMap_L]
  exact QuadExt.ext (by rw [galQuadExt_fst, galRatFunc_ratC]) (by rw [galQuadExt_snd, (galRatFunc σ⁻¹).map_zero])

lemma coverGen_eBA1_symm_over (c : K) (f : K[X]) :
    Spec.map (CommRingCat.ofHom (algebraMap L[X] (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L L[X])) =
    Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L (quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)))) :=
  spec_map_comp2_eq_comp2 (algebraMap L L[X])
    (algebraMap L[X] (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))))
    (algebraMap L (quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)))
    (hyperellipticEquivQuadSubalgebra (L := L) c f).symm.toRingHom fun a => by
      let eBA1 := hyperellipticEquivQuadSubalgebra (L := L) c f
      change algebraMap L (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))) a = eBA1.symm (algebraMap L _ a)
      apply eBA1.injective; rw [eBA1.apply_symm_apply]; apply Subtype.ext; exact hyperellipticEquivQuadSubalgebra_algebraMap_L (L := L) c f a

section ChartMapH

variable {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K)) (c : K) (f : K[X])
  (e_K : (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))).toScheme ≅ Spec (.of (HyperellipticAffineRing c f)))
  (he_K : e_K.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K[X] (HyperellipticAffineRing c f))) =
    π_H.toHom.resLE (A1Open (Spec (.of K))) (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))) le_rfl ≫ (A1SpecIso K).hom)

def coverGen_jH :
    Spec (.of (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L)))) ⟶ curveBaseChange H L :=
  Spec.map (CommRingCat.ofHom (hyperellipticTensorEquiv (L := L) c f).toRingHom) ≫
    (pullbackSpecIso K (HyperellipticAffineRing c f) L).inv ≫
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap K (HyperellipticAffineRing c f)))) _
      H.str _ (e_K.inv ≫ (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))).ι) (𝟙 _) (𝟙 _)
      (coverGen_eK_over π_H c f e_K he_K) (by simp)

lemma coverGen_jH_isOpenImmersion : IsOpenImmersion (coverGen_jH (L := L) π_H c f e_K he_K) := by
  have h1 := isIso_specMap_tensorEquiv (hyperellipticTensorEquiv (L := L) c f)
  have h2 : IsOpenImmersion (e_K.inv ≫ (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))).ι) := inferInstance
  have hpb := isPullback_pullbackMap_id (e_K.inv ≫ (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))).ι)
    H.str (Spec.map (CommRingCat.ofHom (algebraMap K (HyperellipticAffineRing c f))))
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) (coverGen_eK_over π_H c f e_K he_K) (by simp)
  have h3 := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb h2
  exact @IsOpenImmersion.comp _ _ _ _ _ (@IsOpenImmersion.of_isIso _ _ _ h1)
    (@IsOpenImmersion.comp _ _ _ _ _ (IsOpenImmersion.of_isIso (pullbackSpecIso K (HyperellipticAffineRing c f) L).inv) h3)

set_option backward.isDefEq.respectTransparency false in
lemma coverGen_f0_eq_jH_comp_πHL :
    coverGen_f0 (L := L) c f = coverGen_jH (L := L) π_H c f e_K he_K ≫ coverGen_πHL (L := L) π_H := by
  let R_A1 := HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))
  let U_K : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K))
  let W_K : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ U_K
  let eT := hyperellipticTensorEquiv (L := L) c f
  let incL := Algebra.TensorProduct.includeLeftRingHom (R := K) (A := HyperellipticAffineRing c f) (B := L)
  let incR := (Algebra.TensorProduct.includeRight (R := K) (A := HyperellipticAffineRing c f) (B := L)).toRingHom
  apply pullback.hom_ext
  · have hres : W_K.ι ≫ π_H.toHom = π_H.toHom.resLE U_K W_K le_rfl ≫ U_K.ι :=
      (π_H.toHom.resLE_comp_ι (U := U_K) (V := W_K) le_rfl).symm
    have heK_inv : e_K.inv ≫ π_H.toHom.resLE U_K W_K le_rfl =
        Spec.map (CommRingCat.ofHom (algebraMap K[X] (HyperellipticAffineRing c f))) ≫ (A1SpecIso K).inv := by
      rw [← cancel_mono (A1SpecIso K).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, ← he_K, Iso.inv_hom_id_assoc]
    have hSpec : Spec.map (CommRingCat.ofHom (algebraMap L[X] R_A1)) ≫
          Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K L))) =
        (Spec.map (CommRingCat.ofHom eT.toRingHom) ≫ Spec.map (CommRingCat.ofHom incL)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K[X] (HyperellipticAffineRing c f))) :=
      spec_map_comp2_eq_comp3 (Polynomial.mapRingHom (algebraMap K L)) (algebraMap L[X] R_A1)
        (algebraMap K[X] (HyperellipticAffineRing c f)) incL eT.toRingHom
        fun q => (hyperellipticTensorEquivAux_tmul_one (L' := L) c f q).symm
    dsimp only [coverGen_f0, coverGen_tail, coverGen_jH, coverGen_πHL]
    simp only [Category.assoc, pullback.map_fst, pullback.map_fst_assoc, pullbackSpecIso_inv_fst_assoc,
      a1SpecIso_baseChange_fst (K := K) (L := L)]
    rw [hres, ← Category.assoc e_K.inv, heK_inv]
    simpa only [Category.assoc] using congrArg (· ≫ (A1SpecIso K).inv ≫ U_K.ι) hSpec
  · rw [coverGen_f0_snd]; dsimp only [coverGen_jH, coverGen_πHL]
    simp only [Category.assoc, pullback.map_snd, Category.comp_id, pullbackSpecIso_inv_snd]
    exact spec_map_comp2_eq_comp2 (algebraMap L L[X]) (algebraMap L[X] R_A1) incR eT.toRingHom
      fun a => (hyperellipticTensorEquivAux_one_tmul (L' := L) c f a).symm

set_option backward.isDefEq.respectTransparency false in
lemma coverGen_jH_galois (σ : L ≃ₐ[K] L) :
    coverGen_jH (L := L) π_H c f e_K he_K ≫ (schemeBaseGalIso H L σ⁻¹).hom =
      Spec.map (CommRingCat.ofHom (coverGen_galR (L := L) c f σ).toRingHom) ≫
        coverGen_jH (L := L) π_H c f e_K he_K := by
  let eT := hyperellipticTensorEquiv (L := L) c f; let gR := coverGen_galR (L := L) c f σ
  let incL := Algebra.TensorProduct.includeLeftRingHom (R := K) (A := HyperellipticAffineRing c f) (B := L)
  let incR := (Algebra.TensorProduct.includeRight (R := K) (A := HyperellipticAffineRing c f) (B := L)).toRingHom
  apply pullback.hom_ext
  · have hSpec : Spec.map (CommRingCat.ofHom eT.toRingHom) ≫ Spec.map (CommRingCat.ofHom incL) =
        (Spec.map (CommRingCat.ofHom gR.toRingHom) ≫ Spec.map (CommRingCat.ofHom eT.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom incL) :=
      spec_map_comp2_eq_comp3 incL eT.toRingHom incL eT.toRingHom gR.toRingHom (coverGen_galR_tmul_one (L := L) c f σ)
    dsimp only [coverGen_jH, schemeBaseGalIso]
    simp only [Category.assoc, pullback.map_fst, Category.comp_id, pullbackSpecIso_inv_fst_assoc]
    simpa only [Category.assoc] using congrArg (· ≫ e_K.inv ≫ (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))).ι) hSpec
  · dsimp only [coverGen_jH, schemeBaseGalIso]
    simp only [Category.assoc, pullback.map_snd, pullback.map_snd_assoc, Category.comp_id, Category.id_comp,
      pullbackSpecIso_inv_snd, pullbackSpecIso_inv_snd_assoc]
    exact spec_map_comp3_eq_comp3 σ⁻¹.toRingEquiv.toRingHom incR eT.toRingHom
      incR eT.toRingHom gR.toRingHom (coverGen_galR_one_tmul (L := L) c f σ)

end ChartMapH

end GenericFactorH

end SimplyBranched.Conductors.DDMM
