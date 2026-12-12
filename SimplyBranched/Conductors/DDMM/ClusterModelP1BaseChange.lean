/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterModelP1Glue
public import SimplyBranched.Conductors.DDMM.SemistableModelDef

/-!
# Base Change and Affine Translations of `ℙ¹`

Builds on `ClusterModelP1Glue` to provide:
1. `projectiveLineBaseChangeIso : (projectiveLine L).toScheme ≅ curveBaseChange (projectiveLine K) L`
   over `Spec L`.
2. `p1GlueIsoBaseChange : (p1GlueData L).glued ≅ curveBaseChange (projectiveLine K) L`,
   intertwining `galRatFunc σ⁻¹` with `schemeBaseGalIso (projectiveLine K) L σ⁻¹`.
3. `polyTranslationEquiv` and `p1TranslationIso k γ : (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme`
   over `Spec k`, restricting to `X ↦ X + C γ` on `A1Open (Spec k)` (used for `ψ_v` and `ψ_A1`!).
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField TensorProduct

universe u

section P1BaseChange

/-- Base-change isomorphism `(projectiveLine L).toScheme ≅ curveBaseChange (projectiveLine K) L`
over `Spec L`, directly from `projectiveSpaceOver 1 S = pullback (terminal.from S) (terminal.from ℙ¹_ℤ)`. -/
def projectiveLineBaseChangeIso {K L : Type u} [Field K] [Field L] [Algebra K L] :
    (projectiveLine L).toScheme ≅ curveBaseChange (projectiveLine K) L :=
  ((pullbackSymmetry (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L)))).trans
    ((pullbackRightPullbackFstIso (terminal.from (Spec (.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} 1))
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))).trans
      (pullback.congrHom (terminal.comp_from _) rfl))).symm

set_option backward.isDefEq.respectTransparency false in
lemma projectiveLineBaseChangeIso_over {K L : Type u} [Field K] [Field L] [Algebra K L] :
    (projectiveLineBaseChangeIso (K := K) (L := L)).hom ≫
      pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      (projectiveLine L).str := by
  dsimp only [projectiveLineBaseChangeIso, Iso.symm_hom, Iso.trans_inv]
  rw [Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_snd]
  change (pullback.congrHom (terminal.comp_from _) rfl).inv ≫
      (pullbackRightPullbackFstIso (terminal.from (Spec (.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} 1))
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (pullback.fst (terminal.from (Spec (.of K)))
          (terminal.from (projectiveSpaceAtUniverse.{u} 1))) =
    pullback.fst (terminal.from (Spec (.of L))) (terminal.from (projectiveSpaceAtUniverse.{u} 1))
  rw [pullbackRightPullbackFstIso_inv_fst, pullback.congrHom_inv, pullback.lift_fst,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
lemma projectiveLineBaseChangeIso_toIntegral {K L : Type u} [Field K] [Field L] [Algebra K L] :
    (projectiveLineBaseChangeIso (K := K) (L := L)).hom ≫
      pullback.fst (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) ≫
      projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)) =
      projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of L)) := by
  dsimp only [projectiveLineBaseChangeIso, projectiveSpaceOver.toIntegralAtUniverse,
    Iso.symm_hom, Iso.trans_inv]
  rw [Category.assoc, Category.assoc, pullbackSymmetry_inv_comp_fst_assoc]
  change (pullback.congrHom (terminal.comp_from _) rfl).inv ≫
      (pullbackRightPullbackFstIso (terminal.from (Spec (.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} 1))
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))).inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (pullback.fst (terminal.from (Spec (.of K)))
          (terminal.from (projectiveSpaceAtUniverse.{u} 1))) ≫
      pullback.snd (terminal.from (Spec (.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} 1)) =
    pullback.snd (terminal.from (Spec (.of L))) (terminal.from (projectiveSpaceAtUniverse.{u} 1))
  rw [pullbackRightPullbackFstIso_inv_snd_snd, pullback.congrHom_inv, pullback.lift_snd,
    Category.comp_id]

/-- Combined isomorphism `(p1GlueData L).glued ≅ curveBaseChange (projectiveLine K) L` over `Spec L`. -/
def p1GlueIsoBaseChange {K L : Type u} [Field K] [Field L] [Algebra K L] :
    (p1GlueData L).glued ≅ curveBaseChange (projectiveLine K) L :=
  p1GlueIsoProjectiveLine L ≪≫ projectiveLineBaseChangeIso (K := K) (L := L)

lemma p1GlueIsoBaseChange_over {K L : Type u} [Field K] [Field L] [Algebra K L] :
    (p1GlueIsoBaseChange (K := K) (L := L)).hom ≫
      pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      (p1GlueData L).str := by
  dsimp only [p1GlueIsoBaseChange]
  rw [Iso.trans_hom, Category.assoc, projectiveLineBaseChangeIso_over, p1GlueIsoProjectiveLine_over]

set_option backward.isDefEq.respectTransparency false in
private lemma a1SpecIso_baseChange_toIntegral {K L : Type u} [Field K] [Field L] [Algebra K L] :
    (A1SpecIso L).inv ≫ (A1Open (Spec (.of L))).ι ≫
      projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of L)) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K L))) ≫
        (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι ≫
        projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)) := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  have hfac : ∀ (F : Type u) [Field F],
      (A1SpecIso F).inv ≫ (A1Open (Spec (.of F))).ι ≫
        projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of F)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv F (ULift.{u} (Fin 1))).toRingEquiv.toRingHom) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of F)).inv ≫
        AffineSpace.toSpecMvPoly (ULift.{u} (Fin 1)) (Spec (.of F)) ≫
        (projectiveSpaceOver.chartIsoBasicOpen 1 0 e0).hom ≫
        (Proj.basicOpen (Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1) (MvPolynomial.X 0)).ι := by
    intro F _
    dsimp only [A1SpecIso, A1Open]
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.op_inv, Quiver.Hom.unop_op,
      Scheme.Spec_map, Category.assoc]
    rw [← Category.assoc (projectiveSpaceOver.standardChartIso 1 0 e0 (Spec (.of F))).hom,
      projectiveSpaceOver.standardChartIso_hom_ι 1 0 e0 (Spec (.of F))]
    rw [projectiveSpaceOver.affineChart_toIntegralAtUniverse 1 0 e0 (Spec (.of F))]
    rfl
  rw [hfac L, hfac K]
  suffices h : Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv L (ULift.{u} (Fin 1))).toRingEquiv.toRingHom) ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of L)).inv ≫
      AffineSpace.toSpecMvPoly (ULift.{u} (Fin 1)) (Spec (.of L)) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K L))) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.toRingHom) ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).inv ≫
      AffineSpace.toSpecMvPoly (ULift.{u} (Fin 1)) (Spec (.of K)) by
    have hpost := congrArg (· ≫ (projectiveSpaceOver.chartIsoBasicOpen 1 0 e0).hom ≫
      (Proj.basicOpen (Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1) (MvPolynomial.X 0)).ι) h
    simpa only [Category.assoc] using hpost
  apply (AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} (Fin 1))).injective
  funext ⟨i⟩
  fin_cases i
  rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp,
    AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp,
    AffineSpace.toSpecMvPolyIntEquiv_comp, ← AffineSpace.coord, ← AffineSpace.coord,
    AffineSpace.SpecIso_inv_appTop_coord, AffineSpace.SpecIso_inv_appTop_coord]
  rw [← CommRingCat.comp_apply _ (Spec.map (CommRingCat.ofHom
        (MvPolynomial.uniqueAlgEquiv L (ULift.{u} (Fin 1))).toRingEquiv.toRingHom)).appTop,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rw [← CommRingCat.comp_apply _ (Spec.map (CommRingCat.ofHom
        (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.toRingHom)).appTop,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rw [← CommRingCat.comp_apply _ (Spec.map (CommRingCat.ofHom
        (Polynomial.mapRingHom (algebraMap K L)))).appTop,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  change (MvPolynomial.uniqueAlgEquiv L (ULift.{u} (Fin 1))) (MvPolynomial.X (ULift.up 0)) =
    Polynomial.mapRingHom (algebraMap K L)
      ((MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))) (MvPolynomial.X (ULift.up 0)))
  simp

private lemma p1Glue_isReduced (F : Type u) [Field F] : IsReduced (p1GlueData F).glued := by
  have _ : ∀ i : (p1GlueData F).toSchemeGlueData.openCover.I₀,
      IsReduced ((p1GlueData F).toSchemeGlueData.openCover.X i) := by
    rintro ⟨_ | _⟩ <;>
      dsimp [Scheme.GlueData.openCover, p1GlueData, SubringGlueData.toSchemeGlueData] <;>
      infer_instance
  exact IsReduced.of_openCover _ (p1GlueData F).toSchemeGlueData.openCover

private lemma p1Glue_ι_false_isDominant (F : Type u) [Field F] :
    IsDominant ((p1GlueData F).ι ⟨false⟩) := by
  have _ : IsOpenImmersion ((p1GlueData F).ι ⟨false⟩) :=
    (p1GlueData F).toSchemeGlueData.ι_isOpenImmersion ⟨false⟩
  have _ : Nonempty (Spec (.of ((p1GlueData F).A ⟨false⟩))) :=
    ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (p1A1Ring F))⟩
  exact isDominant_of_openImmersion_irreducible ((p1GlueData F).ι ⟨false⟩)

lemma p1GlueData_galRatFunc_mem {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (σ : L ≃ₐ[K] L) :
    ∀ (i : (p1GlueData L).J) (x : RatFunc L),
      x ∈ (p1GlueData L).A (Equiv.refl _ i) ↔ galRatFunc σ⁻¹ x ∈ (p1GlueData L).A i := by
  rintro ⟨_ | _⟩ x
  · change x ∈ p1A1Ring L ↔ galRatFunc σ⁻¹ x ∈ p1A1Ring L
    have hfwd : ∀ (τ : L ≃ₐ[K] L) y, y ∈ p1A1Ring L → galRatFunc τ y ∈ p1A1Ring L := fun τ y hy =>
      Algebra.adjoin_induction
        (fun _ ha => by
          rw [Set.mem_singleton_iff.mp ha, galRatFunc_ratX]
          exact Algebra.subset_adjoin (Set.mem_singleton _))
        (fun c => by
          change galRatFunc τ (ratC c) ∈ p1A1Ring L
          rw [galRatFunc_ratC]; exact (p1A1Ring L).algebraMap_mem _)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
        (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) hy
    exact ⟨hfwd σ⁻¹ x, fun hx => by
      have h := hfwd σ _ hx
      have : galRatFunc σ (galRatFunc σ⁻¹ x) = x := by
        change ((galRatFunc σ⁻¹).trans (galRatFunc σ)) x = x
        rw [← galRatFunc_mul, mul_inv_cancel, galRatFunc_one]; rfl
      rwa [this] at h⟩
  · change x ∈ p1InfRing L ↔ galRatFunc σ⁻¹ x ∈ p1InfRing L
    have hfwd : ∀ (τ : L ≃ₐ[K] L) y, y ∈ p1InfRing L → galRatFunc τ y ∈ p1InfRing L := fun τ y hy =>
      Algebra.adjoin_induction
        (fun _ ha => by
          rw [Set.mem_singleton_iff.mp ha, map_inv₀, galRatFunc_ratX]
          exact Algebra.subset_adjoin (Set.mem_singleton _))
        (fun c => by
          change galRatFunc τ (ratC c) ∈ p1InfRing L
          rw [galRatFunc_ratC]; exact (p1InfRing L).algebraMap_mem _)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
        (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) hy
    exact ⟨hfwd σ⁻¹ x, fun hx => by
      have h := hfwd σ _ hx
      have : galRatFunc σ (galRatFunc σ⁻¹ x) = x := by
        change ((galRatFunc σ⁻¹).trans (galRatFunc σ)) x = x
        rw [← galRatFunc_mul, mul_inv_cancel, galRatFunc_one]; rfl
      rwa [this] at h⟩

set_option backward.isDefEq.respectTransparency false in
private lemma ι_false_p1GlueIsoBaseChange_fst {K L : Type u} [Field K] [Field L] [Algebra K L] :
    (p1GlueData L).ι ⟨false⟩ ≫ (p1GlueIsoBaseChange (K := K) (L := L)).hom ≫
      pullback.fst (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      Spec.map (CommRingCat.ofHom ((polyEquivP1A1Ring L).toRingHom.comp
        (Polynomial.mapRingHom (algebraMap K L)))) ≫
        (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι := by
  dsimp only [p1GlueIsoBaseChange]
  rw [Iso.trans_hom, Category.assoc, ← Category.assoc ((p1GlueData L).ι ⟨false⟩),
    ι_false_p1GlueIsoProjectiveLine L, Category.assoc, Category.assoc]
  have hcomp : (A1SpecIso L).inv ≫ (A1Open (Spec (.of L))).ι ≫
      (projectiveLineBaseChangeIso (K := K) (L := L)).hom ≫
      pullback.fst (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K L))) ≫
        (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι := by
    apply pullback.hom_ext
    · change _ ≫ (projectiveLine K).str = _ ≫ (projectiveLine K).str
      simp only [Category.assoc]
      rw [pullback.condition (f := (projectiveLine K).str)
            (g := Spec.map (CommRingCat.ofHom (algebraMap K L))),
        ← Category.assoc (projectiveLineBaseChangeIso (K := K) (L := L)).hom (pullback.snd _ _),
        projectiveLineBaseChangeIso_over,
        ← Category.assoc (A1Open (Spec (.of L))).ι (projectiveLine L).str,
        ← ddmmA1SpecIso_hom_over L, ← ddmmA1SpecIso_hom_over K]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
      refine RingHom.ext fun c => ?_
      change Polynomial.C (algebraMap K L c) =
        Polynomial.mapRingHom (algebraMap K L) (Polynomial.C c)
      rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
    · simpa only [Category.assoc, projectiveLineBaseChangeIso_toIntegral] using
        a1SpecIso_baseChange_toIntegral (K := K) (L := L)
  rw [hcomp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

lemma p1GlueIsoBaseChange_galois {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (σ : L ≃ₐ[K] L) :
    ((p1GlueData L).gluedAut (galRatFunc σ⁻¹) (Equiv.refl _) (p1GlueData_galRatFunc_mem σ)).hom ≫
      (p1GlueIsoBaseChange (K := K) (L := L)).hom =
      (p1GlueIsoBaseChange (K := K) (L := L)).hom ≫
        (schemeBaseGalIso (projectiveLine K) L σ⁻¹).hom := by
  apply pullback.hom_ext
  · let i0 : (p1GlueData L).J := ⟨false⟩
    have hdom : IsDominant ((p1GlueData L).ι i0) := p1Glue_ι_false_isDominant L
    have _ : IsReduced (p1GlueData L).glued := p1Glue_isReduced L
    refine ext_of_isDominant_of_isSeparated (projectiveLine K).str ?_ ((p1GlueData L).ι i0) ?_
    · have hsnd : (schemeBaseGalIso (projectiveLine K) L σ⁻¹).hom ≫
          pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
          pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) ≫
            Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) := by simp [schemeBaseGalIso]
      simp only [Category.assoc, pullback.condition]
      rw [← Category.assoc (p1GlueIsoBaseChange (K := K) (L := L)).hom (pullback.snd _ _),
        p1GlueIsoBaseChange_over, ← Category.assoc _ (p1GlueData L).str,
        (p1GlueData L).gluedAut_str _ _ _ σ⁻¹.toRingEquiv (galRatFunc_ratC σ⁻¹),
        ← Category.assoc (schemeBaseGalIso (projectiveLine K) L σ⁻¹).hom (pullback.snd _ _),
        hsnd]
      simp only [Category.assoc]
      rw [← Category.assoc (p1GlueIsoBaseChange (K := K) (L := L)).hom (pullback.snd _ _),
        p1GlueIsoBaseChange_over]
    · have hfst : (schemeBaseGalIso (projectiveLine K) L σ⁻¹).hom ≫
          pullback.fst (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
          pullback.fst (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
        simp [schemeBaseGalIso]
      let φ : p1A1Ring L →+* p1A1Ring L :=
        { toFun := fun x => ⟨galRatFunc σ⁻¹ x.1, (p1GlueData_galRatFunc_mem σ i0 x.1).mp x.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
      let ψ : Polynomial K →+* p1A1Ring L :=
        (polyEquivP1A1Ring L).toRingHom.comp (Polynomial.mapRingHom (algebraMap K L))
      have hLHS : (p1GlueData L).ι i0 ≫
          (((p1GlueData L).gluedAut (galRatFunc σ⁻¹) (Equiv.refl _)
              (p1GlueData_galRatFunc_mem σ)).hom ≫
            (p1GlueIsoBaseChange (K := K) (L := L)).hom) ≫
          pullback.fst (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
          Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom ψ) ≫
            (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι := by
        rw [← Category.assoc ((p1GlueData L).ι i0), ← Category.assoc ((p1GlueData L).ι i0),
          SubringGlueData.ι_gluedAut_hom, Category.assoc, Category.assoc]
        exact congrArg (Spec.map (CommRingCat.ofHom φ) ≫ ·)
          (ι_false_p1GlueIsoBaseChange_fst (K := K) (L := L))
      have hRHS : (p1GlueData L).ι i0 ≫
          ((p1GlueIsoBaseChange (K := K) (L := L)).hom ≫
            (schemeBaseGalIso (projectiveLine K) L σ⁻¹).hom) ≫
          pullback.fst (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
          Spec.map (CommRingCat.ofHom ψ) ≫ (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι := by
        rw [Category.assoc (p1GlueIsoBaseChange (K := K) (L := L)).hom, hfst]
        exact ι_false_p1GlueIsoBaseChange_fst (K := K) (L := L)
      rw [hLHS, hRHS, ← Category.assoc (Spec.map (CommRingCat.ofHom φ)), ← Spec.map_comp]
      refine congrArg (· ≫ (A1SpecIso K).inv ≫ (A1Open (Spec (.of K))).ι) (congrArg Spec.map ?_)
      apply CommRingCat.hom_ext
      refine RingHom.ext fun p => Subtype.ext ?_
      change galRatFunc σ⁻¹ ((polyEquivP1A1Ring L (Polynomial.mapRingHom (algebraMap K L) p) :
          p1A1Ring L) : RatFunc L) =
        ((polyEquivP1A1Ring L (Polynomial.mapRingHom (algebraMap K L) p) : p1A1Ring L) : RatFunc L)
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
        have hC : ((polyEquivP1A1Ring L (Polynomial.mapRingHom (algebraMap K L)
            (Polynomial.C c)) : p1A1Ring L) : RatFunc L) = ratC (algebraMap K L c) := by
          rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
          exact congrArg (Subtype.val : p1A1Ring L → RatFunc L)
            ((polyEquivP1A1Ring L).commutes (algebraMap K L c))
        have hX : ((polyEquivP1A1Ring L (Polynomial.mapRingHom (algebraMap K L)
            Polynomial.X) : p1A1Ring L) : RatFunc L) = ratX L := by
          rw [Polynomial.coe_mapRingHom, Polynomial.map_X]
          exact polyEquivP1A1Ring_X L
        rw [hC, hX, galRatFunc_ratC, galRatFunc_ratX, σ⁻¹.commutes c]
  · rw [Category.assoc, Category.assoc, p1GlueIsoBaseChange_over,
      (p1GlueData L).gluedAut_str _ _ _ σ⁻¹.toRingEquiv (galRatFunc_ratC σ⁻¹)]
    have hsnd : (schemeBaseGalIso (projectiveLine K) L σ⁻¹).hom ≫
        pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
        pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) ≫
          Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) := by simp [schemeBaseGalIso]
    rw [hsnd, ← Category.assoc, p1GlueIsoBaseChange_over]

end P1BaseChange

section P1Translation

/-- Translation `k`-algebra automorphism `X ↦ X + C γ` of `k[X]`. -/
def polyTranslationEquiv {k : Type u} [Field k] (γ : k) : Polynomial k ≃ₐ[k] Polynomial k :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (Polynomial.X + Polynomial.C γ))
    (Polynomial.aeval (Polynomial.X - Polynomial.C γ))
    (by apply Polynomial.algHom_ext; simp)
    (by apply Polynomial.algHom_ext; simp)

def ratTranslationEquiv (k : Type u) [Field k] (a : k) : RatFunc k ≃+* RatFunc k :=
  IsFractionRing.ringEquivOfRingEquiv (polyTranslationEquiv a).toRingEquiv

lemma ratTranslationEquiv_ratC (k : Type u) [Field k] (a c : k) :
    ratTranslationEquiv k a (ratC c) = ratC c := by
  change IsFractionRing.ringEquivOfRingEquiv (polyTranslationEquiv a).toRingEquiv
    (algebraMap k[X] (RatFunc k) (Polynomial.C c)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]; simp [polyTranslationEquiv]

lemma ratTranslationEquiv_ratX (k : Type u) [Field k] (a : k) :
    ratTranslationEquiv k a (ratX k) = ratX k + ratC a := by
  change IsFractionRing.ringEquivOfRingEquiv (polyTranslationEquiv a).toRingEquiv
    (algebraMap k[X] (RatFunc k) Polynomial.X) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  have hX : (polyTranslationEquiv a).toRingEquiv Polynomial.X = Polynomial.X + Polynomial.C a := by
    change Polynomial.aeval (Polynomial.X + Polynomial.C a) Polynomial.X = _
    exact Polynomial.aeval_X _
  rw [hX, map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

lemma ratX_add_ratC_ne_zero (k : Type u) [Field k] (a : k) : ratX k + ratC a ≠ 0 := by
  intro h0
  have h1 : (algebraMap k[X] (RatFunc k)) (Polynomial.X + Polynomial.C a) = 0 := by
    rw [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C]; exact h0
  have h2 : Polynomial.X + Polynomial.C a = 0 :=
    IsFractionRing.injective k[X] (RatFunc k) (h1.trans (map_zero _).symm)
  have hcoeff := congrArg (fun p : k[X] => p.coeff 1) h2
  simp at hcoeff

lemma isLocalization_away_sup_adjoin_inv {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {A B : Subalgebra R K} (hAB : A ≤ B) (d : A) (hd : (d : K) ≠ 0)
    (hinv : (d : K)⁻¹ ∈ B) (hgen : B ≤ A ⊔ Algebra.adjoin R {(d : K)⁻¹}) :
    let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
    IsLocalization.Away d B := by
  let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
  have hu : IsUnit (algebraMap A B d) :=
    isUnit_iff_exists_inv.mpr ⟨⟨(d : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hd)⟩
  let S : Subalgebra R K :=
    { carrier := {y : K | ∃ n : ℕ, (d : K) ^ n * y ∈ A}
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have heq : (d : K) ^ (n + m) * (a * b) = ((d : K) ^ n * a) * ((d : K) ^ m * b) := by
          rw [pow_add]; ring
        rw [heq]; exact mul_mem hn hm
      one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact one_mem A⟩
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have heq : (d : K) ^ (n + m) * (a + b) =
            (d : K) ^ m * ((d : K) ^ n * a) + (d : K) ^ n * ((d : K) ^ m * b) := by
          rw [pow_add]; ring
        rw [heq]; exact add_mem (mul_mem (pow_mem d.2 m) hn) (mul_mem (pow_mem d.2 n) hm)
      zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem A⟩
      algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem c⟩ }
  have hS : A ⊔ Algebra.adjoin R {(d : K)⁻¹} ≤ S :=
    sup_le (fun _ hx => ⟨0, by rw [pow_zero, one_mul]; exact hx⟩)
      (Algebra.adjoin_le fun y hy => by
        rw [Set.mem_singleton_iff.mp hy]
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hd]; exact one_mem A⟩)
  refine (isLocalization_iff (Submonoid.powers d) B).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩; rw [map_pow]; exact hu.pow n
  · intro z
    obtain ⟨n, hn⟩ := hS (hgen z.2)
    refine ⟨(⟨_, hn⟩, ⟨d ^ n, n, rfl⟩), Subtype.ext ?_⟩
    change z.1 * ((d ^ n : A) : K) = (d : K) ^ n * z.1
    rw [Subalgebra.coe_pow, mul_comm]
  · intro a b hab
    refine ⟨1, ?_⟩
    change (1 : A) * a = (1 : A) * b
    rw [one_mul, one_mul]
    exact Subtype.ext (congrArg (Subtype.val : B → K) hab)

lemma ratTranslationEquiv_mem_p1A1Ring (k : Type u) [Field k] (a : k) {x : RatFunc k}
    (hx : x ∈ p1A1Ring k) : ratTranslationEquiv k a x ∈ p1A1Ring k :=
  Algebra.adjoin_induction
    (fun _ hy => by
      rw [Set.mem_singleton_iff.mp hy, ratTranslationEquiv_ratX]
      exact add_mem (Algebra.subset_adjoin (Set.mem_singleton _)) ((p1A1Ring k).algebraMap_mem a))
    (fun c => by
      change ratTranslationEquiv k a (ratC c) ∈ p1A1Ring k
      rw [ratTranslationEquiv_ratC]; exact (p1A1Ring k).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) hx

def p1A1TranslationHom (k : Type u) [Field k] (a : k) : p1A1Ring k →+* p1A1Ring k where
  toFun x := ⟨ratTranslationEquiv k a x.1, ratTranslationEquiv_mem_p1A1Ring k a x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def p1TransB2 (k : Type u) [Field k] (a : k) : Subalgebra k (RatFunc k) :=
  Algebra.adjoin k {(ratX k)⁻¹, (1 + ratC a * (ratX k)⁻¹)⁻¹}

lemma p1TransD_ne_zero (k : Type u) [Field k] (a : k) :
    (1 + ratC a * (ratX k)⁻¹ : RatFunc k) ≠ 0 := by
  have hEq : (1 + ratC a * (ratX k)⁻¹ : RatFunc k) = (ratX k + ratC a) / ratX k := by
    field_simp [ratX_ne_zero k]
  rw [hEq]
  exact div_ne_zero (ratX_add_ratC_ne_zero k a) (ratX_ne_zero k)

lemma p1InfRing_le_p1TransB2 (k : Type u) [Field k] (a : k) :
    p1InfRing k ≤ p1TransB2 k a :=
  Algebra.adjoin_le fun _ hy => by
    rw [Set.mem_singleton_iff.mp hy]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)

lemma ratTranslationEquiv_mem_p1TransB2 (k : Type u) [Field k] (a : k) {x : RatFunc k}
    (hx : x ∈ p1InfRing k) : ratTranslationEquiv k a x ∈ p1TransB2 k a :=
  Algebra.adjoin_induction
    (fun _ hy => by
      rw [Set.mem_singleton_iff.mp hy, map_inv₀, ratTranslationEquiv_ratX]
      have hEq : (ratX k + ratC a)⁻¹ = (ratX k)⁻¹ * (1 + ratC a * (ratX k)⁻¹)⁻¹ := by
        have hne1 := ratX_add_ratC_ne_zero k a
        have hne2 := p1TransD_ne_zero k a
        field_simp [hne1, ratX_ne_zero k, hne2]
      rw [hEq]
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    (fun c => by
      change ratTranslationEquiv k a (ratC c) ∈ p1TransB2 k a
      rw [ratTranslationEquiv_ratC]; exact (p1TransB2 k a).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) hx

def p1InfTranslationHom (k : Type u) [Field k] (a : k) : p1InfRing k →+* p1TransB2 k a where
  toFun x := ⟨ratTranslationEquiv k a x.1, ratTranslationEquiv_mem_p1TransB2 k a x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def p1TransInfCover (k : Type u) [Field k] (a : k) :
    (Spec (.of (p1InfRing k))).OpenCover :=
  let u : p1InfRing k := ⟨(ratX k)⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let d : p1InfRing k := 1 + algebraMap k (p1InfRing k) a * u
  specOpenCoverOfLocalizations (R := k) (F := RatFunc k) (A := p1InfRing k)
    (ι := ULift.{u} Bool)
    (fun b => if b.down then p1TransB2 k a else (p1InfRing k ⊔ p1A1Ring k))
    (fun b => by
      rcases b with ⟨_ | _⟩
      · exact le_sup_left
      · exact p1InfRing_le_p1TransB2 k a)
    (fun b => if b.down then d else u)
    (fun b => by
      rcases b with ⟨_ | _⟩
      · exact isLocalization_away_sup_adjoin_inv (le_sup_left : p1InfRing k ≤ p1InfRing k ⊔ p1A1Ring k)
          u (inv_ne_zero (ratX_ne_zero k))
          (by rw [show (u : RatFunc k)⁻¹ = ratX k from inv_inv _]
              exact (le_sup_right : p1A1Ring k ≤ p1InfRing k ⊔ p1A1Ring k)
                (Algebra.subset_adjoin (Set.mem_singleton _)))
          (sup_le le_sup_left (by rw [show (u : RatFunc k)⁻¹ = ratX k from inv_inv _]; exact le_sup_right))
      · exact isLocalization_away_sup_adjoin_inv (p1InfRing_le_p1TransB2 k a)
          d (p1TransD_ne_zero k a)
          (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Algebra.adjoin_le fun y hy => by
            rcases hy with rfl | rfl
            · exact (le_sup_left : p1InfRing k ≤ _) (Algebra.subset_adjoin (Set.mem_singleton _))
            · exact (le_sup_right : Algebra.adjoin k {(d : RatFunc k)⁻¹} ≤ _)
                (Algebra.subset_adjoin (Set.mem_singleton _))))
    (fun P => by
      by_cases hu : u ∈ P.asIdeal
      · exact ⟨⟨true⟩, fun hdP => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr <| by
          change d ∈ P.asIdeal at hdP
          have hsub := sub_mem hdP (Ideal.mul_mem_left P.asIdeal (algebraMap k (p1InfRing k) a) hu)
          simpa [d] using hsub)⟩
      · exact ⟨⟨false⟩, hu⟩)

def p1TransInfChartMap (k : Type u) [Field k] (a : k) (b : ULift.{u} Bool) :
    (p1TransInfCover k a).X b ⟶ (p1GlueData k).glued :=
  match b with
  | ⟨false⟩ =>
    Spec.map (CommRingCat.ofHom
      ((Subalgebra.inclusion (le_sup_right : p1A1Ring k ≤ p1InfRing k ⊔ p1A1Ring k)).toRingHom.comp
        (p1A1TranslationHom k a))) ≫ (p1GlueData k).ι ⟨false⟩
  | ⟨true⟩ =>
    Spec.map (CommRingCat.ofHom (p1InfTranslationHom k a)) ≫ (p1GlueData k).ι ⟨true⟩

lemma p1TransInfChartMap_overlap (k : Type u) [Field k] (a : k) :
    pullback.fst ((p1TransInfCover k a).f ⟨false⟩) ((p1TransInfCover k a).f ⟨true⟩) ≫
        p1TransInfChartMap k a ⟨false⟩ =
      pullback.snd ((p1TransInfCover k a).f ⟨false⟩) ((p1TransInfCover k a).f ⟨true⟩) ≫
        p1TransInfChartMap k a ⟨true⟩ := by
  let D := p1GlueData k
  let 𝒱 := p1TransInfCover k a
  let B1 : Subalgebra k (RatFunc k) := p1InfRing k ⊔ p1A1Ring k
  let B2 : Subalgebra k (RatFunc k) := p1TransB2 k a
  let B12 : Subalgebra k (RatFunc k) := B1 ⊔ B2
  let u : p1InfRing k := ⟨(ratX k)⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let d : p1InfRing k := 1 + algebraMap k (p1InfRing k) a * u
  let P := pullback (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩)
  let j : Spec (.of B12) ⟶ P :=
    pullback.lift
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom))
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom))
      (by
        dsimp only [𝒱, p1TransInfCover, specOpenCoverOfLocalizations]
        rw [← Spec.map_comp, ← Spec.map_comp]
        refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
        exact RingHom.ext fun _ => Subtype.ext rfl)
  have hj_fst : j ≫ pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom) :=
    pullback.lift_fst _ _ _
  have hj_snd : j ≫ pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom) :=
    pullback.lift_snd _ _ _
  have _ : IsOpenImmersion (𝒱.f ⟨false⟩) := 𝒱.map_prop ⟨false⟩
  have _ : IsOpenImmersion (𝒱.f ⟨true⟩) := 𝒱.map_prop ⟨true⟩
  have _ : IsOpenImmersion j := by
    have _ : IsOpenImmersion (j ≫ pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩)) := by
      rw [hj_fst]
      let _ : Algebra B1 B12 := (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toAlgebra
      let d1 : B1 := ⟨d.1, (le_sup_left : p1InfRing k ≤ B1) d.2⟩
      have _ : IsLocalization.Away d1 B12 :=
        isLocalization_away_sup_adjoin_inv (le_sup_left : B1 ≤ B12) d1 (p1TransD_ne_zero k a)
          ((le_sup_right : B2 ≤ B12)
            (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          (sup_le le_sup_left (Algebra.adjoin_le fun y hy => by
            rcases hy with rfl | rfl
            · exact (le_sup_left : B1 ≤ _)
                ((le_sup_left : p1InfRing k ≤ B1) (Algebra.subset_adjoin (Set.mem_singleton _)))
            · exact (le_sup_right : Algebra.adjoin k {(d1 : RatFunc k)⁻¹} ≤ _)
                (Algebra.subset_adjoin (Set.mem_singleton _))))
      exact IsOpenImmersion.of_isLocalization d1
    exact IsOpenImmersion.of_comp _ (pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩))
  have _ : Nonempty (Spec (.of B12)) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  have _ : Nonempty P := ⟨j.base ⟨⊥, Ideal.isPrime_bot⟩⟩
  have _ : IrreducibleSpace P :=
    irreducibleSpace_of_isOpenEmbedding
      (pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ 𝒱.f ⟨false⟩).isOpenEmbedding
  have _ : IsDominant j := isDominant_of_openImmersion_irreducible j
  have _ : IsReduced P :=
    isReduced_of_isOpenImmersion (pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ 𝒱.f ⟨false⟩)
  refine ext_of_isDominant_of_isSeparated D.str ?_ j ?_
  · have h1 : p1TransInfChartMap k a ⟨false⟩ ≫ D.str =
        𝒱.f ⟨false⟩ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (p1InfRing k))) := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (D.ι_str ⟨false⟩)).trans ?_)
      change Spec.map (CommRingCat.ofHom
            ((Subalgebra.inclusion (le_sup_right : p1A1Ring k ≤ B1)).toRingHom.comp
              (p1A1TranslationHom k a))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (p1A1Ring k))) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : p1InfRing k ≤ B1)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (p1InfRing k)))
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
      exact RingHom.ext fun c => Subtype.ext (ratTranslationEquiv_ratC k a c)
    have h2 : p1TransInfChartMap k a ⟨true⟩ ≫ D.str =
        𝒱.f ⟨true⟩ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (p1InfRing k))) := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (D.ι_str ⟨true⟩)).trans ?_)
      change Spec.map (CommRingCat.ofHom (p1InfTranslationHom k a)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (p1InfRing k))) =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (p1InfRing_le_p1TransB2 k a)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (p1InfRing k)))
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
      exact RingHom.ext fun c => Subtype.ext (ratTranslationEquiv_ratC k a c)
    rw [Category.assoc, h1, Category.assoc, h2, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  · have hτ12 : ∀ x, x ∈ (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) →
        ratTranslationEquiv k a x ∈ B12 := fun x hx => by
      let S : Subalgebra k (RatFunc k) :=
        { carrier := {y : RatFunc k | ratTranslationEquiv k a y ∈ B12}
          mul_mem' := fun ha hb => by
            show ratTranslationEquiv k a _ ∈ B12
            rw [map_mul]; exact mul_mem ha hb
          add_mem' := fun ha hb => by
            show ratTranslationEquiv k a _ ∈ B12
            rw [map_add]; exact add_mem ha hb
          algebraMap_mem' := fun c => by
            change ratTranslationEquiv k a (ratC c) ∈ B12
            rw [ratTranslationEquiv_ratC]; exact B12.algebraMap_mem c }
      exact (sup_le
        (fun y hy => (le_sup_left : B1 ≤ B12)
          ((le_sup_right : p1A1Ring k ≤ B1) (ratTranslationEquiv_mem_p1A1Ring k a hy)))
        (fun y hy => (le_sup_right : B2 ≤ B12) (ratTranslationEquiv_mem_p1TransB2 k a hy)) :
        p1A1Ring k ⊔ p1InfRing k ≤ S) hx
    let φ12 : (p1A1Ring k ⊔ p1InfRing k : Subalgebra k (RatFunc k)) →+* B12 :=
      { toFun := fun x => ⟨ratTranslationEquiv k a x.1, hτ12 x.1 x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    have hL : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          ((Subalgebra.inclusion (le_sup_right : p1A1Ring k ≤ B1)).toRingHom.comp
            (p1A1TranslationHom k a))) =
        Spec.map (CommRingCat.ofHom φ12) ≫ D.toSchemeGlueData.f ⟨false⟩ ⟨true⟩ := by
      change Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            ((Subalgebra.inclusion (le_sup_right : p1A1Ring k ≤ B1)).toRingHom.comp
              (p1A1TranslationHom k a))) =
        Spec.map (CommRingCat.ofHom φ12) ≫
          Spec.map (CommRingCat.ofHom
            (Subalgebra.inclusion (le_sup_left : p1A1Ring k ≤ p1A1Ring k ⊔ p1InfRing k)).toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
      exact RingHom.ext fun _ => Subtype.ext rfl
    have hR : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (p1InfTranslationHom k a)) =
        Spec.map (CommRingCat.ofHom φ12) ≫
          D.toSchemeGlueData.t ⟨false⟩ ⟨true⟩ ≫ D.toSchemeGlueData.f ⟨true⟩ ⟨false⟩ := by
      change Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (p1InfTranslationHom k a)) =
        Spec.map (CommRingCat.ofHom φ12) ≫
          Spec.map (CommRingCat.ofHom
            (Subalgebra.inclusion (le_of_eq (sup_comm (p1InfRing k) (p1A1Ring k)))).toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            (Subalgebra.inclusion (le_sup_left : p1InfRing k ≤ p1InfRing k ⊔ p1A1Ring k)).toRingHom)
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
      exact RingHom.ext fun _ => Subtype.ext rfl
    have hLHS : j ≫ pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ p1TransInfChartMap k a ⟨false⟩ =
        Spec.map (CommRingCat.ofHom φ12) ≫ D.toSchemeGlueData.f ⟨false⟩ ⟨true⟩ ≫ D.ι ⟨false⟩ :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ p1TransInfChartMap k a ⟨false⟩) hj_fst).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ D.ι ⟨false⟩) hL).trans (Category.assoc _ _ _)
    have hRHS : j ≫ pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ p1TransInfChartMap k a ⟨true⟩ =
        Spec.map (CommRingCat.ofHom φ12) ≫
          D.toSchemeGlueData.t ⟨false⟩ ⟨true⟩ ≫ D.toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫ D.ι ⟨true⟩ :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ p1TransInfChartMap k a ⟨true⟩) hj_snd).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ D.ι ⟨true⟩) hR).trans
              ((Category.assoc _ _ _).trans
                (congrArg (Spec.map (CommRingCat.ofHom φ12) ≫ ·) (Category.assoc _ _ _)))
    exact hLHS.trans ((congrArg (Spec.map (CommRingCat.ofHom φ12) ≫ ·)
      (D.toSchemeGlueData.glue_condition ⟨false⟩ ⟨true⟩).symm).trans hRHS.symm)

def p1TransInfMap (k : Type u) [Field k] (a : k) :
    Spec (.of (p1InfRing k)) ⟶ (p1GlueData k).glued :=
  Scheme.Cover.glueMorphisms (p1TransInfCover k a) (fun b => p1TransInfChartMap k a b) (by
    intro b₁ b₂
    rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
    · have _ : IsOpenImmersion ((p1TransInfCover k a).f ⟨false⟩) :=
        (p1TransInfCover k a).map_prop ⟨false⟩
      have hfs : pullback.fst ((p1TransInfCover k a).f ⟨false⟩) ((p1TransInfCover k a).f ⟨false⟩) =
          pullback.snd ((p1TransInfCover k a).f ⟨false⟩) ((p1TransInfCover k a).f ⟨false⟩) :=
        (cancel_mono ((p1TransInfCover k a).f ⟨false⟩)).mp pullback.condition
      rw [hfs]
    · exact p1TransInfChartMap_overlap k a
    · rw [← cancel_epi (pullbackSymmetry ((p1TransInfCover k a).f ⟨false⟩)
        ((p1TransInfCover k a).f ⟨true⟩)).hom]
      change (pullbackSymmetry _ _).hom ≫ pullback.fst _ _ ≫ p1TransInfChartMap k a ⟨true⟩ =
        (pullbackSymmetry _ _).hom ≫ pullback.snd _ _ ≫ p1TransInfChartMap k a ⟨false⟩
      rw [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      exact (p1TransInfChartMap_overlap k a).symm
    · have _ : IsOpenImmersion ((p1TransInfCover k a).f ⟨true⟩) :=
        (p1TransInfCover k a).map_prop ⟨true⟩
      have hfs : pullback.fst ((p1TransInfCover k a).f ⟨true⟩) ((p1TransInfCover k a).f ⟨true⟩) =
          pullback.snd ((p1TransInfCover k a).f ⟨true⟩) ((p1TransInfCover k a).f ⟨true⟩) :=
        (cancel_mono ((p1TransInfCover k a).f ⟨true⟩)).mp pullback.condition
      rw [hfs])

lemma ι_false_p1TransInfMap (k : Type u) [Field k] (a : k) :
    (p1TransInfCover k a).f ⟨false⟩ ≫ p1TransInfMap k a = p1TransInfChartMap k a ⟨false⟩ := by
  dsimp only [p1TransInfMap]
  exact Scheme.Cover.ι_glueMorphisms (p1TransInfCover k a) _ _ ⟨false⟩

lemma ι_true_p1TransInfMap (k : Type u) [Field k] (a : k) :
    (p1TransInfCover k a).f ⟨true⟩ ≫ p1TransInfMap k a = p1TransInfChartMap k a ⟨true⟩ := by
  dsimp only [p1TransInfMap]
  exact Scheme.Cover.ι_glueMorphisms (p1TransInfCover k a) _ _ ⟨true⟩

/-- Chart map `Spec ((p1GlueData k).A b) ⟶ (p1GlueData k).glued` for translation by `a`. -/
def p1GlueTransChart (k : Type u) [Field k] (a : k) (b : ULift.{u} Bool) :
    Spec (.of ((p1GlueData k).A b)) ⟶ (p1GlueData k).glued :=
  match b with
  | ⟨false⟩ => Spec.map (CommRingCat.ofHom (p1A1TranslationHom k a)) ≫ (p1GlueData k).ι ⟨false⟩
  | ⟨true⟩ => p1TransInfMap k a

lemma p1GlueTranslationHom_overlap (k : Type u) [Field k] (a : k) :
    (p1GlueData k).toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫ p1GlueTransChart k a ⟨true⟩ =
      ((p1GlueData k).toSchemeGlueData.t ⟨true⟩ ⟨false⟩ ≫
        (p1GlueData k).toSchemeGlueData.f ⟨false⟩ ⟨true⟩) ≫ p1GlueTransChart k a ⟨false⟩ := by
  have h1 : (p1GlueData k).toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫ p1TransInfMap k a =
      p1TransInfChartMap k a ⟨false⟩ := ι_false_p1TransInfMap k a
  have hspec :
      Spec.map (CommRingCat.ofHom
        ((Subalgebra.inclusion (le_sup_right : p1A1Ring k ≤ p1InfRing k ⊔ p1A1Ring k)).toRingHom.comp
          (p1A1TranslationHom k a))) =
      ((p1GlueData k).toSchemeGlueData.t ⟨true⟩ ⟨false⟩ ≫
        (p1GlueData k).toSchemeGlueData.f ⟨false⟩ ⟨true⟩) ≫
        Spec.map (CommRingCat.ofHom (p1A1TranslationHom k a)) := by
    change Spec.map (CommRingCat.ofHom
        ((Subalgebra.inclusion (le_sup_right : p1A1Ring k ≤ p1InfRing k ⊔ p1A1Ring k)).toRingHom.comp
          (p1A1TranslationHom k a))) =
      (Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion (le_of_eq (sup_comm (p1A1Ring k) (p1InfRing k)))).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion (le_sup_left : p1A1Ring k ≤ p1A1Ring k ⊔ p1InfRing k)).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (p1A1TranslationHom k a))
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
    exact RingHom.ext fun _ => Subtype.ext rfl
  exact h1.trans ((congrArg (· ≫ (p1GlueData k).ι ⟨false⟩) hspec).trans (Category.assoc _ _ _))

private lemma glue_compat_symm {C : Type*} [Category C] {V₁ V₂ U₁ U₂ X : C}
    (t₁₂ : V₁ ⟶ V₂) (t₂₁ : V₂ ⟶ V₁) (f₁₂ : V₁ ⟶ U₁) (f₂₁ : V₂ ⟶ U₂)
    (g₁ : U₁ ⟶ X) (g₂ : U₂ ⟶ X)
    (ht : t₁₂ ≫ t₂₁ = 𝟙 V₁) (h : f₂₁ ≫ g₂ = (t₂₁ ≫ f₁₂) ≫ g₁) :
    f₁₂ ≫ g₁ = (t₁₂ ≫ f₂₁) ≫ g₂ := by
  calc f₁₂ ≫ g₁ = 𝟙 V₁ ≫ f₁₂ ≫ g₁ := (Category.id_comp _).symm
    _ = (t₁₂ ≫ t₂₁) ≫ f₁₂ ≫ g₁ := by rw [ht]
    _ = t₁₂ ≫ (t₂₁ ≫ f₁₂) ≫ g₁ := by simp only [Category.assoc]
    _ = t₁₂ ≫ f₂₁ ≫ g₂ := by rw [← h]
    _ = (t₁₂ ≫ f₂₁) ≫ g₂ := (Category.assoc _ _ _).symm

private lemma glue_compat_diag {C : Type*} [Category C] {V U X : C}
    (t : V ⟶ V) (f : V ⟶ U) (g : U ⟶ X) (ht : t = 𝟙 V) :
    f ≫ g = (t ≫ f) ≫ g := by
  rw [ht, Category.id_comp]

lemma p1GlueTranslationHom_compat (k : Type u) [Field k] (a : k)
    (p : (p1GlueData k).toSchemeGlueData.J × (p1GlueData k).toSchemeGlueData.J) :
    (p1GlueData k).toSchemeGlueData.f p.1 p.2 ≫ p1GlueTransChart k a p.1 =
      ((p1GlueData k).toSchemeGlueData.t p.1 p.2 ≫
        (p1GlueData k).toSchemeGlueData.f p.2 p.1) ≫ p1GlueTransChart k a p.2 := by
  rcases p with ⟨⟨_ | _⟩, ⟨_ | _⟩⟩
  · exact glue_compat_diag _ _ _ ((p1GlueData k).toSchemeGlueData.t_id ⟨false⟩)
  · exact glue_compat_symm _ _ _ _ _ _ ((p1GlueData k).toSchemeGlueData.t_inv ⟨false⟩ ⟨true⟩)
      (p1GlueTranslationHom_overlap k a)
  · exact p1GlueTranslationHom_overlap k a
  · exact glue_compat_diag _ _ _ ((p1GlueData k).toSchemeGlueData.t_id ⟨true⟩)

def p1GlueTranslationHom (k : Type u) [Field k] (a : k) :
    (p1GlueData k).glued ⟶ (p1GlueData k).glued :=
  Multicoequalizer.desc (p1GlueData k).toSchemeGlueData.diagram _
    (fun (b : ULift.{u} Bool) => p1GlueTransChart k a b)
    (p1GlueTranslationHom_compat k a)

private lemma ι_false_p1GlueTranslationHom (k : Type u) [Field k] (a : k) :
    (p1GlueData k).ι ⟨false⟩ ≫ p1GlueTranslationHom k a =
      Spec.map (CommRingCat.ofHom (p1A1TranslationHom k a)) ≫ (p1GlueData k).ι ⟨false⟩ := by
  dsimp only [p1GlueTranslationHom]
  exact Multicoequalizer.π_desc (p1GlueData k).toSchemeGlueData.diagram _ _ _ ⟨false⟩

private lemma ι_true_p1GlueTranslationHom (k : Type u) [Field k] (a : k) :
    (p1GlueData k).ι ⟨true⟩ ≫ p1GlueTranslationHom k a = p1TransInfMap k a := by
  dsimp only [p1GlueTranslationHom]
  exact Multicoequalizer.π_desc (p1GlueData k).toSchemeGlueData.diagram _ _ _ ⟨true⟩

set_option backward.isDefEq.respectTransparency false in
lemma p1GlueTranslationHom_over (k : Type u) [Field k] (a : k) :
    p1GlueTranslationHom k a ≫ (p1GlueData k).str = (p1GlueData k).str := by
  refine (p1GlueData k).glued_hom_ext fun b => ?_
  rcases b with ⟨_ | _⟩
  · rw [← Category.assoc, ι_false_p1GlueTranslationHom, Category.assoc,
      (p1GlueData k).ι_str, ← Spec.map_comp]
    refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
    exact RingHom.ext fun c => Subtype.ext (ratTranslationEquiv_ratC k a c)
  · rw [← Category.assoc, ι_true_p1GlueTranslationHom, (p1GlueData k).ι_str]
    refine Scheme.Cover.hom_ext (p1TransInfCover k a) _ _ fun b => ?_
    rcases b with ⟨_ | _⟩
    · rw [← Category.assoc, ι_false_p1TransInfMap]
      dsimp only [p1TransInfChartMap, p1TransInfCover, specOpenCoverOfLocalizations]
      rw [Category.assoc, (p1GlueData k).ι_str, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
      exact RingHom.ext fun c => Subtype.ext (ratTranslationEquiv_ratC k a c)
    · rw [← Category.assoc, ι_true_p1TransInfMap]
      dsimp only [p1TransInfChartMap, p1TransInfCover, specOpenCoverOfLocalizations]
      rw [Category.assoc, (p1GlueData k).ι_str, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
      exact RingHom.ext fun c => Subtype.ext (ratTranslationEquiv_ratC k a c)

set_option backward.isDefEq.respectTransparency false in
lemma p1GlueTranslationHom_comp_id (k : Type u) [Field k] (a b : k) (hab : a + b = 0) :
    p1GlueTranslationHom k a ≫ p1GlueTranslationHom k b = 𝟙 (p1GlueData k).glued := by
  have _ : IsReduced (p1GlueData k).glued := p1Glue_isReduced k
  have hdom : IsDominant ((p1GlueData k).ι ⟨false⟩) := p1Glue_ι_false_isDominant k
  refine ext_of_isDominant_of_isSeparated (p1GlueData k).str
    (by rw [Category.assoc, p1GlueTranslationHom_over, p1GlueTranslationHom_over, Category.id_comp])
    ((p1GlueData k).ι ⟨false⟩) ?_
  rw [Category.comp_id, ← Category.assoc, ι_false_p1GlueTranslationHom, Category.assoc,
    ι_false_p1GlueTranslationHom, ← Category.assoc, ← Spec.map_comp]
  have hid : CommRingCat.ofHom (p1A1TranslationHom k b) ≫ CommRingCat.ofHom (p1A1TranslationHom k a) =
      𝟙 (CommRingCat.of (p1A1Ring k)) := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x => Subtype.ext ?_
    have h1 : (polyTranslationEquiv b).toRingEquiv.trans (polyTranslationEquiv a).toRingEquiv =
        RingEquiv.refl k[X] := by
      refine RingEquiv.ext fun p => ?_
      change polyTranslationEquiv a (polyTranslationEquiv b p) = p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        have hCb : polyTranslationEquiv b (Polynomial.C c) = Polynomial.C c :=
          (polyTranslationEquiv b).commutes c
        have hCa : polyTranslationEquiv a (Polynomial.C c) = Polynomial.C c :=
          (polyTranslationEquiv a).commutes c
        have hCab : polyTranslationEquiv a (Polynomial.C b) = Polynomial.C b :=
          (polyTranslationEquiv a).commutes b
        have hXb : polyTranslationEquiv b Polynomial.X = Polynomial.X + Polynomial.C b := by
          change Polynomial.aeval (Polynomial.X + Polynomial.C b) Polynomial.X = _
          exact Polynomial.aeval_X _
        have hXa : polyTranslationEquiv a Polynomial.X = Polynomial.X + Polynomial.C a := by
          change Polynomial.aeval (Polynomial.X + Polynomial.C a) Polynomial.X = _
          exact Polynomial.aeval_X _
        rw [hCb, hCa, hXb, map_add, hXa, hCab,
          add_assoc, ← map_add, hab, map_zero, add_zero]
    change ((ratTranslationEquiv k b).trans (ratTranslationEquiv k a)) x.1 = x.1
    dsimp only [ratTranslationEquiv]
    rw [← IsFractionRing.ringEquivOfRingEquiv_comp (RatFunc k) (RatFunc k) (RatFunc k), h1, IsFractionRing.ringEquivOfRingEquiv_refl]; rfl
  rw [hid, Spec.map_id]
  exact Category.id_comp ((p1GlueData k).ι ⟨false⟩)

/-- Translation `k`-automorphism `p1TranslationIso k γ : ℙ¹_k ≅ ℙ¹_k` restricting to `X ↦ X + γ`
on `A1Open (Spec k)`. -/
def p1TranslationIso (k : Type u) [Field k] (γ : k) :
    (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme :=
  (p1GlueIsoProjectiveLine k).symm ≪≫
    { hom := p1GlueTranslationHom k γ
      inv := p1GlueTranslationHom k (-γ)
      hom_inv_id := p1GlueTranslationHom_comp_id k γ (-γ) (add_neg_cancel γ)
      inv_hom_id := p1GlueTranslationHom_comp_id k (-γ) γ (neg_add_cancel γ) } ≪≫
    p1GlueIsoProjectiveLine k

lemma p1TranslationIso_over (k : Type u) [Field k] (γ : k) :
    (p1TranslationIso k γ).hom ≫ (projectiveLine k).str = (projectiveLine k).str := by
  dsimp only [p1TranslationIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, p1GlueIsoProjectiveLine_over,
    p1GlueTranslationHom_over]
  rw [← p1GlueIsoProjectiveLine_over, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
lemma p1TranslationIso_restrict_A1 (k : Type u) [Field k] (γ : k) :
    (A1Open (Spec (.of k))).ι ≫ (p1TranslationIso k γ).hom =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom (polyTranslationEquiv γ).toRingHom) ≫
        (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι := by
  have hι := ι_false_p1GlueIsoProjectiveLine k
  have hinv : (A1Open (Spec (.of k))).ι ≫ (p1GlueIsoProjectiveLine k).inv =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring k).symm.toRingHom) ≫
        (p1GlueData k).ι ⟨false⟩ :=
    ι_false_projectiveLineToP1Glue k
  dsimp only [p1TranslationIso]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← Category.assoc,
    hinv]
  simp only [Category.assoc]
  rw [← Category.assoc ((p1GlueData k).ι ⟨false⟩), ι_false_p1GlueTranslationHom,
    Category.assoc, hι]
  simp only [← Spec.map_comp_assoc]
  congr 2; apply congrArg Spec.map; apply CommRingCat.hom_ext
  refine RingHom.ext fun p => ?_
  apply (polyEquivP1A1Ring k).injective
  change (polyEquivP1A1Ring k) ((polyEquivP1A1Ring k).symm
      (p1A1TranslationHom k γ (polyEquivP1A1Ring k p))) =
    polyEquivP1A1Ring k (polyTranslationEquiv γ p)
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
    change ratTranslationEquiv k γ ((polyEquivP1A1Ring k (Polynomial.C c) : p1A1Ring k) : RatFunc k) *
        (ratTranslationEquiv k γ ((polyEquivP1A1Ring k Polynomial.X : p1A1Ring k) : RatFunc k)) ^ n = _
    have hC : ((polyEquivP1A1Ring k (Polynomial.C c) : p1A1Ring k) : RatFunc k) = ratC c :=
      congrArg (Subtype.val : p1A1Ring k → RatFunc k) ((polyEquivP1A1Ring k).commutes c)
    have hCγ : ((polyEquivP1A1Ring k (Polynomial.C γ) : p1A1Ring k) : RatFunc k) = ratC γ :=
      congrArg (Subtype.val : p1A1Ring k → RatFunc k) ((polyEquivP1A1Ring k).commutes γ)
    have hTC : polyTranslationEquiv γ (Polynomial.C c) = Polynomial.C c :=
      (polyTranslationEquiv γ).commutes c
    have hTX : polyTranslationEquiv γ Polynomial.X = Polynomial.X + Polynomial.C γ := by
      change Polynomial.aeval (Polynomial.X + Polynomial.C γ) Polynomial.X = _
      exact Polynomial.aeval_X _
    rw [hTC, hTX, map_add, Subalgebra.coe_add, hC, hCγ, polyEquivP1A1Ring_X k,
      ratTranslationEquiv_ratC, ratTranslationEquiv_ratX]

end P1Translation

end SimplyBranched.Conductors.DDMM
