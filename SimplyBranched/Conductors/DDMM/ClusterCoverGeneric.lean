/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterCoverGenFactor

/-!
# Generic Fibre Isomorphism and `IntegralModelData` for `ℋ`

Identifies the generic fibre `ℋ ×_{Spec 𝒪_L} Spec L` of the normal cluster-tree cover `ℋ`
with `curveBaseChange H L` over `Spec L` (equivariantly for the inertia action!) using our
normalization characterization `isIso_normalizationDesc_of_normal_integral`, and packages
`clusterIntegralModel : IntegralModelData p L H` (including `genericIso_over`!).
-/

@[expose] public noncomputable section
namespace SimplyBranched.Conductors.DDMM
open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField TensorProduct
universe u

/-! ## Section 1: Factorization Through `ℋ_L` -/

private abbrev coverGen_field {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {L : IntermediateField K (NormedAlgCl K)} (c : K) (f : K[X]) (hc : c ≠ 0) (hf_mon : f.Monic)
    (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Field (CoverAmbientField L c f) :=
  quadExtRatFuncField ((map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
    (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
        have := polyRootSetIn_card L hf_sep hf_splits; omega)

section GenericFactorCover

variable {p : ℕ} [Fact p.Prime]
  {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])
  (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
  (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
  (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
  (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)

private def coverGen_φL (i : ChartIdx L f) :
    (clusterModelGenGlueData ϖ hϖ f hR2).A i →+*
      ((clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc
        (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ)).A i :=
  subalgebraBaseChangeLocMap (L' := L) (quadExtBaseMap (fRat (algebraMap K L c) (f.map (algebraMap K L))))
    (fun _ => rfl) (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) (fun _ => rfl)

private lemma coverGen_φL_val (i : ChartIdx L f) (x : (clusterModelGenGlueData ϖ hϖ f hR2).A i) :
    (coverGen_φL (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i x : CoverAmbientField L c f) =
      quadExtBaseMap (fRat (algebraMap K L c) (f.map (algebraMap K L))) x.1 := rfl

private def coverGen_gal_R0 (σ : L ≃ₐ[K] L) :
    let i0 : ChartIdx L f := Sum.inr (Sum.inl (rootProper f hR2))
    let DHL := (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc
      (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ)
    DHL.A i0 →+* DHL.A i0 :=
  let i0 : ChartIdx L f := Sum.inr (Sum.inl (rootProper f hR2))
  have hidx_fix : chartIdxEquiv f σ i0 = i0 :=
    congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (polyRootSetIn_image_galois L f σ) : properClusterAction σ (rootProper f hR2) = rootProper f hR2)
  subalgebraBaseChangeLocAut (L' := L)
    ((clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).A i0)
    (galQuadExt c f σ⁻¹) σ⁻¹.toRingEquiv (galQuadExt_algebraMap_L (L := L) c f σ⁻¹) fun z hz =>
      (coverRing_galois_iff (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ i0 z).mp (hidx_fix.symm ▸ hz)

private lemma coverGen_gal_R0_val (σ : L ≃ₐ[K] L)
    (x : ((clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc
      (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ)).A (Sum.inr (Sum.inl (rootProper f hR2)))) :
    (coverGen_gal_R0 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ x : CoverAmbientField L c f) =
      galQuadExt c f σ⁻¹ x.1 := rfl

private lemma coverGen_hSpec :
    let R0 := rootProper f hR2
    let incH := (Subalgebra.inclusion (coverRingL_sm_isLoc_quadA1 (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 R0).choose).toRingHom
    let incSm := (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 R0)).toRingHom
    let φL := coverGen_φL (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl R0))
    (Spec.map (CommRingCat.ofHom incH) ≫ Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L[X] (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))))) =
      Spec.map (CommRingCat.ofHom φL) ≫ Spec.map (CommRingCat.ofHom incSm) ≫
        Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring L).toRingHom) :=
  spec_map_comp3_eq_comp3 (algebraMap L[X] _) (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom
    (Subalgebra.inclusion (coverRingL_sm_isLoc_quadA1 (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (rootProper f hR2)).choose).toRingHom
    (polyEquivP1A1Ring L).toRingHom (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 (rootProper f hR2))).toRingHom
    (coverGen_φL (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl (rootProper f hR2))))
    fun q => Subtype.ext <|
      (hyperellipticEquivQuadSubalgebra_algebraMap_poly (L := L) c f q).trans <|
        (congrArg (quadExtBaseMap _) (polyEquivP1A1Ring_coe q).symm).trans
          (coverGen_φL_val (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
            (Sum.inr (Sum.inl (rootProper f hR2)))
            ((Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 (rootProper f hR2))).toRingHom
              ((polyEquivP1A1Ring L).toRingEquiv.toRingHom q))).symm

private lemma coverGen_hW_comm (σ : L ≃ₐ[K] L) :
    let incH := (Subalgebra.inclusion (coverRingL_sm_isLoc_quadA1 (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (rootProper f hR2)).choose).toRingHom
    let gal_R0 := coverGen_gal_R0 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ
    Spec.map (CommRingCat.ofHom incH) ≫ Spec.map (CommRingCat.ofHom (coverGen_galBA1 (L := L) c f σ).toRingHom) =
      Spec.map (CommRingCat.ofHom gal_R0) ≫ Spec.map (CommRingCat.ofHom incH) := by
  intro incH gal_R0
  exact spec_map_comp2_eq_comp2 (coverGen_galBA1 (L := L) c f σ).toRingHom incH incH gal_R0 fun x =>
    Subtype.ext (coverGen_gal_R0_val (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ (incH x)).symm

private lemma coverGen_hcomm_pb :
    let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
    let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
    let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let i0 : ChartIdx L f := Sum.inr (Sum.inl (rootProper f hR2))
    (DH.baseChangeLoc hlocL).ι i0 ≫ (DH.pullbackLocIso hlocL).inv ≫
      pullback.map strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))
        (clusterModelStr ϖ hϖ f hR2) (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))
        (clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, clusterCoverToModel_str]) (by simp) =
      Spec.map (CommRingCat.ofHom (coverGen_φL (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i0)) ≫
        (clusterModelGenGlueData ϖ hϖ f hR2).ι i0 ≫ ((clusterModelGlueData ϖ hϖ f hR2).pullbackLocIso hlocL).inv := by
  intro _ hlocL DH strℋ i0; let DM := clusterModelGlueData ϖ hϖ f hR2
  let φ : DM.A i0 →+* DH.A i0 := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i0
  let φL : (DM.baseChangeLoc hlocL).A i0 →+* (DH.baseChangeLoc hlocL).A i0 :=
    coverGen_φL (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i0
  have hπ_i : DH.ι i0 ≫ clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 =
      Spec.map (CommRingCat.ofHom φ) ≫ DM.ι i0 := by
    dsimp only [clusterCoverToModel, subringGlueDataMap]; exact Multicoequalizer.π_desc DH.toSchemeGlueData.diagram _ _ _ i0
  exact subringGlueData_ι_pullbackLocIso_inv_map hlocL DM DH
    (clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (clusterCoverToModel_str (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    i0 i0 (quadExtBaseMap (fRat (algebraMap K L c) (f.map (algebraMap K L)))) (fun _ => rfl) φ (fun _ => rfl) hπ_i
    φL (coverGen_φL_val (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i0)

private lemma coverGen_hcomm_gal (σ : L ≃ₐ[K] L) :
    let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
    let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
    let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let i0 : ChartIdx L f := Sum.inr (Sum.inl (rootProper f hR2))
    (DH.baseChangeLoc hlocL).ι i0 ≫ (DH.pullbackLocIso hlocL).inv ≫
      pullback.map strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))
        strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))
        (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom
        (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) (Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom))
        (clusterCoverAut_str (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).symm
        (galRingEquiv_spec_comm L σ⁻¹) =
      Spec.map (CommRingCat.ofHom (coverGen_gal_R0 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)) ≫
        (DH.baseChangeLoc hlocL).ι i0 ≫ (DH.pullbackLocIso hlocL).inv := by
  intro _ hlocL DH strℋ i0
  have hidx_fix : chartIdxEquiv f σ i0 = i0 :=
    congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (polyRootSetIn_image_galois L f σ) : properClusterAction σ (rootProper f hR2) = rootProper f hR2)
  let gal_R0 : (DH.baseChangeLoc hlocL).A i0 →+* (DH.baseChangeLoc hlocL).A i0 :=
    coverGen_gal_R0 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ
  dsimp only [clusterCoverAut]
  exact subringGlueData_ι_pullbackLocIso_inv_gluedAut_fixed hlocL DH (galQuadExt c f σ⁻¹) (chartIdxEquiv f σ)
    (coverRing_galois_iff (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)
    (galRingEquiv σ⁻¹) σ⁻¹.toRingEquiv (galQuadExt_algebraMap_L (L := L) c f σ⁻¹)
    (clusterCoverAut_str (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)
    (galRingEquiv_spec_comm L σ⁻¹) i0 hidx_fix gal_R0
    (coverGen_gal_R0_val (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)

private lemma comp_cancel_mid {C : Type*} [Category C] {A B D E F G : C}
    (w : A ⟶ B) (e₁ : B ⟶ D) (e₂ : D ⟶ B) (j : B ⟶ E) (p : E ⟶ F) (h : F ⟶ G) (d : A ⟶ E) (he : e₁ ≫ e₂ = 𝟙 B) (hw : w ≫ j = d) :
    (w ≫ e₁) ≫ (e₂ ≫ j ≫ p) ≫ h = d ≫ p ≫ h := by
  simp only [Category.assoc]; rw [← Category.assoc e₁ e₂, he, Category.id_comp, ← Category.assoc w, hw]
private lemma comp_cancel_pb {C : Type*} [Category C] {A B D E F G H : C}
    (w : A ⟶ B) (e₁ : B ⟶ D) (e₂ : D ⟶ B) (j : B ⟶ E) (p : E ⟶ F) (m : F ⟶ G) (k : G ⟶ H) (d : A ⟶ E) (he : e₁ ≫ e₂ = 𝟙 B) (hw : w ≫ j = d) :
    (w ≫ e₁) ≫ (e₂ ≫ j ≫ p) ≫ (m ≫ k) = (d ≫ p ≫ m) ≫ k := by
  simp only [Category.assoc]; rw [← Category.assoc e₁ e₂, he, Category.id_comp, ← Category.assoc w, hw]
private lemma comp_rhs_finish {C : Type*} [Category C] {A B D E F G H I : C}
    (φ : A ⟶ B) (ιM : B ⟶ D) (ePB : E ≅ D) (toP1 : D ⟶ F) (glue : F ⟶ G) (inc : B ⟶ H) (ι0 : H ⟶ F) (poly : H ⟶ I) (tail : I ⟶ G)
    (h1 : ιM ≫ toP1 = inc ≫ ι0) (h2 : ι0 ≫ glue = poly ≫ tail) : (φ ≫ ιM ≫ ePB.inv) ≫ (ePB.hom ≫ toP1 ≫ glue) = (φ ≫ inc ≫ poly) ≫ tail := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]; rw [← Category.assoc ιM, h1, Category.assoc, h2, ← Category.assoc, ← Category.assoc]
private lemma comp_gal_rhs {C : Type*} [Category C] {A B D E F : C}
    (w : A ⟶ B) (e₁ : B ⟶ D) (g : D ⟶ D) (e₂ : D ⟶ B) (j : B ⟶ E) (p : E ⟶ F) (a : A ⟶ A) (d : A ⟶ E)
    (hwg : w ≫ e₁ ≫ g ≫ e₂ = a ≫ w) (hwj : w ≫ j = d) : (w ≫ e₁) ≫ g ≫ (e₂ ≫ j ≫ p) = a ≫ d ≫ p := by
  have h1 : (w ≫ e₁) ≫ g ≫ (e₂ ≫ j ≫ p) = (w ≫ e₁ ≫ g ≫ e₂) ≫ j ≫ p := by simp only [Category.assoc]
  rw [h1, hwg]; simp only [Category.assoc, ← Category.assoc w, hwj]

private def coverGen_𝒲H : (Spec (.of (quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)))).OpenCover :=
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
  let DHL := (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL
  let B_A1 : Subalgebra L (CoverAmbientField L c f) := quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)
  let hA1_elem : ProperCluster L f → B_A1 := fun s =>
    ⟨algebraMap (RatFunc L) (CoverAmbientField L c f) (∏ r ∈ (polyRootSetIn L f) \ singChildRoots f s, (ratX L - ratC r)),
      prod_mem fun r _ => sub_mem (Algebra.subset_adjoin (Set.mem_singleton _)) ((p1A1Ring L).algebraMap_mem r), zero_mem _⟩
  let hBA1 := fun s => coverRingL_sm_isLoc_quadA1 (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s
  specOpenCoverOfLocalizations (R := L) (F := CoverAmbientField L c f) (A := B_A1) (ι := ProperCluster L f)
    (fun s => DHL.A (Sum.inr (Sum.inl s))) (fun s => (hBA1 s).choose) hA1_elem
    (fun s => (hBA1 s).choose_spec) (coverGen_B_A1_cover_hcov (L := L) c f hR2)

private def coverGen_jBA1 :
    let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
    Spec (.of (quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f))) ⟶
      ((clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL).glued :=
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
  let DHL := (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL
  let hBA1 := fun s => coverRingL_sm_isLoc_quadA1 (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s
  (coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).glueMorphisms
    (fun s => DHL.ι (Sum.inr (Sum.inl s)))
    (specOpenCover_glue_compat_sup DHL (fun s => Sum.inr (Sum.inl s)) (fun s => (hBA1 s).choose) _
      (fun s => (hBA1 s).choose_spec) (coverGen_B_A1_cover_hcov (L := L) c f hR2))

private def coverGen_jℋ :
    Spec (.of (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L)))) ⟶
      pullback (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
        (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) :=
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).symm.toRingHom) ≫
    coverGen_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
    (DH.pullbackLocIso hlocL).inv

private lemma coverGen_jℋ_isOpenImmersion :
    IsOpenImmersion (coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) := by
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
  let DHL := (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL
  let hBA1 := fun s => coverRingL_sm_isLoc_quadA1 (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s
  have _ : IsIso (Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).symm.toRingHom)) :=
    isIso_specMap_ringEquiv (hyperellipticEquivQuadSubalgebra (L := L) c f).symm
  have _ : IsOpenImmersion (coverGen_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) :=
    specOpenCover_glue_isOpenImmersion DHL (fun s => Sum.inr (Sum.inl s)) (fun s => (hBA1 s).choose) _
      (fun s => (hBA1 s).choose_spec) (coverGen_B_A1_cover_hcov (L := L) c f hR2)
  dsimp only [coverGen_jℋ]; infer_instance

private lemma coverGen_jℋ_snd :
    coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
      pullback.snd (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
        (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) =
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L (quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)))) := by
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let DHL := DH.baseChangeLoc hlocL
  let hBA1 := fun s => coverRingL_sm_isLoc_quadA1 (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s
  dsimp only [coverGen_jℋ]; simp only [Category.assoc]
  rw [← SubringGlueData.pullbackLocIso_over hlocL DH, Iso.inv_hom_id_assoc]
  congr 1
  exact specOpenCover_glue_str_sup DHL (fun s => Sum.inr (Sum.inl s)) (fun s => (hBA1 s).choose) _
    (fun s => (hBA1 s).choose_spec) (coverGen_B_A1_cover_hcov (L := L) c f hR2)

private lemma spec_isReduced_of_isDomain {R : Type u} [CommRing R] [IsDomain R] :
    IsReduced (Spec (.of R)) := inferInstance

private lemma spec_irreducibleSpace_of_isDomain {R : Type u} [CommRing R] [IsDomain R] :
    IrreducibleSpace (Spec (.of R)) := inferInstance

private lemma coverGen_ι0_isDominant :
    IsDominant ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) := by
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
  let DHL := (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL
  let R_A1 := HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))
  have _ : IsDomain R_A1 := (hyperellipticToQuadExtRatFunc_injective _ _).isDomain _
  have _ : IrreducibleSpace (Spec (.of R_A1)) := spec_irreducibleSpace_of_isDomain
  let eBA1 := hyperellipticEquivQuadSubalgebra (L := L) c f
  let eF := Spec.map (CommRingCat.ofHom eBA1.toRingHom)
  let 𝒲_H := coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let R0 := rootProper f hR2
  have _ : IsIso eF := isIso_specMap_ringEquiv eBA1
  have _ : IsOpenImmersion (𝒲_H.f R0 ≫ eF) :=
    @IsOpenImmersion.comp _ _ _ (𝒲_H.f R0) eF (𝒲_H.map_prop R0) (IsOpenImmersion.of_isIso eF)
  have _ : Nonempty (𝒲_H.X R0) :=
    ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (DHL.A (Sum.inr (Sum.inl R0))))⟩
  exact isDominant_of_openImmersion_irreducible (𝒲_H.f R0 ≫ eF)

private lemma coverGen_jℋ_f0_over :
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let π_ℋ_L : pullback strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) ⟶ curveBaseChange (projectiveLine K) L :=
      pullback.map strℋ _ (clusterModelStr ϖ hϖ f hR2) _
        (clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, clusterCoverToModel_str]) (by simp) ≫ (clusterModelGenericIso ϖ hϖ f hR2).hom
    coverGen_f0 (L := L) c f ≫ pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      (coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫ π_ℋ_L) ≫
        pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  intro strℋ π_ℋ_L
  rw [coverGen_f0_snd]; dsimp only [π_ℋ_L]
  simp only [Category.assoc, clusterModelGenericIso_over, pullback.map_snd, Category.comp_id]
  rw [coverGen_jℋ_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2]
  exact coverGen_eBA1_symm_over (L := L) c f

private lemma coverGen_𝒲H_f_eq :
    let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
    (coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (coverRingL_sm_isLoc_quadA1 (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (rootProper f hR2)).choose).toRingHom) :=
  rfl

private lemma coverGen_jℋ_eq :
    let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
    coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 =
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).symm.toRingHom) ≫
        coverGen_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
        ((clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).pullbackLocIso
          (isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ)).inv :=
  rfl

private lemma specOpenCover_glue_ι {L' F : Type u} [Field L'] [Field F] [Algebra L' F]
    (D : SubringGlueData L' F) {A0 : Subalgebra L' F} {ι : Type u} (idx : ι → D.J)
    (hA0 : ∀ s : ι, A0 ≤ D.A (idx s)) (h : ι → A0)
    (hloc : ∀ s : ι, let _ : Algebra A0 (D.A (idx s)) := (Subalgebra.inclusion (hA0 s)).toAlgebra
      IsLocalization.Away (h s) (D.A (idx s)))
    (hcov : ∀ P : PrimeSpectrum A0, ∃ s : ι, h s ∉ P.asIdeal) (i : ι) :
    let 𝒲 := specOpenCoverOfLocalizations (R := L') (F := F) (A := A0) (ι := ι)
      (fun s => D.A (idx s)) hA0 h hloc hcov
    𝒲.f i ≫ 𝒲.glueMorphisms (fun s => D.ι (idx s))
      (specOpenCover_glue_compat_sup D idx hA0 h hloc hcov) = D.ι (idx i) :=
  (specOpenCoverOfLocalizations (R := L') (F := F) (A := A0) (ι := ι)
    (fun s => D.A (idx s)) hA0 h hloc hcov).ι_glueMorphisms _ _ i

private lemma coverGen_𝒲H_jBA1 :
    let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
    let DHL := (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL
    (coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      coverGen_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 =
      DHL.ι (Sum.inr (Sum.inl (rootProper f hR2))) := by
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
  let DHL := (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL
  let hBA1 := fun s => coverRingL_sm_isLoc_quadA1 (p := p) c f ϖ hϖ hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 s
  exact specOpenCover_glue_ι DHL (fun s => Sum.inr (Sum.inl s)) (fun s => (hBA1 s).choose) _
    (fun s => (hBA1 s).choose_spec) (coverGen_B_A1_cover_hcov (L := L) c f hR2) (rootProper f hR2)

private lemma coverGen_jℋ_f0_hSpec :
    let R0 := rootProper f hR2
    let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
    let R_A1 := HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))
    let incSm := (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 R0)).toRingHom
    let φL_R0 : (clusterModelGenGlueData ϖ hϖ f hR2).A (Sum.inr (Sum.inl R0)) →+*
        ((clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL).A (Sum.inr (Sum.inl R0)) :=
      coverGen_φL (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl R0))
    ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f R0 ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L[X] R_A1)) =
      Spec.map (CommRingCat.ofHom φL_R0) ≫ Spec.map (CommRingCat.ofHom incSm) ≫
        Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring L).toRingHom) := by
  intro R0 hlocL R_A1 incSm φL_R0
  rw [coverGen_𝒲H_f_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2]
  exact coverGen_hSpec (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2

private lemma coverGen_jℋ_f0_hRHS :
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let π_ℋ_L : pullback strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) ⟶ curveBaseChange (projectiveLine K) L :=
      pullback.map strℋ _ (clusterModelStr ϖ hϖ f hR2) _
        (clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, clusterCoverToModel_str]) (by simp) ≫ (clusterModelGenericIso ϖ hϖ f hR2).hom
    let R0 := rootProper f hR2
    let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
    let incSm := (Subalgebra.inclusion (p1A1Ring_le_chartRingL_sm ϖ hϖ f hR2 R0)).toRingHom
    let φL_R0 : (clusterModelGenGlueData ϖ hϖ f hR2).A (Sum.inr (Sum.inl R0)) →+*
        ((clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).baseChangeLoc hlocL).A (Sum.inr (Sum.inl R0)) :=
      coverGen_φL (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl R0))
    ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f R0 ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫
      coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫ π_ℋ_L =
      (Spec.map (CommRingCat.ofHom φL_R0) ≫ Spec.map (CommRingCat.ofHom incSm) ≫
        Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring L).toRingHom)) ≫ coverGen_tail (K := K) (L := L) := by
  intro strℋ π_ℋ_L R0 hlocL incSm φL_R0
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let DHL := DH.baseChangeLoc hlocL; let eBA1 := hyperellipticEquivQuadSubalgebra (L := L) c f
  let eF := Spec.map (CommRingCat.ofHom eBA1.toRingHom); let eS := Spec.map (CommRingCat.ofHom eBA1.symm.toRingHom)
  let 𝒲_H := coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let j_BA1 := coverGen_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let pbInv := (DH.pullbackLocIso hlocL).inv
  let pbMap := pullback.map strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))
    (clusterModelStr ϖ hϖ f hR2) (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))
    (clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, clusterCoverToModel_str]) (by simp)
  rw [coverGen_jℋ_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2]
  have h1 := comp_cancel_pb (𝒲_H.f R0) eF eS j_BA1 pbInv pbMap (clusterModelGenericIso ϖ hϖ f hR2).hom
    (DHL.ι (Sum.inr (Sum.inl R0))) (specMap_ringEquiv_comp_symm eBA1)
    (coverGen_𝒲H_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
  have h2 := congrArg (· ≫ (clusterModelGenericIso ϖ hϖ f hR2).hom)
    (coverGen_hcomm_pb (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
  have h3 := comp_rhs_finish (Spec.map (CommRingCat.ofHom φL_R0)) ((clusterModelGenGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl R0)))
    ((clusterModelGlueData ϖ hϖ f hR2).pullbackLocIso hlocL) (clusterModelGenToP1 ϖ hϖ f hR2).hom
    (p1GlueIsoBaseChange (K := K) (L := L)).hom (Spec.map (CommRingCat.ofHom incSm)) ((p1GlueData L).ι ⟨false⟩)
    (Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring L).toRingHom)) (coverGen_tail (K := K) (L := L))
    (ι_sm_clusterModelGenToP1Hom ϖ hϖ f hR2 R0) (ι_false_p1GlueIsoBaseChange (K := K) (L := L))
  exact h1.trans (h2.trans h3)

private lemma coverGen_jℋ_f0_ι0 :
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let π_ℋ_L : pullback strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) ⟶ curveBaseChange (projectiveLine K) L :=
      pullback.map strℋ _ (clusterModelStr ϖ hϖ f hR2) _
        (clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, clusterCoverToModel_str]) (by simp) ≫ (clusterModelGenericIso ϖ hϖ f hR2).hom
    ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫ coverGen_f0 (L := L) c f =
      ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
        Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫
        (coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫ π_ℋ_L) := by
  intro strℋ π_ℋ_L
  have hLHS : ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫ coverGen_f0 (L := L) c f =
      (((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
        Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L[X] (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L)))))) ≫
        coverGen_tail (K := K) (L := L) := by
    dsimp only [coverGen_f0]; exact (Category.assoc _ _ _).symm
  exact hLHS.trans <|
    (congrArg (· ≫ coverGen_tail (K := K) (L := L))
      (coverGen_jℋ_f0_hSpec (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)).trans
      (coverGen_jℋ_f0_hRHS (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).symm

private lemma coverGen_jℋ_f0 :
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let π_ℋ_L : pullback strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) ⟶ curveBaseChange (projectiveLine K) L :=
      pullback.map strℋ _ (clusterModelStr ϖ hϖ f hR2) _
        (clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, clusterCoverToModel_str]) (by simp) ≫ (clusterModelGenericIso ϖ hϖ f hR2).hom
    coverGen_f0 (L := L) c f = coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫ π_ℋ_L := by
  intro strℋ π_ℋ_L
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  have _ : IsDomain (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))) :=
    (hyperellipticToQuadExtRatFunc_injective _ _).isDomain _
  have _ : IsReduced (Spec (.of (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))))) :=
    spec_isReduced_of_isDomain
  have _ : IsDominant ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) :=
    coverGen_ι0_isDominant (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  exact ext_of_isDominant_of_isSeparated
    (pullback.snd (projectiveLine K).str (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (coverGen_jℋ_f0_over (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom))
    (coverGen_jℋ_f0_ι0 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)

private lemma coverGen_jℋ_gal_over (σ : L ≃ₐ[K] L) :
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    (coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
      pullback.map strℋ _ strℋ _
        (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom
        (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) (Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom))
        (clusterCoverAut_str (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).symm
        (galRingEquiv_spec_comm L σ⁻¹)) ≫
        pullback.snd strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) =
      (Spec.map (CommRingCat.ofHom (coverGen_galR (L := L) c f σ).toRingHom) ≫
        coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) ≫
        pullback.snd strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) := by
  intro strℋ
  let B_A1 : Subalgebra L (CoverAmbientField L c f) := quadExtSubalgebra (p1A1Ring L) (fRat_mem_p1A1Ring (L := L) c f)
  let eBA1 := hyperellipticEquivQuadSubalgebra (L := L) c f
  let eS := Spec.map (CommRingCat.ofHom eBA1.symm.toRingHom)
  let gR := coverGen_galR (L := L) c f σ
  have hSpec : (eS ≫ Spec.map (CommRingCat.ofHom (algebraMap L B_A1))) ≫ Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) =
      Spec.map (CommRingCat.ofHom gR.toRingHom) ≫ eS ≫ Spec.map (CommRingCat.ofHom (algebraMap L B_A1)) :=
    spec_map_comp3_eq_comp3 σ⁻¹.toRingHom (algebraMap L B_A1) eBA1.symm.toRingHom
      (algebraMap L B_A1) eBA1.symm.toRingHom gR.toRingHom fun a => by
        change eBA1.symm (algebraMap L B_A1 (σ⁻¹ a)) = gR (eBA1.symm (algebraMap L B_A1 a))
        apply eBA1.injective; apply Subtype.ext; rw [eBA1.apply_symm_apply, coverGen_galR_apply_val, eBA1.apply_symm_apply]
        exact (galQuadExt_algebraMap_L (L := L) c f σ⁻¹ a).symm
  have hsnd := coverGen_jℋ_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  rw [Category.assoc, pullback.map_snd, ← Category.assoc, hsnd,
    Category.assoc (Spec.map (CommRingCat.ofHom gR.toRingHom)), hsnd]
  exact hSpec

private lemma coverGen_jℋ_gal_hLHS (σ : L ≃ₐ[K] L) :
    let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
    let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
    let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let pbAut := pullback.map strℋ _ strℋ _
      (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom
      (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) (Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom))
      (clusterCoverAut_str (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).symm
      (galRingEquiv_spec_comm L σ⁻¹)
    ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫
      coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫ pbAut =
      (DH.baseChangeLoc hlocL).ι (Sum.inr (Sum.inl (rootProper f hR2))) ≫ (DH.pullbackLocIso hlocL).inv ≫ pbAut := by
  intro _ hlocL DH strℋ pbAut
  let eBA1 := hyperellipticEquivQuadSubalgebra (L := L) c f
  rw [coverGen_jℋ_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2]
  exact comp_cancel_mid ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2))
    (Spec.map (CommRingCat.ofHom eBA1.toRingHom)) (Spec.map (CommRingCat.ofHom eBA1.symm.toRingHom))
    (coverGen_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (DH.pullbackLocIso hlocL).inv pbAut ((DH.baseChangeLoc hlocL).ι (Sum.inr (Sum.inl (rootProper f hR2))))
    (specMap_ringEquiv_comp_symm eBA1) (coverGen_𝒲H_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)

private lemma spec_map_conj_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (g : S ≃+* S) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (e.trans (g.trans e.symm)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) :=
  spec_map_comp3_eq_one e.symm.toRingHom (e.trans (g.trans e.symm)).toRingHom e.toRingHom g.toRingHom fun x => by
    change e (e.symm (g (e (e.symm x)))) = g x
    rw [e.apply_symm_apply, e.apply_symm_apply]

private lemma coverGen_hW_comm_𝒲H (σ : L ≃ₐ[K] L) :
    let eBA1 := hyperellipticEquivQuadSubalgebra (L := L) c f
    let 𝒲_H := coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    𝒲_H.f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom eBA1.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (coverGen_galR (L := L) c f σ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom eBA1.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (coverGen_gal_R0 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)) ≫
        𝒲_H.f (rootProper f hR2) := by
  intro eBA1 𝒲_H
  have hgal_R0 : Spec.map (CommRingCat.ofHom eBA1.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (coverGen_galR (L := L) c f σ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom eBA1.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (coverGen_galBA1 (L := L) c f σ).toRingHom) :=
    spec_map_conj_ringEquiv eBA1 (coverGen_galBA1 (L := L) c f σ)
  rw [hgal_R0, coverGen_𝒲H_f_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2]
  exact coverGen_hW_comm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ

private lemma coverGen_jℋ_gal_hRHS (σ : L ≃ₐ[K] L) :
    let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
    let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ
    let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (coverGen_galR (L := L) c f σ).toRingHom) ≫
      coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 =
      Spec.map (CommRingCat.ofHom (coverGen_gal_R0 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)) ≫
        (DH.baseChangeLoc hlocL).ι (Sum.inr (Sum.inl (rootProper f hR2))) ≫ (DH.pullbackLocIso hlocL).inv := by
  intro _ hlocL DH
  let eBA1 := hyperellipticEquivQuadSubalgebra (L := L) c f
  rw [coverGen_jℋ_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2]
  exact comp_gal_rhs ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2))
    (Spec.map (CommRingCat.ofHom eBA1.toRingHom)) (Spec.map (CommRingCat.ofHom (coverGen_galR (L := L) c f σ).toRingHom))
    (Spec.map (CommRingCat.ofHom eBA1.symm.toRingHom))
    (coverGen_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (DH.pullbackLocIso hlocL).inv
    (Spec.map (CommRingCat.ofHom (coverGen_gal_R0 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)))
    ((DH.baseChangeLoc hlocL).ι (Sum.inr (Sum.inl (rootProper f hR2))))
    (coverGen_hW_comm_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)
    (coverGen_𝒲H_jBA1 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)

private lemma coverGen_jℋ_gal_ι0 (σ : L ≃ₐ[K] L) :
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫
      (coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
        pullback.map strℋ _ strℋ _
          (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom
          (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) (Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom))
          (clusterCoverAut_str (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).symm
          (galRingEquiv_spec_comm L σ⁻¹)) =
      ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
        Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) ≫
        (Spec.map (CommRingCat.ofHom (coverGen_galR (L := L) c f σ).toRingHom) ≫
          coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) :=
  (coverGen_jℋ_gal_hLHS (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).trans <|
    (coverGen_hcomm_gal (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).trans
      (coverGen_jℋ_gal_hRHS (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).symm

private lemma coverGen_jℋ_gal (σ : L ≃ₐ[K] L) :
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
      pullback.map strℋ _ strℋ _
        (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom
        (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) (Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom))
        (clusterCoverAut_str (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).symm
        (galRingEquiv_spec_comm L σ⁻¹) =
      Spec.map (CommRingCat.ofHom (coverGen_galR (L := L) c f σ).toRingHom) ≫
        coverGen_jℋ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 := by
  intro strℋ
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  have _ : IsDomain (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))) :=
    (hyperellipticToQuadExtRatFunc_injective _ _).isDomain _
  have _ : IsReduced (Spec (.of (HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L))))) :=
    spec_isReduced_of_isDomain
  have _ : IsProper strℋ := (clusterCover_properties (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).2.1
  have _ : IsSeparated (pullback.snd strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))) := inferInstance
  have _ : IsDominant ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom)) :=
    coverGen_ι0_isDominant (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  exact ext_of_isDominant_of_isSeparated
    (pullback.snd strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))))
    (coverGen_jℋ_gal_over (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)
    ((coverGen_𝒲H (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).f (rootProper f hR2) ≫
      Spec.map (CommRingCat.ofHom (hyperellipticEquivQuadSubalgebra (L := L) c f).toRingHom))
    (coverGen_jℋ_gal_ι0 (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)

end GenericFactorCover

/-! ## Section 2: Main Generic-Fibre Isomorphism and `clusterIntegralModel` -/

section GenericFibreAndIntegralModel

variable {p : ℕ} [Fact p.Prime]
  {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
  {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
  (c : K) (f : K[X])

/-- Generic-fibre isomorphism `ℋ ×_{Spec 𝒪_L} Spec L ≅ curveBaseChange H L` over `Spec L`,
equivariant for the Galois action `clusterCoverAut` ↔ `schemeBaseGalIso`. -/
lemma exists_clusterCoverGenericIso (hp : 2 < p) (hchart : IsHyperellipticChartA1 π_H c f)
    (hf_splits : (f.map (algebraMap K L)).Splits) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s)) :
    have hR2 : 2 ≤ (polyRootSetIn L f).card := by rw [polyRootSetIn_card L hchart.1.2.2.1 hf_splits]; exact hchart.2.2
    let _ℋ := clusterCover (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2
    let strℋ := clusterCoverStr (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2
    ∃ e : pullback strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) ≅ curveBaseChange H L,
      (e.hom ≫ pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
        pullback.snd strℋ (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))) ∧
      (∀ σ : L ≃ₐ[K] L,
        pullback.map strℋ _ strℋ _
            (clusterCoverAut (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2 σ).hom
            (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) (Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom))
            (clusterCoverAut_str (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2 σ).symm
            (galRingEquiv_spec_comm L σ⁻¹) ≫ e.hom =
          e.hom ≫ (schemeBaseGalIso H L σ⁻¹).hom) := by
  intro hR2 ℋ strℋ
  have hc : c ≠ 0 := hchart.1.1; have hf_mon : f.Monic := hchart.1.2.1
  have hf_sep : f.Separable := hchart.1.2.2.1; have hf_even : Even f.natDegree := hchart.2.1; have hf_deg : 1 ≤ f.natDegree := hchart.1.2.2.2.1
  let _ : Field (CoverAmbientField L c f) := coverGen_field c f hc hf_mon hf_sep hf_splits hR2
  let hlocL := isLocalization_away_uniformizer (R := normRingOfIntegers L) (F := L) ϖ hϖ; have _ : IsLocalization.Away ϖ L := hlocL
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2; let DHL := DH.baseChangeLoc hlocL
  let gOL := Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)); let gKL := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let ℋL := pullback strℋ gOL; let Y := curveBaseChange (projectiveLine K) L
  let R_A1 := HyperellipticAffineRing (algebraMap K L c) (f.map (algebraMap K L)); let X_A1 := Spec (.of R_A1)
  have _ : IsDomain R_A1 := (hyperellipticToQuadExtRatFunc_injective _ _).isDomain _; have _ : Nonempty X_A1 := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  let f₀ : X_A1 ⟶ Y := coverGen_f0 (L := L) c f; have _ : QuasiCompact f₀ := inferInstance; have _ : QuasiSeparated f₀ := inferInstance
  let π_H_L : curveBaseChange H L ⟶ Y := coverGen_πHL (L := L) π_H
  have _ : IsFinite π_H_L := coverGen_πHL_isFinite (L := L) π_H; have _ : IsIntegralHom π_H_L := inferInstance
  have _ : IsIntegral (curveBaseChange H L) := IsIntegral.of_isIso (pullbackSymmetry H.str gKL).inv
  have hnorm_HL : ∀ z : curveBaseChange H L, IsIntegrallyClosed ((curveBaseChange H L).presheaf.stalk z) := by
    let eH : curveBaseChange H L ≅ (H.baseChange L).toScheme := pullbackSymmetry _ _; intro z
    have _ : IsIntegrallyClosed ((H.baseChange L).toScheme.presheaf.stalk (eH.hom.base z)) :=
      isIntegrallyClosed_stalk_of_smoothCurve (H.baseChange L) (eH.hom.base z)
    exact IsIntegrallyClosed.of_equiv (asIso (eH.hom.stalkMap z)).commRingCatIsoToRingEquiv
  obtain ⟨⟨e_K, he_K⟩⟩ := hchart.1.2.2.2.2
  let j_H : X_A1 ⟶ curveBaseChange H L := coverGen_jH (L := L) π_H c f e_K he_K
  have _ : IsOpenImmersion j_H := coverGen_jH_isOpenImmersion (L := L) π_H c f e_K he_K
  have hf₀_H : f₀ = j_H ≫ π_H_L := coverGen_f0_eq_jH_comp_πHL (L := L) π_H c f e_K he_K
  have _ : IsIso (f₀.normalizationDesc j_H π_H_L hf₀_H) := isIso_normalizationDesc_of_normal_integral f₀ j_H π_H_L hnorm_HL hf₀_H
  let π_M := clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let π_ℋ_L : ℋL ⟶ Y := pullback.map strℋ gOL (clusterModelStr ϖ hϖ f hR2) gOL π_M (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, clusterCoverToModel_str]) (by simp) ≫ (clusterModelGenericIso ϖ hϖ f hR2).hom
  have _ : IsFinite π_ℋ_L :=
    have _ : IsFinite π_M := clusterCoverToModel_isFinite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    have _ : IsFinite (pullback.map strℋ gOL (clusterModelStr ϖ hϖ f hR2) gOL π_M (𝟙 _) (𝟙 _) (by rw [Category.comp_id, clusterCoverToModel_str]) (by simp)) :=
      MorphismProperty.of_isPullback (isPullback_pullbackMap_id π_M (clusterModelStr ϖ hϖ f hR2) strℋ gOL (by rw [Category.comp_id, clusterCoverToModel_str]) (by simp)) inferInstance
    inferInstance
  have _ : IsIntegralHom π_ℋ_L := inferInstance; have _ : IsOpenImmersion gOL := IsOpenImmersion.of_isLocalization ϖ
  have _ : IsOpenImmersion (pullback.fst strℋ gOL) := MorphismProperty.pullback_fst _ _ inferInstance
  have hℋ_props := clusterCover_properties (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  have _ : IsIntegral ℋ := hℋ_props.2.2.1
  have _ : IsIntegral ℋL :=
    have _ : IsReduced ℋL := isReduced_of_isOpenImmersion (pullback.fst strℋ gOL)
    have _ : Nonempty ℋL := ⟨(DH.pullbackLocIso hlocL).inv.base ((DHL.ι (Sum.inl ⟨()⟩)).base ⟨⊥, Ideal.isPrime_bot⟩)⟩
    have _ : IrreducibleSpace ℋL := irreducibleSpace_of_isOpenEmbedding (pullback.fst strℋ gOL).isOpenEmbedding
    isIntegral_of_irreducibleSpace_of_isReduced ℋL
  have hnorm_ℋL : ∀ z : ℋL, IsIntegrallyClosed (ℋL.presheaf.stalk z) := fun z =>
    have _ : IsIntegrallyClosed (ℋ.presheaf.stalk ((pullback.fst strℋ gOL).base z)) := hℋ_props.2.2.2 _
    have _ : IsIso ((pullback.fst strℋ gOL).stalkMap z) := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 z
    IsIntegrallyClosed.of_equiv (asIso ((pullback.fst strℋ gOL).stalkMap z)).commRingCatIsoToRingEquiv
  let j_ℋ := coverGen_jℋ (p := p) (L := L) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  have _ : IsOpenImmersion j_ℋ := coverGen_jℋ_isOpenImmersion (p := p) (L := L) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  have hf₀_ℋ : f₀ = j_ℋ ≫ π_ℋ_L := coverGen_jℋ_f0 (p := p) (L := L) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  have hjℋ_gal := coverGen_jℋ_gal (p := p) (L := L) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  have _ : IsIso (f₀.normalizationDesc j_ℋ π_ℋ_L hf₀_ℋ) := isIso_normalizationDesc_of_normal_integral f₀ j_ℋ π_ℋ_L hnorm_ℋL hf₀_ℋ
  let e : ℋL ≅ curveBaseChange H L := (asIso (f₀.normalizationDesc j_ℋ π_ℋ_L hf₀_ℋ)).symm ≪≫ asIso (f₀.normalizationDesc j_H π_H_L hf₀_H)
  have he_π : e.hom ≫ π_H_L = π_ℋ_L := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom]; rw [Category.assoc, Scheme.Hom.normalizationDesc_comp, Iso.inv_comp_eq]
    exact (Scheme.Hom.normalizationDesc_comp f₀ j_ℋ π_ℋ_L hf₀_ℋ).symm
  have he_j : j_ℋ ≫ e.hom = j_H := by
    rw [← f₀.toNormalization_normalizationDesc j_ℋ π_ℋ_L hf₀_ℋ, Category.assoc]
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
    rw [IsIso.hom_inv_id_assoc]; exact f₀.toNormalization_normalizationDesc j_H π_H_L hf₀_H
  have he_over : e.hom ≫ pullback.snd H.str gKL = pullback.snd strℋ gOL := by
    have h1 : π_H_L ≫ pullback.snd (projectiveLine K).str gKL = pullback.snd H.str gKL := by dsimp only [π_H_L, coverGen_πHL]; rw [pullback.map_snd, Category.comp_id]
    have h2 : π_ℋ_L ≫ pullback.snd (projectiveLine K).str gKL = pullback.snd strℋ gOL := by dsimp only [π_ℋ_L]; rw [Category.assoc, clusterModelGenericIso_over, pullback.map_snd, Category.comp_id]
    rw [← h1, ← Category.assoc, he_π, h2]
  refine ⟨e, he_over, fun σ => ?_⟩; have _ : IsDominant j_ℋ := isDominant_of_openImmersion_irreducible j_ℋ
  refine ext_of_isDominant_of_isSeparated (pullback.snd H.str gKL) ?_ j_ℋ ?_
  · have h2 : (schemeBaseGalIso H L σ⁻¹).hom ≫ pullback.snd H.str gKL = pullback.snd H.str gKL ≫ Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) := by
      dsimp only [schemeBaseGalIso]; exact pullback.map_snd _ _ _ _ _ _ _ _ _
    rw [Category.assoc, Category.assoc, he_over, h2, ← Category.assoc e.hom, he_over, pullback.map_snd]
  · rw [← Category.assoc, hjℋ_gal σ, Category.assoc, he_j, ← coverGen_jH_galois (L := L) π_H c f e_K he_K σ, ← Category.assoc, he_j]

/-- Complete `IntegralModelData p L H` packaged from the normal cluster-tree cover `ℋ`. -/
def clusterIntegralModel (hp : 2 < p) (hchart : IsHyperellipticChartA1 π_H c f)
    (hf_splits : (f.map (algebraMap K L)).Splits) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s)) : IntegralModelData p L H :=
  have hR2 : 2 ≤ (polyRootSetIn L f).card := by rw [polyRootSetIn_card L hchart.1.2.2.1 hf_splits]; exact hchart.2.2
  have hprops := clusterCover_properties (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2
  have hgen := exists_clusterCoverGenericIso (p := p) ϖ hϖ π_H c f hp hchart hf_splits S heven_d
  { ℋ := clusterCover (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2
    str := clusterCoverStr (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2
    flat := hprops.1, proper := hprops.2.1, integral := hprops.2.2.1, normal := hprops.2.2.2
    genericIso := hgen.choose, genericIso_over := hgen.choose_spec.1
    autℋ := fun σ => clusterCoverAut (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2 σ.1
    autℋ_one := clusterCoverAut_one (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2
    autℋ_mul := fun σ τ => clusterCoverAut_mul (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2 σ.1 τ.1
    autℋ_over := fun σ => clusterCoverAut_str (p := p) ϖ hϖ c f hp hchart.1.1 S heven_d hchart.1.2.1 hchart.1.2.2.1 hchart.2.1 hf_splits hR2 σ.1
    autℋ_generic := fun σ => hgen.choose_spec.2 σ.1 }

end GenericFibreAndIntegralModel

end SimplyBranched.Conductors.DDMM
