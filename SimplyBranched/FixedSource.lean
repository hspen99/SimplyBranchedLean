/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.Deformation.SimplyBranchedOpen
public import SimplyBranched.FixedSource.CurveFoundations
public import SimplyBranched.FixedSource.GrassmannianDuality
public import SimplyBranched.FixedSource.IncidenceVariety
public import SimplyBranched.FixedSource.LefschetzDerivations
public import SimplyBranched.FixedSource.LefschetzPencil
public import SimplyBranched.FixedSource.LefschetzSection
public import SimplyBranched.PadicTopology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sets.Closeds
public import StacksFrontier.AlgebraicGeometry.Ample.NonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Charts
public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
public import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.ChartMatrix
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.DedekindBase
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseFiber
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseMorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.FibrewiseCriterion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteIffQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.StalkDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.Normal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.OpenLocus
public import StacksFrontier.AlgebraicGeometry.ProjectiveCurve.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.CrossMultiplication
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Grassmannian
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import StacksFrontier.AlgebraicGeometry.Recovery27.GrassmannianScheme
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Pullback
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.AlgebraicGeometry.Variety.MiracleFlatEtale
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedIrreducible
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import StacksFrontier.NumberTheory.Drinfeld.CurveFunctionField
public import StacksFrontier.RingTheory.Kaehler.Separable
public import StacksFrontier.RingTheory.TranscendenceDegree.FractionRing
public import StacksFrontier.Topology.Dimension.DimensionLEOne
public import StacksFrontier.Topology.Dimension.LocalKrullDim

/-!
# Simply Branched Covers with Fixed Source (Spencer §3)

This file formalizes Section 3 of Harry Spencer's *Simply Branched Covers of Curves and Wild
Conductor Exponents* (`arXiv:2607.24454v1`), proving:

* Construction of the base-point-free locus `G° ⊆ Gr(2, W) ≅ Gr(r - 2, ℙ^r_k)`, the incidence
  variety `I ⟶ G°`, and the universal finite locally free projection `p : C ×_k G° ⟶ I`.
* Openness of the simply branched locus `Ω_C ⊆ Gr(r - 2, ℙ^r_k)` from Lemma 2.11
  (`isOpen_simplyBranched`), together with non-emptiness over `k̄` (`lemma_3_1_of_open`, via
  generic transcendental Lefschetz pencil existence in characteristic `0`).
* Grassmannian duality `Gr(2, W) ≅ Gr(r - 2, ℙ(W∨))` and analytic density over any characteristic-0
  nontrivially normed field (`proposition_3_2`, `proposition_1_2`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections
open scoped TensorProduct

universe u

namespace SimplyBranched

section PadicDensity

open Grassmannian

/-- Grassmannian duality over `Spec K` for curve embeddings of rank `r ≥ 1`:
`Gr(2, r + 1)_K ≅ Gr(r - 1, r + 1)_K` (`V ↦ Λ_V = ℙ(Ann(V))`). -/
def dualGrassmannianIso (K : Type u) [Field K] {r : ℕ} (hr : 1 ≤ r) :
    Grassmannian.schemeOver 2 (r + 1) (Spec (.of K)) ≅
      Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of K)) :=
  (grassmannianDualIsoOver 2 (r + 1) (by omega : 2 ≤ r + 1) (Spec (.of K))).trans
    (eqToIso (congrArg (fun a => Grassmannian.schemeOver a (r + 1) (Spec (.of K)))
      (by omega : (r + 1) - 2 = r - 1)))

@[reassoc (attr := simp)]
theorem dualGrassmannianIso_hom_over (K : Type u) [Field K] {r : ℕ} (hr : 1 ≤ r) :
    (dualGrassmannianIso K hr).hom ≫
        (Grassmannian.schemeOver.over (r - 1) (r + 1) (Spec (.of K))).hom =
      (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom := by
  have aux : ∀ {m : ℕ} (hm : m = r - 1)
      (f : Grassmannian.schemeOver 2 (r + 1) (Spec (.of K)) ⟶
        Grassmannian.schemeOver m (r + 1) (Spec (.of K))),
      f ≫ (Grassmannian.schemeOver.over m (r + 1) (Spec (.of K))).hom =
        (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom →
      (f ≫ (eqToIso (congrArg (fun a => Grassmannian.schemeOver a (r + 1) (Spec (.of K))) hm)).hom) ≫
        (Grassmannian.schemeOver.over (r - 1) (r + 1) (Spec (.of K))).hom =
        (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom := by
    intro m hm f hf
    subst hm
    simpa using hf
  exact aux (by omega : (r + 1) - 2 = r - 1)
    (grassmannianDualIsoOver 2 (r + 1) (by omega : 2 ≤ r + 1) (Spec (.of K))).hom
    (grassmannianDualIsoOver_hom_over 2 (r + 1) (by omega : 2 ≤ r + 1) (Spec (.of K)))

@[reassoc (attr := simp)]
theorem dualGrassmannianIso_inv_over (K : Type u) [Field K] {r : ℕ} (hr : 1 ≤ r) :
    (dualGrassmannianIso K hr).inv ≫
        (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom =
      (Grassmannian.schemeOver.over (r - 1) (r + 1) (Spec (.of K))).hom := by
  rw [Iso.inv_comp_eq, dualGrassmannianIso_hom_over]

/-- The dual simply branched locus `Ω' ⊆ Gr(2, r + 1)_k` corresponding to `Ω_C ⊆ Gr(r - 1, r + 1)_k`
under Grassmannian duality `V ↦ Λ_V = ℙ(Ann(V))`. -/
def simplyBranchedDualLocus {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    Set (Grassmannian.schemeOver 2 (r + 1) (Spec (.of k))) :=
  (dualGrassmannianIso k emb.one_le_rank).hom.base ⁻¹'
    ((basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb)

/-- Zariski openness of `Ω' ⊆ Gr(2, r + 1)_k` given Lemma 2.11. -/
theorem isOpen_simplyBranchedDualLocus {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (hOpen : IsOpenSimplyBranchedHypothesis k) :
    IsOpen (simplyBranchedDualLocus emb) :=
  (isOpen_simplyBranchedLocus_grassmannian emb hOpen).preimage
    (dualGrassmannianIso k emb.one_le_rank).hom.continuous

/-- Non-emptiness of `Ω' ⊆ Gr(2, r + 1)_k`. -/
theorem nonempty_simplyBranchedDualLocus {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    (simplyBranchedDualLocus emb).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_simplyBranchedLocus emb
  refine ⟨(dualGrassmannianIso k emb.one_le_rank).inv.base ((basePointFreeOpen emb).ι.base x), ?_⟩
  change (dualGrassmannianIso k emb.one_le_rank).hom.base
      ((dualGrassmannianIso k emb.one_le_rank).inv.base ((basePointFreeOpen emb).ι.base x)) ∈
    (basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb
  have hid : ((dualGrassmannianIso k emb.one_le_rank).inv ≫
      (dualGrassmannianIso k emb.one_le_rank).hom).base ((basePointFreeOpen emb).ι.base x) =
      (basePointFreeOpen emb).ι.base x := by
    rw [Iso.inv_hom_id]
    rfl
  change ((dualGrassmannianIso k emb.one_le_rank).inv ≫
      (dualGrassmannianIso k emb.one_le_rank).hom).base ((basePointFreeOpen emb).ι.base x) ∈ _
  rw [hid]
  exact ⟨x, hx, rfl⟩

/-- Any `K`-point `V` of `Gr(2, r + 1)_k` lying in `simplyBranchedDualLocus emb` lifts along
`dualGrassmannianIso` and `(basePointFreeOpen emb).ι` to a base-point-free point `q` whose
associated cover `curveCoverOfPoint emb q hq` is simply branched. -/
theorem curveCoverOfDualPoint {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    {r : ℕ} (emb : NonDegenerateCurveEmbedding k r)
    (V : Spec (.of K) ⟶ Grassmannian.schemeOver 2 (r + 1) (Spec (.of k)))
    (hV : V ≫ (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of k))).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (hV_mem : V default ∈ simplyBranchedDualLocus emb) :
    ∃ (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
      (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K))),
      q ≫ (basePointFreeOpen emb).ι = V ≫ (dualGrassmannianIso k emb.one_le_rank).hom ∧
        (curveCoverOfPoint emb q hq).IsSimplyBranched := by
  have hmem_gr : (V ≫ (dualGrassmannianIso k emb.one_le_rank).hom).base default ∈
      (basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb := hV_mem
  have hrange : Set.range (V ≫ (dualGrassmannianIso k emb.one_le_rank).hom).base ⊆
      Set.range (basePointFreeOpen emb).ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default]
    exact Set.image_subset_range _ _ hmem_gr
  let q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme :=
    IsOpenImmersion.lift (basePointFreeOpen emb).ι
      (V ≫ (dualGrassmannianIso k emb.one_le_rank).hom) hrange
  have hq_lift : q ≫ (basePointFreeOpen emb).ι =
      V ≫ (dualGrassmannianIso k emb.one_le_rank).hom :=
    IsOpenImmersion.lift_fac _ _ _
  have hq_over : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    dsimp [basePointFreeOver]
    rw [← Category.assoc, hq_lift, Category.assoc, dualGrassmannianIso_hom_over, hV]
  have hq_in : q default ∈ simplyBranchedLocus emb := by
    have heq_gr : (basePointFreeOpen emb).ι.base (q default) =
        (V ≫ (dualGrassmannianIso k emb.one_le_rank).hom).base default :=
      congrArg (fun f : Spec (.of K) ⟶
          Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k)) => f.base default) hq_lift
    rw [← heq_gr] at hmem_gr
    obtain ⟨w, hw_mem, hw_eq⟩ := hmem_gr
    exact ((basePointFreeOpen emb).ι.isOpenEmbedding.injective hw_eq) ▸ hw_mem
  exact ⟨q, hq_over, hq_lift, (mem_simplyBranchedLocus_iff_point emb q hq_over).mp hq_in⟩

private lemma specMap_algebraMap_self (K : Type u) [Field K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
  rw [show CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) from
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)]
  exact Spec.map_id (CommRingCat.of K)

set_option backward.isDefEq.respectTransparency false in
/-- Canonical isomorphism `(C.baseChange K).toScheme ≅ C.toScheme` for a `SmoothCurve K`. -/
def smoothCurveBaseChangeSelfIso (K : Type u) [Field K] (C : SmoothCurve K) :
    (C.baseChange K).toScheme ≅ C.toScheme where
  hom := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K K))) C.str
  inv := pullback.lift C.str (𝟙 C.toScheme) (by
    rw [specMap_algebraMap_self K, Category.id_comp, Category.comp_id])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← pullback.condition]
      calc
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K K))) C.str ≫
            Spec.map (CommRingCat.ofHom (algebraMap K K))
            = pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K K))) C.str ≫
                𝟙 (Spec (.of K)) := congrArg _ (specMap_algebraMap_self K)
        _ = 𝟙 (C.baseChange K).toScheme ≫
              pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K K))) C.str := by
              rw [Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem smoothCurveBaseChangeSelfIso_hom_over (K : Type u) [Field K] (C : SmoothCurve K) :
    (smoothCurveBaseChangeSelfIso K C).hom ≫ C.str = (C.baseChange K).str := by
  dsimp [smoothCurveBaseChangeSelfIso]
  change pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K K))) C.str ≫ C.str =
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K K))) C.str
  rw [← pullback.condition]
  exact (congrArg (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K K))) C.str ≫ ·)
    (specMap_algebraMap_self K)).trans (Category.comp_id _)

/-- Transfer a `CurveCover K C₁ D` along a source curve isomorphism `C₁ ≅ C₂` over `Spec K`. -/
def curveCoverOfIsoSource {K : Type u} [Field K] {C₁ C₂ D : SmoothCurve K}
    (eC : C₁.toScheme ≅ C₂.toScheme) (hC : eC.hom ≫ C₂.str = C₁.str)
    (π : CurveCover K C₁ D) : CurveCover K C₂ D where
  toHom := eC.inv ≫ π.toHom
  «over» := by rw [Category.assoc, π.«over», Iso.inv_comp_eq, hC]
  finite := inferInstance
  flat := inferInstance
  lfp := inferInstance
  deg := π.deg
  deg_pos := π.deg_pos
  finrank_eq := fun y => by
    rw [Scheme.Hom.finrank_comp_left_of_isIso eC.inv π.toHom, π.finrank_eq y]

set_option backward.isDefEq.respectTransparency false in
/-- **`p`-adic density of simply branched pencils in `Gr(2, W)(K)`**: over any
`NontriviallyNormedField K` of characteristic `0`, the dual simply branched locus is `p`-adically
dense in the `K`-points of `Gr(2, r + 1)_K`. -/
theorem dense_simplyBranchedDualLocus_of_open
    {K : Type u} [NontriviallyNormedField K] [CharZero K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding K r)
    (hOpen : IsOpenSimplyBranchedHypothesis K) :
    let str₂ := (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom
    @Dense (SimplyBranched.Padic.KPointOver str₂) (SimplyBranched.Padic.padicTopology str₂)
      { V : SimplyBranched.Padic.KPointOver str₂ |
        V.1 (SimplyBranched.Padic.specFieldPoint K) ∈ simplyBranchedDualLocus emb } := by
  classical
  let G₂ := Grassmannian.schemeOver 2 (r + 1) (Spec (.of K))
  let str₂ : G₂ ⟶ Spec (.of K) := (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom
  let _ := SimplyBranched.Padic.padicTopology str₂
  rw [@dense_iff_inter_open (SimplyBranched.Padic.KPointOver str₂) (SimplyBranched.Padic.padicTopology str₂)]
  intro W hW_open ⟨V₀, hV0⟩
  obtain ⟨ι₀, y_c, hy_c⟩ := (grassmannianChartOverCover 2 (r + 1) (Spec (.of K))).exists_eq
    (V₀.1 (SimplyBranched.Padic.specFieldPoint K))
  let ι : Fin ((r + 1) - 2) ↪ Fin (r + 1) := ι₀
  let chart : 𝔸(ChartIndex.{u} ι; Spec (.of K)) ⟶ G₂ :=
    grassmannianChartOver 2 (r + 1) (Spec (.of K)) ι
  have hchart_over : chart ≫ str₂ = (𝔸(ChartIndex.{u} ι; Spec (.of K)) ↘ Spec (.of K)) :=
    grassmannianChartOver_over 2 (r + 1) (Spec (.of K)) ι
  let _ : Fintype (ChartIndex.{u} ι) := Fintype.ofFinite _
  let n_dim := Fintype.card (ChartIndex.{u} ι)
  let e_idx : ChartIndex.{u} ι ≃ ULift.{u} (Fin n_dim) :=
    (Fintype.equivFin (ChartIndex.{u} ι)).trans Equiv.ulift.symm
  let 𝔸_fin := 𝔸(ULift.{u} (Fin n_dim); Spec (.of K))
  let str_fin : 𝔸_fin ⟶ Spec (.of K) := (𝔸_fin ↘ Spec (.of K))
  let e_aff : 𝔸(ChartIndex.{u} ι; Spec (.of K)) ≅ 𝔸_fin :=
    { hom := AffineSpace.reindex e_idx.symm (Spec (.of K))
      inv := AffineSpace.reindex e_idx (Spec (.of K))
      hom_inv_id := by
        have hcomp := (AffineSpace.reindex_comp (TypeCat.ofHom ⇑e_idx)
          (TypeCat.ofHom ⇑e_idx.symm) (Spec (.of K))).symm
        have hid : TypeCat.ofHom ⇑e_idx ≫ TypeCat.ofHom ⇑e_idx.symm =
            TypeCat.ofHom (id : ChartIndex.{u} ι → ChartIndex.{u} ι) :=
          congrArg TypeCat.ofHom (funext fun x => e_idx.symm_apply_apply x)
        rw [hid] at hcomp
        exact hcomp.trans (AffineSpace.reindex_id (Spec (.of K)))
      inv_hom_id := by
        have hcomp := (AffineSpace.reindex_comp (TypeCat.ofHom ⇑e_idx.symm)
          (TypeCat.ofHom ⇑e_idx) (Spec (.of K))).symm
        have hid : TypeCat.ofHom ⇑e_idx.symm ≫ TypeCat.ofHom ⇑e_idx =
            TypeCat.ofHom (id : ULift.{u} (Fin n_dim) → ULift.{u} (Fin n_dim)) :=
          congrArg TypeCat.ofHom (funext fun x => e_idx.apply_symm_apply x)
        rw [hid] at hcomp
        exact hcomp.trans (AffineSpace.reindex_id (Spec (.of K))) }
  have he_aff_inv_over : e_aff.inv ≫ (𝔸(ChartIndex.{u} ι; Spec (.of K)) ↘ Spec (.of K)) = str_fin :=
    AffineSpace.reindex_over e_idx (Spec (.of K))
  let j_chart : 𝔸_fin ⟶ G₂ := e_aff.inv ≫ chart
  have _ : IsOpenImmersion chart := isOpenImmersion_grassmannianChartOver 2 (r + 1) (Spec (.of K)) ι
  have _ : IsIso e_aff.inv := Iso.isIso_inv e_aff
  have _ : IsOpenImmersion j_chart := by
    dsimp [j_chart]
    infer_instance
  have hj_over : j_chart ≫ str₂ = str_fin := by
    dsimp [j_chart]
    rw [Category.assoc, hchart_over, he_aff_inv_over]
  let y_fin : 𝔸_fin := e_aff.hom.base (show 𝔸(ChartIndex.{u} ι; Spec (.of K)) from y_c)
  have hy_fin : j_chart.base y_fin = V₀.1 (SimplyBranched.Padic.specFieldPoint K) := by
    change (e_aff.hom ≫ e_aff.inv ≫ chart).base (show 𝔸(ChartIndex.{u} ι; Spec (.of K)) from y_c) = _
    rw [← Category.assoc, e_aff.hom_inv_id, Category.id_comp]
    exact hy_c
  have hrange_V0 : Set.range V₀.1.base ⊆ Set.range j_chart.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w (SimplyBranched.Padic.specFieldPoint K)]
    exact ⟨y_fin, hy_fin⟩
  let V₀_fin_hom : Spec (.of K) ⟶ 𝔸_fin := IsOpenImmersion.lift j_chart V₀.1 hrange_V0
  have hV0_fin_fac : V₀_fin_hom ≫ j_chart = V₀.1 := IsOpenImmersion.lift_fac _ _ _
  let V₀_fin : SimplyBranched.Padic.KPointOver str_fin :=
    ⟨V₀_fin_hom, by rw [← hj_over, ← Category.assoc, hV0_fin_fac, V₀.2]⟩
  have hV0_map : SimplyBranched.Padic.KPointOver.map j_chart hj_over V₀_fin = V₀ :=
    Subtype.ext hV0_fin_fac
  have hEmb := SimplyBranched.Padic.isOpenEmbedding_of_isOpenImmersion j_chart hj_over
  let _ := SimplyBranched.Padic.padicTopology str_fin
  let W_fin : Set (SimplyBranched.Padic.KPointOver str_fin) :=
    (SimplyBranched.Padic.KPointOver.map j_chart hj_over) ⁻¹' W
  have hW_fin_open : @IsOpen (SimplyBranched.Padic.KPointOver str_fin)
      (SimplyBranched.Padic.padicTopology str_fin) W_fin :=
    hW_open.preimage hEmb.continuous
  have hV0_fin : V₀_fin ∈ W_fin := by
    change SimplyBranched.Padic.KPointOver.map j_chart hj_over V₀_fin ∈ W
    rw [hV0_map]
    exact hV0
  let U_fin : 𝔸_fin.Opens :=
    ⟨j_chart.base ⁻¹' simplyBranchedDualLocus emb,
      (isOpen_simplyBranchedDualLocus emb hOpen).preimage j_chart.continuous⟩
  have hU_fin_ne : (U_fin : Set 𝔸_fin).Nonempty := by
    have _ : IsIntegral G₂ := isIntegral_grassmannianOver K 2 (r + 1)
    obtain ⟨z_dual, hz_dual⟩ := nonempty_simplyBranchedDualLocus emb
    obtain ⟨z, hz_range, hz_dual'⟩ := nonempty_preirreducible_inter
      j_chart.isOpenEmbedding.isOpen_range (isOpen_simplyBranchedDualLocus emb hOpen)
      ⟨V₀.1 (SimplyBranched.Padic.specFieldPoint K), y_fin, hy_fin⟩ ⟨z_dual, hz_dual⟩
    obtain ⟨w, hw⟩ := hz_range
    exact ⟨w, by change j_chart.base w ∈ simplyBranchedDualLocus emb; rw [hw]; exact hz_dual'⟩
  have hDense := SimplyBranched.Padic.dense_zariskiOpen_affineSpace n_dim U_fin hU_fin_ne
  obtain ⟨x, hx_W, hx_U⟩ := @Dense.inter_open_nonempty
    (SimplyBranched.Padic.KPointOver str_fin) (SimplyBranched.Padic.padicTopology str_fin)
    _ hDense W_fin hW_fin_open ⟨V₀_fin, hV0_fin⟩
  refine ⟨SimplyBranched.Padic.KPointOver.map j_chart hj_over x, hx_W, ?_⟩
  change j_chart.base (x.1 (SimplyBranched.Padic.specFieldPoint K)) ∈ simplyBranchedDualLocus emb
  exact hx_U

/-- Statement of **Proposition 3.2 / 1.2**: the dual simply branched locus `Ω' ⊆ Gr(2, W)` is
Zariski open, non-empty, and dense in the analytic topology on `Gr(2, W)(K)` (where `W` is the
`(r + 1)`-dimensional subspace spanned by `emb.sections`), so every analytic neighborhood of any
`K`-point `V₀ ∈ Gr(2, W)(K)` contains a `K`-point `V` whose pencil defines a simply branched cover
`emb.curve ⟶ ℙ¹_K`. -/
def SimplyBranchedDualLocusDense {K : Type u} [NontriviallyNormedField K] [CharZero K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding K r) : Prop :=
  let str₂ := (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom
  IsOpen (simplyBranchedDualLocus emb) ∧
    (simplyBranchedDualLocus emb).Nonempty ∧
    @Dense (SimplyBranched.Padic.KPointOver str₂) (SimplyBranched.Padic.padicTopology str₂)
      { V : SimplyBranched.Padic.KPointOver str₂ |
        V.1 (SimplyBranched.Padic.specFieldPoint K) ∈ simplyBranchedDualLocus emb } ∧
    ∀ (V₀ : SimplyBranched.Padic.KPointOver str₂)
      (W : Set (SimplyBranched.Padic.KPointOver str₂)),
      @IsOpen _ (SimplyBranched.Padic.padicTopology str₂) W → V₀ ∈ W →
      ∃ V ∈ W,
        ∃ (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
          (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap K K))),
          q ≫ (basePointFreeOpen emb).ι = V.1 ≫ (dualGrassmannianIso K emb.one_le_rank).hom ∧
            (curveCoverOfPoint emb q hq).IsSimplyBranched ∧
            ∃ π : CurveCover K emb.curve (projectiveLine K),
              π.toHom = (smoothCurveBaseChangeSelfIso K emb.curve).inv ≫
                (curveCoverOfPoint emb q hq).toHom ∧ π.IsSimplyBranched

/-- **Proposition 3.2** (parametrized by `IsOpenSimplyBranchedHypothesis K`):
for a non-degenerate curve embedding `emb : NonDegenerateCurveEmbedding K r` over any
characteristic-zero `NontriviallyNormedField K`, under Grassmannian duality
`Gr(2, W) ≅ Gr(r - 1, r + 1)_K` (for the `(r + 1)`-dimensional subspace `W` spanned by
`emb.sections`), the simply branched locus `Ω'` is Zariski open, non-empty, and dense in the
analytic topology on `Gr(2, W)(K)`. -/
theorem proposition_3_2_of_open
    {K : Type u} [NontriviallyNormedField K] [CharZero K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding K r)
    (hOpen : IsOpenSimplyBranchedHypothesis K) :
    SimplyBranchedDualLocusDense emb := by
  let str₂ := (Grassmannian.schemeOver.over 2 (r + 1) (Spec (.of K))).hom
  have hDense := dense_simplyBranchedDualLocus_of_open emb hOpen
  refine ⟨isOpen_simplyBranchedDualLocus emb hOpen, nonempty_simplyBranchedDualLocus emb,
    hDense, fun V₀ W hW_open hV₀ => ?_⟩
  obtain ⟨V, hVW, hV_mem⟩ := @Dense.inter_open_nonempty
    (SimplyBranched.Padic.KPointOver str₂) (SimplyBranched.Padic.padicTopology str₂)
    _ hDense W hW_open ⟨V₀, hV₀⟩
  have hV_over : V.1 ≫ str₂ = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [V.2, specMap_algebraMap_self K]
  have hV_mem' : V.1 default ∈ simplyBranchedDualLocus emb := hV_mem
  obtain ⟨q, hq, hq_fac, hsb⟩ := curveCoverOfDualPoint emb V.1 hV_over hV_mem'
  let e_self := smoothCurveBaseChangeSelfIso K emb.curve
  let π := curveCoverOfIsoSource e_self (smoothCurveBaseChangeSelfIso_hom_over K emb.curve)
    (curveCoverOfPoint emb q hq)
  have hπ_sb : π.IsSimplyBranched := by
    refine CurveCover.isSimplyBranched_of_isoCover (curveCoverOfPoint emb q hq) π
      e_self (Iso.refl (projectiveLine K).toScheme) ?_ hsb
    dsimp [π, curveCoverOfIsoSource]
    rw [Category.comp_id, ← Category.assoc, e_self.hom_inv_id, Category.id_comp]
  exact ⟨V, hVW, q, hq, hq_fac, hsb, π, rfl, hπ_sb⟩

/-- Unconditional realization of `IsOpenSimplyBranchedHypothesis k` via Lemma 2.11
(`SimplyBranched.isOpen_simplyBranched`). -/
theorem isOpen_simplyBranched_hypothesis (k : Type u) [Field k] [CharZero k] :
    IsOpenSimplyBranchedHypothesis k :=
  fun {S} sStr [IsLocallyNoetherian S] {_X} {_D} cov =>
    SimplyBranched.isOpen_simplyBranched sStr cov

/-- **Lemma 3.1** (Spencer, *Simply Branched Covers of Curves*, Lemma 3.1):
for a non-degenerate curve embedding `emb : NonDegenerateCurveEmbedding k r` over a
characteristic-zero field `k`, the simply branched locus `Ω_C` is Zariski open in
`Gr(r - 2, ℙ^r_k)`, non-empty, and admits a `k̄`-point. -/
theorem lemma_3_1 {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    IsOpen ((basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb) ∧
      ((basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb).Nonempty ∧
      ∃ (q : Spec (.of (AlgebraicClosure k)) ⟶ (basePointFreeOpen emb).toScheme)
        (hq : q ≫ basePointFreeOver emb =
          Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))),
        (curveCoverOfPoint emb q hq).IsSimplyBranched :=
  lemma_3_1_of_open emb (isOpen_simplyBranched_hypothesis k)

/-- **Proposition 3.2** (Spencer, *Simply Branched Covers of Curves*, Proposition 3.2):
for a non-degenerate curve embedding `emb : NonDegenerateCurveEmbedding K r` over any
characteristic-zero `NontriviallyNormedField K`, under Grassmannian duality
`Gr(2, W) ≅ Gr(r - 1, r + 1)_K` (where `W` is the `(r + 1)`-dimensional subspace spanned by
`emb.sections`), the simply branched locus `Ω'` is Zariski open, non-empty, and dense in the
analytic topology on `Gr(2, W)(K)`: every analytic neighborhood of any `K`-point `V₀` contains a
`K`-point `V` whose pencil defines a simply branched cover `emb.curve ⟶ ℙ¹_K`. -/
theorem proposition_3_2
    {K : Type u} [NontriviallyNormedField K] [CharZero K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding K r) :
    SimplyBranchedDualLocusDense emb :=
  proposition_3_2_of_open emb (isOpen_simplyBranched_hypothesis K)

/-- **Proposition 1.2** (Spencer, *Simply Branched Covers of Curves*, Proposition 1.2):
specialization of `proposition_3_2` to a finite extension `K / ℚ_[p]`. Every `p`-adic
neighborhood of any `K`-point `V₀ ∈ Gr(2, W)(K)` (where `W` is the `(r + 1)`-dimensional
subspace spanned by `emb.sections`, which equals `H⁰(C, L)` when the embedding is linearly normal)
contains a `K`-point `V` whose pencil defines a simply branched cover `emb.curve ⟶ ℙ¹_K`. -/
theorem proposition_1_2 {p : ℕ} [Fact (Nat.Prime p)]
    {K : Type u} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {r : ℕ} (emb : NonDegenerateCurveEmbedding K r) :
    let _ : CharZero K :=
      charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℚ_[p] K))
    SimplyBranchedDualLocusDense emb := by
  intro _
  exact proposition_3_2_of_open emb (isOpen_simplyBranched_hypothesis K)

end PadicDensity


end SimplyBranched
