/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sets.Closeds
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.Normal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
public import StacksFrontier.AlgebraicGeometry.ProjectiveCurve.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedIrreducible
public import StacksFrontier.Topology.Dimension.DimensionLEOne
public import StacksFrontier.Topology.Dimension.LocalKrullDim

/-! ## Curve foundations and invariance of simple branching -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open scoped TensorProduct

universe u

namespace SimplyBranched

section CurveFoundations

/-- The projective line `ℙ¹_k` packaged as a `SmoothCurve k`. -/
def projectiveLine (k : Type u) [Field k] : SmoothCurve k where
  toScheme := projectiveSpaceOver 1 (Spec (.of k))
  str := projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)
  smoothRelDim := projectiveSpaceOver.smoothOfRelativeDimension 1 (Spec (.of k))
  proper := isProper_projectiveSpaceOver 1 (Spec (.of k))
  geometricallyConnected := by
    rw [GeometricallyConnected.eq_geometrically,
      geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro K _ _
    have hiso : Limits.pullback (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k))
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≅
        projectiveSpaceOver 1 (Spec (.of K)) :=
      (pullbackSymmetry _ _).trans
        ((pullbackRightPullbackFstIso (terminal.from (Spec (.of k)))
            (terminal.from (projectiveSpaceAtUniverse.{u} 1))
            (Spec.map (CommRingCat.ofHom (algebraMap k K)))).trans
          (pullback.congrHom (terminal.comp_from _) rfl))
    rw [hiso.hom.homeomorph.connectedSpace_iff]
    have _ : IsIntegral (projectiveSpaceOver 1 (Spec (.of K))) :=
      isIntegral_projectiveSpace_one K
    infer_instance

/-- Every `SmoothCurve k` is an integral scheme. -/
instance smoothCurve_isIntegral {k : Type u} [Field k] (C : SmoothCurve k) :
    IsIntegral C.toScheme := by
  have _ : IrreducibleSpace C.toScheme :=
    irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace C.str
  have _ : IsNormal C.toScheme := isNormal_of_smooth_over_field C.str
  have _ : IsReduced C.toScheme := isReduced_of_isNormal C.toScheme
  exact isIntegral_of_irreducibleSpace_of_isReduced C.toScheme

set_option backward.isDefEq.respectTransparency false in
/-- Every `SmoothCurve k` is geometrically integral over `Spec k`. -/
instance smoothCurve_geometricallyIntegral {k : Type u} [Field k] (C : SmoothCurve k) :
    GeometricallyIntegral C.str := by
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_commRing]
  intro K _ _ Y fst snd hpb
  have _ : IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K))) C.str) :=
    smoothCurve_isIntegral (C.baseChange K)
  exact IsIntegral.of_isIso hpb.flip.isoPullback.inv

/-- The topological Krull dimension of a `SmoothCurve k` is `1`. -/
theorem smoothCurve_topologicalKrullDim_eq_one {k : Type u} [Field k] (C : SmoothCurve k) :
    topologicalKrullDim C.toScheme = 1 := by
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  have hpt : ∀ x : C.toScheme, TopologicalSpace.localKrullDim C.toScheme x = 1 := by
    intro x
    rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
    have hpre : C.str ⁻¹' {C.str x} = (Set.univ : Set C.toScheme) := by
      ext y
      exact ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    let e : C.str.fiber (C.str x) ≃ₜ C.toScheme :=
      (C.str.fiberHomeo (C.str x)).trans
        ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ C.toScheme))
    have he : e (C.str.asFiber x) = x := by
      change (C.str.fiberHomeo (C.str x) (C.str.asFiber x)).1 = x
      exact C.str.fiberι_asFiber x
    rw [← he, ← topologicalKrullDimAt_eq_of_homeomorph e (C.str.asFiber x)]
    exact fiberDimensionAt_eq_of_smoothOfRelativeDimension C.str 1 x
  simp [hpt]

/-- Every `SmoothCurve k` satisfies Stacks' `IsCurve k` predicate. -/
theorem smoothCurve_isCurve {k : Type u} [Field k] (C : SmoothCurve k) :
    IsCurve k C.str :=
  (isCurve_iff k C.str).2 ⟨{}, smoothCurve_topologicalKrullDim_eq_one C⟩

/-- Every proper closed subset of a `SmoothCurve k` is finite. -/
theorem finite_of_isClosed_ne_univ_smoothCurve {k : Type u} [Field k] (C : SmoothCurve k)
    {Z : Set C.toScheme} (hZc : IsClosed Z) (hZne : Z ≠ Set.univ) : Z.Finite := by
  have _ : IsLocallyNoetherian C.toScheme := LocallyOfFiniteType.isLocallyNoetherian C.str
  have _ : IsNoetherian C.toScheme := ⟨⟩
  have _ : IrreducibleSpace C.toScheme :=
    irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace C.str
  have hfin : (irreducibleComponents (↥Z)).Finite := NoetherianSpace.finite_irreducibleComponents
  have hdim := smoothCurve_topologicalKrullDim_eq_one C
  have hcomp_sub : ∀ K ∈ irreducibleComponents (↥Z), (Subtype.val '' K).Subsingleton := by
    intro K hK x hx y hy
    have hK_cl : IsClosed K := isClosed_of_mem_irreducibleComponents K hK
    have hW_cl : IsClosed (Subtype.val '' K : Set C.toScheme) :=
      (hZc.isClosedEmbedding_subtypeVal).isClosed_iff_image_isClosed.mp hK_cl
    have hW_irr : IsIrreducible (Subtype.val '' K : Set C.toScheme) :=
      hK.1.image Subtype.val continuous_subtype_val.continuousOn
    let W : IrreducibleCloseds C.toScheme := ⟨Subtype.val '' K, hW_irr, hW_cl⟩
    let topI : IrreducibleCloseds C.toScheme :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hW_lt : W < topI := by
      refine lt_of_le_of_ne (Set.subset_univ _) fun htop => hZne ?_
      apply Set.eq_univ_iff_forall.mpr
      intro z
      have hz : z ∈ W.carrier := by rw [htop]; trivial
      obtain ⟨z', _, rfl⟩ := hz
      exact z'.2
    have hcl_eq : ∀ z ∈ W.carrier,
        (⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩ :
          IrreducibleCloseds C.toScheme) = W := by
      intro z hz
      let Xz : IrreducibleCloseds C.toScheme :=
        ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
      have hle : Xz ≤ W := closure_minimal (Set.singleton_subset_iff.mpr hz) hW_cl
      by_contra hne
      have hlt : Xz < W := lt_of_le_of_ne hle hne
      let p : LTSeries (IrreducibleCloseds C.toScheme) :=
        ⟨2, ![Xz, W, topI], fun i => by
          fin_cases i
          · exact hlt
          · exact hW_lt⟩
      have h2le : (2 : WithBot ℕ∞) ≤ topologicalKrullDim C.toScheme :=
        le_iSup (fun s : LTSeries (IrreducibleCloseds C.toScheme) => (s.length : WithBot ℕ∞)) p
      rw [hdim] at h2le
      norm_num at h2le
    have hxcl : closure {x} = W.carrier := congrArg IrreducibleCloseds.carrier (hcl_eq x hx)
    have hycl : closure {y} = W.carrier := congrArg IrreducibleCloseds.carrier (hcl_eq y hy)
    exact (inseparable_iff_mem_closure.mpr
      ⟨by rw [hycl]; exact hx,
       by rw [hxcl]; exact hy⟩).eq
  have hZeq : Z = ⋃ K ∈ irreducibleComponents (↥Z), Subtype.val '' K := by
    ext z
    constructor
    · intro hz
      have hmem : (⟨z, hz⟩ : ↥Z) ∈ ⋃₀ irreducibleComponents (↥Z) := by
        rw [sUnion_irreducibleComponents]
        trivial
      obtain ⟨K, hK, hzK⟩ := hmem
      exact Set.mem_biUnion hK ⟨⟨z, hz⟩, hzK, rfl⟩
    · intro hz
      obtain ⟨K, _, z', _, rfl⟩ := Set.mem_iUnion₂.mp hz
      exact z'.2
  rw [hZeq]
  exact hfin.biUnion fun K hK => (hcomp_sub K hK).finite

namespace CurveCover

/-- An isomorphism between two geometric fibres over `Spec (.of Ω)` preserves ramification
indices, étaleness, and simple branching at that geometric point. -/
theorem fibre_properties_of_isoOver {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {C₁ D₁ : SmoothCurve k₁} {C₂ D₂ : SmoothCurve k₂}
    (π₁ : CurveCover k₁ C₁ D₁) (π₂ : CurveCover k₂ C₂ D₂)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (y₁ : Spec (.of Ω) ⟶ D₁.toScheme) (y₂ : Spec (.of Ω) ⟶ D₂.toScheme)
    (eF : geomFibre π₁.toHom ⟨Ω, y₁⟩ ≅ geomFibre π₂.toHom ⟨Ω, y₂⟩)
    (heF : eF.hom ≫ geomFibreProj π₂.toHom ⟨Ω, y₂⟩ = geomFibreProj π₁.toHom ⟨Ω, y₁⟩) :
    (∀ x : π₁.fibrePts ⟨Ω, y₁⟩,
      π₂.ramificationIdx ⟨Ω, y₂⟩ (eF.hom x) = π₁.ramificationIdx ⟨Ω, y₁⟩ x) ∧
    (π₁.isEtaleAtGeomPoint ⟨Ω, y₁⟩ ↔ π₂.isEtaleAtGeomPoint ⟨Ω, y₂⟩) ∧
    (π₁.isSimplyBranchedAt ⟨Ω, y₁⟩ ↔ π₂.isSimplyBranchedAt ⟨Ω, y₂⟩) := by
  let gp₁ : GeomPoint D₁.toScheme := ⟨Ω, y₁⟩
  let gp₂ : GeomPoint D₂.toScheme := ⟨Ω, y₂⟩
  have hram : ∀ x : π₁.fibrePts gp₁,
      π₂.ramificationIdx gp₂ (eF.hom x) = π₁.ramificationIdx gp₁ x := by
    intro x
    let _ := geomFibreStalkAlgebra π₁.toHom gp₁ x
    let _ := geomFibreStalkAlgebra π₂.toHom gp₂ (eF.hom x)
    let _ : IsIso (eF.hom.stalkMap x) := inferInstance
    let eStalkRing :
        ((geomFibre π₂.toHom gp₂).presheaf.stalk (eF.hom x)) ≃+*
        ((geomFibre π₁.toHom gp₁).presheaf.stalk x) :=
      (asIso (eF.hom.stalkMap x)).commRingCatIsoToRingEquiv
    have hcomm_alg : ∀ c : Ω,
        eStalkRing (algebraMap Ω ((geomFibre π₂.toHom gp₂).presheaf.stalk (eF.hom x)) c) =
          algebraMap Ω ((geomFibre π₁.toHom gp₁).presheaf.stalk x) c := by
      intro c
      change (eF.hom.stalkMap x) (((geomFibre π₂.toHom gp₂).presheaf.Γgerm (eF.hom x))
          ((geomFibreProj π₂.toHom gp₂).appTop ((Scheme.ΓSpecIso (.of Ω)).inv c))) =
        ((geomFibre π₁.toHom gp₁).presheaf.Γgerm x)
          ((geomFibreProj π₁.toHom gp₁).appTop ((Scheme.ΓSpecIso (.of Ω)).inv c))
      have h1 : (eF.hom.stalkMap x) (((geomFibre π₂.toHom gp₂).presheaf.Γgerm (eF.hom x))
            ((geomFibreProj π₂.toHom gp₂).appTop ((Scheme.ΓSpecIso (.of Ω)).inv c))) =
          ((geomFibre π₁.toHom gp₁).presheaf.Γgerm x)
            (eF.hom.appTop ((geomFibreProj π₂.toHom gp₂).appTop ((Scheme.ΓSpecIso (.of Ω)).inv c))) :=
        Scheme.Hom.germ_stalkMap_apply eF.hom ⊤ x trivial _
      rw [h1]
      have h2 : eF.hom.appTop ((geomFibreProj π₂.toHom gp₂).appTop ((Scheme.ΓSpecIso (.of Ω)).inv c)) =
          (geomFibreProj π₁.toHom gp₁).appTop ((Scheme.ΓSpecIso (.of Ω)).inv c) := by
        have hcomp : (eF.hom ≫ geomFibreProj π₂.toHom gp₂).appTop =
            (geomFibreProj π₂.toHom gp₂).appTop ≫ eF.hom.appTop :=
          Scheme.Hom.comp_appTop _ _
        have happ : ((eF.hom ≫ geomFibreProj π₂.toHom gp₂).appTop)
            ((Scheme.ΓSpecIso (.of Ω)).inv c) =
            ((geomFibreProj π₁.toHom gp₁).appTop) ((Scheme.ΓSpecIso (.of Ω)).inv c) := by
          rw [heF]
        rw [hcomp] at happ
        exact happ
      rw [h2]
    let eAlg : ((geomFibre π₂.toHom gp₂).presheaf.stalk (eF.hom x)) ≃ₐ[Ω]
        ((geomFibre π₁.toHom gp₁).presheaf.stalk x) :=
      AlgEquiv.ofRingEquiv (f := eStalkRing) hcomm_alg
    exact eAlg.toLinearEquiv.finrank_eq
  refine ⟨hram, ?_, ?_⟩
  · constructor
    · intro h x₂
      have hx := h (eF.inv x₂)
      have heq : eF.hom (eF.inv x₂) = x₂ := by
        change (eF.inv ≫ eF.hom) x₂ = x₂
        rw [eF.inv_hom_id]
        rfl
      rw [← heq, hram (eF.inv x₂)]
      exact hx
    · intro h x₁
      rw [← hram x₁]
      exact h (eF.hom x₁)
  · constructor
    · rintro ⟨⟨x₀, hx₀, hx₀_uniq⟩, hle⟩
      refine ⟨⟨eF.hom x₀, ?_, fun x₂ hx₂ => ?_⟩, fun x₂ => ?_⟩
      · dsimp only; rw [hram x₀]; exact hx₀
      · have hx1 : π₁.ramificationIdx gp₁ (eF.inv x₂) = 2 := by
          rw [← hram (eF.inv x₂)]
          have heq : eF.hom (eF.inv x₂) = x₂ := by
            change (eF.inv ≫ eF.hom) x₂ = x₂; rw [eF.inv_hom_id]; rfl
          simpa [heq] using hx₂
        have heq1 := hx₀_uniq (eF.inv x₂) hx1
        have := congrArg eF.hom heq1
        have heq2 : eF.hom (eF.inv x₂) = x₂ := by
          change (eF.inv ≫ eF.hom) x₂ = x₂; rw [eF.inv_hom_id]; rfl
        rw [heq2] at this
        exact this
      · have heq : eF.hom (eF.inv x₂) = x₂ := by
          change (eF.inv ≫ eF.hom) x₂ = x₂; rw [eF.inv_hom_id]; rfl
        rw [← heq, hram (eF.inv x₂)]
        exact hle (eF.inv x₂)
    · rintro ⟨⟨x₀, hx₀, hx₀_uniq⟩, hle⟩
      refine ⟨⟨eF.inv x₀, ?_, fun x₁ hx₁ => ?_⟩, fun x₁ => ?_⟩
      · dsimp only; rw [← hram (eF.inv x₀)]
        have heq : eF.hom (eF.inv x₀) = x₀ := by
          change (eF.inv ≫ eF.hom) x₀ = x₀; rw [eF.inv_hom_id]; rfl
        simpa [heq] using hx₀
      · have hx2 : π₂.ramificationIdx gp₂ (eF.hom x₁) = 2 := by
          rw [hram x₁]; exact hx₁
        have heq2 := hx₀_uniq (eF.hom x₁) hx2
        have := congrArg eF.inv heq2
        have heq1 : eF.inv (eF.hom x₁) = x₁ := by
          change (eF.hom ≫ eF.inv) x₁ = x₁; rw [eF.hom_inv_id]; rfl
        simpa [heq1] using this
      · rw [← hram x₁]; exact hle (eF.hom x₁)

set_option backward.isDefEq.respectTransparency false in
/-- `IsSimplyBranched` is invariant under isomorphisms of curve covers. -/
theorem isSimplyBranched_of_isoCover {k : Type u} [Field k]
    {C₁ D₁ C₂ D₂ : SmoothCurve k} (π₁ : CurveCover k C₁ D₁) (π₂ : CurveCover k C₂ D₂)
    (eC : C₁.toScheme ≅ C₂.toScheme) (eD : D₁.toScheme ≅ D₂.toScheme)
    (hcomm : π₁.toHom ≫ eD.hom = eC.hom ≫ π₂.toHom)
    (h₁ : π₁.IsSimplyBranched) : π₂.IsSimplyBranched := by
  have isoFor : ∀ {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y₂ : Spec (.of Ω) ⟶ D₂.toScheme),
      ∃ eF : geomFibre π₁.toHom ⟨Ω, y₂ ≫ eD.inv⟩ ≅ geomFibre π₂.toHom ⟨Ω, y₂⟩,
        eF.hom ≫ geomFibreProj π₂.toHom ⟨Ω, y₂⟩ = geomFibreProj π₁.toHom ⟨Ω, y₂ ≫ eD.inv⟩ := by
    intro Ω _ _ y₂
    dsimp only [geomFibre, geomFibreProj]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · refine pullback.lift (pullback.fst _ _ ≫ eC.hom) (pullback.snd _ _) ?_
      rw [Category.assoc, ← hcomm, ← Category.assoc, pullback.condition]
      simp only [Category.assoc, eD.inv_hom_id, Category.comp_id]
    · refine pullback.lift (pullback.fst _ _ ≫ eC.inv) (pullback.snd _ _) ?_
      have hcomm' : π₂.toHom ≫ eD.inv = eC.inv ≫ π₁.toHom := by
        rw [Iso.comp_inv_eq, Category.assoc, hcomm, Iso.inv_hom_id_assoc]
      rw [Category.assoc, ← hcomm', ← Category.assoc, pullback.condition, Category.assoc]
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, eC.hom_inv_id,
          Category.comp_id, Category.id_comp]
      · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, eC.inv_hom_id,
          Category.comp_id, Category.id_comp]
      · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
    · simp only [pullback.lift_snd]
  refine ⟨?_, ?_⟩
  · intro y₂ hy₂
    obtain ⟨eF, heF⟩ := isoFor y₂.toHom
    have hy₁ : IsGenericPoint ((y₂.toHom ≫ eD.inv) (default : Spec (.of y₂.field))) Set.univ := by
      have hgen := hy₂.image eD.inv.homeomorph.continuous
      rw [Set.image_univ, eD.inv.homeomorph.surjective.range_eq, closure_univ] at hgen
      simpa [Scheme.Hom.homeomorph_apply] using hgen
    exact ((fibre_properties_of_isoOver π₁ π₂ (y₂.toHom ≫ eD.inv) y₂.toHom eF heF).2.1).mp
      (h₁.generic_etale ⟨y₂.field, y₂.toHom ≫ eD.inv⟩ hy₁)
  · intro y₂
    obtain ⟨eF, heF⟩ := isoFor y₂.toHom
    have hprops := fibre_properties_of_isoOver π₁ π₂ (y₂.toHom ≫ eD.inv) y₂.toHom eF heF
    rcases h₁.fibre_dichotomy ⟨y₂.field, y₂.toHom ≫ eD.inv⟩ with het | hsb
    · left; exact hprops.2.1.mp het
    · right; exact hprops.2.2.mp hsb

set_option backward.isDefEq.respectTransparency false in
lemma artinianLocal_tensor_localRing {Ω Ω' L : Type u}
    [Field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω']
    [CommRing L] [Algebra Ω L] [FiniteDimensional Ω L]
    (m : Ideal L) [hm : m.IsMaximal] {n : ℕ} (hn : m ^ n = ⊥) :
    let q : L →ₐ[Ω] Ω :=
      ((AlgEquiv.ofBijective (Algebra.ofId Ω (L ⧸ m))
        (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := L ⧸ m))).symm.toAlgHom).comp
        (Ideal.Quotient.mkₐ Ω m)
    let φ : (Ω' ⊗[Ω] L) →ₐ[Ω'] Ω' :=
      Algebra.TensorProduct.lift (AlgHom.id Ω' Ω')
        ((Algebra.ofId Ω Ω').comp q) (fun _ _ => Commute.all _ _)
    (∀ x : Ω' ⊗[Ω] L, IsNilpotent (x - algebraMap Ω' (Ω' ⊗[Ω] L) (φ x))) ∧
    IsLocalRing (Ω' ⊗[Ω] L) ∧
    (∀ [IsLocalRing (Ω' ⊗[Ω] L)],
      RingHom.ker φ.toRingHom = IsLocalRing.maximalIdeal (Ω' ⊗[Ω] L)) ∧
    Module.finrank Ω' (Ω' ⊗[Ω] L) = Module.finrank Ω L := by
  have _ : FiniteDimensional Ω (L ⧸ m) := Module.Finite.quotient Ω m
  have _ : Algebra.IsIntegral Ω (L ⧸ m) := Algebra.IsIntegral.of_finite Ω (L ⧸ m)
  let e : Ω ≃ₐ[Ω] (L ⧸ m) :=
    AlgEquiv.ofBijective (Algebra.ofId Ω (L ⧸ m))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := L ⧸ m))
  let q : L →ₐ[Ω] Ω := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Ω m)
  let φ : (Ω' ⊗[Ω] L) →ₐ[Ω'] Ω' :=
    Algebra.TensorProduct.lift (AlgHom.id Ω' Ω')
      ((Algebra.ofId Ω Ω').comp q) (fun _ _ => Commute.all _ _)
  have hnil : ∀ x : Ω' ⊗[Ω] L, IsNilpotent (x - algebraMap Ω' (Ω' ⊗[Ω] L) (φ x)) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c l =>
      have hmem : l - algebraMap Ω L (q l) ∈ m := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have he : (Ideal.Quotient.mk m) ((algebraMap Ω L) (q l)) =
            e (e.symm (Ideal.Quotient.mk m l)) := rfl
        rw [he, e.apply_symm_apply, sub_self]
      have hpow0 : (l - algebraMap Ω L (q l)) ^ n = 0 := by
        rw [← Ideal.mem_bot, ← hn]
        exact Ideal.pow_mem_pow hmem n
      have hsub : c ⊗ₜ[Ω] l - algebraMap Ω' (Ω' ⊗[Ω] L) (φ (c ⊗ₜ[Ω] l)) =
          c ⊗ₜ[Ω] (l - algebraMap Ω L (q l)) := by
        have hφ : φ (c ⊗ₜ[Ω] l) = c * algebraMap Ω Ω' (q l) := by
          dsimp [φ]
        have halg : algebraMap Ω' (Ω' ⊗[Ω] L) (c * algebraMap Ω Ω' (q l)) =
            c ⊗ₜ[Ω] algebraMap Ω L (q l) := by
          change (c * algebraMap Ω Ω' (q l)) ⊗ₜ[Ω] (1 : L) = c ⊗ₜ[Ω] algebraMap Ω L (q l)
          rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
        rw [hφ, halg, ← TensorProduct.tmul_sub]
      rw [hsub]
      refine ⟨n, ?_⟩
      rw [Algebra.TensorProduct.tmul_pow, hpow0, TensorProduct.tmul_zero]
    | add x y hx hy =>
      have heq : (x + y) - algebraMap Ω' (Ω' ⊗[Ω] L) (φ (x + y)) =
          (x - algebraMap Ω' (Ω' ⊗[Ω] L) (φ x)) +
            (y - algebraMap Ω' (Ω' ⊗[Ω] L) (φ y)) := by
        rw [map_add, map_add]; ring
      rw [heq]
      exact (Commute.all _ _).isNilpotent_add hx hy
  have hunit_iff : ∀ x : Ω' ⊗[Ω] L, IsUnit x ↔ φ x ≠ 0 := by
    intro x
    constructor
    · intro hx h0
      have : IsNilpotent x := by simpa [h0] using hnil x
      have _ : Nontrivial (Ω' ⊗[Ω] L) :=
        ⟨⟨1, 0, fun h => by
          have := congrArg φ h
          simp at this⟩⟩
      exact this.not_isUnit hx
    · intro hne
      have hu : IsUnit (algebraMap Ω' (Ω' ⊗[Ω] L) (φ x)) :=
        (Ne.isUnit hne).map (algebraMap Ω' (Ω' ⊗[Ω] L))
      have heq : x = (x - algebraMap Ω' (Ω' ⊗[Ω] L) (φ x)) +
          algebraMap Ω' (Ω' ⊗[Ω] L) (φ x) := by ring
      rw [heq]
      exact (hnil x).isUnit_add_right_of_commute hu (Commute.all _ _)
  have _ : Nontrivial (Ω' ⊗[Ω] L) :=
    ⟨⟨1, 0, fun h => by have := congrArg φ h; simp at this⟩⟩
  have hloc : IsLocalRing (Ω' ⊗[Ω] L) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    by_cases ha : φ a = 0
    · right
      rw [hunit_iff, map_sub, map_one, ha, sub_zero]
      exact one_ne_zero
    · left
      exact (hunit_iff a).mpr ha
  have hmax : ∀ [IsLocalRing (Ω' ⊗[Ω] L)],
      RingHom.ker φ.toRingHom = IsLocalRing.maximalIdeal (Ω' ⊗[Ω] L) := by
    intro _
    ext x
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit_iff, Classical.not_not]
  have hfin : Module.finrank Ω' (Ω' ⊗[Ω] L) = Module.finrank Ω L := by
    let b := Module.finBasis Ω L
    let b' := Algebra.TensorProduct.basis Ω' b
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis b']
  exact ⟨hnil, hloc, hmax, hfin⟩

set_option backward.isDefEq.respectTransparency false in
private theorem ramificationIdx_eq_quotPow_finrank {k : Type u} [Field k]
    {C D : SmoothCurve k} (π : CurveCover k C D)
    (gp : GeomPoint D.toScheme)
    {n : ℕ} (hn0 : 0 < n)
    (hn : nilradical Γ(geomFibre π.toHom gp, ⊤) ^ n = ⊥)
    (x : π.fibrePts gp) :
    let _ := geomFibreSectionsAlgebra π.toHom gp
    π.ramificationIdx gp x =
      Module.finrank gp.field
        (Γ(geomFibre π.toHom gp, ⊤) ⧸ (π.fibrePtsEquivMaximalSpectrum gp x).asIdeal ^ n) := by
  let _ := geomFibreSectionsAlgebra π.toHom gp
  let _ := geomFibreStalkAlgebra π.toHom gp x
  have _ : Module.Finite gp.field Γ(geomFibre π.toHom gp, ⊤) := π.finiteDimensional_geomFibre gp
  exact (ArtinianFibreAux.stalkEquivQuotPow (geomFibre π.toHom gp)
    (geomFibreSectionsAlgebra π.toHom gp) hn0 hn x).toLinearEquiv.finrank_eq

private theorem etale_and_simplyBranched_of_fibreEquiv {k : Type u} [Field k]
    {C D : SmoothCurve k} (π : CurveCover k C D)
    (gp gp' : GeomPoint D.toScheme)
    (ePts : π.fibrePts gp' ≃ π.fibrePts gp)
    (hram : ∀ x : π.fibrePts gp', π.ramificationIdx gp' x = π.ramificationIdx gp (ePts x)) :
    (π.isEtaleAtGeomPoint gp ↔ π.isEtaleAtGeomPoint gp') ∧
    (π.isSimplyBranchedAt gp ↔ π.isSimplyBranchedAt gp') := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h x'
      rw [hram x']
      exact h (ePts x')
    · intro h x₀
      have hx := h (ePts.symm x₀)
      rw [hram (ePts.symm x₀), ePts.apply_symm_apply] at hx
      exact hx
  · constructor
    · rintro ⟨⟨x₀, hx₀, hx₀_uniq⟩, hle⟩
      refine ⟨⟨ePts.symm x₀, ?_, fun x' hx' => ?_⟩, fun x' => ?_⟩
      · dsimp only
        rw [hram (ePts.symm x₀), ePts.apply_symm_apply]
        exact hx₀
      · dsimp only at hx'
        rw [hram x'] at hx'
        exact ePts.eq_symm_apply.mpr (hx₀_uniq (ePts x') hx')
      · rw [hram x']
        exact hle (ePts x')
    · rintro ⟨⟨x₀, hx₀, hx₀_uniq⟩, hle⟩
      refine ⟨⟨ePts x₀, ?_, fun x hx => ?_⟩, fun x => ?_⟩
      · dsimp only
        rw [← hram x₀]
        exact hx₀
      · dsimp only at hx
        have hx' : π.ramificationIdx gp' (ePts.symm x) = 2 := by
          rw [hram (ePts.symm x), ePts.apply_symm_apply]
          exact hx
        exact (Equiv.symm_apply_eq ePts).mp (hx₀_uniq (ePts.symm x) hx')
      · have := hle (ePts.symm x)
        rw [hram (ePts.symm x), ePts.apply_symm_apply] at this
        exact this

set_option backward.isDefEq.respectTransparency false in
/-- Base-changing a `CurveCover` geometric point from an algebraically closed field `Ω` to
a larger algebraically closed field `Ω'` preserves ramification indices, étaleness, and simple
branching. -/
theorem isEtale_and_isSimplyBranched_extension {k : Type u} [Field k]
    {C D : SmoothCurve k} (π : CurveCover k C D)
    {Ω Ω' : Type u} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω'] [Algebra Ω Ω']
    (y : Spec (.of Ω) ⟶ D.toScheme) :
    let gp : GeomPoint D.toScheme := ⟨Ω, y⟩
    let gp' : GeomPoint D.toScheme := ⟨Ω', Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')) ≫ y⟩
    (π.isEtaleAtGeomPoint gp ↔ π.isEtaleAtGeomPoint gp') ∧
    (π.isSimplyBranchedAt gp ↔ π.isSimplyBranchedAt gp') := by
  let gp : GeomPoint D.toScheme := ⟨Ω, y⟩
  let gp' : GeomPoint D.toScheme := ⟨Ω', Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')) ≫ y⟩
  let F := geomFibre π.toHom gp
  let F' := geomFibre π.toHom gp'
  let _ := geomFibreSectionsAlgebra π.toHom gp
  let _ := geomFibreSectionsAlgebra π.toHom gp'
  let A := Γ(F, ⊤)
  have _ : FiniteDimensional Ω A := π.finiteDimensional_geomFibre gp
  have _ : IsArtinianRing A := isArtinian_of_tower Ω inferInstance
  -- Identify `F'` over `Spec Ω'` with `Spec (Ω' ⊗[Ω] A)`.
  let φA : CommRingCat.of Ω ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap Ω A)
  let e1 : F' ≅ pullback (geomFibreProj π.toHom gp)
      (Spec.map (CommRingCat.ofHom (algebraMap Ω Ω'))) :=
    { hom := pullback.lift
        (pullback.lift (pullback.fst _ _)
          (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')))
          (by rw [pullback.condition, Category.assoc]))
        (pullback.snd _ _)
        (by simp only [pullback.lift_snd])
      inv := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc])
      hom_inv_id := by
        dsimp only [F', geomFibre]
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · dsimp only [F, geomFibre]
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
          · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
              pullback.lift_snd_assoc, Category.id_comp]
            exact (pullback.condition (f := geomFibreProj π.toHom gp)
              (g := Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')))).symm
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp] }
  have hp_eq : geomFibreProj π.toHom gp = F.isoSpec.hom ≫ Spec.map φA := by
    have h1 : F.isoSpec.hom ≫ Spec.map (geomFibreProj π.toHom gp).appTop =
        geomFibreProj π.toHom gp ≫ (Spec (.of Ω)).isoSpec.hom :=
      Scheme.isoSpec_hom_naturality (geomFibreProj π.toHom gp)
    have hφ : φA = (Scheme.ΓSpecIso (.of Ω)).inv ≫ (geomFibreProj π.toHom gp).appTop := rfl
    calc
      geomFibreProj π.toHom gp
          = geomFibreProj π.toHom gp ≫ (Spec (.of Ω)).isoSpec.hom ≫
              (Spec (.of Ω)).isoSpec.inv := by rw [Iso.hom_inv_id, Category.comp_id]
      _ = (F.isoSpec.hom ≫ Spec.map (geomFibreProj π.toHom gp).appTop) ≫
            Spec.map (Scheme.ΓSpecIso (.of Ω)).inv := by
        rw [← Category.assoc, h1, Scheme.isoSpec_Spec_inv]
      _ = F.isoSpec.hom ≫ Spec.map φA := by
        rw [Category.assoc, ← Spec.map_comp, hφ]
  -- Actually `pullback.congrHom` with `F.isoSpec`:
  let e2' : pullback (geomFibreProj π.toHom gp)
      (Spec.map (CommRingCat.ofHom (algebraMap Ω Ω'))) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap Ω Ω'))) (Spec.map φA) :=
    { hom := pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ F.isoSpec.hom)
        (by rw [Category.assoc, ← hp_eq, pullback.condition])
      inv := pullback.lift (pullback.snd _ _ ≫ F.isoSpec.inv) (pullback.fst _ _)
        (by rw [hp_eq, Category.assoc, Iso.inv_hom_id_assoc]; exact pullback.condition.symm)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [Category.assoc]
        · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · simp [Category.assoc] }
  let eSpec : F' ≅ Spec (.of (Ω' ⊗[Ω] A)) :=
    e1.trans (e2'.trans (pullbackSpecIso Ω Ω' A))
  have heSpec : eSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω' (Ω' ⊗[Ω] A))) =
      geomFibreProj π.toHom gp' := by
    calc eSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω' (Ω' ⊗[Ω] A)))
        = e1.hom ≫ e2'.hom ≫ (pullbackSpecIso Ω Ω' A).hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap Ω' (Ω' ⊗[Ω] A))) := by
          simp only [eSpec, Iso.trans_hom, Category.assoc]
      _ = e1.hom ≫ e2'.hom ≫ pullback.fst _ _ := by rw [pullbackSpecIso_hom_fst']
      _ = e1.hom ≫ pullback.snd _ _ := by
          dsimp only [e2']; rw [pullback.lift_fst]
      _ = geomFibreProj π.toHom gp' := by
          dsimp only [e1, geomFibreProj]; exact pullback.lift_snd _ _ _
  let _ : IsIso eSpec.hom.appTop :=
    ⟨⟨eSpec.inv.appTop,
      by rw [← Scheme.Hom.comp_appTop, eSpec.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, eSpec.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩
  let φB_inv : CommRingCat.of (Ω' ⊗[Ω] A) ⟶ Γ(F', ⊤) :=
    (Scheme.ΓSpecIso (.of (Ω' ⊗[Ω] A))).inv ≫ eSpec.hom.appTop
  have hφB_comm : ∀ c : Ω', φB_inv (algebraMap Ω' (Ω' ⊗[Ω] A) c) =
      algebraMap Ω' Γ(F', ⊤) c := by
    intro c
    have hnat : (CommRingCat.ofHom (algebraMap Ω' (Ω' ⊗[Ω] A))) ≫
        (Scheme.ΓSpecIso (.of (Ω' ⊗[Ω] A))).inv =
        (Scheme.ΓSpecIso (.of Ω')).inv ≫
          (Spec.map (CommRingCat.ofHom (algebraMap Ω' (Ω' ⊗[Ω] A)))).appTop :=
      Scheme.ΓSpecIso_inv_naturality _
    have hcomp : (eSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Ω' (Ω' ⊗[Ω] A)))).appTop =
        (Spec.map (CommRingCat.ofHom (algebraMap Ω' (Ω' ⊗[Ω] A)))).appTop ≫
          eSpec.hom.appTop :=
      Scheme.Hom.comp_appTop _ _
    have hall : (CommRingCat.ofHom (algebraMap Ω' (Ω' ⊗[Ω] A))) ≫ φB_inv =
        (Scheme.ΓSpecIso (.of Ω')).inv ≫ (geomFibreProj π.toHom gp').appTop := by
      dsimp [φB_inv]
      rw [← Category.assoc, hnat, Category.assoc, ← hcomp, heSpec]
    exact congrArg (fun h : CommRingCat.of Ω' ⟶ Γ(F', ⊤) => h c) hall
  let φB_inv_alg : (Ω' ⊗[Ω] A) →ₐ[Ω'] Γ(F', ⊤) :=
    { toRingHom := φB_inv.hom
      commutes' := hφB_comm }
  have _ : IsIso φB_inv := inferInstance
  have hφB_bij : Function.Bijective φB_inv_alg :=
    ConcreteCategory.bijective_of_isIso φB_inv
  let eTensor : Γ(F', ⊤) ≃ₐ[Ω'] (Ω' ⊗[Ω] A) :=
    (AlgEquiv.ofBijective φB_inv_alg hφB_bij).symm
  -- Decompose `A` and `Ω' ⊗[Ω] A` into Artinian local factors indexed by `MaximalSpectrum A`.
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  set n := m + 1
  have hn0 : 0 < n := Nat.succ_pos m
  have hn : nilradical A ^ n = ⊥ := by
    rw [pow_succ, hm]
    exact zero_mul _
  let _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let L : MaximalSpectrum A → Type u := fun I => A ⧸ I.asIdeal ^ n
  let B : MaximalSpectrum A → Type u := fun I => Ω' ⊗[Ω] L I
  let ePiA : A ≃ₐ[Ω] ∀ I : MaximalSpectrum A, L I :=
    ((AlgEquiv.quotientBot Ω A).symm.trans (Ideal.quotientEquivAlgOfEq Ω hn.symm)).trans
      { toRingEquiv := (IsArtinianRing.quotNilradicalPowEquivPi A n).toRingEquiv
        commutes' := fun _ => rfl }
  classical
  let ePi : Γ(F', ⊤) ≃ₐ[Ω'] ∀ I : MaximalSpectrum A, B I :=
    eTensor.trans ((Algebra.TensorProduct.congr AlgEquiv.refl ePiA).trans
      (Algebra.TensorProduct.piRight Ω Ω' Ω' L))
  -- For each `I : MaximalSpectrum A`, `L I` has a nilpotent maximal ideal, so `B I` is local.
  have hL_data : ∀ I : MaximalSpectrum A,
      ∃ (mB : Ideal (B I)), mB.IsMaximal ∧ (∀ x ∈ mB, IsNilpotent x) ∧
        (∀ x ∉ mB, IsUnit x) ∧ Module.finrank Ω' (B I) = Module.finrank Ω (L I) := by
    intro I
    let _ : CommRing (L I) := Ideal.Quotient.commRing (I.asIdeal ^ n)
    let _ : Algebra Ω (L I) := Ideal.Quotient.algebra Ω
    let 𝔪 : Ideal (L I) := I.asIdeal.map (Ideal.Quotient.mk (I.asIdeal ^ n))
    have h𝔪_pow : 𝔪 ^ n = ⊥ := by
      dsimp [𝔪]
      rw [← Ideal.map_pow, Ideal.map_quotient_self]
    let mkQ : L I →+* A ⧸ I.asIdeal :=
      Ideal.Quotient.lift (I.asIdeal ^ n) (Ideal.Quotient.mk I.asIdeal) fun a ha =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self hn0.ne' ha)
    have hmkQ_surj : Function.Surjective mkQ := fun q => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    have h𝔪_ker : 𝔪 = RingHom.ker mkQ := by
      ext x
      rw [RingHom.mem_ker, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
      · intro hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp hx, rfl⟩
    let _ : Field (A ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have _ : 𝔪.IsMaximal := by
      rw [h𝔪_ker]
      exact RingHom.ker_isMaximal_of_surjective mkQ hmkQ_surj
    have _ : FiniteDimensional Ω (L I) := Module.Finite.quotient Ω (I.asIdeal ^ n)
    let q_alg : L I →ₐ[Ω] Ω :=
      ((AlgEquiv.ofBijective (Algebra.ofId Ω (L I ⧸ 𝔪))
        (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := L I ⧸ 𝔪))).symm.toAlgHom).comp
        (Ideal.Quotient.mkₐ Ω 𝔪)
    let φ_alg : B I →ₐ[Ω'] Ω' :=
      Algebra.TensorProduct.lift (AlgHom.id Ω' Ω')
        ((Algebra.ofId Ω Ω').comp q_alg) (fun _ _ => Commute.all _ _)
    obtain ⟨hnil, _, _, hfin⟩ := artinianLocal_tensor_localRing (Ω := Ω) (Ω' := Ω') 𝔪 h𝔪_pow
    have hφ_surj : Function.Surjective φ_alg.toRingHom := fun c =>
      ⟨c ⊗ₜ[Ω] (1 : L I), by
        dsimp [φ_alg]
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          Algebra.ofId_apply, map_one, map_one, mul_one]⟩
    have hker_max : (RingHom.ker φ_alg.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective φ_alg.toRingHom hφ_surj
    refine ⟨RingHom.ker φ_alg.toRingHom, hker_max, fun x hx => ?_, fun x hx => ?_, hfin⟩
    · rw [RingHom.mem_ker] at hx
      change φ_alg x = 0 at hx
      have hnx := hnil x
      change IsNilpotent (x - algebraMap Ω' (B I) (φ_alg x)) at hnx
      rw [hx, map_zero, sub_zero] at hnx
      exact hnx
    · rw [RingHom.mem_ker] at hx
      have hne : φ_alg x ≠ 0 := hx
      have hu : IsUnit (algebraMap Ω' (B I) (φ_alg x)) :=
        (Ne.isUnit hne).map (algebraMap Ω' (B I))
      have heq : x = (x - algebraMap Ω' (B I) (φ_alg x)) + algebraMap Ω' (B I) (φ_alg x) := by
        ring
      rw [heq]
      exact (hnil x).isUnit_add_right_of_commute hu (Commute.all _ _)
  let mB : ∀ I : MaximalSpectrum A, Ideal (B I) := fun I => (hL_data I).choose
  have hmB_max : ∀ I, (mB I).IsMaximal := fun I => (hL_data I).choose_spec.1
  have hmB_nil : ∀ I, ∀ x ∈ mB I, IsNilpotent x := fun I => (hL_data I).choose_spec.2.1
  have hmB_unit : ∀ I, ∀ x ∉ mB I, IsUnit x := fun I => (hL_data I).choose_spec.2.2.1
  have hmB_fin : ∀ I, Module.finrank Ω' (B I) = Module.finrank Ω (L I) :=
    fun I => (hL_data I).choose_spec.2.2.2
  have _ : FiniteDimensional Ω' Γ(F', ⊤) := π.finiteDimensional_geomFibre gp'
  have _ : FiniteDimensional Ω' (∀ I, B I) :=
    Module.Finite.equiv ePi.toLinearEquiv
  have _ : IsArtinianRing (∀ I, B I) := isArtinian_of_tower Ω' inferInstance
  have _ : IsArtinianRing Γ(F', ⊤) := isArtinian_of_tower Ω' inferInstance
  -- Bijection `MaximalSpectrum (∀ I, B I) ≃ MaximalSpectrum A`.
  let mkMaxPi : MaximalSpectrum A → MaximalSpectrum (∀ I, B I) := fun I =>
    ⟨Ideal.comap (Pi.evalRingHom B I) (mB I), by
      have _ : (mB I).IsMaximal := hmB_max I
      exact Ideal.comap_isMaximal_of_surjective (Pi.evalRingHom B I) (Function.surjective_eval I)⟩
  have hpi_eq_mkMax : ∀ J : MaximalSpectrum (∀ I, B I), ∃! I : MaximalSpectrum A,
      J = mkMaxPi I := by
    classical
    intro J
    have hsum1 : (∑ I : MaximalSpectrum A, Pi.single I (1 : B I)) = 1 := by
      ext I; simp
    have hex : ∃ I : MaximalSpectrum A, Pi.single I (1 : B I) ∉ J.asIdeal := by
      by_contra hnone
      push Not at hnone
      have h1 : (1 : ∀ I, B I) ∈ J.asIdeal := hsum1 ▸ J.asIdeal.sum_mem fun I _ => hnone I
      exact J.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    obtain ⟨I, hI⟩ := hex
    refine ⟨I, ?_, fun I' hI' => ?_⟩
    · apply MaximalSpectrum.ext
      ext f
      change f ∈ J.asIdeal ↔ f I ∈ mB I
      constructor
      · intro hf
        by_contra hnot
        obtain ⟨u, hu⟩ := (hmB_unit I (f I) hnot).exists_left_inv
        have h1 : Pi.single I (1 : B I) = Pi.single I u * f * Pi.single I (1 : B I) := by
          ext j
          by_cases hj : j = I
          · subst hj; simp [hu]
          · simp [hj]
        have hmem : Pi.single I (1 : B I) ∈ J.asIdeal := by
          rw [h1]
          exact J.asIdeal.mul_mem_right _ (J.asIdeal.mul_mem_left _ hf)
        exact hI hmem
      · intro hfI
        have hsub0 : (f - Pi.single I (f I)) * Pi.single I (1 : B I) = 0 := by
          ext j
          by_cases hj : j = I
          · subst hj; simp
          · simp [hj]
        have hsub_mem : f - Pi.single I (f I) ∈ J.asIdeal := by
          have hmul : (f - Pi.single I (f I)) * Pi.single I (1 : B I) ∈ J.asIdeal := by
            rw [hsub0]; exact J.asIdeal.zero_mem
          exact (J.isMaximal.isPrime.mem_or_mem hmul).resolve_right hI
        obtain ⟨k, hk⟩ := hmB_nil I (f I) hfI
        have hpow : (Pi.single I (f I)) ^ k = 0 := by
          ext j
          by_cases hj : j = I
          · subst hj; simp [hk]
          · rcases k with _ | k
            · simp at hk
              have : (1 : B I) ≠ 0 := fun h0 =>
                (hmB_max I).ne_top ((Ideal.eq_top_iff_one _).mpr
                  (by rw [h0]; exact (mB I).zero_mem))
              exact (this hk).elim
            · simp [hj]
        have hsing_mem : Pi.single I (f I) ∈ J.asIdeal :=
          J.isMaximal.isPrime.mem_of_pow_mem k (by rw [hpow]; exact J.asIdeal.zero_mem)
        simpa using J.asIdeal.add_mem hsub_mem hsing_mem
    · subst hI'
      by_contra hne
      have hmem : Pi.single I (1 : B I) ∈ (mkMaxPi I').asIdeal := by
        change (Pi.single I (1 : B I)) I' ∈ mB I'
        simp [Ne.symm hne]
      exact hI hmem
  let eMax : MaximalSpectrum (∀ I, B I) ≃ MaximalSpectrum A :=
    { toFun := fun J => (hpi_eq_mkMax J).choose
      invFun := mkMaxPi
      left_inv := fun J => ((hpi_eq_mkMax J).choose_spec.1).symm
      right_inv := fun I => ((hpi_eq_mkMax (mkMaxPi I)).choose_spec.2 I rfl).symm }
  let eMaxΓ : MaximalSpectrum Γ(F', ⊤) ≃ MaximalSpectrum (∀ I, B I) :=
    { toFun := fun q => ⟨Ideal.comap ePi.symm.toRingHom q.asIdeal, by
        have _ : q.asIdeal.IsMaximal := q.isMaximal
        exact Ideal.comap_isMaximal_of_surjective ePi.symm.toRingHom ePi.symm.surjective⟩
      invFun := fun J => ⟨Ideal.comap ePi.toRingHom J.asIdeal, by
        have _ : J.asIdeal.IsMaximal := J.isMaximal
        exact Ideal.comap_isMaximal_of_surjective ePi.toRingHom ePi.surjective⟩
      left_inv := fun q => by
        apply MaximalSpectrum.ext; ext x
        change ePi.symm (ePi x) ∈ q.asIdeal ↔ x ∈ q.asIdeal
        simp
      right_inv := fun J => by
        apply MaximalSpectrum.ext; ext x
        change ePi (ePi.symm x) ∈ J.asIdeal ↔ x ∈ J.asIdeal
        simp }
  let ePts : π.fibrePts gp' ≃ π.fibrePts gp :=
    ((π.fibrePtsEquivMaximalSpectrum gp').trans (eMaxΓ.trans eMax)).trans
      (π.fibrePtsEquivMaximalSpectrum gp).symm
  have hram : ∀ x : π.fibrePts gp',
      π.ramificationIdx gp' x = π.ramificationIdx gp (ePts x) := by
    intro x
    let I₀ := π.fibrePtsEquivMaximalSpectrum gp (ePts x)
    have hI₀ : I₀ = eMax (eMaxΓ (π.fibrePtsEquivMaximalSpectrum gp' x)) := by
      dsimp [I₀, ePts]
      exact (π.fibrePtsEquivMaximalSpectrum gp).apply_symm_apply _
    let q := (π.fibrePtsEquivMaximalSpectrum gp' x).asIdeal
    have hq_spec : eMaxΓ (π.fibrePtsEquivMaximalSpectrum gp' x) = mkMaxPi I₀ := by
      rw [hI₀]; exact ((hpi_eq_mkMax _).choose_spec.1)
    have hq_mem : ∀ s : Γ(F', ⊤), s ∈ q ↔ (ePi s) I₀ ∈ mB I₀ := by
      intro s
      have hs : ePi s ∈ (eMaxΓ (π.fibrePtsEquivMaximalSpectrum gp' x)).asIdeal ↔ s ∈ q := by
        change ePi.symm (ePi s) ∈ q ↔ s ∈ q
        simp
      rw [← hs, hq_spec]
      rfl
    let evalMap : Γ(F', ⊤) →ₐ[Ω'] B I₀ :=
      (Pi.evalAlgHom Ω' B I₀).comp ePi.toAlgHom
    let _ : Algebra Γ(F', ⊤) (B I₀) := evalMap.toRingHom.toAlgebra
    have _ : IsScalarTower Ω' Γ(F', ⊤) (B I₀) :=
      IsScalarTower.of_algebraMap_eq fun c => (evalMap.commutes c).symm
    have hloc_B : IsLocalization.AtPrime (B I₀) q := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨s, hs⟩
        have hs' : (ePi s) I₀ ∉ mB I₀ := mt (hq_mem s).mpr hs
        exact hmB_unit I₀ ((ePi s) I₀) hs'
      · intro z
        refine ⟨⟨ePi.symm (Pi.single I₀ z), ⟨1, fun h1 =>
          (π.fibrePtsEquivMaximalSpectrum gp' x).isMaximal.ne_top
            ((Ideal.eq_top_iff_one _).mpr h1)⟩⟩, ?_⟩
        change z * evalMap 1 = evalMap (ePi.symm (Pi.single I₀ z))
        simp [evalMap]
      · intro a b hab
        classical
        let c : Γ(F', ⊤) := ePi.symm (Pi.single I₀ (1 : B I₀))
        have hc : c ∉ q := by
          rw [hq_mem]
          change (ePi (ePi.symm (Pi.single I₀ (1 : B I₀)))) I₀ ∉ mB I₀
          simp only [AlgEquiv.apply_symm_apply, Pi.single_eq_same]
          intro h1
          exact (hmB_max I₀).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
        have hc' : c ∈ q.primeCompl := hc
        refine ⟨⟨c, hc'⟩, ?_⟩
        change c * a = c * b
        apply ePi.injective
        have hce : (ePi c) I₀ = 1 := by dsimp [c]; simp
        ext j
        simp only [map_mul, Pi.mul_apply]
        by_cases hj : j = I₀
        · subst hj
          have hab' : (ePi a) I₀ = (ePi b) I₀ := hab
          rw [hce, one_mul, one_mul, hab']
        · have hcj : (ePi c) j = 0 := by dsimp [c]; simp [hj]
          rw [hcj, zero_mul, zero_mul]
    let _ := geomFibreStalkAlgebra π.toHom gp' x
    let _ : Algebra Γ(F', ⊤) (F'.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk F'.presheaf ⟨x, Set.mem_univ x⟩
    have _ : IsScalarTower Ω' Γ(F', ⊤) (F'.presheaf.stalk x) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have hloc_x : IsLocalization.AtPrime (F'.presheaf.stalk x) q := by
      change IsLocalization.AtPrime (F'.presheaf.stalk x)
        (IsArtinianRing.primeSpectrumEquivMaximalSpectrum
          ((isAffineOpen_top F').primeIdealOf ⟨x, Set.mem_univ x⟩)).asIdeal
      exact (isAffineOpen_top F').isLocalization_stalk ⟨x, Set.mem_univ x⟩
    let eStalk : F'.presheaf.stalk x ≃ₐ[Ω'] B I₀ :=
      (IsLocalization.algEquiv q.primeCompl (F'.presheaf.stalk x) (B I₀)).restrictScalars Ω'
    have hfin1 : π.ramificationIdx gp' x = Module.finrank Ω' (B I₀) :=
      eStalk.toLinearEquiv.finrank_eq
    have hfin2 : π.ramificationIdx gp (ePts x) = Module.finrank Ω (L I₀) :=
      ramificationIdx_eq_quotPow_finrank π gp hn0 hn (ePts x)
    rw [hfin1, hfin2, hmB_fin I₀]
  exact etale_and_simplyBranched_of_fibreEquiv π gp gp' ePts hram

set_option backward.isDefEq.respectTransparency false in
/-- Simple branching is invariant under arbitrary field extensions `K / k`. -/
theorem isSimplyBranched_baseChange_iff {k : Type u} [Field k] (K : Type u) [Field K]
    [Algebra k K] {C D : SmoothCurve k} (π : CurveCover k C D) :
    (π.baseChange K).IsSimplyBranched ↔ π.IsSimplyBranched := by
  let D' := D.baseChange K
  let C' := C.baseChange K
  let π' := π.baseChange K
  let pD : D'.toScheme ⟶ D.toScheme :=
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str
  have hspec_surj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    ⟨fun x => ⟨default, Subsingleton.elim _ x⟩⟩
  have hpD_surj : Surjective pD :=
    MorphismProperty.pullback_snd (P := @Surjective) _ _ hspec_surj
  have hpD_gen : pD (genericPoint D'.toScheme) = genericPoint D.toScheme := by
    obtain ⟨z', hz'⟩ := hpD_surj.1 (genericPoint D.toScheme)
    have hsp : genericPoint D'.toScheme ⤳ z' := genericPoint_specializes z'
    have hsp' : pD (genericPoint D'.toScheme) ⤳ genericPoint D.toScheme :=
      hz' ▸ hsp.map pD.continuous
    have hgen : IsGenericPoint (pD (genericPoint D'.toScheme)) Set.univ := by
      have hmem : genericPoint D.toScheme ∈ closure {pD (genericPoint D'.toScheme)} :=
        specializes_iff_mem_closure.mp hsp'
      have hsub : (Set.univ : Set D.toScheme) ⊆ closure {pD (genericPoint D'.toScheme)} := by
        rw [← genericPoint_closure D.toScheme]
        exact closure_minimal (Set.singleton_subset_iff.mpr hmem) isClosed_closure
      exact isGenericPoint_def.mpr (Set.eq_univ_iff_forall.mpr fun _ => hsub trivial)
    exact hgen.eq (genericPoint_spec D.toScheme)
  have isoPullback : ∀ {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y' : Spec (.of Ω) ⟶ D'.toScheme),
      ∃ eF : geomFibre π'.toHom ⟨Ω, y'⟩ ≅ geomFibre π.toHom ⟨Ω, y' ≫ pD⟩,
        eF.hom ≫ geomFibreProj π.toHom ⟨Ω, y' ≫ pD⟩ = geomFibreProj π'.toHom ⟨Ω, y'⟩ := by
    intro Ω _ _ y'
    have hpb := isPullback_baseChangeCover K π
    have hw_hom :
        (pullback.fst π'.toHom y' ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) C.str) ≫ π.toHom =
        pullback.snd π'.toHom y' ≫ y' ≫ pD := by
      dsimp only [D', C', π', SmoothCurve.baseChange, CurveCover.baseChange, pD] at y' ⊢
      rw [Category.assoc, hpb.w, ← Category.assoc, pullback.condition, Category.assoc]
    have hw_inv1 :
        (pullback.snd π.toHom (y' ≫ pD) ≫
          y' ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k K)) =
        pullback.fst π.toHom (y' ≫ pD) ≫ C.str := by
      dsimp only [D', SmoothCurve.baseChange, pD] at y' ⊢
      have hcond :
          pullback.snd π.toHom
              (y' ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str) ≫
            y' ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str =
          pullback.fst π.toHom
              (y' ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str) ≫
            π.toHom :=
        pullback.condition.symm
      calc
        (pullback.snd _ _ ≫ y' ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k K))
            = pullback.snd _ _ ≫ y' ≫
                (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str ≫
                  Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
              simp only [Category.assoc]
        _ = pullback.snd _ _ ≫ y' ≫
                (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str ≫ D.str) := by
              rw [pullback.condition]
        _ = (pullback.snd _ _ ≫ y' ≫
                pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str) ≫ D.str := by
              simp only [Category.assoc]
        _ = (pullback.fst _ _ ≫ π.toHom) ≫ D.str := by rw [hcond]
        _ = pullback.fst _ _ ≫ C.str := by rw [Category.assoc, π.over]
    have hw_inv2 :
        pullback.lift
            (pullback.snd π.toHom (y' ≫ pD) ≫
              y' ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str)
            (pullback.fst π.toHom (y' ≫ pD))
            hw_inv1 ≫ π'.toHom =
        pullback.snd π.toHom (y' ≫ pD) ≫ y' := by
      dsimp only [D', C', π', SmoothCurve.baseChange, CurveCover.baseChange, pD] at y' ⊢
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
          Category.comp_id, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
          Category.assoc, pullback.condition]
    dsimp only [D', C', SmoothCurve.baseChange] at y'
    dsimp only [geomFibre, geomFibreProj, C', D', π', SmoothCurve.baseChange,
      CurveCover.baseChange, pD] at hw_hom hw_inv1 hw_inv2 ⊢
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact pullback.lift
        (pullback.fst _ _ ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) C.str)
        (pullback.snd _ _) hw_hom
    · exact pullback.lift
        (pullback.lift
          (pullback.snd _ _ ≫ y' ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k K))) D.str)
          (pullback.fst _ _) hw_inv1)
        (pullback.snd _ _) hw_inv2
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
            pullback.lift_snd_assoc, Category.id_comp, ← Category.assoc,
            ← pullback.condition, Category.assoc, pullback.lift_fst, Category.comp_id]
        · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
            pullback.lift_fst, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
          Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
    · exact pullback.lift_snd _ _ _
  constructor
  · intro hπ'
    let η := genericPoint D.toScheme
    let kD := D.toScheme.residueField η
    let Ω₀ := AlgebraicClosure kD
    let y₀_hom : Spec (.of Ω₀) ⟶ D.toScheme :=
      Spec.map (CommRingCat.ofHom (algebraMap kD Ω₀)) ≫ D.toScheme.fromSpecResidueField η
    let y₀ : GeomPoint D.toScheme := ⟨Ω₀, y₀_hom⟩
    have hgen_etale_iff : ∀ gp : GeomPoint D.toScheme,
        IsGenericPoint (gp.toHom (default : Spec (.of gp.field))) Set.univ →
        (π.isEtaleAtGeomPoint y₀ ↔ π.isEtaleAtGeomPoint gp) := by
      intro gp hgp
      have hpt_eq : gp.toHom (IsLocalRing.closedPoint gp.field) = η :=
        (congrArg gp.toHom (Subsingleton.elim (α := Spec (.of gp.field))
          (IsLocalRing.closedPoint gp.field) default)).trans
          (hgp.eq (genericPoint_spec D.toScheme))
      let ψ₀ : D.toScheme.residueField (gp.toHom (IsLocalRing.closedPoint gp.field)) ⟶
          CommRingCat.of gp.field :=
        D.toScheme.descResidueField (Scheme.stalkClosedPointTo gp.toHom)
      let ψ : CommRingCat.of kD ⟶ CommRingCat.of gp.field :=
        (D.toScheme.residueFieldCongr hpt_eq.symm).hom ≫ ψ₀
      have hfac : Spec.map ψ ≫ D.toScheme.fromSpecResidueField η = gp.toHom := by
        dsimp [ψ]
        rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
        exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField gp.field D.toScheme
          gp.toHom
      let _ : Field kD := inferInstanceAs (Field (D.toScheme.residueField η))
      let _ : Algebra kD gp.field := ψ.hom.toAlgebra
      have _ : Module.IsTorsionFree kD gp.field :=
        Module.IsTorsionFree.of_smul_eq_zero fun r x hrx =>
          (mul_eq_zero.mp (by simpa [Algebra.smul_def] using hrx)).imp_left
            (map_eq_zero (algebraMap kD gp.field)).mp
      let ι : Ω₀ →ₐ[kD] gp.field := IsAlgClosed.lift
      let _ : Algebra Ω₀ gp.field := ι.toRingHom.toAlgebra
      have heq_y : Spec.map (CommRingCat.ofHom (algebraMap Ω₀ gp.field)) ≫ y₀_hom = gp.toHom := by
        dsimp [y₀_hom]
        rw [← Category.assoc, ← Spec.map_comp]
        have hcomp : CommRingCat.ofHom (algebraMap kD Ω₀) ≫
            CommRingCat.ofHom (algebraMap Ω₀ gp.field) = ψ := by
          apply CommRingCat.hom_ext
          ext x
          change ι (algebraMap kD Ω₀ x) = ψ.hom x
          exact ι.commutes x
        rw [hcomp, hfac]
      have hiff := (isEtale_and_isSimplyBranched_extension π (Ω' := gp.field) y₀_hom).1
      simpa [y₀, heq_y] using hiff
    refine ⟨?_, ?_⟩
    · intro gp hgp
      let η' := genericPoint D'.toScheme
      let kD' := D'.toScheme.residueField η'
      let Ω'₀ := AlgebraicClosure kD'
      let y'₀_hom : Spec (.of Ω'₀) ⟶ D'.toScheme :=
        Spec.map (CommRingCat.ofHom (algebraMap kD' Ω'₀)) ≫ D'.toScheme.fromSpecResidueField η'
      have hy'₀_gen : IsGenericPoint (y'₀_hom (default : Spec (.of Ω'₀))) Set.univ := by
        have hpt : y'₀_hom (default : Spec (.of Ω'₀)) = η' := by
          change D'.toScheme.fromSpecResidueField η' _ = η'
          exact D'.toScheme.fromSpecResidueField_apply η' _
        rw [hpt]
        exact genericPoint_spec D'.toScheme
      have het' := hπ'.generic_etale ⟨Ω'₀, y'₀_hom⟩ hy'₀_gen
      obtain ⟨eF, heF⟩ := isoPullback y'₀_hom
      have het_pD : π.isEtaleAtGeomPoint ⟨Ω'₀, y'₀_hom ≫ pD⟩ :=
        ((fibre_properties_of_isoOver π' π y'₀_hom (y'₀_hom ≫ pD) eF heF).2.1).mp het'
      have hpD_pt : IsGenericPoint ((y'₀_hom ≫ pD) (default : Spec (.of Ω'₀))) Set.univ := by
        have hpt : (y'₀_hom ≫ pD) (default : Spec (.of Ω'₀)) = η := by
          change pD (D'.toScheme.fromSpecResidueField η' _) = η
          rw [D'.toScheme.fromSpecResidueField_apply]
          exact hpD_gen
        rw [hpt]
        exact genericPoint_spec D.toScheme
      have het0 : π.isEtaleAtGeomPoint y₀ :=
        (hgen_etale_iff ⟨Ω'₀, y'₀_hom ≫ pD⟩ hpD_pt).mpr het_pD
      exact (hgen_etale_iff gp hgp).mp het0
    · intro gp
      let Ω := gp.field
      let φy_hom : CommRingCat.of k ⟶ CommRingCat.of Ω :=
        (Scheme.ΓSpecIso (.of k)).inv ≫ (gp.toHom ≫ D.str).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom
      have hφy : Spec.map φy_hom = gp.toHom ≫ D.str := by
        have hiso_hom : Spec.map (Scheme.ΓSpecIso (.of Ω)).hom = (Spec (.of Ω)).isoSpec.hom := by
          rw [← cancel_mono (Spec (.of Ω)).isoSpec.inv, Iso.hom_inv_id, Scheme.isoSpec_Spec_inv,
            ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id (CommRingCat.of Ω)]
        rw [show φy_hom = (Scheme.ΓSpecIso (.of k)).inv ≫ (gp.toHom ≫ D.str).appTop ≫
            (Scheme.ΓSpecIso (.of Ω)).hom from rfl,
          Spec.map_comp, Spec.map_comp, Category.assoc, hiso_hom,
          ← Category.assoc (Spec (.of Ω)).isoSpec.hom, Scheme.isoSpec_hom_naturality,
          Category.assoc, ← Scheme.isoSpec_Spec_inv, Iso.hom_inv_id, Category.comp_id]
      let _ : Algebra k Ω := φy_hom.hom.toAlgebra
      have _ : Nontrivial (K ⊗[k] Ω) := by
        let b := Module.Free.chooseBasis k Ω
        have hbne : Nonempty (Module.Free.ChooseBasisIndex k Ω) := by
          by_contra hmt
          have hempty := not_nonempty_iff.mp hmt
          have h01 : (1 : Ω) = 0 := b.ext_elem fun i => (hempty.false i).elim
          exact one_ne_zero h01
        let i₀ := Classical.arbitrary (Module.Free.ChooseBasisIndex k Ω)
        let b' := Algebra.TensorProduct.basis K b
        exact ⟨⟨b' i₀, 0, b'.ne_zero i₀⟩⟩
      obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_le_maximal (⊥ : Ideal (K ⊗[k] Ω)) bot_ne_top
      have _ : 𝔪.IsMaximal := h𝔪.1
      let Fq := (K ⊗[k] Ω) ⧸ 𝔪
      let _ : Field Fq := Ideal.Quotient.field 𝔪
      let Ω'' := AlgebraicClosure Fq
      let iK : K →+* Ω'' :=
        (algebraMap Fq Ω'').comp
          ((Ideal.Quotient.mk 𝔪).comp Algebra.TensorProduct.includeLeftRingHom)
      let iΩ : Ω →+* Ω'' :=
        (algebraMap Fq Ω'').comp
          ((Ideal.Quotient.mk 𝔪).comp (Algebra.TensorProduct.includeRight.toRingHom))
      have hagree : iK.comp (algebraMap k K) = iΩ.comp φy_hom.hom := by
        ext r
        dsimp [iK, iΩ]
        refine congrArg (fun z : K ⊗[k] Ω => algebraMap Fq Ω'' (Ideal.Quotient.mk 𝔪 z)) ?_
        change (algebraMap k K r) ⊗ₜ[k] (1 : Ω) = (1 : K) ⊗ₜ[k] (φy_hom.hom r)
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
        rfl
      let _ : Algebra Ω Ω'' := iΩ.toAlgebra
      let y'' : Spec (.of Ω'') ⟶ D'.toScheme :=
        pullback.lift (Spec.map (CommRingCat.ofHom iK))
          (Spec.map (CommRingCat.ofHom iΩ) ≫ gp.toHom) (by
            rw [Category.assoc, ← hφy, ← Spec.map_comp, ← Spec.map_comp]
            congr 1
            apply CommRingCat.hom_ext
            ext x
            exact congrArg (fun f : k →+* Ω'' => f x) hagree)
      have hy''_pD : y'' ≫ pD = Spec.map (CommRingCat.ofHom (algebraMap Ω Ω'')) ≫ gp.toHom := by
        dsimp [pD, y'']
        exact pullback.lift_snd _ _ _
      obtain ⟨eF, heF⟩ := isoPullback y''
      have hprops := fibre_properties_of_isoOver π' π y'' (y'' ≫ pD) eF heF
      have hext := isEtale_and_isSimplyBranched_extension π (Ω' := Ω'') gp.toHom
      have hy''_pD' : Spec.map (CommRingCat.ofHom (algebraMap gp.field Ω'')) ≫ gp.toHom = y'' ≫ pD :=
        hy''_pD.symm
      rcases hπ'.fibre_dichotomy ⟨Ω'', y''⟩ with het | hsb
      · left
        rw [hext.1, hy''_pD']
        exact hprops.2.1.mp het
      · right
        rw [hext.2, hy''_pD']
        exact hprops.2.2.mp hsb
  · intro hπ
    refine ⟨?_, ?_⟩
    · intro y' hy'
      obtain ⟨eF, heF⟩ := isoPullback y'.toHom
      have hy_gen : IsGenericPoint ((y'.toHom ≫ pD) (default : Spec (.of y'.field))) Set.univ := by
        have hpt : y'.toHom (default : Spec (.of y'.field)) = genericPoint D'.toScheme :=
          hy'.eq (genericPoint_spec D'.toScheme)
        have hpt2 : (y'.toHom ≫ pD) (default : Spec (.of y'.field)) = genericPoint D.toScheme := by
          change pD (y'.toHom default) = _
          rw [hpt]
          exact hpD_gen
        rw [hpt2]
        exact genericPoint_spec D.toScheme
      exact ((fibre_properties_of_isoOver π' π y'.toHom (y'.toHom ≫ pD) eF heF).2.1).mpr
        (hπ.generic_etale ⟨y'.field, y'.toHom ≫ pD⟩ hy_gen)
    · intro y'
      obtain ⟨eF, heF⟩ := isoPullback y'.toHom
      have hprops := fibre_properties_of_isoOver π' π y'.toHom (y'.toHom ≫ pD) eF heF
      rcases hπ.fibre_dichotomy ⟨y'.field, y'.toHom ≫ pD⟩ with het | hsb
      · left; exact hprops.2.1.mpr het
      · right; exact hprops.2.2.mpr hsb

end CurveCover

end CurveFoundations

end SimplyBranched
