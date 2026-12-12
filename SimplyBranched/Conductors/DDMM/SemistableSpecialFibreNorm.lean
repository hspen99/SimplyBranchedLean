/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.GraphCohomology
public import SimplyBranched.Conductors.DDMM.SpecialFibreNormalization
public import SimplyBranched.FixedSource.CurveFoundations
public import StacksFrontier.AlgebraicGeometry.Curves.NodalGenusNormalization
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.IntegralBirational
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
public import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFibreEulerCharacteristicUnconditional
public import StacksFrontier.Topology.Dimension.SpecializingSurjection
public import StacksFrontier.Topology.Sober.Generization

/-!
# Special Fibre Normalization `X₀^ν ≅ ∐_v C_v` and Coproduct Euler Characteristic

For a semistable model `M : SemistableModel p L H` with special fibre `X₀ = M.specialFibre`
and smooth components `M.graph.C v` (`v : M.graph.V`), this file proves:

* `isNormal_component`, `isNormal_componentsCoprod`: `∐_v C_v` is normal.
* `topologicalKrullDim_componentsCoprod_eq_one`, `topologicalKrullDim_specialFibre_eq_one`:
  both `∐_v C_v` and `X₀` have topological Krull dimension `1`.
* `genericPoint_not_isClosed_component`, `isBirational_normalizationDesc`:
  the normalization map `ν : ∐_v C_v ⟶ X₀` is birational.
* `exists_normalizationScheme_iso_components`:
  identifies the canonical normalization `X₀.normalizationScheme` with `∐_v C_v` over `X₀`.
* `isIso_unitToPushforwardObjUnit_of_iso`, `isIso_unitToBiproductPushforward_sigma`,
  `eulerSum_components_eq_sum`:
  proves `χ(∐_v C_v, 𝒪) = ∑_v χ(C_v, 𝒪)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- For a scheme isomorphism `e : X ≅ Y`, the canonical module map `𝒪_Y ⟶ e_* 𝒪_X` is an
isomorphism. -/
lemma isIso_unitToPushforwardObjUnit_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit e.hom.toRingCatSheafHom) := by
  have _ : IsIso ((sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).map
      ((SheafOfModules.toSheaf Y.ringCatSheaf).map
        (SheafOfModules.unitToPushforwardObjUnit e.hom.toRingCatSheafHom))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Uop
    let U : Y.Opens := Uop.unop
    have himg : e.hom ''ᵁ (e.hom ⁻¹ᵁ U) = U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        refine ⟨e.inv.base x, ?_, ?_⟩
        · change e.hom.base (e.inv.base x) ∈ U
          rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
          exact hx
        · change e.hom.base (e.inv.base x) = x
          rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl
    have hiso_app : IsIso (e.hom.app U) := by
      have hcomp := e.hom.app_appIso_inv U
      have hiso_res : IsIso (Y.presheaf.map
          (homOfLE (by rw [himg] : e.hom ''ᵁ (e.hom ⁻¹ᵁ U) ≤ U)).op) := by
        have heq : homOfLE (by rw [himg] : e.hom ''ᵁ (e.hom ⁻¹ᵁ U) ≤ U) = eqToHom himg :=
          Subsingleton.elim _ _
        rw [heq]
        infer_instance
      have _ : IsIso (e.hom.app U ≫ (e.hom.appIso (e.hom ⁻¹ᵁ U)).inv) := by
        rw [hcomp]; exact hiso_res
      exact IsIso.of_isIso_comp_right (e.hom.app U) (e.hom.appIso (e.hom ⁻¹ᵁ U)).inv
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (ConcreteCategory.bijective_of_isIso (e.hom.app U))
  have _ : IsIso ((SheafOfModules.toSheaf Y.ringCatSheaf).map
      (SheafOfModules.unitToPushforwardObjUnit e.hom.toRingCatSheafHom)) :=
    isIso_of_reflects_iso _ (sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf Y.ringCatSheaf)

/-- On a finite coproduct `∐ F` (`F : Fin m → Scheme`), the structure sheaf decomposes as the
biproduct of the pushforwards of the component structure sheaves. -/
lemma isIso_unitToBiproductPushforward_sigma {m : ℕ} (F : Fin m → Scheme.{u}) :
    IsIso (biproduct.lift fun i : Fin m =>
      SheafOfModules.unitToPushforwardObjUnit (Sigma.ι F i).toRingCatSheafHom) := by
  let X : Scheme.{u} := ∐ F
  let G : Fin m → SheafOfModules X.ringCatSheaf := fun i =>
    (SheafOfModules.pushforward (Sigma.ι F i).toRingCatSheafHom).obj
      (SheafOfModules.unit (F i).ringCatSheaf)
  let ψ : SheafOfModules.unit X.ringCatSheaf ⟶ ⨁ G :=
    biproduct.lift fun i =>
      SheafOfModules.unitToPushforwardObjUnit (Sigma.ι F i).toRingCatSheafHom
  have _ : IsIso ((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map ψ)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Uop
    let U : X.Opens := Uop.unop
    let E := SheafOfModules.evaluation X.ringCatSheaf Uop
    have _ : E.Additive := ⟨fun {_ _ _ _} => rfl⟩
    let cmp : E.obj (⨁ G) ≅ ⨁ fun i => E.obj (G i) :=
      E.mapBiproduct G
    let piIso : (⨁ fun i => E.obj (G i)) ≅
        ModuleCat.of (X.ringCatSheaf.obj.obj Uop) (∀ i : Fin m, E.obj (G i)) :=
      ModuleCat.biproductIsoPi (fun i => E.obj (G i))
    suffices hbij : Function.Bijective
        (fun (s : X.presheaf.obj Uop) (i : Fin m) => (Sigma.ι F i).app U s) by
      have _ : IsIso (E.map ψ ≫ cmp.hom ≫ piIso.hom) := by
        rw [ConcreteCategory.isIso_iff_bijective]
        have heq : (⇑(E.map ψ ≫ cmp.hom ≫ piIso.hom) :
            X.presheaf.obj Uop → ∀ i : Fin m, (F i).presheaf.obj (op (Sigma.ι F i ⁻¹ᵁ U))) =
            fun s i => (Sigma.ι F i).app U s := by
          funext s i
          change (piIso.hom (cmp.hom (E.map ψ s))) i = (Sigma.ι F i).app U s
          have h1 : (piIso.hom (cmp.hom (E.map ψ s))) i =
              (biproduct.π (fun j => E.obj (G j)) i) (cmp.hom (E.map ψ s)) := rfl
          rw [h1]
          change (E.map ψ ≫ cmp.hom ≫ biproduct.π (fun j => E.obj (G j)) i) s = _
          have h2 : cmp.hom ≫ biproduct.π (fun j => E.obj (G j)) i = E.map (biproduct.π G i) := by
            dsimp only [cmp]
            rw [CategoryTheory.Functor.mapBiproduct_hom, biproduct.lift_π]
          rw [h2, ← E.map_comp]
          dsimp only [ψ]
          rw [biproduct.lift_π]
          rfl
        change Function.Bijective (⇑(E.map ψ ≫ cmp.hom ≫ piIso.hom) :
          X.presheaf.obj Uop → ∀ i : Fin m, (F i).presheaf.obj (op (Sigma.ι F i ⁻¹ᵁ U)))
        rw [heq]; exact hbij
      have _ : IsIso (E.map ψ) :=
        IsIso.of_isIso_comp_right (E.map ψ) (cmp.hom ≫ piIso.hom)
      exact (forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj Uop)) AddCommGrpCat.{u}).map_isIso
        (E.map ψ)
    let V : Fin m → X.Opens := fun i => (Sigma.ι F i) ''ᵁ (Sigma.ι F i ⁻¹ᵁ U)
    have hVU : ∀ i : Fin m, V i ≤ U := fun i x hx => by
      obtain ⟨y, hy, rfl⟩ := hx; exact hy
    have hcover : U ≤ iSup V := fun x hx => by
      obtain ⟨i, y, hiy⟩ := (sigmaOpenCover F).exists_eq x
      change Sigma.ι F i y = x at hiy
      rw [TopologicalSpace.Opens.mem_iSup]
      exact ⟨i, y, by change Sigma.ι F i y ∈ U; rwa [hiy], hiy⟩
    have hdisj : ∀ i j : Fin m, i ≠ j → V i ⊓ V j = ⊥ := fun i j hij => by
      apply le_bot_iff.mp
      intro x ⟨⟨y₁, _, hy₁⟩, ⟨y₂, _, hy₂⟩⟩
      exact (eq_bot_iff.mp (disjoint_iff.mp (disjoint_opensRange_sigmaι F i j hij)))
        ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    have h_app_eq : ∀ (i : Fin m) (s : X.presheaf.obj (op U)),
        ((Sigma.ι F i).appIso (Sigma.ι F i ⁻¹ᵁ U)).inv ((Sigma.ι F i).app U s) =
          X.presheaf.map (homOfLE (hVU i)).op s := fun i s => by
      have h := (Sigma.ι F i).app_appIso_inv U
      exact (ConcreteCategory.comp_apply _ _ s).symm.trans
        (congrArg (fun φ : X.presheaf.obj (op U) ⟶ X.presheaf.obj (op (V i)) => φ s) h)
    constructor
    · intro s t hst
      refine X.sheaf.eq_of_locally_eq' V U (fun i => homOfLE (hVU i)) hcover s t fun i => ?_
      change X.presheaf.map (homOfLE (hVU i)).op s = X.presheaf.map (homOfLE (hVU i)).op t
      have hi : (Sigma.ι F i).app U s = (Sigma.ι F i).app U t := congrFun hst i
      rw [← h_app_eq i s, ← h_app_eq i t, hi]
    · intro tuple
      let sf : ∀ i : Fin m, X.presheaf.obj (op (V i)) :=
        fun i => ((Sigma.ι F i).appIso (Sigma.ι F i ⁻¹ᵁ U)).inv (tuple i)
      have hcompat : TopCat.Presheaf.IsCompatible X.presheaf V sf := by
        intro i j
        by_cases hij : i = j
        · subst hij; rfl
        · have hbot : V i ⊓ V j = ⊥ := hdisj i j hij
          have _ : Subsingleton (X.presheaf.obj (op (V i ⊓ V j))) := by
            rw [hbot]
            exact CommRingCat.subsingleton_of_isTerminal X.sheaf.isTerminalOfEmpty
          exact Subsingleton.elim _ _
      obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' V U (fun i => homOfLE (hVU i)) hcover
        sf hcompat
      refine ⟨s, funext fun i => ?_⟩
      apply (ConcreteCategory.bijective_of_isIso
        ((Sigma.ι F i).appIso (Sigma.ι F i ⁻¹ᵁ U)).inv).1
      rw [h_app_eq i s]
      exact hs i
  have _ : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map ψ) :=
    isIso_of_reflects_iso _ (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  exact isIso_of_reflects_iso ψ (SheafOfModules.toSheaf X.ringCatSheaf)

section SpecialFibreNormalizationIso

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- Each component `M.graph.C v` is normal. -/
lemma isNormal_component (M : SemistableModel p L H) (v : M.graph.V) :
    IsNormal (M.graph.C v).toScheme := by
  have _ : IsNormal (Spec (.of (residueAlgCl L))) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed (residueAlgCl L))
  exact isNormal_of_smooth (M.graph.C v).str

/-- The coproduct `∐_v C_v` of the components is normal. -/
lemma isNormal_componentsCoprod (M : SemistableModel p L H) :
    IsNormal (∐ fun v : M.graph.V => (M.graph.C v).toScheme) := by
  let F : M.graph.V → Scheme.{u} := fun v => (M.graph.C v).toScheme
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨⟨v, y⟩, rfl⟩ := (sigmaMk F).surjective x
    rw [sigmaMk_mk]
    have _ : IsNormal (M.graph.C v).toScheme := isNormal_component M v
    have _ : IsDomain ((F v).presheaf.stalk y) := IsNormal.stalk_isDomain y
    let e : (∐ F : Scheme.{u}).presheaf.stalk (Sigma.ι F v y) ≃+*
        (F v).presheaf.stalk y :=
      (asIso ((Sigma.ι F v).stalkMap y)).commRingCatIsoToRingEquiv
    exact e.toMulEquiv.isDomain ((F v).presheaf.stalk y)
  · obtain ⟨⟨v, y⟩, rfl⟩ := (sigmaMk F).surjective x
    rw [sigmaMk_mk]
    have _ : IsNormal (M.graph.C v).toScheme := isNormal_component M v
    have _ : IsIntegrallyClosed ((F v).presheaf.stalk y) := IsNormal.stalk_normal y
    let e : (∐ F : Scheme.{u}).presheaf.stalk (Sigma.ι F v y) ≃+*
        (F v).presheaf.stalk y :=
      (asIso ((Sigma.ι F v).stalkMap y)).commRingCatIsoToRingEquiv
    exact IsIntegrallyClosed.of_equiv e.symm

/-- The topological Krull dimension of `∐_v C_v` is `1`. -/
lemma topologicalKrullDim_componentsCoprod_eq_one (M : SemistableModel p L H) :
    topologicalKrullDim (∐ fun v : M.graph.V => (M.graph.C v).toScheme : Scheme.{u}) = 1 := by
  let F : M.graph.V → Scheme.{u} := fun v => (M.graph.C v).toScheme
  have hneV : Nonempty M.graph.V := (dualGraph_isConnected M).1
  rw [← IsHomeomorph.topologicalKrullDim_eq _ (sigmaMk F).isHomeomorph]
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  have hpt : ∀ q : Σ v : M.graph.V, F v,
      TopologicalSpace.localKrullDim (Σ v : M.graph.V, F v) q = 1 := by
    intro ⟨v, y⟩
    have h1 : TopologicalSpace.localKrullDim (Σ w : M.graph.V, F w) ⟨v, y⟩ =
        TopologicalSpace.localKrullDim (F v) y := by
      rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim,
        ← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
      exact (Topology.IsOpenEmbedding.sigmaMk (σ := fun w : M.graph.V => (F w : Type u))).topologicalKrullDimAt_eq y
    have h2 : TopologicalSpace.localKrullDim (F v) y = 1 := by
      rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
      have hpre : (M.graph.C v).str ⁻¹' {(M.graph.C v).str y} = (Set.univ : Set (F v)) := by
        ext z; exact ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
      let e : (M.graph.C v).str.fiber ((M.graph.C v).str y) ≃ₜ F v :=
        ((M.graph.C v).str.fiberHomeo _).trans
          ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ (F v)))
      have he : e ((M.graph.C v).str.asFiber y) = y :=
        (M.graph.C v).str.fiberι_asFiber y
      rw [← he, ← topologicalKrullDimAt_eq_of_homeomorph e _]
      exact fiberDimensionAt_eq_of_smoothOfRelativeDimension (M.graph.C v).str 1 y
    exact h1.trans h2
  obtain ⟨v₀⟩ := hneV
  have _ : IsIntegral (M.graph.C v₀).toScheme := SimplyBranched.smoothCurve_isIntegral (M.graph.C v₀)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty (F v₀))
  have _ : Nonempty (Σ v : M.graph.V, F v) := ⟨⟨v₀, y₀⟩⟩
  simp [hpt]

/-- The special fibre `M.specialFibre` has topological Krull dimension `1`. -/
lemma topologicalKrullDim_specialFibre_eq_one (M : SemistableModel p L H) :
    topologicalKrullDim M.specialFibre = 1 := by
  let F : M.graph.V → Scheme.{u} := fun v => (M.graph.C v).toScheme
  let ν : (∐ F) ⟶ M.specialFibre := Limits.Sigma.desc M.norm.ν_v
  have _ : IsFinite ν := M.norm.ν_finite
  have _ : IsIntegralHom ν := inferInstance
  have hle1 : topologicalKrullDim (∐ F : Scheme.{u}) ≤ topologicalKrullDim M.specialFibre :=
    Topology.topologicalKrullDim_le_of_continuous_of_specializes_injective ν.base ν.continuous
      (fun _ _ h hi => eq_of_specializes_of_base_eq_of_isIntegralHom ν h hi)
  have hle2 : topologicalKrullDim M.specialFibre ≤ topologicalKrullDim (∐ F : Scheme.{u}) :=
    Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      ν.base ν.continuous M.norm.ν_surj.surj (Or.inl ν.isClosedMap.specializingMap)
  exact (le_antisymm hle2 hle1).trans (topologicalKrullDim_componentsCoprod_eq_one M)

/-- Generic points of a smooth curve `C_v` are not closed. -/
lemma genericPoint_not_isClosed_component (M : SemistableModel p L H) (v : M.graph.V) :
    ¬ IsClosed ({genericPoint (M.graph.C v).toScheme} : Set (M.graph.C v).toScheme) := by
  have _ : IsIntegral (M.graph.C v).toScheme := SimplyBranched.smoothCurve_isIntegral (M.graph.C v)
  intro hcl
  have huniv : ({genericPoint (M.graph.C v).toScheme} : Set (M.graph.C v).toScheme) = Set.univ := by
    rw [← hcl.closure_eq]
    exact genericPoint_spec (M.graph.C v).toScheme
  have _ : Subsingleton (M.graph.C v).toScheme := by
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ ({genericPoint (M.graph.C v).toScheme} : Set _) := huniv.symm ▸ Set.mem_univ x
    have hy : y ∈ ({genericPoint (M.graph.C v).toScheme} : Set _) := huniv.symm ▸ Set.mem_univ y
    exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  have hdim0 : topologicalKrullDim (M.graph.C v).toScheme ≤ 0 :=
    topologicalKrullDim_zero_of_discreteTopology (M.graph.C v).toScheme
  have hdim1 := smoothCurve_topologicalKrullDim_eq_one (M.graph.C v)
  rw [hdim1] at hdim0
  norm_num at hdim0

/-- The normalization morphism `ν : ∐_v C_v ⟶ X₀` is birational. -/
lemma isBirational_normalizationDesc (M : SemistableModel p L H) :
    IsBirational (Limits.Sigma.desc M.norm.ν_v) := by
  let F : M.graph.V → Scheme.{u} := fun v => (M.graph.C v).toScheme
  let ν : (∐ F) ⟶ M.specialFibre := Limits.Sigma.desc M.norm.ν_v
  have _ : IsFinite ν := M.norm.ν_finite
  have _ : IsIntegralHom ν := inferInstance
  have hν_mk : ∀ (v : M.graph.V) (y : F v), ν.base (Sigma.ι F v y) = (M.norm.ν_v v).base y := by
    intro v y
    rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_comp_desc]
  have hgen_comp : ∀ z ∈ genericPoints (∐ F : Scheme.{u}),
      ∃ v : M.graph.V, z = Sigma.ι F v (genericPoint (F v)) := by
    intro z hz
    let q := (sigmaMk F).symm z
    have hqz : Sigma.ι F q.1 q.2 = z := by
      rw [← sigmaMk_mk]; exact (sigmaMk F).apply_symm_apply z
    have _ : IsIntegral (M.graph.C q.1).toScheme :=
      SimplyBranched.smoothCurve_isIntegral (M.graph.C q.1)
    have hsp : genericPoint (F q.1) ⤳ q.2 :=
      (genericPoint_spec (F q.1)).specializes (Set.mem_univ q.2)
    have hsp' : Sigma.ι F q.1 (genericPoint (F q.1)) ⤳ z := by
      rw [← hqz]; exact hsp.map (Sigma.ι F q.1).continuous
    have heq : Sigma.ι F q.1 (genericPoint (F q.1)) = z :=
      (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq z).mp hz _ hsp'
    exact ⟨q.1, heq.symm⟩
  have hgen_not_node : ∀ z ∈ genericPoints (∐ F : Scheme.{u}),
      ∀ e : M.graph.E, ν.base z ≠ (M.norm.nodeIso e).1 := by
    intro z hz e heq
    obtain ⟨v, rfl⟩ := hgen_comp z hz
    have hclX : IsClosed ({ν.base (Sigma.ι F v (genericPoint (F v)))} : Set M.specialFibre) := by
      rw [heq]; exact node_isClosed M e
    have _ : IsClosedImmersion (Sigma.ι F v) := isClosedImmersion_sigmaι F v
    have _ : IsIntegralHom (M.norm.ν_v v) := by
      rw [← Limits.Sigma.ι_comp_desc M.norm.ν_v v]; infer_instance
    rw [hν_mk] at hclX
    exact genericPoint_not_isClosed_component M v
      (isClosed_singleton_of_isIntegralHom (M.norm.ν_v v) _ hclX)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    rw [TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq]
    intro y hy
    obtain ⟨w, hw⟩ := M.norm.ν_surj.surj y
    have hmem_cl : ν.base z ∈ closure ({y} : Set M.specialFibre) :=
      hy.mem_closed isClosed_closure (subset_closure (Set.mem_singleton y))
    have hcl_img : closure ({y} : Set M.specialFibre) = ν.base '' closure ({w} : Set (∐ F : _)) := by
      have hcl_closed : IsClosed (ν.base '' closure ({w} : Set (∐ F : _))) :=
        ν.isClosedMap _ isClosed_closure
      refine le_antisymm ?_ ?_
      · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨w, subset_closure rfl, hw⟩) hcl_closed
      · rw [← hw, ← Set.image_singleton]
        exact image_closure_subset_closure_image ν.continuous
    rw [hcl_img] at hmem_cl
    obtain ⟨u, hu_cl, hu_eq⟩ := hmem_cl
    have hu_sp : w ⤳ u := specializes_iff_mem_closure.mpr hu_cl
    obtain ⟨⟨q₀, _, huniq⟩, _⟩ := M.norm.ν_smooth_iso (ν.base z) (hgen_not_node z hz)
    let qz := (sigmaMk F).symm z
    let qu := (sigmaMk F).symm u
    have hqz : Sigma.ι F qz.1 qz.2 = z := by
      rw [← sigmaMk_mk]; exact (sigmaMk F).apply_symm_apply z
    have hqu : Sigma.ι F qu.1 qu.2 = u := by
      rw [← sigmaMk_mk]; exact (sigmaMk F).apply_symm_apply u
    have hz_val : (M.norm.ν_v qz.1).base qz.2 = ν.base z := by rw [← hν_mk, hqz]
    have hu_val : (M.norm.ν_v qu.1).base qu.2 = ν.base z := by rw [← hν_mk, hqu, hu_eq]
    have hq_eq : qu = qz := (huniq qu hu_val).trans (huniq qz hz_val).symm
    have huz : u = z := by rw [← hqu, hq_eq, hqz]
    rw [huz] at hu_sp
    have hwz : w = z :=
      (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq z).mp hz w hu_sp
    rw [← hw, hwz]
  · intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨⟨q₀, _, huniq⟩, _⟩ := M.norm.ν_smooth_iso (ν.base z₁) (hgen_not_node z₁ hz₁)
    let q₁ := (sigmaMk F).symm z₁
    let q₂ := (sigmaMk F).symm z₂
    have hq₁ : Sigma.ι F q₁.1 q₁.2 = z₁ := by
      rw [← sigmaMk_mk]; exact (sigmaMk F).apply_symm_apply z₁
    have hq₂ : Sigma.ι F q₂.1 q₂.2 = z₂ := by
      rw [← sigmaMk_mk]; exact (sigmaMk F).apply_symm_apply z₂
    have h1 : (M.norm.ν_v q₁.1).base q₁.2 = ν.base z₁ := by rw [← hν_mk, hq₁]
    have h2 : (M.norm.ν_v q₂.1).base q₂.2 = ν.base z₁ := by rw [← hν_mk, hq₂, hEq]
    have hq12 : q₁ = q₂ := (huniq q₁ h1).trans (huniq q₂ h2).symm
    rw [← hq₁, hq12, hq₂]
  · intro η hη
    obtain ⟨w, hw⟩ := M.norm.ν_surj.surj η
    let q := (sigmaMk F).symm w
    have hqw : Sigma.ι F q.1 q.2 = w := by
      rw [← sigmaMk_mk]; exact (sigmaMk F).apply_symm_apply w
    have _ : IsIntegral (M.graph.C q.1).toScheme :=
      SimplyBranched.smoothCurve_isIntegral (M.graph.C q.1)
    let ξ : (∐ F : Scheme.{u}) := Sigma.ι F q.1 (genericPoint (F q.1))
    have hξ_gen : ξ ∈ genericPoints (∐ F : Scheme.{u}) := by
      rw [TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq]
      intro u hu
      have hopen : IsOpen (Sigma.ι F q.1).opensRange.carrier := (Sigma.ι F q.1).opensRange.isOpen
      have hu_mem : u ∈ (Sigma.ι F q.1).opensRange :=
        hu.mem_open hopen ⟨genericPoint (F q.1), rfl⟩
      obtain ⟨y, rfl⟩ := hu_mem
      have hy_sp : y ⤳ genericPoint (F q.1) :=
        ((Sigma.ι F q.1).isOpenEmbedding.isInducing.specializes_iff).mp hu
      have hy_eq : y = genericPoint (F q.1) :=
        (hy_sp.antisymm ((genericPoint_spec (F q.1)).specializes (Set.mem_univ y))).eq
      rw [hy_eq]
    have hξw : ξ ⤳ w := by
      rw [← hqw]
      exact ((genericPoint_spec (F q.1)).specializes (Set.mem_univ q.2)).map
        (Sigma.ι F q.1).continuous
    have hνξ : ν.base ξ = η :=
      (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq η).mp hη (ν.base ξ)
        (hw ▸ hξw.map ν.continuous)
    exact ⟨ξ, hξ_gen, hνξ⟩
  · intro z hz
    obtain ⟨_, hiso⟩ := M.norm.ν_smooth_iso (ν.base z) (hgen_not_node z hz)
    let q := (sigmaMk F).symm z
    have hqz : Sigma.ι F q.1 q.2 = z := by
      rw [← sigmaMk_mk]; exact (sigmaMk F).apply_symm_apply z
    have hval : (M.norm.ν_v q.1).base q.2 = ν.base z := by rw [← hν_mk, hqz]
    have h := hiso q hval
    rwa [hqz] at h

/-- Identification of the canonical normalization `X₀.normalizationScheme` with `∐_v C_v`
over `X₀`. -/
lemma exists_normalizationScheme_iso_components (M : SemistableModel p L H) :
    let hX₀ := finite_irreducibleComponents_of_locallyOfFiniteType (residueAlgCl L)
      (specialFibreStr M)
    ∃ e : M.specialFibre.normalizationScheme hX₀ ≅
        (∐ fun v : M.graph.V => (M.graph.C v).toScheme),
      e.hom ≫ Limits.Sigma.desc M.norm.ν_v = M.specialFibre.normalization hX₀ := by
  intro hX₀
  let F : M.graph.V → Scheme.{u} := fun v => (M.graph.C v).toScheme
  let ν : (∐ F) ⟶ M.specialFibre := Limits.Sigma.desc M.norm.ν_v
  have _ : IsFinite ν := M.norm.ν_finite
  have _ : IsIntegralHom ν := inferInstance
  have _ : IsNormal (∐ F : Scheme.{u}) := isNormal_componentsCoprod M
  have _ : LocallyOfFiniteType (specialFibreStr M) := inferInstance
  have _ : IsLocallyNoetherian M.specialFibre :=
    LocallyOfFiniteType.isLocallyNoetherian (specialFibreStr M)
  have _ : IsLocallyNoetherian (∐ F : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian (ν ≫ specialFibreStr M)
  have hcomp : ∀ U : M.specialFibre.Opens, IsCompact (U : Set M.specialFibre) →
      (irreducibleComponents (ν ⁻¹ᵁ U)).Finite := fun U hU =>
    finite_irreducibleComponents_of_isCompact (∐ F : Scheme.{u}) (ν ⁻¹ᵁ U)
      (QuasiCompact.isCompact_preimage (f := ν) (U : Set M.specialFibre) U.2 hU)
  obtain ⟨hX', g, e0, hg, he0⟩ :=
    exists_normalizationFactorization_of_isIntegralHom_of_isBirational hX₀ ν hcomp
      (isBirational_normalizationDesc M)
  have _ : IsIso (Scheme.normalization (∐ F : Scheme.{u}) hX') :=
    (Scheme.isIso_normalization_iff_isNormal (∐ F : Scheme.{u}) hX').mpr inferInstance
  refine ⟨e0 ≪≫ asIso (Scheme.normalization (∐ F : Scheme.{u}) hX'), ?_⟩
  change (e0.hom ≫ Scheme.normalization (∐ F : Scheme.{u}) hX') ≫ ν = _
  rw [he0, hg]

private lemma rightDerived_additive {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.rightDerived n).Additive where
  map_add {X Y} f g := by
    let P := InjectiveResolution.of X
    let Q := InjectiveResolution.of Y
    let φ₁ := InjectiveResolution.desc f Q P
    let φ₂ := InjectiveResolution.desc g Q P
    have h₁ : P.ι ≫ φ₁ = (CochainComplex.single₀ C).map f ≫ Q.ι := InjectiveResolution.desc_commutes f Q P
    have h₂ : P.ι ≫ φ₂ = (CochainComplex.single₀ C).map g ≫ Q.ι := InjectiveResolution.desc_commutes g Q P
    have h₁₂ : P.ι ≫ (φ₁ + φ₂) = (CochainComplex.single₀ C).map (f + g) ≫ Q.ι := by
      rw [Preadditive.comp_add, h₁, h₂, Functor.map_add, Preadditive.add_comp]
    rw [Functor.rightDerived_map_eq F n (f + g) (φ₁ + φ₂) h₁₂,
      Functor.rightDerived_map_eq F n f φ₁ h₁,
      Functor.rightDerived_map_eq F n g φ₂ h₂,
      Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

private lemma comp_additive {C D E : Type*} [Category C] [Category D] [Category E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    (F : C ⥤ D) (G : D ⥤ E) (hF : F.Additive) (hG : G.Additive) : (F ⋙ G).Additive where
  map_add {_ _} f g := (congrArg G.map (hF.map_add (f := f) (g := g))).trans hG.map_add

/-- The Euler characteristic of `∐_v C_v` is the sum of the Euler characteristics of the `C_v`. -/
lemma eulerSum_components_eq_sum (M : SemistableModel p L H) :
    eulerSum (residueAlgCl L) (Limits.Sigma.desc fun v : M.graph.V => (M.graph.C v).str)
        (SheafOfModules.unit (∐ fun v : M.graph.V => (M.graph.C v).toScheme).ringCatSheaf) =
      ∑ v : M.graph.V,
        eulerSum (residueAlgCl L) (M.graph.C v).str
          (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) := by
  let k := residueAlgCl L
  let eV : M.graph.V ≃ Fin (Fintype.card M.graph.V) := Fintype.equivFin M.graph.V
  let F : M.graph.V → Scheme.{u} := fun v => (M.graph.C v).toScheme
  let F' : Fin (Fintype.card M.graph.V) → Scheme.{u} := F ∘ eV.symm
  let fX : (∐ F : Scheme.{u}) ⟶ Spec (.of k) := Limits.Sigma.desc fun v => (M.graph.C v).str
  let fX' : (∐ F' : Scheme.{u}) ⟶ Spec (.of k) :=
    Limits.Sigma.desc fun i => (M.graph.C (eV.symm i)).str
  let reidx : (∐ F' : Scheme.{u}) ≅ (∐ F : Scheme.{u}) :=
    Limits.Sigma.reindex eV.symm F
  have hreidx_str : reidx.hom ≫ fX = fX' := by
    apply Limits.Sigma.hom_ext
    intro i
    dsimp only [reidx, fX, fX', F']
    rw [Limits.Sigma.ι_reindex_hom_assoc, Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc]
  have hdimF : topologicalKrullDim (∐ F : Scheme.{u}) ≤ 1 :=
    (topologicalKrullDim_componentsCoprod_eq_one M).le
  have _ : IsProper fX := by
    let ν : (∐ F : Scheme.{u}) ⟶ M.specialFibre := Limits.Sigma.desc M.norm.ν_v
    have hνf : ν ≫ specialFibreStr M = fX := by
      apply Limits.Sigma.hom_ext; intro v
      rw [Limits.Sigma.ι_comp_desc_assoc, M.norm.ν_v_over, Limits.Sigma.ι_comp_desc]
    have _ : IsFinite ν := M.norm.ν_finite
    have _ : IsProper M.model.str := M.model.proper
    rw [← hνf]; infer_instance
  have _ : IsProper fX' := by rw [← hreidx_str]; infer_instance
  have hreidx_finrank : ∀ n : ℕ,
      Module.finrank k (cohomologyOverField k fX (SheafOfModules.unit (∐ F : _).ringCatSheaf) n) =
        Module.finrank k
          (cohomologyOverField k fX' (SheafOfModules.unit (∐ F' : _).ringCatSheaf) n) := by
    intro n
    have h1 := finrank_cohomologyOverField_pushforward_of_isAffineHom k reidx.hom fX
      (SheafOfModules.unit (∐ F' : _).ringCatSheaf) n
    rw [hreidx_str] at h1
    have _ : IsIso (SheafOfModules.unitToPushforwardObjUnit reidx.hom.toRingCatSheafHom) :=
      isIso_unitToPushforwardObjUnit_of_iso reidx
    have h2 : Module.finrank k
        (cohomologyOverField k fX (SheafOfModules.unit (∐ F : _).ringCatSheaf) n) =
        Module.finrank k
          (cohomologyOverField k fX
            ((Scheme.Modules.pushforward reidx.hom).obj (SheafOfModules.unit (∐ F' : _).ringCatSheaf)) n) :=
      ((ModuleCat.restrictScalars
        ((Scheme.ΓSpecIso (.of k)).inv ≫ fX.appLE ⊤ ⊤ (by simp)).hom).mapIso
          (((SheafOfModules.evaluation (∐ F : _).ringCatSheaf (op ⊤)).rightDerived n).mapIso
            (asIso (SheafOfModules.unitToPushforwardObjUnit reidx.hom.toRingCatSheafHom)))).toLinearEquiv.finrank_eq
    exact h2.trans h1.symm
  let G : Fin (Fintype.card M.graph.V) → SheafOfModules (∐ F' : Scheme.{u}).ringCatSheaf := fun i =>
    (SheafOfModules.pushforward (Sigma.ι F' i).toRingCatSheafHom).obj
      (SheafOfModules.unit (F' i).ringCatSheaf)
  have _ : IsIso (biproduct.lift fun i : Fin (Fintype.card M.graph.V) =>
      SheafOfModules.unitToPushforwardObjUnit (Sigma.ι F' i).toRingCatSheafHom) :=
    isIso_unitToBiproductPushforward_sigma F'
  let eMod : SheafOfModules.unit (∐ F' : Scheme.{u}).ringCatSheaf ≅ ⨁ G :=
    asIso (biproduct.lift fun i : Fin (Fintype.card M.graph.V) =>
      SheafOfModules.unitToPushforwardObjUnit (Sigma.ι F' i).toRingCatSheafHom)
  have hcl_F' : ∀ i : Fin (Fintype.card M.graph.V), IsClosedImmersion (Sigma.ι F' i) := fun i => by
    have hEq : Sigma.ι F' i = Sigma.ι F (eV.symm i) ≫ reidx.inv :=
      (Iso.eq_comp_inv reidx).mpr (Limits.Sigma.ι_reindex_hom eV.symm F i)
    have _ : IsClosedImmersion (Sigma.ι F (eV.symm i)) := isClosedImmersion_sigmaι F (eV.symm i)
    rw [hEq]
    infer_instance
  have hfin_n : ∀ n : ℕ,
      Module.finrank k (cohomologyOverField k fX (SheafOfModules.unit (∐ F : _).ringCatSheaf) n) =
        ∑ v : M.graph.V,
          Module.finrank k
            (cohomologyOverField k (M.graph.C v).str
              (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) n) := by
    intro n
    rw [hreidx_finrank n]
    let Hfun : SheafOfModules (∐ F' : Scheme.{u}).ringCatSheaf ⥤ ModuleCat.{u} k :=
      (SheafOfModules.evaluation (∐ F' : Scheme.{u}).ringCatSheaf (op ⊤)).rightDerived n ⋙
        ModuleCat.restrictScalars
          ((Scheme.ΓSpecIso (.of k)).inv ≫ fX'.appLE ⊤ ⊤ (by simp)).hom
    have _ : (SheafOfModules.evaluation (∐ F' : Scheme.{u}).ringCatSheaf (op ⊤)).Additive :=
      ⟨fun {_ _ _ _} => rfl⟩
    have _ : Hfun.Additive := comp_additive _ _ (rightDerived_additive _ n) ⟨fun {_ _ _ _} => rfl⟩
    have hcomp_iso : Hfun.obj (SheafOfModules.unit (∐ F' : Scheme.{u}).ringCatSheaf) ≅
        ModuleCat.of k (∀ i : Fin (Fintype.card M.graph.V), Hfun.obj (G i)) :=
      Hfun.mapIso eMod ≪≫ Hfun.mapBiproduct G ≪≫
        ModuleCat.biproductIsoPi (fun i => Hfun.obj (G i))
    have _ : ∀ i : Fin (Fintype.card M.graph.V),
        FiniteDimensional k (Hfun.obj (G i)) := fun i => by
      have _ : IsClosedImmersion (Sigma.ι F' i) := hcl_F' i
      have hstr_i : Sigma.ι F' i ≫ fX' = (M.graph.C (eV.symm i)).str :=
        Limits.Sigma.ι_comp_desc _ i
      have _ : (SheafOfModules.unit (F' i).ringCatSheaf).IsQuasicoherent :=
        Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
      have hfd : FiniteDimensional k
          (cohomologyOverField k (Sigma.ι F' i ≫ fX')
            (SheafOfModules.unit (F' i).ringCatSheaf) n) := by
        rw [hstr_i]
        dsimp only [F', F, Function.comp_apply]
        have _ : (SheafOfModules.unit (M.graph.C (eV.symm i)).toScheme.ringCatSheaf).IsCoherent :=
          Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (M.graph.C (eV.symm i)).str
        exact finiteDimensional_cohomologyOverField_of_isProper k (M.graph.C (eV.symm i)).str _ n
      exact finiteDimensional_cohomologyOverField_pushforward_of_isAffineHom k
        (Sigma.ι F' i) fX' (SheafOfModules.unit (F' i).ringCatSheaf) n hfd
    have hstep : Module.finrank k
        (cohomologyOverField k fX' (SheafOfModules.unit (∐ F' : _).ringCatSheaf) n) =
        ∑ i : Fin (Fintype.card M.graph.V), Module.finrank k (Hfun.obj (G i)) := by
      change Module.finrank k (Hfun.obj (SheafOfModules.unit (∐ F' : _).ringCatSheaf)) = _
      rw [hcomp_iso.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    rw [hstep, ← eV.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have _ : IsClosedImmersion (Sigma.ι F' i) := hcl_F' i
    have hstr_i : Sigma.ι F' i ≫ fX' = (M.graph.C (eV.symm i)).str :=
      Limits.Sigma.ι_comp_desc _ i
    have _ : (SheafOfModules.unit (F' i).ringCatSheaf).IsQuasicoherent :=
      Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
    have haff := finrank_cohomologyOverField_pushforward_of_isAffineHom k (Sigma.ι F' i) fX'
      (SheafOfModules.unit (F' i).ringCatSheaf) n
    rw [hstr_i] at haff
    exact haff.symm
  have hvanF : ∀ m, 2 ≤ m →
      IsZero (cohomologyOverField k fX (SheafOfModules.unit (∐ F : _).ringCatSheaf) m) :=
    fun m hm => isZero_cohomologyOverField_two_le k fX hdimF _ m hm
  have hvanC : ∀ (v : M.graph.V) (m : ℕ), 2 ≤ m →
      IsZero (cohomologyOverField k (M.graph.C v).str
        (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) m) := fun v m hm =>
    isZero_cohomologyOverField_two_le k (M.graph.C v).str
      (smoothCurve_topologicalKrullDim_eq_one (M.graph.C v)).le _ m hm
  change ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k (cohomologyOverField k fX (SheafOfModules.unit (∐ F : _).ringCatSheaf) n) : ℤ) =
    ∑ v : M.graph.V, ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k (cohomologyOverField k (M.graph.C v).str
        (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) n) : ℤ)
  rw [finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k fX _ hvanF]
  have hterm : ∀ v : M.graph.V,
      (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
        (Module.finrank k (cohomologyOverField k (M.graph.C v).str
          (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) n) : ℤ)) =
      (Module.finrank k (cohomologyOverField k (M.graph.C v).str
          (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) 0) : ℤ) -
      (Module.finrank k (cohomologyOverField k (M.graph.C v).str
          (SheafOfModules.unit (M.graph.C v).toScheme.ringCatSheaf) 1) : ℤ) := fun v =>
    finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k (M.graph.C v).str _ (hvanC v)
  simp_rw [hterm, hfin_n 0, hfin_n 1, Nat.cast_sum, Finset.sum_sub_distrib]

end SpecialFibreNormalizationIso

end SimplyBranched.Conductors.DDMM
