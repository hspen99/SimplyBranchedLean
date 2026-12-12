/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.FixedSource.CurveFoundations
public import SimplyBranched.FixedSource.GrassmannianDuality
public import SimplyBranched.FixedSource.IncidenceVariety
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

/-! ## Lefschetz pencil existence: generic étaleness and hyperplane section selection -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry Grassmannian Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections Stacks.Ample
open scoped TensorProduct

private theorem isDomain_sections_of_isIntegral {X : Scheme} [IsIntegral X]
    (U : X.Opens) (hU : (U : Set X).Nonempty) : IsDomain Γ(X, U) := by
  have _ : Nonempty U := hU.to_subtype
  exact IsIntegral.component_integral U

universe u

namespace SimplyBranched

section LefschetzPencilExistence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

private theorem pointsOfHom_toProjectiveSpaceAtUniverse {X : Scheme.{u}} {n : ℕ}
    {L : X.Modules} [IsInvertibleModule X L] (s : Fin (n + 1) → Γ(L, ⊤))
    (hs : GeneratesStalks s) :
    pointsOfHom (toProjectiveSpaceAtUniverse s hs) =
      Quotient.mk (setoid X n) ⟨L, inferInstance, s, hs⟩ :=
  @Quotient.sound _ (setoid X n) _ _
    (isomorphic_tautological_of_isPinned (ι_toProjectiveSpaceAtUniverse s hs))

private theorem pullbackGlobalSections_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (r : Γ(Y, ⊤)) (u : Γ(M, ⊤)) :
    pullbackGlobalSections f M (r • u) = f.appTop r • pullbackGlobalSections f M u := by
  rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection,
    ← Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top f M (r • u),
    pullbackSectionHom_smul,
    Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top f M u,
    ← Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection,
    SimplyBranched.Padic.appLE_top_top_eq]

private theorem pullbackSectionHom_resT {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    {U : Y.Opens} (hU : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) (t : Γ(M, ⊤)) :
    pullbackSectionHom f M U ⊤ hU (resT U t) = pullbackGlobalSections f M t := by
  have htop : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := le_top.trans_eq (by simp)
  rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection,
    ← Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top f M t,
    ← pullbackSectionHom_map f M ⊤ U le_top ⊤ hU htop t]
  rfl

/-- If the geometric fibre projection `geomFibreProj π.toHom gp` is étale, then `π` is étale at `gp`. -/
theorem isEtaleAtGeomPoint_of_etaleProj {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (gp : GeomPoint D.toScheme)
    (het : Etale (geomFibreProj π.toHom gp)) :
    π.isEtaleAtGeomPoint gp := by
  classical
  let F := geomFibre π.toHom gp
  let fF := geomFibreProj π.toHom gp
  have _ : IsFinite π.toHom := π.finite
  have _ : IsFinite fF := by dsimp [fF, geomFibreProj]; infer_instance
  have _ : IsAffine F := isAffine_of_isAffineHom fF
  let _ := geomFibreSectionsAlgebra π.toHom gp
  let B := Γ(F, ⊤)
  have het_top : fF.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale) fF het
  let eK : CommRingCat.of gp.field ≅ Γ(Spec (.of gp.field), ⊤) := (Scheme.ΓSpecIso (.of gp.field)).symm
  have het_alg_hom : (algebraMap gp.field B).Etale := by
    have hcomp : algebraMap gp.field B = (eK.hom ≫ fF.appTop).hom := rfl
    rw [hcomp, CommRingCat.hom_comp, RingHom.Etale.respectsIso.cancel_left_isIso]
    exact het_top
  have _ : Algebra.Etale gp.field B := RingHom.etale_algebraMap.mp het_alg_hom
  have _ : IsAlgClosed gp.field := gp.algClosed
  have _ : IsSepClosed gp.field := inferInstance
  let ePi : B ≃ₐ[gp.field] (PrimeSpectrum B → gp.field) :=
    Algebra.FormallyEtale.equivPiOfIsSepClosed gp.field B
  intro x
  let _ := geomFibreStalkAlgebra π.toHom gp x
  change Module.finrank gp.field (F.presheaf.stalk x) = 1
  let p := (isAffineOpen_top F).primeIdealOf ⟨x, trivial⟩
  let _ : Algebra B (F.presheaf.stalk x) := F.presheaf.algebra_section_stalk (U := ⊤) ⟨x, trivial⟩
  have _ : IsScalarTower gp.field B (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsLocalization.AtPrime (F.presheaf.stalk x) p.asIdeal :=
    (isAffineOpen_top F).isLocalization_stalk ⟨x, trivial⟩
  let e1 : F.presheaf.stalk x ≃ₐ[gp.field] Localization.AtPrime p.asIdeal :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl (F.presheaf.stalk x)
      (Localization.AtPrime p.asIdeal)).restrictScalars gp.field
  let q := p.comap ePi.symm.toRingHom
  let e2 : Localization.AtPrime p.asIdeal ≃ₐ[gp.field] Localization.AtPrime q.asIdeal :=
    { toRingEquiv := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime q.asIdeal) (M := p.asIdeal.primeCompl) (T := q.asIdeal.primeCompl)
        ePi.toRingEquiv
        (Submonoid.ext fun u => by
          rw [Submonoid.mem_map]
          constructor
          · rintro ⟨a, ha, rfl⟩ hmem
            change ePi.symm (ePi a) ∈ p.asIdeal at hmem
            rw [ePi.symm_apply_apply] at hmem
            exact ha hmem
          · intro hu
            exact ⟨ePi.symm u, hu, ePi.apply_symm_apply u⟩)
      commutes' := fun c => by
        rw [show ∀ (e : Localization.AtPrime p.asIdeal ≃+* Localization.AtPrime q.asIdeal) z,
            e.toFun z = e z from fun _ _ => rfl,
          IsScalarTower.algebraMap_apply gp.field B (Localization.AtPrime p.asIdeal),
          IsLocalization.ringEquivOfRingEquiv_eq, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply gp.field (PrimeSpectrum B → gp.field)] }
  have _ : IsArtinianRing B := isArtinian_of_tower gp.field inferInstance
  have _ : Finite (PrimeSpectrum B) := inferInstance
  let _ : Fintype (PrimeSpectrum B) := Fintype.ofFinite (PrimeSpectrum B)
  have hsum1 : (∑ i : PrimeSpectrum B, Pi.single i (1 : gp.field)) = 1 := by
    ext i; simp [Pi.single_apply]
  have hex : ∃ i₀ : PrimeSpectrum B, Pi.single i₀ (1 : gp.field) ∉ q.asIdeal := by
    by_contra hnone
    push Not at hnone
    exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hsum1 ▸ q.asIdeal.sum_mem fun i _ => hnone i))
  obtain ⟨i₀, hi₀⟩ := hex
  let ev : (PrimeSpectrum B → gp.field) →ₐ[gp.field] gp.field :=
    Pi.evalAlgHom gp.field (fun _ => gp.field) i₀
  have hev_unit : ∀ s ∈ q.asIdeal.primeCompl, IsUnit (ev s) := by
    intro s hs
    refine Ne.isUnit fun h0 => hs ?_
    have hmul : s * Pi.single i₀ (1 : gp.field) = 0 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simpa [ev] using h0
      · simp [hj]
    exact (q.isPrime.mem_or_mem (by rw [hmul]; exact q.asIdeal.zero_mem)).resolve_right hi₀
  let evLoc : Localization.AtPrime q.asIdeal →ₐ[gp.field] gp.field :=
    IsLocalization.liftAlgHom (M := q.asIdeal.primeCompl) (f := ev) fun s => hev_unit s.1 s.2
  have hev_bij : Function.Bijective evLoc := by
    refine ⟨(RingHom.injective_iff_ker_eq_bot evLoc.toRingHom).mpr (eq_bot_iff.mpr fun z hz => ?_),
      fun c => ⟨algebraMap gp.field (Localization.AtPrime q.asIdeal) c, evLoc.commutes c⟩⟩
    induction z using Localization.induction_on with
    | H a =>
      have hz' : evLoc (IsLocalization.mk' (Localization.AtPrime q.asIdeal) a.1 a.2) = 0 := by
        rw [← Localization.mk_eq_mk'_apply]
        exact hz
      have ha0 : a.1 i₀ = 0 := by
        simpa [evLoc, ev, IsLocalization.lift_mk'] using hz'
      have hmul : Pi.single i₀ (1 : gp.field) * a.1 = 0 := by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [ha0]
        · simp [hj]
      rw [Ideal.mem_bot, Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨Pi.single i₀ 1, hi₀⟩, hmul⟩
  let e3 : Localization.AtPrime q.asIdeal ≃ₐ[gp.field] gp.field :=
    AlgEquiv.ofBijective evLoc hev_bij
  exact ((e1.trans e2).trans e3).toLinearEquiv.finrank_eq.trans (Module.finrank_self gp.field)

set_option backward.isDefEq.respectTransparency false in
/-- If `π : CurveCover K C D` is unramified at every point in `π.toHom ⁻¹' {gp.toHom default}`,
then `geomFibreProj π.toHom gp` is étale (and hence `π.isEtaleAtGeomPoint gp`). -/
theorem etaleProj_of_forall_preimage_unramifiedAt {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) (gp : GeomPoint D.toScheme)
    (hunram : ∀ z ∈ π.toHom ⁻¹' {gp.toHom default}, UnramifiedAt π.toHom z) :
    Etale (geomFibreProj π.toHom gp) := by
  let y := gp.toHom default
  let U_unram : Set C.toScheme := { z | UnramifiedAt π.toHom z }
  have hU_open : IsOpen U_unram := AlgebraicGeometry.isOpen_setOf_unramifiedAt π.toHom
  have _ : IsFinite π.toHom := π.finite
  have _ : IsProper π.toHom := inferInstance
  let Z : Set D.toScheme := π.toHom.base '' U_unramᶜ
  have hZ_closed : IsClosed Z := π.toHom.isClosedMap _ hU_open.isClosed_compl
  have hy_not : y ∈ Zᶜ := by
    intro hyZ
    obtain ⟨z, hz_compl, hz_eq⟩ := hyZ
    exact hz_compl (hunram z hz_eq)
  obtain ⟨V, hV, hyV, hVZ⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨Zᶜ, hZ_closed.isOpen_compl⟩) hy_not
  have _ : IsAffineHom π.toHom := inferInstanceAs (IsAffineHom π.toHom)
  let U : C.toScheme.Opens := π.toHom ⁻¹ᵁ V
  have hU : IsAffineOpen U := hV.preimage π.toHom
  let R := Γ(D.toScheme, V)
  let A := Γ(C.toScheme, U)
  let _ : Algebra R A := (π.toHom.appLE V U le_rfl).hom.toAlgebra
  have hFormUnram : Algebra.FormallyUnramified R A := by
    rw [Algebra.formallyUnramified_iff_forall]
    intro q
    let zU : U := hU.isoSpec.inv q
    have hq_eq : hU.primeIdealOf zU = q := by
      dsimp [IsAffineOpen.primeIdealOf, zU]
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
      rfl
    have hz_unram : UnramifiedAt π.toHom zU.1 := by
      by_contra hnot
      have hmem : π.toHom.base zU.1 ∈ Z := ⟨zU.1, hnot, rfl⟩
      exact hVZ zU.2 hmem
    obtain ⟨Uu, hUu, hzu, Vu, hVu, eu, hu⟩ := hz_unram
    have hstalk : (π.toHom.stalkMap zU.1).hom.FormallyUnramified := by
      let _ : Algebra Γ(D.toScheme, Vu) Γ(C.toScheme, Uu) := (π.toHom.appLE Vu Uu eu).hom.toAlgebra
      have _ : Algebra.Unramified Γ(D.toScheme, Vu) Γ(C.toScheme, Uu) := hu
      rw [AlgebraicGeometry.formallyUnramified_stalkMap_iff Vu hVu Uu hUu eu hzu]
      exact Algebra.FormallyUnramified.comp Γ(D.toScheme, Vu) Γ(C.toScheme, Uu) _
    have hmem_loc :=
      (AlgebraicGeometry.formallyUnramified_stalkMap_iff V hV U hU le_rfl zU.2).mp hstalk
    change hU.primeIdealOf zU ∈ Algebra.unramifiedLocus R A at hmem_loc
    rw [hq_eq] at hmem_loc
    exact hmem_loc
  have hFlat_hom : (π.toHom.appLE V U le_rfl).hom.Flat :=
    HasRingHomProperty.appLE @Flat π.toHom π.flat ⟨V, hV⟩ ⟨U, hU⟩ le_rfl
  have _ : Module.Flat R A := RingHom.flat_algebraMap_iff.mpr hFlat_hom
  have _ : LocallyOfFinitePresentation π.toHom := by
    have _ : LocallyOfFinitePresentation (π.toHom ≫ D.str) := by
      rw [π.over]
      have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 _
      infer_instance
    have _ : LocallyOfFiniteType D.str := by
      have _ : Smooth D.str := SmoothOfRelativeDimension.smooth 1 _
      infer_instance
    exact locallyOfFinitePresentation_of_comp π.toHom D.str
  have hFP_hom : (π.toHom.appLE V U le_rfl).hom.FinitePresentation :=
    HasRingHomProperty.appLE @LocallyOfFinitePresentation π.toHom inferInstance ⟨V, hV⟩ ⟨U, hU⟩ le_rfl
  have _ : Algebra.FinitePresentation R A := RingHom.finitePresentation_algebraMap.mpr hFP_hom
  have _ : Algebra.EssFiniteType R A := inferInstance
  have _ : Algebra.FormallyEtale R A := Stacks.FormallyEtale.formallyEtale_of_flat
  have het_alg : Algebra.Etale R A := ⟨inferInstance, inferInstance⟩
  have het_hom : (π.toHom.appLE V U le_rfl).hom.Etale :=
    RingHom.etale_algebraMap.mpr het_alg
  have _ : IsAffine V.toScheme := hV
  have _ : IsAffine U.toScheme := hU
  have het_res : Etale (π.toHom ∣_ V) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
    have heq : (π.toHom ∣_ V).appTop =
        (Scheme.Opens.topIso V).hom ≫ π.toHom.appLE V U le_rfl ≫ (Scheme.Opens.topIso U).inv := by
      have hι_top : ∀ {Z : Scheme.{u}} (W : Z.Opens),
          W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv := by
        intro Z W
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
        exact congrArg (fun f : W.ι ''ᵁ ⊤ ⟶ W => Z.presheaf.map f.op) (Subsingleton.elim _ _)
      have hcomp1 := Scheme.Hom.appLE_comp_appLE (π.toHom ∣_ V) V.ι V ⊤ ⊤
        V.ι_preimage_self.ge le_top
      have hcomp1' : V.topIso.inv ≫ (π.toHom ∣_ V).appTop =
          ((π.toHom ∣_ V) ≫ V.ι).appLE V ⊤ (by
            rw [morphismRestrict_ι, Scheme.Hom.comp_preimage]
            exact (π.toHom ⁻¹ᵁ V).ι_preimage_self.ge) := by
        rw [← hι_top V, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        exact hcomp1
      have hcongr_fn : ∀ {A B : Scheme.{u}} {f₁ f₂ : A ⟶ B} (hf : f₁ = f₂)
          {W₁ : B.Opens} {W₂ : A.Opens} (e₁ : W₂ ≤ f₁ ⁻¹ᵁ W₁) (e₂ : W₂ ≤ f₂ ⁻¹ᵁ W₁),
          f₁.appLE W₁ W₂ e₁ = f₂.appLE W₁ W₂ e₂ := by
        rintro A B f₁ _ rfl W₁ W₂ e₁ e₂; rfl
      have hcongr : ((π.toHom ∣_ V) ≫ V.ι).appLE V ⊤ (by
            rw [morphismRestrict_ι, Scheme.Hom.comp_preimage]
            exact (π.toHom ⁻¹ᵁ V).ι_preimage_self.ge) =
          (U.ι ≫ π.toHom).appLE V ⊤ U.ι_preimage_self.ge :=
        hcongr_fn (morphismRestrict_ι π.toHom V) _ _
      have hcomp2 := Scheme.Hom.appLE_comp_appLE U.ι π.toHom V U ⊤ le_rfl U.ι_preimage_self.ge
      have htot : V.topIso.inv ≫ (π.toHom ∣_ V).appTop =
          π.toHom.appLE V U le_rfl ≫ U.topIso.inv := by
        rw [hcomp1', hcongr, ← hcomp2, hι_top U]
      exact (Iso.inv_comp_eq _).mp htot
    rw [heq, CommRingCat.hom_comp, RingHom.Etale.respectsIso.cancel_left_isIso,
      CommRingCat.hom_comp, RingHom.Etale.respectsIso.cancel_right_isIso]
    exact het_hom
  have hrange : Set.range gp.toHom.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default]
    exact ⟨⟨y, hyV⟩, rfl⟩
  let gpV : Spec (.of gp.field) ⟶ V.toScheme := IsOpenImmersion.lift V.ι gp.toHom hrange
  have hgpV : gpV ≫ V.ι = gp.toHom := IsOpenImmersion.lift_fac V.ι gp.toHom hrange
  have hpbV : IsPullback (pullback.fst (π.toHom ∣_ V) gpV) (pullback.snd (π.toHom ∣_ V) gpV)
      (π.toHom ∣_ V) gpV :=
    IsPullback.of_hasPullback _ _
  let eF : Limits.pullback (π.toHom ∣_ V) gpV ≅ geomFibre π.toHom gp :=
    { hom := pullback.lift (pullback.fst _ _ ≫ U.ι) (pullback.snd _ _) (by
        rw [Category.assoc, ← morphismRestrict_ι π.toHom V, ← Category.assoc,
          pullback.condition, Category.assoc, hgpV])
      inv := pullback.lift
        (IsOpenImmersion.lift U.ι (pullback.fst π.toHom gp.toHom) (by
          rintro _ ⟨w, rfl⟩
          have hw : π.toHom.base ((pullback.fst π.toHom gp.toHom).base w) = y := by
            have hpc := congrArg (fun φ : geomFibre π.toHom gp ⟶ D.toScheme => φ.base w)
              (pullback.condition (f := π.toHom) (g := gp.toHom))
            dsimp at hpc
            have hsub : (pullback.snd π.toHom gp.toHom).base w = default := Subsingleton.elim _ _
            exact hpc.trans (congrArg gp.toHom.base hsub)
          exact ⟨⟨_, by show π.toHom.base ((pullback.fst π.toHom gp.toHom).base w) ∈ V; rw [hw]; exact hyV⟩, rfl⟩))
        (pullback.snd _ _)
        (by
          rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
            IsOpenImmersion.lift_fac, pullback.condition, Category.assoc, hgpV])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [← cancel_mono U.ι]; simp [IsOpenImmersion.lift_fac]
        · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp [IsOpenImmersion.lift_fac]
        · simp }
  have hproj : eF.inv ≫ pullback.snd (π.toHom ∣_ V) gpV = geomFibreProj π.toHom gp :=
    pullback.lift_snd _ _ _
  rw [← hproj]
  have _ : IsIso eF.inv := ⟨⟨eF.hom, eF.inv_hom_id, eF.hom_inv_id⟩⟩
  exact (MorphismProperty.cancel_left_of_respectsIso @Etale eF.inv
    (pullback.snd (π.toHom ∣_ V) gpV)).mpr inferInstance

/-- Over a characteristic zero field `K`, any `CurveCover K C D` is unramified at
`genericPoint C.toScheme`, provided it sends `genericPoint C.toScheme` to `genericPoint D.toScheme`. -/
theorem unramifiedAt_genericPoint_of_charZero {K : Type u} [Field K] [CharZero K]
    {C D : SmoothCurve K} (π : CurveCover K C D) :
    UnramifiedAt π.toHom (genericPoint C.toScheme) := by
  have hgen_D : IsGenericPoint (genericPoint D.toScheme) Set.univ :=
    genericPoint_spec D.toScheme
  have hz : π.toHom (genericPoint C.toScheme) = genericPoint D.toScheme := by
    by_contra hne
    have _ : IsIntegral D.toScheme := smoothCurve_isIntegral D
    have hcl_D : IsClosed ({π.toHom (genericPoint C.toScheme)} : Set D.toScheme) := by
      have hne_cl : closure ({π.toHom (genericPoint C.toScheme)} : Set D.toScheme) ≠ Set.univ :=
        fun huniv => hne (hgen_D.eq (isGenericPoint_def.mpr huniv)).symm
      rw [← closure_eq_iff_isClosed]
      apply Set.Subset.antisymm _ subset_closure
      intro w hw
      by_contra hw_ne
      have _ : IrreducibleSpace D.toScheme :=
        irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace D.str
      let Xw : IrreducibleCloseds D.toScheme :=
        ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
      let Xy : IrreducibleCloseds D.toScheme :=
        ⟨closure {π.toHom (genericPoint C.toScheme)}, isIrreducible_singleton.closure, isClosed_closure⟩
      have hle : Xw ≤ Xy := closure_minimal (Set.singleton_subset_iff.mpr hw) isClosed_closure
      have hne_wy : Xw ≠ Xy := fun heq => by
        have hcar : (closure {w} : Set D.toScheme) =
            closure {π.toHom (genericPoint C.toScheme)} :=
          congrArg IrreducibleCloseds.carrier heq
        exact hw_ne (inseparable_iff_mem_closure.mpr
          ⟨hw, by rw [hcar]; exact subset_closure rfl⟩).eq
      let topI : IrreducibleCloseds D.toScheme :=
        ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
      have hlt_top : Xy < topI := lt_of_le_of_ne (Set.subset_univ _) fun htop =>
        hne_cl (congrArg IrreducibleCloseds.carrier htop)
      let ser : LTSeries (IrreducibleCloseds D.toScheme) :=
        ⟨2, ![Xw, Xy, topI], fun i => by fin_cases i <;> [exact lt_of_le_of_ne hle hne_wy; exact hlt_top]⟩
      have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim D.toScheme :=
        le_iSup (fun s : LTSeries (IrreducibleCloseds D.toScheme) => (s.length : WithBot ℕ∞)) ser
      rw [smoothCurve_topologicalKrullDim_eq_one D] at h2
      norm_num at h2
    have hpre_cl : IsClosed (π.toHom ⁻¹' {π.toHom (genericPoint C.toScheme)}) :=
      hcl_D.preimage π.toHom.continuous
    have huniv_pre : π.toHom ⁻¹' {π.toHom (genericPoint C.toScheme)} = Set.univ :=
      Set.Subset.antisymm (Set.subset_univ _) (by
        rw [← genericPoint_closure C.toScheme]
        exact closure_minimal (Set.singleton_subset_iff.mpr rfl) hpre_cl)
    have _ : IsFinite π.toHom := π.finite
    have _ : IsProper π.toHom := inferInstance
    have hsurj : Function.Surjective π.toHom.base := π.toHom.surjective
    have himg : π.toHom.base '' Set.univ = {π.toHom (genericPoint C.toScheme)} := by
      ext y
      constructor
      · rintro ⟨w, _, rfl⟩
        have hw : w ∈ π.toHom ⁻¹' {π.toHom (genericPoint C.toScheme)} :=
          huniv_pre ▸ Set.mem_univ w
        exact hw
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        exact ⟨genericPoint C.toScheme, Set.mem_univ _, hy.symm⟩
    have hD_sub : Set.univ = ({π.toHom (genericPoint C.toScheme)} : Set D.toScheme) := by
      rw [← Set.image_univ_of_surjective hsurj, himg]
    have hsub : Subsingleton D.toScheme := ⟨fun a b => by
      have ha : a ∈ ({π.toHom (genericPoint C.toScheme)} : Set D.toScheme) := hD_sub ▸ Set.mem_univ a
      have hb : b ∈ ({π.toHom (genericPoint C.toScheme)} : Set D.toScheme) := hD_sub ▸ Set.mem_univ b
      rw [Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm⟩
    have h0 : topologicalKrullDim D.toScheme = 0 := by
      apply le_antisymm
      · refine iSup_le fun s => ?_
        have hlen : s.length = 0 := by
          by_contra hpos
          have h1 : 0 < s.length := Nat.pos_of_ne_zero hpos
          have hlt := s.strictMono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (s.length + 1)) <
            ⟨1, Nat.succ_lt_succ h1⟩ from Fin.mk_lt_mk.mpr Nat.zero_lt_one)
          have heq : s ⟨0, Nat.zero_lt_succ _⟩ = s ⟨1, Nat.succ_lt_succ h1⟩ := by
            ext w
            change w ∈ (s ⟨0, Nat.zero_lt_succ _⟩).carrier ↔
              w ∈ (s ⟨1, Nat.succ_lt_succ h1⟩).carrier
            have h1w : (s ⟨1, Nat.succ_lt_succ h1⟩).carrier = Set.univ := by
              rw [Set.eq_univ_iff_forall]; intro u
              obtain ⟨v, hv⟩ := (s ⟨1, Nat.succ_lt_succ h1⟩).isIrreducible.nonempty
              rwa [Subsingleton.elim u v]
            have h0w : (s ⟨0, Nat.zero_lt_succ _⟩).carrier = Set.univ := by
              rw [Set.eq_univ_iff_forall]; intro u
              obtain ⟨v, hv⟩ := (s ⟨0, Nat.zero_lt_succ _⟩).isIrreducible.nonempty
              rwa [Subsingleton.elim u v]
            rw [h0w, h1w]
          exact hlt.ne heq
        simp [hlen]
      · let x₀ : D.toScheme := Nonempty.some inferInstance
        let ser0 : LTSeries (IrreducibleCloseds D.toScheme) :=
          ⟨0, ![⟨closure {x₀}, isIrreducible_singleton.closure, isClosed_closure⟩], fun i => Fin.elim0 i⟩
        exact le_iSup (fun s : LTSeries (IrreducibleCloseds D.toScheme) => (s.length : WithBot ℕ∞)) ser0
    rw [smoothCurve_topologicalKrullDim_eq_one D] at h0
    norm_num at h0
  obtain ⟨V, hV, hyV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := genericPoint D.toScheme) (U := ⊤) trivial
  have _ : IsAffineHom π.toHom := inferInstanceAs (IsAffineHom π.toHom)
  let U : C.toScheme.Opens := π.toHom ⁻¹ᵁ V
  have hU : IsAffineOpen U := hV.preimage π.toHom
  have hzU : genericPoint C.toScheme ∈ U := by
    change π.toHom (genericPoint C.toScheme) ∈ V
    rw [hz]
    exact hyV
  let R := Γ(D.toScheme, V)
  let A := Γ(C.toScheme, U)
  have _ : IsIntegral D.toScheme := smoothCurve_isIntegral D
  have _ : IsIntegral C.toScheme := smoothCurve_isIntegral C
  have _ : IsDomain R := isDomain_sections_of_isIntegral V ⟨genericPoint D.toScheme, hyV⟩
  have _ : IsDomain A := isDomain_sections_of_isIntegral U ⟨genericPoint C.toScheme, hzU⟩
  let _ : Algebra R A := (π.toHom.appLE V U le_rfl).hom.toAlgebra
  have _ : IsFinite π.toHom := π.finite
  have hfin_hom : (π.toHom.appLE V U le_rfl).hom.Finite := by
    rw [Scheme.Hom.appLE_eq_app]
    exact π.toHom.finite_app V hV
  have _ : Module.Finite R A := RingHom.finite_algebraMap.mp hfin_hom
  have _ : LocallyOfFiniteType π.toHom := by
    have _ : LocallyOfFiniteType (π.toHom ≫ D.str) := by
      rw [π.over]
      have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 _
      infer_instance
    exact locallyOfFiniteType_of_comp π.toHom D.str
  have hft_hom : (π.toHom.appLE V U le_rfl).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType π.toHom inferInstance ⟨V, hV⟩ ⟨U, hU⟩ le_rfl
  have _ : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp hft_hom
  let p₀ := hV.primeIdealOf ⟨genericPoint D.toScheme, hyV⟩
  let q₀ := hU.primeIdealOf ⟨genericPoint C.toScheme, hzU⟩
  have hp₀_bot : p₀ = ⊥ := by
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.asIdeal_bot, eq_bot_iff]
    intro r hr
    by_contra hr0
    let w₀ : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    have hV_gen : IsGenericPoint (⟨genericPoint D.toScheme, hyV⟩ : V.toScheme) Set.univ := by
      rw [isGenericPoint_def]
      apply Set.eq_univ_iff_forall.mpr
      intro ⟨w, hwV⟩
      have hmem : w ∈ closure {genericPoint D.toScheme} := by
        rw [genericPoint_closure D.toScheme]
        exact Set.mem_univ w
      rw [V.isOpenEmbedding'.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
        Set.image_singleton]
      exact hmem
    have hp₀_gen : IsGenericPoint p₀ Set.univ := by
      rw [isGenericPoint_def]
      let ptV : V.toScheme := ⟨genericPoint D.toScheme, hyV⟩
      have hV_gen' : closure ({ptV} : Set V.toScheme) = Set.univ := hV_gen
      have hcl := hV.isoSpec.hom.homeomorph.image_closure ({ptV} : Set V.toScheme)
      rw [hV_gen', Set.image_univ, Set.image_singleton,
        hV.isoSpec.hom.homeomorph.surjective.range_eq] at hcl
      exact hcl.symm
    have hw₀_gen : IsGenericPoint w₀ Set.univ := by
      rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
      exact PrimeSpectrum.zeroLocus_bot
    have heq := (hp₀_gen.eq hw₀_gen).symm
    rw [← heq] at hr
    exact hr0 (Ideal.mem_bot.mp hr)
  have hq₀_bot : q₀ = ⊥ := by
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.asIdeal_bot, eq_bot_iff]
    intro a ha
    by_contra ha0
    let w₀ : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
    have hU_gen : IsGenericPoint (⟨genericPoint C.toScheme, hzU⟩ : U.toScheme) Set.univ := by
      rw [isGenericPoint_def]
      apply Set.eq_univ_iff_forall.mpr
      intro ⟨w, hwU⟩
      have hmem : w ∈ closure {genericPoint C.toScheme} := by
        rw [genericPoint_closure C.toScheme]
        exact Set.mem_univ w
      rw [U.isOpenEmbedding'.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
        Set.image_singleton]
      exact hmem
    have hq₀_gen : IsGenericPoint q₀ Set.univ := by
      rw [isGenericPoint_def]
      let ptU : U.toScheme := ⟨genericPoint C.toScheme, hzU⟩
      have hU_gen' : closure ({ptU} : Set U.toScheme) = Set.univ := hU_gen
      have hcl := hU.isoSpec.hom.homeomorph.image_closure ({ptU} : Set U.toScheme)
      rw [hU_gen', Set.image_univ, Set.image_singleton,
        hU.isoSpec.hom.homeomorph.surjective.range_eq] at hcl
      exact hcl.symm
    have hw₀_gen : IsGenericPoint w₀ Set.univ := by
      rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
      exact PrimeSpectrum.zeroLocus_bot
    have heq := (hq₀_gen.eq hw₀_gen).symm
    rw [← heq] at ha
    exact ha0 (Ideal.mem_bot.mp ha)
  let S_D := D.toScheme.presheaf.stalk (genericPoint D.toScheme)
  let S_C := C.toScheme.presheaf.stalk (genericPoint C.toScheme)
  let _ : Algebra R S_D := D.toScheme.presheaf.algebra_section_stalk ⟨genericPoint D.toScheme, hyV⟩
  let _ : Algebra A S_C := C.toScheme.presheaf.algebra_section_stalk ⟨genericPoint C.toScheme, hzU⟩
  have hp₀_as : p₀.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal hp₀_bot
  have hq₀_as : q₀.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal hq₀_bot
  have hloc_D : IsLocalization.AtPrime S_D (⊥ : Ideal R) := by
    have hsub : p₀.asIdeal.primeCompl = (⊥ : Ideal R).primeCompl :=
      Submonoid.ext fun x => by simp [Ideal.mem_primeCompl_iff, hp₀_as]
    dsimp only [IsLocalization.AtPrime]
    rw [← hsub]
    exact hV.isLocalization_stalk ⟨genericPoint D.toScheme, hyV⟩
  have hloc_C : IsLocalization.AtPrime S_C (⊥ : Ideal A) := by
    have hsub : q₀.asIdeal.primeCompl = (⊥ : Ideal A).primeCompl :=
      Submonoid.ext fun x => by simp [Ideal.mem_primeCompl_iff, hq₀_as]
    dsimp only [IsLocalization.AtPrime]
    rw [← hsub]
    exact hU.isLocalization_stalk ⟨genericPoint C.toScheme, hzU⟩
  have _ : IsFractionRing R S_D := by
    simpa [IsFractionRing, ← Ideal.primeCompl_bot] using hloc_D
  have _ : IsFractionRing A S_C := by
    simpa [IsFractionRing, ← Ideal.primeCompl_bot] using hloc_C
  let _ : Field S_D := IsFractionRing.toField R (K := S_D)
  let _ : Field S_C := IsFractionRing.toField A (K := S_C)
  let e_SD : S_D ⟶ D.toScheme.presheaf.stalk (π.toHom (genericPoint C.toScheme)) :=
    eqToHom (congrArg D.toScheme.presheaf.stalk hz.symm)
  let _ : Algebra S_D S_C := (e_SD ≫ π.toHom.stalkMap (genericPoint C.toScheme)).hom.toAlgebra
  have hcomm_germ : (e_SD ≫ π.toHom.stalkMap (genericPoint C.toScheme)).hom ∘
      (D.toScheme.presheaf.germ V (genericPoint D.toScheme) hyV).hom =
      (C.toScheme.presheaf.germ U (genericPoint C.toScheme) hzU).hom ∘
        (π.toHom.appLE V U le_rfl).hom := by
    ext r
    have hgerm_eq : ∀ (y : D.toScheme) (hy : y ∈ V) (h : π.toHom (genericPoint C.toScheme) = y),
        D.toScheme.presheaf.germ V y hy ≫ eqToHom (congrArg D.toScheme.presheaf.stalk h.symm) =
          D.toScheme.presheaf.germ V (π.toHom (genericPoint C.toScheme)) (h ▸ hy) := by
      rintro y hy rfl; simp
    change ((D.toScheme.presheaf.germ V (genericPoint D.toScheme) hyV ≫ e_SD) ≫
        π.toHom.stalkMap (genericPoint C.toScheme)).hom r =
      (C.toScheme.presheaf.germ U (genericPoint C.toScheme) hzU).hom
        ((π.toHom.appLE V U le_rfl).hom r)
    rw [hgerm_eq (genericPoint D.toScheme) hyV hz, CommRingCat.hom_comp, RingHom.comp_apply,
      Scheme.Hom.germ_stalkMap_apply π.toHom V (genericPoint C.toScheme) (hz ▸ hyV) r,
      Scheme.Hom.appLE_eq_app]
  let _ : Algebra R S_C := ((algebraMap A S_C).comp (algebraMap R A)).toAlgebra
  have _ : IsScalarTower R A S_C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R S_D S_C := IsScalarTower.of_algebraMap_eq fun r =>
    (congrFun hcomm_germ r).symm
  have _ : CharZero S_D := by
    let φK : K →+* S_D :=
      (D.toScheme.presheaf.germ V (genericPoint D.toScheme) hyV).hom.comp
        ((D.str.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)
    exact (RingHom.charZero_iff φK.injective).mp inferInstance
  have _ : Algebra.IsAlgebraic S_D S_C := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hb0 : algebraMap A S_C b ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero hb
        (IsFractionRing.injective A S_C (h0.trans (map_zero _).symm))
    have ha_alg : IsAlgebraic S_D (algebraMap A S_C a) :=
      ((IsIntegral.algebraMap (R := R) (A := A) (Algebra.IsIntegral.isIntegral a)).tower_top).isAlgebraic
    have hb_alg : IsAlgebraic S_D (algebraMap A S_C b) :=
      ((IsIntegral.algebraMap (R := R) (A := A) (Algebra.IsIntegral.isIntegral b)).tower_top).isAlgebraic
    exact ha_alg.mul hb_alg.inv
  have _ : Algebra.IsSeparable S_D S_C := inferInstance
  have hstalk_unram : (π.toHom.stalkMap (genericPoint C.toScheme)).hom.FormallyUnramified := by
    have hcomp : (e_SD ≫ π.toHom.stalkMap (genericPoint C.toScheme)).hom.FormallyUnramified :=
      RingHom.formallyUnramified_algebraMap.mpr (Algebra.FormallyUnramified.of_isSeparable S_D S_C)
    rw [CommRingCat.hom_comp, RingHom.FormallyUnramified.respectsIso.cancel_left_isIso] at hcomp
    exact hcomp
  have hq₀_unram : Algebra.IsUnramifiedAt R q₀.asIdeal :=
    (AlgebraicGeometry.formallyUnramified_stalkMap_iff V hV U hU le_rfl hzU).mp hstalk_unram
  obtain ⟨f, hfq₀, hur⟩ := Algebra.exists_unramified_of_isUnramifiedAt (R := R) q₀.asIdeal
  let W : C.toScheme.Opens := C.toScheme.basicOpen f
  have hW : IsAffineOpen W := hU.basicOpen f
  have hzW : genericPoint C.toScheme ∈ W := by
    change (⟨genericPoint C.toScheme, hzU⟩ : U).1 ∈ C.toScheme.basicOpen f
    rw [← hU.fromSpec_primeIdealOf ⟨genericPoint C.toScheme, hzU⟩]
    change q₀ ∈ hU.fromSpec ⁻¹ᵁ C.toScheme.basicOpen f
    rw [hU.fromSpec_preimage_basicOpen]
    exact hfq₀
  have hWV : W ≤ π.toHom ⁻¹ᵁ V := (C.toScheme.basicOpen_le f).trans le_rfl
  have _ := hU.isLocalization_basicOpen f
  let _ : Algebra R Γ(C.toScheme, W) := (π.toHom.appLE V W hWV).hom.toAlgebra
  have hft_W : (π.toHom.appLE V W hWV).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType π.toHom inferInstance ⟨V, hV⟩ ⟨W, hW⟩ hWV
  have _ : Algebra.FiniteType R Γ(C.toScheme, W) := RingHom.finiteType_algebraMap.mp hft_W
  have hunram_W : Algebra.Unramified R Γ(C.toScheme, W) := by
    let eLoc := (IsLocalization.algEquiv (.powers f) (Localization.Away f) Γ(C.toScheme, W)).toRingEquiv
    have hfun : Algebra.FormallyUnramified R Γ(C.toScheme, W) := by
      have _ : IsScalarTower R A Γ(C.toScheme, W) :=
        IsScalarTower.of_algebraMap_eq fun r => DFunLike.congr_fun
          (CommRingCat.hom_ext_iff.mp (π.toHom.appLE_map (U := V) (V := U) (V' := W) le_rfl
            (homOfLE (C.toScheme.basicOpen_le f)).op).symm) r
      have hu0 : Algebra.FormallyUnramified R (Localization.Away f) := hur.formallyUnramified
      rw [← RingHom.formallyUnramified_algebraMap]
      convert RingHom.FormallyUnramified.respectsIso.1 (algebraMap R (Localization.Away f)) eLoc
        (RingHom.formallyUnramified_algebraMap.mpr hu0)
      ext r
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R A (Localization.Away f)]
      change (algebraMap R Γ(C.toScheme, W)) r =
        (IsLocalization.algEquiv (.powers f) (Localization.Away f) Γ(C.toScheme, W))
          ((algebraMap A (Localization.Away f)) ((algebraMap R A) r))
      rw [(IsLocalization.algEquiv (.powers f) (Localization.Away f) Γ(C.toScheme, W)).commutes,
        ← IsScalarTower.algebraMap_apply R A Γ(C.toScheme, W)]
    exact ⟨hfun, inferInstance⟩
  exact ⟨W, hW, hzW, V, hV, hWV, hunram_W⟩

/-- Over a characteristic zero field `K`, any `CurveCover K C D` is generically étale. -/
theorem generic_etale_of_charZero {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    (π : CurveCover K C D) :
    ∀ gp : GeomPoint D.toScheme, IsGenericPoint (gp.toHom default) Set.univ →
      π.isEtaleAtGeomPoint gp := by
  intro gp hgen
  refine isEtaleAtGeomPoint_of_etaleProj π gp
    (etaleProj_of_forall_preimage_unramifiedAt π gp fun z hz => ?_)
  have hy_eq : gp.toHom default = genericPoint D.toScheme :=
    (IsGenericPoint.eq (genericPoint_spec D.toScheme) hgen).symm
  have hz_gen : z = genericPoint C.toScheme := by
    by_contra hne
    have hcl_ne : closure ({z} : Set C.toScheme) ≠ Set.univ := fun huniv =>
      hne (IsGenericPoint.eq (genericPoint_spec C.toScheme)
        (isGenericPoint_def.mpr huniv)).symm
    have hcl : IsClosed ({z} : Set C.toScheme) := by
      rw [← closure_eq_iff_isClosed]
      apply Set.Subset.antisymm _ subset_closure
      intro w hw
      by_contra hw_ne
      have _ : IrreducibleSpace C.toScheme :=
        irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace C.str
      let Xw : IrreducibleCloseds C.toScheme :=
        ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
      let Xz : IrreducibleCloseds C.toScheme :=
        ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
      have hle : Xw ≤ Xz := closure_minimal (Set.singleton_subset_iff.mpr hw) isClosed_closure
      have hne_wz : Xw ≠ Xz := fun heq => by
        have hcar : (closure {w} : Set C.toScheme) = closure {z} :=
          congrArg IrreducibleCloseds.carrier heq
        exact hw_ne (inseparable_iff_mem_closure.mpr
          ⟨hw, by rw [hcar]; exact subset_closure rfl⟩).eq
      let topI : IrreducibleCloseds C.toScheme :=
        ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
      have hlt_top : Xz < topI := lt_of_le_of_ne (Set.subset_univ _) fun htop =>
        hcl_ne (congrArg IrreducibleCloseds.carrier htop)
      let ser : LTSeries (IrreducibleCloseds C.toScheme) :=
        ⟨2, ![Xw, Xz, topI], fun i => by fin_cases i <;> [exact lt_of_le_of_ne hle hne_wz; exact hlt_top]⟩
      have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim C.toScheme :=
        le_iSup (fun s : LTSeries (IrreducibleCloseds C.toScheme) => (s.length : WithBot ℕ∞)) ser
      rw [smoothCurve_topologicalKrullDim_eq_one C] at h2
      norm_num at h2
    have _ : IsFinite π.toHom := π.finite
    have _ : IsProper π.toHom := inferInstance
    have himg : IsClosed ({gp.toHom default} : Set D.toScheme) := by
      have heq : ({gp.toHom default} : Set D.toScheme) = π.toHom.base '' {z} := by
        rw [Set.image_singleton]
        exact congrArg singleton hz.symm
      rw [heq]
      exact π.toHom.isClosedMap _ hcl
    have hcl_univ : ({gp.toHom default} : Set D.toScheme) = Set.univ := by
      rw [← himg.closure_eq]
      exact hgen
    have _ : IsIntegral D.toScheme := smoothCurve_isIntegral D
    have hsub : Subsingleton D.toScheme := ⟨fun a b => by
      have ha : a ∈ ({gp.toHom default} : Set D.toScheme) := hcl_univ ▸ Set.mem_univ a
      have hb : b ∈ ({gp.toHom default} : Set D.toScheme) := hcl_univ ▸ Set.mem_univ b
      rw [Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm⟩
    have h0 : topologicalKrullDim D.toScheme = 0 := by
      apply le_antisymm
      · refine iSup_le fun s => ?_
        have hlen : s.length = 0 := by
          by_contra hpos
          have h1 : 0 < s.length := Nat.pos_of_ne_zero hpos
          have hlt := s.strictMono (show (⟨0, Nat.zero_lt_succ _⟩ : Fin (s.length + 1)) <
            ⟨1, Nat.succ_lt_succ h1⟩ from Fin.mk_lt_mk.mpr Nat.zero_lt_one)
          have heq : s ⟨0, Nat.zero_lt_succ _⟩ = s ⟨1, Nat.succ_lt_succ h1⟩ := by
            ext w
            change w ∈ (s ⟨0, Nat.zero_lt_succ _⟩).carrier ↔
              w ∈ (s ⟨1, Nat.succ_lt_succ h1⟩).carrier
            have h1w : (s ⟨1, Nat.succ_lt_succ h1⟩).carrier = Set.univ := by
              rw [Set.eq_univ_iff_forall]; intro u
              obtain ⟨v, hv⟩ := (s ⟨1, Nat.succ_lt_succ h1⟩).isIrreducible.nonempty
              rwa [Subsingleton.elim u v]
            have h0w : (s ⟨0, Nat.zero_lt_succ _⟩).carrier = Set.univ := by
              rw [Set.eq_univ_iff_forall]; intro u
              obtain ⟨v, hv⟩ := (s ⟨0, Nat.zero_lt_succ _⟩).isIrreducible.nonempty
              rwa [Subsingleton.elim u v]
            rw [h0w, h1w]
          exact hlt.ne heq
        simp [hlen]
      · let x₀ : D.toScheme := Nonempty.some inferInstance
        let ser0 : LTSeries (IrreducibleCloseds D.toScheme) :=
          ⟨0, ![⟨closure {x₀}, isIrreducible_singleton.closure, isClosed_closure⟩], fun i => Fin.elim0 i⟩
        exact le_iSup (fun s : LTSeries (IrreducibleCloseds D.toScheme) => (s.length : WithBot ℕ∞)) ser0
    rw [smoothCurve_topologicalKrullDim_eq_one D] at h0
    norm_num at h0
  subst hz_gen
  exact unramifiedAt_genericPoint_of_charZero π

set_option backward.isDefEq.respectTransparency false in
private theorem pointOfPencilMatrix_pb_to_K {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    {C_pb : Scheme.{u}} (pK_pb : C_pb ⟶ Spec (.of K)) (pC_pb : C_pb ⟶ emb.curve.toScheme)
    (eBC : C_pb ≅ (emb.baseChange K).curve.toScheme)
    (heBC_inv_fst : eBC.inv ≫ pK_pb = (emb.baseChange K).curve.str)
    (heBC_inv_snd : eBC.inv ≫ pC_pb =
      Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) emb.curve.str)
    (M_U : Matrix (Fin 2) (Fin (r + 1)) Γ(Spec (.of K), ⊤))
    (A_mat : Matrix (Fin 2) (Fin 2) Γ(Spec (.of K), ⊤)) (hA_det : IsUnit A_mat.det)
    (hgen_pb : GeneratesStalks (fun a => ∑ j : Fin (r + 1),
      pK_pb.appTop (M_U a j) • pullbackGlobalSections pC_pb emb.bundle (emb.sections j)))
    (s : Fin 2 → Γ((emb.baseChange K).bundle, ⊤)) (hs_gen : GeneratesStalks s)
    (hcoord_eq : (fun a => ∑ c, (emb.baseChange K).curve.str.appTop (A_mat a c) • s c) =
      fun a => ∑ j : Fin (r + 1), (emb.baseChange K).curve.str.appTop (M_U a j) •
        (emb.baseChange K).sections j) :
    eBC.inv ≫ toProjectiveSpaceOver (fun a => ∑ j : Fin (r + 1),
        pK_pb.appTop (M_U a j) • pullbackGlobalSections pC_pb emb.bundle (emb.sections j))
        hgen_pb pK_pb =
      toProjectiveSpaceOver s hs_gen (emb.baseChange K).curve.str ≫ gl2Hom A_mat hA_det := by
  let embK := emb.baseChange K
  let pK := embK.curve.str
  let pC_K : embK.curve.toScheme ⟶ emb.curve.toScheme :=
    Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) emb.curve.str
  let σ_pb : Fin 2 → Γ((Scheme.Modules.pullback pC_pb).obj emb.bundle, ⊤) := fun a =>
    ∑ j : Fin (r + 1), pK_pb.appTop (M_U a j) • pullbackGlobalSections pC_pb emb.bundle (emb.sections j)
  rw [toProjectiveSpaceOver_comp_gl2Hom pK s hs_gen A_mat hA_det]
  apply pullback.hom_ext
  · rw [Category.assoc, toProjectiveSpaceOver_fst, heBC_inv_fst, toProjectiveSpaceOver_fst]
  · rw [Category.assoc, toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
    let t_pb : GeneratingTuple C_pb 1 :=
      ⟨(Scheme.Modules.pullback pC_pb).obj emb.bundle, inferInstance, σ_pb, hgen_pb⟩
    have hcomp_pts : eBC.inv ≫ toProjectiveSpaceAtUniverse σ_pb hgen_pb =
        toProjectiveSpaceAtUniverse (pullbackTuple eBC.inv t_pb).coord
          (pullbackTuple eBC.inv t_pb).generates := by
      apply pointsOfHom_injective
      have heq := pointsOfHom_toProjectiveSpaceAtUniverse σ_pb hgen_pb
      rw [pointsOfHom_comp, heq, pullbackPoints_mk]
      exact (pointsOfHom_toProjectiveSpaceAtUniverse (pullbackTuple eBC.inv t_pb).coord
        (pullbackTuple eBC.inv t_pb).generates).symm
    rw [hcomp_pts]
    refine toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ ?_
    rw [hcoord_eq]
    exact crossMultiplies_pullback_linearComb eBC.inv pC_pb pC_K heBC_inv_snd
      emb.sections emb.generates
      (fun a' j => pK_pb.appTop (M_U a' j))
      (fun a' j => pK.appTop (M_U a' j)) fun a' j => by
        change pK.appTop (M_U a' j) = (pK_pb.appTop ≫ eBC.inv.appTop) (M_U a' j)
        rw [← Scheme.Hom.comp_appTop, heBC_inv_fst]

private theorem pointOfPencilMatrix_comm_line
    {C_F C_pb C_K I_F P_K : Scheme.{u}}
    (eC_pb : C_F ≅ C_pb) (eBC : C_pb ≅ C_K) (eI_pb : I_F ≅ P_K) (eGL : P_K ≅ P_K)
    (f_pb : C_F ⟶ I_F) (g_pb : C_pb ⟶ P_K) (g_K : C_K ⟶ P_K)
    (hpb : eBC.inv ≫ g_pb = g_K ≫ eGL.hom)
    (hcomm_pb : eC_pb.hom ≫ g_pb = f_pb ≫ eI_pb.hom) :
    (eC_pb.trans eBC).hom ≫ g_K = f_pb ≫ (eI_pb.trans eGL.symm).hom := by
  have h1 : g_pb = eBC.hom ≫ g_K ≫ eGL.hom := by
    rw [← hpb, ← Category.assoc, eBC.hom_inv_id, Category.id_comp]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  calc
    (eC_pb.hom ≫ eBC.hom) ≫ g_K
        = ((eC_pb.hom ≫ eBC.hom) ≫ (g_K ≫ eGL.hom)) ≫ eGL.inv := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (eC_pb.hom ≫ g_pb) ≫ eGL.inv := by
            rw [Category.assoc eC_pb.hom, ← h1]
    _ = (f_pb ≫ eI_pb.hom) ≫ eGL.inv := by rw [hcomm_pb]
    _ = f_pb ≫ (eI_pb.hom ≫ eGL.inv) := Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Construct a `K`-point `q : Spec K ⟶ G°` over `Spec k` from any `2 × (r + 1)` matrix `M` over `K`
having an invertible `2 × 2` minor and generating stalks on `emb.baseChange K`, and relate its
cover `curveCoverOfPoint emb q hq` to `pencilCurveCover`. -/
theorem pointOfPencilMatrix {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (M : Matrix (Fin 2) (Fin (r + 1)) K)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (hM_unit : IsUnit (M.submatrix id (ι ∘ Fin.cast
      (by have := emb.one_le_rank; omega : 2 = (r + 1) - (r - 1)))).det)
    {s : Fin 2 → Γ((emb.baseChange K).bundle, ⊤)}
    (hs_eq : ∀ a, s a = ∑ j : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom (emb.baseChange K).curve.str (M a j) •
        (emb.baseChange K).sections j)
    (hs_gen : GeneratesStalks s) :
    ∃ (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
      (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K))),
      ((curveCoverOfPoint emb q hq).IsSimplyBranched ↔
        (pencilCurveCover (emb.baseChange K) M ι hM_unit s hs_eq hs_gen).IsSimplyBranched) := by
  let h2 : 2 = (r + 1) - (r - 1) := by have := emb.one_le_rank; omega
  let N : Matrix (Fin 2) (Fin 2) K := M.submatrix id (ι ∘ Fin.cast h2)
  obtain ⟨N_inv, hN_inv⟩ := ((Matrix.isUnit_iff_isUnit_det N).mpr hM_unit).exists_left_inv
  let M' : Matrix (Fin 2) (Fin (r + 1)) K := N_inv * M
  let v : ChartIndex.{u} ι → K := fun a => M' (Fin.cast h2.symm a.down.2) a.down.1.1
  let v₀ : ChartIndex.{u} ι → Γ(Spec (.of K), ⊤) := fun a => (Scheme.ΓSpecIso (.of K)).inv (v a)
  let p₁ : Spec (.of K) ⟶ grassmannianChartDomain (r - 1) (r + 1) ι :=
    (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι)).symm v₀
  let φK : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let z₁ : Spec (.of K) ⟶ 𝔸(ChartIndex.{u} ι; Spec (.of k)) :=
    pullback.lift φK p₁ (by simp)
  have hz1_fst : z₁ ≫ (𝔸(ChartIndex.{u} ι; Spec (.of k)) ↘ Spec (.of k)) = φK :=
    pullback.lift_fst _ _ _
  have hz1_snd : z₁ ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) (Spec (.of k)) = p₁ :=
    pullback.lift_snd _ _ _
  have hM'_sub : M'.submatrix id (ι ∘ Fin.cast h2) = 1 := by
    ext a b
    change (N_inv * M) a (ι (Fin.cast h2 b)) = (1 : Matrix (Fin 2) (Fin 2) K) a b
    rw [Matrix.mul_apply]
    change ∑ c : Fin 2, N_inv a c * N c b = _
    rw [← Matrix.mul_apply, hN_inv]
  have hchart_M' : chartMatrix2 emb.one_le_rank ι p₁ =
      M'.map (Scheme.ΓSpecIso (.of K)).inv.hom := by
    ext a j
    dsimp [chartMatrix2]
    have hp1_eq : AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) p₁ = v₀ :=
      Equiv.apply_symm_apply _ _
    rw [hp1_eq]
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hj
      rw [chartMatrix_apply_self]
      have hM'ij : M' a (ι i) = if Fin.cast h2 a = i then 1 else 0 := by
        have h1 := congrFun (congrFun hM'_sub a) (Fin.cast h2.symm i)
        simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, Fin.cast_cast,
          Fin.cast_eq_self, Matrix.one_apply] at h1
        rw [h1]
        by_cases hai : Fin.cast h2 a = i
        · subst hai; simp
        · have : a ≠ Fin.cast h2.symm i := fun h => hai (by subst h; simp)
          simp [hai, this]
      rw [hM'ij]
      split_ifs <;> simp
    · rw [chartMatrix_apply_of_notMem ι v₀ (Fin.cast h2 a) hj]
      change v₀ (ULift.up (⟨j, hj⟩, Fin.cast h2 a)) = _
      dsimp [v₀, v]
  -- Show `z₁ default ∈ chartBpfOpen emb ι`!
  let S := 𝔸(ChartIndex.{u} ι; Spec (.of k))
  let X := Limits.pullback (S ↘ Spec (.of k)) emb.curve.str
  let pS : X ⟶ S := pullback.fst _ _
  let pC : X ⟶ emb.curve.toScheme := pullback.snd _ _
  let embK := emb.baseChange K
  let C_K := embK.curve.toScheme
  let pK : C_K ⟶ Spec (.of K) := embK.curve.str
  let pC_K : C_K ⟶ emb.curve.toScheme := pullback.snd φK emb.curve.str
  let qC : C_K ⟶ X := pullback.lift (pK ≫ z₁) pC_K (by
    dsimp only [pK, embK, NonDegenerateCurveEmbedding.baseChange, SmoothCurve.baseChange, pC_K]
    rw [Category.assoc, hz1_fst, pullback.condition])
  have hqC_fst : qC ≫ pS = pK ≫ z₁ := pullback.lift_fst _ _ _
  have hqC_snd : qC ≫ pC = pC_K := pullback.lift_snd _ _ _
  let L_X := (Scheme.Modules.pullback pC).obj emb.bundle
  let σ₀ := chartTautologicalSections emb ι
  let M₀ := chartMatrix2 emb.one_le_rank ι (AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) (Spec (.of k)))
  let s' : Fin 2 → Γ(embK.bundle, ⊤) := fun a =>
    ∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom pK (M' a j) • embK.sections j
  have ha_eq : ∀ a j, qC.appTop (pS.appTop (M₀ a j)) =
      NonDegenerateCurveEmbedding.scalarOfHom pK (M' a j) := fun a j => by
    have hM := chartMatrix2_map emb.one_le_rank ι z₁
      (AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) (Spec (.of k)))
    rw [hz1_snd, hchart_M'] at hM
    have hMz : z₁.appTop (M₀ a j) = (Scheme.ΓSpecIso (.of K)).inv (M' a j) :=
      (congrFun (congrFun hM a) j).symm
    change (pS.appTop ≫ qC.appTop) (M₀ a j) = _
    rw [← Scheme.Hom.comp_appTop, hqC_fst, Scheme.Hom.comp_appTop]
    change pK.appTop (z₁.appTop (M₀ a j)) = _
    rw [hMz]
    rfl
  have hnv_eq : ∀ a : Fin 2,
      nvOpen embK.bundle (s' a) = qC ⁻¹ᵁ nvOpen L_X (σ₀ a) := fun a => by
    rw [← Stacks.RatioPullback.nvOpen_pullbackGlobalSections qC L_X (σ₀ a)]
    exact (nvOpen_pullback_linearComb_eq qC pC pC_K hqC_snd emb.sections emb.generates
      (fun a' j => pS.appTop (M₀ a' j))
      (fun a' j => NonDegenerateCurveEmbedding.scalarOfHom pK (M' a' j))
      (fun a' j => (ha_eq a' j).symm) a).symm
  have hs'_eq_mul : ∀ a : Fin 2, s' a =
      ∑ b : Fin 2, pK.appTop ((Scheme.ΓSpecIso (.of K)).inv (N_inv a b)) • s b := fun a => by
    dsimp [s', M']
    have hexp : ∀ j : Fin (r + 1),
        NonDegenerateCurveEmbedding.scalarOfHom pK ((N_inv * M) a j) • embK.sections j =
        ∑ b : Fin 2, NonDegenerateCurveEmbedding.scalarOfHom pK (N_inv a b) •
          (NonDegenerateCurveEmbedding.scalarOfHom pK (M b j) • embK.sections j) := by
      intro j
      rw [Matrix.mul_apply]
      simp only [NonDegenerateCurveEmbedding.scalarOfHom, map_sum, map_mul, Finset.sum_smul,
        smul_smul]
    rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.smul_sum, ← hs_eq b]
    rfl
  let E_Γ : Matrix (Fin 2) (Fin 2) Γ(Spec (.of K), ⊤) :=
    N_inv.map (Scheme.ΓSpecIso (.of K)).inv.hom
  have hE_det : IsUnit E_Γ.det := by
    have hNinv_det : IsUnit N_inv.det := by
      have hdet := congrArg Matrix.det hN_inv
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
    rw [show E_Γ.det = (Scheme.ΓSpecIso (.of K)).inv.hom N_inv.det from by
      simp [E_Γ, Matrix.det_fin_two]]
    exact hNinv_det.map _
  have hs'_gen : GeneratesStalks s' := by
    have hcov := iSup_nvOpen_matrixMul_eq pK E_Γ hE_det s
    have h01 : (nvOpen embK.bundle (s' 0) : Set C_K) ∪ (nvOpen embK.bundle (s' 1) : Set C_K) =
        Set.univ := by
      have heq0 : s' 0 = ∑ b, pK.appTop (E_Γ 0 b) • s b := hs'_eq_mul 0
      have heq1 : s' 1 = ∑ b, pK.appTop (E_Γ 1 b) • s b := hs'_eq_mul 1
      rw [heq0, heq1, hcov]
      ext w
      simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
      exact exists_mem_nvCover_of_generatesStalks s hs_gen w |> fun ⟨a, ha⟩ => by
        fin_cases a <;> [left; right] <;> exact ha
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem s' fun w => ?_
    have hw : w ∈ (nvOpen embK.bundle (s' 0) : Set C_K) ∪ (nvOpen embK.bundle (s' 1) : Set C_K) :=
      h01 ▸ Set.mem_univ w
    rcases hw with h0 | h1 <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩]
  have hz1_bpf : z₁.base default ∈ (chartBpfOpen emb ι : Set S) := by
    by_contra hnot
    dsimp [chartBpfOpen] at hnot
    simp only [Set.mem_compl_iff, not_not, Set.mem_image, Set.mem_inter_iff] at hnot
    obtain ⟨w, ⟨hw0, hw1⟩, hpw⟩ := hnot
    have hpbX : IsPullback pS pC (S ↘ Spec (.of k)) emb.curve.str :=
      IsPullback.of_hasPullback _ _
    have hpbK : IsPullback pK pC_K φK emb.curve.str :=
      IsPullback.of_hasPullback _ _
    have hpb_z1 : IsPullback qC pK pS z₁ :=
      IsPullback.of_right (by rw [hqC_snd, hz1_fst]; exact hpbK.flip) hqC_fst hpbX.flip
    let ePull : C_K ≅ Limits.pullback pS z₁ := hpb_z1.isoPullback
    have hePull_fst : ePull.hom ≫ pullback.fst pS z₁ = qC := hpb_z1.isoPullback_hom_fst
    obtain ⟨w', hw'fst, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := pS) (g := z₁) w default hpw
    let wK : C_K := ePull.inv w'
    have hqCwK : qC wK = w := by
      change (ePull.inv ≫ qC) w' = w
      rw [← hePull_fst, Iso.inv_hom_id_assoc]
      exact hw'fst
    obtain ⟨a, ha⟩ := exists_mem_nvCover_of_generatesStalks s' hs'_gen wK
    have ha' : qC wK ∈ nvOpen L_X (σ₀ a) := by
      change wK ∈ qC ⁻¹ᵁ nvOpen L_X (σ₀ a)
      rw [← hnv_eq a]
      exact ha
    rw [hqCwK] at ha'
    fin_cases a <;> [exact hw0 ha'; exact hw1 ha']
  let q_G : Spec (.of K) ⟶ Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k)) :=
    z₁ ≫ grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι
  have hrange_bpf : Set.range q_G.base ⊆ Set.range (basePointFreeOpen emb).ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default]
    have hmem_img : q_G.base default ∈ (bpfChartImage emb ι : Set _) := ⟨z₁.base default, hz1_bpf, rfl⟩
    have hmem_sup : q_G.base default ∈ (basePointFreeOpen emb : Set _) :=
      (le_iSup (bpfChartImage emb) ι) hmem_img
    exact ⟨⟨q_G.base default, hmem_sup⟩, rfl⟩
  let q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme :=
    IsOpenImmersion.lift (basePointFreeOpen emb).ι q_G hrange_bpf
  have hq_fac : q ≫ (basePointFreeOpen emb).ι = q_G :=
    IsOpenImmersion.lift_fac (basePointFreeOpen emb).ι q_G hrange_bpf
  have hq : q ≫ basePointFreeOver emb = φK := by
    dsimp [basePointFreeOver]
    rw [← Category.assoc, hq_fac]
    dsimp [q_G]
    rw [Category.assoc, grassmannianChartOver_over, hz1_fst]
  refine ⟨q, hq, ?_⟩
  obtain ⟨U, xU, hxU⟩ := (incidenceBaseCover emb).exists_eq (q default)
  have hrange_U : Set.range q.base ⊆ Set.range U.1.ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default, ← hxU]
    exact ⟨xU, rfl⟩
  let qU : Spec (.of K) ⟶ U.1.toScheme := IsOpenImmersion.lift U.1.ι q hrange_U
  have hqU : qU ≫ U.1.ι = q := IsOpenImmersion.lift_fac U.1.ι q hrange_U
  obtain ⟨hgen_pb, eC_pb, eI_pb, heC_pb, heI_pb, hcomm_pb⟩ :=
    universalProjection_pullback_iso_chart emb q U qU hqU
  let C_pb := Limits.pullback (q ≫ basePointFreeOver emb) emb.curve.str
  let pK_pb : C_pb ⟶ Spec (.of K) := pullback.fst _ _
  let pC_pb : C_pb ⟶ emb.curve.toScheme := pullback.snd _ _
  let eBC : C_pb ≅ embK.curve.toScheme :=
    { hom := pullback.lift pK_pb pC_pb (by
        change pK_pb ≫ φK = pC_pb ≫ emb.curve.str
        dsimp only [pK_pb, pC_pb]
        rw [← hq]
        exact pullback.condition)
      inv := pullback.lift pK pC_K (by
        dsimp only [pK, embK, NonDegenerateCurveEmbedding.baseChange, SmoothCurve.baseChange, pC_K]
        rw [hq]; exact pullback.condition)
      hom_inv_id := by
        apply pullback.hom_ext <;>
          simp [pK_pb, pC_pb, pK, pC_K, embK, NonDegenerateCurveEmbedding.baseChange,
            SmoothCurve.baseChange, φK]
      inv_hom_id := by
        apply pullback.hom_ext <;>
          simp [pK_pb, pC_pb, pK, pC_K, embK, NonDegenerateCurveEmbedding.baseChange,
            SmoothCurve.baseChange, φK] }
  have heBC_fst : eBC.hom ≫ pK = pK_pb := pullback.lift_fst _ _ _
  have heBC_snd : eBC.hom ≫ pC_K = pC_pb := pullback.lift_snd _ _ _
  have heBC_inv_fst : eBC.inv ≫ pK_pb = pK := pullback.lift_fst _ _ _
  have heBC_inv_snd : eBC.inv ≫ pC_pb = pC_K := pullback.lift_snd _ _ _
  let M_U := chartMatrix2 emb.one_le_rank U.idx (qU ≫ U.toChartDomain)
  let zU : Spec (.of K) ⟶ 𝔸(ChartIndex.{u} U.idx; Spec (.of k)) := qU ≫ U.toChart
  have hsame_chart : zU ≫ grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) U.idx =
      z₁ ≫ grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι := by
    dsimp [zU]
    rw [Category.assoc, U.toChart_comp_chartOver, ← Category.assoc, hqU, hq_fac]
  have hsame_toInt :
      (zU ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} U.idx) (Spec (.of k))) ≫
        Grassmannian.chart (r - 1) (r + 1) U.idx =
      p₁ ≫ Grassmannian.chart (r - 1) (r + 1) ι := by
    have h1 := congrArg (fun f : Spec (.of K) ⟶ Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k)) =>
      f ≫ schemeOver.toIntegral (r - 1) (r + 1) (Spec (.of k))) hsame_chart
    simp only [Category.assoc] at h1
    rw [grassmannianChartOver_toIntegral, grassmannianChartOver_toIntegral] at h1
    simpa [← Category.assoc, hz1_snd] using h1
  have hzU_dom : zU ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} U.idx) (Spec (.of k)) =
      qU ≫ U.toChartDomain := by
    dsimp [zU, IncidenceChart.toChartDomain]
    rw [Category.assoc]
  rw [hzU_dom] at hsame_toInt
  have hM_trans := (transitionMatrix2_spec emb.one_le_rank (qU ≫ U.toChartDomain) p₁ hsame_toInt).2
  have hM_trans' := (transitionMatrix2_spec emb.one_le_rank p₁ (qU ≫ U.toChartDomain)
    hsame_toInt.symm).2
  let T_U := transitionMatrix2 emb.one_le_rank U.idx ι (qU ≫ U.toChartDomain)
  let T_ι := transitionMatrix2 emb.one_le_rank ι U.idx p₁
  have hT_mul : T_U * T_ι = 1 := by
    have h1 : M_U.submatrix id (U.idx ∘ Fin.cast h2) =
        (T_U * (T_ι * M_U)).submatrix id (U.idx ∘ Fin.cast h2) :=
      congrArg (fun X : Matrix (Fin 2) (Fin (r + 1)) _ => X.submatrix id (U.idx ∘ Fin.cast h2))
        (show M_U = T_U * (T_ι * M_U) from by
          change chartMatrix2 emb.one_le_rank U.idx (qU ≫ U.toChartDomain) =
            T_U * (T_ι * chartMatrix2 emb.one_le_rank U.idx (qU ≫ U.toChartDomain))
          rw [← hM_trans', ← hM_trans])
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id, Matrix.submatrix_id_id] at h1
    have hself : M_U.submatrix id (U.idx ∘ Fin.cast h2) = 1 :=
      chartMatrix2_self emb.one_le_rank U.idx (qU ≫ U.toChartDomain)
    rw [hself, Matrix.mul_one] at h1
    exact h1.symm
  have hT_det : IsUnit T_U.det := by
    have hdet := congrArg Matrix.det hT_mul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  let σ_pb : Fin 2 → Γ((Scheme.Modules.pullback pC_pb).obj emb.bundle, ⊤) := fun a =>
    ∑ j : Fin (r + 1), pK_pb.appTop (M_U a j) • pullbackGlobalSections pC_pb emb.bundle (emb.sections j)
  let σ_K : Fin 2 → Γ(embK.bundle, ⊤) := fun a =>
    ∑ j : Fin (r + 1), pK.appTop (M_U a j) • embK.sections j
  have hN_inv_right : N * N_inv = 1 := _root_.mul_eq_one_comm.mp hN_inv
  let M_Γ : Matrix (Fin 2) (Fin 2) Γ(Spec (.of K), ⊤) :=
    N.map (Scheme.ΓSpecIso (.of K)).inv.hom
  have hE_mul : M_Γ * E_Γ = 1 := by
    ext a b
    have h1 := congrFun (congrFun hN_inv_right a) b
    simpa [M_Γ, E_Γ, Matrix.mul_apply, ← map_mul, ← map_sum, Matrix.one_apply] using
      congrArg (Scheme.ΓSpecIso (.of K)).inv.hom h1
  have hE_mul' : E_Γ * M_Γ = 1 := _root_.mul_eq_one_comm.mp hE_mul
  have hs_K_eq : ∀ a, σ_K a = ∑ b, pK.appTop (T_U a b) • s' b := fun a => by
    dsimp only [σ_K, s', NonDegenerateCurveEmbedding.scalarOfHom, Function.comp_apply,
      Scheme.Hom.appTop]
    change ∑ j, pK.appTop (M_U a j) • embK.sections j =
      ∑ b, pK.appTop (T_U a b) • ∑ j, pK.appTop ((Scheme.ΓSpecIso (.of K)).inv (M' b j)) •
        embK.sections j
    have hrow : ∀ j, pK.appTop (M_U a j) • embK.sections j =
        ∑ b : Fin 2, pK.appTop (T_U a b) •
          (pK.appTop ((Scheme.ΓSpecIso (.of K)).inv (M' b j)) • embK.sections j) := by
      intro j
      have hentry := congrFun (congrFun hM_trans a) j
      rw [Matrix.mul_apply] at hentry
      have hp1j : ∀ b : Fin 2, chartMatrix2 emb.one_le_rank ι p₁ b j =
          (Scheme.ΓSpecIso (.of K)).inv (M' b j) := fun b => by
        rw [hchart_M']; rfl
      have hexp : M_U a j = ∑ b : Fin 2, T_U a b * (Scheme.ΓSpecIso (.of K)).inv (M' b j) := by
        simpa [M_U, T_U, hp1j] using hentry
      rw [hexp, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, mul_smul]
    rw [Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.smul_sum]
  have hT_ι_mul : T_ι * T_U = 1 := _root_.mul_eq_one_comm.mp hT_mul
  have hTι_det : IsUnit T_ι.det := by
    have hdet := congrArg Matrix.det hT_mul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, (mul_comm T_U.det T_ι.det ▸ hdet)⟩
  have hM_det : IsUnit M_Γ.det := by
    have hdet := congrArg Matrix.det hE_mul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  let A_mat : Matrix (Fin 2) (Fin 2) Γ(Spec (.of K), ⊤) := T_U * E_Γ
  let B_mat : Matrix (Fin 2) (Fin 2) Γ(Spec (.of K), ⊤) := M_Γ * T_ι
  have hAB : A_mat * B_mat = 1 := by
    calc
      (T_U * E_Γ) * (M_Γ * T_ι) = T_U * (E_Γ * M_Γ) * T_ι := by
        simp only [Matrix.mul_assoc]
      _ = T_U * 1 * T_ι := by rw [hE_mul']
      _ = 1 := by rw [Matrix.mul_one, hT_mul]
  have hBA : B_mat * A_mat = 1 := _root_.mul_eq_one_comm.mp hAB
  have hA_det : IsUnit A_mat.det := by
    dsimp [A_mat]; rw [Matrix.det_mul]; exact hT_det.mul hE_det
  have hB_det : IsUnit B_mat.det := by
    dsimp [B_mat]; rw [Matrix.det_mul]; exact hM_det.mul hTι_det
  have hgl_comp_id : ∀ (X₁ X₂ : Matrix (Fin 2) (Fin 2) Γ(Spec (.of K), ⊤))
      (hX₁ : IsUnit X₁.det) (hX₂ : IsUnit X₂.det), X₂ * X₁ = 1 →
      gl2Hom X₁ hX₁ ≫ gl2Hom X₂ hX₂ = 𝟙 (projectiveSpaceOver 1 (Spec (.of K))) := by
    intro X₁ X₂ hX₁ hX₂ hmul
    let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of K)))
    let _ : IsInvertibleModule (projectiveSpaceOver 1 (Spec (.of K))) t₀.bundle := t₀.isInvertible
    let pr := (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K))
    change toProjectiveSpaceOver (fun a => ∑ b, pr.appTop (X₁ a b) • t₀.coord b) _ pr ≫
      gl2Hom X₂ hX₂ = _
    rw [toProjectiveSpaceOver_comp_gl2Hom, ← gl2Hom_one (Spec (.of K))]
    dsimp [gl2Hom]
    apply pullback.hom_ext
    · rw [toProjectiveSpaceOver_fst, toProjectiveSpaceOver_fst]
    · rw [toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
      have hpi_eq : ∀ {s₁ s₂ : Fin 2 → Γ(t₀.bundle, ⊤)} (h : s₁ = s₂)
          {hs₁ : GeneratesStalks s₁} {hs₂ : GeneratesStalks s₂},
          toProjectiveSpaceAtUniverse s₁ hs₁ = toProjectiveSpaceAtUniverse s₂ hs₂ := by
        rintro s₁ s₂ rfl _ _; rfl
      refine hpi_eq (by
        funext a
        have hexp : ∀ b, pr.appTop (X₂ a b) • ∑ c, pr.appTop (X₁ b c) • t₀.coord c =
            ∑ c, pr.appTop (X₂ a b * X₁ b c) • t₀.coord c := fun b => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [smul_smul, map_mul]
        rw [Finset.sum_congr rfl fun b _ => hexp b, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_smul, ← map_sum, ← Matrix.mul_apply, hmul])
  let eGL : projectiveSpaceOver 1 (Spec (.of K)) ≅ projectiveSpaceOver 1 (Spec (.of K)) :=
    { hom := gl2Hom A_mat hA_det
      inv := gl2Hom B_mat hB_det
      hom_inv_id := hgl_comp_id A_mat B_mat hA_det hB_det hBA
      inv_hom_id := hgl_comp_id B_mat A_mat hB_det hA_det hAB }
  let cov := universalCurveCover emb
  let πq := cov.fibre q
  let πp := pencilCurveCover embK M ι hM_unit s hs_eq hs_gen
  let symC := Limits.pullbackSymmetry q (curveFamily emb).str
  let symI := Limits.pullbackSymmetry q (incidenceCurve emb).str
  let eC : ((curveFamily emb).fibre q).toScheme ≅ embK.curve.toScheme :=
    symC.trans (eC_pb.trans eBC)
  let eI : ((incidenceCurve emb).fibre q).toScheme ≅ (projectiveLine K).toScheme :=
    symI.trans (eI_pb.trans eGL.symm)
  have hpb_to_K : eBC.inv ≫ toProjectiveSpaceOver σ_pb hgen_pb pK_pb =
      toProjectiveSpaceOver s hs_gen pK ≫ gl2Hom A_mat hA_det := by
    have hcoord_eq : (fun a => ∑ c, pK.appTop (A_mat a c) • s c) = σ_K := by
      funext a
      rw [hs_K_eq a]
      have hexp : ∀ b : Fin 2, pK.appTop (T_U a b) • s' b =
          ∑ c : Fin 2, pK.appTop (T_U a b * E_Γ b c) • s c := fun b => by
        rw [hs'_eq_mul b, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        change pK.appTop (T_U a b) •
          (pK.appTop (E_Γ b c) • s c) = _
        rw [smul_smul, ← map_mul]
      rw [Finset.sum_congr rfl fun b _ => hexp b, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_smul, ← map_sum, ← Matrix.mul_apply]
    exact pointOfPencilMatrix_pb_to_K emb pK_pb pC_pb eBC heBC_inv_fst heBC_inv_snd
      M_U A_mat hA_det hgen_pb s hs_gen hcoord_eq
  have hsym : πq.toHom ≫ symI.hom =
      symC.hom ≫ Limits.pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    dsimp only [πq, cov, universalCurveCover, RelativeCurveCover.fibre,
      RelativeCurveCover.baseChange, RelativeSmoothCurve.fibre, symC, symI]
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd,
        Category.assoc symC.hom, pullback.lift_fst, ← Category.assoc,
        pullbackSymmetry_hom_comp_fst]
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst,
        Category.assoc symC.hom, pullback.lift_snd, Category.comp_id, Category.comp_id,
        pullbackSymmetry_hom_comp_snd]
  have hcomm_line : (eC_pb.trans eBC).hom ≫ πp.toHom =
      Limits.pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (eI_pb.trans eGL.symm).hom :=
    pointOfPencilMatrix_comm_line eC_pb eBC eI_pb eGL
      (Limits.pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp))
      (toProjectiveSpaceOver σ_pb hgen_pb pK_pb)
      (toProjectiveSpaceOver s hs_gen pK) hpb_to_K hcomm_pb
  have hcomm : πq.toHom ≫ eI.hom = eC.hom ≫ πp.toHom := by
    have h1 : πq.toHom ≫ eI.hom = (πq.toHom ≫ symI.hom) ≫ (eI_pb.trans eGL.symm).hom := by
      dsimp only [eI, πq, cov, RelativeCurveCover.fibre, RelativeCurveCover.baseChange,
        RelativeSmoothCurve.fibre]
      rw [Iso.trans_hom, ← Category.assoc]
    have h4 : symC.hom ≫ ((eC_pb.trans eBC).hom ≫ πp.toHom) = eC.hom ≫ πp.toHom := by
      dsimp only [eC, RelativeSmoothCurve.fibre]
      simp only [Iso.trans_hom, Category.assoc]
    dsimp only [RelativeSmoothCurve.fibre] at h1 hsym h4 ⊢
    refine h1.trans ?_
    refine (congrArg (· ≫ (eI_pb.trans eGL.symm).hom) hsym).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (symC.hom ≫ ·) hcomm_line.symm).trans ?_
    exact h4
  have hiso_iff : πq.IsSimplyBranched ↔ πp.IsSimplyBranched := by
    constructor
    · exact CurveCover.isSimplyBranched_of_isoCover πq πp eC eI hcomm
    · refine CurveCover.isSimplyBranched_of_isoCover πp πq eC.symm eI.symm ?_
      rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← hcomm,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (isSimplyBranched_universalCurveCover_fibre_iff_point emb q hq).symm.trans hiso_iff

set_option backward.isDefEq.respectTransparency false in
/-- Over `k₀ = AlgebraicClosure k`, if `r = 1`, the embedding `C₀ ↪ ℙ¹_{k₀}` itself is an
isomorphism, hence simply branched. -/
theorem exists_simplyBranched_rank_one {k : Type u} [Field k] [CharZero k]
    (emb : NonDegenerateCurveEmbedding k 1) :
    ∃ (q : Spec (.of (AlgebraicClosure k)) ⟶ (basePointFreeOpen emb).toScheme)
      (hq : q ≫ basePointFreeOver emb =
        Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))),
      (curveCoverOfPoint emb q hq).IsSimplyBranched := by
  let k₀ := AlgebraicClosure k
  let emb₀ := emb.baseChange k₀
  let M : Matrix (Fin 2) (Fin (1 + 1)) k₀ := 1
  let ι : Fin ((1 + 1) - (1 - 1)) ↪ Fin (1 + 1) :=
    ⟨Fin.cast (by omega), Fin.cast_injective _⟩
  have hM_unit : IsUnit (M.submatrix id (ι ∘ Fin.cast (by omega : 2 = (1 + 1) - (1 - 1)))).det := by
    have hsub : M.submatrix id (ι ∘ Fin.cast (by omega : 2 = (1 + 1) - (1 - 1))) = 1 := by
      ext a b
      simp [M, ι, Matrix.one_apply]
    rw [hsub, Matrix.det_one]
    exact isUnit_one
  let s : Fin 2 → Γ(emb₀.bundle, ⊤) := fun a =>
    ∑ j : Fin (1 + 1), NonDegenerateCurveEmbedding.scalarOfHom emb₀.curve.str (M a j) • emb₀.sections j
  have hs_eq_emb : s = emb₀.sections := by
    funext a
    dsimp [s]
    rw [Finset.sum_eq_single a]
    · simp [M]
    · intro b _ hba
      simp [M, Matrix.one_apply_ne (Ne.symm hba)]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hs_gen : GeneratesStalks s := by
    rw [hs_eq_emb]
    exact emb₀.generates
  obtain ⟨q, hq, hiff⟩ := pointOfPencilMatrix emb M ι hM_unit (fun _ => rfl) hs_gen
  refine ⟨q, hq, hiff.mpr ?_⟩
  let π := pencilCurveCover emb₀ M ι hM_unit s (fun _ => rfl) hs_gen
  have hp_eq : π.toHom = toProjectiveSpaceOver emb₀.sections emb₀.generates emb₀.curve.str := by
    apply pullback.hom_ext
    · dsimp [π, pencilCurveCover]
      exact (toProjectiveSpaceOver_fst s hs_gen emb₀.curve.str).trans
        (toProjectiveSpaceOver_fst emb₀.sections emb₀.generates emb₀.curve.str).symm
    · dsimp [π, pencilCurveCover]
      rw [toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
      have hpi_eq : ∀ {s₁ s₂ : Fin 2 → Γ(emb₀.bundle, ⊤)} (h : s₁ = s₂)
          {hs₁ : GeneratesStalks s₁} {hs₂ : GeneratesStalks s₂},
          toProjectiveSpaceAtUniverse s₁ hs₁ = toProjectiveSpaceAtUniverse s₂ hs₂ := by
        rintro s₁ s₂ rfl _ _; rfl
      exact hpi_eq hs_eq_emb
  have hclosed : IsClosedImmersion π.toHom := by
    rw [hp_eq]
    exact emb₀.isClosedImmersion
  have _ : IsReduced (projectiveLine k₀).toScheme := by
    have _ : IsIntegral (projectiveLine k₀).toScheme := smoothCurve_isIntegral (projectiveLine k₀)
    infer_instance
  have _ : IsIso π.toHom := isIso_of_isClosedImmersion_of_surjective π.toHom
  have _ : Etale π.toHom := inferInstance
  refine ⟨fun gp _ => isEtaleAtGeomPoint_of_etaleProj π gp inferInstance,
    fun gp => Or.inl (isEtaleAtGeomPoint_of_etaleProj π gp inferInstance)⟩

/-- Automorphism of `ℙⁿ_S` over `S` determined by an invertible `(n + 1) × (n + 1)` matrix over
`Γ(S, ⊤)`. -/
def glHom (n : ℕ) {S : Scheme.{u}} (E : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(S, ⊤))
    (hE : IsUnit E.det) :
    projectiveSpaceOver n S ⟶ projectiveSpaceOver n S :=
  let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse n S)
  let _ : IsInvertibleModule (projectiveSpaceOver n S) t₀.bundle := t₀.isInvertible
  let p := (projectiveSpaceOver n S ↘ S)
  toProjectiveSpaceOver (fun a => ∑ b, p.appTop (E a b) • t₀.coord b)
    (generatesStalks_matrixMul p E hE t₀.generates) p

/-- Projective linear automorphism `glHom n E hE` commutes with the structure morphism to `S`. -/
@[reassoc (attr := simp)]
theorem glHom_over (n : ℕ) {S : Scheme.{u}}
    (E : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(S, ⊤)) (hE : IsUnit E.det) :
    glHom n E hE ≫ (projectiveSpaceOver n S ↘ S) = (projectiveSpaceOver n S ↘ S) :=
  toProjectiveSpaceOver_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Post-composing `toProjectiveSpaceOver s` with `glHom n E hE` corresponds to transforming the
generating sections `s` by the matrix `E`. -/
theorem toProjectiveSpaceOver_comp_glHom {n : ℕ} {X S : Scheme.{u}} (f : X ⟶ S)
    {L : X.Modules} [IsInvertibleModule X L]
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (E : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(S, ⊤)) (hE : IsUnit E.det) :
    toProjectiveSpaceOver s hs f ≫ glHom n E hE =
      toProjectiveSpaceOver (fun a => ∑ b, f.appTop (E a b) • s b)
        (generatesStalks_matrixMul f E hE hs) f := by
  let g := toProjectiveSpaceOver s hs f
  let p := (projectiveSpaceOver n S ↘ S)
  let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse n S)
  let _ : IsInvertibleModule (projectiveSpaceOver n S) t₀.bundle := t₀.isInvertible
  let tE : GeneratingTuple (projectiveSpaceOver n S) n :=
    ⟨t₀.bundle, t₀.isInvertible, fun a => ∑ b, p.appTop (E a b) • t₀.coord b,
      generatesStalks_matrixMul p E hE t₀.generates⟩
  apply pullback.hom_ext
  · change (g ≫ glHom n E hE) ≫ p = _
    dsimp only [g, p]
    rw [Category.assoc, glHom_over]
    exact (toProjectiveSpaceOver_fst s hs f).trans
      (toProjectiveSpaceOver_fst (fun a => ∑ b, f.appTop (E a b) • s b) _ f).symm
  · change (g ≫ glHom n E hE) ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceOver (fun a => ∑ b, f.appTop (E a b) • s b) _ f ≫
        projectiveSpaceOver.toIntegralAtUniverse n S
    dsimp only [g, glHom]
    rw [Category.assoc, toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
    have hg_iso : Isomorphic (pullbackTuple g t₀) ⟨L, inferInstance, s, hs⟩ := by
      have heq0 : pointsOfHom (projectiveSpaceOver.toIntegralAtUniverse n S) =
          Quotient.mk (setoid (projectiveSpaceOver n S) n) t₀ := rfl
      have heq1 := pointsOfHom_toProjectiveSpaceAtUniverse s hs
      have hcomp := pointsOfHom_comp g (projectiveSpaceOver.toIntegralAtUniverse n S)
      rw [toProjectiveSpaceOver_snd] at hcomp
      have heq_pb : pointsOfHom (toProjectiveSpaceAtUniverse s hs) =
          Quotient.mk (setoid X n) (pullbackTuple g t₀) := by
        rw [hcomp, heq0, pullbackPoints_mk]
      exact Quotient.exact (heq_pb.symm.trans heq1)
    have hg_cross : CrossMultiplies (pullbackTuple g t₀).coord s :=
      crossMultiplies_of_isomorphic hg_iso
    have hcompE : g ≫ toProjectiveSpaceAtUniverse tE.coord tE.generates =
        toProjectiveSpaceAtUniverse (pullbackTuple g tE).coord (pullbackTuple g tE).generates := by
      apply pointsOfHom_injective
      have heq := pointsOfHom_toProjectiveSpaceAtUniverse tE.coord tE.generates
      rw [pointsOfHom_comp, heq, pullbackPoints_mk]
      exact (pointsOfHom_toProjectiveSpaceAtUniverse (pullbackTuple g tE).coord
        (pullbackTuple g tE).generates).symm
    rw [hcompE]
    refine toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ ?_
    have hcoord : (pullbackTuple g tE).coord =
        fun a => ∑ b, f.appTop (E a b) • (pullbackTuple g t₀).coord b := by
      funext a
      change pullbackGlobalSections g t₀.bundle (∑ b, p.appTop (E a b) • t₀.coord b) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pullbackGlobalSections_smul]
      have hfg : g.appTop (p.appTop (E a b)) = f.appTop (E a b) := by
        have hc : (g ≫ p).appTop = p.appTop ≫ g.appTop := Scheme.Hom.comp_appTop g p
        rw [show g ≫ p = f from toProjectiveSpaceOver_fst s hs f] at hc
        exact congrArg (fun q : Γ(S, ⊤) ⟶ Γ(X, ⊤) => q (E a b)) hc.symm
      rw [hfg]
      rfl
    rw [hcoord]
    exact crossMultiplies_matrixMul (fun a b => f.appTop (E a b)) hg_cross

set_option backward.isDefEq.respectTransparency false in
/-- Every invertible matrix `E ∈ GL_{n+1}(Γ(S, ⊤))` induces an isomorphism `glHom n E hE` of
`ℙⁿ_S`. -/
theorem isIso_glHom (n : ℕ) {S : Scheme.{u}}
    (E : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(S, ⊤)) (hE : IsUnit E.det) :
    IsIso (glHom n E hE) := by
  obtain ⟨E_inv, hE_inv⟩ := ((Matrix.isUnit_iff_isUnit_det E).mpr hE).exists_left_inv
  have hE_right : E * E_inv = 1 := _root_.mul_eq_one_comm.mp hE_inv
  have hEinv_det : IsUnit E_inv.det := by
    have hdet := congrArg Matrix.det hE_inv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  have hcomp_id : ∀ (X₁ X₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) Γ(S, ⊤))
      (hX₁ : IsUnit X₁.det) (hX₂ : IsUnit X₂.det), X₂ * X₁ = 1 →
      glHom n X₁ hX₁ ≫ glHom n X₂ hX₂ = 𝟙 (projectiveSpaceOver n S) := by
    intro X₁ X₂ hX₁ hX₂ hmul
    let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse n S)
    let _ : IsInvertibleModule (projectiveSpaceOver n S) t₀.bundle := t₀.isInvertible
    let p := (projectiveSpaceOver n S ↘ S)
    change toProjectiveSpaceOver (fun a => ∑ b, p.appTop (X₁ a b) • t₀.coord b) _ p ≫
      glHom n X₂ hX₂ = _
    rw [toProjectiveSpaceOver_comp_glHom]
    apply pullback.hom_ext
    · dsimp only [p]
      exact (toProjectiveSpaceOver_fst _ _ p).trans (Category.id_comp p).symm
    · rw [Category.id_comp, toProjectiveSpaceOver_snd]
      have hcoord : (fun a => ∑ b, p.appTop (X₂ a b) • ∑ c, p.appTop (X₁ b c) • t₀.coord c) =
          t₀.coord := by
        funext a
        have hexp : ∀ b, p.appTop (X₂ a b) • ∑ c, p.appTop (X₁ b c) • t₀.coord c =
            ∑ c, p.appTop (X₂ a b * X₁ b c) • t₀.coord c := fun b => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [smul_smul, map_mul]
        rw [Finset.sum_congr rfl fun b _ => hexp b, Finset.sum_comm]
        have hcol : ∀ c, ∑ b, p.appTop (X₂ a b * X₁ b c) • t₀.coord c =
            p.appTop ((X₂ * X₁) a c) • t₀.coord c := fun c => by
          rw [← Finset.sum_smul, ← map_sum, Matrix.mul_apply]
        rw [Finset.sum_congr rfl fun c _ => hcol c, hmul, Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [Matrix.one_apply_ne (Ne.symm hca)]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      have hpi_eq : ∀ {s₁ s₂ : Fin (n + 1) → Γ(t₀.bundle, ⊤)} (h : s₁ = s₂)
          {hs₁ : GeneratesStalks s₁} {hs₂ : GeneratesStalks s₂},
          toProjectiveSpaceAtUniverse s₁ hs₁ = toProjectiveSpaceAtUniverse s₂ hs₂ := by
        rintro s₁ s₂ rfl _ _; rfl
      rw [hpi_eq hcoord (hs₂ := t₀.generates)]
      exact eq_of_isPinned (ι_toProjectiveSpaceAtUniverse t₀.coord t₀.generates)
        (isPinned_tautological _)
  exact ⟨glHom n E_inv hEinv_det, hcomp_id E E_inv hE hEinv_det hE_inv,
    hcomp_id E_inv E hEinv_det hE hE_right⟩

/-- Any non-generic point `z` of a `SmoothCurve K` is closed and its stalk is a discrete
valuation ring. -/
theorem isClosed_and_isDVR_stalk_of_ne_genericPoint {K : Type u} [Field K] (C : SmoothCurve K)
    (z : C.toScheme) (hz : z ≠ genericPoint C.toScheme) :
    IsClosed ({z} : Set C.toScheme) ∧ IsDiscreteValuationRing (C.toScheme.presheaf.stalk z) := by
  have hcl_ne : closure ({z} : Set C.toScheme) ≠ Set.univ := fun huniv =>
    hz (IsGenericPoint.eq (genericPoint_spec C.toScheme)
      (isGenericPoint_def.mpr huniv)).symm
  have hcl : IsClosed ({z} : Set C.toScheme) := by
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro w hw
    by_contra hw_ne
    have _ : IrreducibleSpace C.toScheme :=
      irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace C.str
    let Xw : IrreducibleCloseds C.toScheme :=
      ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
    let Xz : IrreducibleCloseds C.toScheme :=
      ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hle : Xw ≤ Xz := closure_minimal (Set.singleton_subset_iff.mpr hw) isClosed_closure
    have hne_wz : Xw ≠ Xz := fun heq => by
      have hcar : (closure {w} : Set C.toScheme) = closure {z} :=
        congrArg IrreducibleCloseds.carrier heq
      exact hw_ne (inseparable_iff_mem_closure.mpr
        ⟨hw, by rw [hcar]; exact subset_closure rfl⟩).eq
    let topI : IrreducibleCloseds C.toScheme :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
    have hlt_top : Xz < topI := lt_of_le_of_ne (Set.subset_univ _) fun htop =>
      hcl_ne (congrArg IrreducibleCloseds.carrier htop)
    let ser : LTSeries (IrreducibleCloseds C.toScheme) :=
      ⟨2, ![Xw, Xz, topI], fun i => by fin_cases i <;> [exact lt_of_le_of_ne hle hne_wz; exact hlt_top]⟩
    have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim C.toScheme :=
      le_iSup (fun s : LTSeries (IrreducibleCloseds C.toScheme) => (s.length : WithBot ℕ∞)) ser
    rw [smoothCurve_topologicalKrullDim_eq_one C] at h2
    norm_num at h2
  refine ⟨hcl, ?_⟩
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  let R := Γ(C.toScheme, U)
  have _ : IsIntegral C.toScheme := smoothCurve_isIntegral C
  have _ : IsDomain R := isDomain_sections_of_isIntegral U ⟨z, hzU⟩
  have _ : IsNoetherianRing (C.toScheme.presheaf.stalk z) := by
    have _ : IsLocallyNoetherian C.toScheme := LocallyOfFiniteType.isLocallyNoetherian C.str
    infer_instance
  let p := hU.primeIdealOf ⟨z, hzU⟩
  have hp_max : p.asIdeal.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨z, hzU⟩ hcl
  have hp_ne_bot : p.asIdeal ≠ ⊥ := by
    intro hbot
    apply hcl_ne
    have hpt_bot : p = ⊥ := PrimeSpectrum.ext hbot
    have hU_gen : IsGenericPoint (⟨z, hzU⟩ : U) Set.univ := by
      rw [isGenericPoint_def]
      let ptU : U.toScheme := ⟨z, hzU⟩
      have hspec : IsGenericPoint p Set.univ := by
        rw [hpt_bot, isGenericPoint_def, PrimeSpectrum.closure_singleton]
        exact PrimeSpectrum.zeroLocus_bot
      let ptSpec : Spec Γ(C.toScheme, U) := p
      have hspec' : closure ({ptSpec} : Set (Spec Γ(C.toScheme, U))) = Set.univ := hspec
      have hcl_im := hU.isoSpec.symm.hom.homeomorph.image_closure ({ptSpec} : Set (Spec Γ(C.toScheme, U)))
      rw [hspec', Set.image_univ, Set.image_singleton,
        hU.isoSpec.symm.hom.homeomorph.surjective.range_eq] at hcl_im
      have hid : hU.isoSpec.inv (hU.isoSpec.hom ptU) = ptU := by
        rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
        rfl
      have hcl_U : closure ({ptU} : Set U.toScheme) = Set.univ := by
        simpa [ptSpec, ptU, p, IsAffineOpen.primeIdealOf, hid] using hcl_im.symm
      exact hcl_U
    have hz_in : genericPoint C.toScheme ∈ U := by
      by_contra hnot
      have hU_ne : (U : Set C.toScheme) = ∅ := by
        ext w
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hwU
        have : genericPoint C.toScheme ∈ U := by
          by_contra hnot2
          have hmem : w ∈ closure {genericPoint C.toScheme} := by
            rw [genericPoint_closure C.toScheme]
            exact Set.mem_univ w
          obtain ⟨t, ht1, ht2⟩ := mem_closure_iff.mp hmem _ U.isOpen hwU
          rw [Set.mem_singleton_iff] at ht2
          exact hnot2 (ht2 ▸ ht1)
        exact hnot this
      exact (Set.notMem_empty z) (hU_ne ▸ hzU)
    have hcl_U : (U : Set C.toScheme) ⊆ closure {z} := by
      intro w hwU
      have hU_cl : (⟨w, hwU⟩ : U) ∈ closure ({(⟨z, hzU⟩ : U)} : Set U) :=
        hU_gen ▸ Set.mem_univ _
      exact closure_minimal
        (Set.singleton_subset_iff.mpr (Set.mem_preimage.mpr (subset_closure (Set.mem_singleton z))))
        (isClosed_closure.preimage continuous_subtype_val) hU_cl
    have heq_univ : closure ({z} : Set C.toScheme) = Set.univ := by
      have hgen_cl : genericPoint C.toScheme ∈ closure {z} := hcl_U hz_in
      refine Set.eq_univ_of_univ_subset ?_
      rw [← genericPoint_closure C.toScheme]
      exact closure_minimal (Set.singleton_subset_iff.mpr hgen_cl) isClosed_closure
    exact heq_univ
  let S := C.toScheme.presheaf.stalk z
  let _ : Algebra R S := C.toScheme.presheaf.algebra_section_stalk ⟨z, hzU⟩
  have _ : IsLocalization.AtPrime S p.asIdeal := hU.isLocalization_stalk ⟨z, hzU⟩
  have _ : IsDomain S := IsLocalization.isDomain_of_atPrime S p.asIdeal
  have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 _
  have _ : IsRegularLocalRing S := isRegularLocalRing_stalk_of_smooth_over_field C.str z
  have hdim_le : ringKrullDim S ≤ 1 := by
    have heq_dim : ringKrullDim S = ringKrullDim (Localization.AtPrime p.asIdeal) :=
      ringKrullDim_eq_of_ringEquiv
        (IsLocalization.algEquiv p.asIdeal.primeCompl S
          (Localization.AtPrime p.asIdeal)).toRingEquiv
    rw [heq_dim, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    refine iSup_le fun s => ?_
    let comapEmb : PrimeSpectrum (Localization.AtPrime p.asIdeal) ↪o PrimeSpectrum R :=
      ⟨⟨PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal)),
        PrimeSpectrum.localization_comap_injective (Localization.AtPrime p.asIdeal)
          p.asIdeal.primeCompl⟩,
        fun {a b} => by
          change a.asIdeal.comap (algebraMap R _) ≤ b.asIdeal.comap (algebraMap R _) ↔
            a.asIdeal ≤ b.asIdeal
          constructor
          · intro h x hx
            obtain ⟨⟨r, t⟩, hx_mk⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl x
            dsimp only at hx hx_mk
            rw [← hx_mk] at hx ⊢
            have hmul : IsLocalization.mk' (Localization.AtPrime p.asIdeal) r t *
                algebraMap R _ t.1 = algebraMap R _ r := by
              rw [mul_comm]
              exact IsLocalization.mk'_spec' (Localization.AtPrime p.asIdeal) r t
            have hr : r ∈ a.asIdeal.comap (algebraMap R _) := by
              change algebraMap R _ r ∈ a.asIdeal
              rw [← hmul]
              exact a.asIdeal.mul_mem_right _ hx
            have hrb : algebraMap R (Localization.AtPrime p.asIdeal) r ∈ b.asIdeal := h hr
            obtain ⟨ut, hut⟩ := IsLocalization.map_units (Localization.AtPrime p.asIdeal) t
            have hx_eq : IsLocalization.mk' (Localization.AtPrime p.asIdeal) r t =
                algebraMap R _ r * ↑ut⁻¹ :=
              IsUnit.mul_right_cancel ⟨ut, hut⟩ (by
                calc IsLocalization.mk' (Localization.AtPrime p.asIdeal) r t * algebraMap R _ t.1
                    = algebraMap R _ r := hmul
                  _ = algebraMap R _ r * (↑ut⁻¹ * algebraMap R _ t.1) := by
                        rw [show algebraMap R (Localization.AtPrime p.asIdeal) t.1 = ↑ut from hut.symm,
                          Units.inv_mul, mul_one]
                  _ = (algebraMap R _ r * ↑ut⁻¹) * algebraMap R _ t.1 := (mul_assoc _ _ _).symm)
            rw [show IsLocalization.mk' (Localization.AtPrime p.asIdeal) r t =
              algebraMap R _ r * ↑ut⁻¹ from hx_eq]
            exact b.asIdeal.mul_mem_right _ hrb
          · exact fun h => Ideal.comap_mono h⟩
    let eIrred := (PrimeSpectrum.pointsEquivIrreducibleCloseds
      (Localization.AtPrime p.asIdeal)).symm
    let qPt : Fin (s.length + 1) → PrimeSpectrum (Localization.AtPrime p.asIdeal) :=
      fun i => OrderDual.ofDual (eIrred (s i))
    let mkIrred : Fin (s.length + 1) → IrreducibleCloseds C.toScheme := fun i =>
      ⟨closure {U.ι (hU.isoSpec.inv (comapEmb (qPt i)))},
        isIrreducible_singleton.closure, isClosed_closure⟩
    have hstrict : StrictMono mkIrred := by
      intro i j hij
      have hq_lt : qPt j < qPt i := eIrred.strictMono (s.strictMono hij)
      have hc_lt : comapEmb (qPt j) < comapEmb (qPt i) := comapEmb.strictMono hq_lt
      have hmem_spec : (comapEmb (qPt i) : Spec R) ∈
          closure ({(comapEmb (qPt j) : Spec R)} : Set (Spec R)) := by
        change comapEmb (qPt i) ∈ closure ({comapEmb (qPt j)} : Set (PrimeSpectrum R))
        rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
        exact hc_lt.le
      have him_U : hU.isoSpec.inv (comapEmb (qPt i)) ∈
          closure ({hU.isoSpec.inv (comapEmb (qPt j))} : Set U.toScheme) :=
        closure_minimal
          (Set.singleton_subset_iff.mpr (Set.mem_preimage.mpr
            (subset_closure (Set.mem_singleton (hU.isoSpec.inv (comapEmb (qPt j)))))))
          (isClosed_closure.preimage hU.isoSpec.inv.continuous) hmem_spec
      have him_C : U.ι (hU.isoSpec.inv (comapEmb (qPt i))) ∈
          closure ({U.ι (hU.isoSpec.inv (comapEmb (qPt j)))} : Set C.toScheme) := by
        have hsub := image_closure_subset_closure_image U.ι.continuous
          (Set.mem_image_of_mem U.ι.base him_U)
        simpa [Set.image_singleton] using hsub
      have hle_C : mkIrred i ≤ mkIrred j :=
        closure_minimal (Set.singleton_subset_iff.mpr him_C) isClosed_closure
      refine lt_of_le_of_ne hle_C fun heq => hc_lt.ne ?_
      have hcar : (closure {U.ι (hU.isoSpec.inv (comapEmb (qPt i)))} : Set C.toScheme) =
          closure {U.ι (hU.isoSpec.inv (comapEmb (qPt j)))} :=
        congrArg IrreducibleCloseds.carrier heq
      have heq_pt : U.ι (hU.isoSpec.inv (comapEmb (qPt i))) =
          U.ι (hU.isoSpec.inv (comapEmb (qPt j))) :=
        (inseparable_iff_mem_closure.mpr ⟨him_C,
          by rw [hcar]; exact subset_closure rfl⟩).eq
      exact (hU.isoSpec.inv.homeomorph.injective (U.ι.isOpenEmbedding.injective heq_pt)).symm
    let serC : LTSeries (IrreducibleCloseds C.toScheme) :=
      ⟨s.length, mkIrred, fun _ => hstrict Fin.castSucc_lt_succ⟩
    have hleC : (s.length : WithBot ℕ∞) ≤ topologicalKrullDim C.toScheme :=
      le_iSup (fun t : LTSeries (IrreducibleCloseds C.toScheme) => (t.length : WithBot ℕ∞)) serC
    rwa [smoothCurve_topologicalKrullDim_eq_one C] at hleC
  have hnot_field : ¬ IsField S := by
    intro hF
    let _ := hF.toField
    have hmax_bot : IsLocalRing.maximalIdeal S = ⊥ := IsLocalRing.maximalIdeal_eq_bot
    obtain ⟨r, hrp, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_ne_bot
    have hr_inj : algebraMap R S r ≠ 0 := by
      have hinj := IsLocalization.injective S p.asIdeal.primeCompl_le_nonZeroDivisors
      intro h0
      exact hr0 (hinj (h0.trans (map_zero _).symm))
    have hr_mem : algebraMap R S r ∈ IsLocalRing.maximalIdeal S := by
      have hloc_map := IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S) p.asIdeal
      rw [← hloc_map]
      exact Ideal.mem_map_of_mem _ hrp
    rw [hmax_bot, Ideal.mem_bot] at hr_mem
    exact hr_inj hr_mem
  have hdim_one : ringKrullDim S = 1 := by
    refine le_antisymm hdim_le ?_
    have hlt_max : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum S) <
        ⟨IsLocalRing.maximalIdeal S, (IsLocalRing.maximalIdeal.isMaximal S).isPrime⟩ := by
      change (⊥ : Ideal S) < IsLocalRing.maximalIdeal S
      rw [bot_lt_iff_ne_bot]
      intro hbot
      exact hnot_field (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot)
    let Xmax : IrreducibleCloseds (PrimeSpectrum S) :=
      ⟨closure ({⟨IsLocalRing.maximalIdeal S, (IsLocalRing.maximalIdeal.isMaximal S).isPrime⟩} :
        Set (PrimeSpectrum S)), isIrreducible_singleton.closure, isClosed_closure⟩
    let Xbot : IrreducibleCloseds (PrimeSpectrum S) :=
      ⟨closure ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum S)),
        isIrreducible_singleton.closure, isClosed_closure⟩
    have hlt_irred : Xmax < Xbot := by
      refine lt_of_le_of_ne ?_ ?_
      · refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
        change (⟨IsLocalRing.maximalIdeal S, (IsLocalRing.maximalIdeal.isMaximal S).isPrime⟩ :
            PrimeSpectrum S) ∈ closure ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum S))
        rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
        change (⊥ : Ideal S) ≤ IsLocalRing.maximalIdeal S
        exact bot_le
      · intro heq
        have hmem_bot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum S) ∈ Xmax.carrier := by
          rw [congrArg IrreducibleCloseds.carrier heq]
          exact subset_closure rfl
        change (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum S) ∈ closure _ at hmem_bot
        rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus] at hmem_bot
        exact hlt_max.not_ge hmem_bot
    let serS : LTSeries (IrreducibleCloseds (PrimeSpectrum S)) :=
      ⟨1, ![Xmax, Xbot], fun i => by fin_cases i; exact hlt_irred⟩
    have hle1 : (1 : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum S) :=
      le_iSup (fun t : LTSeries (IrreducibleCloseds (PrimeSpectrum S)) => (t.length : WithBot ℕ∞)) serS
    rwa [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hle1
  have hfin_cot : (Module.finrank (IsLocalRing.ResidueField S)
      (IsLocalRing.CotangentSpace S) : WithBot ℕ∞) = 1 := by
    rw [← hdim_one]
    exact (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance
  have hfin_one : Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) = 1 :=
    ENat.natCast_inj.mp (WithBot.coe_injective (by simpa using hfin_cot))
  exact (IsLocalRing.finrank_CotangentSpace_eq_one_iff).mp hfin_one

/-- Subspace avoidance over an infinite field: a finite collection of proper subspaces of `K^n`
does not cover `K^n`. -/
theorem exists_avoid_finite_subspaces {K : Type u} [Field K] [Infinite K] (n : ℕ)
    (S_list : Finset (Submodule K (Fin n → K))) (hproper : ∀ V ∈ S_list, V ≠ ⊤) :
    ∃ c : Fin n → K, ∀ V ∈ S_list, c ∉ V := by
  classical
  induction S_list using Finset.induction with
  | empty => exact ⟨0, fun V hV => (Finset.notMem_empty V hV).elim⟩
  | @insert V₀ S' hnot ih =>
    have hS' : ∀ V ∈ S', V ≠ ⊤ := fun V hV => hproper V (Finset.mem_insert_of_mem hV)
    obtain ⟨u, hu⟩ := ih hS'
    by_cases hu0 : u ∉ V₀
    · refine ⟨u, fun V hV => ?_⟩
      rcases Finset.mem_insert.mp hV with rfl | hV'
      · exact hu0
      · exact hu V hV'
    · rw [not_not] at hu0
      have hV0_ne : V₀ ≠ ⊤ := hproper V₀ (Finset.mem_insert_self V₀ S')
      have ⟨v, hv⟩ : ∃ v, v ∉ V₀ := by
        by_contra hnone
        exact hV0_ne (le_antisymm le_top fun v _ => by_contra fun hv => hnone ⟨v, hv⟩)
      have hfin_bad : ({0} ∪ (⋃ W ∈ S', {t : K | u + t • v ∈ W}) : Set K).Finite := by
        refine (Set.finite_singleton 0).union ?_
        refine S'.finite_toSet.biUnion fun W hW => ?_
        refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
        by_contra hne
        have hdiff : (t₁ - t₂) • v ∈ W := by
          have : (u + t₁ • v) - (u + t₂ • v) ∈ W := W.sub_mem ht₁ ht₂
          simpa [sub_smul] using this
        have hvW : v ∈ W := by
          have := W.smul_mem (t₁ - t₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have huW : u ∈ W := by
          have := W.sub_mem ht₁ (W.smul_mem t₁ hvW)
          simpa using this
        exact hu W hW huW
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin_bad).nonempty
      have ht0 : t ≠ 0 := fun h0 => ht.2 (Or.inl h0)
      refine ⟨u + t • v, fun V hV hmem => ?_⟩
      rcases Finset.mem_insert.mp hV with hV0 | hV'
      · have hmem0 : u + t • v ∈ V₀ := hV0 ▸ hmem
        have htv : t • v ∈ V₀ := by
          have := V₀.sub_mem hmem0 hu0
          simpa using this
        have : v ∈ V₀ := by
          have := V₀.smul_mem t⁻¹ htv
          rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
        exact hv this
      · exact ht.2 (Or.inr (Set.mem_biUnion hV' hmem))

/-- Second-order truncated power series `R[ε]/(ε³)` represented as triples `(c0, c1, c2)`. -/
@[ext]
structure Jet2 (R : Type u) where
  c0 : R
  c1 : R
  c2 : R

namespace Jet2

instance {R : Type u} [Add R] : Add (Jet2 R) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩

instance {R : Type u} [Zero R] : Zero (Jet2 R) := ⟨⟨0, 0, 0⟩⟩

instance {R : Type u} [Neg R] : Neg (Jet2 R) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩

instance {R : Type u} [Sub R] : Sub (Jet2 R) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩

instance {R : Type u} [CommRing R] : Mul (Jet2 R) :=
  ⟨fun x y => ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0,
    x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩⟩

instance {R : Type u} [Zero R] [One R] : One (Jet2 R) := ⟨⟨1, 0, 0⟩⟩

instance {R : Type u} [CommRing R] : CommRing (Jet2 R) where
  add := (· + ·)
  add_assoc a b c := Jet2.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero := 0
  zero_add a := Jet2.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := Jet2.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b :=
    Jet2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul := zsmulRec
  neg_add_cancel a := Jet2.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := Jet2.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul := (· * ·)
  left_distrib a b c :=
    Jet2.ext (mul_add _ _ _)
      (by show a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) =
        (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring)
      (by show a.c0 * (b.c2 + c.c2) + a.c1 * (b.c1 + c.c1) + a.c2 * (b.c0 + c.c0) =
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) + (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0); ring)
  right_distrib a b c :=
    Jet2.ext (add_mul _ _ _)
      (by show (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 =
        (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring)
      (by show (a.c0 + b.c0) * c.c2 + (a.c1 + b.c1) * c.c1 + (a.c2 + b.c2) * c.c0 =
        (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0) + (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0); ring)
  zero_mul a :=
    Jet2.ext (zero_mul _)
      (by show 0 * a.c1 + 0 * a.c0 = 0; ring)
      (by show 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = 0; ring)
  mul_zero a :=
    Jet2.ext (mul_zero _)
      (by show a.c0 * 0 + a.c1 * 0 = 0; ring)
      (by show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 = 0; ring)
  mul_assoc a b c :=
    Jet2.ext (mul_assoc _ _ _)
      (by show (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring)
      (by show (a.c0 * b.c0) * c.c2 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c1 +
          (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c0 =
        a.c0 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) +
          a.c1 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c2 * (b.c0 * c.c0); ring)
  one := 1
  one_mul a :=
    Jet2.ext (one_mul _)
      (by show 1 * a.c1 + 0 * a.c0 = a.c1; ring)
      (by show 1 * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c2; ring)
  mul_one a :=
    Jet2.ext (mul_one _)
      (by show a.c0 * 0 + a.c1 * 1 = a.c1; ring)
      (by show a.c0 * 0 + a.c1 * 0 + a.c2 * 1 = a.c2; ring)
  mul_comm a b :=
    Jet2.ext (mul_comm _ _)
      (by show a.c0 * b.c1 + a.c1 * b.c0 = b.c0 * a.c1 + b.c1 * a.c0; ring)
      (by show a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 =
        b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0; ring)
  natCast n := ⟨n, 0, 0⟩
  natCast_zero := Jet2.ext Nat.cast_zero rfl rfl
  natCast_succ n := Jet2.ext (Nat.cast_succ n) (add_zero _).symm (add_zero _).symm
  intCast n := ⟨n, 0, 0⟩
  intCast_ofNat n := Jet2.ext (Int.cast_natCast n) rfl rfl
  intCast_negSucc n := Jet2.ext (Int.cast_negSucc n) neg_zero.symm neg_zero.symm

instance {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] : Algebra S (Jet2 R) :=
  RingHom.toAlgebra
    { toFun := fun s => ⟨algebraMap S R s, 0, 0⟩
      map_one' := Jet2.ext (map_one _) rfl rfl
      map_mul' := fun a b =>
        Jet2.ext (map_mul _ a b)
          (by show _ = _ * 0 + 0 * _; ring)
          (by show _ = _ * 0 + 0 * 0 + 0 * _; ring)
      map_zero' := Jet2.ext (map_zero _) rfl rfl
      map_add' := fun a b => Jet2.ext (map_add _ a b) (add_zero _).symm (add_zero _).symm }

@[simp] theorem algebraMap_c0 {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (s : S) :
    (algebraMap S (Jet2 R) s).c0 = algebraMap S R s := rfl
@[simp] theorem algebraMap_c1 {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (s : S) :
    (algebraMap S (Jet2 R) s).c1 = 0 := rfl
@[simp] theorem algebraMap_c2 {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (s : S) :
    (algebraMap S (Jet2 R) s).c2 = 0 := rfl

/-- A 2-jet `x : Jet2 R` is a unit whenever its constant term `x.c0` is a unit. -/
theorem isUnit_of_isUnit_c0 {R : Type u} [CommRing R] {x : Jet2 R} (hx : IsUnit x.c0) :
    IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  let u₁ : R := (u : R)
  let v₁ : R := (↑u⁻¹ : R)
  have huv : u₁ * v₁ = 1 := u.mul_inv
  refine ⟨⟨x, ⟨v₁, -v₁ ^ 2 * x.c1, v₁ ^ 3 * x.c1 ^ 2 - v₁ ^ 2 * x.c2⟩, ?_, ?_⟩, rfl⟩
  · refine Jet2.ext ?_ ?_ ?_
    · change x.c0 * v₁ = 1
      rw [← hu]
      exact huv
    · show x.c0 * (-v₁ ^ 2 * x.c1) + x.c1 * v₁ = 0
      rw [← hu]
      calc u₁ * (-v₁ ^ 2 * x.c1) + x.c1 * v₁
          = (1 - u₁ * v₁) * (v₁ * x.c1) := by ring
        _ = 0 := by rw [huv]; ring
    · show x.c0 * (v₁ ^ 3 * x.c1 ^ 2 - v₁ ^ 2 * x.c2) +
        x.c1 * (-v₁ ^ 2 * x.c1) + x.c2 * v₁ = 0
      rw [← hu]
      calc u₁ * (v₁ ^ 3 * x.c1 ^ 2 - v₁ ^ 2 * x.c2) + x.c1 * (-v₁ ^ 2 * x.c1) + x.c2 * v₁
          = (1 - u₁ * v₁) * (v₁ * x.c2 - v₁ ^ 2 * x.c1 ^ 2) := by ring
        _ = 0 := by rw [huv]; ring
  · refine Jet2.ext ?_ ?_ ?_
    · change v₁ * x.c0 = 1
      rw [← hu]
      exact u.inv_mul
    · show v₁ * x.c1 + (-v₁ ^ 2 * x.c1) * x.c0 = 0
      rw [← hu]
      calc v₁ * x.c1 + (-v₁ ^ 2 * x.c1) * u₁
          = (1 - u₁ * v₁) * (v₁ * x.c1) := by ring
        _ = 0 := by rw [huv]; ring
    · show v₁ * x.c2 + (-v₁ ^ 2 * x.c1) * x.c1 +
        (v₁ ^ 3 * x.c1 ^ 2 - v₁ ^ 2 * x.c2) * x.c0 = 0
      rw [← hu]
      calc v₁ * x.c2 + (-v₁ ^ 2 * x.c1) * x.c1 +
          (v₁ ^ 3 * x.c1 ^ 2 - v₁ ^ 2 * x.c2) * u₁
          = (1 - u₁ * v₁) * (v₁ * x.c2 - v₁ ^ 2 * x.c1 ^ 2) := by ring
        _ = 0 := by rw [huv]; ring

end Jet2

set_option backward.isDefEq.respectTransparency false in
private theorem crossMultiplies_self_pullback {k₀ : Type u} [Field k₀]
    {M₀ : (Spec (.of k₀)).Modules} [IsInvertibleModule (Spec (.of k₀)) M₀]
    (σ : Fin 2 → Γ(M₀, ⊤)) (hσ : GeneratesStalks σ) :
    let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))
    let y := toProjectiveSpaceOver σ hσ (𝟙 (Spec (.of k₀)))
    CrossMultiplies ![pullbackGlobalSections y t₀_proj.bundle (t₀_proj.coord 0),
      pullbackGlobalSections y t₀_proj.bundle (t₀_proj.coord 1)] σ := by
  intro t₀_proj y
  let P1 := projectiveSpaceOver 1 (Spec (.of k₀))
  let u₀ := pullbackGlobalSections y t₀_proj.bundle (t₀_proj.coord 0)
  let u₁ := pullbackGlobalSections y t₀_proj.bundle (t₀_proj.coord 1)
  have hcomp := pointsOfHom_comp y (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))
  have heq0 : pointsOfHom (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀))) =
      Quotient.mk (setoid P1 1) t₀_proj := rfl
  have heq1 := pointsOfHom_toProjectiveSpaceAtUniverse σ hσ
  have h2 : y ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
      toProjectiveSpaceAtUniverse σ hσ :=
    toProjectiveSpaceOver_snd _ _ _
  rw [h2] at hcomp
  have heq_pb : pointsOfHom (toProjectiveSpaceAtUniverse σ hσ) =
      Quotient.mk (setoid (Spec (.of k₀)) 1) (pullbackTuple y t₀_proj) := by
    rw [hcomp, heq0, pullbackPoints_mk]
  have hcm := crossMultiplies_of_isomorphic (Quotient.exact (heq_pb.symm.trans heq1))
  have hcoord : (pullbackTuple y t₀_proj).coord = ![u₀, u₁] := by
    funext a
    fin_cases a <;> rfl
  rwa [← hcoord]

set_option backward.isDefEq.respectTransparency false in
private theorem crossMultiplies_comp_toIntegral {S T X : Scheme.{u}}
    {L₁ : X.Modules} [IsInvertibleModule X L₁]
    (s₁ : Fin 2 → Γ(L₁, ⊤)) (hs₁ : GeneratesStalks s₁)
    (φ : T ⟶ projectiveSpaceOver 1 S) (η : T ⟶ X)
    (hcomp : φ ≫ projectiveSpaceOver.toIntegralAtUniverse 1 S =
      η ≫ toProjectiveSpaceAtUniverse s₁ hs₁) :
    let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S)
    CrossMultiplies
      ![pullbackGlobalSections φ t₀.bundle (t₀.coord 0),
        pullbackGlobalSections φ t₀.bundle (t₀.coord 1)]
      ![pullbackGlobalSections η L₁ (s₁ 0),
        pullbackGlobalSections η L₁ (s₁ 1)] := by
  intro t₀
  have heq1 : pointsOfHom (projectiveSpaceOver.toIntegralAtUniverse 1 S) =
      Quotient.mk (setoid (projectiveSpaceOver 1 S) 1) t₀ := rfl
  have heq_l : pointsOfHom (φ ≫ projectiveSpaceOver.toIntegralAtUniverse 1 S) =
      Quotient.mk (setoid T 1) (pullbackTuple φ t₀) := by
    rw [pointsOfHom_comp, heq1, pullbackPoints_mk]
  have heq2 := pointsOfHom_toProjectiveSpaceAtUniverse s₁ hs₁
  have heq_r : pointsOfHom (η ≫ toProjectiveSpaceAtUniverse s₁ hs₁) =
      Quotient.mk (setoid T 1) (pullbackTuple η ⟨L₁, inferInstance, s₁, hs₁⟩) := by
    rw [pointsOfHom_comp, heq2, pullbackPoints_mk]
  have hcm := crossMultiplies_of_isomorphic
    (Quotient.exact (heq_l.symm.trans (by rw [hcomp]; exact heq_r)))
  have hL : (pullbackTuple φ t₀).coord =
      ![pullbackGlobalSections φ t₀.bundle (t₀.coord 0),
        pullbackGlobalSections φ t₀.bundle (t₀.coord 1)] := by
    funext a; fin_cases a <;> rfl
  have hR : (pullbackTuple η ⟨L₁, inferInstance, s₁, hs₁⟩).coord =
      ![pullbackGlobalSections η L₁ (s₁ 0),
        pullbackGlobalSections η L₁ (s₁ 1)] := by
    funext a; fin_cases a <;> rfl
  rwa [← hL, ← hR]

private theorem specField_isField (K : Type u) [Field K] :
    IsField ((Spec (.of K)).presheaf.stalk default) := by
  rw [Subsingleton.elim (default : Spec (.of K)) (IsLocalRing.closedPoint (CommRingCat.of K))]
  exact (stalkClosedPointIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField K)

set_option backward.isDefEq.respectTransparency false in
private theorem germ_stalkClosedPointIso_hom_default (K : Type u) [Field K] :
    ∃ iso : (Spec (.of K)).presheaf.stalk default ≅ CommRingCat.of K,
      (Spec (.of K)).presheaf.germ ⊤ default trivial ≫ iso.hom = (Scheme.ΓSpecIso (.of K)).hom := by
  have haux : ∀ (p : Spec (.of K)) (h : p = IsLocalRing.closedPoint (CommRingCat.of K)),
      ∃ iso : (Spec (.of K)).presheaf.stalk p ≅ CommRingCat.of K,
        (Spec (.of K)).presheaf.germ ⊤ p trivial ≫ iso.hom = (Scheme.ΓSpecIso (.of K)).hom := by
    rintro p rfl
    exact ⟨stalkClosedPointIso (.of K), germ_stalkClosedPointIso_hom (.of K)⟩
  exact haux default (Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem specField_germ_top_injective (K : Type u) [Field K] :
    Function.Injective ((Spec (.of K)).presheaf.germ ⊤ default trivial).hom := by
  obtain ⟨iso, hiso⟩ := germ_stalkClosedPointIso_hom_default K
  have hcomp2 : (iso.hom.hom).comp ((Spec (.of K)).presheaf.germ ⊤ default trivial).hom =
      (Scheme.ΓSpecIso (.of K)).hom.hom :=
    congrArg CommRingCat.Hom.hom hiso
  exact Function.Injective.of_comp (by
    rw [← RingHom.coe_comp, hcomp2]
    exact (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective)

set_option backward.isDefEq.respectTransparency false in
private theorem eq_of_crossMultiplies_spec_field {K : Type u} [Field K]
    {M₁ M₂ : (Spec (.of K)).Modules}
    [IsInvertibleModule (Spec (.of K)) M₁] [IsInvertibleModule (Spec (.of K)) M₂]
    {u₀ u₁ : Γ(M₁, ⊤)} {e₀ e₁ : Γ(M₂, ⊤)}
    {r₁ r₂ : Γ(Spec (.of K), ⊤)}
    (hu₀_nv : nvOpen M₁ u₀ = ⊤) (he₀_nv : nvOpen M₂ e₀ = ⊤)
    (hu₁ : u₁ = r₁ • u₀) (he₁ : e₁ = r₂ • e₀)
    (hcross : CrossMultiplies ![u₀, u₁] ![e₀, e₁]) :
    r₁ = r₂ := by
  have hcm01 := hcross default 0 1
  let R_pt := (Spec (.of K)).presheaf.stalk default
  have _ : IsField R_pt := specField_isField K
  let _ : Field R_pt := IsField.toField ‹IsField R_pt›
  have hgerm_inj : Function.Injective ((Spec (.of K)).presheaf.germ ⊤ default trivial).hom :=
    specField_germ_top_injective K
  have hg1_ne : (M₁.presheaf.Γgerm default).hom u₀ ≠ 0 := by
    have hnv : default ∈ nvOpen M₁ u₀ := hu₀_nv ▸ trivial
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at hnv
    intro h0; apply hnv; rw [h0]; exact Submodule.zero_mem _
  have hg2_ne : (M₂.presheaf.Γgerm default).hom e₀ ≠ 0 := by
    have hnv : default ∈ nvOpen M₂ e₀ := he₀_nv ▸ trivial
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at hnv
    intro h0; apply hnv; rw [h0]; exact Submodule.zero_mem _
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (Submodule.span R_pt
    {(M₁.presheaf.Γgerm default).hom u₀})
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (Submodule.span R_pt
    {(M₂.presheaf.Γgerm default).hom e₀})
  let φ₁ := (LinearMap.toSpanSingleton R_pt (M₁.presheaf.stalk default)
    ((M₁.presheaf.Γgerm default).hom u₀)).codRestrict
    (Submodule.span R_pt {(M₁.presheaf.Γgerm default).hom u₀})
    (fun a => Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _))
  let φ₂ := (LinearMap.toSpanSingleton R_pt (M₂.presheaf.stalk default)
    ((M₂.presheaf.Γgerm default).hom e₀)).codRestrict
    (Submodule.span R_pt {(M₂.presheaf.Γgerm default).hom e₀})
    (fun a => Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _))
  have hφ₁_bij : Function.Bijective φ₁ := ⟨fun a b hab => by
    by_contra hne
    have hab' := congrArg Subtype.val hab
    have hzero : (a - b) • (M₁.presheaf.Γgerm default).hom u₀ = 0 := by
      simpa [φ₁, sub_smul, sub_eq_zero] using hab'
    rcases smul_eq_zero.mp hzero with hz | hz
    · exact hne (sub_eq_zero.mp hz)
    · exact (hg1_ne hz).elim, fun y => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.2
      exact ⟨c, Subtype.ext hc⟩⟩
  have hφ₂_bij : Function.Bijective φ₂ := ⟨fun a b hab => by
    by_contra hne
    have hab' := congrArg Subtype.val hab
    have hzero : (a - b) • (M₂.presheaf.Γgerm default).hom e₀ = 0 := by
      simpa [φ₂, sub_smul, sub_eq_zero] using hab'
    rcases smul_eq_zero.mp hzero with hz | hz
    · exact hne (sub_eq_zero.mp hz)
    · exact (hg2_ne hz).elim, fun y => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.2
      exact ⟨c, Subtype.ext hc⟩⟩
  let l₁ : M₁.presheaf.stalk default →ₗ[R_pt] R_pt :=
    (LinearEquiv.ofBijective φ₁ hφ₁_bij).symm.toLinearMap.comp
      (Submodule.projectionOnto _ _ hC₁)
  let l₂ : M₂.presheaf.stalk default →ₗ[R_pt] R_pt :=
    (LinearEquiv.ofBijective φ₂ hφ₂_bij).symm.toLinearMap.comp
      (Submodule.projectionOnto _ _ hC₂)
  have hl₁_u0 : l₁ ((M₁.presheaf.Γgerm default).hom u₀) = 1 := by
    dsimp [l₁]
    rw [Submodule.projectionOnto_apply_of_mem_left hC₁ (Submodule.mem_span_singleton_self _)]
    exact (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (one_smul _ _).symm)
  have hl₂_e0 : l₂ ((M₂.presheaf.Γgerm default).hom e₀) = 1 := by
    dsimp [l₂]
    rw [Submodule.projectionOnto_apply_of_mem_left hC₂ (Submodule.mem_span_singleton_self _)]
    exact (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (one_smul _ _).symm)
  let lTen := (TensorProduct.rid R_pt R_pt).toLinearMap.comp (TensorProduct.map l₁ l₂)
  have hrid : ∀ x : R_pt, (TensorProduct.rid R_pt R_pt).toLinearMap (x ⊗ₜ[R_pt] (1 : R_pt)) = x :=
    fun x => by
      change (TensorProduct.rid R_pt R_pt) (x ⊗ₜ[R_pt] (1 : R_pt)) = x
      rw [TensorProduct.rid_tmul, one_smul]
  have hu1_germ : (M₁.presheaf.Γgerm default).hom u₁ =
      ((Spec (.of K)).presheaf.germ ⊤ default trivial).hom r₁ •
        (M₁.presheaf.Γgerm default).hom u₀ := by
    rw [hu₁]
    exact Stacks.ModuleStalk.Γgerm_smul M₁ default r₁ u₀
  have he1_germ : (M₂.presheaf.Γgerm default).hom e₁ =
      ((Spec (.of K)).presheaf.germ ⊤ default trivial).hom r₂ •
        (M₂.presheaf.Γgerm default).hom e₀ := by
    rw [he₁]
    exact Stacks.ModuleStalk.Γgerm_smul M₂ default r₂ e₀
  change (M₁.presheaf.Γgerm default).hom u₀ ⊗ₜ[R_pt] (M₂.presheaf.Γgerm default).hom e₁ =
    (M₁.presheaf.Γgerm default).hom u₁ ⊗ₜ[R_pt] (M₂.presheaf.Γgerm default).hom e₀ at hcm01
  rw [hu1_germ, he1_germ, TensorProduct.tmul_smul, TensorProduct.smul_tmul'] at hcm01
  have hcm_app := congrArg lTen hcm01
  simp only [map_smul, lTen, LinearMap.comp_apply, TensorProduct.map_tmul, hl₁_u0, hl₂_e0,
    hrid, smul_eq_mul, mul_one] at hcm_app
  exact hgerm_inj hcm_app.symm

private theorem appLE_comp_appLE_eq_id_apply {X S : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ X)
    (U : S.Opens) (hfg : f ≫ g = 𝟙 X) (e₁ : U ≤ g ⁻¹ᵁ ⊤) (e₂ : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U)
    (r : Γ(X, ⊤)) :
    (f.appLE U ⊤ e₂) ((g.appLE ⊤ U e₁) r) = r := by
  have hcomp := f.appLE_comp_appLE g ⊤ U ⊤ e₁ e₂
  have hid : ∀ {h₁ h₂ : X ⟶ X} (heq : h₁ = h₂) (ha : (⊤ : X.Opens) ≤ h₁ ⁻¹ᵁ ⊤)
      (hb : (⊤ : X.Opens) ≤ h₂ ⁻¹ᵁ ⊤),
      h₁.appLE ⊤ ⊤ ha = h₂.appLE ⊤ ⊤ hb := by
    rintro h₁ _ rfl _ _; rfl
  have htot : g.appLE ⊤ U e₁ ≫ f.appLE U ⊤ e₂ = 𝟙 Γ(X, ⊤) := by
    rw [hcomp, hid hfg _ le_top]
    simp [Scheme.Hom.appLE]
  exact congrArg (fun φ : Γ(X, ⊤) ⟶ Γ(X, ⊤) => φ r) htot

private theorem scalarOfHom_linearComb_matrix_eq {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) {M : Type*} [AddCommMonoid M] [Module Γ(X, ⊤) M] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (e b : Fin n → M)
    (hb : ∀ a, b a = ∑ j, NonDegenerateCurveEmbedding.scalarOfHom f (B a j) • e j)
    (h0 : (∑ a, NonDegenerateCurveEmbedding.scalarOfHom f (c a) • b a) = 0) :
    (∑ j, NonDegenerateCurveEmbedding.scalarOfHom f ((Matrix.vecMul c B) j) • e j) = 0 := by
  have hterm : ∀ a : Fin n, NonDegenerateCurveEmbedding.scalarOfHom f (c a) • b a =
      ∑ j : Fin n, NonDegenerateCurveEmbedding.scalarOfHom f (c a * B a j) • e j := fun a => by
    rw [hb a, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [NonDegenerateCurveEmbedding.scalarOfHom_mul, mul_smul]
  have hsum : ∀ (g : Fin n → K),
      NonDegenerateCurveEmbedding.scalarOfHom f (∑ a : Fin n, g a) =
        ∑ a : Fin n, NonDegenerateCurveEmbedding.scalarOfHom f (g a) := fun g =>
    map_sum ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom g Finset.univ
  calc
    (∑ j : Fin n, NonDegenerateCurveEmbedding.scalarOfHom f ((Matrix.vecMul c B) j) • e j)
        = ∑ j : Fin n, ∑ a : Fin n,
            NonDegenerateCurveEmbedding.scalarOfHom f (c a * B a j) • e j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change NonDegenerateCurveEmbedding.scalarOfHom f (∑ a : Fin n, c a * B a j) • e j = _
          rw [hsum, Finset.sum_smul]
    _ = ∑ a : Fin n, ∑ j : Fin n,
            NonDegenerateCurveEmbedding.scalarOfHom f (c a * B a j) • e j := Finset.sum_comm
    _ = ∑ a : Fin n, NonDegenerateCurveEmbedding.scalarOfHom f (c a) • b a :=
          Finset.sum_congr rfl fun a _ => (hterm a).symm
    _ = 0 := h0

private theorem vecMul_eq_zero_of_mul_eq_one {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (B B_inv : Matrix (Fin n) (Fin n) K)
    (hBB : B * B_inv = 1) (h : Matrix.vecMul c B = 0) : c = 0 := by
  have h1 := congrArg (fun v => Matrix.vecMul v B_inv) h
  rw [Matrix.vecMul_vecMul, hBB, Matrix.vecMul_one] at h1
  rw [h1, Matrix.zero_vecMul]

private theorem surjective_comp_residue_of_isLocalization_atPrime {K R S : Type u}
    [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (m : Ideal R) (hm : m.IsMaximal)
    [CommRing S] [IsLocalRing S] [Algebra R S] [IsLocalization.AtPrime S m] :
    Function.Surjective
      ((IsLocalRing.residue S).comp ((algebraMap R S).comp (algebraMap K R))) := by
  have _ : m.IsMaximal := hm
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have _ : Algebra.FiniteType K (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m)
      (Ideal.Quotient.mkₐ_surjective K m)
  have _ : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  have _ : Algebra.IsIntegral K (R ⧸ m) := Algebra.IsIntegral.of_finite K (R ⧸ m)
  have hbij : Function.Bijective (algebraMap K (R ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := R ⧸ m)
  let _ : Algebra K S := ((algebraMap R S).comp (algebraMap K R)).toAlgebra
  let _ : Algebra K (IsLocalRing.ResidueField S) :=
    ((IsLocalRing.residue S).comp ((algebraMap R S).comp (algebraMap K R))).toAlgebra
  have hres_eq : ∀ (x : R) (cx : K),
      algebraMap K (R ⧸ m) cx = Ideal.Quotient.mk m x →
      IsLocalRing.residue S (algebraMap R S x) =
        algebraMap K (IsLocalRing.ResidueField S) cx := fun x cx hcx => by
    have hdiff : x - algebraMap K R cx ∈ m := by
      refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
      have hcm : algebraMap K (R ⧸ m) cx = Ideal.Quotient.mk m (algebraMap K R cx) :=
        ((Ideal.Quotient.mkₐ K m).commutes cx).symm
      rw [map_sub, ← hcx, hcm, sub_self]
    have hloc_mem : algebraMap R S (x - algebraMap K R cx) ∈ IsLocalRing.maximalIdeal S := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S) m]
      exact Ideal.mem_map_of_mem _ hdiff
    have hres0 := (IsLocalRing.residue_eq_zero_iff _).mpr hloc_mem
    rw [map_sub, map_sub, sub_eq_zero] at hres0
    exact hres0
  intro z
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl s
  have hb_ne : Ideal.Quotient.mk m b.1 ≠ 0 :=
    fun h0 => b.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨ca, hca⟩ := hbij.2 (Ideal.Quotient.mk m a)
  obtain ⟨cb, hcb⟩ := hbij.2 (Ideal.Quotient.mk m b.1)
  have hcb_ne : cb ≠ 0 := fun h0 => hb_ne (by rw [← hcb, h0, map_zero])
  refine ⟨ca / cb, ?_⟩
  have ha_res := hres_eq a ca hca
  have hb_res := hres_eq b.1 cb hcb
  have hmk_eq : algebraMap R S b.1 * IsLocalization.mk' S a b = algebraMap R S a := by
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
  apply mul_right_cancel₀ (show algebraMap K (IsLocalRing.ResidueField S) cb ≠ 0 from by
    simpa [map_eq_zero] using hcb_ne)
  change (algebraMap K (IsLocalRing.ResidueField S) (ca / cb)) *
      algebraMap K (IsLocalRing.ResidueField S) cb =
    IsLocalRing.residue S (IsLocalization.mk' S a b) *
      algebraMap K (IsLocalRing.ResidueField S) cb
  rw [← map_mul, div_mul_cancel₀ _ hcb_ne, ← ha_res, ← hb_res, ← map_mul, mul_comm, hmk_eq]

private theorem curve_section_injective_of_appLE {k₀ : Type u} [Field k₀] [IsAlgClosed k₀]
    (C : SmoothCurve k₀) (V₁ : C.toScheme.Opens) (hV₁ : IsAffineOpen V₁)
    (y_direct : k₀ → (Spec (.of k₀) ⟶ C.toScheme))
    (hy_over : ∀ t : k₀, y_direct t ≫ C.str = 𝟙 (Spec (.of k₀)))
    (r₀₁ : Γ(C.toScheme, V₁))
    (hy_mem_V₁ : ∀ t : k₀, y_direct t default ∈ V₁)
    (hy_pre_V₁ : ∀ t : k₀, y_direct t ⁻¹ᵁ V₁ = ⊤)
    (hy_app_r01 : ∀ t : k₀, (y_direct t).appLE V₁ ⊤ (hy_pre_V₁ t).ge r₀₁ =
      (Scheme.ΓSpecIso (.of k₀)).inv t)
    (hy_ne_gen : ∀ t : k₀, y_direct t default ≠ genericPoint C.toScheme) :
    Function.Injective (fun t : k₀ => y_direct t default) := by
  intro t₁ t₂ heq
  let X := C.toScheme
  let w := y_direct t₁ default
  have hcl_w : IsClosed ({w} : Set X) :=
    (isClosed_and_isDVR_stalk_of_ne_genericPoint C w (hy_ne_gen t₁)).1
  let _ : Algebra k₀ Γ(X, V₁) :=
    ((C.str.appLE ⊤ V₁ le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom).toAlgebra
  have _ : SmoothOfRelativeDimension 1 C.str := C.smoothRelDim
  have _ : LocallyOfFiniteType C.str := by
    have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 _
    infer_instance
  have hft_V₁ : Algebra.FiniteType k₀ Γ(X, V₁) :=
    RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.appLE @LocallyOfFiniteType C.str inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨V₁, hV₁⟩ le_top).comp
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (.of k₀)).symm.commRingCatIsoToRingEquiv.surjective))
  let pw := hV₁.primeIdealOf ⟨w, hy_mem_V₁ t₁⟩
  have hpw_max : pw.asIdeal.IsMaximal :=
    hV₁.primeIdealOf_isMaximal_of_isClosed ⟨w, hy_mem_V₁ t₁⟩ hcl_w
  let _ : Algebra Γ(X, V₁) (X.presheaf.stalk w) :=
    X.presheaf.algebra_section_stalk ⟨w, hy_mem_V₁ t₁⟩
  have _ : IsLocalization.AtPrime (X.presheaf.stalk w) pw.asIdeal :=
    hV₁.isLocalization_stalk ⟨w, hy_mem_V₁ t₁⟩
  have hsurj_comp : Function.Surjective
      ((IsLocalRing.residue (X.presheaf.stalk w)).comp
        ((algebraMap Γ(X, V₁) (X.presheaf.stalk w)).comp (algebraMap k₀ Γ(X, V₁)))) :=
    surjective_comp_residue_of_isLocalization_atPrime pw.asIdeal hpw_max
  have hytV : ∀ t : k₀, y_direct t (IsLocalRing.closedPoint (CommRingCat.of k₀)) ∈ V₁ := fun t =>
    Eq.mpr (congrArg (fun x : Spec (.of k₀) => y_direct t x ∈ V₁) (Subsingleton.elim _ _))
      (hy_mem_V₁ t)
  have hpt1 : y_direct t₁ (IsLocalRing.closedPoint (CommRingCat.of k₀)) = w :=
    congrArg (y_direct t₁) (Subsingleton.elim _ _)
  have hpt2 : y_direct t₂ (IsLocalRing.closedPoint (CommRingCat.of k₀)) = y_direct t₂ default :=
    congrArg (y_direct t₂) (Subsingleton.elim _ _)
  let ψ₁ : X.residueField w ⟶ CommRingCat.of k₀ :=
    (X.residueFieldCongr hpt1.symm).hom ≫
      X.descResidueField (Scheme.stalkClosedPointTo (y_direct t₁))
  let ψ₂ : X.residueField (y_direct t₂ default) ⟶ CommRingCat.of k₀ :=
    (X.residueFieldCongr hpt2.symm).hom ≫
      X.descResidueField (Scheme.stalkClosedPointTo (y_direct t₂))
  have heq_fac1 : Spec.map ψ₁ ≫ X.fromSpecResidueField w = y_direct t₁ := by
    dsimp [ψ₁]
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k₀ X (y_direct t₁)
  have heq_fac2 : Spec.map ψ₂ ≫ X.fromSpecResidueField (y_direct t₂ default) = y_direct t₂ := by
    dsimp [ψ₂]
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k₀ X (y_direct t₂)
  have hψ_eq : ψ₁ = (X.residueFieldCongr heq).hom ≫ ψ₂ := by
    ext z
    obtain ⟨c, hc⟩ := hsurj_comp (z : IsLocalRing.ResidueField (X.presheaf.stalk w))
    change (X.residue w).hom ((X.presheaf.germ V₁ w (hy_mem_V₁ t₁)).hom
      ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))) = z at hc
    have hcongr_res : ∀ {x₁ x₂ : X} (h : x₁ = x₂) (hx₁ : x₁ ∈ V₁) (hx₂ : x₂ ∈ V₁)
        (s : Γ(X, V₁)),
        (X.residueFieldCongr h).hom ((X.residue x₁).hom ((X.presheaf.germ V₁ x₁ hx₁).hom s)) =
          (X.residue x₂).hom ((X.presheaf.germ V₁ x₂ hx₂).hom s) := by
      rintro x₁ _ rfl _ _ _; rfl
    have heval_pt : ∀ (t : k₀),
        (X.descResidueField (Scheme.stalkClosedPointTo (y_direct t))).hom
          ((X.residue (y_direct t (IsLocalRing.closedPoint (CommRingCat.of k₀)))).hom
            ((X.presheaf.germ V₁ (y_direct t (IsLocalRing.closedPoint (CommRingCat.of k₀)))
              (hytV t)).hom
              ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)))) = c := by
      intro t
      have hg := X.residue_descResidueField (Scheme.stalkClosedPointTo (y_direct t))
      have h1 : (X.descResidueField (Scheme.stalkClosedPointTo (y_direct t))).hom
          ((X.residue (y_direct t (IsLocalRing.closedPoint (CommRingCat.of k₀)))).hom
            ((X.presheaf.germ V₁ (y_direct t (IsLocalRing.closedPoint (CommRingCat.of k₀)))
              (hytV t)).hom
              ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)))) =
          (Scheme.stalkClosedPointTo (y_direct t)).hom
            ((X.presheaf.germ V₁ (y_direct t (IsLocalRing.closedPoint (CommRingCat.of k₀)))
              (hytV t)).hom
              ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))) :=
        congrArg (fun φ : X.presheaf.stalk (y_direct t (IsLocalRing.closedPoint (CommRingCat.of k₀))) ⟶
            CommRingCat.of k₀ =>
          φ ((X.presheaf.germ V₁ (y_direct t (IsLocalRing.closedPoint (CommRingCat.of k₀)))
            (hytV t)).hom ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)))) hg
      rw [h1]
      have hgst := Scheme.germ_stalkClosedPointTo (y_direct t) V₁ (hytV t)
      have h2 := congrArg (fun φ : Γ(X, V₁) ⟶ CommRingCat.of k₀ =>
        φ ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))) hgst
      change (Scheme.stalkClosedPointTo (y_direct t)).hom
          ((X.presheaf.germ V₁ (y_direct t (IsLocalRing.closedPoint (CommRingCat.of k₀)))
            (hytV t)).hom ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))) =
          ((y_direct t).app V₁ ≫
            ((Spec (.of k₀)).presheaf.mapIso (eqToIso (hy_pre_V₁ t).symm).op ≪≫
              Scheme.ΓSpecIso (.of k₀)).hom)
            ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)) at h2
      rw [h2]
      have happ_le_top : ((y_direct t).app V₁ ≫
          ((Spec (.of k₀)).presheaf.mapIso (eqToIso (hy_pre_V₁ t).symm).op ≪≫
            Scheme.ΓSpecIso (.of k₀)).hom) =
          (y_direct t).appLE V₁ ⊤ (hy_pre_V₁ t).ge ≫ (Scheme.ΓSpecIso (.of k₀)).hom := by
        simp only [Scheme.Hom.appLE, Iso.trans_hom, Category.assoc]
        congr 2
      change ((y_direct t).app V₁ ≫
          ((Spec (.of k₀)).presheaf.mapIso (eqToIso (hy_pre_V₁ t).symm).op ≪≫
            Scheme.ΓSpecIso (.of k₀)).hom)
          ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)) = c
      have hcomp_app : (y_direct t).appLE V₁ ⊤ (hy_pre_V₁ t).ge
          ((C.str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c)) =
          (Scheme.ΓSpecIso (.of k₀)).inv c :=
        appLE_comp_appLE_eq_id_apply (y_direct t) C.str V₁ (hy_over t) le_top (hy_pre_V₁ t).ge
          ((Scheme.ΓSpecIso (.of k₀)).inv c)
      rw [happ_le_top, CommRingCat.comp_apply, hcomp_app]
      exact (Scheme.ΓSpecIso (.of k₀)).inv_hom_id_apply c
    have hlhs : ψ₁ z = c := by
      dsimp [ψ₁]
      change (X.descResidueField (Scheme.stalkClosedPointTo (y_direct t₁))).hom
        ((X.residueFieldCongr hpt1.symm).hom z) = c
      rw [← hc, hcongr_res hpt1.symm (hy_mem_V₁ t₁) (hytV t₁)]
      exact heval_pt t₁
    have hrhs : ((X.residueFieldCongr heq).hom ≫ ψ₂) z = c := by
      dsimp [ψ₂]
      change (X.descResidueField (Scheme.stalkClosedPointTo (y_direct t₂))).hom
        ((X.residueFieldCongr hpt2.symm).hom ((X.residueFieldCongr heq).hom z)) = c
      rw [← hc, hcongr_res heq (hy_mem_V₁ t₁) (hy_mem_V₁ t₂),
        hcongr_res hpt2.symm (hy_mem_V₁ t₂) (hytV t₂)]
      exact heval_pt t₂
    exact hlhs.trans hrhs.symm
  have hy_eq : y_direct t₁ = y_direct t₂ := by
    rw [← heq_fac1, ← heq_fac2, hψ_eq, Spec.map_comp, Category.assoc,
      Scheme.residueFieldCongr_fromSpecResidueField]
  have hcongr_appLE : ∀ (f₁ f₂ : Spec (.of k₀) ⟶ X) (hf : f₁ = f₂)
      (h1 : ⊤ ≤ f₁ ⁻¹ᵁ V₁) (h2 : ⊤ ≤ f₂ ⁻¹ᵁ V₁),
      f₁.appLE V₁ ⊤ h1 r₀₁ = f₂.appLE V₁ ⊤ h2 r₀₁ := fun _ _ hf _ _ => by
    subst hf; rfl
  have hr_eq := congrArg (Scheme.ΓSpecIso (.of k₀)).hom
    (hcongr_appLE (y_direct t₁) (y_direct t₂) hy_eq (hy_pre_V₁ t₁).ge (hy_pre_V₁ t₂).ge)
  have hr1 : (Scheme.ΓSpecIso (.of k₀)).hom
      ((y_direct t₁).appLE V₁ ⊤ (hy_pre_V₁ t₁).ge r₀₁) = t₁ := by
    rw [hy_app_r01 t₁, (Scheme.ΓSpecIso (.of k₀)).inv_hom_id_apply]
  have hr2 : (Scheme.ΓSpecIso (.of k₀)).hom
      ((y_direct t₂).appLE V₁ ⊤ (hy_pre_V₁ t₂).ge r₀₁) = t₂ := by
    rw [hy_app_r01 t₂, (Scheme.ΓSpecIso (.of k₀)).inv_hom_id_apply]
  exact hr1.symm.trans (hr_eq.trans hr2)

set_option backward.isDefEq.respectTransparency false in
private theorem section0_mem_nvOpen_genericPoint {k₀ : Type u} [Field k₀] {r : ℕ}
    (emb₀ : NonDegenerateCurveEmbedding k₀ r) :
    genericPoint emb₀.curve.toScheme ∈ nvOpen emb₀.bundle (emb₀.sections 0) := by
  let C₀ := emb₀.curve
  let L₀ := emb₀.bundle
  let e := emb₀.sections
  let f : Γ(L₀, ⊤) := e 0
  by_contra hnot
  obtain ⟨i₀, hi₀⟩ := exists_mem_nvCover_of_generatesStalks e emb₀.generates (genericPoint C₀.toScheme)
  obtain ⟨U', hU', hgenU', hU'le⟩ := exists_isAffineOpen_mem_and_subset (U := nvCover e i₀) hi₀
  have hU'nv : U' ≤ nvOpen L₀ (e i₀) := hU'le
  let α := div (e i₀) hU'nv (resT U' f)
  have _ : IsIntegral C₀.toScheme := smoothCurve_isIntegral C₀
  let _ : IsDomain Γ(C₀.toScheme, U') :=
    isDomain_sections_of_isIntegral U' ⟨genericPoint C₀.toScheme, hgenU'⟩
  let p_gen := hU'.primeIdealOf ⟨genericPoint C₀.toScheme, hgenU'⟩
  have hp_bot : p_gen = ⊥ := by
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.asIdeal_bot, eq_bot_iff]
    intro a ha
    by_contra ha0
    have hU'_gen : IsGenericPoint (⟨genericPoint C₀.toScheme, hgenU'⟩ : U'.toScheme) Set.univ := by
      rw [isGenericPoint_def]
      apply Set.eq_univ_iff_forall.mpr
      intro ⟨w, hw⟩
      have hmem : w ∈ closure {genericPoint C₀.toScheme} := by
        rw [genericPoint_closure C₀.toScheme]
        exact Set.mem_univ w
      rw [U'.isOpenEmbedding'.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
        Set.image_singleton]
      exact hmem
    have hp_gen : IsGenericPoint p_gen Set.univ := by
      rw [isGenericPoint_def]
      let ptU' : U'.toScheme := ⟨genericPoint C₀.toScheme, hgenU'⟩
      have hU'_gen' : closure ({ptU'} : Set U'.toScheme) = Set.univ := hU'_gen
      have hcl := hU'.isoSpec.hom.homeomorph.image_closure ({ptU'} : Set U'.toScheme)
      rw [hU'_gen', Set.image_univ, Set.image_singleton,
        hU'.isoSpec.hom.homeomorph.surjective.range_eq] at hcl
      exact hcl.symm
    have hw0_gen : IsGenericPoint (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(C₀.toScheme, U'))
        Set.univ := by
      rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
      exact PrimeSpectrum.zeroLocus_bot
    rw [hp_gen.eq hw0_gen] at ha
    exact ha0 (Ideal.mem_bot.mp ha)
  have hα_mem : α ∈ p_gen.asIdeal := by
    by_contra hnot_mem
    have hmem_nv : genericPoint C₀.toScheme ∈ nvOpen L₀ f := by
      rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff]
      have hsmul := div_smul (e i₀) hU'nv (resT U' f)
      have hgerm_smul : (L₀.presheaf.Γgerm (genericPoint C₀.toScheme)).hom f =
          (C₀.toScheme.presheaf.germ U' (genericPoint C₀.toScheme) hgenU').hom α •
            (L₀.presheaf.Γgerm (genericPoint C₀.toScheme)).hom (e i₀) := by
        have := congrArg (L₀.presheaf.germ U' (genericPoint C₀.toScheme) hgenU').hom hsmul
        rw [Scheme.Modules.germ_smul, L₀.presheaf.germ_res_apply,
          L₀.presheaf.germ_res_apply] at this
        exact this.symm
      intro hmem_max
      rw [hgerm_smul] at hmem_max
      let _ : Algebra Γ(C₀.toScheme, U') (C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme)) :=
        C₀.toScheme.presheaf.algebra_section_stalk ⟨genericPoint C₀.toScheme, hgenU'⟩
      have _ : IsLocalization.AtPrime
          (C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme)) p_gen.asIdeal :=
        hU'.isLocalization_stalk ⟨genericPoint C₀.toScheme, hgenU'⟩
      have hu_α : IsUnit ((C₀.toScheme.presheaf.germ U' (genericPoint C₀.toScheme) hgenU').hom α) :=
        IsLocalization.map_units (C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme))
          (⟨α, hnot_mem⟩ : p_gen.asIdeal.primeCompl)
      have he_i0_nv : genericPoint C₀.toScheme ∈ nvOpen L₀ (e i₀) := hi₀
      rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at he_i0_nv
      apply he_i0_nv
      have h1 := Submodule.smul_mem _ (↑hu_α.unit⁻¹ : C₀.toScheme.presheaf.stalk
        (genericPoint C₀.toScheme)) hmem_max
      rw [← mul_smul,
        show (↑hu_α.unit⁻¹ : C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme)) *
            (C₀.toScheme.presheaf.germ U' (genericPoint C₀.toScheme) hgenU').hom α = 1 from
          (congrArg (fun t_s : C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme) =>
            (↑hu_α.unit⁻¹ : C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme)) * t_s)
            hu_α.unit_spec.symm).trans (Units.inv_mul _),
        one_smul] at h1
      exact h1
    exact hnot hmem_nv
  rw [hp_bot, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hα_mem
  have hres0 : resT U' f = 0 := by
    rw [← div_smul (e i₀) hU'nv (resT U' f)]
    change α • _ = 0
    rw [hα_mem, zero_smul]
  have hf0 : f = 0 := C₀.section_eq_zero_of_restrict_eq_zero emb₀.generates U'
    ⟨genericPoint C₀.toScheme, hgenU'⟩ hres0
  have hcoeff0 := congrFun (emb₀.linearIndependent (Pi.single 0 1) (by
    rw [Finset.sum_eq_single 0]
    · simpa [NonDegenerateCurveEmbedding.scalarOfHom] using hf0
    · intro j _ hj; simp [hj]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim)) 0
  simp at hcoeff0

set_option backward.isDefEq.respectTransparency false in
private theorem exists_properSubspace_nonvanishing {k₀ : Type u} [Field k₀] {r : ℕ}
    (emb₀ : NonDegenerateCurveEmbedding k₀ r) (x : emb₀.curve.toScheme) :
    ∃ S : Submodule k₀ (Fin (r + 1) → k₀), S ≠ ⊤ ∧ ∀ c : Fin (r + 1) → k₀, c ∉ S →
      x ∈ nvOpen emb₀.bundle
        (∑ j, NonDegenerateCurveEmbedding.scalarOfHom emb₀.curve.str (c j) • emb₀.sections j) := by
  let C₀ := emb₀.curve
  let L₀ := emb₀.bundle
  let e := emb₀.sections
  obtain ⟨j_x, hj_x⟩ := exists_mem_nvCover_of_generatesStalks e emb₀.generates x
  obtain ⟨Ux, hUx, hxUx, hUxle⟩ := exists_isAffineOpen_mem_and_subset (U := nvCover e j_x) hj_x
  have hUxnv : Ux ≤ nvOpen L₀ (e j_x) := hUxle
  let αx : Fin (r + 1) → Γ(C₀.toScheme, Ux) := fun j => div (e j_x) hUxnv (resT Ux (e j))
  let r_x : Γ(C₀.toScheme, Ux) →+* C₀.toScheme.residueField x :=
    (C₀.toScheme.residue x).hom.comp (C₀.toScheme.presheaf.germ Ux x hxUx).hom
  let _ : Algebra k₀ (C₀.toScheme.residueField x) :=
    (r_x.comp ((C₀.str.appLE ⊤ Ux le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom)).toAlgebra
  let φ : (Fin (r + 1) → k₀) →ₗ[k₀] C₀.toScheme.residueField x :=
    { toFun := fun c => ∑ j : Fin (r + 1), algebraMap k₀ (C₀.toScheme.residueField x) (c j) * r_x (αx j)
      map_add' := fun a b => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
          Algebra.smul_def, Finset.mul_sum, mul_assoc] }
  refine ⟨LinearMap.ker φ, ?_, ?_⟩
  · intro htop
    have hmem : Pi.single j_x (1 : k₀) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    have hval : φ (Pi.single j_x 1) = 1 := by
      dsimp [φ]
      rw [Finset.sum_eq_single j_x]
      · simp only [Pi.single_eq_same, map_one, one_mul]
        have hαj : αx j_x = 1 := by
          refine eq_of_smul_eq_smul (e j_x) hUxnv ?_
          rw [div_smul (e j_x) hUxnv, one_smul]
        rw [hαj, map_one]
      · intro j _ hjjx; simp [hjjx]
      · intro hjx; exact (hjx (Finset.mem_univ j_x)).elim
    rw [hval] at hmem
    exact one_ne_zero hmem
  · intro c hc0
    rw [LinearMap.mem_ker] at hc0
    let s_c := ∑ j, NonDegenerateCurveEmbedding.scalarOfHom C₀.str (c j) • e j
    have hs_Ux : resT Ux s_c = (∑ j, (C₀.str.appLE ⊤ Ux le_top).hom
        ((Scheme.ΓSpecIso (.of k₀)).inv (c j)) * αx j) • resT Ux (e j_x) := by
      rw [Finset.sum_smul]
      change (L₀.presheaf.map (homOfLE (le_top : Ux ≤ ⊤)).op)
          (∑ j, NonDegenerateCurveEmbedding.scalarOfHom C₀.str (c j) • e j) = _
      rw [map_sum]
      change ∑ j, resT Ux (NonDegenerateCurveEmbedding.scalarOfHom C₀.str (c j) • e j) = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [resT_smul Ux, ← div_smul (e j_x) hUxnv (resT Ux (e j)), smul_smul]
      dsimp only [αx, NonDegenerateCurveEmbedding.scalarOfHom, Function.comp_apply]
      congr 2
    let β_c : Γ(C₀.toScheme, Ux) := ∑ j, (C₀.str.appLE ⊤ Ux le_top).hom
      ((Scheme.ΓSpecIso (.of k₀)).inv (c j)) * αx j
    have hr_β : r_x β_c ≠ 0 := by
      have hsum_eq : r_x β_c = φ c := by
        dsimp [β_c, φ]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul]
        rfl
      rwa [hsum_eq]
    have hgerm_unit : IsUnit ((C₀.toScheme.presheaf.germ Ux x hxUx).hom β_c) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      apply hr_β
      change (C₀.toScheme.residue x).hom ((C₀.toScheme.presheaf.germ Ux x hxUx).hom β_c) = 0
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff]
    intro hmem_max
    have he_jx_nv : x ∈ nvOpen L₀ (e j_x) := hj_x
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at he_jx_nv
    apply he_jx_nv
    have hgerm_sc : (L₀.presheaf.Γgerm x).hom s_c =
        (C₀.toScheme.presheaf.germ Ux x hxUx).hom β_c •
          (L₀.presheaf.Γgerm x).hom (e j_x) := by
      have h1 := congrArg (L₀.presheaf.germ Ux x hxUx).hom hs_Ux
      rw [Scheme.Modules.germ_smul, L₀.presheaf.germ_res_apply,
        L₀.presheaf.germ_res_apply] at h1
      exact h1
    rw [hgerm_sc] at hmem_max
    have h1 := Submodule.smul_mem _ (↑hgerm_unit.unit⁻¹ : C₀.toScheme.presheaf.stalk x) hmem_max
    rw [← mul_smul,
      show (↑hgerm_unit.unit⁻¹ : C₀.toScheme.presheaf.stalk x) *
          (C₀.toScheme.presheaf.germ Ux x hxUx).hom β_c = 1 from
        (congrArg (fun t_s : C₀.toScheme.presheaf.stalk x =>
          (↑hgerm_unit.unit⁻¹ : C₀.toScheme.presheaf.stalk x) * t_s)
          hgerm_unit.unit_spec.symm).trans (Units.inv_mul _),
      one_smul] at h1
    exact h1

private theorem mem_nvOpen_first_of_generatesStalks_two {X : Scheme.{u}} {L : X.Modules}
    [IsInvertibleModule X L] (f g b₀ : Γ(L, ⊤)) (s : Γ(X, ⊤)) (hg : g = s • f - b₀)
    (hfg : GeneratesStalks ![f, g]) (z : X) (hz_b0 : z ∉ nvOpen L b₀) :
    z ∈ nvOpen L f := by
  obtain ⟨a, ha⟩ := exists_mem_nvCover_of_generatesStalks ![f, g] hfg z
  have ha01 : a = 0 ∨ a = 1 := by
    obtain ⟨i, hi⟩ := a
    rcases i with _ | _ | i
    · exact Or.inl (Fin.ext rfl)
    · exact Or.inr (Fin.ext rfl)
    · exact False.elim (by omega)
  rcases ha01 with rfl | rfl
  · exact ha
  · by_contra hnot_f
    have hf_max : (L.presheaf.Γgerm z).hom f ∈ Stacks.ModuleStalk.maximalSmul L z := by
      simpa [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] using hnot_f
    have hb0_max : (L.presheaf.Γgerm z).hom b₀ ∈ Stacks.ModuleStalk.maximalSmul L z := by
      simpa [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] using hz_b0
    have hg_max : (L.presheaf.Γgerm z).hom g ∈ Stacks.ModuleStalk.maximalSmul L z := by
      have hsm : (L.presheaf.Γgerm z).hom (s • f) =
          (X.presheaf.germ ⊤ z (Set.mem_univ z)).hom s • (L.presheaf.Γgerm z).hom f :=
        Scheme.Modules.germ_smul (L := L) (U := ⊤) (y := z) (Set.mem_univ z) s f
      have hsub : (L.presheaf.Γgerm z).hom g =
          (L.presheaf.Γgerm z).hom (s • f) - (L.presheaf.Γgerm z).hom b₀ := by
        rw [hg, map_sub]
      rw [hsub, hsm]
      dsimp only [Stacks.ModuleStalk.maximalSmul] at hf_max hb0_max ⊢
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hf_max) hb0_max
    have hgnv : z ∈ nvOpen L g := ha
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at hgnv
    exact hgnv hg_max

private theorem crossMultiplies_two_of_eq {X : Scheme.{u}} {M₁ M₂ : X.Modules}
    [IsInvertibleModule X M₁] [IsInvertibleModule X M₂]
    {s : Γ(M₁, ⊤)} {t : Γ(M₂, ⊤)} {a : Γ(X, ⊤)}
    (v₁ : Fin 2 → Γ(M₁, ⊤)) (v₂ : Fin 2 → Γ(M₂, ⊤))
    (hv₁0 : v₁ 0 = s) (hv₁1 : v₁ 1 = a • s)
    (hv₂0 : v₂ 0 = t) (hv₂1 : v₂ 1 = a • t) :
    CrossMultiplies v₁ v₂ := by
  intro w i j
  have hi : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | i, hi⟩
    · exact Or.inl (Fin.ext rfl)
    · exact Or.inr (Fin.ext rfl)
    · exact False.elim (by omega)
  have hj : j = 0 ∨ j = 1 := by
    rcases j with ⟨_ | _ | j, hj⟩
    · exact Or.inl (Fin.ext rfl)
    · exact Or.inr (Fin.ext rfl)
    · exact False.elim (by omega)
  have hs1 : (M₁.presheaf.Γgerm w).hom (a • s) =
      (X.presheaf.germ ⊤ w (Set.mem_univ w)).hom a • (M₁.presheaf.Γgerm w).hom s :=
    Scheme.Modules.germ_smul (L := M₁) (U := ⊤) (y := w) (Set.mem_univ w) a s
  have ht1 : (M₂.presheaf.Γgerm w).hom (a • t) =
      (X.presheaf.germ ⊤ w (Set.mem_univ w)).hom a • (M₂.presheaf.Γgerm w).hom t :=
    Scheme.Modules.germ_smul (L := M₂) (U := ⊤) (y := w) (Set.mem_univ w) a t
  have h01 : (M₁.presheaf.Γgerm w).hom s ⊗ₜ[X.presheaf.stalk w] (M₂.presheaf.Γgerm w).hom (a • t) =
      (M₁.presheaf.Γgerm w).hom (a • s) ⊗ₜ[X.presheaf.stalk w] (M₂.presheaf.Γgerm w).hom t := by
    rw [hs1, ht1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rfl
  · rw [hv₁0, hv₂1, hv₁1, hv₂0]; exact h01
  · rw [hv₁0, hv₂1, hv₁1, hv₂0]; exact h01.symm
  · rfl

private lemma fromSpecStalk_preimage_eq_top {X : Scheme.{u}} (x : X) (U : X.Opens) (hx : x ∈ U) :
    X.fromSpecStalk x ⁻¹ᵁ U = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hr : X.fromSpecStalk x p ∈ Set.range (X.fromSpecStalk x) := ⟨p, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hr
  exact hr.mem_open U.isOpen hx

private lemma fromSpecStalk_appLE {X : Scheme.{u}} (x : X) (U : X.Opens) (hx : x ∈ U)
    (hpre : ⊤ ≤ X.fromSpecStalk x ⁻¹ᵁ U) :
    (X.fromSpecStalk x).appLE U ⊤ hpre =
      X.presheaf.germ U x hx ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv := by
  rw [Scheme.Hom.appLE, X.fromSpecStalk_app hx, Category.assoc, Category.assoc,
    ← (Spec (X.presheaf.stalk x)).presheaf.map_comp]
  have hid : (Spec (X.presheaf.stalk x)).presheaf.map
      ((homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ U ≤ ⊤)).op ≫ (homOfLE hpre).op) = 𝟙 _ :=
    (Spec (X.presheaf.stalk x)).presheaf.map_id (op ⊤)
  change X.presheaf.germ U x hx ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv ≫
      (Spec (X.presheaf.stalk x)).presheaf.map _ = _
  rw [hid, Category.comp_id]

private lemma fromSpecStalk_appTop {X : Scheme.{u}} (x : X) :
    (X.fromSpecStalk x).appTop =
      X.presheaf.germ ⊤ x trivial ≫ (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv :=
  (SimplyBranched.Padic.appLE_top_top_eq (X.fromSpecStalk x) le_top).symm.trans
    (fromSpecStalk_appLE x ⊤ trivial le_top)

private lemma appTop_germ_eq_appLE_germ {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)
    (x : X) (hx : x ∈ U) (s : Γ(S, ⊤)) :
    (X.presheaf.germ ⊤ x trivial).hom (f.appTop s) =
      (X.presheaf.germ U x hx).hom ((f.appLE ⊤ U le_top).hom s) :=
  (X.presheaf.germ_res_apply (homOfLE le_top) x hx (f.appTop s)).symm

private def dualNumberFst (k₀ : Type u) [CommRing k₀] : DualNumber k₀ →+* k₀ where
  toFun x := x.fst
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private lemma dualNumber_mem_span_eps_iff {k₀ : Type u} [Field k₀] (a : DualNumber k₀) :
    a ∈ Ideal.span ({DualNumber.eps} : Set (DualNumber k₀)) ↔ a.fst = 0 := by
  constructor
  · intro ha
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ha
    change a = DualNumber.eps * q at hq
    rw [hq]
    simp
  · intro h0
    rw [Ideal.mem_span_singleton]
    refine ⟨TrivSqZeroExt.inl a.snd, ?_⟩
    apply TrivSqZeroExt.ext
    · exact h0.trans (by simp)
    · simp

private lemma dualNumber_prime_asIdeal {k₀ : Type u} [Field k₀]
    (p : PrimeSpectrum (DualNumber k₀)) :
    p.asIdeal = Ideal.span ({DualNumber.eps} : Set (DualNumber k₀)) := by
  apply le_antisymm
  · intro a ha
    by_contra ha_mem
    have ha_fst : a.fst ≠ 0 := fun h0 =>
      ha_mem ((dualNumber_mem_span_eps_iff a).mpr h0)
    have ha_unit : IsUnit a := by
      refine isUnit_iff_exists_inv.mpr
        ⟨TrivSqZeroExt.inl a.fst⁻¹ + TrivSqZeroExt.inr (-a.fst⁻¹ * a.fst⁻¹ * a.snd), ?_⟩
      apply TrivSqZeroExt.ext
      · simp [mul_inv_cancel₀ ha_fst]
      · rw [DualNumber.snd_mul]
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.snd_one, add_zero, zero_add]
        field_simp
        ring
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem ha ha_unit)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact p.isPrime.mem_of_pow_mem 2 (by simp [sq])

private lemma dualNumber_ker_fst_sq {k₀ : Type u} [CommRing k₀] :
    (RingHom.ker (dualNumberFst k₀)) ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  rw [RingHom.mem_ker] at ha hb
  rw [Ideal.mem_bot]
  change a.fst = 0 at ha
  change b.fst = 0 at hb
  apply TrivSqZeroExt.ext
  · simp [ha]
  · simp [ha, hb]

private theorem maximalIdeal_eq_span_or_exists_dualNumber {k₀ S : Type u} [Field k₀]
    [CommRing S] [IsDomain S] [Algebra k₀ S] [IsDiscreteValuationRing S]
    (π : S →+* k₀) (hπ_alg : ∀ c : k₀, π (algebraMap k₀ S c) = c)
    (hker : RingHom.ker π = IsLocalRing.maximalIdeal S)
    (u : S) (hu_mem : u ∈ IsLocalRing.maximalIdeal S) :
    IsLocalRing.maximalIdeal S = Ideal.span {u} ∨
      ∃ (ϖ : S) (φ : S →ₐ[k₀] DualNumber k₀),
        IsLocalRing.maximalIdeal S = Ideal.span {ϖ} ∧
        (∀ a : S, (φ a).fst = π a) ∧
        φ ϖ = DualNumber.eps ∧
        φ u = 0 := by
  obtain ⟨ϖ, hϖ_span⟩ := IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal S)
  change IsLocalRing.maximalIdeal S = Ideal.span {ϖ} at hϖ_span
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0
    apply IsDiscreteValuationRing.not_isField S
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hϖ_span, h0, Ideal.span_singleton_eq_bot]
  have hq_exists : ∀ a : S, ∃ q : S, a - algebraMap k₀ S (π a) = ϖ * q := by
    intro a
    have ha_ker : a - algebraMap k₀ S (π a) ∈ IsLocalRing.maximalIdeal S := by
      rw [← hker, RingHom.mem_ker, map_sub, hπ_alg, sub_self]
    rw [hϖ_span] at ha_ker
    exact Ideal.mem_span_singleton.mp ha_ker
  let q_part : S → S := fun a => (hq_exists a).choose
  have hq_part : ∀ a : S, a - algebraMap k₀ S (π a) = ϖ * q_part a :=
    fun a => (hq_exists a).choose_spec
  have hq_alg : ∀ c : k₀, q_part (algebraMap k₀ S c) = 0 := fun c => by
    apply mul_left_cancel₀ hϖ_ne
    rw [← hq_part, hπ_alg, sub_self, mul_zero]
  have hπ_ϖ : π ϖ = 0 := by
    rw [← RingHom.mem_ker, hker, hϖ_span]
    exact Ideal.subset_span rfl
  let φ : S →ₐ[k₀] DualNumber k₀ :=
    { toFun := fun a => TrivSqZeroExt.inl (π a) + TrivSqZeroExt.inr (π (q_part a))
      map_one' := by
        have hq1 : q_part 1 = 0 := by simpa only [map_one] using hq_alg 1
        apply TrivSqZeroExt.ext
        · simp
        · simp [hq1]
      map_zero' := by
        have hq0 : q_part 0 = 0 := by simpa only [map_zero] using hq_alg 0
        apply TrivSqZeroExt.ext
        · simp
        · simp [hq0]
      map_add' := fun a b => by
        have hq_add : q_part (a + b) = q_part a + q_part b := by
          apply mul_left_cancel₀ hϖ_ne
          rw [mul_add, ← hq_part, ← hq_part, ← hq_part, map_add, map_add]
          ring
        apply TrivSqZeroExt.ext
        · simp
        · simp [hq_add]
      map_mul' := fun a b => by
        have ha : a = algebraMap k₀ S (π a) + ϖ * q_part a :=
          (eq_add_of_sub_eq (hq_part a)).trans (add_comm _ _)
        have hb : b = algebraMap k₀ S (π b) + ϖ * q_part b :=
          (eq_add_of_sub_eq (hq_part b)).trans (add_comm _ _)
        have hq_mul : ϖ * q_part (a * b) = ϖ * (algebraMap k₀ S (π a) * q_part b +
            algebraMap k₀ S (π b) * q_part a + ϖ * (q_part a * q_part b)) := by
          calc ϖ * q_part (a * b) = a * b - algebraMap k₀ S (π (a * b)) := (hq_part (a * b)).symm
            _ = (algebraMap k₀ S (π a) + ϖ * q_part a) *
                  (algebraMap k₀ S (π b) + ϖ * q_part b) -
                  algebraMap k₀ S (π a * π b) := by rw [← ha, ← hb, map_mul]
            _ = ϖ * (algebraMap k₀ S (π a) * q_part b +
                  algebraMap k₀ S (π b) * q_part a + ϖ * (q_part a * q_part b)) := by
                rw [map_mul]; ring
        have hq_eq : q_part (a * b) = algebraMap k₀ S (π a) * q_part b +
            algebraMap k₀ S (π b) * q_part a + ϖ * (q_part a * q_part b) :=
          mul_left_cancel₀ hϖ_ne hq_mul
        apply TrivSqZeroExt.ext
        · simp
        · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.snd_inr, add_zero, zero_add, map_mul, hq_eq, map_add,
            hπ_alg, hπ_ϖ, zero_mul]
          ring
      commutes' := fun c => by
        have hc : q_part (algebraMap k₀ S c) = 0 := hq_alg c
        apply TrivSqZeroExt.ext
        · rw [hπ_alg, TrivSqZeroExt.algebraMap_eq_inl]; simp
        · rw [hc, map_zero, TrivSqZeroExt.algebraMap_eq_inl]; simp }
  have hφ_ϖ : φ ϖ = DualNumber.eps := by
    have hq_ϖ : q_part ϖ = 1 := by
      apply mul_left_cancel₀ hϖ_ne
      rw [← hq_part, hπ_ϖ, map_zero, sub_zero, mul_one]
    apply TrivSqZeroExt.ext
    · simp [φ, hπ_ϖ]
    · simp [φ, hq_ϖ]
  obtain ⟨d_u, hdu⟩ : ∃ d_u, u = ϖ * d_u := by
    rw [hϖ_span] at hu_mem
    exact Ideal.mem_span_singleton.mp hu_mem
  by_cases hdu_unit : IsUnit d_u
  · refine Or.inl ?_
    rw [hϖ_span, hdu]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨↑hdu_unit.unit⁻¹, by rw [mul_assoc, hdu_unit.mul_val_inv, mul_one]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨d_u, rfl⟩
  · refine Or.inr ⟨ϖ, φ, hϖ_span, fun a => by simp [φ], hφ_ϖ, ?_⟩
    have hd_max : d_u ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalRing.mem_maximalIdeal _).mpr hdu_unit
    have hd_π0 : π d_u = 0 := RingHom.mem_ker.mp (hker ▸ hd_max)
    rw [hdu, map_mul, hφ_ϖ]
    have hd_eq : φ d_u = TrivSqZeroExt.inr (π (q_part d_u)) := by
      apply TrivSqZeroExt.ext
      · simp [φ, hd_π0]
      · simp [φ]
    rw [hd_eq, DualNumber.inr_eq_smul_eps]
    apply TrivSqZeroExt.ext
    · simp
    · simp

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveLine_stalk_maximalIdeal_eq_span {k₀ : Type u} [Field k₀] (t₀ : k₀)
    (M₀ : (Spec (.of k₀)).Modules) [IsInvertibleModule (Spec (.of k₀)) M₀]
    (e₀ : Γ(M₀, ⊤)) (he₀_nv : nvOpen M₀ e₀ = ⊤)
    (σ_t0 : Fin 2 → Γ(M₀, ⊤)) (hσ₀ : σ_t0 0 = e₀)
    (hσ₁ : σ_t0 1 = ((Scheme.ΓSpecIso (.of k₀)).inv t₀) • e₀)
    (hσ_gen : GeneratesStalks σ_t0)
    (y_t0 : Spec (.of k₀) ⟶ projectiveSpaceOver 1 (Spec (.of k₀)))
    (hy_fst : y_t0 ≫ (projectiveSpaceOver 1 (Spec (.of k₀)) ↘ Spec (.of k₀)) = 𝟙 _)
    (hy_snd : y_t0 ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
      toProjectiveSpaceAtUniverse σ_t0 hσ_gen)
    (V₁ : (projectiveSpaceOver 1 (Spec (.of k₀))).Opens) (hV₁ : IsAffineOpen V₁)
    (hpre_V₁ : V₁ = nvOpen (tautological
      (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))).bundle
      ((tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))).coord 0))
    (r₀₁ : Γ(projectiveSpaceOver 1 (Spec (.of k₀)), V₁))
    (hr₀₁ : r₀₁ = resO hpre_V₁.le (ratio (tautological
      (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))).coord 0 1))
    (y : projectiveSpaceOver 1 (Spec (.of k₀)))
    (hy_eq : y = y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀)))
    (hy_mem : y ∈ V₁) (hy_pre : y_t0 ⁻¹ᵁ V₁ = ⊤)
    (hy_app : y_t0.appLE V₁ ⊤ hy_pre.ge r₀₁ = (Scheme.ΓSpecIso (.of k₀)).inv t₀)
    (hDVR_y : IsDiscreteValuationRing
      ((projectiveSpaceOver 1 (Spec (.of k₀))).presheaf.stalk y)) :
    let P1 := projectiveSpaceOver 1 (Spec (.of k₀))
    let S_y := P1.presheaf.stalk y
    let u_y : S_y := (P1.presheaf.germ V₁ y hy_mem).hom r₀₁ -
      (P1.presheaf.germ V₁ y hy_mem).hom (((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top).hom
        ((Scheme.ΓSpecIso (.of k₀)).inv t₀))
    ∃ π₀ : S_y →+* k₀,
      (∀ c : k₀, π₀ ((P1.presheaf.germ V₁ y hy_mem).hom
        (((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))) = c) ∧
      π₀ u_y = 0 ∧
      RingHom.ker π₀ = IsLocalRing.maximalIdeal S_y ∧
      IsLocalRing.maximalIdeal S_y = Ideal.span (Singleton.singleton u_y) := by
  subst hy_eq
  let P1 := projectiveSpaceOver 1 (Spec (.of k₀))
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))
  let S_y := P1.presheaf.stalk (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀)))
  let _ : Algebra k₀ S_y :=
    ((P1.presheaf.germ V₁ (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) hy_mem).hom.comp
      (((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top).hom.comp
        (Scheme.ΓSpecIso (.of k₀)).inv.hom)).toAlgebra
  let u_y : S_y :=
    (P1.presheaf.germ V₁ (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) hy_mem).hom r₀₁ -
      algebraMap k₀ S_y t₀
  let π₀ : S_y →+* k₀ := (Scheme.stalkClosedPointTo y_t0).hom
  have hπ₀_alg : ∀ c : k₀, π₀ (algebraMap k₀ S_y c) = c := fun c => by
    have hgst := Scheme.germ_stalkClosedPointTo y_t0 V₁ hy_mem
    have h1 := congrArg (fun φ : Γ(P1, V₁) ⟶ CommRingCat.of k₀ =>
      φ (((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))) hgst
    change π₀ (algebraMap k₀ S_y c) = _ at h1
    rw [h1]
    have happ_le_top : (y_t0.app V₁ ≫
        ((Spec (.of k₀)).presheaf.mapIso (eqToIso hy_pre.symm).op ≪≫
          Scheme.ΓSpecIso (.of k₀)).hom) =
        y_t0.appLE V₁ ⊤ hy_pre.ge ≫ (Scheme.ΓSpecIso (.of k₀)).hom := by
      simp only [Scheme.Hom.appLE, Iso.trans_hom, Category.assoc]
      congr 2
    change ((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top ≫ y_t0.app V₁ ≫
        ((Spec (.of k₀)).presheaf.mapIso (eqToIso hy_pre.symm).op ≪≫
          Scheme.ΓSpecIso (.of k₀)).hom) ((Scheme.ΓSpecIso (.of k₀)).inv c) = c
    rw [happ_le_top]
    change (Scheme.ΓSpecIso (.of k₀)).hom (y_t0.appLE V₁ ⊤ hy_pre.ge
      (((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))) = c
    rw [appLE_comp_appLE_eq_id_apply y_t0 (P1 ↘ Spec (.of k₀)) V₁ hy_fst le_top hy_pre.ge]
    exact (Scheme.ΓSpecIso (.of k₀)).inv_hom_id_apply c
  have hπ₀_r01 : π₀ ((P1.presheaf.germ V₁
      (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) hy_mem).hom r₀₁) = t₀ := by
    have hgst := Scheme.germ_stalkClosedPointTo y_t0 V₁ hy_mem
    have h1 := congrArg (fun φ : Γ(P1, V₁) ⟶ CommRingCat.of k₀ => φ r₀₁) hgst
    change π₀ ((P1.presheaf.germ V₁
      (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) hy_mem).hom r₀₁) = _ at h1
    rw [h1]
    have happ_le_top : (y_t0.app V₁ ≫
        ((Spec (.of k₀)).presheaf.mapIso (eqToIso hy_pre.symm).op ≪≫
          Scheme.ΓSpecIso (.of k₀)).hom) =
        y_t0.appLE V₁ ⊤ hy_pre.ge ≫ (Scheme.ΓSpecIso (.of k₀)).hom := by
      simp only [Scheme.Hom.appLE, Iso.trans_hom, Category.assoc]
      congr 2
    change (y_t0.app V₁ ≫ _) r₀₁ = _
    rw [happ_le_top]
    change (Scheme.ΓSpecIso (.of k₀)).hom (y_t0.appLE V₁ ⊤ hy_pre.ge r₀₁) = _
    rw [hy_app]
    exact (Scheme.ΓSpecIso (.of k₀)).inv_hom_id_apply t₀
  have hπ₀_u_y : π₀ u_y = 0 := by
    dsimp [u_y]
    rw [map_sub, hπ₀_r01, hπ₀_alg, sub_self]
  have hker_π₀ : RingHom.ker π₀ = IsLocalRing.maximalIdeal S_y := by
    have hsurj : Function.Surjective π₀ := fun c => ⟨algebraMap k₀ S_y c, hπ₀_alg c⟩
    have hmax : (RingHom.ker π₀).IsMaximal := RingHom.ker_isMaximal_of_surjective π₀ hsurj
    exact IsLocalRing.eq_maximalIdeal hmax
  have hu_y_mem : u_y ∈ IsLocalRing.maximalIdeal S_y :=
    hker_π₀ ▸ (RingHom.mem_ker.mpr hπ₀_u_y)
  have hu_y_gen : IsLocalRing.maximalIdeal S_y = Ideal.span (Singleton.singleton u_y) := by
    rcases maximalIdeal_eq_span_or_exists_dualNumber π₀ hπ₀_alg hker_π₀ u_y hu_y_mem with
      hgen | ⟨ϖ, φ_dual, hϖ_span, hφ_fst, hφ_ϖ, hφ_uy⟩
    · exact hgen
    · exfalso
      let Dk := DualNumber k₀
      let φ_dual_cat := CommRingCat.ofHom φ_dual.toRingHom
      let t_dual : Spec (.of Dk) ⟶ P1 :=
        Spec.map φ_dual_cat ≫
          P1.fromSpecStalk (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀)))
      let φDk : Spec (.of Dk) ⟶ Spec (.of k₀) :=
        Spec.map (CommRingCat.ofHom (algebraMap k₀ Dk))
      have ht_str : t_dual ≫ (P1 ↘ Spec (.of k₀)) = φDk := by
        apply ext_of_isAffine
        apply (cancel_epi (Scheme.ΓSpecIso (.of k₀)).inv).mp
        ext c
        dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
        have happ_comp1 : (t_dual ≫ (P1 ↘ Spec (.of k₀))).appTop =
            (P1 ↘ Spec (.of k₀)).appTop ≫
              (P1.fromSpecStalk (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀)))).appTop ≫
              (Spec.map φ_dual_cat).appTop := by
          dsimp only [t_dual]
          rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
        rw [happ_comp1, fromSpecStalk_appTop]
        dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
        rw [appTop_germ_eq_appLE_germ (P1 ↘ Spec (.of k₀)) V₁ _ hy_mem]
        change ((Spec.map φ_dual_cat).appTop)
            ((Scheme.ΓSpecIso (CommRingCat.of S_y)).inv (algebraMap k₀ S_y c)) =
          φDk.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c)
        have hnat1 := congrArg (fun φ : CommRingCat.of S_y ⟶ Γ(Spec (.of Dk), ⊤) =>
          φ (algebraMap k₀ S_y c)) (Scheme.ΓSpecIso_inv_naturality φ_dual_cat)
        have hnat2 := congrArg (fun φ : CommRingCat.of k₀ ⟶ Γ(Spec (.of Dk), ⊤) => φ c)
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k₀ Dk)))
        dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat1 hnat2
        rw [← hnat1]
        change (Scheme.ΓSpecIso (.of Dk)).inv (φ_dual (algebraMap k₀ S_y c)) = _
        rw [AlgHom.commutes]
        exact hnat2
      have ht_pt : ∀ p : Spec (.of Dk),
          t_dual p = y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀)) := fun p => by
        have hp_map : (Spec.map φ_dual_cat) p = IsLocalRing.closedPoint S_y := by
          apply PrimeSpectrum.ext
          ext s
          change φ_dual s ∈ p.asIdeal ↔ s ∈ IsLocalRing.maximalIdeal S_y
          rw [dualNumber_prime_asIdeal p, dualNumber_mem_span_eps_iff, hφ_fst s, ← hker_π₀,
            RingHom.mem_ker]
        change (P1.fromSpecStalk (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))))
          ((Spec.map φ_dual_cat) p) =
          y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))
        rw [hp_map, P1.fromSpecStalk_closedPoint]
      have ht_pre_V₁ : t_dual ⁻¹ᵁ V₁ = ⊤ :=
        eq_top_iff.mpr fun p _ => Eq.mpr (congrArg (· ∈ V₁) (ht_pt p)) hy_mem
      have hfrom_pre_V₁ :
          P1.fromSpecStalk (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) ⁻¹ᵁ V₁ = ⊤ :=
        fromSpecStalk_preimage_eq_top _ V₁ hy_mem
      have ht_dual_app : ∀ a : Γ(P1, V₁), t_dual.appLE V₁ ⊤ ht_pre_V₁.ge a =
          (Scheme.ΓSpecIso (.of Dk)).inv (φ_dual ((P1.presheaf.germ V₁
            (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) hy_mem).hom a)) := fun a => by
        have hcomp := (Spec.map φ_dual_cat).appLE_comp_appLE
          (P1.fromSpecStalk (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀)))) V₁ ⊤ ⊤
          hfrom_pre_V₁.ge le_top
        have h1 := congrArg (fun φ : Γ(P1, V₁) ⟶ Γ(Spec (.of Dk), ⊤) => φ a) hcomp
        dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h1
        change _ = t_dual.appLE V₁ ⊤ ht_pre_V₁.ge a at h1
        rw [← h1, fromSpecStalk_appLE _ V₁ hy_mem hfrom_pre_V₁.ge,
          SimplyBranched.Padic.appLE_top_top_eq]
        dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
        change ((Spec.map φ_dual_cat).appTop) ((Scheme.ΓSpecIso (CommRingCat.of S_y)).inv _) = _
        have hnat := congrArg (fun φ : CommRingCat.of S_y ⟶ Γ(Spec (.of Dk), ⊤) =>
          φ ((P1.presheaf.germ V₁ (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) hy_mem).hom a))
          (Scheme.ΓSpecIso_inv_naturality φ_dual_cat)
        dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
        exact hnat.symm
      have ht_app_r01 : t_dual.appLE V₁ ⊤ ht_pre_V₁.ge r₀₁ =
          (Scheme.ΓSpecIso (.of Dk)).inv (algebraMap k₀ Dk t₀) := by
        rw [ht_dual_app r₀₁]
        congr 1
        have hu_sub : φ_dual u_y = φ_dual ((P1.presheaf.germ V₁
            (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) hy_mem).hom r₀₁) -
            φ_dual (algebraMap k₀ S_y t₀) :=
          map_sub φ_dual _ _
        rw [hφ_uy, AlgHom.commutes] at hu_sub
        exact sub_eq_zero.mp hu_sub.symm
      have ht_eq_y : t_dual = φDk ≫ y_t0 := by
        apply pullback.hom_ext
        · change t_dual ≫ (P1 ↘ Spec (.of k₀)) = (φDk ≫ y_t0) ≫ (P1 ↘ Spec (.of k₀))
          rw [ht_str, Category.assoc, hy_fst, Category.comp_id]
        · let L_t := (Scheme.Modules.pullback t_dual).obj t₀_proj.bundle
          let _ : IsInvertibleModule (Spec (.of Dk)) L_t := inferInstance
          let v : Fin 2 → Γ(L_t, ⊤) := fun i =>
            pullbackGlobalSections t_dual t₀_proj.bundle (t₀_proj.coord i)
          have hv₀_nv : nvOpen L_t (v 0) = ⊤ := by
            dsimp [v]
            rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections, ← hpre_V₁]
            exact ht_pre_V₁
          have hv_gen : GeneratesStalks v := by
            refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun w => ?_
            refine ⟨0, ?_⟩
            change w ∈ nvOpen L_t (v 0)
            rw [hv₀_nv]
            trivial
          have hv₁_eq : v 1 = (t_dual.appLE V₁ ⊤ ht_pre_V₁.ge r₀₁) • v 0 := by
            have hsm := congrArg (resM (L := t₀_proj.bundle) hpre_V₁.le) (ratio_smul t₀_proj.coord 0 1)
            rw [resM_smul, resM_resT, resM_resT] at hsm
            have hpb := congrArg (pullbackSectionHom t_dual t₀_proj.bundle V₁ ⊤ ht_pre_V₁.ge) hsm
            rw [pullbackSectionHom_smul, pullbackSectionHom_resT, pullbackSectionHom_resT, ← hr₀₁] at hpb
            exact hpb.symm
          have ht_toInt : t_dual ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
              toProjectiveSpaceAtUniverse v hv_gen := by
            apply pointsOfHom_injective
            have heq : pointsOfHom (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀))) =
                Quotient.mk (setoid P1 1) t₀_proj := rfl
            rw [pointsOfHom_comp, heq, pullbackPoints_mk]
            exact (pointsOfHom_toProjectiveSpaceAtUniverse v hv_gen).symm
          let L_yDk := (Scheme.Modules.pullback φDk).obj M₀
          let _ : IsInvertibleModule (Spec (.of Dk)) L_yDk := inferInstance
          let w_y : Fin 2 → Γ(L_yDk, ⊤) := fun a => pullbackGlobalSections φDk M₀ (σ_t0 a)
          have hw₀_nv : nvOpen L_yDk (w_y 0) = ⊤ := by
            dsimp [w_y]
            rw [hσ₀, Stacks.RatioPullback.nvOpen_pullbackGlobalSections, he₀_nv]
            rfl
          have hw_gen : GeneratesStalks w_y := by
            refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun w => ?_
            refine ⟨0, ?_⟩
            change w ∈ nvOpen L_yDk (w_y 0)
            rw [hw₀_nv]
            trivial
          have hw₁_eq : w_y 1 = ((Scheme.ΓSpecIso (.of Dk)).inv (algebraMap k₀ Dk t₀)) • w_y 0 := by
            dsimp only [w_y]
            rw [hσ₁, hσ₀, pullbackGlobalSections_smul]
            congr 1
            have hnat := congrArg (fun φ : CommRingCat.of k₀ ⟶ Γ(Spec (.of Dk), ⊤) => φ t₀)
              (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k₀ Dk)))
            dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
            exact hnat.symm
          have hy_toInt : (φDk ≫ y_t0) ≫
              projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
              toProjectiveSpaceAtUniverse w_y hw_gen := by
            apply pointsOfHom_injective
            rw [Category.assoc, hy_snd]
            have heq := pointsOfHom_toProjectiveSpaceAtUniverse σ_t0 hσ_gen
            rw [pointsOfHom_comp, heq, pullbackPoints_mk]
            exact (pointsOfHom_toProjectiveSpaceAtUniverse w_y hw_gen).symm
          rw [ht_toInt, hy_toInt]
          refine toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ ?_
          exact crossMultiplies_two_of_eq v w_y rfl
            (hv₁_eq.trans (congrArg (· • v 0) ht_app_r01)) rfl hw₁_eq
      have hpb_pre_V₁ : (φDk ≫ y_t0) ⁻¹ᵁ V₁ = ⊤ := by
        rw [Scheme.Hom.comp_preimage, hy_pre]
        rfl
      have hφ_germ_snd : ∀ a : Γ(P1, V₁),
          (φ_dual ((P1.presheaf.germ V₁
            (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) hy_mem).hom a)).snd = 0 := fun a => by
        have heq_app : t_dual.appLE V₁ ⊤ ht_pre_V₁.ge a =
            (φDk ≫ y_t0).appLE V₁ ⊤ hpb_pre_V₁.ge a := by
          have haux : ∀ {f₁ f₂ : Spec (.of Dk) ⟶ P1} (h : f₁ = f₂)
              (e₁ : ⊤ ≤ f₁ ⁻¹ᵁ V₁) (e₂ : ⊤ ≤ f₂ ⁻¹ᵁ V₁),
              f₁.appLE V₁ ⊤ e₁ a = f₂.appLE V₁ ⊤ e₂ a := by
            rintro f₁ _ rfl _ _; rfl
          exact haux ht_eq_y ht_pre_V₁.ge hpb_pre_V₁.ge
        have hlhs := ht_dual_app a
        have hrhs : (φDk ≫ y_t0).appLE V₁ ⊤ hpb_pre_V₁.ge a =
            (Scheme.ΓSpecIso (.of Dk)).inv (algebraMap k₀ Dk ((Scheme.ΓSpecIso (.of k₀)).hom
              (y_t0.appLE V₁ ⊤ hy_pre.ge a))) := by
          have hcomp := φDk.appLE_comp_appLE y_t0 V₁ ⊤ ⊤ hy_pre.ge le_top
          have h1 := congrArg (fun φ : Γ(P1, V₁) ⟶ Γ(Spec (.of Dk), ⊤) => φ a) hcomp
          dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h1
          change _ = (φDk ≫ y_t0).appLE V₁ ⊤ hpb_pre_V₁.ge a at h1
          rw [← h1, SimplyBranched.Padic.appLE_top_top_eq]
          have hnat := congrArg (fun φ : CommRingCat.of k₀ ⟶ Γ(Spec (.of Dk), ⊤) =>
            φ ((Scheme.ΓSpecIso (.of k₀)).hom (y_t0.appLE V₁ ⊤ hy_pre.ge a)))
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k₀ Dk)))
          dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
            CommRingCat.hom_ofHom] at hnat
          erw [(Scheme.ΓSpecIso (.of k₀)).hom_inv_id_apply] at hnat
          dsimp only [φDk]
          exact hnat.symm
        rw [hlhs, hrhs] at heq_app
        have hinj := (Scheme.ΓSpecIso (.of Dk)).commRingCatIsoToRingEquiv.symm.injective heq_app
        rw [hinj, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
      let py := hV₁.primeIdealOf ⟨y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀)), hy_mem⟩
      let _ : Algebra Γ(P1, V₁) S_y :=
        P1.presheaf.algebra_section_stalk ⟨y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀)), hy_mem⟩
      have _ : IsLocalization.AtPrime S_y py.asIdeal :=
        hV₁.isLocalization_stalk ⟨y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀)), hy_mem⟩
      obtain ⟨⟨aϖ, bϖ⟩, hmk_ϖ⟩ := IsLocalization.mk'_surjective py.asIdeal.primeCompl ϖ
      dsimp only at hmk_ϖ
      have hb_not_max : algebraMap Γ(P1, V₁) S_y bϖ.1 ∉ IsLocalRing.maximalIdeal S_y := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S_y) py.asIdeal]
        intro hmem
        have hb_unit : IsUnit (algebraMap Γ(P1, V₁) S_y bϖ.1) :=
          IsLocalization.map_units S_y bϖ
        exact IsLocalRing.notMem_maximalIdeal.mpr hb_unit
          (IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := S_y) py.asIdeal ▸ hmem)
      have hmul_ϖ : ϖ * algebraMap Γ(P1, V₁) S_y bϖ.1 = algebraMap Γ(P1, V₁) S_y aϖ := by
        rw [← hmk_ϖ, mul_comm, IsLocalization.mk'_spec']
      have hprod_snd := congrArg TrivSqZeroExt.snd (congrArg φ_dual hmul_ϖ)
      rw [map_mul, DualNumber.snd_mul, hφ_ϖ, DualNumber.fst_eps, DualNumber.snd_eps,
        zero_mul, zero_add, one_mul, hφ_fst (algebraMap Γ(P1, V₁) S_y bϖ.1)] at hprod_snd
      change π₀ (algebraMap Γ(P1, V₁) S_y bϖ.1) =
        (φ_dual ((P1.presheaf.germ V₁
          (y_t0 (IsLocalRing.closedPoint (CommRingCat.of k₀))) hy_mem).hom aϖ)).snd at hprod_snd
      rw [hφ_germ_snd aϖ] at hprod_snd
      exact hb_not_max (hker_π₀ ▸ RingHom.mem_ker.mpr hprod_snd)
  exact ⟨π₀, hπ₀_alg, hπ₀_u_y, hker_π₀, hu_y_gen⟩

set_option backward.isDefEq.respectTransparency false in
private theorem maximalIdeal_eq_span_stalkMap_of_unramified {k₀ : Type u} [Field k₀] [IsAlgClosed k₀]
    (C₀ : SmoothCurve k₀) (P1 : Scheme.{u}) (P1_str : P1 ⟶ Spec (.of k₀))
    (π_hom : C₀.toScheme ⟶ P1) (hπ_over : π_hom ≫ P1_str = C₀.str)
    (V₁ : P1.Opens) (z : C₀.toScheme) (hy_mem : π_hom z ∈ V₁)
    (u_y : P1.presheaf.stalk (π_hom z))
    (π₀ : P1.presheaf.stalk (π_hom z) →+* k₀)
    (hπ₀_alg : ∀ c : k₀, π₀ ((P1.presheaf.germ V₁ (π_hom z) hy_mem).hom
      ((P1_str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))) = c)
    (hπ₀_uy : π₀ u_y = 0)
    (hker_π₀ : RingHom.ker π₀ = IsLocalRing.maximalIdeal (P1.presheaf.stalk (π_hom z)))
    (hu_y_gen : IsLocalRing.maximalIdeal (P1.presheaf.stalk (π_hom z)) =
      Ideal.span (Singleton.singleton u_y))
    (hz_ne : z ≠ genericPoint C₀.toScheme)
    (hDVR_z : IsDiscreteValuationRing (C₀.toScheme.presheaf.stalk z))
    (hz_unram : UnramifiedAt π_hom z)
    (V_z : C₀.toScheme.Opens) (hV_z : z ∈ V_z) :
    IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk z) =
        Ideal.span (Singleton.singleton ((π_hom.stalkMap z).hom u_y)) ∧
      (∀ c : k₀, (π_hom.stalkMap z).hom ((P1.presheaf.germ V₁ (π_hom z) hy_mem).hom
        ((P1_str.appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv c))) =
        (C₀.toScheme.presheaf.germ ⊤ z trivial).hom
          (C₀.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c))) := by
  let S_y := P1.presheaf.stalk (π_hom z)
  let _ : Algebra k₀ S_y :=
    ((P1.presheaf.germ V₁ (π_hom z) hy_mem).hom.comp
      ((P1_str.appLE ⊤ V₁ le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom)).toAlgebra
  have hcl_z : IsClosed ({z} : Set C₀.toScheme) :=
    (isClosed_and_isDVR_stalk_of_ne_genericPoint C₀ z hz_ne).1
  obtain ⟨Wz, hWz, hzWz, _hWz_le⟩ := exists_isAffineOpen_mem_and_subset (U := V_z) hV_z
  let S_z := C₀.toScheme.presheaf.stalk z
  let _ : Algebra k₀ Γ(C₀.toScheme, Wz) :=
    ((C₀.str.appLE ⊤ Wz le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom).toAlgebra
  let _ : Algebra Γ(C₀.toScheme, Wz) S_z := C₀.toScheme.presheaf.algebra_section_stalk ⟨z, hzWz⟩
  let _ : Algebra k₀ S_z :=
    ((C₀.toScheme.presheaf.germ Wz z hzWz).hom.comp
      ((C₀.str.appLE ⊤ Wz le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom)).toAlgebra
  have _ : IsScalarTower k₀ Γ(C₀.toScheme, Wz) S_z := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : SmoothOfRelativeDimension 1 C₀.str := C₀.smoothRelDim
  have _ : LocallyOfFiniteType C₀.str := by
    have _ : Smooth C₀.str := SmoothOfRelativeDimension.smooth 1 _
    infer_instance
  have hft_Wz : Algebra.FiniteType k₀ Γ(C₀.toScheme, Wz) :=
    RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.appLE @LocallyOfFiniteType C₀.str inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨Wz, hWz⟩ le_top).comp
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (.of k₀)).symm.commRingCatIsoToRingEquiv.surjective))
  let pz := hWz.primeIdealOf ⟨z, hzWz⟩
  have hpz_max : pz.asIdeal.IsMaximal := hWz.primeIdealOf_isMaximal_of_isClosed ⟨z, hzWz⟩ hcl_z
  have _ : IsLocalization.AtPrime S_z pz.asIdeal := hWz.isLocalization_stalk ⟨z, hzWz⟩
  let _ : Algebra k₀ (C₀.toScheme.residueField z) :=
    ((C₀.toScheme.residue z).hom.comp
      ((algebraMap Γ(C₀.toScheme, Wz) S_z).comp (algebraMap k₀ Γ(C₀.toScheme, Wz)))).toAlgebra
  have hsurj_res_z : Function.Surjective (algebraMap k₀ (C₀.toScheme.residueField z)) :=
    surjective_comp_residue_of_isLocalization_atPrime pz.asIdeal hpz_max
  have hbij_res_z : Function.Bijective (algebraMap k₀ (C₀.toScheme.residueField z)) :=
    ⟨RingHom.injective _, hsurj_res_z⟩
  let e_κz := (RingEquiv.ofBijective _ hbij_res_z).symm
  let π_z : S_z →+* k₀ := e_κz.toRingHom.comp (C₀.toScheme.residue z).hom
  have hπz_alg : ∀ c : k₀, π_z (algebraMap k₀ S_z c) = c := fun c => by
    change e_κz (algebraMap k₀ (C₀.toScheme.residueField z) c) = c
    exact e_κz.apply_symm_apply c
  have hker_πz : RingHom.ker π_z = IsLocalRing.maximalIdeal S_z := by
    ext x
    rw [RingHom.mem_ker]
    change e_κz ((C₀.toScheme.residue z).hom x) = 0 ↔ _
    rw [RingEquiv.map_eq_zero_iff]
    exact IsLocalRing.residue_eq_zero_iff _
  have hstalk_alg_top : ∀ c : k₀, (π_hom.stalkMap z).hom (algebraMap k₀ S_y c) =
      (C₀.toScheme.presheaf.germ ⊤ z trivial).hom
        (C₀.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c)) := fun c => by
    have h1 : algebraMap k₀ S_y c = (P1.presheaf.germ ⊤ (π_hom z) trivial).hom
        (P1_str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c)) :=
      (appTop_germ_eq_appLE_germ P1_str V₁ (π_hom z) hy_mem ((Scheme.ΓSpecIso (.of k₀)).inv c)).symm
    rw [h1]
    have hgerm := congrArg (fun φ : Γ(P1, ⊤) ⟶ S_z =>
      φ (P1_str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c))) (π_hom.germ_stalkMap ⊤ z trivial)
    have hg2 : (π_hom.app ⊤ ≫ C₀.toScheme.presheaf.germ (π_hom ⁻¹ᵁ ⊤) z trivial)
        (P1_str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c)) =
        (C₀.toScheme.presheaf.germ ⊤ z trivial).hom
          (C₀.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c)) := by
      have hcomp_app : P1_str.appTop ≫ π_hom.app ⊤ ≫
          C₀.toScheme.presheaf.germ (π_hom ⁻¹ᵁ ⊤) z trivial =
          C₀.str.appTop ≫ C₀.toScheme.presheaf.germ ⊤ z trivial := by
        have htop_f : (π_hom ≫ P1_str).appTop = P1_str.appTop ≫ π_hom.appTop :=
          Scheme.Hom.comp_appTop _ _
        have hpre : π_hom.app ⊤ ≫ C₀.toScheme.presheaf.germ (π_hom ⁻¹ᵁ ⊤) z trivial =
            π_hom.appTop ≫ C₀.toScheme.presheaf.germ ⊤ z trivial := by
          rw [← SimplyBranched.Padic.appLE_top_top_eq π_hom
            (le_top : (⊤ : C₀.toScheme.Opens) ≤ π_hom ⁻¹ᵁ ⊤)]
          dsimp only [Scheme.Hom.appLE]
          rw [Category.assoc, C₀.toScheme.presheaf.germ_res]
        rw [hpre, ← Category.assoc, ← htop_f, hπ_over]
      exact congrArg (fun φ : Γ(Spec (.of k₀), ⊤) ⟶ S_z =>
        φ ((Scheme.ΓSpecIso (.of k₀)).inv c)) hcomp_app
    exact hgerm.trans hg2
  have hstalk_alg : ∀ c : k₀, (π_hom.stalkMap z).hom (algebraMap k₀ S_y c) =
      algebraMap k₀ S_z c := fun c => by
    have h2 : algebraMap k₀ S_z c = (C₀.toScheme.presheaf.germ ⊤ z trivial).hom
        (C₀.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv c)) :=
      (appTop_germ_eq_appLE_germ C₀.str Wz z hzWz ((Scheme.ΓSpecIso (.of k₀)).inv c)).symm
    exact (hstalk_alg_top c).trans h2.symm
  have h_mz_gen : IsLocalRing.maximalIdeal S_z =
      Ideal.span (Singleton.singleton ((π_hom.stalkMap z).hom u_y)) := by
    have hu_z_mem : (π_hom.stalkMap z).hom u_y ∈ IsLocalRing.maximalIdeal S_z := by
      have _ : IsLocalHom (π_hom.stalkMap z).hom := inferInstance
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hunit
      exact IsLocalRing.notMem_maximalIdeal.mpr (IsLocalHom.map_nonunit _ hunit)
        (hker_π₀ ▸ RingHom.mem_ker.mpr hπ₀_uy)
    rcases maximalIdeal_eq_span_or_exists_dualNumber π_z hπz_alg hker_πz
        ((π_hom.stalkMap z).hom u_y) hu_z_mem with
      hgen | ⟨ϖ_z, ψ_dual, hϖz_span, hψ_fst, hψ_ϖz, hψ_uy⟩
    · exact hgen
    · exfalso
      let Dk := DualNumber k₀
      let _ : Algebra S_y S_z := (π_hom.stalkMap z).hom.toAlgebra
      obtain ⟨Uu, hUu, hzu, Vu, hVu, eu, hu⟩ := hz_unram
      have hstalk_unram : (π_hom.stalkMap z).hom.FormallyUnramified := by
        let _ : Algebra Γ(P1, Vu) Γ(C₀.toScheme, Uu) := (π_hom.appLE Vu Uu eu).hom.toAlgebra
        have _ : Algebra.Unramified Γ(P1, Vu) Γ(C₀.toScheme, Uu) := hu
        rw [AlgebraicGeometry.formallyUnramified_stalkMap_iff Vu hVu Uu hUu eu hzu]
        exact Algebra.FormallyUnramified.comp Γ(P1, Vu) Γ(C₀.toScheme, Uu) _
      have _ : Algebra.FormallyUnramified S_y S_z := RingHom.formallyUnramified_algebraMap.mp hstalk_unram
      let _ : Algebra S_y Dk := ((algebraMap k₀ Dk).comp π₀).toAlgebra
      have hsy_split : ∀ a : S_y, ∃ q : S_y, a = algebraMap k₀ S_y (π₀ a) + u_y * q := fun a => by
        have ha_mem : a - algebraMap k₀ S_y (π₀ a) ∈ IsLocalRing.maximalIdeal S_y := by
          rw [← hker_π₀, RingHom.mem_ker, map_sub]
          exact sub_eq_zero.mpr (hπ₀_alg (π₀ a)).symm
        rw [hu_y_gen] at ha_mem
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ha_mem
        exact ⟨q, (eq_add_of_sub_eq hq).trans (add_comm _ _)⟩
      have hsy_ψ : ∀ a : S_y, ψ_dual ((π_hom.stalkMap z).hom a) = algebraMap S_y Dk a := fun a => by
        obtain ⟨q, hq⟩ := hsy_split a
        calc ψ_dual ((π_hom.stalkMap z).hom a)
            = ψ_dual ((π_hom.stalkMap z).hom (algebraMap k₀ S_y (π₀ a) + u_y * q)) :=
              congrArg (fun x => ψ_dual ((π_hom.stalkMap z).hom x)) hq
          _ = ψ_dual (algebraMap k₀ S_z (π₀ a) +
                (π_hom.stalkMap z).hom u_y * (π_hom.stalkMap z).hom q) := by
              rw [map_add, map_mul, hstalk_alg]
          _ = algebraMap k₀ Dk (π₀ a) := by
              rw [map_add, map_mul, AlgHom.commutes, hψ_uy, zero_mul, add_zero]
          _ = algebraMap S_y Dk a := rfl
      have hsy_πz : ∀ a : S_y, π_z ((π_hom.stalkMap z).hom a) = π₀ a := fun a => by
        obtain ⟨q, hq⟩ := hsy_split a
        have hπz_uy : π_z ((π_hom.stalkMap z).hom u_y) = 0 :=
          RingHom.mem_ker.mp (hker_πz ▸ hu_z_mem)
        calc π_z ((π_hom.stalkMap z).hom a)
            = π_z ((π_hom.stalkMap z).hom (algebraMap k₀ S_y (π₀ a) + u_y * q)) :=
              congrArg (fun x => π_z ((π_hom.stalkMap z).hom x)) hq
          _ = π_z (algebraMap k₀ S_z (π₀ a) +
                (π_hom.stalkMap z).hom u_y * (π_hom.stalkMap z).hom q) := by
              rw [map_add, map_mul, hstalk_alg]
          _ = π₀ a := by
              rw [map_add, map_mul, hπz_alg, hπz_uy, zero_mul, add_zero]
      let f₁ : S_z →ₐ[S_y] Dk :=
        { toRingHom := ψ_dual.toRingHom
          commutes' := fun a => hsy_ψ a }
      let f₂ : S_z →ₐ[S_y] Dk :=
        { toRingHom := (algebraMap k₀ Dk).comp π_z
          commutes' := fun a => by
            change algebraMap k₀ Dk (π_z ((π_hom.stalkMap z).hom a)) = algebraMap k₀ Dk (π₀ a)
            rw [hsy_πz a] }
      let fstRing := dualNumberFst k₀
      let I : Ideal Dk := RingHom.ker fstRing
      have hI : I ^ 2 = ⊥ := dualNumber_ker_fst_sq
      have hf_eq : f₁ = f₂ := Algebra.FormallyUnramified.comp_injective I hI (by
        ext s
        apply Ideal.Quotient.eq.mpr
        change fstRing (f₁ s - f₂ s) = 0
        rw [map_sub]
        have h1 : fstRing (f₁ s) = π_z s := hψ_fst s
        have h2 : fstRing (f₂ s) = π_z s := by
          change (algebraMap k₀ Dk (π_z s)).fst = π_z s
          rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]
        rw [h1, h2, sub_self])
      have heps0 := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hf_eq ϖ_z)
      have hlhs : (f₁ ϖ_z).snd = 1 := by
        change (ψ_dual ϖ_z).snd = 1
        rw [hψ_ϖz]
        rfl
      have hrhs : (f₂ ϖ_z).snd = 0 := by
        change (algebraMap k₀ Dk (π_z ϖ_z)).snd = 0
        rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
      rw [hlhs, hrhs] at heps0
      exact one_ne_zero heps0
  exact ⟨h_mz_gen, hstalk_alg_top⟩

set_option backward.isDefEq.respectTransparency false in
private theorem uniformizer_of_unramified_pencil_at_zero {k₀ : Type u} [Field k₀]
    (C₀ : SmoothCurve k₀) (L₀ : C₀.toScheme.Modules) [IsInvertibleModule C₀.toScheme L₀]
    (f g b₀ b_j0 : Γ(L₀, ⊤)) (hfg_gen : GeneratesStalks ![f, g]) (t₀ : k₀)
    (hb0_eq_fg : NonDegenerateCurveEmbedding.scalarOfHom C₀.str t₀ • f - g = b₀)
    (V₁ : (projectiveSpaceOver 1 (Spec (.of k₀))).Opens)
    (hpre_V₁ : V₁ = nvOpen (tautological
      (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))).bundle
      ((tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))).coord 0))
    (r₀₁ : Γ(projectiveSpaceOver 1 (Spec (.of k₀)), V₁))
    (hr₀₁ : r₀₁ = resO hpre_V₁.le (ratio (tautological
      (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))).coord 0 1))
    (π_hom : C₀.toScheme ⟶ projectiveSpaceOver 1 (Spec (.of k₀)))
    (hπ_snd : π_hom ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
      toProjectiveSpaceAtUniverse ![f, g] hfg_gen)
    (hpi_pre_V₁ : π_hom ⁻¹ᵁ V₁ = nvOpen L₀ f)
    (z : C₀.toScheme) (hy_mem : π_hom z ∈ V₁)
    (_hDVR_z : IsDiscreteValuationRing (C₀.toScheme.presheaf.stalk z))
    (V_z : C₀.toScheme.Opens) (hV_z : z ∈ V_z)
    (hV_le_f : V_z ≤ nvOpen L₀ f) (hV_le_bj : V_z ≤ nvOpen L₀ b_j0)
    (h_mz_gen : IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk z) =
      Ideal.span (Singleton.singleton
        ((π_hom.stalkMap z).hom (((projectiveSpaceOver 1 (Spec (.of k₀))).presheaf.germ V₁
          (π_hom z) hy_mem).hom r₀₁) -
          (C₀.toScheme.presheaf.germ ⊤ z trivial).hom (C₀.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv t₀))))) :
    IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk z) =
      Ideal.span (Singleton.singleton ((C₀.toScheme.presheaf.germ V_z z hV_z).hom
        (div b_j0 hV_le_bj (resT V_z b₀)))) := by
  let P1 := projectiveSpaceOver 1 (Spec (.of k₀))
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))
  let S_z := C₀.toScheme.presheaf.stalk z
  let K_z := FractionRing S_z
  let _ : Field K_z := IsFractionRing.toField S_z (K := K_z)
  let alg_cat := CommRingCat.ofHom (algebraMap S_z K_z)
  let η_z : Spec (.of K_z) ⟶ C₀.toScheme :=
    Spec.map alg_cat ≫ C₀.toScheme.fromSpecStalk z
  have hη_mem_Vz : η_z default ∈ V_z := by
    have hr : η_z default ∈ Set.range (C₀.toScheme.fromSpecStalk z) :=
      ⟨(Spec.map alg_cat) default, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    exact hr.mem_open V_z.isOpen hV_z
  have hη_pre_Vz : η_z ⁻¹ᵁ V_z = ⊤ :=
    eq_top_iff.mpr fun p _ => Subsingleton.elim p default ▸ hη_mem_Vz
  have hV_le_pi : V_z ≤ π_hom ⁻¹ᵁ V₁ := by rw [hpi_pre_V₁]; exact hV_le_f
  have hηpi_pre_V₁ : (η_z ≫ π_hom) ⁻¹ᵁ V₁ = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hp : η_z p ∈ V_z := (SetLike.ext_iff.mp hη_pre_Vz p).mpr trivial
    exact hV_le_pi hp
  have hKz_stalk_eq : (π_hom.stalkMap z).hom ((P1.presheaf.germ V₁ (π_hom z) hy_mem).hom r₀₁) =
      (C₀.toScheme.presheaf.germ V_z z hV_z).hom (div f hV_le_f (resT V_z g)) := by
    apply IsFractionRing.injective S_z K_z
    let φ_pi := η_z ≫ π_hom
    let L_pb := (Scheme.Modules.pullback φ_pi).obj t₀_proj.bundle
    let _ : IsInvertibleModule (Spec (.of K_z)) L_pb := inferInstance
    let w₀ := pullbackGlobalSections φ_pi t₀_proj.bundle (t₀_proj.coord 0)
    let w₁ := pullbackGlobalSections φ_pi t₀_proj.bundle (t₀_proj.coord 1)
    have hw₀_nv : nvOpen L_pb w₀ = ⊤ := by
      dsimp [w₀]
      rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections, ← hpre_V₁]
      exact hηpi_pre_V₁
    have hw₁_eq : w₁ = (φ_pi.appLE V₁ ⊤ hηpi_pre_V₁.ge r₀₁) • w₀ := by
      have hsm := congrArg (resM (L := t₀_proj.bundle) hpre_V₁.le) (ratio_smul t₀_proj.coord 0 1)
      rw [resM_smul, resM_resT, resM_resT] at hsm
      have hpb := congrArg (pullbackSectionHom φ_pi t₀_proj.bundle V₁ ⊤ hηpi_pre_V₁.ge) hsm
      rw [pullbackSectionHom_smul, pullbackSectionHom_resT, pullbackSectionHom_resT, ← hr₀₁] at hpb
      exact hpb.symm
    let M_pb := (Scheme.Modules.pullback η_z).obj L₀
    let _ : IsInvertibleModule (Spec (.of K_z)) M_pb := inferInstance
    let f_pb := pullbackGlobalSections η_z L₀ f
    let g_pb := pullbackGlobalSections η_z L₀ g
    have hf_pb_nv : nvOpen M_pb f_pb = ⊤ := by
      dsimp [f_pb]
      rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections]
      exact eq_top_iff.mpr fun p _ => hV_le_f ((SetLike.ext_iff.mp hη_pre_Vz p).mpr trivial)
    have hg_pb_eq : g_pb = (η_z.appLE V_z ⊤ hη_pre_Vz.ge (div f hV_le_f (resT V_z g))) • f_pb := by
      have hsm := div_smul f hV_le_f (resT V_z g)
      have hpb := congrArg (pullbackSectionHom η_z L₀ V_z ⊤ hη_pre_Vz.ge) hsm
      rw [pullbackSectionHom_smul, pullbackSectionHom_resT, pullbackSectionHom_resT] at hpb
      exact hpb.symm
    have hcross : CrossMultiplies ![w₀, w₁] ![f_pb, g_pb] := by
      have hcomp : φ_pi ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
          η_z ≫ toProjectiveSpaceAtUniverse ![f, g] hfg_gen := by
        dsimp [φ_pi]
        rw [Category.assoc, hπ_snd]
      exact crossMultiplies_comp_toIntegral ![f, g] hfg_gen φ_pi η_z hcomp
    have happ_eq : φ_pi.appLE V₁ ⊤ hηpi_pre_V₁.ge r₀₁ =
        η_z.appLE V_z ⊤ hη_pre_Vz.ge (div f hV_le_f (resT V_z g)) :=
      eq_of_crossMultiplies_spec_field hw₀_nv hf_pb_nv hw₁_eq hg_pb_eq hcross
    have hfrom_z_pre : C₀.toScheme.fromSpecStalk z ⁻¹ᵁ V_z = ⊤ :=
      fromSpecStalk_preimage_eq_top z V_z hV_z
    have hη_app : η_z.appLE V_z ⊤ hη_pre_Vz.ge =
        C₀.toScheme.presheaf.germ V_z z hV_z ≫ alg_cat ≫
          (Scheme.ΓSpecIso (.of K_z)).inv := by
      have hcomp := (Spec.map alg_cat).appLE_comp_appLE
        (C₀.toScheme.fromSpecStalk z) V_z ⊤ ⊤ hfrom_z_pre.ge le_top
      change _ = η_z.appLE V_z ⊤ hη_pre_Vz.ge at hcomp
      rw [← hcomp, fromSpecStalk_appLE z V_z hV_z hfrom_z_pre.ge,
        SimplyBranched.Padic.appLE_top_top_eq, Category.assoc]
      exact congrArg (C₀.toScheme.presheaf.germ V_z z hV_z ≫ ·)
        (Scheme.ΓSpecIso_inv_naturality alg_cat).symm
    have hphi_app : φ_pi.appLE V₁ ⊤ hηpi_pre_V₁.ge r₀₁ =
        (Scheme.ΓSpecIso (.of K_z)).inv (algebraMap S_z K_z ((π_hom.stalkMap z).hom
          ((P1.presheaf.germ V₁ (π_hom z) hy_mem).hom r₀₁))) := by
      have hcomp := η_z.appLE_comp_appLE π_hom V₁ V_z ⊤ hV_le_pi hη_pre_Vz.ge
      have h1 := congrArg (fun φ : Γ(P1, V₁) ⟶ Γ(Spec (.of K_z), ⊤) => φ r₀₁) hcomp
      dsimp only [φ_pi] at h1 ⊢
      change _ = φ_pi.appLE V₁ ⊤ hηpi_pre_V₁.ge r₀₁ at h1
      rw [← h1, hη_app]
      dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      congr 2
      have hgst := π_hom.germ_stalkMap V₁ z hy_mem
      have h2 := congrArg (fun φ : Γ(P1, V₁) ⟶ S_z => φ r₀₁) hgst
      have hr2 : (π_hom.app V₁ ≫ C₀.toScheme.presheaf.germ (π_hom ⁻¹ᵁ V₁) z hy_mem) r₀₁ =
          (C₀.toScheme.presheaf.germ V_z z hV_z).hom (π_hom.appLE V₁ V_z hV_le_pi r₀₁) := by
        dsimp [Scheme.Hom.appLE, CommRingCat.hom_comp]
        rw [← C₀.toScheme.presheaf.germ_res (homOfLE hV_le_pi) z hV_z]
        rfl
      exact (h2.trans hr2).symm
    rw [hphi_app, hη_app] at happ_eq
    exact (Scheme.ΓSpecIso (.of K_z)).commRingCatIsoToRingEquiv.symm.injective happ_eq
  have hu_y_pull :
      (π_hom.stalkMap z).hom ((P1.presheaf.germ V₁ (π_hom z) hy_mem).hom r₀₁) -
        (C₀.toScheme.presheaf.germ ⊤ z trivial).hom (C₀.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv t₀)) =
      -(C₀.toScheme.presheaf.germ V_z z hV_z).hom (div f hV_le_f (resT V_z b₀)) := by
    have hgerm_t0 := appTop_germ_eq_appLE_germ C₀.str V_z z hV_z ((Scheme.ΓSpecIso (.of k₀)).inv t₀)
    rw [hKz_stalk_eq, hgerm_t0, ← map_neg, ← map_sub]
    congr 1
    refine eq_of_smul_eq_smul f hV_le_f ?_
    rw [neg_smul, sub_smul, div_smul f hV_le_f, div_smul f hV_le_f]
    have hsc : ((C₀.str.appLE ⊤ V_z le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv t₀)) • resT V_z f =
        resT V_z (NonDegenerateCurveEmbedding.scalarOfHom C₀.str t₀ • f) := by
      rw [resT_smul V_z]
      congr 1
    have hsub_fg : g - NonDegenerateCurveEmbedding.scalarOfHom C₀.str t₀ • f = -b₀ := by
      rw [← hb0_eq_fg]
      abel
    rw [hsc, ← map_sub, hsub_fg, map_neg]
  let unit_f_bj := div f hV_le_f (resT V_z b_j0)
  let unit_bj_f := div b_j0 hV_le_bj (resT V_z f)
  have hunit : IsUnit unit_f_bj := by
    refine isUnit_iff_exists_inv.mpr ⟨unit_bj_f, ?_⟩
    refine eq_of_smul_eq_smul b_j0 hV_le_bj ?_
    rw [mul_smul, div_smul b_j0 hV_le_bj, div_smul f hV_le_f, one_smul]
  have hdiv_rel : div f hV_le_f (resT V_z b₀) =
      unit_f_bj * div b_j0 hV_le_bj (resT V_z b₀) := by
    refine eq_of_smul_eq_smul f hV_le_f ?_
    rw [div_smul f hV_le_f, mul_comm, mul_smul, div_smul f hV_le_f, div_smul b_j0 hV_le_bj]
  rw [h_mz_gen, hu_y_pull, hdiv_rel, map_mul, ← neg_mul]
  let u_s := -((C₀.toScheme.presheaf.germ V_z z hV_z).hom unit_f_bj)
  have hu_s : IsUnit u_s := (hunit.map _).neg
  change Ideal.span (Singleton.singleton (u_s * (C₀.toScheme.presheaf.germ V_z z hV_z).hom
      (div b_j0 hV_le_bj (resT V_z b₀)))) = _
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨↑hu_s.unit⁻¹, ?_⟩
    calc (C₀.toScheme.presheaf.germ V_z z hV_z).hom (div b_j0 hV_le_bj (resT V_z b₀))
        = (↑hu_s.unit⁻¹ * u_s) *
            (C₀.toScheme.presheaf.germ V_z z hV_z).hom (div b_j0 hV_le_bj (resT V_z b₀)) := by
          rw [hu_s.val_inv_mul, one_mul]
      _ = u_s * (C₀.toScheme.presheaf.germ V_z z hV_z).hom (div b_j0 hV_le_bj (resT V_z b₀)) *
            ↑hu_s.unit⁻¹ := by ring

set_option backward.isDefEq.respectTransparency false in
private theorem uniformizer_at_zero_of_pencil {k₀ : Type u} [Field k₀] [IsAlgClosed k₀] {r : ℕ}
    (C₀ : SmoothCurve k₀) (L₀ : C₀.toScheme.Modules) [IsInvertibleModule C₀.toScheme L₀]
    (f g : Γ(L₀, ⊤)) (hfg_gen : GeneratesStalks ![f, g])
    (π_hom : C₀.toScheme ⟶ projectiveSpaceOver 1 (Spec (.of k₀)))
    (hπ_over : π_hom ≫ (projectiveSpaceOver 1 (Spec (.of k₀)) ↘ Spec (.of k₀)) = C₀.str)
    (hπ_snd : π_hom ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
      toProjectiveSpaceAtUniverse ![f, g] hfg_gen)
    (Z_br : Set (projectiveSpaceOver 1 (Spec (.of k₀))))
    (hZ_unram : ∀ z : C₀.toScheme, π_hom.base z ∉ Z_br → UnramifiedAt π_hom z)
    (M₀ : (Spec (.of k₀)).Modules) [IsInvertibleModule (Spec (.of k₀)) M₀]
    (e₀ : Γ(M₀, ⊤)) (he₀_nv : nvOpen M₀ e₀ = ⊤)
    (σ_y : k₀ → Fin 2 → Γ(M₀, ⊤)) (hσ_y₀ : ∀ t, σ_y t 0 = e₀)
    (hσ_y₁ : ∀ t, σ_y t 1 = ((Scheme.ΓSpecIso (.of k₀)).inv t) • e₀)
    (hσ_y_gen : ∀ t, GeneratesStalks (σ_y t))
    (y_direct : k₀ → (Spec (.of k₀) ⟶ projectiveSpaceOver 1 (Spec (.of k₀))))
    (hy_fst : ∀ t, y_direct t ≫ (projectiveSpaceOver 1 (Spec (.of k₀)) ↘ Spec (.of k₀)) = 𝟙 _)
    (hy_snd : ∀ t, y_direct t ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
      toProjectiveSpaceAtUniverse (σ_y t) (hσ_y_gen t))
    (V₁ : (projectiveSpaceOver 1 (Spec (.of k₀))).Opens) (hV₁ : IsAffineOpen V₁)
    (hpre_V₁ : V₁ = nvOpen (tautological
      (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))).bundle
      ((tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))).coord 0))
    (r₀₁ : Γ(projectiveSpaceOver 1 (Spec (.of k₀)), V₁))
    (hr₀₁ : r₀₁ = resO hpre_V₁.le (ratio (tautological
      (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))).coord 0 1))
    (hy_mem_V₁ : ∀ t, y_direct t default ∈ V₁) (hy_pre_V₁ : ∀ t, y_direct t ⁻¹ᵁ V₁ = ⊤)
    (hy_app_r01 : ∀ t, (y_direct t).appLE V₁ ⊤ (hy_pre_V₁ t).ge r₀₁ = (Scheme.ΓSpecIso (.of k₀)).inv t)
    (hy_ne_gen : ∀ t, y_direct t default ≠ genericPoint (projectiveSpaceOver 1 (Spec (.of k₀))))
    (t₀ : k₀) (ht₀_not : y_direct t₀ default ∉ Z_br)
    (hpi_pre_V₁ : π_hom ⁻¹ᵁ V₁ = nvOpen L₀ f)
    (b : Fin (r + 1) → Γ(L₀, ⊤)) (hb_gen : GeneratesStalks b)
    (b₀ : Γ(L₀, ⊤)) (hb0_eq_fg : NonDegenerateCurveEmbedding.scalarOfHom C₀.str t₀ • f - g = b₀)
    (hb0_eq_0 : b 0 = b₀)
    (hgen_U0 : genericPoint C₀.toScheme ∈ nvOpen L₀ (b 0)) :
    ∀ z : C₀.toScheme, z ∉ nvOpen L₀ (b 0) →
      ∃ (j₀ : Fin (r + 1)) (V_z : C₀.toScheme.Opens) (hV_z : z ∈ V_z)
        (hV_le : V_z ≤ nvOpen L₀ (b j₀)),
        IsDiscreteValuationRing (C₀.toScheme.presheaf.stalk z) ∧
        IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk z) =
          Ideal.span (Singleton.singleton ((C₀.toScheme.presheaf.germ V_z z hV_z).hom
            (div (b j₀) hV_le (resT V_z (b 0))))) := by
  classical
  let P1 := projectiveSpaceOver 1 (Spec (.of k₀))
  intro z hz
  have hz_b0 : z ∉ nvOpen L₀ b₀ := by simpa [hb0_eq_0] using hz
  have hz_ne : z ≠ genericPoint C₀.toScheme := fun heq => hz (heq ▸ hgen_U0)
  have hDVR_z : IsDiscreteValuationRing (C₀.toScheme.presheaf.stalk z) :=
    (isClosed_and_isDVR_stalk_of_ne_genericPoint C₀ z hz_ne).2
  have hz_f : z ∈ nvOpen L₀ f :=
    mem_nvOpen_first_of_generatesStalks_two f g b₀ (NonDegenerateCurveEmbedding.scalarOfHom C₀.str t₀)
      (by rw [← hb0_eq_fg]; abel) hfg_gen z hz_b0
  obtain ⟨j₀, hj₀⟩ := exists_mem_nvCover_of_generatesStalks b hb_gen z
  let V_z : C₀.toScheme.Opens := nvOpen L₀ f ⊓ nvOpen L₀ (b j₀)
  have hV_z : z ∈ V_z := ⟨hz_f, hj₀⟩
  have hV_le_bj : V_z ≤ nvOpen L₀ (b j₀) := inf_le_right
  have hV_le_f : V_z ≤ nvOpen L₀ f := inf_le_left
  refine ⟨j₀, V_z, hV_z, hV_le_bj, hDVR_z, ?_⟩
  let κ := C₀.toScheme.residueField z
  let x_pt : Spec (.of κ) ⟶ C₀.toScheme := C₀.toScheme.fromSpecResidueField z
  let _ : Algebra k₀ κ := (Spec.preimage (x_pt ≫ C₀.str)).hom.toAlgebra
  have hx_str : x_pt ≫ C₀.str = Spec.map (CommRingCat.ofHom (algebraMap k₀ κ)) :=
    (Spec.map_preimage (x_pt ≫ C₀.str)).symm
  have hx_pt_mem_f : x_pt ⁻¹ᵁ nvOpen L₀ f = ⊤ :=
    IsLocalRing.closed_point_mem_iff.mp
      (Eq.mpr (congrArg (fun pt => pt ∈ nvOpen L₀ f)
        (C₀.toScheme.fromSpecResidueField_apply z _)) hz_f)
  let r_bf : Γ(C₀.toScheme, nvOpen L₀ f) := div f le_rfl (resT (nvOpen L₀ f) b₀)
  have hr_bf_max : (C₀.toScheme.presheaf.germ (nvOpen L₀ f) z hz_f).hom r_bf ∈
      IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk z) := by
    by_contra hnot_max
    have hu_r : IsUnit ((C₀.toScheme.presheaf.germ (nvOpen L₀ f) z hz_f).hom r_bf) :=
      IsLocalRing.notMem_maximalIdeal.mp hnot_max
    have hsm := div_smul f le_rfl (resT (nvOpen L₀ f) b₀)
    have hgerm := congrArg (L₀.presheaf.germ (nvOpen L₀ f) z hz_f).hom hsm
    rw [Scheme.Modules.germ_smul, L₀.presheaf.germ_res_apply, L₀.presheaf.germ_res_apply] at hgerm
    change (C₀.toScheme.presheaf.germ (nvOpen L₀ f) z hz_f).hom r_bf •
        (L₀.presheaf.Γgerm z).hom f = (L₀.presheaf.Γgerm z).hom b₀ at hgerm
    have hinv_smul := Submodule.smul_mem _ (↑hu_r.unit⁻¹ : C₀.toScheme.presheaf.stalk z) (by
      have := hz_b0
      rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff, not_not] at this
      exact this)
    rw [← hgerm] at hinv_smul
    rw [← mul_smul,
      show (↑hu_r.unit⁻¹ : C₀.toScheme.presheaf.stalk z) *
          (C₀.toScheme.presheaf.germ (nvOpen L₀ f) z hz_f).hom r_bf = 1 from
        (congrArg (fun t_s : C₀.toScheme.presheaf.stalk z =>
          (↑hu_r.unit⁻¹ : C₀.toScheme.presheaf.stalk z) * t_s)
          hu_r.unit_spec.symm).trans (Units.inv_mul _),
      one_smul] at hinv_smul
    have hfnv := hz_f
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at hfnv
    exact hfnv hinv_smul
  have hx_app_bf0 : x_pt.appLE (nvOpen L₀ f) ⊤ hx_pt_mem_f.ge r_bf = 0 := by
    have hpt_z : x_pt (IsLocalRing.closedPoint (CommRingCat.of κ)) = z :=
      C₀.toScheme.fromSpecResidueField_apply z _
    have hx_mem : x_pt (IsLocalRing.closedPoint (CommRingCat.of κ)) ∈ nvOpen L₀ f :=
      Eq.mpr (congrArg (fun pt => pt ∈ nvOpen L₀ f) hpt_z) hz_f
    have hres0 : (C₀.toScheme.residue z).hom
        ((C₀.toScheme.presheaf.germ (nvOpen L₀ f) z hz_f).hom r_bf) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hr_bf_max
    have hgst := Scheme.germ_stalkClosedPointTo x_pt (nvOpen L₀ f) hx_mem
    have h1 := congrArg (fun φ : Γ(C₀.toScheme, nvOpen L₀ f) ⟶ CommRingCat.of κ => φ r_bf) hgst
    have hlhs : (C₀.toScheme.presheaf.germ (nvOpen L₀ f)
        (x_pt (IsLocalRing.closedPoint (CommRingCat.of κ))) hx_mem ≫
        Scheme.stalkClosedPointTo x_pt) r_bf = 0 := by
      have hres_x : (C₀.toScheme.residue (x_pt (IsLocalRing.closedPoint (CommRingCat.of κ)))).hom
          ((C₀.toScheme.presheaf.germ (nvOpen L₀ f)
            (x_pt (IsLocalRing.closedPoint (CommRingCat.of κ))) hx_mem).hom r_bf) = 0 := by
        have haux : ∀ (z' : C₀.toScheme) (hz' : z' ∈ nvOpen L₀ f) (h : z' = z),
            (C₀.toScheme.residue z').hom
              ((C₀.toScheme.presheaf.germ (nvOpen L₀ f) z' hz').hom r_bf) = 0 := by
          rintro z' hz' rfl; exact hres0
        exact haux _ _ hpt_z
      rw [← C₀.toScheme.residue_descResidueField (Scheme.stalkClosedPointTo x_pt), ← Category.assoc]
      exact (congrArg (C₀.toScheme.descResidueField (Scheme.stalkClosedPointTo x_pt)).hom hres_x).trans
        (map_zero _)
    have happ_eq : (x_pt.app (nvOpen L₀ f) ≫
        ((Spec (.of κ)).presheaf.mapIso (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem x_pt
          hx_mem).symm).op ≪≫ Scheme.ΓSpecIso (.of κ)).hom) =
        x_pt.appLE (nvOpen L₀ f) ⊤ hx_pt_mem_f.ge ≫ (Scheme.ΓSpecIso (.of κ)).hom := by
      simp only [Scheme.Hom.appLE, Iso.trans_hom, Category.assoc]
      congr 2
    have h2 : (x_pt.appLE (nvOpen L₀ f) ⊤ hx_pt_mem_f.ge ≫ (Scheme.ΓSpecIso (.of κ)).hom) r_bf = 0 :=
      (congrArg (fun φ : Γ(C₀.toScheme, nvOpen L₀ f) ⟶ CommRingCat.of κ => φ r_bf)
        happ_eq.symm).trans (h1.symm.trans hlhs)
    exact (Scheme.ΓSpecIso (.of κ)).commRingCatIsoToRingEquiv.injective
      (h2.trans (map_zero _).symm)
  have hpi_z : π_hom z = y_direct t₀ default := by
    let φκ_cat := CommRingCat.ofHom (algebraMap k₀ κ)
    let φκ : Spec (.of κ) ⟶ Spec (.of k₀) := Spec.map φκ_cat
    have hpb_eq : x_pt ≫ π_hom = φκ ≫ y_direct t₀ := by
      apply pullback.hom_ext
      · change x_pt ≫ π_hom ≫ (P1 ↘ Spec (.of k₀)) = φκ ≫ y_direct t₀ ≫ (P1 ↘ Spec (.of k₀))
        rw [hπ_over, hx_str, hy_fst t₀, Category.comp_id]
      · have heq_x : (x_pt ≫ π_hom) ≫
            projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
            toProjectiveSpaceAtUniverse (pullbackTuple x_pt
              ⟨L₀, inferInstance, ![f, g], hfg_gen⟩).coord
              (pullbackTuple x_pt ⟨L₀, inferInstance, ![f, g], hfg_gen⟩).generates := by
          apply pointsOfHom_injective
          rw [Category.assoc, hπ_snd, pointsOfHom_comp,
            pointsOfHom_toProjectiveSpaceAtUniverse ![f, g] hfg_gen, pullbackPoints_mk]
          exact (pointsOfHom_toProjectiveSpaceAtUniverse
            (pullbackTuple x_pt ⟨L₀, inferInstance, ![f, g], hfg_gen⟩).coord
            (pullbackTuple x_pt ⟨L₀, inferInstance, ![f, g], hfg_gen⟩).generates).symm
        have heq_y : (φκ ≫ y_direct t₀) ≫
            projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)) =
            toProjectiveSpaceAtUniverse (pullbackTuple φκ
              ⟨M₀, inferInstance, σ_y t₀, hσ_y_gen t₀⟩).coord
              (pullbackTuple φκ ⟨M₀, inferInstance, σ_y t₀, hσ_y_gen t₀⟩).generates := by
          apply pointsOfHom_injective
          rw [Category.assoc, hy_snd t₀, pointsOfHom_comp,
            pointsOfHom_toProjectiveSpaceAtUniverse (σ_y t₀) (hσ_y_gen t₀), pullbackPoints_mk]
          exact (pointsOfHom_toProjectiveSpaceAtUniverse
            (pullbackTuple φκ ⟨M₀, inferInstance, σ_y t₀, hσ_y_gen t₀⟩).coord
            (pullbackTuple φκ ⟨M₀, inferInstance, σ_y t₀, hσ_y_gen t₀⟩).generates).symm
        rw [heq_x, heq_y]
        refine toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ ?_
        have hxf_eq : pullbackGlobalSections x_pt L₀ g =
            ((Scheme.ΓSpecIso (.of κ)).inv (algebraMap k₀ κ t₀)) •
              pullbackGlobalSections x_pt L₀ f := by
          have hbf_res : resT (nvOpen L₀ f) b₀ = r_bf • resT (nvOpen L₀ f) f :=
            (div_smul f le_rfl (resT (nvOpen L₀ f) b₀)).symm
          have hpb_b0 := congrArg (pullbackSectionHom x_pt L₀ (nvOpen L₀ f) ⊤ hx_pt_mem_f.ge) hbf_res
          rw [pullbackSectionHom_smul, pullbackSectionHom_resT, pullbackSectionHom_resT,
            hx_app_bf0, zero_smul] at hpb_b0
          have hb0_z : pullbackGlobalSections x_pt L₀ b₀ = 0 := hpb_b0
          have hb0_exp : pullbackGlobalSections x_pt L₀ b₀ =
              ((Scheme.ΓSpecIso (.of κ)).inv (algebraMap k₀ κ t₀)) •
                pullbackGlobalSections x_pt L₀ f -
              pullbackGlobalSections x_pt L₀ g := by
            rw [← hb0_eq_fg, map_sub, pullbackGlobalSections_smul]
            congr 1
            congr 1
            exact (NonDegenerateCurveEmbedding.scalarOfHom_comp x_pt C₀.str (𝟙 (Spec (.of κ)))
              (hx_str.trans (Category.id_comp _).symm) t₀).trans
              (by simp [NonDegenerateCurveEmbedding.scalarOfHom])
          rw [hb0_exp, sub_eq_zero] at hb0_z
          exact hb0_z.symm
        have hy_rel : pullbackGlobalSections φκ M₀ (σ_y t₀ 1) =
            ((Scheme.ΓSpecIso (.of κ)).inv (algebraMap k₀ κ t₀)) •
              pullbackGlobalSections φκ M₀ (σ_y t₀ 0) := by
          rw [hσ_y₁ t₀, hσ_y₀ t₀, pullbackGlobalSections_smul]
          congr 1
          have hnat := congrArg (fun h : CommRingCat.of k₀ ⟶ Γ(Spec (.of κ), ⊤) => h t₀)
            (Scheme.ΓSpecIso_inv_naturality φκ_cat)
          dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
          exact hnat.symm
        exact crossMultiplies_two_of_eq _ _ rfl hxf_eq rfl hy_rel
    have hpt := congrArg (fun φ : Spec (.of κ) ⟶ P1 => φ default) hpb_eq
    have hx_app : π_hom (x_pt default) = π_hom z :=
      congrArg π_hom.base (C₀.toScheme.fromSpecResidueField_apply z default)
    have hy_app : y_direct t₀ (φκ default) = y_direct t₀ default :=
      congrArg (y_direct t₀) (Subsingleton.elim _ _)
    exact hx_app.symm.trans (hpt.trans hy_app)
  have hz_unram : UnramifiedAt π_hom z := hZ_unram z (hpi_z ▸ ht₀_not)
  let y := π_hom z
  have hy_eq : y = y_direct t₀ (IsLocalRing.closedPoint (CommRingCat.of k₀)) :=
    hpi_z.trans (congrArg (y_direct t₀) (Subsingleton.elim _ _))
  have hy_mem_y : y ∈ V₁ := Eq.mpr (congrArg (· ∈ V₁) hpi_z) (hy_mem_V₁ t₀)
  have hDVR_y : IsDiscreteValuationRing (P1.presheaf.stalk y) :=
    (isClosed_and_isDVR_stalk_of_ne_genericPoint (projectiveLine k₀) y
      (fun h => hy_ne_gen t₀ (hpi_z.symm.trans h))).2
  let u_y : P1.presheaf.stalk y :=
    (P1.presheaf.germ V₁ y hy_mem_y).hom r₀₁ -
      (P1.presheaf.germ V₁ y hy_mem_y).hom
        (((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv t₀))
  obtain ⟨π₀, hπ₀_alg, hπ₀_uy, hker_π₀, hu_y_gen⟩ :=
    projectiveLine_stalk_maximalIdeal_eq_span t₀ M₀ e₀ he₀_nv (σ_y t₀) (hσ_y₀ t₀) (hσ_y₁ t₀)
      (hσ_y_gen t₀) (y_direct t₀) (hy_fst t₀) (hy_snd t₀)
      V₁ hV₁ hpre_V₁ r₀₁ hr₀₁ y hy_eq hy_mem_y (hy_pre_V₁ t₀) (hy_app_r01 t₀) hDVR_y
  obtain ⟨h_mz_gen, hstalk_alg_top⟩ :=
    maximalIdeal_eq_span_stalkMap_of_unramified C₀ P1 (P1 ↘ Spec (.of k₀)) π_hom hπ_over
      V₁ z hy_mem_y u_y π₀ hπ₀_alg hπ₀_uy hker_π₀ hu_y_gen
      hz_ne hDVR_z hz_unram V_z hV_z
  have h_mz_gen' : IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk z) =
      Ideal.span (Singleton.singleton
        ((π_hom.stalkMap z).hom ((P1.presheaf.germ V₁ y hy_mem_y).hom r₀₁) -
          (C₀.toScheme.presheaf.germ ⊤ z trivial).hom
            (C₀.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv t₀)))) := by
    have hu_eq : (π_hom.stalkMap z).hom u_y =
        (π_hom.stalkMap z).hom ((P1.presheaf.germ V₁ y hy_mem_y).hom r₀₁) -
          (C₀.toScheme.presheaf.germ ⊤ z trivial).hom
            (C₀.str.appTop ((Scheme.ΓSpecIso (.of k₀)).inv t₀)) :=
      (map_sub _ _ _).trans
        (congrArg ((π_hom.stalkMap z).hom ((P1.presheaf.germ V₁ y hy_mem_y).hom r₀₁) - ·)
          (hstalk_alg_top t₀))
    exact h_mz_gen.trans (congrArg (fun s : C₀.toScheme.presheaf.stalk z =>
      Ideal.span (Singleton.singleton s)) hu_eq)
  have hres_unif := uniformizer_of_unramified_pencil_at_zero C₀ L₀ f g b₀ (b j₀) hfg_gen t₀
    hb0_eq_fg V₁ hpre_V₁ r₀₁ hr₀₁ π_hom hπ_snd hpi_pre_V₁
    z hy_mem_y hDVR_z V_z hV_z hV_le_f hV_le_bj h_mz_gen'
  rwa [← hb0_eq_0] at hres_unif

set_option backward.isDefEq.respectTransparency false in
/-- Over `k₀ = AlgebraicClosure k` with `2 ≤ r`, there exists an invertible change of homogeneous
coordinates `B ∈ GL_{r+1}(k₀)` such that `b₀` has only simple zeros on `C₀`, `U₀ = nvOpen L₀ b₀`
is an affine open containing `genericPoint C₀`, `x a := b a / b₀ ∈ Γ(C₀, U₀)` are `k₀`-linearly
independent, and at every zero of `b₀`, `b₀` is a local uniformizer. -/
theorem exists_simpleZero_hyperplane_section {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (hr : 2 ≤ r) (emb : NonDegenerateCurveEmbedding k r) :
    let k₀ := AlgebraicClosure k
    let emb₀ := emb.baseChange k₀
    let C₀ := emb₀.curve
    let L₀ := emb₀.bundle
    ∃ (B : Matrix (Fin (r + 1)) (Fin (r + 1)) k₀) (_hB : IsUnit B.det)
      (b : Fin (r + 1) → Γ(L₀, ⊤)) (_hb_gen : GeneratesStalks b)
      (_hb_closed : IsClosedImmersion (toProjectiveSpaceOver b _hb_gen C₀.str)),
      (∀ a, b a = ∑ j, NonDegenerateCurveEmbedding.scalarOfHom C₀.str (B a j) • emb₀.sections j) ∧
      let U₀ := nvOpen L₀ (b 0)
      IsAffineOpen U₀ ∧ genericPoint C₀.toScheme ∈ U₀ ∧
      let A₀ := Γ(C₀.toScheme, U₀)
      let _ : Algebra k₀ A₀ :=
        ((C₀.str.appLE ⊤ U₀ le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom).toAlgebra
      let x : Fin (r + 1) → A₀ := fun a => div (b 0) le_rfl (resT U₀ (b a))
      (x 0 = 1) ∧ LinearIndependent k₀ x ∧
      (∀ z : C₀.toScheme, z ∉ U₀ →
        ∃ (j₀ : Fin (r + 1)) (V_z : C₀.toScheme.Opens) (hV_z : z ∈ V_z)
          (hV_le : V_z ≤ nvOpen L₀ (b j₀)),
          IsDiscreteValuationRing (C₀.toScheme.presheaf.stalk z) ∧
          IsLocalRing.maximalIdeal (C₀.toScheme.presheaf.stalk z) =
            Ideal.span (Singleton.singleton ((C₀.toScheme.presheaf.germ V_z z hV_z).hom
              (div (b j₀) hV_le (resT V_z (b 0)))))) := by
  classical
  let k₀ := AlgebraicClosure k
  let emb₀ := emb.baseChange k₀
  let C₀ := emb₀.curve
  let L₀ := emb₀.bundle
  let e := emb₀.sections
  have _ : CharZero k₀ := (RingHom.charZero_iff (algebraMap k k₀).injective).mp inferInstance
  have _ : Infinite k₀ := CharZero.infinite k₀
  let f : Γ(L₀, ⊤) := e 0
  have hf_gen : genericPoint C₀.toScheme ∈ nvOpen L₀ f :=
    section0_mem_nvOpen_genericPoint emb₀
  have hZf_ne : ((nvOpen L₀ f : Set C₀.toScheme)ᶜ) ≠ Set.univ := fun huniv => by
    have : genericPoint C₀.toScheme ∈ (nvOpen L₀ f : Set C₀.toScheme)ᶜ :=
      huniv ▸ Set.mem_univ _
    exact this hf_gen
  have hZf_fin : ((nvOpen L₀ f : Set C₀.toScheme)ᶜ).Finite :=
    finite_of_isClosed_ne_univ_smoothCurve C₀ (nvOpen L₀ f).isOpen.isClosed_compl hZf_ne
  let _ : Algebra k₀ Γ(C₀.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k₀)).inv ≫ C₀.str.appTop).hom.toAlgebra
  have hS_ker : ∀ x ∈ hZf_fin.toFinset, ∃ S : Submodule k₀ (Fin (r + 1) → k₀),
      S ≠ ⊤ ∧ ∀ c : Fin (r + 1) → k₀, c ∉ S →
        x ∈ nvOpen L₀ (∑ j, NonDegenerateCurveEmbedding.scalarOfHom C₀.str (c j) • e j) :=
    fun x _ => exists_properSubspace_nonvanishing emb₀ x
  let V₀ : Submodule k₀ (Fin (r + 1) → k₀) := Submodule.span k₀ {Pi.single 0 1}
  have hV₀_ne : V₀ ≠ ⊤ := by
    intro htop
    have hmem : Pi.single (⟨1, by omega⟩ : Fin (r + 1)) (1 : k₀) ∈ V₀ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have h01 := congrFun ht ⟨1, by omega⟩
    simp at h01
  let S_list : Finset (Submodule k₀ (Fin (r + 1) → k₀)) :=
    insert V₀ (hZf_fin.toFinset.attach.image fun x => (hS_ker x.1 x.2).choose)
  have hS_proper : ∀ V ∈ S_list, V ≠ ⊤ := by
    intro V hV
    rcases Finset.mem_insert.mp hV with rfl | hV'
    · exact hV₀_ne
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hV'
      exact (hS_ker x.1 x.2).choose_spec.1
  obtain ⟨c, hc⟩ := exists_avoid_finite_subspaces (r + 1) S_list hS_proper
  let g : Γ(L₀, ⊤) := ∑ j, NonDegenerateCurveEmbedding.scalarOfHom C₀.str (c j) • e j
  have hfg_gen : GeneratesStalks ![f, g] := by
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem ![f, g] fun x => ?_
    by_cases hx : x ∈ nvOpen L₀ f
    · exact ⟨0, hx⟩
    · have hx_mem : x ∈ hZf_fin.toFinset := hZf_fin.mem_toFinset.mpr hx
      have hnot_ker : c ∉ (hS_ker x hx_mem).choose :=
        hc _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨x, hx_mem⟩, Finset.mem_attach _ _, rfl⟩))
      exact ⟨1, (hS_ker x hx_mem).choose_spec.2 c hnot_ker⟩
  have hc_ne_V₀ : c ∉ V₀ := hc V₀ (Finset.mem_insert_self _ _)
  have hc_j1 : ∃ j₁ : Fin (r + 1), j₁ ≠ 0 ∧ c j₁ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hc_ne_V₀
    rw [Submodule.mem_span_singleton]
    refine ⟨c 0, ?_⟩
    ext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, hnone j hj]
  obtain ⟨j₁, hj1_ne, hcj1_ne⟩ := hc_j1
  let M_fg : Matrix (Fin 2) (Fin (r + 1)) k₀ := ![Pi.single 0 1, c]
  let ι_fg : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1) :=
    ⟨![0, j₁] ∘ Fin.cast (by omega), fun ⟨a, ha⟩ ⟨b, hb⟩ hab => by
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · rfl
      · change (0 : Fin (r + 1)) = j₁ at hab
        exact (hj1_ne hab.symm).elim
      · change j₁ = (0 : Fin (r + 1)) at hab
        exact (hj1_ne hab).elim
      · rfl⟩
  have hM_fg_unit : IsUnit (M_fg.submatrix id (ι_fg ∘ Fin.cast (by omega : 2 = (r + 1) - (r - 1)))).det := by
    let N := M_fg.submatrix id (ι_fg ∘ Fin.cast (by omega : 2 = (r + 1) - (r - 1)))
    have hN00 : N 0 0 = 1 := by simp [N, M_fg, ι_fg]
    have hN01 : N 0 1 = 0 := by simp [N, M_fg, ι_fg, hj1_ne]
    have hN10 : N 1 0 = c 0 := by simp [N, M_fg, ι_fg]
    have hN11 : N 1 1 = c j₁ := by simp [N, M_fg, ι_fg]
    change IsUnit N.det
    rw [Matrix.det_fin_two, hN00, hN01, hN10, hN11, one_mul, zero_mul, sub_zero]
    exact Ne.isUnit hcj1_ne
  have hs_fg_eq : ∀ a : Fin 2, (![f, g] : Fin 2 → Γ(L₀, ⊤)) a = ∑ j : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom C₀.str (M_fg a j) • emb₀.sections j := by
    intro a
    fin_cases a
    · dsimp [M_fg, f, e]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0; simp [hj0]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    · rfl
  let π_fg := pencilCurveCover emb₀ M_fg ι_fg hM_fg_unit ![f, g] hs_fg_eq hfg_gen
  let U_unram : Set C₀.toScheme := { z | UnramifiedAt π_fg.toHom z }
  have hU_open : IsOpen U_unram := AlgebraicGeometry.isOpen_setOf_unramifiedAt π_fg.toHom
  have hgen_unram : genericPoint C₀.toScheme ∈ U_unram :=
    unramifiedAt_genericPoint_of_charZero π_fg
  have hU_compl_ne : U_unramᶜ ≠ Set.univ := fun huniv =>
    (huniv ▸ Set.mem_univ (genericPoint C₀.toScheme)) hgen_unram
  have hU_compl_fin : U_unramᶜ.Finite :=
    finite_of_isClosed_ne_univ_smoothCurve C₀ hU_open.isClosed_compl hU_compl_ne
  let Z_br : Set (projectiveLine k₀).toScheme := π_fg.toHom.base '' U_unramᶜ
  have hZ_br_fin : Z_br.Finite := hU_compl_fin.image _
  -- Construct `y_direct : k₀ → (Spec (.of k₀) ⟶ ℙ¹_{k₀})` inside `V₁ = standardChart 1 (Spec k₀) 0`.
  let P1 := projectiveSpaceOver 1 (Spec (.of k₀))
  let t₀_proj := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀)))
  let _ : IsInvertibleModule P1 t₀_proj.bundle := t₀_proj.isInvertible
  let V₁ : P1.Opens := projectiveSpaceOver.standardChart 1 (Spec (.of k₀)) 0
  let e₁ : ULift.{u} (Fin 1) ≃ {j : Fin 2 // j ≠ 0} :=
    Equiv.ulift.trans (finSuccAboveEquiv (0 : Fin 2))
  let s₀_aff : Spec (.of k₀) ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of k₀)) :=
    pullback.lift (𝟙 (Spec (.of k₀)))
      ((AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} (Fin 1))).symm 0) (by simp)
  let s₀ : Spec (.of k₀) ⟶ P1 :=
    s₀_aff ≫ (projectiveSpaceOver.standardChartIso 1 0 e₁ (Spec (.of k₀))).hom ≫ V₁.ι
  have hs₀_over : s₀ ≫ (P1 ↘ Spec (.of k₀)) = 𝟙 (Spec (.of k₀)) := by
    dsimp [s₀, P1, V₁]
    rw [Category.assoc, Category.assoc, projectiveSpaceOver.standardChartIso_hom_ι_over]
    exact pullback.lift_fst _ _ _
  have hs₀_mem : s₀ default ∈ V₁ := by
    change (s₀_aff ≫ (projectiveSpaceOver.standardChartIso 1 0 e₁ (Spec (.of k₀))).hom ≫ V₁.ι)
      default ∈ V₁
    exact (s₀_aff ≫ (projectiveSpaceOver.standardChartIso 1 0 e₁ (Spec (.of k₀))).hom) default |>.2
  let M₀ := (Scheme.Modules.pullback s₀).obj t₀_proj.bundle
  let _ : IsInvertibleModule (Spec (.of k₀)) M₀ := inferInstance
  let e₀ : Γ(M₀, ⊤) := pullbackGlobalSections s₀ t₀_proj.bundle (t₀_proj.coord 0)
  have hpre_V₁ : V₁ = nvOpen t₀_proj.bundle (t₀_proj.coord 0) :=
    (nvOpen_pullbackCoordSection (projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of k₀))) 0).symm
  have he₀_nv : nvOpen M₀ e₀ = ⊤ := by
    dsimp [e₀]
    rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections s₀ t₀_proj.bundle (t₀_proj.coord 0),
      ← hpre_V₁]
    have hcl_mem : IsLocalRing.closedPoint k₀ ∈ s₀ ⁻¹ᵁ V₁ := by
      change s₀ (IsLocalRing.closedPoint k₀) ∈ V₁
      exact Eq.mpr (congrArg (fun x : Spec (.of k₀) => s₀ x ∈ V₁) (Subsingleton.elim _ _)) hs₀_mem
    exact IsLocalRing.closed_point_mem_iff.mp hcl_mem
  let σ_y : k₀ → Fin 2 → Γ(M₀, ⊤) := fun t => ![e₀, ((Scheme.ΓSpecIso (.of k₀)).inv t) • e₀]
  have hσ_y_gen : ∀ t : k₀, GeneratesStalks (σ_y t) := fun t => by
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun w => ?_
    refine ⟨0, ?_⟩
    change w ∈ nvOpen M₀ e₀
    rw [he₀_nv]
    trivial
  let y_direct : k₀ → (Spec (.of k₀) ⟶ P1) := fun t =>
    toProjectiveSpaceOver (σ_y t) (hσ_y_gen t) (𝟙 (Spec (.of k₀)))
  let r₀₁ : Γ(P1, V₁) := resO hpre_V₁.le (ratio t₀_proj.coord 0 1)
  have hy_mem_V₁ : ∀ t : k₀, y_direct t default ∈ V₁ := fun t => by
    have hpre : y_direct t ⁻¹ᵁ V₁ = nvOpen M₀ (σ_y t 0) :=
      Stacks.AmpleImmersionReduction.preimage_standardChart (σ_y t) (hσ_y_gen t) (y_direct t)
        (fun j => ι_toProjectiveSpaceOver (σ_y t) (hσ_y_gen t) (𝟙 _) j) 0
    change default ∈ y_direct t ⁻¹ᵁ V₁
    rw [hpre]
    change default ∈ nvOpen M₀ e₀
    rw [he₀_nv]
    trivial
  have hy_pre_V₁ : ∀ t : k₀, y_direct t ⁻¹ᵁ V₁ = ⊤ := fun t => by
    have hcl_mem : IsLocalRing.closedPoint k₀ ∈ y_direct t ⁻¹ᵁ V₁ := by
      change y_direct t (IsLocalRing.closedPoint k₀) ∈ V₁
      exact Eq.mpr (congrArg (fun x : Spec (.of k₀) => y_direct t x ∈ V₁)
        (Subsingleton.elim _ _)) (hy_mem_V₁ t)
    exact IsLocalRing.closed_point_mem_iff.mp hcl_mem
  have hy_app_r01 : ∀ t : k₀, (y_direct t).appLE V₁ ⊤ (hy_pre_V₁ t).ge r₀₁ =
      (Scheme.ΓSpecIso (.of k₀)).inv t := fun t => by
    let L_y := (Scheme.Modules.pullback (y_direct t)).obj t₀_proj.bundle
    let _ : IsInvertibleModule (Spec (.of k₀)) L_y := inferInstance
    let u₀ := pullbackGlobalSections (y_direct t) t₀_proj.bundle (t₀_proj.coord 0)
    let u₁ := pullbackGlobalSections (y_direct t) t₀_proj.bundle (t₀_proj.coord 1)
    have hu₀_nv : nvOpen L_y u₀ = ⊤ := by
      dsimp [u₀]
      rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections, ← hpre_V₁]
      exact hy_pre_V₁ t
    have hu₁_eq : u₁ = ((y_direct t).appLE V₁ ⊤ (hy_pre_V₁ t).ge r₀₁) • u₀ := by
      have hsm := congrArg (resM (L := t₀_proj.bundle) hpre_V₁.le) (ratio_smul t₀_proj.coord 0 1)
      rw [resM_smul, resM_resT, resM_resT] at hsm
      have hpb := congrArg (pullbackSectionHom (y_direct t) t₀_proj.bundle V₁ ⊤ (hy_pre_V₁ t).ge) hsm
      rw [pullbackSectionHom_smul, pullbackSectionHom_resT, pullbackSectionHom_resT] at hpb
      exact hpb.symm
    have hcross : CrossMultiplies ![u₀, u₁] (σ_y t) :=
      crossMultiplies_self_pullback (σ_y t) (hσ_y_gen t)
    exact eq_of_crossMultiplies_spec_field hu₀_nv he₀_nv hu₁_eq rfl hcross
  have _ : IsAffine V₁.toScheme :=
    IsAffine.of_isIso (projectiveSpaceOver.standardChartIso 1 0 e₁ (Spec (.of k₀))).inv
  have hV₁ : IsAffineOpen V₁ := ‹IsAffine V₁.toScheme›
  have hy_ne_gen : ∀ t : k₀, y_direct t default ≠ genericPoint P1 := by
    intro t heq
    let r_sub : Γ(P1, V₁) :=
      r₀₁ - ((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv t)
    have hr_ne : r_sub ≠ 0 := by
      intro h0
      have h1 := congrArg ((y_direct (t + 1)).appLE V₁ ⊤ (hy_pre_V₁ (t + 1)).ge) h0
      rw [map_zero, map_sub, hy_app_r01 (t + 1)] at h1
      have hcomp_app : (y_direct (t + 1)).appLE V₁ ⊤ (hy_pre_V₁ (t + 1)).ge
          (((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv t)) =
          (Scheme.ΓSpecIso (.of k₀)).inv t :=
        appLE_comp_appLE_eq_id_apply (y_direct (t + 1)) (P1 ↘ Spec (.of k₀)) V₁
          (toProjectiveSpaceOver_fst _ _ _) le_top (hy_pre_V₁ (t + 1)).ge
          ((Scheme.ΓSpecIso (.of k₀)).inv t)
      rw [hcomp_app, ← map_sub] at h1
      have ht1 := congrArg (Scheme.ΓSpecIso (.of k₀)).hom h1
      rw [(Scheme.ΓSpecIso (.of k₀)).inv_hom_id_apply, map_zero] at ht1
      simp at ht1
    have _ : IsIntegral P1 := smoothCurve_isIntegral (projectiveLine k₀)
    have _ : IsDomain Γ(P1, V₁) :=
      isDomain_sections_of_isIntegral V₁ ⟨genericPoint P1, heq ▸ hy_mem_V₁ t⟩
    let _ : Algebra Γ(P1, V₁) (P1.presheaf.stalk (genericPoint P1)) :=
      P1.presheaf.algebra_section_stalk ⟨genericPoint P1, heq ▸ hy_mem_V₁ t⟩
    have hp_bot : hV₁.primeIdealOf ⟨genericPoint P1, heq ▸ hy_mem_V₁ t⟩ = ⊥ := by
      apply PrimeSpectrum.ext
      rw [PrimeSpectrum.asIdeal_bot, eq_bot_iff]
      intro a ha
      by_contra ha0
      have hV₁_gen : IsGenericPoint (⟨genericPoint P1, heq ▸ hy_mem_V₁ t⟩ : V₁.toScheme) Set.univ := by
        rw [isGenericPoint_def]
        apply Set.eq_univ_iff_forall.mpr
        intro ⟨w, hw⟩
        have hmem : w ∈ closure {genericPoint P1} := by
          rw [genericPoint_closure P1]
          exact Set.mem_univ w
        rw [V₁.isOpenEmbedding'.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
          Set.image_singleton]
        exact hmem
      have hp_gen : IsGenericPoint (hV₁.primeIdealOf ⟨genericPoint P1, heq ▸ hy_mem_V₁ t⟩)
          Set.univ := by
        rw [isGenericPoint_def]
        let ptV₁ : V₁.toScheme := ⟨genericPoint P1, heq ▸ hy_mem_V₁ t⟩
        have hV₁_gen' : closure ({ptV₁} : Set V₁.toScheme) = Set.univ := hV₁_gen
        have hcl := hV₁.isoSpec.hom.homeomorph.image_closure ({ptV₁} : Set V₁.toScheme)
        rw [hV₁_gen', Set.image_univ, Set.image_singleton,
          hV₁.isoSpec.hom.homeomorph.surjective.range_eq] at hcl
        exact hcl.symm
      have hw0_gen : IsGenericPoint (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(P1, V₁)) Set.univ := by
        rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
        exact PrimeSpectrum.zeroLocus_bot
      rw [hp_gen.eq hw0_gen] at ha
      exact ha0 (Ideal.mem_bot.mp ha)
    have hp_as : (hV₁.primeIdealOf ⟨genericPoint P1, heq ▸ hy_mem_V₁ t⟩).asIdeal = ⊥ :=
      congrArg PrimeSpectrum.asIdeal hp_bot
    have hloc : IsLocalization.AtPrime (P1.presheaf.stalk (genericPoint P1)) (⊥ : Ideal Γ(P1, V₁)) := by
      have hsub : (hV₁.primeIdealOf ⟨genericPoint P1, heq ▸ hy_mem_V₁ t⟩).asIdeal.primeCompl =
          (⊥ : Ideal Γ(P1, V₁)).primeCompl :=
        Submonoid.ext fun x => by simp [Ideal.mem_primeCompl_iff, hp_as]
      dsimp only [IsLocalization.AtPrime]
      rw [← hsub]
      exact hV₁.isLocalization_stalk ⟨genericPoint P1, heq ▸ hy_mem_V₁ t⟩
    have _ : IsFractionRing Γ(P1, V₁) (P1.presheaf.stalk (genericPoint P1)) := by
      simpa [IsFractionRing, ← Ideal.primeCompl_bot] using hloc
    have hgerm_ne : (P1.presheaf.germ V₁ (genericPoint P1) (heq ▸ hy_mem_V₁ t)).hom r_sub ≠ 0 := by
      intro h0
      exact hr_ne (IsFractionRing.injective Γ(P1, V₁) (P1.presheaf.stalk (genericPoint P1))
        (h0.trans (map_zero _).symm))
    let _ : Field (P1.presheaf.stalk (genericPoint P1)) :=
      IsFractionRing.toField Γ(P1, V₁)
    have hu_germ : IsUnit ((P1.presheaf.germ V₁ (genericPoint P1) (heq ▸ hy_mem_V₁ t)).hom r_sub) :=
      Ne.isUnit hgerm_ne
    have hmap_unit : IsUnit ((y_direct t).stalkMap default
        (P1.presheaf.germ V₁ (y_direct t default) (hy_mem_V₁ t) r_sub)) := by
      have haux : ∀ (x₁ x₂ : P1) (h : x₁ = x₂) (hx₁ : x₁ ∈ V₁) (hx₂ : x₂ ∈ V₁),
          IsUnit ((P1.presheaf.germ V₁ x₂ hx₂).hom r_sub) →
          IsUnit ((P1.presheaf.germ V₁ x₁ hx₁).hom r_sub) := by
        rintro x₁ _ rfl _ _ hu; exact hu
      exact (haux (y_direct t default) (genericPoint P1) heq (hy_mem_V₁ t) _ hu_germ).map
        ((y_direct t).stalkMap default).hom
    have hmap_zero : (y_direct t).stalkMap default
        (P1.presheaf.germ V₁ (y_direct t default) (hy_mem_V₁ t) r_sub) = 0 := by
      have hg := (y_direct t).germ_stalkMap V₁ default (hy_mem_V₁ t)
      change ((P1.presheaf.germ V₁ (y_direct t default) (hy_mem_V₁ t) ≫
          (y_direct t).stalkMap default)) r_sub = 0
      rw [hg]
      change ((Spec (.of k₀)).presheaf.germ (y_direct t ⁻¹ᵁ V₁) default (hy_mem_V₁ t))
          (((y_direct t).app V₁) r_sub) = 0
      have happ_r : (y_direct t).app V₁ r_sub = 0 := by
        change ((y_direct t).appLE V₁ ⊤ (hy_pre_V₁ t).ge ≫
            (Spec (.of k₀)).presheaf.map (homOfLE (by simp)).op) r_sub = 0
        have happ0 : (y_direct t).appLE V₁ ⊤ (hy_pre_V₁ t).ge r_sub = 0 := by
          dsimp [r_sub]
          rw [map_sub, hy_app_r01 t]
          have hcomp_app : (y_direct t).appLE V₁ ⊤ (hy_pre_V₁ t).ge
              (((P1 ↘ Spec (.of k₀)).appLE ⊤ V₁ le_top).hom ((Scheme.ΓSpecIso (.of k₀)).inv t)) =
              (Scheme.ΓSpecIso (.of k₀)).inv t :=
            appLE_comp_appLE_eq_id_apply (y_direct t) (P1 ↘ Spec (.of k₀)) V₁
              (toProjectiveSpaceOver_fst _ _ _) le_top (hy_pre_V₁ t).ge
              ((Scheme.ΓSpecIso (.of k₀)).inv t)
          rw [hcomp_app, sub_self]
        rw [CommRingCat.comp_apply, happ0, map_zero]
      rw [happ_r, map_zero]
    rw [hmap_zero] at hmap_unit
    exact not_isUnit_zero hmap_unit
  have hy_inj : Function.Injective (fun t : k₀ => y_direct t default) :=
    curve_section_injective_of_appLE (projectiveLine k₀) V₁ hV₁ y_direct
      (fun t => toProjectiveSpaceOver_fst _ _ _) r₀₁ hy_mem_V₁ hy_pre_V₁ hy_app_r01 hy_ne_gen
  have hZ_pre_fin : ((fun t : k₀ => y_direct t default) ⁻¹' Z_br).Finite :=
    hZ_br_fin.preimage hy_inj.injOn
  obtain ⟨t₀, ht₀⟩ := (Set.infinite_univ.sdiff hZ_pre_fin).nonempty
  have ht₀_not : y_direct t₀ default ∉ Z_br := ht₀.2
  let b₀ : Γ(L₀, ⊤) := NonDegenerateCurveEmbedding.scalarOfHom C₀.str t₀ • f - g
  let d : Fin (r + 1) → k₀ := fun j => if j = 0 then t₀ - c 0 else -c j
  have hb0_eq : b₀ = ∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom C₀.str (d j) • e j := by
    have hf_sum : NonDegenerateCurveEmbedding.scalarOfHom C₀.str t₀ • f =
        ∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom C₀.str
          (if j = 0 then t₀ else 0) • e j := by
      rw [Finset.sum_eq_single 0]
      · simp [f]
      · intro j _ hj; simp [hj]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    dsimp [b₀, g]
    rw [hf_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · subst hj
      simp only [d, ↓reduceIte, sub_eq_add_neg, NonDegenerateCurveEmbedding.scalarOfHom_add,
        add_smul]
      congr 1
      rw [show (-c 0 : k₀) = -1 * c 0 from by ring,
        NonDegenerateCurveEmbedding.scalarOfHom_mul,
        show NonDegenerateCurveEmbedding.scalarOfHom C₀.str (-1 : k₀) = -1 from map_neg _ 1 |>.trans
          (congrArg Neg.neg (map_one _)), neg_one_mul, neg_smul]
    · simp only [d, hj, ↓reduceIte]
      have hsz : NonDegenerateCurveEmbedding.scalarOfHom C₀.str (0 : k₀) = 0 := by
        dsimp [NonDegenerateCurveEmbedding.scalarOfHom]; simp
      rw [hsz, zero_smul, zero_add, show (-c j : k₀) = -1 * c j from by ring,
        NonDegenerateCurveEmbedding.scalarOfHom_mul,
        show NonDegenerateCurveEmbedding.scalarOfHom C₀.str (-1 : k₀) = -1 from map_neg _ 1 |>.trans
          (congrArg Neg.neg (map_one _)), neg_one_mul, neg_smul]
  have hd_j1 : d j₁ ≠ 0 := by
    simpa [d, hj1_ne] using hcj1_ne
  let σ := Equiv.swap (0 : Fin (r + 1)) j₁
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) k₀ :=
    Matrix.of fun a j => if a = 0 then d j else if σ a = j then 1 else 0
  let B'_inv : Matrix (Fin (r + 1)) (Fin (r + 1)) k₀ :=
    Matrix.of fun a b =>
      if a = 0 then (if b = 0 then (d j₁)⁻¹ else -(d j₁)⁻¹ * d (σ b))
      else if a = b then 1 else 0
  let B_inv : Matrix (Fin (r + 1)) (Fin (r + 1)) k₀ :=
    Matrix.of fun a b => B'_inv (σ a) b
  have hBB_inv : B * B_inv = 1 := by
    ext a b
    rw [Matrix.mul_apply, ← Equiv.sum_comp σ]
    have hσσ : ∀ x, σ (σ x) = x := Equiv.swap_apply_self 0 j₁
    have hσ0 : σ 0 = j₁ := Equiv.swap_apply_left 0 j₁
    have hσj1 : σ j₁ = 0 := Equiv.swap_apply_right 0 j₁
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0
        rw [Finset.sum_eq_single 0]
        · simp only [B, B_inv, B'_inv, Matrix.of_apply, ↓reduceIte, hσ0, hσj1,
            Matrix.one_apply_eq, mul_inv_cancel₀ hd_j1]
        · intro k _ hk0
          simp only [B, B_inv, B'_inv, Matrix.of_apply, ↓reduceIte, hσσ, hk0, mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ 0)).elim
      · have hsum_split : (∑ x : Fin (r + 1), B 0 (σ x) * B_inv (σ x) b) =
            B 0 (σ 0) * B_inv (σ 0) b + B 0 (σ b) * B_inv (σ b) b := by
          have hrest : ∀ x ∈ (Finset.univ : Finset (Fin (r + 1))), x ≠ 0 → x ≠ b →
              B 0 (σ x) * B_inv (σ x) b = 0 := fun x _ hx0 hxb => by
            simp only [B_inv, B'_inv, Matrix.of_apply, ↓reduceIte, hσσ, hx0, hxb, mul_zero]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩)]
          have hzero : (∑ x ∈ (Finset.univ.erase 0).erase b, B 0 (σ x) * B_inv (σ x) b) = 0 :=
            Finset.sum_eq_zero fun x hx =>
              hrest x (Finset.mem_univ x) (Finset.ne_of_mem_erase (Finset.mem_erase.mp hx).2)
                (Finset.ne_of_mem_erase hx)
          rw [hzero, add_zero]
        rw [hsum_split]
        simp only [B, B_inv, B'_inv, Matrix.of_apply, ↓reduceIte, hb0, hσ0, hσj1, hσσ,
          Matrix.one_apply_ne (Ne.symm hb0)]
        rw [mul_one, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hd_j1, one_mul, neg_add_cancel]
    · rw [Finset.sum_eq_single a]
      · have hBa : B a (σ a) = 1 := by
          simp only [B, Matrix.of_apply, ha0, ↓reduceIte]
        have hBinv : B_inv (σ a) b = if a = b then 1 else 0 := by
          simp only [B_inv, B'_inv, Matrix.of_apply, hσσ, ha0, ↓reduceIte]
        rw [hBa, hBinv, one_mul]
        exact (Matrix.one_apply).symm
      · intro x _ hxa
        have hne : σ a ≠ σ x := fun h => hxa (σ.injective h).symm
        have hBx : B a (σ x) = 0 := by
          simp only [B, Matrix.of_apply, ha0, hne, ↓reduceIte]
        rw [hBx, zero_mul]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hB : IsUnit B.det := by
    have hdet := congrArg Matrix.det hBB_inv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  let B_Γ : Matrix (Fin (r + 1)) (Fin (r + 1)) Γ(Spec (.of k₀), ⊤) :=
    B.map (Scheme.ΓSpecIso (.of k₀)).inv.hom
  have hB_Γ : IsUnit B_Γ.det := by
    rw [show B_Γ.det = (Scheme.ΓSpecIso (.of k₀)).inv.hom B.det from
      (RingHom.map_det (Scheme.ΓSpecIso (.of k₀)).inv.hom B).symm]
    exact hB.map _
  let b : Fin (r + 1) → Γ(L₀, ⊤) := fun a =>
    ∑ j, NonDegenerateCurveEmbedding.scalarOfHom C₀.str (B a j) • e j
  have hb_eq : ∀ a, b a = ∑ j, NonDegenerateCurveEmbedding.scalarOfHom C₀.str (B a j) • e j :=
    fun _ => rfl
  have hb_gen : GeneratesStalks b := by
    have heq_b : b = fun a => ∑ j, C₀.str.appTop (B_Γ a j) • e j := rfl
    rw [heq_b]
    exact generatesStalks_matrixMul C₀.str B_Γ hB_Γ emb₀.generates
  let φ_b := toProjectiveSpaceOver b hb_gen C₀.str
  have hφ_b : φ_b = toProjectiveSpaceOver e emb₀.generates C₀.str ≫ glHom r B_Γ hB_Γ := by
    rw [toProjectiveSpaceOver_comp_glHom]
    rfl
  have _ : IsIso (glHom r B_Γ hB_Γ) := isIso_glHom r B_Γ hB_Γ
  have _ : IsClosedImmersion (toProjectiveSpaceOver e emb₀.generates C₀.str) :=
    emb₀.isClosedImmersion
  have hb_closed : IsClosedImmersion φ_b := by
    rw [hφ_b]
    infer_instance
  let U₀ : C₀.toScheme.Opens := nvOpen L₀ (b 0)
  let V_r : (projectiveSpaceOver r (Spec (.of k₀))).Opens :=
    projectiveSpaceOver.standardChart r (Spec (.of k₀)) 0
  have hpre_U0 : φ_b ⁻¹ᵁ V_r = U₀ :=
    Stacks.AmpleImmersionReduction.preimage_standardChart b hb_gen φ_b
      (fun j => ι_toProjectiveSpaceOver b hb_gen C₀.str j) 0
  let e_r : ULift.{u} (Fin r) ≃ {j : Fin (r + 1) // j ≠ 0} :=
    Equiv.ulift.trans (finSuccAboveEquiv (0 : Fin (r + 1)))
  have _ : IsAffine V_r.toScheme :=
    IsAffine.of_isIso (projectiveSpaceOver.standardChartIso r 0 e_r (Spec (.of k₀))).inv
  have hV_r : IsAffineOpen V_r := ‹IsAffine V_r.toScheme›
  have _ : IsAffineHom φ_b := inferInstanceAs (IsAffineHom φ_b)
  have hU₀ : IsAffineOpen U₀ := by
    rw [← hpre_U0]
    exact hV_r.preimage φ_b
  have hb0_eq_0 : b 0 = b₀ := by
    rw [hb0_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [B]
  have hgen_U0 : genericPoint C₀.toScheme ∈ U₀ := by
    by_contra hnot
    obtain ⟨i₀, hi₀⟩ := exists_mem_nvCover_of_generatesStalks e emb₀.generates (genericPoint C₀.toScheme)
    obtain ⟨U', hU', hgenU', hU'le⟩ := exists_isAffineOpen_mem_and_subset (U := nvCover e i₀) hi₀
    let α := div (e i₀) hU'le (resT U' (b 0))
    have _ : IsIntegral C₀.toScheme := smoothCurve_isIntegral C₀
    let _ : IsDomain Γ(C₀.toScheme, U') :=
      isDomain_sections_of_isIntegral U' ⟨genericPoint C₀.toScheme, hgenU'⟩
    let p_gen := hU'.primeIdealOf ⟨genericPoint C₀.toScheme, hgenU'⟩
    have hp_bot : p_gen = ⊥ := by
      apply PrimeSpectrum.ext
      rw [PrimeSpectrum.asIdeal_bot, eq_bot_iff]
      intro a ha
      by_contra ha0
      have hU'_gen : IsGenericPoint (⟨genericPoint C₀.toScheme, hgenU'⟩ : U'.toScheme) Set.univ := by
        rw [isGenericPoint_def]
        apply Set.eq_univ_iff_forall.mpr
        intro ⟨w, hw⟩
        have hmem : w ∈ closure {genericPoint C₀.toScheme} := by
          rw [genericPoint_closure C₀.toScheme]
          exact Set.mem_univ w
        rw [U'.isOpenEmbedding'.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
          Set.image_singleton]
        exact hmem
      have hp_gen : IsGenericPoint p_gen Set.univ := by
        rw [isGenericPoint_def]
        let ptU' : U'.toScheme := ⟨genericPoint C₀.toScheme, hgenU'⟩
        have hU'_gen' : closure ({ptU'} : Set U'.toScheme) = Set.univ := hU'_gen
        have hcl := hU'.isoSpec.hom.homeomorph.image_closure ({ptU'} : Set U'.toScheme)
        rw [hU'_gen', Set.image_univ, Set.image_singleton,
          hU'.isoSpec.hom.homeomorph.surjective.range_eq] at hcl
        exact hcl.symm
      have hw0_gen : IsGenericPoint (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(C₀.toScheme, U'))
          Set.univ := by
        rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
        exact PrimeSpectrum.zeroLocus_bot
      rw [hp_gen.eq hw0_gen] at ha
      exact ha0 (Ideal.mem_bot.mp ha)
    have hα_mem : α ∈ p_gen.asIdeal := by
      by_contra hnot_mem
      apply hnot
      rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff]
      have hsmul := div_smul (e i₀) hU'le (resT U' (b 0))
      have hgerm_smul : (L₀.presheaf.Γgerm (genericPoint C₀.toScheme)).hom (b 0) =
          (C₀.toScheme.presheaf.germ U' (genericPoint C₀.toScheme) hgenU').hom α •
            (L₀.presheaf.Γgerm (genericPoint C₀.toScheme)).hom (e i₀) := by
        have := congrArg (L₀.presheaf.germ U' (genericPoint C₀.toScheme) hgenU').hom hsmul
        rw [Scheme.Modules.germ_smul, L₀.presheaf.germ_res_apply,
          L₀.presheaf.germ_res_apply] at this
        exact this.symm
      intro hmem_max
      rw [hgerm_smul] at hmem_max
      let _ : Algebra Γ(C₀.toScheme, U') (C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme)) :=
        C₀.toScheme.presheaf.algebra_section_stalk ⟨genericPoint C₀.toScheme, hgenU'⟩
      have _ : IsLocalization.AtPrime
          (C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme)) p_gen.asIdeal :=
        hU'.isLocalization_stalk ⟨genericPoint C₀.toScheme, hgenU'⟩
      have hu_α : IsUnit ((C₀.toScheme.presheaf.germ U' (genericPoint C₀.toScheme) hgenU').hom α) :=
        IsLocalization.map_units (C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme))
          (⟨α, hnot_mem⟩ : p_gen.asIdeal.primeCompl)
      have he_i0_nv : genericPoint C₀.toScheme ∈ nvOpen L₀ (e i₀) := hi₀
      rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at he_i0_nv
      apply he_i0_nv
      have h1 := Submodule.smul_mem _ (↑hu_α.unit⁻¹ : C₀.toScheme.presheaf.stalk
        (genericPoint C₀.toScheme)) hmem_max
      rw [← mul_smul,
        show (↑hu_α.unit⁻¹ : C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme)) *
            (C₀.toScheme.presheaf.germ U' (genericPoint C₀.toScheme) hgenU').hom α = 1 from
          (congrArg (fun t_s : C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme) =>
            (↑hu_α.unit⁻¹ : C₀.toScheme.presheaf.stalk (genericPoint C₀.toScheme)) * t_s)
            hu_α.unit_spec.symm).trans (Units.inv_mul _),
        one_smul] at h1
      exact h1
    rw [hp_bot, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at hα_mem
    have hres0 : resT U' (b 0) = 0 := by
      rw [← div_smul (e i₀) hU'le (resT U' (b 0))]
      change α • _ = 0
      rw [hα_mem, zero_smul]
    have hb0_0 : b 0 = 0 := C₀.section_eq_zero_of_restrict_eq_zero emb₀.generates U'
      ⟨genericPoint C₀.toScheme, hgenU'⟩ hres0
    have hd_0 := congrFun (emb₀.linearIndependent (fun j => B 0 j)
      ((hb_eq 0).symm.trans hb0_0)) j₁
    have hB0j1 : B 0 j₁ = d j₁ := by
      simp only [B, Matrix.of_apply, ↓reduceIte]
    exact hd_j1 (hB0j1 ▸ hd_0)
  let A₀ := Γ(C₀.toScheme, U₀)
  let x : Fin (r + 1) → A₀ := fun a => div (b 0) le_rfl (resT U₀ (b a))
  have hx0 : x 0 = 1 := by
    refine eq_of_smul_eq_smul (b 0) le_rfl ?_
    rw [div_smul (b 0) le_rfl, one_smul]
  let _ : Algebra k₀ A₀ :=
    ((C₀.str.appLE ⊤ U₀ le_top).hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom).toAlgebra
  have hx_indep : LinearIndependent k₀ x := by
    rw [linearIndependent_iff']
    intro S coeff hsum
    let coeff' : Fin (r + 1) → k₀ := fun a => if a ∈ S then coeff a else 0
    have hres0 : resT U₀ (∑ a : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom C₀.str (coeff' a) •
        b a) = 0 := by
      have hsum_res : resT U₀ (∑ a : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom C₀.str
          (coeff' a) • b a) =
          ∑ a : Fin (r + 1), resT U₀ (NonDegenerateCurveEmbedding.scalarOfHom C₀.str (coeff' a) •
            b a) := by
        simp only [resT, map_sum]
      rw [hsum_res]
      have hterm : ∀ a : Fin (r + 1), resT U₀ (NonDegenerateCurveEmbedding.scalarOfHom C₀.str (coeff' a) •
          b a) = (algebraMap k₀ A₀ (coeff' a) * x a) • resT U₀ (b 0) := fun a => by
        rw [resT_smul U₀, ← div_smul (b 0) le_rfl (resT U₀ (b a)), smul_smul]
        congr 1
      rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.sum_smul]
      have hsum' : (∑ a : Fin (r + 1), algebraMap k₀ A₀ (coeff' a) * x a) = 0 := by
        have hS : (∑ a ∈ S, algebraMap k₀ A₀ (coeff a) * x a) = 0 := by
          simpa [Algebra.smul_def] using hsum
        calc (∑ a : Fin (r + 1), algebraMap k₀ A₀ (coeff' a) * x a)
            = ∑ a : Fin (r + 1),
                if a ∈ S then algebraMap k₀ A₀ (coeff a) * x a else 0 :=
                Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ S <;> simp [coeff', ha]
          _ = ∑ a ∈ Finset.univ.filter (· ∈ S), algebraMap k₀ A₀ (coeff a) * x a :=
                (Finset.sum_filter _ _).symm
          _ = ∑ a ∈ S, algebraMap k₀ A₀ (coeff a) * x a := by simp
          _ = 0 := hS
      rw [hsum', zero_smul]
    have hglob0 := C₀.section_eq_zero_of_restrict_eq_zero hb_gen U₀
      ⟨genericPoint C₀.toScheme, hgen_U0⟩ hres0
    have hexp_e : (∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom C₀.str
        ((Matrix.vecMul coeff' B) j) • e j) = 0 :=
      scalarOfHom_linearComb_matrix_eq C₀.str B coeff' e b hb_eq hglob0
    have hvec0 := emb₀.linearIndependent _ hexp_e
    have hcoeff'0 : coeff' = 0 :=
      vecMul_eq_zero_of_mul_eq_one coeff' B B_inv hBB_inv hvec0
    intro a ha
    have ha0 := congrFun hcoeff'0 a
    simp only [coeff', ha, ↓reduceIte, Pi.zero_apply] at ha0
    exact ha0
  refine ⟨B, hB, b, hb_gen, hb_closed, hb_eq, hU₀, hgen_U0, hx0, hx_indep,
    uniformizer_at_zero_of_pencil C₀ L₀ f g hfg_gen π_fg.toHom π_fg.over
      (by dsimp [π_fg, pencilCurveCover]; exact toProjectiveSpaceOver_snd _ _ _)
      Z_br (fun z hz => by_contra fun hn => hz ⟨z, hn, rfl⟩)
      M₀ e₀ he₀_nv σ_y (fun _ => rfl) (fun _ => rfl) hσ_y_gen
      y_direct (fun _ => toProjectiveSpaceOver_fst _ _ _) (fun _ => toProjectiveSpaceOver_snd _ _ _)
      V₁ hV₁ hpre_V₁ r₀₁ rfl hy_mem_V₁ hy_pre_V₁ hy_app_r01 hy_ne_gen
      t₀ ht₀_not
      (Stacks.AmpleImmersionReduction.preimage_standardChart ![f, g] hfg_gen π_fg.toHom
        (fun j => ι_toProjectiveSpaceOver ![f, g] hfg_gen C₀.str j) 0)
      b hb_gen b₀ rfl hb0_eq_0 hgen_U0⟩

end LefschetzPencilExistence

end SimplyBranched
