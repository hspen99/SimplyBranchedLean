/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.PadicTopology
public import SimplyBranched.Deformation.Definitions
public import SimplyBranched.Deformation.FormalTrunc
public import SimplyBranched.Deformation.SimplyBranchedOpen
public import SimplyBranched.FixedSource.CurveFoundations
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.Limits.Descending.ConstructibleImage
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.FiniteLocallyFree
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Relative
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FibreConnectedComponents.Constructible
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricallyConnectedFibres
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionStrata
public import StacksFrontier.AlgebraicGeometry.ObjectDescent.Basic
public import StacksFrontier.RingTheory.MvPowerSeries.RegularLocal
public import StacksFrontier.RingTheory.Smoothing.IndSmooth
public import StacksFrontier.RingTheory.Smoothing.PopescuTheorem
public import StacksFrontier.RingTheory.Smoothing.RegularRingMap

/-!
# Popescu smoothing and spreading out of formal curve cover deformations

This file proves the Popescu-smoothing and cofiltered spreading-out half of Spencer's
Theorem 2.7 / 1.1:

* `SimplyBranched.Deformation.isRegularRingMap_powerSeries`: for any field `K`, the formal power
  series map `K → K[[t]]` is regular (`Stacks.Smoothing.IsRegularRingMap`), so Popescu's theorem
  presents `K[[t]]` as a filtered colimit of smooth `K`-algebras.
* `SimplyBranched.Deformation.spread_out_formal_deformation`: any formal deformation `𝒟inf` over
  `K[[t]]` whose generic fibre over `K((t))` is simply branched spreads out to an affine smooth
  `K`-scheme `(S, strS)` with a `K`-point `s₀`, a relative smooth proper geometrically connected
  curve `qS`, a finite flat cover `covS`, an identification `eC` of the fibre at `s₀` with
  `π : C ⟶ D`, and a point `s_η : S` with `s₀ ∈ closure {s_η}` where the fibre cover is simply
  branched.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

/-! ### Part 1: Regularity of `K → K[[t]]` and smooth limit presentation -/

private noncomputable def tensorPowerSeriesRingEquiv (K k' : Type u) [Field K] [Field k']
    [Algebra K k'] [Module.Finite K k'] :
    (k' ⊗[K] PowerSeries K) ≃+* PowerSeries k' := by
  let f₁ : k' →ₐ[K] PowerSeries k' :=
    { toRingHom := PowerSeries.C
      commutes' := fun _ => (PowerSeries.algebraMap_apply (R := K) (A := k')).symm }
  let f₂ : PowerSeries K →ₐ[K] PowerSeries k' :=
    PowerSeries.mapAlgHom (Algebra.ofId K k')
  let φ : k' ⊗[K] PowerSeries K →ₐ[K] PowerSeries k' :=
    Algebra.TensorProduct.lift f₁ f₂ fun _ _ => Commute.all _ _
  let b := Module.finBasis K k'
  let ψ : PowerSeries k' → k' ⊗[K] PowerSeries K := fun s =>
    ∑ i, b i ⊗ₜ[K] PowerSeries.mk fun d => b.repr (s.coeff d) i
  have hφ_tmul : ∀ (c : k') (s : PowerSeries K),
      φ (c ⊗ₜ[K] s) = PowerSeries.C c * s.map (algebraMap K k') := by
    intro c s
    dsimp only [φ]
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have hψ_add : ∀ x y : PowerSeries k', ψ (x + y) = ψ x + ψ y := by
    intro x y
    dsimp only [ψ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.tmul_add]
    congr 1
    ext d
    simp [PowerSeries.coeff_mk, map_add, Finsupp.coe_add, Pi.add_apply]
  have hψ_φ_tmul : ∀ (c : k') (s : PowerSeries K), ψ (φ (c ⊗ₜ[K] s)) = c ⊗ₜ[K] s := by
    intro c s
    dsimp only [ψ]
    rw [hφ_tmul]
    have hcoeff : ∀ d i,
        b.repr ((PowerSeries.C c * s.map (algebraMap K k')).coeff d) i =
          s.coeff d * b.repr c i := by
      intro d i
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, mul_comm, ← Algebra.smul_def,
        map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hseries : ∀ i,
        (PowerSeries.mk fun d =>
            b.repr ((PowerSeries.C c * s.map (algebraMap K k')).coeff d) i) =
          b.repr c i • s := by
      intro i
      ext d
      rw [PowerSeries.coeff_mk, hcoeff d i, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hseries, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  have hleft : Function.LeftInverse ψ φ := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c s => exact hψ_φ_tmul c s
    | add x y hx hy => rw [map_add, hψ_add, hx, hy]
  have hright : Function.RightInverse ψ φ := by
    intro s
    ext d
    dsimp only [ψ]
    rw [map_sum]
    change (PowerSeries.coeff (R := k') d) (∑ i,
        φ (b i ⊗ₜ[K] PowerSeries.mk fun n => b.repr (s.coeff n) i)) = s.coeff d
    rw [map_sum]
    have hterm : ∀ i,
        (φ (b i ⊗ₜ[K] PowerSeries.mk fun n => b.repr (s.coeff n) i)).coeff d =
          b.repr (s.coeff d) i • b i := by
      intro i
      rw [hφ_tmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk,
        mul_comm, ← Algebra.smul_def]
    simp_rw [hterm, b.sum_repr]
  exact RingEquiv.ofBijective φ.toRingHom ⟨hleft.injective, hright.surjective⟩

/-- For any field `K`, the formal power series ring map `K → K[[t]]` is regular. -/
theorem isRegularRingMap_powerSeries (K : Type u) [Field K] :
    Stacks.Smoothing.IsRegularRingMap K (PowerSeries K) := by
  refine ⟨inferInstance, fun p _ k' _ _ _ => ?_⟩
  let _ : Algebra K k' := ((algebraMap p.ResidueField k').comp (algebraMap K p.ResidueField)).toAlgebra
  let _ : IsScalarTower K p.ResidueField k' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Module.Finite K p.ResidueField :=
    Module.Finite.equiv (Ideal.algEquivResidueFieldOfField p).toLinearEquiv
  let _ : Module.Finite K k' := Module.Finite.trans p.ResidueField k'
  let e := tensorPowerSeriesRingEquiv K k'
  have hDVR : IsDiscreteValuationRing (PowerSeries k') := inferInstance
  let _ : IsDedekindDomain (PowerSeries k') :=
    ((IsDiscreteValuationRing.TFAE (PowerSeries k')
      (PowerSeries.not_isField (A := k'))).out 1 3).mp hDVR
  exact ⟨isNoetherianRing_of_ringEquiv (PowerSeries k') e.symm,
    IsRegularRing.of_ringEquiv e.symm⟩

namespace PopescuLimit

private def specDiagram {R₀ : CommRingCat.{u}} {X : Under R₀} {J : Type u}
    [SmallCategory J] [IsFiltered J] (pres : ColimitPresentation J X) : Jᵒᵖ ⥤ Scheme.{u} :=
  (pres.diag ⋙ Under.forget R₀).op ⋙ Scheme.Spec

private instance {R₀ : CommRingCat.{u}} {X : Under R₀} {J : Type u} [SmallCategory J]
    [IsFiltered J] (pres : ColimitPresentation J X) (i : Jᵒᵖ) :
    IsAffine ((specDiagram pres).obj i) := inferInstanceAs (IsAffine (Scheme.Spec.obj _))

private def specCone {R₀ : CommRingCat.{u}} {X : Under R₀} {J : Type u} [SmallCategory J]
    [IsFiltered J] (pres : ColimitPresentation J X) : Cone (specDiagram pres) :=
  Scheme.Spec.mapCone (pres.map (Under.forget R₀)).cocone.op

private def isLimitSpecCone {R₀ : CommRingCat.{u}} {X : Under R₀} {J : Type u} [SmallCategory J]
    [IsFiltered J] (pres : ColimitPresentation J X) : IsLimit (specCone pres) :=
  isLimitOfPreserves Scheme.Spec (pres.map (Under.forget R₀)).isColimit.op

private def specStructure {R₀ : CommRingCat.{u}} {X : Under R₀} {J : Type u} [SmallCategory J]
    [IsFiltered J] (pres : ColimitPresentation J X) :
    specDiagram pres ⟶ (Functor.const Jᵒᵖ).obj (Spec R₀) where
  app i := Spec.map (pres.diag.obj i.unop).hom
  naturality _ _ f := by
    change Spec.map (pres.diag.map f.unop).right ≫ Spec.map _ = Spec.map _ ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp, Under.w (pres.diag.map f.unop)]

private theorem specCone_π_comp_specStructure {R₀ : CommRingCat.{u}} {X : Under R₀} {J : Type u}
    [SmallCategory J] [IsFiltered J] (pres : ColimitPresentation J X) (i : Jᵒᵖ) :
    (specCone pres).π.app i ≫ (specStructure pres).app i = Spec.map X.hom := by
  change (Spec.map ((pres.ι.app i.unop).right ≫ 𝟙 _)) ≫ Spec.map (pres.diag.obj i.unop).hom = Spec.map X.hom
  rw [Category.comp_id, ← Spec.map_comp]; exact congrArg Spec.map (Under.w (pres.ι.app i.unop))

private theorem exists_isEmpty_pullback_stage {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) [∀ i, IsAffine (D.obj i)]
    (j : I) {T : Scheme.{u}} [CompactSpace T] (t : T ⟶ D.obj j)
    (hT : IsEmpty (pullback (c.π.app j) t : Scheme.{u})) :
    ∃ (i : I) (g : i ⟶ j), IsEmpty (pullback (D.map g) t : Scheme.{u}) := by
  by_contra hcon
  simp only [not_exists] at hcon
  let _ := IsCofiltered.isConnected (C := I)
  have _ : InitiallySmall.{u} I := initiallySmall_of_essentiallySmall I
  have _ : LocallySmall.{u} I := inferInstance
  have _ : LocallySmall.{u} (Over j) := locallySmall_of_faithful (Over.forget j)
  let F : Over j ⥤ Scheme.{u} := Over.post D ⋙ Over.pullback t ⋙ Over.forget T
  let cF : Cone F := (Over.pullback t ⋙ Over.forget T).mapCone ((Over.conePost D j).obj c)
  have hcF : IsLimit cF :=
    isLimitOfPreserves (Over.pullback t ⋙ Over.forget T) (Over.isLimitConePost j hc)
  have _ : ∀ a : Over j, Nonempty (F.obj a) := fun a =>
    not_isEmpty_iff.mp (hcon a.left a.hom)
  have _ : ∀ {a b : Over j} (g : a ⟶ b), IsAffineHom (F.map g) := fun g =>
    MorphismProperty.overPullbackMap t ((Over.post D).map g)
      (show IsAffineHom (D.map g.left) from inferInstance)
  have _ : ∀ a : Over j, CompactSpace (F.obj a) := by
    intro a
    exact inferInstanceAs (CompactSpace (pullback (D.map a.hom) t : Scheme.{u}))
  exact hT.false (Scheme.nonempty_of_isLimit_of_initiallySmall F cF hcF).some

private lemma isPullback_of_openImmersion_factor {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback fst snd f g) (U : X.Opens)
    (hsub : Set.range fst.base ⊆ U) :
    IsPullback (IsOpenImmersion.lift U.ι fst (by simpa using hsub)) snd (U.ι ≫ f) g := by
  generalize hgU_def : IsOpenImmersion.lift U.ι fst (by simpa using hsub) = gU
  have hgU : gU ≫ U.ι = fst := by rw [← hgU_def]; exact IsOpenImmersion.lift_fac _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by rw [← Category.assoc, hgU, hsq.w])
    (fun s => hsq.lift (s.fst ≫ U.ι) s.snd (by rw [Category.assoc, s.condition])) ?_ ?_ ?_)
  · intro s; apply (cancel_mono U.ι).mp; rw [Category.assoc, hgU, hsq.lift_fst]
  · intro s; exact hsq.lift_snd _ _ _
  · intro s m hm₁ hm₂
    apply hsq.hom_ext
    · calc m ≫ fst = m ≫ (gU ≫ U.ι) := by rw [hgU]
        _ = (m ≫ gU) ≫ U.ι := (Category.assoc _ _ _).symm
        _ = s.fst ≫ U.ι := by rw [hm₁]
        _ = hsq.lift (s.fst ≫ U.ι) s.snd (by rw [Category.assoc, s.condition]) ≫ fst :=
          (hsq.lift_fst _ _ _).symm
    · rw [hm₂, hsq.lift_snd]

private theorem exists_smoothRelDim_one_stage {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) [∀ i, IsAffine (D.obj i)]
    (i₀ : I) (X₀ : Over (D.obj i₀)) [Smooth X₀.hom] [IsProper X₀.hom]
    (hlim : SmoothOfRelativeDimension 1 ((Over.pullback (c.π.app i₀)).obj X₀).hom) :
    ∃ (j : I) (e : j ⟶ i₀),
      SmoothOfRelativeDimension 1 ((Over.pullback (D.map e)).obj X₀).hom := by
  let hCM := isCohenMacaulay_fiber_of_smooth X₀.hom
  let U := relativeDimensionOpen X₀.hom hCM 1
  have hU_sm : SmoothOfRelativeDimension 1 (U.ι ≫ X₀.hom) :=
    smoothOfRelativeDimension_relativeDimensionOpen X₀.hom 1
  let Z : TopologicalSpace.Closeds X₀.left := ⟨(U : Set X₀.left)ᶜ, U.isOpen.isClosed_compl⟩
  let I_Z := Scheme.IdealSheafData.vanishingIdeal Z
  have _ : CompactSpace X₀.left := QuasiCompact.compactSpace_of_compactSpace X₀.hom
  have _ : CompactSpace I_Z.subscheme := QuasiCompact.compactSpace_of_compactSpace I_Z.subschemeι
  have hlim_empty : IsEmpty (pullback (c.π.app i₀) (I_Z.subschemeι ≫ X₀.hom) : Scheme.{u}) := by
    refine ⟨fun z => ?_⟩
    let X_lim := (Over.pullback (c.π.app i₀)).obj X₀
    let m : pullback (c.π.app i₀) (I_Z.subschemeι ≫ X₀.hom) ⟶ X_lim.left :=
      pullback.lift (pullback.snd _ _ ≫ I_Z.subschemeι) (pullback.fst _ _)
        (by rw [Category.assoc, pullback.condition])
    let x_lim : X_lim.left := m z
    have hfst : pullback.fst X₀.hom (c.π.app i₀) x_lim =
        I_Z.subschemeι (pullback.snd (c.π.app i₀) (I_Z.subschemeι ≫ X₀.hom) z) := by
      change (m ≫ pullback.fst X₀.hom (c.π.app i₀)) z = _
      rw [pullback.lift_fst]
      rfl
    have hdim := topologicalKrullDimAt_fiber_eq_of_isPullback
      (IsPullback.of_hasPullback X₀.hom (c.π.app i₀)) x_lim
    have h1 := fiberDimensionAt_eq_of_smoothOfRelativeDimension X_lim.hom 1 x_lim
    have hdim' := h1.symm.trans hdim
    rw [relativeDimensionFunction_apply X₀.hom hCM] at hdim'
    have hrel : relativeDimensionFunction X₀.hom hCM (pullback.fst X₀.hom (c.π.app i₀) x_lim) = 1 :=
      Nat.cast_inj.mp (WithBot.coe_inj.mp hdim'.symm)
    have hxU : pullback.fst X₀.hom (c.π.app i₀) x_lim ∈ U :=
      (mem_relativeDimensionOpen X₀.hom hCM 1 _).mpr hrel
    have hxZ : pullback.fst X₀.hom (c.π.app i₀) x_lim ∈ (Z : Set X₀.left) := by
      rw [hfst, ← Scheme.IdealSheafData.coe_support_vanishingIdeal (Z := Z),
        ← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self _
    exact hxZ hxU
  obtain ⟨j, e, he⟩ := exists_isEmpty_pullback_stage D c hc i₀ (I_Z.subschemeι ≫ X₀.hom) hlim_empty
  have hsub : Set.range (pullback.fst X₀.hom (D.map e)).base ⊆ U := by
    rintro _ ⟨w, rfl⟩
    by_contra hnot
    have hwZ : pullback.fst X₀.hom (D.map e) w ∈ (I_Z.support : Set X₀.left) := by
      dsimp only [I_Z]
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hnot
    rw [← Scheme.IdealSheafData.range_subschemeι] at hwZ
    obtain ⟨z₀, hz₀⟩ := hwZ
    have hdisj := Scheme.isEmpty_pullback_iff.mp he
    refine Set.disjoint_left.mp hdisj
      (Set.mem_range_self (pullback.snd X₀.hom (D.map e) w)) ?_
    refine ⟨z₀, ?_⟩
    rw [Scheme.Hom.comp_apply, hz₀, ← Scheme.Hom.comp_apply, pullback.condition,
      Scheme.Hom.comp_apply]
  exact ⟨j, e, MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @SmoothOfRelativeDimension 1)
    (isPullback_of_openImmersion_factor (IsPullback.of_hasPullback X₀.hom (D.map e)) U hsub) hU_sm⟩

private theorem exists_geometricallyConnected_stage {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) [∀ i, IsAffine (D.obj i)]
    (i₀ : I) (X₀ : Over (D.obj i₀)) (hX₀ : FinitePresentation X₀.hom)
    (hlim : GeometricallyConnected ((Over.pullback (c.π.app i₀)).obj X₀).hom) :
    ∃ (j : I) (e : j ⟶ i₀), GeometricallyConnected ((Over.pullback (D.map e)).obj X₀).hom := by
  let E_good : Set (D.obj i₀) := { y | numGeometricConnectedComponents X₀.hom y = 1 }
  have hloc : Topology.IsLocallyConstructible E_good :=
    isLocallyConstructible_numGeometricConnectedComponents X₀.hom hX₀ 1
  obtain ⟨T, _, _, t_E, htE⟩ := exists_affine_scheme_with_range hloc.isConstructible.compl
  have hlim_empty : IsEmpty (pullback (c.π.app i₀) t_E : Scheme.{u}) := by
    rw [Scheme.isEmpty_pullback_iff, Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ hs_range
    rw [htE] at hs_range
    have hpb := congrFun (numGeometricConnectedComponents_eq_of_isPullback X₀.hom
      ((Over.pullback (c.π.app i₀)).obj X₀).hom (pullback.fst X₀.hom (c.π.app i₀))
      (c.π.app i₀) (IsPullback.of_hasPullback X₀.hom (c.π.app i₀))) s
    have hgc : GeometricallyConnected
        (((Over.pullback (c.π.app i₀)).obj X₀).hom.fiberToSpecResidueField s) := inferInstance
    exact hs_range (hpb.symm.trans ((geometricallyConnected_iff_numGeometricConnectedComponents_eq_one _ s).mp hgc))
  obtain ⟨j, e, he⟩ := exists_isEmpty_pullback_stage D c hc i₀ t_E hlim_empty
  refine ⟨j, e, (GeometricallyConnected.iff_geometricallyConnected_fiber _).mpr fun s => ?_⟩
  rw [geometricallyConnected_iff_numGeometricConnectedComponents_eq_one]
  have hpb := congrFun (numGeometricConnectedComponents_eq_of_isPullback X₀.hom
    ((Over.pullback (D.map e)).obj X₀).hom (pullback.fst X₀.hom (D.map e))
    (D.map e) (IsPullback.of_hasPullback X₀.hom (D.map e))) s
  have hnot : (D.map e) s ∉ E_goodᶜ := by
    rw [← htE]; exact Set.disjoint_left.mp (Scheme.isEmpty_pullback_iff.mp he) (Set.mem_range_self s)
  exact hpb.trans (by by_contra hne; exact hnot hne)

end PopescuLimit

/-! ### Part 2: Bundled spread-out deformation and main descent theorem -/

/-- The spread-out curve cover family over an affine smooth `K`-scheme `(S, strS)` obtained from
a formal deformation over `K[[t]]`. -/
structure SpreadOutDeformation {K : Type u} [Field K] {C D : SmoothCurve K}
    (π : CurveCover K C D) where
  /-- Affine base scheme over `K`. -/
  S : Scheme.{u}
  /-- Smooth structure morphism `S ⟶ Spec K`. -/
  strS : S ⟶ Spec (.of K)
  /-- `S` is affine. -/
  affineS : IsAffine S
  /-- `strS` is smooth. -/
  smoothS : Smooth strS
  /-- Base `K`-point corresponding to `t = 0`. -/
  s₀ : SimplyBranched.Padic.KPointOver strS
  /-- Relative smooth proper geometrically connected curve family over `S`. -/
  qS : RelativeSmoothCurve S
  /-- Finite locally free cover of degree `π.deg` over `S`. -/
  covS : RelativeCurveCover S qS (D.toRelativeSmoothCurve.baseChange strS)
  /-- Identification of the fibre of `qS` at `s₀` with `C`. -/
  eC : (qS.fibre s₀.1).toScheme ≅ C.toScheme
  /-- Compatibility of `eC` with the structure morphisms to `Spec K`. -/
  eC_str : eC.hom ≫ C.str = (qS.fibre s₀.1).str
  /-- Compatibility of `eC` with the covers `covS.fibre s₀.1` and `π`. -/
  eC_cov : (covS.fibre s₀.1).toHom ≫
    (pullback.snd s₀.1 (D.toRelativeSmoothCurve.baseChange strS).str ≫
      pullback.snd strS D.str) = eC.hom ≫ π.toHom
  /-- Generic specialization point `s_η ∈ S` coming from `Spec K((t))`. -/
  s_η : S
  /-- `s₀` lies in the closure of `{s_η}` in `S`. -/
  s₀_mem_closure : s₀.1 (SimplyBranched.Padic.specFieldPoint K) ∈ closure ({s_η} : Set S)
  /-- The fibre cover at `s_η` is simply branched. -/
  s_η_sb : (covS.fibre (S.fromSpecResidueField s_η)).IsSimplyBranched

attribute [instance] SpreadOutDeformation.affineS SpreadOutDeformation.smoothS

section DescentHelpers

private def pullbackToOverBaseChange {B T : Scheme.{u}} (f : T ⟶ B) (D : RelativeSmoothCurve B) :
    Over.mk (D.baseChange f).str ≅ (Over.pullback f).obj (Over.mk D.str) :=
  Over.isoMk (pullbackSymmetry f D.str) (by
    change (pullbackSymmetry f D.str).hom ≫ pullback.snd D.str f = pullback.fst f D.str
    exact pullbackSymmetry_hom_comp_snd f D.str)

private lemma isFiniteLocallyFreeOfRank_of_iso {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (hcomm : eX.hom ≫ f₂ = f₁ ≫ eY.hom) (d : ℕ)
    (hf₁ : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f₁ d) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank f₂ d := by
  have h1 :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f₁).mp
      (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f₁ d)
  have _ : IsFinite f₁ := h1.1
  have _ : Flat f₁ := h1.2.1
  have _ : LocallyOfFinitePresentation f₁ := h1.2.2
  have hsq_inv : IsPullback eX.inv f₂ f₁ eY.inv :=
    IsPullback.of_horiz_isIso
      ⟨by rw [Iso.inv_comp_eq, ← Category.assoc, hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  have _ : IsFinite f₂ := MorphismProperty.of_isPullback hsq_inv ‹_›
  have _ : Flat f₂ := MorphismProperty.of_isPullback hsq_inv ‹_›
  have _ : LocallyOfFinitePresentation f₂ := MorphismProperty.of_isPullback hsq_inv ‹_›
  refine (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f₂ d).mpr fun y => ?_
  exact (Scheme.Hom.finrank_of_isPullback eX.inv f₂ f₁ eY.inv hsq_inv y).trans
    ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f₁ d).mp hf₁ (eY.inv y))

private lemma fp_pullback {S S' : Scheme.{u}} (h : S' ⟶ S) {X : Scheme.{u}} (f : X ⟶ S)
    (hf : FinitePresentation f) : FinitePresentation (pullback.snd f h) :=
  have _ : LocallyOfFinitePresentation f := hf.1; have _ : QuasiCompact f := hf.2.1
  have _ : QuasiSeparated f := hf.2.2; ⟨inferInstance, inferInstance, inferInstance⟩

private lemma compactSpace_of_fp {X S : Scheme.{u}} (f : X ⟶ S) [CompactSpace S]
    (hf : FinitePresentation f) : CompactSpace X :=
  have _ : QuasiCompact f := hf.2.1; QuasiCompact.compactSpace_of_compactSpace f

private lemma quasiSeparatedSpace_of_fp {X S : Scheme.{u}} (f : X ⟶ S) [QuasiSeparatedSpace S]
    (hf : FinitePresentation f) : QuasiSeparatedSpace X :=
  have _ : QuasiSeparated f := hf.2.2; quasiSeparatedSpace_of_quasiSeparated f

private lemma isFiniteLocallyFreeOfRank_pullback {S S' : Scheme.{u}} (h : S' ⟶ S)
    {X Y : Over S} (f : X ⟶ Y) (d : ℕ)
    (hf : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f.left d) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank ((Over.pullback h).map f).left d := by
  have h1 :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f.left).mp
      (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f.left d)
  have _ : IsFinite f.left := h1.1
  have _ : Flat f.left := h1.2.1
  have _ : LocallyOfFinitePresentation f.left := h1.2.2
  have hsq : IsPullback ((Over.pullback h).map f).left (pullback.fst X.hom h)
      (pullback.fst Y.hom h) f.left := by
    refine IsPullback.of_right (h₁₁ := ((Over.pullback h).map f).left)
      (h₁₂ := pullback.snd Y.hom h) (h₂₁ := f.left) (h₂₂ := Y.hom)
      (v₁₁ := pullback.fst X.hom h) (v₁₂ := pullback.fst Y.hom h) (v₁₃ := h)
      ?_ (overPullback_map_left_fst h f) (IsPullback.of_hasPullback Y.hom h).flip
    rw [show ((Over.pullback h).map f).left ≫ pullback.snd Y.hom h = pullback.snd X.hom h from
      pullback.lift_snd _ _ _, Over.w f]
    exact (IsPullback.of_hasPullback X.hom h).flip
  have _ : IsFinite ((Over.pullback h).map f).left := MorphismProperty.of_isPullback hsq.flip ‹_›
  have _ : Flat ((Over.pullback h).map f).left := MorphismProperty.of_isPullback hsq.flip ‹_›
  have _ : LocallyOfFinitePresentation ((Over.pullback h).map f).left := MorphismProperty.of_isPullback hsq.flip ‹_›
  refine (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ d).mpr fun y => ?_
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq.flip y).trans
    ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f.left d).mp hf (pullback.fst Y.hom h y))

private structure StageData {K : Type u} [Field K] {C D : SmoothCurve K}
    {π : CurveCover K C D} (𝒟inf : DeformationOver π (powerSeriesAug K))
    {I : Type u} [SmallCategory I] (S : I ⥤ Scheme.{u})
    (p_str : S ⟶ (Functor.const I).obj (Spec (.of K)))
    (c_π : ∀ j : I, Spec (.of (PowerSeries K)) ⟶ S.obj j)
    (c_w : ∀ {a b : I} (e : a ⟶ b), c_π a ≫ S.map e = c_π b) where
  j : I
  C_j : Over (S.obj j)
  D_j : Over (S.obj j)
  fpC : FinitePresentation C_j.hom
  fpD : FinitePresentation D_j.hom
  g_j : C_j ⟶ D_j
  toD : D_j.left ⟶ D.toScheme
  pbD : IsPullback toD D_j.hom D.str (p_str.app j)
  eC : Over.mk 𝒟inf.C_A.str ≅ (Over.pullback (c_π j)).obj C_j
  eD : Over.mk (constCurve D (PowerSeries K)).str ≅ (Over.pullback (c_π j)).obj D_j
  hcov : eC.hom ≫ (Over.pullback (c_π j)).map g_j =
    Over.homMk (U := Over.mk 𝒟inf.C_A.str) (V := Over.mk (constCurve D (PowerSeries K)).str)
      𝒟inf.cover.toHom 𝒟inf.cover.over ≫ eD.hom
  hproj : eD.hom.left ≫ pullback.fst D_j.hom (c_π j) ≫ toD =
    pullback.snd (baseSpecMap K (PowerSeries K)) D.str

set_option backward.isDefEq.respectTransparency false in
private def StageData.pullbackStage {K : Type u} [Field K] {C D : SmoothCurve K}
    {π : CurveCover K C D} {𝒟inf : DeformationOver π (powerSeriesAug K)}
    {I : Type u} [SmallCategory I] {S : I ⥤ Scheme.{u}}
    {p_str : S ⟶ (Functor.const I).obj (Spec (.of K))}
    {c_π : ∀ j : I, Spec (.of (PowerSeries K)) ⟶ S.obj j}
    {c_w : ∀ {a b : I} (e : a ⟶ b), c_π a ≫ S.map e = c_π b}
    (st : StageData 𝒟inf S p_str c_π c_w) {j' : I} (e : j' ⟶ st.j) :
    StageData 𝒟inf S p_str c_π c_w where
  j := j'
  C_j := (Over.pullback (S.map e)).obj st.C_j
  D_j := (Over.pullback (S.map e)).obj st.D_j
  fpC := fp_pullback (S.map e) st.C_j.hom st.fpC
  fpD := fp_pullback (S.map e) st.D_j.hom st.fpD
  g_j := (Over.pullback (S.map e)).map st.g_j
  toD := Limits.pullback.fst st.D_j.hom (S.map e) ≫ st.toD
  pbD := by
    have hcomp : S.map e ≫ p_str.app st.j = p_str.app j' :=
      (p_str.naturality e).trans (Category.comp_id _)
    rw [← hcomp]
    exact (IsPullback.of_hasPullback st.D_j.hom (S.map e)).paste_horiz st.pbD
  eC := st.eC ≪≫
    (overPullbackCompIso (S.map e) (c_π j') (c_π st.j) (c_w e) st.C_j).symm
  eD := st.eD ≪≫
    (overPullbackCompIso (S.map e) (c_π j') (c_π st.j) (c_w e) st.D_j).symm
  hcov := by
    have hnat := overPullbackCompIso_naturality (S.map e) (c_π j') (c_π st.j) (c_w e) st.g_j
    let compC := overPullbackCompIso (S.map e) (c_π j') (c_π st.j) (c_w e) st.C_j
    let compD := overPullbackCompIso (S.map e) (c_π j') (c_π st.j) (c_w e) st.D_j
    have hnat_inv : compC.inv ≫
        (Over.pullback (c_π j')).map ((Over.pullback (S.map e)).map st.g_j) =
        (Over.pullback (c_π st.j)).map st.g_j ≫ compD.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, show compC.inv ≫
        (Over.pullback (c_π j')).map ((Over.pullback (S.map e)).map st.g_j) =
        (Over.pullback (c_π st.j)).map st.g_j ≫ compD.inv from hnat_inv,
      ← Category.assoc, st.hcov, Category.assoc]
  hproj := by
    let compD := overPullbackCompIso (S.map e) (c_π j') (c_π st.j) (c_w e) st.D_j
    have hfst : compD.inv.left ≫
        Limits.pullback.fst ((Over.pullback (S.map e)).obj st.D_j).hom (c_π j') ≫
          Limits.pullback.fst st.D_j.hom (S.map e) =
        Limits.pullback.fst st.D_j.hom (c_π st.j) := by
      have h1 := overPullbackCompIso_fst (S.map e) (c_π j') (c_π st.j) (c_w e) st.D_j
      calc compD.inv.left ≫ Limits.pullback.fst ((Over.pullback (S.map e)).obj st.D_j).hom (c_π j') ≫
              Limits.pullback.fst st.D_j.hom (S.map e)
          = compD.inv.left ≫ (compD.hom.left ≫ Limits.pullback.fst st.D_j.hom (c_π st.j)) :=
            congrArg (compD.inv.left ≫ ·) h1.symm
        _ = (compD.inv.left ≫ compD.hom.left) ≫ Limits.pullback.fst st.D_j.hom (c_π st.j) :=
            (Category.assoc _ _ _).symm
        _ = Limits.pullback.fst st.D_j.hom (c_π st.j) := by
            rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]
    have hassoc : (st.eD ≪≫ compD.symm).hom.left ≫
          pullback.fst ((Over.pullback (S.map e)).obj st.D_j).hom (c_π j') ≫
          (Limits.pullback.fst st.D_j.hom (S.map e) ≫ st.toD) =
        st.eD.hom.left ≫ (compD.inv.left ≫
          Limits.pullback.fst ((Over.pullback (S.map e)).obj st.D_j).hom (c_π j') ≫
          Limits.pullback.fst st.D_j.hom (S.map e)) ≫ st.toD := by
      dsimp only [Iso.trans_hom, Iso.symm_hom, Over.comp_left]; simp only [Category.assoc]
    exact (hassoc.trans (congrArg (fun φ => st.eD.hom.left ≫ φ ≫ st.toD) hfst)).trans st.hproj

private def fibreBaseChangeHom {T B' B S X : Scheme.{u}}
    (f : T ⟶ B') (g : B' ⟶ B) (p : B ⟶ S) (q : X ⟶ S) (gp : B' ⟶ S) (hgp : g ≫ p = gp) :
    pullback (f ≫ g) (pullback.fst p q) ⟶ pullback f (pullback.fst gp q) :=
  pullback.lift (pullback.fst _ _) (pullback.lift (pullback.fst _ _ ≫ f)
    (pullback.snd _ _ ≫ pullback.snd p q) (by
      rw [Category.assoc, ← hgp, ← Category.assoc f, ← Category.assoc _ (f ≫ g), pullback.condition,
        Category.assoc, Category.assoc]
      exact congrArg (pullback.snd _ _ ≫ ·) pullback.condition)) (by rw [pullback.lift_fst])

private def fibreBaseChangeInv {T B' B S X : Scheme.{u}}
    (f : T ⟶ B') (g : B' ⟶ B) (p : B ⟶ S) (q : X ⟶ S) (gp : B' ⟶ S) (hgp : g ≫ p = gp) :
    pullback f (pullback.fst gp q) ⟶ pullback (f ≫ g) (pullback.fst p q) :=
  pullback.lift (pullback.fst _ _) (pullback.lift (pullback.fst _ _ ≫ f ≫ g)
    (pullback.snd _ _ ≫ pullback.snd gp q) (by
      rw [Category.assoc, Category.assoc, hgp, ← Category.assoc (pullback.fst f _),
        pullback.condition, Category.assoc, Category.assoc]
      exact congrArg (pullback.snd _ _ ≫ ·) pullback.condition)) (by rw [pullback.lift_fst])

private lemma fibreBaseChangeHom_fst {T B' B S X : Scheme.{u}} {f : T ⟶ B'} {g : B' ⟶ B}
    {p : B ⟶ S} {q : X ⟶ S} {gp : B' ⟶ S} {hgp : g ≫ p = gp} :
    fibreBaseChangeHom f g p q gp hgp ≫ pullback.fst f (pullback.fst gp q) =
      pullback.fst (f ≫ g) (pullback.fst p q) := pullback.lift_fst _ _ _

private lemma fibreBaseChangeHom_snd_fst {T B' B S X : Scheme.{u}} {f : T ⟶ B'} {g : B' ⟶ B}
    {p : B ⟶ S} {q : X ⟶ S} {gp : B' ⟶ S} {hgp : g ≫ p = gp} :
    fibreBaseChangeHom f g p q gp hgp ≫ pullback.snd f (pullback.fst gp q) ≫ pullback.fst gp q =
      pullback.fst (f ≫ g) (pullback.fst p q) ≫ f := by
  dsimp only [fibreBaseChangeHom]; rw [pullback.lift_snd_assoc]; exact pullback.lift_fst _ _ _

private lemma fibreBaseChangeHom_snd_snd {T B' B S X : Scheme.{u}} {f : T ⟶ B'} {g : B' ⟶ B}
    {p : B ⟶ S} {q : X ⟶ S} {gp : B' ⟶ S} {hgp : g ≫ p = gp} :
    fibreBaseChangeHom f g p q gp hgp ≫ pullback.snd f (pullback.fst gp q) ≫ pullback.snd gp q =
      pullback.snd (f ≫ g) (pullback.fst p q) ≫ pullback.snd p q := by
  dsimp only [fibreBaseChangeHom]; rw [pullback.lift_snd_assoc]; exact pullback.lift_snd _ _ _

private lemma fibreBaseChangeInv_fst {T B' B S X : Scheme.{u}} {f : T ⟶ B'} {g : B' ⟶ B}
    {p : B ⟶ S} {q : X ⟶ S} {gp : B' ⟶ S} {hgp : g ≫ p = gp} :
    fibreBaseChangeInv f g p q gp hgp ≫ pullback.fst (f ≫ g) (pullback.fst p q) =
      pullback.fst f (pullback.fst gp q) := pullback.lift_fst _ _ _

private lemma fibreBaseChangeInv_snd_fst {T B' B S X : Scheme.{u}} {f : T ⟶ B'} {g : B' ⟶ B}
    {p : B ⟶ S} {q : X ⟶ S} {gp : B' ⟶ S} {hgp : g ≫ p = gp} :
    fibreBaseChangeInv f g p q gp hgp ≫ pullback.snd (f ≫ g) (pullback.fst p q) ≫ pullback.fst p q =
      pullback.fst f (pullback.fst gp q) ≫ f ≫ g := by
  dsimp only [fibreBaseChangeInv]; rw [pullback.lift_snd_assoc]; exact pullback.lift_fst _ _ _

private lemma fibreBaseChangeInv_snd_snd {T B' B S X : Scheme.{u}} {f : T ⟶ B'} {g : B' ⟶ B}
    {p : B ⟶ S} {q : X ⟶ S} {gp : B' ⟶ S} {hgp : g ≫ p = gp} :
    fibreBaseChangeInv f g p q gp hgp ≫ pullback.snd (f ≫ g) (pullback.fst p q) ≫ pullback.snd p q =
      pullback.snd f (pullback.fst gp q) ≫ pullback.snd gp q := by
  dsimp only [fibreBaseChangeInv]; rw [pullback.lift_snd_assoc]; exact pullback.lift_snd _ _ _

private def fibreBaseChangeIso {T B' B S X : Scheme.{u}} (f : T ⟶ B') (g : B' ⟶ B) (p : B ⟶ S)
    (q : X ⟶ S) (gp : B' ⟶ S) (hgp : g ≫ p = gp) :
    pullback (f ≫ g) (pullback.fst p q) ≅ pullback f (pullback.fst gp q) where
  hom := fibreBaseChangeHom f g p q gp hgp
  inv := fibreBaseChangeInv f g p q gp hgp
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, fibreBaseChangeInv_fst, fibreBaseChangeHom_fst, Category.id_comp]
    · apply pullback.hom_ext <;> rw [Category.assoc, Category.assoc]
      · rw [fibreBaseChangeInv_snd_fst, ← Category.assoc, fibreBaseChangeHom_fst, Category.id_comp]
        exact pullback.condition
      · rw [fibreBaseChangeInv_snd_snd, Category.id_comp]; exact fibreBaseChangeHom_snd_snd
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, fibreBaseChangeHom_fst, fibreBaseChangeInv_fst, Category.id_comp]
    · apply pullback.hom_ext <;> rw [Category.assoc, Category.assoc]
      · rw [fibreBaseChangeHom_snd_fst, ← Category.assoc, fibreBaseChangeInv_fst, Category.id_comp]
        exact pullback.condition
      · rw [fibreBaseChangeHom_snd_snd, Category.id_comp]; exact fibreBaseChangeInv_snd_snd

set_option backward.isDefEq.respectTransparency false in
private theorem fibreComparisonOverLimit {K : Type u} [Field K] {C D : SmoothCurve K}
    {π : CurveCover K C D} (𝒟inf : DeformationOver π (powerSeriesAug K))
    {S₀ : Scheme.{u}} {strS : S₀ ⟶ Spec (.of K)} (qS : RelativeSmoothCurve S₀)
    (covS : RelativeCurveCover S₀ qS (D.toRelativeSmoothCurve.baseChange strS))
    (π_lim : Spec (.of (PowerSeries K)) ⟶ S₀) (hlim : π_lim ≫ strS = baseSpecMap K (PowerSeries K))
    (eC_S : Over.mk 𝒟inf.C_A.str ≅ (Over.pullback π_lim).obj (Over.mk qS.str))
    (eD_S : Over.mk (constCurve D (PowerSeries K)).str ≅
      (Over.pullback π_lim).obj (Over.mk (D.toRelativeSmoothCurve.baseChange strS).str))
    (hcov_S : eC_S.hom ≫ (Over.pullback π_lim).map (Over.homMk (U := Over.mk qS.str)
        (V := Over.mk (D.toRelativeSmoothCurve.baseChange strS).str) covS.toHom covS.over) =
      Over.homMk (U := Over.mk 𝒟inf.C_A.str) (V := Over.mk (constCurve D (PowerSeries K)).str)
        𝒟inf.cover.toHom 𝒟inf.cover.over ≫ eD_S.hom)
    (hproj_S : eD_S.hom.left ≫ pullback.fst (D.toRelativeSmoothCurve.baseChange strS).str π_lim ≫
        pullback.snd strS D.str = pullback.snd (baseSpecMap K (PowerSeries K)) D.str)
    {F : Type u} [Field F] (f : Spec (.of F) ⟶ Spec (.of (PowerSeries K))) :
    ∃ (eC_F : (qS.fibre (f ≫ π_lim)).toScheme ≅ (𝒟inf.C_A.fibre f).toScheme)
      (eD_F : ((D.toRelativeSmoothCurve.baseChange strS).fibre (f ≫ π_lim)).toScheme ≅
        ((constCurve D (PowerSeries K)).fibre f).toScheme),
      eC_F.hom ≫ (𝒟inf.C_A.fibre f).str = (qS.fibre (f ≫ π_lim)).str ∧
      (covS.fibre (f ≫ π_lim)).toHom ≫ eD_F.hom = eC_F.hom ≫ (𝒟inf.cover.fibre f).toHom ∧
      eD_F.hom ≫ pullback.snd f (constCurve D (PowerSeries K)).str ≫
          pullback.snd (baseSpecMap K (PowerSeries K)) D.str =
        pullback.snd (f ≫ π_lim) (D.toRelativeSmoothCurve.baseChange strS).str ≫
          pullback.snd strS D.str := by
  let D_S := D.toRelativeSmoothCurve.baseChange strS
  let D_K := constCurve D (PowerSeries K)
  have heC_hom_w : eC_S.hom.left ≫ pullback.snd qS.str π_lim = 𝒟inf.C_A.str := Over.w eC_S.hom
  have heC_inv_w : eC_S.inv.left ≫ 𝒟inf.C_A.str = pullback.snd qS.str π_lim := Over.w eC_S.inv
  let mC : (qS.fibre (f ≫ π_lim)).toScheme ⟶ pullback qS.str π_lim :=
    pullback.lift (pullback.snd (f ≫ π_lim) qS.str) (pullback.fst (f ≫ π_lim) qS.str ≫ f)
      (by rw [Category.assoc, pullback.condition])
  have hmC_fst : mC ≫ pullback.fst qS.str π_lim = pullback.snd (f ≫ π_lim) qS.str := pullback.lift_fst _ _ _
  have hmC_snd : mC ≫ pullback.snd qS.str π_lim = pullback.fst (f ≫ π_lim) qS.str ≫ f := pullback.lift_snd _ _ _
  let eC_F : (qS.fibre (f ≫ π_lim)).toScheme ≅ (𝒟inf.C_A.fibre f).toScheme :=
    { hom := pullback.lift (pullback.fst (f ≫ π_lim) qS.str) (mC ≫ eC_S.inv.left)
        (by rw [Category.assoc, heC_inv_w, hmC_snd])
      inv := pullback.lift (pullback.fst f 𝒟inf.C_A.str)
        (pullback.snd f 𝒟inf.C_A.str ≫ eC_S.hom.left ≫ pullback.fst qS.str π_lim)
        (by rw [← Category.assoc (pullback.fst f 𝒟inf.C_A.str), pullback.condition, Category.assoc,
          Category.assoc, Category.assoc, pullback.condition, ← Category.assoc eC_S.hom.left, heC_hom_w])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp]
          rw [← Category.assoc eC_S.inv.left, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp, hmC_fst]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          have hlift : pullback.lift (pullback.fst f 𝒟inf.C_A.str)
              (pullback.snd f 𝒟inf.C_A.str ≫ eC_S.hom.left ≫ pullback.fst qS.str π_lim)
              (by rw [← Category.assoc (pullback.fst f 𝒟inf.C_A.str), pullback.condition, Category.assoc,
                Category.assoc, Category.assoc, pullback.condition, ← Category.assoc eC_S.hom.left, heC_hom_w]) ≫ mC =
              pullback.snd f 𝒟inf.C_A.str ≫ eC_S.hom.left := by
            apply pullback.hom_ext
            · rw [Category.assoc, hmC_fst, pullback.lift_snd, Category.assoc]
            · rw [Category.assoc, hmC_snd, ← Category.assoc _ (pullback.fst (f ≫ π_lim) qS.str),
                pullback.lift_fst, pullback.condition, Category.assoc, heC_hom_w]
          rw [← Category.assoc, hlift, Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left]
          exact Category.comp_id _ }
  let eD_F : (D_S.fibre (f ≫ π_lim)).toScheme ≅ (D_K.fibre f).toScheme :=
    fibreBaseChangeIso f π_lim strS D.str (baseSpecMap K (PowerSeries K)) hlim
  have hfst_eD : eD_F.hom ≫ pullback.fst f D_K.str = pullback.fst (f ≫ π_lim) D_S.str :=
    fibreBaseChangeHom_fst (hgp := hlim)
  have hmid_eD : eD_F.hom ≫ pullback.snd f D_K.str ≫ pullback.fst (baseSpecMap K (PowerSeries K)) D.str =
    pullback.fst (f ≫ π_lim) D_S.str ≫ f := fibreBaseChangeHom_snd_fst (hgp := hlim)
  have hproj_eD : eD_F.hom ≫ pullback.snd f D_K.str ≫ pullback.snd (baseSpecMap K (PowerSeries K)) D.str =
    pullback.snd (f ≫ π_lim) D_S.str ≫ pullback.snd strS D.str := fibreBaseChangeHom_snd_snd (hgp := hlim)
  refine ⟨eC_F, eD_F, pullback.lift_fst _ _ _, ?_, hproj_eD⟩
  · apply pullback.hom_ext
    · have hL : ((covS.fibre (f ≫ π_lim)).toHom ≫ eD_F.hom) ≫ pullback.fst f D_K.str =
          pullback.fst (f ≫ π_lim) qS.str := by rw [Category.assoc, hfst_eD]; exact (covS.fibre (f ≫ π_lim)).over
      have hR : (eC_F.hom ≫ (𝒟inf.cover.fibre f).toHom) ≫ pullback.fst f D_K.str =
          pullback.fst (f ≫ π_lim) qS.str := by
        rw [Category.assoc]; exact (congrArg (eC_F.hom ≫ ·) (𝒟inf.cover.fibre f).over).trans (pullback.lift_fst _ _ _)
      exact hL.trans hR.symm
    · apply pullback.hom_ext
      · have h1 : (((covS.fibre (f ≫ π_lim)).toHom ≫ eD_F.hom) ≫ pullback.snd f D_K.str) ≫
            pullback.fst (baseSpecMap K (PowerSeries K)) D.str = pullback.fst (f ≫ π_lim) qS.str ≫ f := by
          rw [Category.assoc, Category.assoc, hmid_eD, ← Category.assoc]; exact congrArg (· ≫ f) (covS.fibre (f ≫ π_lim)).over
        have h2 : ((eC_F.hom ≫ (𝒟inf.cover.fibre f).toHom) ≫ pullback.snd f D_K.str) ≫ D_K.str =
            pullback.fst (f ≫ π_lim) qS.str ≫ f := by
          rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc (𝒟inf.cover.fibre f).toHom]
          exact (congrArg (fun φ => eC_F.hom ≫ φ ≫ f) (𝒟inf.cover.fibre f).over).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (pullback.lift_fst _ _ _)))
        exact h1.trans h2.symm
      · let covM : Over.mk qS.str ⟶ Over.mk D_S.str :=
          Over.homMk (U := Over.mk qS.str) (V := Over.mk D_S.str) covS.toHom covS.over
        have hc_eq : ((Over.pullback π_lim).map covM).left =
            eC_S.inv.left ≫ 𝒟inf.cover.toHom ≫ eD_S.hom.left := by
          have h1 := congrArg (eC_S.inv.left ≫ ·) (congrArg Over.Hom.left hcov_S)
          change eC_S.inv.left ≫ eC_S.hom.left ≫ ((Over.pullback π_lim).map covM).left =
            eC_S.inv.left ≫ 𝒟inf.cover.toHom ≫ eD_S.hom.left at h1
          rw [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp] at h1
          exact h1
        have hfst_step : pullback.fst qS.str π_lim ≫ covS.toHom =
            eC_S.inv.left ≫ 𝒟inf.cover.toHom ≫ eD_S.hom.left ≫ pullback.fst D_S.str π_lim := by
          rw [← Category.assoc 𝒟inf.cover.toHom, ← Category.assoc eC_S.inv.left, ← hc_eq]
          exact (overPullback_map_left_fst π_lim covM).symm
        have hproj_full : pullback.snd (f ≫ π_lim) qS.str ≫ covS.toHom ≫ pullback.snd strS D.str =
            mC ≫ eC_S.inv.left ≫ 𝒟inf.cover.toHom ≫ pullback.snd (baseSpecMap K (PowerSeries K)) D.str := by
          rw [← hmC_fst, Category.assoc, ← Category.assoc (pullback.fst qS.str π_lim), hfst_step,
            Category.assoc, Category.assoc, Category.assoc, hproj_S]
        have hsnd_lhs : (covS.fibre (f ≫ π_lim)).toHom ≫ eD_F.hom ≫ pullback.snd f D_K.str ≫
            pullback.snd (baseSpecMap K (PowerSeries K)) D.str =
            pullback.snd (f ≫ π_lim) qS.str ≫ covS.toHom ≫ pullback.snd strS D.str := by
          have hcov_snd : (covS.fibre (f ≫ π_lim)).toHom ≫ pullback.snd (f ≫ π_lim) D_S.str =
              pullback.snd (f ≫ π_lim) qS.str ≫ covS.toHom :=
            (RelativeCurveCover.isPullback_baseChangeRelCover (f ≫ π_lim) covS).w.symm
          rw [hproj_eD, ← Category.assoc, hcov_snd, Category.assoc]
        have hsnd_rhs : eC_F.hom ≫ (𝒟inf.cover.fibre f).toHom ≫ pullback.snd f D_K.str ≫
            pullback.snd (baseSpecMap K (PowerSeries K)) D.str =
            mC ≫ eC_S.inv.left ≫ 𝒟inf.cover.toHom ≫ pullback.snd (baseSpecMap K (PowerSeries K)) D.str := by
          have heC_snd : eC_F.hom ≫ pullback.snd f 𝒟inf.C_A.str = mC ≫ eC_S.inv.left := pullback.lift_snd _ _ _
          have hcov_snd : (𝒟inf.cover.fibre f).toHom ≫ pullback.snd f D_K.str =
              pullback.snd f 𝒟inf.C_A.str ≫ 𝒟inf.cover.toHom :=
            (RelativeCurveCover.isPullback_baseChangeRelCover f 𝒟inf.cover).w.symm
          rw [← Category.assoc ((𝒟inf.cover.fibre f).toHom), hcov_snd, Category.assoc,
            ← Category.assoc eC_F.hom, heC_snd, Category.assoc]
        have hgoalL : (((covS.fibre (f ≫ π_lim)).toHom ≫ eD_F.hom) ≫ pullback.snd f D_K.str) ≫
            pullback.snd (baseSpecMap K (PowerSeries K)) D.str = (covS.fibre (f ≫ π_lim)).toHom ≫
            eD_F.hom ≫ pullback.snd f D_K.str ≫ pullback.snd (baseSpecMap K (PowerSeries K)) D.str :=
          by rw [Category.assoc, Category.assoc]
        have hgoalR : ((eC_F.hom ≫ (𝒟inf.cover.fibre f).toHom) ≫ pullback.snd f D_K.str) ≫
            pullback.snd (baseSpecMap K (PowerSeries K)) D.str = eC_F.hom ≫ (𝒟inf.cover.fibre f).toHom ≫
            pullback.snd f D_K.str ≫ pullback.snd (baseSpecMap K (PowerSeries K)) D.str :=
          by rw [Category.assoc, Category.assoc]
        exact hgoalL.trans (hsnd_lhs.trans (hproj_full.trans (hsnd_rhs.symm.trans hgoalR.symm)))

end DescentHelpers

set_option backward.isDefEq.respectTransparency false in
/-- **Spreading out a formal deformation over `K[[t]]`.** Any formal deformation `𝒟inf` over
`K[[t]]` whose generic fibre over `K((t))` is simply branched spreads out to an affine smooth
`K`-scheme `(S, strS)` carrying a `K`-point `s₀`, a relative smooth curve `qS`, a cover `covS`
matching `π` at `s₀`, and a simply branched specialization point `s_η` with `s₀ ∈ closure {s_η}`. -/
theorem spread_out_formal_deformation {K : Type u} [Field K] [CharZero K]
    {C D : SmoothCurve K} (π : CurveCover K C D) (𝒟inf : DeformationOver π (powerSeriesAug K))
    (hη_sb : (𝒟inf.cover.fibre
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K))))).IsSimplyBranched) :
    Nonempty (SpreadOutDeformation π) := by
  obtain ⟨J, hJ, hfilt, pres, hsmooth⟩ :=
    Stacks.Smoothing.indSmooth_of_isRegularRingMap K (PowerSeries K) (isRegularRingMap_powerSeries K)
  let I := Jᵒᵖ; let S_diag : I ⥤ Scheme.{u} := PopescuLimit.specDiagram pres
  let p_str : S_diag ⟶ (Functor.const I).obj (Spec (.of K)) := PopescuLimit.specStructure pres
  let c : Cone S_diag := PopescuLimit.specCone pres; let hc : IsLimit c := PopescuLimit.isLimitSpecCone pres
  have _ : ∀ i : I, IsAffine (S_diag.obj i) := fun _ => inferInstance
  have hSsmooth : ∀ i : I, Smooth (p_str.app i) := fun i =>
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (hsmooth i.unop)
  have hcompat : ∀ i : I, c.π.app i ≫ p_str.app i = baseSpecMap K (PowerSeries K) :=
    PopescuLimit.specCone_π_comp_specStructure pres
  have _ : ∀ {a b : I} (g : a ⟶ b), IsAffineHom (S_diag.map g) := fun _ => inferInstance
  have _ : ∀ a : I, CompactSpace (S_diag.obj a) := fun _ => inferInstance
  have _ : ∀ a : I, QuasiSeparatedSpace (S_diag.obj a) := fun _ => inferInstance
  have hCinf_fp : FinitePresentation 𝒟inf.C_A.str := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨i₁, C₁, hC₁_fp, ⟨eC₁⟩⟩ := LimitFPObjectDescent.exists_model_of_finitePresentation
    S_diag c hc (Over.mk 𝒟inf.C_A.str) hCinf_fp
  let D₁ : Over (S_diag.obj i₁) := (Over.pullback (p_str.app i₁)).obj (Over.mk D.str)
  have hD₁_fp : FinitePresentation D₁.hom := fp_pullback (p_str.app i₁) D.str ⟨inferInstance, inferInstance, inferInstance⟩
  let eD₁_raw := overPullbackCompIso (p_str.app i₁) (c.π.app i₁) (baseSpecMap K (PowerSeries K)) (hcompat i₁) (Over.mk D.str)
  let eD₁ : Over.mk (constCurve D (PowerSeries K)).str ≅ (Over.pullback (c.π.app i₁)).obj D₁ :=
    (pullbackToOverBaseChange (baseSpecMap K (PowerSeries K)) D.toRelativeSmoothCurve) ≪≫ eD₁_raw.symm
  have _ : CompactSpace C₁.left := compactSpace_of_fp C₁.hom hC₁_fp
  have _ : QuasiSeparatedSpace C₁.left := quasiSeparatedSpace_of_fp C₁.hom hC₁_fp
  have _ : CompactSpace D₁.left := compactSpace_of_fp D₁.hom hD₁_fp
  have _ : QuasiSeparatedSpace D₁.left := quasiSeparatedSpace_of_fp D₁.hom hD₁_fp
  let cov_lim : (Over.pullback (c.π.app i₁)).obj C₁ ⟶ (Over.pullback (c.π.app i₁)).obj D₁ :=
    eC₁.inv ≫ Over.homMk (U := Over.mk 𝒟inf.C_A.str)
      (V := Over.mk (constCurve D (PowerSeries K)).str) 𝒟inf.cover.toHom 𝒟inf.cover.over ≫ eD₁.hom
  obtain ⟨j₁, e₁, g₁, α₁, β₁, hα₁, hβ₁, hcov₁⟩ :=
    exists_morphism_after_baseChange S_diag c hc i₁ C₁ D₁ hC₁_fp hD₁_fp cov_lim
  let st₁ : StageData 𝒟inf S_diag p_str c.π.app (fun e => c.w e) :=
    { j := j₁
      C_j := (Over.pullback (S_diag.map e₁)).obj C₁
      D_j := (Over.pullback (S_diag.map e₁)).obj D₁
      fpC := fp_pullback (S_diag.map e₁) C₁.hom hC₁_fp
      fpD := fp_pullback (S_diag.map e₁) D₁.hom hD₁_fp
      g_j := g₁
      toD := pullback.fst D₁.hom (S_diag.map e₁) ≫ pullback.fst D.str (p_str.app i₁)
      pbD := by
        have hcomp : S_diag.map e₁ ≫ p_str.app i₁ = p_str.app j₁ :=
          (p_str.naturality e₁).trans (Category.comp_id _)
        rw [← hcomp]
        exact (IsPullback.of_hasPullback D₁.hom (S_diag.map e₁)).paste_horiz
          (IsPullback.of_hasPullback D.str (p_str.app i₁))
      eC := eC₁ ≪≫ α₁.symm
      eD := eD₁ ≪≫ β₁.symm
      hcov := by
        have hmap : (Over.pullback (c.π.app j₁)).map g₁ =
            α₁.hom ≫ cov_lim ≫ β₁.inv := by
          rw [← Category.assoc, Iso.eq_comp_inv]
          exact hcov₁.symm
        dsimp only [Iso.trans_hom, Iso.symm_hom]
        rw [Category.assoc, hmap, ← Category.assoc α₁.inv, Iso.inv_hom_id, Category.id_comp]
        dsimp only [cov_lim]
        rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
      hproj := by
        have hβ₁_inv : β₁.inv.left ≫ pullback.fst ((Over.pullback (S_diag.map e₁)).obj D₁).hom
            (c.π.app j₁) ≫ pullback.fst D₁.hom (S_diag.map e₁) = pullback.fst D₁.hom (c.π.app i₁) := by
          rw [← hβ₁, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]
        have heD₁_raw : eD₁_raw.inv.left ≫ pullback.fst D₁.hom (c.π.app i₁) ≫
            pullback.fst D.str (p_str.app i₁) = pullback.fst D.str (baseSpecMap K (PowerSeries K)) := by
          have h1 := overPullbackCompIso_fst (p_str.app i₁) (c.π.app i₁)
            (baseSpecMap K (PowerSeries K)) (hcompat i₁) (Over.mk D.str)
          exact (congrArg (eD₁_raw.inv.left ≫ ·) h1.symm).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ pullback.fst D.str (baseSpecMap K (PowerSeries K)))
              (show eD₁_raw.inv.left ≫ eD₁_raw.hom.left = 𝟙 _ by
                rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left])).trans (Category.id_comp _)))
        have hassoc : (eD₁ ≪≫ β₁.symm).hom.left ≫
              pullback.fst ((Over.pullback (S_diag.map e₁)).obj D₁).hom (c.π.app j₁) ≫
              pullback.fst D₁.hom (S_diag.map e₁) ≫ pullback.fst D.str (p_str.app i₁) =
            (pullbackToOverBaseChange (baseSpecMap K (PowerSeries K)) D.toRelativeSmoothCurve).hom.left ≫
              eD₁_raw.inv.left ≫ (β₁.inv.left ≫ pullback.fst ((Over.pullback (S_diag.map e₁)).obj D₁).hom
                (c.π.app j₁) ≫ pullback.fst D₁.hom (S_diag.map e₁)) ≫ pullback.fst D.str (p_str.app i₁) := by
          dsimp only [Iso.trans_hom, Iso.symm_hom, Over.comp_left, eD₁]; simp only [Category.assoc]
        exact hassoc.trans ((congrArg (fun φ =>
          (pullbackToOverBaseChange (baseSpecMap K (PowerSeries K)) D.toRelativeSmoothCurve).hom.left ≫
            eD₁_raw.inv.left ≫ φ ≫ pullback.fst D.str (p_str.app i₁)) hβ₁_inv).trans
          ((congrArg ((pullbackToOverBaseChange (baseSpecMap K (PowerSeries K))
            D.toRelativeSmoothCurve).hom.left ≫ ·) heD₁_raw).trans (pullbackSymmetry_hom_comp_fst _ _))) }
  -- Step 4: descend `Smooth` of `C` to stage `j₂`
  have _ : CompactSpace st₁.C_j.left := compactSpace_of_fp st₁.C_j.hom st₁.fpC
  have _ : QuasiSeparatedSpace st₁.C_j.left := quasiSeparatedSpace_of_fp st₁.C_j.hom st₁.fpC
  let Y₁ : Over (S_diag.obj st₁.j) := Over.mk (𝟙 (S_diag.obj st₁.j))
  let f_sm : st₁.C_j ⟶ Y₁ := Over.homMk st₁.C_j.hom (by simp [Y₁])
  have _ : LocallyOfFinitePresentation f_sm.left := st₁.fpC.1
  have _ : Smooth ((Over.pullback (c.π.app st₁.j)).map f_sm).left := by
    have heq : ((Over.pullback (c.π.app st₁.j)).map f_sm).left ≫
        pullback.snd Y₁.hom (c.π.app st₁.j) =
        ((Over.pullback (c.π.app st₁.j)).obj st₁.C_j).hom :=
      pullback.lift_snd _ _ _
    have _ : Smooth ((Over.pullback (c.π.app st₁.j)).obj st₁.C_j).hom := by
      rw [← Over.w st₁.eC.inv]
      have _ : IsIso st₁.eC.inv.left := inferInstance
      have _ : Smooth (Over.mk 𝒟inf.C_A.str).hom := inferInstanceAs (Smooth 𝒟inf.C_A.str)
      exact inferInstance
    have _ : IsIso (pullback.snd Y₁.hom (c.π.app st₁.j)) :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 (S_diag.obj st₁.j)) (c.π.app st₁.j)))
    rw [(IsIso.eq_comp_inv (pullback.snd Y₁.hom _)).mpr heq]
    infer_instance
  have _ : CompactSpace Y₁.left := inferInstanceAs (CompactSpace (S_diag.obj st₁.j))
  have _ : QuasiSeparatedSpace Y₁.left := inferInstanceAs (QuasiSeparatedSpace (S_diag.obj st₁.j))
  obtain ⟨j₂, e₂, hsm₂⟩ :=
    exists_smooth_baseChange_of_smooth_limitBaseChange S_diag c st₁.j st₁.C_j Y₁ f_sm hc
  let st₂ := st₁.pullbackStage e₂
  have hC₂_sm : Smooth st₂.C_j.hom := by
    have heq : ((Over.pullback (S_diag.map e₂)).map f_sm).left ≫
        pullback.snd Y₁.hom (S_diag.map e₂) = st₂.C_j.hom :=
      pullback.lift_snd _ _ _
    have _ : Smooth ((Over.pullback (S_diag.map e₂)).map f_sm).left := hsm₂
    have _ : IsIso (pullback.snd Y₁.hom (S_diag.map e₂)) :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 (S_diag.obj st₁.j)) (S_diag.map e₂)))
    rw [← heq]
    infer_instance
  -- Step 5: descend `IsFiniteLocallyFreeOfRank π.deg` of `g` to stage `j₃`
  have _ : CompactSpace st₂.C_j.left := compactSpace_of_fp st₂.C_j.hom st₂.fpC
  have _ : QuasiSeparatedSpace st₂.C_j.left := quasiSeparatedSpace_of_fp st₂.C_j.hom st₂.fpC
  have _ : CompactSpace st₂.D_j.left := compactSpace_of_fp st₂.D_j.hom st₂.fpD
  have _ : QuasiSeparatedSpace st₂.D_j.left := quasiSeparatedSpace_of_fp st₂.D_j.hom st₂.fpD
  have _ : LocallyOfFinitePresentation (st₂.g_j.left ≫ st₂.D_j.hom) := by
    rw [Over.w st₂.g_j]; exact st₂.fpC.1
  have _ : LocallyOfFinitePresentation st₂.D_j.hom := st₂.fpD.1
  have _ : LocallyOfFinitePresentation st₂.g_j.left :=
    locallyOfFinitePresentation_of_comp st₂.g_j.left st₂.D_j.hom
  have _ : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      ((Over.pullback (c.π.app st₂.j)).map st₂.g_j).left π.deg := by
    refine isFiniteLocallyFreeOfRank_of_iso 𝒟inf.cover.toHom
      ((Over.pullback (c.π.app st₂.j)).map st₂.g_j).left
      ((Over.forget _).mapIso st₂.eC) ((Over.forget _).mapIso st₂.eD)
      (congrArg Over.Hom.left st₂.hcov) π.deg ?_
    exact (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq
      𝒟inf.cover.toHom π.deg).mpr fun y => (𝒟inf.cover.finrank_eq y).trans 𝒟inf.deg_eq
  obtain ⟨j₃, e₃, hflf₃⟩ :=
    exists_isFiniteLocallyFreeOfRank_baseChange_of_isLimit S_diag c hc st₂.j st₂.C_j st₂.D_j
      st₂.g_j π.deg
  let st₃ := st₂.pullbackStage e₃
  have _ : Smooth st₃.C_j.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback st₂.C_j.hom (S_diag.map e₃)) hC₂_sm
  have hg₃_flf : Stacks.Morphisms.IsFiniteLocallyFreeOfRank st₃.g_j.left π.deg := hflf₃
  have _ : IsFinite st₃.g_j.left :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp
      (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ π.deg)).1
  have _ : IsProper st₃.D_j.hom :=
    MorphismProperty.of_isPullback st₃.pbD inferInstance
  have hC₃_prop : IsProper st₃.C_j.hom := by
    rw [← Over.w st₃.g_j]
    exact inferInstance
  -- Step 6: descend `SmoothOfRelativeDimension 1` to stage `j₄`
  have _ : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension 1) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hC₃_reldim_lim :
      SmoothOfRelativeDimension 1 ((Over.pullback (c.π.app st₃.j)).obj st₃.C_j).hom := by
    rw [← Over.w st₃.eC.inv, MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)]
    have _ : SmoothOfRelativeDimension 1 (Over.mk 𝒟inf.C_A.str).hom :=
      inferInstanceAs (SmoothOfRelativeDimension 1 𝒟inf.C_A.str)
    exact inferInstance
  obtain ⟨j₄, e₄, hreldim₄⟩ :=
    PopescuLimit.exists_smoothRelDim_one_stage S_diag c hc st₃.j st₃.C_j hC₃_reldim_lim
  let st₄ := st₃.pullbackStage e₄
  have hg₄_flf : Stacks.Morphisms.IsFiniteLocallyFreeOfRank st₄.g_j.left π.deg :=
    isFiniteLocallyFreeOfRank_pullback (S_diag.map e₄) st₃.g_j π.deg hg₃_flf
  have hC₄_prop : IsProper st₄.C_j.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback st₃.C_j.hom (S_diag.map e₄)) hC₃_prop
  -- Step 7: descend `GeometricallyConnected` to stage `j₅`
  have _ : MorphismProperty.RespectsIso (@GeometricallyConnected.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hC₄_gc_lim :
      GeometricallyConnected ((Over.pullback (c.π.app st₄.j)).obj st₄.C_j).hom := by
    rw [← Over.w st₄.eC.inv, MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected.{u})]
    have _ : GeometricallyConnected (Over.mk 𝒟inf.C_A.str).hom :=
      inferInstanceAs (GeometricallyConnected 𝒟inf.C_A.str)
    exact inferInstance
  obtain ⟨j₅, e₅, hgc₅⟩ :=
    PopescuLimit.exists_geometricallyConnected_stage S_diag c hc st₄.j st₄.C_j st₄.fpC hC₄_gc_lim
  let st := st₄.pullbackStage e₅
  have hC_reldim : SmoothOfRelativeDimension 1 st.C_j.hom :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback st₄.C_j.hom (S_diag.map e₅)) hreldim₄
  have hC_prop : IsProper st.C_j.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback st₄.C_j.hom (S_diag.map e₅)) hC₄_prop
  have hC_gc : GeometricallyConnected st.C_j.hom := hgc₅
  have hg_flf : Stacks.Morphisms.IsFiniteLocallyFreeOfRank st.g_j.left π.deg :=
    isFiniteLocallyFreeOfRank_pullback (S_diag.map e₅) st₄.g_j π.deg hg₄_flf
  -- Step 8: package the spread-out family at `S := S_diag.obj st.j`
  let S := S_diag.obj st.j; let strS := p_str.app st.j
  have _ : IsAffine S := inferInstance; have _ : Smooth strS := hSsmooth st.j
  let qS : RelativeSmoothCurve S :=
    { toScheme := st.C_j.left, str := st.C_j.hom, smoothRelDim := hC_reldim,
      proper := hC_prop, geometricallyConnected := hC_gc }
  let D_S := D.toRelativeSmoothCurve.baseChange strS
  let isoD_scheme : st.D_j.left ≅ D_S.toScheme := st.pbD.flip.isoPullback
  let isoD : st.D_j ≅ Over.mk D_S.str := Over.isoMk isoD_scheme st.pbD.flip.isoPullback_hom_fst
  have hisoD_snd : isoD.hom.left ≫ pullback.snd strS D.str = st.toD := st.pbD.flip.isoPullback_hom_snd
  have hflf_covS : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (st.g_j.left ≫ isoD.hom.left) π.deg :=
    isFiniteLocallyFreeOfRank_of_iso st.g_j.left (st.g_j.left ≫ isoD.hom.left) (Iso.refl _)
      isoD_scheme ((Category.id_comp _).trans rfl) π.deg hg_flf
  have _ : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (st.g_j.left ≫ isoD.hom.left) π.deg := hflf_covS
  have hflf_props := (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    (st.g_j.left ≫ isoD.hom.left)).mp
    (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (st.g_j.left ≫ isoD.hom.left) π.deg)
  have _ : IsFinite (st.g_j.left ≫ isoD.hom.left) := hflf_props.1; have _ : Flat (st.g_j.left ≫ isoD.hom.left) := hflf_props.2.1
  let covS : RelativeCurveCover S qS D_S :=
    { toHom := st.g_j.left ≫ isoD.hom.left,
      «over» := (Category.assoc _ _ _).trans ((congrArg (st.g_j.left ≫ ·) (Over.w isoD.hom)).trans (Over.w st.g_j)),
      finite := hflf_props.1, flat := hflf_props.2.1, lfp := hflf_props.2.2, deg := π.deg, deg_pos := π.deg_pos,
      finrank_eq := (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ π.deg).mp hflf_covS }
  let π_lim := c.π.app st.j; let eC_S : Over.mk 𝒟inf.C_A.str ≅ (Over.pullback π_lim).obj (Over.mk qS.str) := st.eC
  let eD_S : Over.mk (constCurve D (PowerSeries K)).str ≅ (Over.pullback π_lim).obj (Over.mk D_S.str) :=
    st.eD ≪≫ (Over.pullback π_lim).mapIso isoD
  have hcov_S : eC_S.hom ≫ (Over.pullback π_lim).map (Over.homMk (U := Over.mk qS.str)
        (V := Over.mk D_S.str) covS.toHom covS.over) = Over.homMk (U := Over.mk 𝒟inf.C_A.str)
        (V := Over.mk (constCurve D (PowerSeries K)).str) 𝒟inf.cover.toHom 𝒟inf.cover.over ≫ eD_S.hom := by
    have hmap : (Over.homMk (U := Over.mk qS.str) (V := Over.mk D_S.str) covS.toHom covS.over :
        Over.mk qS.str ⟶ Over.mk D_S.str) = st.g_j ≫ isoD.hom := by ext; rfl
    rw [hmap, Functor.map_comp, ← Category.assoc, st.hcov]
    dsimp only [eD_S, Iso.trans_hom, Functor.mapIso_hom]; rw [Category.assoc]
  have hproj_S : eD_S.hom.left ≫ pullback.fst D_S.str π_lim ≫ pullback.snd strS D.str =
      pullback.snd (baseSpecMap K (PowerSeries K)) D.str := by
    dsimp only [eD_S, Iso.trans_hom, Over.comp_left, Functor.mapIso_hom]
    exact (Category.assoc _ _ _).trans ((congrArg (st.eD.hom.left ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd strS D.str)
        (overPullback_map_left_fst π_lim isoD.hom)).trans
        ((Category.assoc _ _ _).trans (congrArg (pullback.fst st.D_j.hom π_lim ≫ ·) hisoD_snd))))).trans st.hproj)
  -- Specialize at `s₀`
  let s₀ : SimplyBranched.Padic.KPointOver strS := ⟨reductionPoint (powerSeriesAug K) ≫ π_lim, by
    rw [Category.assoc, hcompat st.j, reductionPoint_comp_algebraMap]⟩
  obtain ⟨eC_0, eD_0, heC0_str, he0_cov, he0_proj⟩ := fibreComparisonOverLimit 𝒟inf qS covS π_lim
    (hcompat st.j) eC_S eD_S hcov_S hproj_S (reductionPoint (powerSeriesAug K))
  let eC : (qS.fibre s₀.1).toScheme ≅ C.toScheme := eC_0 ≪≫ 𝒟inf.redIso
  have heC_str : eC.hom ≫ C.str = (qS.fibre s₀.1).str := by
    dsimp only [eC, Iso.trans_hom]; rw [Category.assoc, 𝒟inf.redIso_str, heC0_str]
  have heC_cov : (covS.fibre s₀.1).toHom ≫ (pullback.snd s₀.1 D_S.str ≫ pullback.snd strS D.str) =
      eC.hom ≫ π.toHom := by
    have heD0_const : eD_0.hom ≫ (constCurveFibreIso D (powerSeriesAug K)).hom =
        pullback.snd s₀.1 D_S.str ≫ pullback.snd strS D.str := he0_proj
    dsimp only [eC, Iso.trans_hom]
    rw [← heD0_const, ← Category.assoc, he0_cov, Category.assoc, 𝒟inf.redIso_cover, Category.assoc]
  -- Specialize at `s_η`
  let η_map : Spec (.of (LaurentSeries K)) ⟶ Spec (.of (PowerSeries K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K)))
  let f_η : Spec (.of (LaurentSeries K)) ⟶ S := η_map ≫ π_lim
  let s_η : S := f_η (IsLocalRing.closedPoint (LaurentSeries K))
  have hs₀_mem_closure : s₀.1 (SimplyBranched.Padic.specFieldPoint K) ∈ closure ({s_η} : Set S) := by
    let P_η : Spec (.of (PowerSeries K)) := η_map (IsLocalRing.closedPoint (LaurentSeries K))
    let P₀ : Spec (.of (PowerSeries K)) := reductionPoint (powerSeriesAug K) (SimplyBranched.Padic.specFieldPoint K)
    have hPη_bot : P_η.asIdeal = ⊥ := by
      change (IsLocalRing.closedPoint (LaurentSeries K)).asIdeal.comap (algebraMap (PowerSeries K) (LaurentSeries K)) = ⊥
      rw [Ideal.eq_bot_of_prime (IsLocalRing.closedPoint (LaurentSeries K)).asIdeal,
        Ideal.comap_bot_of_injective (algebraMap (PowerSeries K) (LaurentSeries K))
          (show Function.Injective (algebraMap (PowerSeries K) (LaurentSeries K)) from HahnSeries.ofPowerSeries_injective)]
    have hspec : P_η ⤳ P₀ := (PrimeSpectrum.le_iff_specializes P_η P₀).mp
      (show P_η.asIdeal ≤ P₀.asIdeal by rw [hPη_bot]; exact bot_le)
    have hcl := image_closure_subset_closure_image π_lim.continuous
      (Set.mem_image_of_mem π_lim (specializes_iff_mem_closure.mp hspec))
    rw [Set.image_singleton] at hcl; exact hcl
  obtain ⟨eC_η, eD_η, _, heη_cov, _⟩ :=
    fibreComparisonOverLimit 𝒟inf qS covS π_lim (hcompat st.j) eC_S eD_S hcov_S hproj_S η_map
  have hfη_sb : (covS.fibre f_η).IsSimplyBranched :=
    CurveCover.isSimplyBranched_of_isoCover (𝒟inf.cover.fibre η_map) (covS.fibre f_η) eC_η.symm eD_η.symm
      ((Iso.comp_inv_eq eD_η).mpr (((Category.assoc _ _ _).trans ((congrArg (eC_η.inv ≫ ·) heη_cov).trans
        (Iso.inv_hom_id_assoc eC_η _))).symm)) hη_sb
  have hsη_sb : (covS.fibre (S.fromSpecResidueField s_η)).IsSimplyBranched := by
    let instAlg : Algebra (S.residueField s_η) (LaurentSeries K) :=
      (S.descResidueField (Scheme.stalkClosedPointTo f_η)).hom.toAlgebra
    have hfac : Spec.map (CommRingCat.ofHom (@algebraMap (S.residueField s_η) (LaurentSeries K) _ _ instAlg)) ≫
        S.fromSpecResidueField s_η = f_η := by
      rw [show CommRingCat.ofHom (@algebraMap (S.residueField s_η) (LaurentSeries K) _ _ instAlg) =
        S.descResidueField (Scheme.stalkClosedPointTo f_η) from CommRingCat.hom_ext rfl]
      exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField (LaurentSeries K) S f_η
    have hiff := @fibre_baseChange_isSimplyBranched_iff _ _ _ covS (S.residueField s_η)
      (LaurentSeries K) _ _ instAlg (S.fromSpecResidueField s_η)
    dsimp only at hiff; exact hiff.mpr (by rw [hfac]; exact hfη_sb)
  exact ⟨⟨S, strS, inferInstance, inferInstance, s₀, qS, covS, eC, heC_str, heC_cov, s_η, hs₀_mem_closure, hsη_sb⟩⟩

end SimplyBranched.Deformation

end
