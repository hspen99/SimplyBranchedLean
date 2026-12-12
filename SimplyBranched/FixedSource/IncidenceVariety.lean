/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.FixedSource.CurveFoundations
public import SimplyBranched.FixedSource.GrassmannianDuality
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
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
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
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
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
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.PullbackUniverse
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Restriction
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

/-! ## Base-point-free Grassmannian locus, incidence variety, and Zariski openness -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections Grassmannian
open scoped TensorProduct

universe u

namespace SimplyBranched

section IncidenceVarietyAndOpenness

open Stacks.Ample

private theorem resT_pullbackGlobalSections {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    {U : Y.Opens} {V : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) (t : Γ(M, ⊤)) :
    resT V (pullbackGlobalSections f M t) = pullbackSectionHom f M U V hVU (resT U t) := by
  dsimp [resT, resM]
  have htop_top : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := le_top.trans_eq (by simp)
  have hV_top : V ≤ f ⁻¹ᵁ ⊤ := le_top.trans_eq (by simp)
  rw [Stacks.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection,
    ← Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top f M t,
    Stacks.AlgebraicGeometry.ProjChartRatioPullback.map_pullbackSectionHom f M ⊤ ⊤ V
      (homOfLE le_top) htop_top hV_top t,
    ← pullbackSectionHom_map f M ⊤ U le_top V hVU hV_top t]
  rfl

/-! ### Non-degenerate curve embeddings and `GL₂`-action on `ℙ¹` -/

theorem resT_smul {X : Scheme.{u}} {M : X.Modules} (U : X.Opens) (r : Γ(X, ⊤))
    (s : Γ(M, ⊤)) :
    resT U (r • s) = (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r) • resT U s := by
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U _ _ fun x hx => ?_
  rw [Stacks.ModuleStalk.germ_smul M x U hx, M.presheaf.germ_res_apply,
    M.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
  exact Stacks.ModuleStalk.Γgerm_smul M x r s

private theorem resO_smul_resT {X : Scheme.{u}} {M : X.Modules} {U V : X.Opens} (hUV : U ≤ V)
    (r : Γ(X, V)) (s : Γ(M, ⊤)) :
    resO hUV r • resT U s = resM hUV (r • resT V s) := by
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U _ _ fun x hx => ?_
  rw [Stacks.ModuleStalk.germ_smul M x U hx, M.presheaf.germ_res_apply,
    X.presheaf.germ_res_apply]
  have hr : M.presheaf.germ U x hx (resM hUV (r • resT V s)) =
      M.presheaf.germ V x (hUV hx) (r • resT V s) := M.presheaf.germ_res_apply _ _ _ _
  rw [hr, Stacks.ModuleStalk.germ_smul M x V (hUV hx), M.presheaf.germ_res_apply]

/-- On an integral `SmoothCurve k`, if a global section of an invertible module `L` generated by
global sections `e` vanishes on a nonempty open `U`, then it vanishes everywhere. -/
theorem SmoothCurve.section_eq_zero_of_restrict_eq_zero {k : Type u} [Field k] (C : SmoothCurve k)
    {L : C.toScheme.Modules} [IsInvertibleModule C.toScheme L] {ι : Type*}
    {e : ι → Γ(L, ⊤)} (he : GeneratesStalks e) (U : C.toScheme.Opens)
    (hU : (U : Set C.toScheme).Nonempty) {s : Γ(L, ⊤)} (hs : resT U s = 0) :
    s = 0 := by
  refine TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ ⊤ s 0 fun x _ => ?_
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks e he x
  obtain ⟨V, hVaff, hxV, hVle⟩ := exists_isAffineOpen_mem_and_subset hi
  have _ : IsIntegral C.toScheme := smoothCurve_isIntegral C
  have hUV_ne : ((U ⊓ V : C.toScheme.Opens) : Set C.toScheme).Nonempty := by
    obtain ⟨z, _, hzU, hzV⟩ := (IrreducibleSpace.isIrreducible_univ C.toScheme).isPreirreducible
      (U : Set C.toScheme) (V : Set C.toScheme) U.isOpen V.isOpen
      (by simpa using hU) (by simpa using ⟨x, hxV⟩)
    exact ⟨z, hzU, hzV⟩
  obtain ⟨z, hzUV⟩ := hUV_ne
  let _ : IsDomain Γ(C.toScheme, V) := by
    have _ : Nonempty V.toScheme := ⟨⟨x, hxV⟩⟩
    have _ : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
    exact V.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain Γ(V.toScheme, ⊤)
  let g : Γ(C.toScheme, V) := div (e i) hVle (resT V s)
  have hg_eq : g • resT V (e i) = resT V s := div_smul (e i) hVle (resT V s)
  have hres_zero : resO (inf_le_right : U ⊓ V ≤ V) g • resT (U ⊓ V) (e i) = 0 := by
    rw [resO_smul_resT (inf_le_right : U ⊓ V ≤ V) g (e i), hg_eq]
    have hsU := congrArg (resM (inf_le_left : U ⊓ V ≤ U)) hs
    simpa [resM_resT, map_zero] using hsU
  have hUV_nv : U ⊓ V ≤ nvOpen L (e i) := le_trans inf_le_right hVle
  have hg_UV : resO (inf_le_right : U ⊓ V ≤ V) g = 0 :=
    eq_of_smul_eq_smul (e i) hUV_nv (by simpa using hres_zero)
  have hzV : z ∈ V := hzUV.2
  have hg_stalk : C.toScheme.presheaf.germ V z hzV g = 0 := by
    have hmap := C.toScheme.presheaf.germ_res (homOfLE (inf_le_right : U ⊓ V ≤ V)) z hzUV
    have h1 := congrArg (fun q : Γ(C.toScheme, V) ⟶ C.toScheme.presheaf.stalk z => q g) hmap
    change C.toScheme.presheaf.germ (U ⊓ V) z hzUV (resO inf_le_right g) =
      C.toScheme.presheaf.germ V z hzV g at h1
    rw [hg_UV, map_zero] at h1
    exact h1.symm
  have hinj : Function.Injective (C.toScheme.presheaf.germ V z hzV).hom := by
    let _ : Algebra Γ(C.toScheme, V) (C.toScheme.presheaf.stalk z) :=
      C.toScheme.presheaf.algebra_section_stalk ⟨z, hzV⟩
    have _ : IsLocalization.AtPrime (C.toScheme.presheaf.stalk z)
        (hVaff.primeIdealOf ⟨z, hzV⟩).asIdeal :=
      hVaff.isLocalization_stalk ⟨z, hzV⟩
    exact IsLocalization.injective (C.toScheme.presheaf.stalk z)
      (hVaff.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl_le_nonZeroDivisors
  have hg0 : g = 0 := hinj (hg_stalk.trans (map_zero _).symm)
  have hsV : resT V s = 0 := by
    rw [← hg_eq, hg0, zero_smul]
  have hxV' : x ∈ V := hxV
  have hgerm := congrArg (L.presheaf.germ V x hxV') hsV
  rw [L.presheaf.germ_res_apply, map_zero] at hgerm
  change L.presheaf.germ ⊤ x trivial s = L.presheaf.germ ⊤ x trivial 0
  rw [map_zero]
  exact hgerm

/-- A non-degenerate closed immersion of a smooth projective curve `C` into `ℙ^r_k` (`1 ≤ r`)
via `r + 1` linearly independent generating global sections of an invertible sheaf `L`. -/
structure NonDegenerateCurveEmbedding (k : Type u) [Field k] (r : ℕ) where
  one_le_rank : 1 ≤ r
  curve : SmoothCurve k
  bundle : curve.toScheme.Modules
  isInvertible : IsInvertibleModule curve.toScheme bundle
  sections : Fin (r + 1) → Γ(bundle, ⊤)
  generates : GeneratesStalks sections
  linearIndependent : ∀ c : Fin (r + 1) → k,
    (∑ i, ((Scheme.ΓSpecIso (.of k)).inv ≫ curve.str.appTop) (c i) • sections i) = 0 →
      c = 0
  isClosedImmersion : IsClosedImmersion (toProjectiveSpaceOver sections generates curve.str)

attribute [instance] NonDegenerateCurveEmbedding.isInvertible
attribute [instance] NonDegenerateCurveEmbedding.isClosedImmersion

namespace NonDegenerateCurveEmbedding

/-- `k`-algebra scalar action on `Γ(M, ⊤)` along a structure morphism `f : X ⟶ Spec k`. -/
noncomputable def scalarOfHom {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (c : k) : Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) c

@[simp]
theorem scalarOfHom_add {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (a b : k) : scalarOfHom f (a + b) = scalarOfHom f a + scalarOfHom f b :=
  map_add _ a b

@[simp]
theorem scalarOfHom_mul {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (a b : k) : scalarOfHom f (a * b) = scalarOfHom f a * scalarOfHom f b :=
  map_mul _ a b

@[simp]
theorem scalarOfHom_one {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    scalarOfHom f 1 = 1 :=
  map_one _

@[simp]
theorem scalarOfHom_zero {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    scalarOfHom f 0 = 0 :=
  map_zero _

@[simp]
theorem scalarOfHom_neg {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (a : k) :
    scalarOfHom f (-a) = -scalarOfHom f a :=
  map_neg _ a

theorem scalarOfHom_comp {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} (g : Y ⟶ X) (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of K))
    (hsq : g ≫ fX = fY ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) (c : k) :
    g.appTop (scalarOfHom fX c) = scalarOfHom fY (algebraMap k K c) := by
  dsimp [scalarOfHom]
  have hcomp : (Scheme.ΓSpecIso (.of k)).inv ≫ fX.appTop ≫ g.appTop =
      (Scheme.ΓSpecIso (.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap k K))).appTop ≫ fY.appTop := by
    rw [← Scheme.Hom.comp_appTop, hsq, Scheme.Hom.comp_appTop]
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K))
  have hall : ((Scheme.ΓSpecIso (.of k)).inv ≫ fX.appTop) ≫ g.appTop =
      CommRingCat.ofHom (algebraMap k K) ≫ (Scheme.ΓSpecIso (.of K)).inv ≫ fY.appTop := by
    rw [Category.assoc, hcomp, ← Category.assoc, ← hnat, Category.assoc]
  exact congrArg (fun h : CommRingCat.of k ⟶ Γ(Y, ⊤) => h c) hall

private theorem linearIndependent_div_of_embedding {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (i₀ : Fin (r + 1)) (U : emb.curve.toScheme.Opens)
    (x₀ : emb.curve.toScheme) (hx₀U : x₀ ∈ U)
    (hU_nv : U ≤ nvOpen emb.bundle (emb.sections i₀))
    (hUS_top_C : U ≤ emb.curve.str ⁻¹ᵁ ⊤)
    [Algebra k Γ(emb.curve.toScheme, U)]
    (hcomp_A : ∀ c : k, algebraMap k Γ(emb.curve.toScheme, U) c =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ emb.curve.str.appLE ⊤ U hUS_top_C) c) :
    LinearIndependent k (fun i => div (emb.sections i₀) hU_nv (resT U (emb.sections i))) := by
  let f : Fin (r + 1) → Γ(emb.curve.toScheme, U) := fun i =>
    div (emb.sections i₀) hU_nv (resT U (emb.sections i))
  have hf_smul : ∀ i, f i • resT U (emb.sections i₀) = resT U (emb.sections i) :=
    fun i => div_smul (emb.sections i₀) hU_nv (resT U (emb.sections i))
  rw [linearIndependent_iff']
  intro s d hsd
  have hres0 : resT U (∑ i ∈ s, scalarOfHom emb.curve.str (d i) • emb.sections i) = 0 := by
    have hsum_res : resT U (∑ i ∈ s, scalarOfHom emb.curve.str (d i) • emb.sections i) =
        ∑ i ∈ s, resT U (scalarOfHom emb.curve.str (d i) • emb.sections i) :=
      map_sum (emb.bundle.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom _ _
    rw [hsum_res]
    have hterm : ∀ i ∈ s, resT U (scalarOfHom emb.curve.str (d i) • emb.sections i) =
        (algebraMap k Γ(emb.curve.toScheme, U) (d i) * f i) •
          resT U (emb.sections i₀) := by
      intro i _
      rw [resT_smul U (scalarOfHom emb.curve.str (d i)) (emb.sections i), ← hf_smul i,
        smul_smul]
      refine congrArg (fun x => (x * f i) • resT U (emb.sections i₀)) ?_
      rw [hcomp_A (d i)]
      have htop_C : (⊤ : emb.curve.toScheme.Opens) ≤ emb.curve.str ⁻¹ᵁ ⊤ :=
        le_top.trans_eq (by simp)
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ emb.curve.str.appTop ≫
          emb.curve.toScheme.presheaf.map (homOfLE le_top).op) (d i) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ emb.curve.str.appLE ⊤ U hUS_top_C) (d i)
      rw [← Scheme.Hom.appLE_map emb.curve.str htop_C (homOfLE (le_top : U ≤ ⊤)).op,
        SimplyBranched.Padic.appLE_top_top_eq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    have hsd' : (∑ i ∈ s, algebraMap k Γ(emb.curve.toScheme, U) (d i) * f i) = 0 := by
      simpa [Algebra.smul_def] using hsd
    rw [hsd', zero_smul]
  have hglob0 : (∑ i ∈ s, scalarOfHom emb.curve.str (d i) • emb.sections i) = 0 :=
    emb.curve.section_eq_zero_of_restrict_eq_zero emb.generates U ⟨x₀, hx₀U⟩ hres0
  let d' : Fin (r + 1) → k := fun i => if i ∈ s then d i else 0
  have hd'_eq : (∑ i : Fin (r + 1), scalarOfHom emb.curve.str (d' i) • emb.sections i) = 0 := by
    have hsum : (∑ i ∈ s, scalarOfHom emb.curve.str (d i) • emb.sections i) =
        ∑ i : Fin (r + 1), scalarOfHom emb.curve.str (d' i) • emb.sections i := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [d', hi])]
      refine Finset.sum_congr rfl fun i hi => by simp [d', hi]
    exact hsum.symm.trans hglob0
  have hd'_zero := emb.linearIndependent d' hd'_eq
  intro i hi
  simpa [d', hi] using congrFun hd'_zero i

set_option backward.isDefEq.respectTransparency false in
private theorem linearIndependent_of_tensorPushout {k K : Type u} [Field k] [Field K] [Algebra k K]
    {r : ℕ} {C X_K : Scheme.{u}} {strC : C ⟶ Spec (.of k)} {strK : X_K ⟶ Spec (.of K)}
    {pC : X_K ⟶ C}
    (hpb : IsPullback strK pC (Spec.map (CommRingCat.ofHom (algebraMap k K))) strC)
    (U : C.Opens) (hUaff : IsAffineOpen U) (U_K : X_K.Opens) (hUY : U_K = strK ⁻¹ᵁ ⊤ ⊓ pC ⁻¹ᵁ U)
    (hUS_top_C : U ≤ strC ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens))
    (hUK_top : U_K ≤ strK ⁻¹ᵁ ⊤)
    (f : Fin (r + 1) → Γ(C, U))
    [Algebra k Γ(C, U)]
    (hcomp_A_k : ∀ c₀ : k, algebraMap k Γ(C, U) c₀ =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ strC.appLE ⊤ U hUS_top_C) c₀)
    (hf_indep : LinearIndependent k f)
    (c : Fin (r + 1) → K)
    (hsum_UK : (∑ i : Fin (r + 1),
        ((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appLE ⊤ U_K hUK_top) (c i) •
          pC.appLE U U_K (hUY.le.trans inf_le_right) (f i)) = 0) :
    c = 0 := by
  let pK : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let R₀ := Γ(Spec (.of k), ⊤)
  let K₀ := Γ(Spec (.of K), ⊤)
  let A := Γ(C, U)
  have hUS_top_k : (⊤ : (Spec (.of K)).Opens) ≤ pK ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) :=
    le_top.trans_eq (by simp)
  have hiso_push : IsIso (pushoutSection hpb (US := ⊤) hUS_top_C hUS_top_k hUY) :=
    isIso_pushoutSection_of_isAffineOpen hpb hUS_top_C hUS_top_k hUY
      (isAffineOpen_top _) hUaff (isAffineOpen_top _)
  let _ : Algebra R₀ K₀ := (pK.appLE ⊤ ⊤ hUS_top_k).hom.toAlgebra
  let _ : Algebra R₀ A := (strC.appLE ⊤ U hUS_top_C).hom.toAlgebra
  let _ : Algebra K₀ Γ(X_K, U_K) := (strK.appLE ⊤ U_K hUK_top).hom.toAlgebra
  let eTensor : (K₀ ⊗[R₀] A) ≃+* Γ(X_K, U_K) :=
    ((CommRingCat.isPushout_tensorProduct R₀ K₀ A).isoPushout ≪≫
      asIso (pushoutSection hpb (US := ⊤) hUS_top_C hUS_top_k hUY)).commRingCatIsoToRingEquiv
  have heTensor_left : ∀ x : K₀,
      eTensor (x ⊗ₜ[R₀] (1 : A)) = strK.appLE ⊤ U_K hUK_top x := by
    intro x
    have h1 : (CommRingCat.isPushout_tensorProduct R₀ K₀ A).isoPushout.hom (x ⊗ₜ[R₀] (1 : A)) =
        pushout.inl (pK.appLE ⊤ ⊤ hUS_top_k) (strC.appLE ⊤ U hUS_top_C) x :=
      congrArg (fun φ : CommRingCat.of K₀ ⟶ _ => φ x)
        (CommRingCat.isPushout_tensorProduct R₀ K₀ A).inl_isoPushout_hom
    change (pushoutSection hpb (US := ⊤) hUS_top_C hUS_top_k hUY)
      ((CommRingCat.isPushout_tensorProduct R₀ K₀ A).isoPushout.hom (x ⊗ₜ[R₀] (1 : A))) = _
    rw [h1]
    exact congrArg (fun φ : CommRingCat.of K₀ ⟶ Γ(X_K, U_K) => φ x) (pushout.inl_desc _ _ _)
  have heTensor_right : ∀ a : A,
      eTensor ((1 : K₀) ⊗ₜ[R₀] a) = pC.appLE U U_K (hUY.le.trans inf_le_right) a := by
    intro a
    have h1 : (CommRingCat.isPushout_tensorProduct R₀ K₀ A).isoPushout.hom ((1 : K₀) ⊗ₜ[R₀] a) =
        pushout.inr (pK.appLE ⊤ ⊤ hUS_top_k) (strC.appLE ⊤ U hUS_top_C) a :=
      congrArg (fun φ : CommRingCat.of A ⟶ _ => φ a)
        (CommRingCat.isPushout_tensorProduct R₀ K₀ A).inr_isoPushout_hom
    change (pushoutSection hpb (US := ⊤) hUS_top_C hUS_top_k hUY)
      ((CommRingCat.isPushout_tensorProduct R₀ K₀ A).isoPushout.hom ((1 : K₀) ⊗ₜ[R₀] a)) = _
    rw [h1]
    exact congrArg (fun φ : CommRingCat.of A ⟶ Γ(X_K, U_K) => φ a) (pushout.inr_desc _ _ _)
  let eR₀ : k ≃+* R₀ := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let eK₀ : K ≃+* K₀ := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have hcomp_R₀ : ∀ c₀ : k, pK.appLE ⊤ ⊤ hUS_top_k (eR₀ c₀) = eK₀ (algebraMap k K c₀) := by
    intro c₀
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K))
    rw [SimplyBranched.Padic.appLE_top_top_eq]
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ pK.appTop) c₀ =
      (CommRingCat.ofHom (algebraMap k K) ≫ (Scheme.ΓSpecIso (.of K)).inv) c₀
    rw [hnat]
  have hcomp_A : ∀ c₀ : k, algebraMap k A c₀ = algebraMap R₀ A (eR₀ c₀) :=
    fun c₀ => hcomp_A_k c₀
  let S_span : Submodule k A := Submodule.span k (Set.range f)
  let b_span : Module.Basis (Fin (r + 1)) k S_span := Module.Basis.span hf_indep
  obtain ⟨T_compl, hcompl⟩ := Submodule.exists_isCompl S_span
  let proj_span : A →ₗ[k] S_span := Submodule.projectionOnto S_span T_compl hcompl
  funext j
  let φk : A →ₗ[k] k := (b_span.coord j).comp proj_span
  have hφk : ∀ i : Fin (r + 1), φk (f i) = if i = j then 1 else 0 := by
    intro i
    have hiS : f i ∈ S_span := Submodule.subset_span ⟨i, rfl⟩
    have hproj : proj_span (f i) = ⟨f i, hiS⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨f i, hiS⟩
    rw [show φk (f i) = b_span.coord j (proj_span (f i)) from rfl, hproj]
    have hbi : (⟨f i, hiS⟩ : S_span) = b_span i := (Module.Basis.span_apply hf_indep i).symm
    rw [hbi, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  let φR₀ : A →ₗ[R₀] R₀ :=
    { toFun := fun a => eR₀ (φk a)
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun r a => by
        have hsmul : (r • a : A) = eR₀.symm r • a := by
          rw [Algebra.smul_def, Algebra.smul_def, hcomp_A (eR₀.symm r), eR₀.apply_symm_apply]
        change eR₀ (φk (r • a)) = r • eR₀ (φk a)
        rw [hsmul, φk.map_smul, smul_eq_mul, smul_eq_mul, map_mul, eR₀.apply_symm_apply] }
  let Ψ : (K₀ ⊗[R₀] A) →ₗ[R₀] K₀ :=
    (TensorProduct.rid R₀ K₀).toLinearMap.comp (LinearMap.lTensor K₀ φR₀)
  have hsum_tens : (∑ i : Fin (r + 1), eK₀ (c i) ⊗ₜ[R₀] f i) = 0 := by
    apply eTensor.injective
    have hzero : eTensor (0 : K₀ ⊗[R₀] A) = 0 := map_zero eTensor
    have hsum : eTensor (∑ i : Fin (r + 1), eK₀ (c i) ⊗ₜ[R₀] f i) =
        ∑ i : Fin (r + 1), eTensor (eK₀ (c i) ⊗ₜ[R₀] f i) :=
      map_sum eTensor _ _
    rw [hzero, hsum]
    have hterm : ∀ i : Fin (r + 1), eTensor (eK₀ (c i) ⊗ₜ[R₀] f i) =
        ((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appLE ⊤ U_K hUK_top) (c i) •
          pC.appLE U U_K (hUY.le.trans inf_le_right) (f i) := by
      intro i
      have h1 : eK₀ (c i) ⊗ₜ[R₀] f i =
          (eK₀ (c i) ⊗ₜ[R₀] (1 : A)) * ((1 : K₀) ⊗ₜ[R₀] f i) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1, map_mul, heTensor_left, heTensor_right, smul_eq_mul]
      rfl
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    exact hsum_UK
  have hΨ := congrArg Ψ hsum_tens
  rw [map_sum, map_zero] at hΨ
  have hΨ_single : (∑ i : Fin (r + 1), Ψ (eK₀ (c i) ⊗ₜ[R₀] f i)) = eK₀ (c j) := by
    rw [Finset.sum_eq_single j]
    · dsimp [Ψ]
      simp [φR₀, hφk j]
    · intro i _ hij
      dsimp [Ψ]
      simp [φR₀, hφk i, hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hΨ_single] at hΨ
  exact eK₀.injective (hΨ.trans (map_zero _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a `NonDegenerateCurveEmbedding` along a field extension `K / k`. -/
def baseChange {k : Type u} [Field k] {r : ℕ} (emb : NonDegenerateCurveEmbedding k r)
    (K : Type u) [Field K] [Algebra k K] : NonDegenerateCurveEmbedding K r where
  one_le_rank := emb.one_le_rank
  curve := emb.curve.baseChange K
  bundle := (Scheme.Modules.pullback
    (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) emb.curve.str)).obj emb.bundle
  isInvertible := by dsimp only [SmoothCurve.baseChange]; infer_instance
  sections := fun i => pullbackGlobalSections
    (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) emb.curve.str)
    emb.bundle (emb.sections i)
  generates := by
    dsimp only [SmoothCurve.baseChange]
    exact AlgebraicGeometry.generatesStalks_pullbackGlobalSections' _ _ _ emb.generates
  linearIndependent := by
    intro c hc
    dsimp only [SmoothCurve.baseChange] at hc
    let pK : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let pC := pullback.snd pK emb.curve.str
    let strK := pullback.fst pK emb.curve.str
    have hpb : IsPullback strK pC pK emb.curve.str := IsPullback.of_hasPullback pK emb.curve.str
    let x₀ : emb.curve.toScheme := Nonempty.some inferInstance
    obtain ⟨i₀, hi₀⟩ := exists_mem_nvCover_of_generatesStalks emb.sections emb.generates x₀
    obtain ⟨U, hUaff, hx₀U, _hUle⟩ := exists_isAffineOpen_mem_and_subset hi₀
    let U_K : (Limits.pullback pK emb.curve.str).Opens := pC ⁻¹ᵁ U
    have hU_nv : U ≤ nvOpen emb.bundle (emb.sections i₀) := _hUle
    have hUK_nv : U_K ≤ nvOpen _ (pullbackGlobalSections pC emb.bundle (emb.sections i₀)) := by
      rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections pC emb.bundle (emb.sections i₀)]
      exact fun w hw => hU_nv hw
    let f : Fin (r + 1) → Γ(emb.curve.toScheme, U) := fun i =>
      div (emb.sections i₀) hU_nv (resT U (emb.sections i))
    have hf_smul : ∀ i, f i • resT U (emb.sections i₀) = resT U (emb.sections i) :=
      fun i => div_smul (emb.sections i₀) hU_nv (resT U (emb.sections i))
    have hUS_top_C : U ≤ emb.curve.str ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens) :=
      le_top.trans_eq (by simp)
    let _ : Algebra k Γ(emb.curve.toScheme, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ emb.curve.str.appLE ⊤ U hUS_top_C).hom.toAlgebra
    have hf_indep : LinearIndependent k f :=
      linearIndependent_div_of_embedding emb i₀ U x₀ hx₀U hU_nv hUS_top_C (fun _ => rfl)
    let L_K := (Scheme.Modules.pullback pC).obj emb.bundle
    let s_K := fun i => pullbackGlobalSections pC emb.bundle (emb.sections i)
    have hUY : U_K = strK ⁻¹ᵁ ⊤ ⊓ pC ⁻¹ᵁ U := by simp [U_K]
    have hUK_top : U_K ≤ strK ⁻¹ᵁ ⊤ := le_top.trans_eq (by simp)
    have hsum_UK : (∑ i : Fin (r + 1),
        ((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appLE ⊤ U_K hUK_top) (c i) •
          pC.appLE U U_K (hUY.le.trans inf_le_right) (f i)) = 0 := by
      have hres_UK : (∑ i : Fin (r + 1),
          ((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appLE ⊤ U_K hUK_top) (c i) •
            pC.appLE U U_K (hUY.le.trans inf_le_right) (f i)) • resT U_K (s_K i₀) = 0 := by
        rw [Finset.sum_smul]
        have hterm : ∀ i : Fin (r + 1),
            (((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appLE ⊤ U_K hUK_top) (c i) •
              pC.appLE U U_K (hUY.le.trans inf_le_right) (f i)) • resT U_K (s_K i₀) =
            resT U_K (((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appTop) (c i) • s_K i) := by
          intro i
          rw [smul_assoc, resT_smul U_K]
          have hscalar : ((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appLE ⊤ U_K hUK_top) (c i) =
              ((Limits.pullback pK emb.curve.str).presheaf.map (homOfLE le_top).op)
                (((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appTop) (c i)) := by
            change _ = ((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appTop ≫
              (Limits.pullback pK emb.curve.str).presheaf.map (homOfLE le_top).op) (c i)
            have htop_K : (⊤ : (Limits.pullback pK emb.curve.str).Opens) ≤ strK ⁻¹ᵁ ⊤ :=
              le_top.trans_eq (by simp)
            rw [← Scheme.Hom.appLE_map strK htop_K (homOfLE (le_top : U_K ≤ ⊤)).op,
              SimplyBranched.Padic.appLE_top_top_eq]
          rw [← hscalar]
          congr 1
          have hpb_smul := congrArg
            (pullbackSectionHom pC emb.bundle U U_K (hUY.le.trans inf_le_right)) (hf_smul i)
          rw [pullbackSectionHom_smul,
            ← resT_pullbackGlobalSections pC emb.bundle (hUY.le.trans inf_le_right) (emb.sections i₀),
            ← resT_pullbackGlobalSections pC emb.bundle (hUY.le.trans inf_le_right) (emb.sections i)]
            at hpb_smul
          exact hpb_smul
        have hsum_res_K : resT U_K (∑ i : Fin (r + 1),
              ((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appTop) (c i) • s_K i) =
            ∑ i : Fin (r + 1), resT U_K (((Scheme.ΓSpecIso (.of K)).inv ≫ strK.appTop) (c i) • s_K i) :=
          map_sum (L_K.presheaf.map (homOfLE (le_top : U_K ≤ ⊤)).op).hom _ _
        have hres0_K : resT U_K (0 : Γ(L_K, ⊤)) = 0 :=
          map_zero (L_K.presheaf.map (homOfLE (le_top : U_K ≤ ⊤)).op).hom
        rw [Finset.sum_congr rfl fun i _ => hterm i, ← hsum_res_K, hc, hres0_K]
      exact eq_of_smul_eq_smul (s_K i₀) hUK_nv (hres_UK.trans (zero_smul _ _).symm)
    exact linearIndependent_of_tensorPushout hpb U hUaff U_K hUY hUS_top_C hUK_top f
      (fun _ => rfl) hf_indep c hsum_UK
  isClosedImmersion := by
    let pK : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let pC := pullback.snd pK emb.curve.str
    have hpb : IsPullback (emb.curve.baseChange K).str pC pK emb.curve.str :=
      IsPullback.of_hasPullback pK emb.curve.str
    exact MorphismProperty.of_isPullback
      (isPullback_toProjectiveSpaceOver emb.sections emb.generates emb.curve.str hpb.flip _).flip
      emb.isClosedImmersion

end NonDegenerateCurveEmbedding

/-! ### Base-change morphisms and `GL₂`-actions on `ℙ¹` -/

/-- The canonical base-change morphism `ℙⁿ_{S'} ⟶ ℙⁿ_S` induced by `u : S' ⟶ S`. -/
abbrev projectiveSpaceBaseMap (n : ℕ) {S' S : Scheme.{u}} (u : S' ⟶ S) :
    projectiveSpaceOver n S' ⟶ projectiveSpaceOver n S :=
  projectiveSpaceOverMap n u

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem projectiveSpaceBaseMap_fst (n : ℕ) {S' S : Scheme.{u}} (u : S' ⟶ S) :
    projectiveSpaceBaseMap n u ≫ (projectiveSpaceOver n S ↘ S) =
      (projectiveSpaceOver n S' ↘ S') ≫ u :=
  projectiveSpaceOverMap_fst n u

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem projectiveSpaceBaseMap_snd (n : ℕ) {S' S : Scheme.{u}} (u : S' ⟶ S) :
    projectiveSpaceBaseMap n u ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      projectiveSpaceOver.toIntegralAtUniverse n S' :=
  projectiveSpaceOverMap_snd n u

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem projectiveSpaceBaseMap_id (n : ℕ) (S : Scheme.{u}) :
    projectiveSpaceBaseMap n (𝟙 S) = 𝟙 (projectiveSpaceOver n S) :=
  projectiveSpaceOverMap_id n S

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem projectiveSpaceBaseMap_comp (n : ℕ) {S'' S' S : Scheme.{u}}
    (u : S'' ⟶ S') (v : S' ⟶ S) :
    projectiveSpaceBaseMap n (u ≫ v) =
      projectiveSpaceBaseMap n u ≫ projectiveSpaceBaseMap n v :=
  (projectiveSpaceOverMap_comp n u v).symm

set_option backward.isDefEq.respectTransparency false in
/-- The square defining `projectiveSpaceBaseMap n u` is cartesian. -/
theorem isPullback_projectiveSpaceBaseMap (n : ℕ) {S' S : Scheme.{u}} (u : S' ⟶ S) :
    IsPullback (projectiveSpaceBaseMap n u) (projectiveSpaceOver n S' ↘ S')
      (projectiveSpaceOver n S ↘ S) u :=
  isPullback_projectiveSpaceOverMap n u

/-- Applying an invertible matrix over `Γ(S, ⊤)` preserves stalkwise generation of a family of
global sections of an invertible module on `X ⟶ S`. -/
theorem generatesStalks_matrixMul {X S : Scheme.{u}} {m : ℕ}
    (f : X ⟶ S) {L : X.Modules} [IsInvertibleModule X L]
    (E : Matrix (Fin m) (Fin m) Γ(S, ⊤)) (hE : IsUnit E.det)
    {s : Fin m → Γ(L, ⊤)} (hs : GeneratesStalks s) :
    GeneratesStalks (fun a => ∑ b, f.appTop (E a b) • s b) := by
  obtain ⟨E_inv, hE_inv⟩ := ((Matrix.isUnit_iff_isUnit_det E).mpr hE).exists_left_inv
  let s' : Fin m → Γ(L, ⊤) := fun a => ∑ b, f.appTop (E a b) • s b
  have hs_back : ∀ b : Fin m, ∑ a, f.appTop (E_inv b a) • s' a = s b := by
    intro b
    have hexp : ∀ a, f.appTop (E_inv b a) • s' a =
        ∑ c, f.appTop (E_inv b a * E a c) • s c := by
      intro a
      dsimp [s']
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul, map_mul]
    rw [Finset.sum_congr rfl fun a _ => hexp a, Finset.sum_comm]
    have hcol : ∀ c, ∑ a, f.appTop (E_inv b a * E a c) • s c =
        f.appTop ((E_inv * E) b c) • s c := by
      intro c
      rw [← Finset.sum_smul, ← map_sum, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun c _ => hcol c, Finset.sum_eq_single b]
    · rw [hE_inv, Matrix.one_apply_eq, map_one, one_smul]
    · intro c _ hcb
      rw [hE_inv, Matrix.one_apply_ne (Ne.symm hcb), map_zero, zero_smul]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem s' fun x => ?_
  obtain ⟨b, hb⟩ := exists_mem_nvCover_of_generatesStalks s hs x
  by_contra hnot
  simp only [not_exists] at hnot
  have hb' : x ∈ nvOpen L (s b) := hb
  rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff] at hb'
  refine hb' ?_
  have hgerm_back : (L.presheaf.Γgerm x).hom (s b) =
      ∑ a, (X.presheaf.Γgerm x).hom (f.appTop (E_inv b a)) •
        (L.presheaf.Γgerm x).hom (s' a) := by
    rw [← hs_back b, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Stacks.ModuleStalk.Γgerm_smul L x (f.appTop (E_inv b a)) (s' a)
  rw [hgerm_back]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  have ha := hnot a
  change x ∉ nvOpen L (s' a) at ha
  rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff, not_not] at ha
  exact ha

set_option backward.isDefEq.respectTransparency false in
/-- Cross-multiplication is preserved when both tuples are transformed by the same matrix over
`Γ(X, ⊤)`. -/
theorem crossMultiplies_matrixMul {X : Scheme.{u}} {m : ℕ}
    {L L' : X.Modules} (M : Matrix (Fin m) (Fin m) Γ(X, ⊤))
    {s : Fin m → Γ(L, ⊤)} {s' : Fin m → Γ(L', ⊤)} (h : CrossMultiplies s s') :
    CrossMultiplies (fun a => ∑ b, M a b • s b) (fun a => ∑ b, M a b • s' b) := by
  intro x a₁ a₂
  have hgerm₁ : ∀ a, (L.presheaf.Γgerm x).hom (∑ b, M a b • s b) =
      ∑ b, (X.presheaf.Γgerm x).hom (M a b) • (L.presheaf.Γgerm x).hom (s b) := fun a => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Stacks.ModuleStalk.Γgerm_smul L x (M a b) (s b)
  have hgerm₂ : ∀ a, (L'.presheaf.Γgerm x).hom (∑ b, M a b • s' b) =
      ∑ b, (X.presheaf.Γgerm x).hom (M a b) • (L'.presheaf.Γgerm x).hom (s' b) := fun a => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Stacks.ModuleStalk.Γgerm_smul L' x (M a b) (s' b)
  rw [hgerm₁ a₁, hgerm₂ a₂, hgerm₁ a₂, hgerm₂ a₁,
    TensorProduct.sum_tmul, TensorProduct.sum_tmul]
  trans ∑ b₁, ∑ b₂, ((X.presheaf.Γgerm x).hom (M a₁ b₁) * (X.presheaf.Γgerm x).hom (M a₂ b₂)) •
      ((L.presheaf.Γgerm x).hom (s b₁) ⊗ₜ[X.presheaf.stalk x] (L'.presheaf.Γgerm x).hom (s' b₂))
  · refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [Finset.sum_comm]
  symm
  trans ∑ b₂, ∑ b₁, ((X.presheaf.Γgerm x).hom (M a₂ b₂) * (X.presheaf.Γgerm x).hom (M a₁ b₁)) •
      ((L.presheaf.Γgerm x).hom (s b₂) ⊗ₜ[X.presheaf.stalk x] (L'.presheaf.Γgerm x).hom (s' b₁))
  · refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  rw [mul_comm, h x b₁ b₂]

/-- The automorphism of `ℙ¹_S` over `S` determined by an invertible `2 × 2` matrix `E` over
`Γ(S, ⊤)`, acting on the tautological global sections `(T₀, T₁)` by `E`. -/
def gl2Hom {S : Scheme.{u}} (E : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)) (hE : IsUnit E.det) :
    projectiveSpaceOver 1 S ⟶ projectiveSpaceOver 1 S :=
  let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S)
  let _ : IsInvertibleModule (projectiveSpaceOver 1 S) t₀.bundle := t₀.isInvertible
  let p := (projectiveSpaceOver 1 S ↘ S)
  toProjectiveSpaceOver (fun a => ∑ b, p.appTop (E a b) • t₀.coord b)
    (generatesStalks_matrixMul p E hE t₀.generates) p

@[reassoc (attr := simp)]
theorem gl2Hom_over {S : Scheme.{u}} (E : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)) (hE : IsUnit E.det) :
    gl2Hom E hE ≫ (projectiveSpaceOver 1 S ↘ S) = (projectiveSpaceOver 1 S ↘ S) :=
  toProjectiveSpaceOver_fst _ _ _

private theorem comp_toProjectiveSpaceAtUniverse {Y X : Scheme.{u}} {n : ℕ}
    (g : Y ⟶ X) (t : GeneratingTuple X n) :
    g ≫ toProjectiveSpaceAtUniverse t.coord t.generates =
      toProjectiveSpaceAtUniverse (pullbackTuple g t).coord (pullbackTuple g t).generates := by
  apply pointsOfHom_injective
  have hpin : IsPinned t (toProjectiveSpaceAtUniverse t.coord t.generates) :=
    ι_toProjectiveSpaceAtUniverse t.coord t.generates
  have heq : pointsOfHom (toProjectiveSpaceAtUniverse t.coord t.generates) = ⟦t⟧ :=
    Quotient.sound (isomorphic_tautological_of_isPinned hpin)
  have heq' : pointsOfHom (toProjectiveSpaceAtUniverse (pullbackTuple g t).coord
      (pullbackTuple g t).generates) = ⟦pullbackTuple g t⟧ :=
    Quotient.sound (isomorphic_tautological_of_isPinned (ι_toProjectiveSpaceAtUniverse _ _))
  rw [pointsOfHom_comp, heq, pullbackPoints_mk, heq']

set_option backward.isDefEq.respectTransparency false in
/-- Composing a morphism `g : X ⟶ ℙ¹_S` pinned by `(L, s)` over `f : X ⟶ S` with `gl2Hom E hE`
yields the morphism pinned by `(L, E • s)`. -/
theorem toProjectiveSpaceOver_comp_gl2Hom {X S : Scheme.{u}} (f : X ⟶ S)
    {L : X.Modules} [IsInvertibleModule X L]
    (s : Fin 2 → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (E : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)) (hE : IsUnit E.det) :
    toProjectiveSpaceOver s hs f ≫ gl2Hom E hE =
      toProjectiveSpaceOver (fun a => ∑ b, f.appTop (E a b) • s b)
        (generatesStalks_matrixMul f E hE hs) f := by
  let g := toProjectiveSpaceOver s hs f
  let p := (projectiveSpaceOver 1 S ↘ S)
  let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S)
  let _ : IsInvertibleModule (projectiveSpaceOver 1 S) t₀.bundle := t₀.isInvertible
  let tE : GeneratingTuple (projectiveSpaceOver 1 S) 1 :=
    ⟨t₀.bundle, t₀.isInvertible, fun a => ∑ b, p.appTop (E a b) • t₀.coord b,
      generatesStalks_matrixMul p E hE t₀.generates⟩
  apply pullback.hom_ext
  · change (g ≫ gl2Hom E hE) ≫ (projectiveSpaceOver 1 S ↘ S) = _
    rw [Category.assoc, gl2Hom_over]
    exact (toProjectiveSpaceOver_fst s hs f).trans (toProjectiveSpaceOver_fst _ _ f).symm
  · change (g ≫ gl2Hom E hE) ≫ projectiveSpaceOver.toIntegralAtUniverse 1 S =
      toProjectiveSpaceOver (fun a => ∑ b, f.appTop (E a b) • s b) _ f ≫
        projectiveSpaceOver.toIntegralAtUniverse 1 S
    dsimp only [gl2Hom]
    rw [Category.assoc, toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
    have hg_iso : Isomorphic (pullbackTuple g t₀) ⟨L, inferInstance, s, hs⟩ := by
      refine (isomorphic_pullbackTuple_universalTupleOver_iff ⟨L, inferInstance, s, hs⟩ g).mpr ?_
      rw [toProjectiveSpaceOver_snd]
      exact (pointsEquiv_symm_mk' s hs).symm
    have hg_cross : CrossMultiplies (pullbackTuple g t₀).coord s :=
      crossMultiplies_of_isomorphic hg_iso
    have hcompE : g ≫ toProjectiveSpaceAtUniverse tE.coord tE.generates =
        toProjectiveSpaceAtUniverse (pullbackTuple g tE).coord (pullbackTuple g tE).generates :=
      comp_toProjectiveSpaceAtUniverse g tE
    rw [hcompE]
    refine toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ ?_
    have hcoord : (pullbackTuple g tE).coord =
        fun a => ∑ b, f.appTop (E a b) • (pullbackTuple g t₀).coord b := by
      funext a
      change pullbackGlobalSections g t₀.bundle (∑ b, p.appTop (E a b) • t₀.coord b) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul]
      have hfg : g.appTop (p.appTop (E a b)) = f.appTop (E a b) := by
        have hc : (g ≫ p).appTop = p.appTop ≫ g.appTop := Scheme.Hom.comp_appTop g p
        rw [show g ≫ p = f from toProjectiveSpaceOver_fst s hs f] at hc
        exact congrArg (fun q : Γ(S, ⊤) ⟶ Γ(X, ⊤) => q (E a b)) hc.symm
      rw [hfg]
      rfl
    rw [hcoord]
    exact crossMultiplies_matrixMul (fun a b => f.appTop (E a b)) hg_cross

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem gl2Hom_one (S : Scheme.{u}) :
    gl2Hom (1 : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)) (by simp) = 𝟙 (projectiveSpaceOver 1 S) := by
  let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S)
  let _ : IsInvertibleModule (projectiveSpaceOver 1 S) t₀.bundle := t₀.isInvertible
  let p := (projectiveSpaceOver 1 S ↘ S)
  have hid : 𝟙 (projectiveSpaceOver 1 S) =
      toProjectiveSpaceOver t₀.coord t₀.generates p := by
    apply pullback.hom_ext
    · exact (Category.id_comp _).trans (toProjectiveSpaceOver_fst t₀.coord t₀.generates p).symm
    · rw [Category.id_comp, toProjectiveSpaceOver_snd]
      exact eq_of_isPinned (isPinned_tautological _) (ι_toProjectiveSpaceAtUniverse _ _)
  have h1 := toProjectiveSpaceOver_comp_gl2Hom p t₀.coord t₀.generates 1 (by simp)
  rw [← hid, Category.id_comp] at h1
  rw [h1, hid]
  have hcoord : (fun a => ∑ b, p.appTop ((1 : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)) a b) • t₀.coord b) =
      t₀.coord := by
    funext a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Matrix.one_apply_ne (Ne.symm hba)]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  apply pullback.hom_ext
  · exact (toProjectiveSpaceOver_fst _ _ p).trans (toProjectiveSpaceOver_fst _ _ p).symm
  · rw [toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
    exact toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ (by
      rw [hcoord]
      exact crossMultiplies_of_isomorphic (⟨Iso.refl _, fun _ => rfl⟩ : Isomorphic t₀ t₀))

set_option backward.isDefEq.respectTransparency false in
theorem gl2Hom_mul {S : Scheme.{u}}
    (E₁ E₂ : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)) (h₁ : IsUnit E₁.det) (h₂ : IsUnit E₂.det) :
    gl2Hom E₁ h₁ ≫ gl2Hom E₂ h₂ = gl2Hom (E₂ * E₁) (by rw [Matrix.det_mul]; exact h₂.mul h₁) := by
  let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S)
  let _ : IsInvertibleModule (projectiveSpaceOver 1 S) t₀.bundle := t₀.isInvertible
  let p := (projectiveSpaceOver 1 S ↘ S)
  rw [gl2Hom, toProjectiveSpaceOver_comp_gl2Hom p _ _ E₂ h₂]
  apply pullback.hom_ext
  · exact (toProjectiveSpaceOver_fst _ _ p).trans (gl2Hom_over _ _).symm
  · dsimp only [gl2Hom]
    rw [toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
    have hcoord : (fun a => ∑ b, p.appTop (E₂ a b) • ∑ c, p.appTop (E₁ b c) • t₀.coord c) =
        fun a => ∑ c, (projectiveSpaceOver 1 S ↘ S).appTop ((E₂ * E₁) a c) •
          (tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S)).coord c := by
      funext a
      have hexp : ∀ b, p.appTop (E₂ a b) • ∑ c, p.appTop (E₁ b c) • t₀.coord c =
          ∑ c, p.appTop (E₂ a b * E₁ b c) • t₀.coord c := fun b => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul, map_mul]
      rw [Finset.sum_congr rfl fun b _ => hexp b, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_smul, ← map_sum, Matrix.mul_apply]
    let tProd : GeneratingTuple (projectiveSpaceOver 1 S) 1 :=
      ⟨t₀.bundle, t₀.isInvertible,
        fun a => ∑ b, (projectiveSpaceOver 1 S ↘ S).appTop ((E₂ * E₁) a b) •
          (tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S)).coord b,
        generatesStalks_matrixMul p (E₂ * E₁) (by rw [Matrix.det_mul]; exact h₂.mul h₁) t₀.generates⟩
    exact toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ (by
      rw [hcoord]
      exact crossMultiplies_of_isomorphic (⟨Iso.refl _, fun _ => rfl⟩ : Isomorphic tProd tProd))

set_option backward.isDefEq.respectTransparency false in
theorem gl2Hom_baseMap {S' S : Scheme.{u}} (u : S' ⟶ S)
    (E : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)) (hE : IsUnit E.det) :
    gl2Hom (E.map u.appTop.hom) (by
      change IsUnit (u.appTop.hom.mapMatrix E).det
      rw [← RingHom.map_det]
      exact hE.map _) ≫ projectiveSpaceBaseMap 1 u =
      projectiveSpaceBaseMap 1 u ≫ gl2Hom E hE := by
  let t₀' := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S')
  let t₀ := tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S)
  let _ : IsInvertibleModule (projectiveSpaceOver 1 S') t₀'.bundle := t₀'.isInvertible
  let _ : IsInvertibleModule (projectiveSpaceOver 1 S) t₀.bundle := t₀.isInvertible
  let p' := (projectiveSpaceOver 1 S' ↘ S')
  let p := (projectiveSpaceOver 1 S ↘ S)
  have hbase_id : projectiveSpaceBaseMap 1 u =
      toProjectiveSpaceOver t₀'.coord t₀'.generates (p' ≫ u) := by
    apply pullback.hom_ext
    · exact (projectiveSpaceBaseMap_fst 1 u).trans (toProjectiveSpaceOver_fst _ _ (p' ≫ u)).symm
    · rw [projectiveSpaceBaseMap_snd, toProjectiveSpaceOver_snd]
      exact eq_of_isPinned (isPinned_tautological _) (ι_toProjectiveSpaceAtUniverse _ _)
  conv_rhs =>
    rw [hbase_id, toProjectiveSpaceOver_comp_gl2Hom (p' ≫ u) t₀'.coord t₀'.generates E hE]
  apply pullback.hom_ext
  · have hL : (gl2Hom (E.map u.appTop.hom) (by
        change IsUnit (u.appTop.hom.mapMatrix E).det
        rw [← RingHom.map_det]
        exact hE.map _) ≫ projectiveSpaceBaseMap 1 u) ≫ (projectiveSpaceOver 1 S ↘ S) =
        p' ≫ u := by
      rw [Category.assoc, projectiveSpaceBaseMap_fst, ← Category.assoc, gl2Hom_over]
    exact hL.trans (toProjectiveSpaceOver_fst _ _ (p' ≫ u)).symm
  · rw [Category.assoc, projectiveSpaceBaseMap_snd]
    dsimp only [gl2Hom]
    rw [toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
    have hcoord : (fun a => ∑ b, (projectiveSpaceOver 1 S' ↘ S').appTop
          (E.map u.appTop.hom a b) •
            (tautological (projectiveSpaceOver.toIntegralAtUniverse 1 S')).coord b) =
        fun a => ∑ b, (p' ≫ u).appTop (E a b) • t₀'.coord b := by
      funext a
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [Matrix.map_apply, p', t₀']
      rw [Scheme.Hom.comp_appTop]
      rfl
    let tBase : GeneratingTuple (projectiveSpaceOver 1 S') 1 :=
      ⟨t₀'.bundle, t₀'.isInvertible,
        fun a => ∑ b, (p' ≫ u).appTop (E a b) • t₀'.coord b,
        generatesStalks_matrixMul (p' ≫ u) E hE t₀'.generates⟩
    exact toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ (by
      rw [hcoord]
      exact crossMultiplies_of_isomorphic (⟨Iso.refl _, fun _ => rfl⟩ : Isomorphic tBase tBase))

/-! ### The base-point-free open `G° ⊆ Gr(r - 1, r + 1)_k` -/

/-- The `2 × (r + 1)` matrix of tautological coordinates on a `T`-valued point of the `ι`-th
chart domain of `Gr(r - 1, r + 1)`. -/
def chartMatrix2 {r : ℕ} (hr : 1 ≤ r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) {T : Scheme.{u}}
    (g : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι) :
    Matrix (Fin 2) (Fin (r + 1)) Γ(T, ⊤) :=
  let h2 : 2 = (r + 1) - (r - 1) := by omega
  (chartMatrix ι (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) g)).submatrix
    (Fin.cast h2) id

/-- The canonical `2 × 2` overlap transition matrix relating chart `ι₁` to chart `ι₂`. -/
def transitionMatrix2 {r : ℕ} (hr : 1 ≤ r)
    (ι₁ ι₂ : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) {T : Scheme.{u}}
    (g₁ : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι₁) :
    Matrix (Fin 2) (Fin 2) Γ(T, ⊤) :=
  let h2 : 2 = (r + 1) - (r - 1) := by omega
  (chartMatrix2 hr ι₁ g₁).submatrix id (ι₂ ∘ Fin.cast h2)

theorem chartMatrix2_self {r : ℕ} (hr : 1 ≤ r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) {T : Scheme.{u}}
    (g : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι) :
    transitionMatrix2 hr ι ι g = 1 := by
  ext a b
  let h2 : 2 = (r + 1) - (r - 1) := by omega
  dsimp [transitionMatrix2, chartMatrix2]
  rw [chartMatrix_apply_self]
  by_cases hab : a = b
  · subst hab; simp
  · have hcast : Fin.cast h2 a ≠ Fin.cast h2 b := fun h => hab (Fin.cast_injective h2 h)
    simp [Matrix.one_apply_ne hab, hcast]

set_option backward.isDefEq.respectTransparency false in
theorem chartMatrix2_map {r : ℕ} (hr : 1 ≤ r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) {T' T : Scheme.{u}}
    (u : T' ⟶ T) (g : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι) :
    chartMatrix2 hr ι (u ≫ g) = (chartMatrix2 hr ι g).map u.appTop.hom := by
  dsimp only [grassmannianChartDomain] at g ⊢
  ext a j
  let h2 : 2 = (r + 1) - (r - 1) := by omega
  dsimp [chartMatrix2]
  have hv : AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) (u ≫ g) =
      fun i => u.appTop.hom (AffineSpace.toSpecMvPolyIntEquiv (ChartIndex.{u} ι) g i) := by
    funext i
    exact AffineSpace.toSpecMvPolyIntEquiv_comp (ChartIndex.{u} ι) u g i
  rw [hv, chartMatrix_map]
  rfl

theorem transitionMatrix2_map {r : ℕ} (hr : 1 ≤ r)
    (ι₁ ι₂ : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) {T' T : Scheme.{u}}
    (u : T' ⟶ T) (g₁ : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι₁) :
    transitionMatrix2 hr ι₁ ι₂ (u ≫ g₁) = (transitionMatrix2 hr ι₁ ι₂ g₁).map u.appTop.hom := by
  ext a b
  dsimp [transitionMatrix2]
  rw [chartMatrix2_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem transitionMatrix2_spec {r : ℕ} (hr : 1 ≤ r)
    {ι₁ ι₂ : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)} {T : Scheme.{u}}
    (g₁ : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι₁)
    (g₂ : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι₂)
    (h : g₁ ≫ Grassmannian.chart (r - 1) (r + 1) ι₁ =
      g₂ ≫ Grassmannian.chart (r - 1) (r + 1) ι₂) :
    IsUnit (transitionMatrix2 hr ι₁ ι₂ g₁).det ∧
      chartMatrix2 hr ι₁ g₁ = transitionMatrix2 hr ι₁ ι₂ g₁ * chartMatrix2 hr ι₂ g₂ := by
  obtain ⟨E, hE, hME⟩ := exists_isUnit_det_chartMatrix_eq_mul g₁ g₂ h
  let h2 : 2 = (r + 1) - (r - 1) := by omega
  let e : Fin 2 ≃ Fin ((r + 1) - (r - 1)) := Fin.castOrderIso h2 |>.toEquiv
  let E2 : Matrix (Fin 2) (Fin 2) Γ(T, ⊤) := E.submatrix e e
  have hE2_mul : chartMatrix2 hr ι₁ g₁ = E2 * chartMatrix2 hr ι₂ g₂ := by
    ext a j
    dsimp [chartMatrix2, E2]
    have hij := congrArg (fun M : Matrix (Fin ((r + 1) - (r - 1))) (Fin (r + 1)) Γ(T, ⊤) =>
      M (Fin.cast h2 a) j) hME
    rw [Matrix.mul_apply] at hij
    rw [Matrix.mul_apply, hij, ← e.sum_comp]
    rfl
  have hE2_eq : E2 = transitionMatrix2 hr ι₁ ι₂ g₁ := by
    have hsub := congrArg (fun M : Matrix (Fin 2) (Fin (r + 1)) Γ(T, ⊤) =>
      M.submatrix id (ι₂ ∘ Fin.cast h2)) hE2_mul
    change transitionMatrix2 hr ι₁ ι₂ g₁ = E2 * transitionMatrix2 hr ι₂ ι₂ g₂ at hsub
    rw [chartMatrix2_self hr ι₂ g₂, Matrix.mul_one] at hsub
    exact hsub.symm
  have hdet : E2.det = E.det := by
    change (E.reindex e.symm e.symm).det = E.det
    exact Matrix.det_reindex_self e.symm E
  refine ⟨?_, ?_⟩
  · rw [← hE2_eq, hdet]
    exact hE
  · rw [← hE2_eq]
    exact hE2_mul

theorem transitionMatrix2_mul_cocycle {r : ℕ} (hr : 1 ≤ r)
    {ι₁ ι₂ ι₃ : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)} {T : Scheme.{u}}
    (g₁ : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι₁)
    (g₂ : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι₂)
    (g₃ : T ⟶ grassmannianChartDomain (r - 1) (r + 1) ι₃)
    (h₁₂ : g₁ ≫ Grassmannian.chart (r - 1) (r + 1) ι₁ =
      g₂ ≫ Grassmannian.chart (r - 1) (r + 1) ι₂)
    (h₂₃ : g₂ ≫ Grassmannian.chart (r - 1) (r + 1) ι₂ =
      g₃ ≫ Grassmannian.chart (r - 1) (r + 1) ι₃) :
    transitionMatrix2 hr ι₁ ι₃ g₁ =
      transitionMatrix2 hr ι₁ ι₂ g₁ * transitionMatrix2 hr ι₂ ι₃ g₂ := by
  have h1 := (transitionMatrix2_spec hr g₁ g₂ h₁₂).2
  have h2 := (transitionMatrix2_spec hr g₂ g₃ h₂₃).2
  have h13 := (transitionMatrix2_spec hr g₁ g₃ (h₁₂.trans h₂₃)).2
  have hcomb : transitionMatrix2 hr ι₁ ι₃ g₁ * chartMatrix2 hr ι₃ g₃ =
      (transitionMatrix2 hr ι₁ ι₂ g₁ * transitionMatrix2 hr ι₂ ι₃ g₂) *
        chartMatrix2 hr ι₃ g₃ := by
    rw [← h13, h1, h2, Matrix.mul_assoc]
  let h2' : 2 = (r + 1) - (r - 1) := by omega
  have hsub := congrArg (fun M : Matrix (Fin 2) (Fin (r + 1)) Γ(T, ⊤) =>
    M.submatrix id (ι₃ ∘ Fin.cast h2')) hcomb
  change transitionMatrix2 hr ι₁ ι₃ g₁ * transitionMatrix2 hr ι₃ ι₃ g₃ =
    (transitionMatrix2 hr ι₁ ι₂ g₁ * transitionMatrix2 hr ι₂ ι₃ g₂) *
      transitionMatrix2 hr ι₃ ι₃ g₃ at hsub
  simpa [chartMatrix2_self hr ι₃ g₃] using hsub

/-- The `i`-th standard chart open of `Grassmannian.schemeOver (r - 1) (r + 1) (Spec k)`. -/
def grassmannianChartOpen (k : Type u) [Field k] (r : ℕ)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) :
    (Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))).Opens :=
  (grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι).opensRange

/-- The tautological two sections on `C ×_k 𝔸(ChartIndex ι; Spec k)` over the `ι`-th chart. -/
def chartTautologicalSections {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) :
    let S := 𝔸(ChartIndex.{u} ι; Spec (.of k))
    let X := Limits.pullback (S ↘ Spec (.of k)) emb.curve.str
    let pC : X ⟶ emb.curve.toScheme := pullback.snd _ _
    Fin 2 → Γ((Scheme.Modules.pullback pC).obj emb.bundle, ⊤) :=
  let S := 𝔸(ChartIndex.{u} ι; Spec (.of k))
  let X := Limits.pullback (S ↘ Spec (.of k)) emb.curve.str
  let pS : X ⟶ S := pullback.fst _ _
  let pC : X ⟶ emb.curve.toScheme := pullback.snd _ _
  let M := chartMatrix2 emb.one_le_rank ι (AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) (Spec (.of k)))
  fun a => ∑ j : Fin (r + 1), pS.appTop (M a j) • pullbackGlobalSections pC emb.bundle (emb.sections j)

/-- On the `ι`-th standard affine chart `𝔸(ChartIndex ι; Spec k)`, the open locus where the two
tautological sections generate `L` at every point of the fibre curve. -/
def chartBpfOpen {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) :
    (𝔸(ChartIndex.{u} ι; Spec (.of k))).Opens :=
  let S := 𝔸(ChartIndex.{u} ι; Spec (.of k))
  let X := Limits.pullback (S ↘ Spec (.of k)) emb.curve.str
  let pS : X ⟶ S := pullback.fst _ _
  let pC : X ⟶ emb.curve.toScheme := pullback.snd _ _
  let L_X := (Scheme.Modules.pullback pC).obj emb.bundle
  let σ := chartTautologicalSections emb ι
  let Z : Set X :=
    (nvOpen L_X (σ 0) : Set X)ᶜ ∩ (nvOpen L_X (σ 1) : Set X)ᶜ
  have hZ : IsClosed Z :=
    (nvOpen L_X (σ 0)).isOpen.isClosed_compl.inter (nvOpen L_X (σ 1)).isOpen.isClosed_compl
  have _ : IsProper emb.curve.str := emb.curve.proper
  have _ : IsProper pS :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback (S ↘ Spec (.of k)) emb.curve.str).flip emb.curve.proper
  ⟨(pS.base '' Z)ᶜ, (pS.isClosedMap _ hZ).isOpen_compl⟩

/-- Image of `chartBpfOpen emb ι` in `Grassmannian.schemeOver (r - 1) (r + 1) (Spec k)`. -/
def bpfChartImage {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) :
    (Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))).Opens :=
  (grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι) ''ᵁ (chartBpfOpen emb ι)

/-- The **base-point-free open locus** `G° ⊆ Gr(r - 1, r + 1)_k` parametrizing pencils without
base points on `C`. -/
def basePointFreeOpen {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    (Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))).Opens :=
  ⨆ ι, bpfChartImage emb ι

/-- Pullback of global sections along a `GL₂` change of basis leaves the union of nonvanishing
loci invariant. -/
theorem iSup_nvOpen_matrixMul_eq {X S : Scheme.{u}} (f : X ⟶ S)
    {L : X.Modules} [IsInvertibleModule X L]
    (E : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)) (hE : IsUnit E.det)
    (s : Fin 2 → Γ(L, ⊤)) :
    (nvOpen L (∑ b, f.appTop (E 0 b) • s b) : Set X) ∪
        (nvOpen L (∑ b, f.appTop (E 1 b) • s b) : Set X) =
      (nvOpen L (s 0) : Set X) ∪ (nvOpen L (s 1) : Set X) := by
  obtain ⟨E_inv, hE_inv⟩ := ((Matrix.isUnit_iff_isUnit_det E).mpr hE).exists_left_inv
  let s' : Fin 2 → Γ(L, ⊤) := fun a => ∑ b, f.appTop (E a b) • s b
  have hs_back : ∀ b : Fin 2, ∑ a, f.appTop (E_inv b a) • s' a = s b := by
    intro b
    have hexp : ∀ a, f.appTop (E_inv b a) • s' a =
        ∑ c, f.appTop (E_inv b a * E a c) • s c := fun a => by
      dsimp [s']
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul, map_mul]
    rw [Finset.sum_congr rfl fun a _ => hexp a, Finset.sum_comm]
    have hcol : ∀ c, ∑ a, f.appTop (E_inv b a * E a c) • s c =
        f.appTop ((E_inv * E) b c) • s c := fun c => by
      rw [← Finset.sum_smul, ← map_sum, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun c _ => hcol c, Finset.sum_eq_single b]
    · rw [hE_inv, Matrix.one_apply_eq, map_one, one_smul]
    · intro c _ hcb
      rw [hE_inv, Matrix.one_apply_ne (Ne.symm hcb), map_zero, zero_smul]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hsub : ∀ {s₁ s₂ : Fin 2 → Γ(L, ⊤)} (M : Matrix (Fin 2) (Fin 2) Γ(S, ⊤)),
      (∀ a, s₁ a = ∑ b, f.appTop (M a b) • s₂ b) →
      ((nvOpen L (s₁ 0) : Set X) ∪ (nvOpen L (s₁ 1) : Set X)) ⊆
        ((nvOpen L (s₂ 0) : Set X) ∪ (nvOpen L (s₂ 1) : Set X)) := by
    intro s₁ s₂ M hrel x hx
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have hmem : ∀ b : Fin 2, x ∉ nvOpen L (s₂ b) := by
      intro b; fin_cases b <;> [exact hnot.1; exact hnot.2]
    have hmem₁ : ∀ a : Fin 2, x ∉ nvOpen L (s₁ a) := by
      intro a
      rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff, not_not,
        hrel a, map_sum]
      refine Submodule.sum_mem _ fun b _ => ?_
      rw [Stacks.ModuleStalk.Γgerm_smul L x (f.appTop (M a b)) (s₂ b)]
      have hb := hmem b
      rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff, not_not] at hb
      exact Submodule.smul_mem _ _ hb
    rcases hx with h0 | h1
    · exact hmem₁ 0 h0
    · exact hmem₁ 1 h1
  exact Set.Subset.antisymm
    (@hsub s' s E fun _ => rfl)
    (@hsub s s' E_inv fun b => (hs_back b).symm)

/-- Lifting an arbitrary `K`-point `y : Spec (.of K) ⟶ G` factoring through chart `ι` gives two
sections on `C_K` whose generation of `L_K` characterizes `y ∈ G°`. -/
def sectionsOfChartPoint {k K : Type u} [Field k] [Field K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (y_ι : Spec (.of K) ⟶ 𝔸(ChartIndex.{u} ι; Spec (.of k))) :
    let strK : Spec (.of K) ⟶ Spec (.of k) :=
      y_ι ≫ (𝔸(ChartIndex.{u} ι; Spec (.of k)) ↘ Spec (.of k))
    let C_K := Limits.pullback strK emb.curve.str
    let pC : C_K ⟶ emb.curve.toScheme := pullback.snd _ _
    Fin 2 → Γ((Scheme.Modules.pullback pC).obj emb.bundle, ⊤) :=
  let strK := y_ι ≫ (𝔸(ChartIndex.{u} ι; Spec (.of k)) ↘ Spec (.of k))
  let C_K := Limits.pullback strK emb.curve.str
  let pK : C_K ⟶ Spec (.of K) := pullback.fst _ _
  let pC : C_K ⟶ emb.curve.toScheme := pullback.snd _ _
  let M := chartMatrix2 emb.one_le_rank ι
    (y_ι ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) (Spec (.of k)))
  fun a => ∑ j : Fin (r + 1), pK.appTop (M a j) • pullbackGlobalSections pC emb.bundle (emb.sections j)

/-- Characterization of membership in `nvOpen M w` when `w` is a stalk-scalar multiple of a
section `e` that does not vanish at `z`. -/
theorem mem_nvOpen_iff_isUnit_of_germ_eq_smul {Z : Scheme.{u}} {M : Z.Modules}
    [IsInvertibleModule Z M] {z : Z} {e w : Γ(M, ⊤)} (he : z ∈ nvOpen M e)
    {a : Z.presheaf.stalk z} (ha : (M.presheaf.Γgerm z).hom w = a • (M.presheaf.Γgerm z).hom e) :
    z ∈ nvOpen M w ↔ IsUnit a := by
  rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff]
  constructor
  · intro hw
    by_contra hnot
    refine hw ?_
    rw [ha]
    exact Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal a).mpr hnot) trivial
  · rintro ⟨u, rfl⟩ hw
    have he_not : z ∉ nvOpen M e := by
      rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen, mem_nonvanishingLocus_iff, not_not]
      have he_eq : (M.presheaf.Γgerm z).hom e =
          (↑u⁻¹ : Z.presheaf.stalk z) • (M.presheaf.Γgerm z).hom w := by
        rw [ha, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      rw [he_eq]
      exact Submodule.smul_mem _ _ hw
    exact he_not he

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a linear combination of generating sections along `Z ⟶ Y ⟶ X` agrees at every
stalk `z` with the same scalar multiplier of a single nonvanishing germ on both pullbacks. -/
private theorem germ_pullback_linearComb {X Y Z : Scheme.{u}} {m n : ℕ}
    (p₁ : Z ⟶ Y) (p₂ : Y ⟶ X) (p : Z ⟶ X) (hp : p₁ ≫ p₂ = p)
    {L : X.Modules} [IsInvertibleModule X L]
    (s : Fin n → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (aY : Fin m → Fin n → Γ(Y, ⊤)) (aZ : Fin m → Fin n → Γ(Z, ⊤))
    (ha : ∀ i j, aZ i j = p₁.appTop (aY i j)) (z : Z) :
    let L_Y := (Scheme.Modules.pullback p₂).obj L
    let L_ZY := (Scheme.Modules.pullback p₁).obj L_Y
    let L_Z := (Scheme.Modules.pullback p).obj L
    let _ : IsInvertibleModule Y L_Y := inferInstance
    let _ : IsInvertibleModule Z L_ZY := inferInstance
    let _ : IsInvertibleModule Z L_Z := inferInstance
    ∃ (e₀ZY : Γ(L_ZY, ⊤)) (e₀Z : Γ(L_Z, ⊤)) (c : Fin m → Z.presheaf.stalk z),
      z ∈ nvOpen L_ZY e₀ZY ∧ z ∈ nvOpen L_Z e₀Z ∧
      (∀ i, (L_ZY.presheaf.Γgerm z).hom
          (pullbackGlobalSections p₁ L_Y (∑ j, aY i j • pullbackGlobalSections p₂ L (s j))) =
        c i • (L_ZY.presheaf.Γgerm z).hom e₀ZY) ∧
      (∀ i, (L_Z.presheaf.Γgerm z).hom (∑ j, aZ i j • pullbackGlobalSections p L (s j)) =
        c i • (L_Z.presheaf.Γgerm z).hom e₀Z) := by
  let L_Y := (Scheme.Modules.pullback p₂).obj L
  let L_ZY := (Scheme.Modules.pullback p₁).obj L_Y
  let L_Z := (Scheme.Modules.pullback p).obj L
  let _ : IsInvertibleModule Y L_Y := inferInstance
  let _ : IsInvertibleModule Z L_ZY := inferInstance
  let _ : IsInvertibleModule Z L_Z := inferInstance
  obtain ⟨j₀, hj₀⟩ := exists_mem_nvCover_of_generatesStalks s hs (p.base z)
  let U : X.Opens := nvOpen L (s j₀)
  let V_Y : Y.Opens := p₂ ⁻¹ᵁ U
  let V_Z : Z.Opens := p ⁻¹ᵁ U
  let V_ZY : Z.Opens := p₁ ⁻¹ᵁ V_Y
  have hV_eq : V_ZY = V_Z := by
    ext w
    change p₂.base (p₁.base w) ∈ U ↔ p.base w ∈ U
    rw [← Scheme.Hom.comp_apply, hp]
  have hzZ : z ∈ V_Z := hj₀
  have hzZY : z ∈ V_ZY := hV_eq.symm ▸ hzZ
  let e₀Z : Γ(L_Z, ⊤) := pullbackGlobalSections p L (s j₀)
  let e₀ZY : Γ(L_ZY, ⊤) := pullbackGlobalSections p₁ L_Y (pullbackGlobalSections p₂ L (s j₀))
  have he₀Z : z ∈ nvOpen L_Z e₀Z := by
    change z ∈ nvOpen L_Z (pullbackGlobalSections p L (s j₀))
    rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections p L (s j₀)]
    exact hj₀
  have he₀ZY : z ∈ nvOpen L_ZY e₀ZY := by
    change z ∈ nvOpen L_ZY (pullbackGlobalSections p₁ L_Y (pullbackGlobalSections p₂ L (s j₀)))
    rw [Stacks.RatioPullback.nvOpen_pullbackGlobalSections p₁ L_Y _,
      Stacks.RatioPullback.nvOpen_pullbackGlobalSections p₂ L (s j₀)]
    exact hzZY
  let r_Y : Fin n → Γ(Y, V_Y) := fun j => p₂.appLE U V_Y (le_refl _) (ratio s j₀ j)
  let r_Z : Fin n → Γ(Z, V_Z) := fun j => p.appLE U V_Z (le_refl _) (ratio s j₀ j)
  have hres_Z : ∀ j, resT V_Z (pullbackGlobalSections p L (s j)) = r_Z j • resT V_Z e₀Z := by
    intro j
    have hr := congrArg (pullbackSectionHom p L (nvCover s j₀) V_Z (le_refl _)) (ratio_smul s j₀ j)
    rw [pullbackSectionHom_smul, ← resT_pullbackGlobalSections,
      ← resT_pullbackGlobalSections] at hr
    exact hr.symm
  have hres_ZY : ∀ j, resT V_ZY (pullbackGlobalSections p₁ L_Y
      (pullbackGlobalSections p₂ L (s j))) =
      p₁.appLE V_Y V_ZY (le_refl _) (r_Y j) • resT V_ZY e₀ZY := by
    intro j
    have hr₂ := congrArg (pullbackSectionHom p₂ L (nvCover s j₀) V_Y (le_refl _)) (ratio_smul s j₀ j)
    rw [pullbackSectionHom_smul, ← resT_pullbackGlobalSections,
      ← resT_pullbackGlobalSections] at hr₂
    have hr₁ := congrArg (pullbackSectionHom p₁ L_Y V_Y V_ZY (le_refl _)) hr₂
    rw [pullbackSectionHom_smul, ← resT_pullbackGlobalSections,
      ← resT_pullbackGlobalSections] at hr₁
    exact hr₁.symm
  have hgerm_r : ∀ j, Z.presheaf.germ V_ZY z hzZY (p₁.appLE V_Y V_ZY (le_refl _) (r_Y j)) =
      Z.presheaf.germ V_Z z hzZ (r_Z j) := by
    intro j
    have hcomp_app : p₁.appLE V_Y V_ZY (le_refl _) (r_Y j) =
        Z.presheaf.map (eqToHom hV_eq).op (r_Z j) := by
      dsimp [r_Y, r_Z]
      have h1 := Scheme.Hom.appLE_comp_appLE p₁ p₂ U V_Y V_ZY (le_refl _) (le_refl _)
      have h2 := SimplyBranched.Padic.appLE_congr_hom hp (U := U) (V := V_ZY)
        (by rw [hp, hV_eq]) hV_eq.le
      have h3 := Scheme.Hom.appLE_map p (le_refl _) (eqToHom hV_eq).op
      change (p₂.appLE U V_Y (le_refl _) ≫ p₁.appLE V_Y V_ZY (le_refl _)) (ratio s j₀ j) =
        (p.appLE U V_Z (le_refl _) ≫ Z.presheaf.map (eqToHom hV_eq).op) (ratio s j₀ j)
      exact congrArg (fun q : Γ(X, U) ⟶ Γ(Z, V_ZY) => q (ratio s j₀ j))
        (h1.trans (h2.trans h3.symm))
    rw [hcomp_app]
    exact congrArg (fun q : Γ(Z, V_Z) ⟶ Z.presheaf.stalk z => q (r_Z j))
      (Z.presheaf.germ_res (eqToHom hV_eq) z hzZY)
  let c : Fin m → Z.presheaf.stalk z := fun i =>
    ∑ j, (Z.presheaf.Γgerm z).hom (aZ i j) * Z.presheaf.germ V_Z z hzZ (r_Z j)
  refine ⟨e₀ZY, e₀Z, c, he₀ZY, he₀Z, fun i => ?_, fun i => ?_⟩
  · rw [map_sum, map_sum]
    have hterm : ∀ j, (L_ZY.presheaf.Γgerm z).hom
        (pullbackGlobalSections p₁ L_Y (aY i j • pullbackGlobalSections p₂ L (s j))) =
        ((Z.presheaf.Γgerm z).hom (aZ i j) * Z.presheaf.germ V_Z z hzZ (r_Z j)) •
          (L_ZY.presheaf.Γgerm z).hom e₀ZY := by
      intro j
      rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul p₁ L_Y, ← ha i j,
        Stacks.ModuleStalk.Γgerm_smul]
      have hg1 : (L_ZY.presheaf.Γgerm z).hom
          (pullbackGlobalSections p₁ L_Y (pullbackGlobalSections p₂ L (s j))) =
          L_ZY.presheaf.germ V_ZY z hzZY (resT V_ZY
            (pullbackGlobalSections p₁ L_Y (pullbackGlobalSections p₂ L (s j)))) :=
        (L_ZY.presheaf.germ_res_apply (homOfLE le_top) z hzZY _).symm
      rw [hg1, hres_ZY j, Stacks.ModuleStalk.germ_smul L_ZY z V_ZY hzZY _ (resT V_ZY e₀ZY),
        L_ZY.presheaf.germ_res_apply (homOfLE le_top) z hzZY e₀ZY, hgerm_r j, smul_smul]
      rfl
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_smul]
  · rw [map_sum]
    have hterm : ∀ j, (L_Z.presheaf.Γgerm z).hom
        (aZ i j • pullbackGlobalSections p L (s j)) =
        ((Z.presheaf.Γgerm z).hom (aZ i j) * Z.presheaf.germ V_Z z hzZ (r_Z j)) •
          (L_Z.presheaf.Γgerm z).hom e₀Z := by
      intro j
      rw [Stacks.ModuleStalk.Γgerm_smul]
      have hg1 : (L_Z.presheaf.Γgerm z).hom (pullbackGlobalSections p L (s j)) =
          L_Z.presheaf.germ V_Z z hzZ (resT V_Z (pullbackGlobalSections p L (s j))) :=
        (L_Z.presheaf.germ_res_apply (homOfLE le_top) z hzZ _).symm
      rw [hg1, hres_Z j, Stacks.ModuleStalk.germ_smul L_Z z V_Z hzZ (r_Z j) (resT V_Z e₀Z),
        L_Z.presheaf.germ_res_apply (homOfLE le_top) z hzZ e₀Z, smul_smul]
      rfl
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a linear combination of generating sections along `Z ⟶ Y ⟶ X` cross-multiplies
across the two iterated pullback bundles. -/
theorem crossMultiplies_pullback_linearComb {X Y Z : Scheme.{u}} {m n : ℕ}
    (p₁ : Z ⟶ Y) (p₂ : Y ⟶ X) (p : Z ⟶ X) (hp : p₁ ≫ p₂ = p)
    {L : X.Modules} [IsInvertibleModule X L]
    (s : Fin n → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (aY : Fin m → Fin n → Γ(Y, ⊤)) (aZ : Fin m → Fin n → Γ(Z, ⊤))
    (ha : ∀ i j, aZ i j = p₁.appTop (aY i j)) :
    let L_Y := (Scheme.Modules.pullback p₂).obj L
    let _ : IsInvertibleModule Y L_Y := inferInstance
    CrossMultiplies
      (fun i => pullbackGlobalSections p₁ L_Y
        (∑ j, aY i j • pullbackGlobalSections p₂ L (s j)))
      (fun i => ∑ j, aZ i j • pullbackGlobalSections p L (s j)) := by
  dsimp only
  intro z i₁ i₂
  obtain ⟨e₀ZY, e₀Z, c, _, _, hc_ZY, hc_Z⟩ :=
    germ_pullback_linearComb p₁ p₂ p hp s hs aY aZ ha z
  rw [hc_ZY i₁, hc_Z i₂, hc_ZY i₂, hc_Z i₁, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, smul_smul, mul_comm (c i₁) (c i₂)]

/-- Pullback of a linear combination of generating sections along `Z ⟶ Y ⟶ X` has the same
nonvanishing opens on both iterated pullback bundles. -/
theorem nvOpen_pullback_linearComb_eq {X Y Z : Scheme.{u}} {m n : ℕ}
    (p₁ : Z ⟶ Y) (p₂ : Y ⟶ X) (p : Z ⟶ X) (hp : p₁ ≫ p₂ = p)
    {L : X.Modules} [IsInvertibleModule X L]
    (s : Fin n → Γ(L, ⊤)) (hs : GeneratesStalks s)
    (aY : Fin m → Fin n → Γ(Y, ⊤)) (aZ : Fin m → Fin n → Γ(Z, ⊤))
    (ha : ∀ i j, aZ i j = p₁.appTop (aY i j)) (i : Fin m) :
    let L_Y := (Scheme.Modules.pullback p₂).obj L
    let L_ZY := (Scheme.Modules.pullback p₁).obj L_Y
    let L_Z := (Scheme.Modules.pullback p).obj L
    let _ : IsInvertibleModule Y L_Y := inferInstance
    let _ : IsInvertibleModule Z L_ZY := inferInstance
    let _ : IsInvertibleModule Z L_Z := inferInstance
    nvOpen L_ZY (pullbackGlobalSections p₁ L_Y
      (∑ j, aY i j • pullbackGlobalSections p₂ L (s j))) =
      nvOpen L_Z (∑ j, aZ i j • pullbackGlobalSections p L (s j)) := by
  dsimp only
  ext z
  obtain ⟨e₀ZY, e₀Z, c, he₀ZY, he₀Z, hc_ZY, hc_Z⟩ :=
    germ_pullback_linearComb p₁ p₂ p hp s hs aY aZ ha z
  dsimp only at he₀ZY he₀Z hc_ZY hc_Z
  change z ∈ nvOpen _ _ ↔ z ∈ nvOpen _ _
  rw [mem_nvOpen_iff_isUnit_of_germ_eq_smul he₀ZY (hc_ZY i),
    mem_nvOpen_iff_isUnit_of_germ_eq_smul he₀Z (hc_Z i)]

set_option backward.isDefEq.respectTransparency false in
/-- `GeneratesStalks` on `C_K` for `sectionsOfChartPoint` holds iff `y_ι default ∈ chartBpfOpen`. -/
theorem generatesStalks_sectionsOfChartPoint_iff {k K : Type u} [Field k] [Field K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (y_ι : Spec (.of K) ⟶ 𝔸(ChartIndex.{u} ι; Spec (.of k))) :
    GeneratesStalks (sectionsOfChartPoint emb ι y_ι) ↔
      y_ι default ∈ chartBpfOpen emb ι := by
  let S := 𝔸(ChartIndex.{u} ι; Spec (.of k))
  let strK : Spec (.of K) ⟶ Spec (.of k) := y_ι ≫ (S ↘ Spec (.of k))
  let C_K := Limits.pullback strK emb.curve.str
  let pK : C_K ⟶ Spec (.of K) := pullback.fst _ _
  let pC : C_K ⟶ emb.curve.toScheme := pullback.snd _ _
  let X_ι := Limits.pullback (S ↘ Spec (.of k)) emb.curve.str
  let pS : X_ι ⟶ S := pullback.fst _ _
  let pC_ι : X_ι ⟶ emb.curve.toScheme := pullback.snd _ _
  let qC : C_K ⟶ X_ι := pullback.lift (pK ≫ y_ι) pC (by
    rw [Category.assoc, pullback.condition])
  have hqC_pS : qC ≫ pS = pK ≫ y_ι := pullback.lift_fst _ _ _
  have hqC_pC : qC ≫ pC_ι = pC := pullback.lift_snd _ _ _
  let L_X := (Scheme.Modules.pullback pC_ι).obj emb.bundle
  let L_K := (Scheme.Modules.pullback pC).obj emb.bundle
  let _ : IsInvertibleModule X_ι L_X := inferInstance
  let _ : IsInvertibleModule C_K L_K := inferInstance
  let c₀ := AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) (Spec (.of k))
  let M₀ := chartMatrix2 emb.one_le_rank ι c₀
  let M_y := chartMatrix2 emb.one_le_rank ι (y_ι ≫ c₀)
  have ha_eq : ∀ a j, pK.appTop (M_y a j) = qC.appTop (pS.appTop (M₀ a j)) := fun a j => by
    have hM := chartMatrix2_map emb.one_le_rank ι y_ι c₀
    change pK.appTop (M_y a j) = _
    rw [show M_y = M₀.map y_ι.appTop.hom from hM]
    change (y_ι.appTop ≫ pK.appTop) (M₀ a j) = (pS.appTop ≫ qC.appTop) (M₀ a j)
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hqC_pS]
  have hnv_eq : ∀ a : Fin 2,
      nvOpen L_K (sectionsOfChartPoint emb ι y_ι a) =
        qC ⁻¹ᵁ nvOpen L_X (chartTautologicalSections emb ι a) := fun a => by
    rw [← Stacks.RatioPullback.nvOpen_pullbackGlobalSections qC L_X
      (chartTautologicalSections emb ι a)]
    exact (nvOpen_pullback_linearComb_eq qC pC_ι pC hqC_pC emb.sections emb.generates
      (fun a' j => pS.appTop (M₀ a' j)) (fun a' j => pK.appTop (M_y a' j)) ha_eq a).symm
  have hqC_range : Set.range qC.base = pS.base ⁻¹' {y_ι default} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      change pS (qC w) = y_ι default
      rw [← Scheme.Hom.comp_apply, hqC_pS, Scheme.Hom.comp_apply,
        Subsingleton.elim (pK w) default]
    · intro hz
      let e : C_K ≅ Limits.pullback pS y_ι :=
        { hom := pullback.lift qC pK hqC_pS
          inv := pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pC_ι)
            (by
              dsimp only [strK]
              rw [← Category.assoc, ← pullback.condition, Category.assoc,
                pullback.condition, Category.assoc])
          hom_inv_id := by
            dsimp only [pK, pC]
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
            · rw [Category.assoc, pullback.lift_snd, ← Category.assoc (pullback.lift qC pK hqC_pS),
                pullback.lift_fst, Category.id_comp]
              exact hqC_pC
          inv_hom_id := by
            dsimp only [pK, pC]
            apply pullback.hom_ext
            · apply pullback.hom_ext
              · simp only [Category.assoc, Category.id_comp]
                rw [← Category.assoc (pullback.lift qC (pullback.fst strK emb.curve.str) hqC_pS)
                    (pullback.fst pS y_ι), pullback.lift_fst, hqC_pS,
                  ← Category.assoc, pullback.lift_fst]
                exact pullback.condition.symm
              · simp only [Category.assoc, Category.id_comp]
                rw [← Category.assoc (pullback.lift qC (pullback.fst strK emb.curve.str) hqC_pS)
                    (pullback.fst pS y_ι), pullback.lift_fst, hqC_pC, pullback.lift_snd]
            · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp] }
      obtain ⟨w₀, hw₀_fst, _⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := pS) (g := y_ι) z default hz
      refine ⟨e.inv w₀, ?_⟩
      change (e.inv ≫ qC) w₀ = z
      have heq : e.inv ≫ qC = pullback.fst pS y_ι := by
        rw [← (pullback.lift_fst qC pK hqC_pS : e.hom ≫ pullback.fst pS y_ι = qC),
          Iso.inv_hom_id_assoc]
      rw [heq]
      exact hw₀_fst
  have hgen_iff : GeneratesStalks (sectionsOfChartPoint emb ι y_ι) ↔
      ∀ w : C_K, w ∈ nvOpen L_K (sectionsOfChartPoint emb ι y_ι 0) ∨
        w ∈ nvOpen L_K (sectionsOfChartPoint emb ι y_ι 1) := by
    constructor
    · intro hgen w
      obtain ⟨a, ha⟩ := exists_mem_nvCover_of_generatesStalks _ hgen w
      fin_cases a <;> [left; right] <;> exact ha
    · intro hcov
      refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun w => ?_
      rcases hcov w with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  rw [hgen_iff]
  change (∀ w : C_K, w ∈ nvOpen L_K (sectionsOfChartPoint emb ι y_ι 0) ∨
      w ∈ nvOpen L_K (sectionsOfChartPoint emb ι y_ι 1)) ↔
    y_ι default ∉ pS.base ''
      ((nvOpen L_X (chartTautologicalSections emb ι 0) : Set X_ι)ᶜ ∩
        (nvOpen L_X (chartTautologicalSections emb ι 1) : Set X_ι)ᶜ)
  constructor
  · rintro hcov ⟨z, ⟨hz0, hz1⟩, hzpS⟩
    have hmem : z ∈ Set.range qC.base := hqC_range.ge hzpS
    obtain ⟨w, rfl⟩ := hmem
    rcases hcov w with h0 | h1
    · rw [hnv_eq 0] at h0; exact hz0 h0
    · rw [hnv_eq 1] at h1; exact hz1 h1
  · intro hnot w
    by_contra hcon
    simp only [not_or] at hcon
    refine hnot ⟨qC.base w, ⟨?_, ?_⟩, ?_⟩
    · intro hz0; exact hcon.1 ((hnv_eq 0).ge hz0)
    · intro hz1; exact hcon.2 ((hnv_eq 1).ge hz1)
    · rw [← Scheme.Hom.comp_apply, hqC_pS, Scheme.Hom.comp_apply,
        Subsingleton.elim (pK w) default]

private theorem generatesStalks_pullback_congrHom {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) {B : Scheme.{u}} {str₁ str₂ : B ⟶ Spec (.of k)}
    (hstr : str₁ = str₂) (M : Matrix (Fin 2) (Fin (r + 1)) Γ(B, ⊤)) :
    GeneratesStalks (fun a => ∑ j, (pullback.fst str₁ emb.curve.str).appTop (M a j) •
      pullbackGlobalSections (pullback.snd str₁ emb.curve.str) emb.bundle (emb.sections j)) ↔
    GeneratesStalks (fun a => ∑ j, (pullback.fst str₂ emb.curve.str).appTop (M a j) •
      pullbackGlobalSections (pullback.snd str₂ emb.curve.str) emb.bundle (emb.sections j)) := by
  subst hstr
  rfl

/-- A point in the intersection of two standard charts lies in `bpfChartImage emb ι₁` iff it lies
in `bpfChartImage emb ι₂`. -/
theorem bpfChartImage_overlap {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    {ι₁ ι₂ : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)}
    {s : Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))}
    (hs₁ : s ∈ grassmannianChartOpen k r ι₁)
    (hs₂ : s ∈ grassmannianChartOpen k r ι₂) :
    s ∈ bpfChartImage emb ι₁ ↔ s ∈ bpfChartImage emb ι₂ := by
  let G := Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))
  let f₁ := grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι₁
  let f₂ := grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι₂
  let K := G.residueField s
  let y : Spec (.of K) ⟶ G := G.fromSpecResidueField s
  have hy_pt : y default = s := G.fromSpecResidueField_apply s default
  have hr₁ : Set.range y.base ⊆ Set.range f₁.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default, hy_pt]
    exact hs₁
  have hr₂ : Set.range y.base ⊆ Set.range f₂.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default, hy_pt]
    exact hs₂
  let y₁ : Spec (.of K) ⟶ 𝔸(ChartIndex.{u} ι₁; Spec (.of k)) := IsOpenImmersion.lift f₁ y hr₁
  let y₂ : Spec (.of K) ⟶ 𝔸(ChartIndex.{u} ι₂; Spec (.of k)) := IsOpenImmersion.lift f₂ y hr₂
  have hy₁ : y₁ ≫ f₁ = y := IsOpenImmersion.lift_fac f₁ y hr₁
  have hy₂ : y₂ ≫ f₂ = y := IsOpenImmersion.lift_fac f₂ y hr₂
  have hmem₁ : s ∈ bpfChartImage emb ι₁ ↔ y₁ default ∈ chartBpfOpen emb ι₁ := by
    constructor
    · rintro ⟨x, hx, hxs⟩
      have hx_eq : y₁ default = x := f₁.injective (by
        change (y₁ ≫ f₁) default = grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι₁ x
        rw [hy₁, hy_pt]
        exact hxs.symm)
      rw [hx_eq]
      exact hx
    · intro h
      refine ⟨y₁ default, h, ?_⟩
      change (y₁ ≫ f₁) default = s
      rw [hy₁, hy_pt]
  have hmem₂ : s ∈ bpfChartImage emb ι₂ ↔ y₂ default ∈ chartBpfOpen emb ι₂ := by
    constructor
    · rintro ⟨x, hx, hxs⟩
      have hx_eq : y₂ default = x := f₂.injective (by
        change (y₂ ≫ f₂) default = grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι₂ x
        rw [hy₂, hy_pt]
        exact hxs.symm)
      rw [hx_eq]
      exact hx
    · intro h
      refine ⟨y₂ default, h, ?_⟩
      change (y₂ ≫ f₂) default = s
      rw [hy₂, hy_pt]
  rw [hmem₁, hmem₂, ← generatesStalks_sectionsOfChartPoint_iff emb ι₁ y₁,
    ← generatesStalks_sectionsOfChartPoint_iff emb ι₂ y₂]
  -- Compare `sectionsOfChartPoint emb ι₁ y₁` and `sectionsOfChartPoint emb ι₂ y₂` via `transitionMatrix2`.
  let strK := y ≫ (schemeOver.over (r - 1) (r + 1) (Spec (.of k))).hom
  have hstr₁ : y₁ ≫ (𝔸(ChartIndex.{u} ι₁; Spec (.of k)) ↘ Spec (.of k)) = strK := by
    rw [← grassmannianChartOver_over (r - 1) (r + 1) (Spec (.of k)) ι₁, ← Category.assoc, hy₁]
  have hstr₂ : y₂ ≫ (𝔸(ChartIndex.{u} ι₂; Spec (.of k)) ↘ Spec (.of k)) = strK := by
    rw [← grassmannianChartOver_over (r - 1) (r + 1) (Spec (.of k)) ι₂, ← Category.assoc, hy₂]
  let c₁ := AffineSpace.toSpecMvPoly (ChartIndex.{u} ι₁) (Spec (.of k))
  let c₂ := AffineSpace.toSpecMvPoly (ChartIndex.{u} ι₂) (Spec (.of k))
  have hchart_eq : (y₁ ≫ c₁) ≫ Grassmannian.chart (r - 1) (r + 1) ι₁ =
      (y₂ ≫ c₂) ≫ Grassmannian.chart (r - 1) (r + 1) ι₂ := by
    rw [Category.assoc, Category.assoc, ← grassmannianChartOver_toIntegral,
      ← grassmannianChartOver_toIntegral, ← Category.assoc, ← Category.assoc, hy₁, hy₂]
  obtain ⟨hE_unit, hE_mul⟩ :=
    transitionMatrix2_spec emb.one_le_rank (y₁ ≫ c₁) (y₂ ≫ c₂) hchart_eq
  let E := transitionMatrix2 emb.one_le_rank ι₁ ι₂ (y₁ ≫ c₁)
  -- Compare `sectionsOfChartPoint emb ι₁ y₁` and `sectionsOfChartPoint emb ι₂ y₂` via `transitionMatrix2`.
  let C₁ := Limits.pullback (y₁ ≫ (𝔸(ChartIndex.{u} ι₁; Spec (.of k)) ↘ Spec (.of k))) emb.curve.str
  let pK₁ : C₁ ⟶ Spec (.of K) := pullback.fst _ _
  let pC₁ : C₁ ⟶ emb.curve.toScheme := pullback.snd _ _
  let L₁ := (Scheme.Modules.pullback pC₁).obj emb.bundle
  let _ : IsInvertibleModule C₁ L₁ := inferInstance
  let M₁ := chartMatrix2 emb.one_le_rank ι₁ (y₁ ≫ c₁)
  let M₂ := chartMatrix2 emb.one_le_rank ι₂ (y₂ ≫ c₂)
  have hgen₂ : GeneratesStalks (sectionsOfChartPoint emb ι₂ y₂) ↔
      GeneratesStalks (fun a' => ∑ j, pK₁.appTop (M₂ a' j) •
        pullbackGlobalSections pC₁ emb.bundle (emb.sections j)) := by
    dsimp only [sectionsOfChartPoint, pK₁, pC₁]
    exact generatesStalks_pullback_congrHom emb (hstr₂.trans hstr₁.symm) M₂
  rw [hgen₂]
  have hM₁_rel : ∀ a : Fin 2, sectionsOfChartPoint emb ι₁ y₁ a =
      ∑ b, pK₁.appTop (E a b) • (∑ j, pK₁.appTop (M₂ b j) •
        pullbackGlobalSections pC₁ emb.bundle (emb.sections j)) := by
    intro a
    change ∑ j, pK₁.appTop (M₁ a j) • pullbackGlobalSections pC₁ emb.bundle (emb.sections j) = _
    have hexp : ∀ b, pK₁.appTop (E a b) • (∑ j, pK₁.appTop (M₂ b j) •
        pullbackGlobalSections pC₁ emb.bundle (emb.sections j)) =
        ∑ j, pK₁.appTop (E a b * M₂ b j) •
          pullbackGlobalSections pC₁ emb.bundle (emb.sections j) := fun b => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, map_mul]
    rw [Finset.sum_congr rfl fun b _ => hexp b, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hEntry : (E * M₂) a j = M₁ a j := congrFun (congrFun hE_mul.symm a) j
    rw [← Finset.sum_smul, ← map_sum, ← Matrix.mul_apply, hEntry]
  have hM₁_eq : sectionsOfChartPoint emb ι₁ y₁ =
      fun a => ∑ b, pK₁.appTop (E a b) • (∑ j, pK₁.appTop (M₂ b j) •
        pullbackGlobalSections pC₁ emb.bundle (emb.sections j)) :=
    funext hM₁_rel
  obtain ⟨E_inv, hE_inv⟩ := ((Matrix.isUnit_iff_isUnit_det E).mpr hE_unit).exists_left_inv
  have hE_inv_det : IsUnit E_inv.det := by
    have h1 := congrArg Matrix.det hE_inv
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩
  constructor
  · intro hg₁
    have hg_inv := generatesStalks_matrixMul pK₁ E_inv hE_inv_det hg₁
    have hback : (fun b => ∑ a, pK₁.appTop (E_inv b a) • sectionsOfChartPoint emb ι₁ y₁ a) =
        fun b => ∑ j, pK₁.appTop (M₂ b j) • pullbackGlobalSections pC₁ emb.bundle (emb.sections j) := by
      funext b
      calc
        (∑ a, pK₁.appTop (E_inv b a) • sectionsOfChartPoint emb ι₁ y₁ a)
            = ∑ a, ∑ b', pK₁.appTop (E_inv b a * E a b') •
                (∑ j, pK₁.appTop (M₂ b' j) • pullbackGlobalSections pC₁ emb.bundle (emb.sections j)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [hM₁_rel a, Finset.smul_sum]
              refine Finset.sum_congr rfl fun b' _ => by rw [smul_smul, map_mul]
        _ = ∑ b', pK₁.appTop ((E_inv * E) b b') •
              (∑ j, pK₁.appTop (M₂ b' j) • pullbackGlobalSections pC₁ emb.bundle (emb.sections j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [← Finset.sum_smul, ← map_sum, Matrix.mul_apply]
        _ = ∑ j, pK₁.appTop (M₂ b j) • pullbackGlobalSections pC₁ emb.bundle (emb.sections j) := by
            rw [Finset.sum_eq_single b]
            · rw [hE_inv, Matrix.one_apply_eq, map_one, one_smul]
            · intro b' _ hb'; rw [hE_inv, Matrix.one_apply_ne (Ne.symm hb'), map_zero, zero_smul]
            · intro hb; exact (hb (Finset.mem_univ b)).elim
    rwa [← hback]
  · intro hg₂
    rw [hM₁_eq]
    exact generatesStalks_matrixMul pK₁ E hE_unit hg₂

/-- Membership in `basePointFreeOpen emb` on a chart `ι` coincides with `bpfChartImage emb ι`. -/
theorem mem_basePointFreeOpen_iff_mem_bpfChartImage {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    {ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)}
    {s : Grassmannian.schemeOver (r - 1) (r + 1) (Spec (.of k))}
    (hs : s ∈ grassmannianChartOpen k r ι) :
    s ∈ basePointFreeOpen emb ↔ s ∈ bpfChartImage emb ι := by
  constructor
  · intro h
    rw [basePointFreeOpen, TopologicalSpace.Opens.mem_iSup] at h
    obtain ⟨ι', hι'⟩ := h
    have hs' : s ∈ grassmannianChartOpen k r ι' := by
      obtain ⟨x, _, rfl⟩ := hι'
      exact ⟨x, rfl⟩
    exact (bpfChartImage_overlap emb hs hs').mpr hι'
  · intro h
    rw [basePointFreeOpen, TopologicalSpace.Opens.mem_iSup]
    exact ⟨ι, h⟩

/-- A `K`-point `y : Spec (.of K) ⟶ G` factoring through chart `ι` lands in `basePointFreeOpen emb`
iff `sectionsOfChartPoint emb ι y_ι` generates `L` on `C_K`. -/
theorem mem_basePointFreeOpen_iff_generates {k K : Type u} [Field k] [Field K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (y_ι : Spec (.of K) ⟶ 𝔸(ChartIndex.{u} ι; Spec (.of k))) :
    (y_ι ≫ grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι) default ∈
        basePointFreeOpen emb ↔
      GeneratesStalks (sectionsOfChartPoint emb ι y_ι) := by
  let f := grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) ι
  have hchart : (y_ι ≫ f) default ∈ grassmannianChartOpen k r ι :=
    ⟨y_ι default, rfl⟩
  rw [mem_basePointFreeOpen_iff_mem_bpfChartImage emb hchart,
    generatesStalks_sectionsOfChartPoint_iff emb ι y_ι]
  constructor
  · rintro ⟨x, hx, hxeq⟩
    have hxy : x = y_ι default := f.injective hxeq
    exact hxy ▸ hx
  · intro h
    exact ⟨y_ι default, h, rfl⟩

/-! ### Incidence variety `I ⟶ G°` via relative gluing -/

/-- Pullback of `bpfChartImage emb ι` inside `G° = (basePointFreeOpen emb).toScheme`. -/
def chartOpenBpf {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)) :
    (basePointFreeOpen emb).toScheme.Opens :=
  (basePointFreeOpen emb).ι ⁻¹ᵁ bpfChartImage emb ι

/-- Opens of `G°` lying inside at least one standard chart `chartOpenBpf emb ι`. -/
abbrev IncidenceChart {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) : Type u :=
  { U : (basePointFreeOpen emb).toScheme.Opens // ∃ ι, U ≤ chartOpenBpf emb ι }

namespace IncidenceChart

/-- Chosen chart index containing `U : IncidenceChart emb`. -/
def idx {k : Type u} [Field k] {r : ℕ} {emb : NonDegenerateCurveEmbedding k r}
    (U : IncidenceChart emb) : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1) :=
  Classical.choose U.2

theorem le_chartOpenBpf {k : Type u} [Field k] {r : ℕ} {emb : NonDegenerateCurveEmbedding k r}
    (U : IncidenceChart emb) : U.1 ≤ chartOpenBpf emb U.idx :=
  Classical.choose_spec U.2

set_option backward.isDefEq.respectTransparency false in
/-- Factoring `U.1 ⟶ G` through the affine chart `𝔸(ChartIndex U.idx; Spec k)`. -/
def toChart {k : Type u} [Field k] {r : ℕ} {emb : NonDegenerateCurveEmbedding k r}
    (U : IncidenceChart emb) :
    U.1.toScheme ⟶ 𝔸(ChartIndex.{u} U.idx; Spec (.of k)) :=
  IsOpenImmersion.lift (grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) U.idx)
    (U.1.ι ≫ (basePointFreeOpen emb).ι) (by
      rintro _ ⟨x, rfl⟩
      have hx : (basePointFreeOpen emb).ι (U.1.ι x) ∈ bpfChartImage emb U.idx :=
        U.le_chartOpenBpf x.2
      obtain ⟨z, _, hzx⟩ := hx
      exact ⟨z, hzx⟩)

@[reassoc (attr := simp)]
theorem toChart_comp_chartOver {k : Type u} [Field k] {r : ℕ}
    {emb : NonDegenerateCurveEmbedding k r} (U : IncidenceChart emb) :
    U.toChart ≫ grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) U.idx =
      U.1.ι ≫ (basePointFreeOpen emb).ι :=
  IsOpenImmersion.lift_fac _ _ _

/-- Factoring `U.1 ⟶ G` to the integral Grassmannian chart domain. -/
def toChartDomain {k : Type u} [Field k] {r : ℕ} {emb : NonDegenerateCurveEmbedding k r}
    (U : IncidenceChart emb) :
    U.1.toScheme ⟶ grassmannianChartDomain (r - 1) (r + 1) U.idx :=
  U.toChart ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} U.idx) (Spec (.of k))

theorem toChartDomain_comp_chart {k : Type u} [Field k] {r : ℕ}
    {emb : NonDegenerateCurveEmbedding k r} (U : IncidenceChart emb) :
    U.toChartDomain ≫ Grassmannian.chart (r - 1) (r + 1) U.idx =
      U.1.ι ≫ (basePointFreeOpen emb).ι ≫
        schemeOver.toIntegral (r - 1) (r + 1) (Spec (.of k)) := by
  dsimp [toChartDomain]
  rw [Category.assoc, ← grassmannianChartOver_toIntegral, ← Category.assoc,
    toChart_comp_chartOver, Category.assoc]

end IncidenceChart

/-- The locally directed open cover of `G°` by `IncidenceChart emb`. -/
abbrev incidenceBaseCover {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    (basePointFreeOpen emb).toScheme.OpenCover where
  I₀ := IncidenceChart emb
  X U := U.1.toScheme
  f U := U.1.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    have hx : (basePointFreeOpen emb).ι x ∈ basePointFreeOpen emb := x.2
    dsimp only [basePointFreeOpen] at hx
    rw [TopologicalSpace.Opens.mem_iSup] at hx
    obtain ⟨ι, hι⟩ := hx
    let U : IncidenceChart emb := ⟨chartOpenBpf emb ι, ⟨ι, le_rfl⟩⟩
    exact ⟨U, ⟨x, hι⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
instance incidenceBaseCover_locallyDirected {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    (incidenceBaseCover emb).LocallyDirected where
  trans h := (basePointFreeOpen emb).toScheme.homOfLE (leOfHom h)
  trans_id _ := by simp
  trans_comp _ _ := by simp
  w _ := by simp
  directed {a b} z := by
    let x := (pullback.fst a.1.ι b.1.ι z).val
    have ha : x ∈ a.1 := (pullback.fst a.1.ι b.1.ι z).property
    have he : x = (pullback.snd a.1.ι b.1.ι z).val :=
      congrArg (fun k : pullback a.1.ι b.1.ι ⟶ (basePointFreeOpen emb).toScheme => k z)
        pullback.condition
    have hb : x ∈ b.1 := he ▸ (pullback.snd a.1.ι b.1.ι z).property
    let c : IncidenceChart emb := ⟨a.1 ⊓ b.1, let ⟨ι, hι⟩ := a.2; ⟨ι, inf_le_left.trans hι⟩⟩
    let y : ↥((incidenceBaseCover emb).X c) := ⟨x, ha, hb⟩
    refine ⟨c, homOfLE (inf_le_left : c.1 ≤ a.1), homOfLE (inf_le_right : c.1 ≤ b.1), y, ?_⟩
    apply (pullback.fst a.1.ι b.1.ι).injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    exact Subtype.ext (Scheme.homOfLE_apply _ y)

/-- Transition `2 × 2` matrix on `U.1` for an inclusion `h : U ⟶ V` in `IncidenceChart emb`. -/
def incidenceTransition {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) {U V : IncidenceChart emb} (h : U ⟶ V) :
    Matrix (Fin 2) (Fin 2) Γ(U.1.toScheme, ⊤) :=
  transitionMatrix2 emb.one_le_rank V.idx U.idx
    ((basePointFreeOpen emb).toScheme.homOfLE (leOfHom h) ≫ V.toChartDomain)

theorem incidenceTransition_spec {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) {U V : IncidenceChart emb} (h : U ⟶ V) :
    IsUnit (incidenceTransition emb h).det ∧
      chartMatrix2 emb.one_le_rank V.idx
          ((basePointFreeOpen emb).toScheme.homOfLE (leOfHom h) ≫ V.toChartDomain) =
        incidenceTransition emb h * chartMatrix2 emb.one_le_rank U.idx U.toChartDomain := by
  refine transitionMatrix2_spec emb.one_le_rank _ _ ?_
  rw [Category.assoc, V.toChartDomain_comp_chart, ← Category.assoc, Scheme.homOfLE_ι,
    U.toChartDomain_comp_chart]

theorem incidenceTransition_isUnit {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) {U V : IncidenceChart emb} (h : U ⟶ V) :
    IsUnit (incidenceTransition emb h).det :=
  (incidenceTransition_spec emb h).1

theorem incidenceTransition_id {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (U : IncidenceChart emb) :
    incidenceTransition emb (𝟙 U) = 1 := by
  dsimp [incidenceTransition]
  rw [show (basePointFreeOpen emb).toScheme.homOfLE (leOfHom (𝟙 U)) = 𝟙 U.1.toScheme by simp,
    Category.id_comp]
  exact chartMatrix2_self emb.one_le_rank U.idx U.toChartDomain

theorem incidenceTransition_comp {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) {U V W : IncidenceChart emb}
    (h₁ : U ⟶ V) (h₂ : V ⟶ W) :
    incidenceTransition emb (h₁ ≫ h₂) =
      (incidenceTransition emb h₂).map
          (((basePointFreeOpen emb).toScheme.homOfLE (leOfHom h₁)).appTop.hom) *
        incidenceTransition emb h₁ := by
  let u₁ := (basePointFreeOpen emb).toScheme.homOfLE (leOfHom h₁)
  let u₂ := (basePointFreeOpen emb).toScheme.homOfLE (leOfHom h₂)
  have hu₁₂ : (basePointFreeOpen emb).toScheme.homOfLE (leOfHom (h₁ ≫ h₂)) = u₁ ≫ u₂ := by
    simp [u₁, u₂]
  have hmap : (incidenceTransition emb h₂).map u₁.appTop.hom =
      transitionMatrix2 emb.one_le_rank W.idx V.idx (u₁ ≫ (u₂ ≫ W.toChartDomain)) :=
    (transitionMatrix2_map emb.one_le_rank W.idx V.idx u₁ (u₂ ≫ W.toChartDomain)).symm
  rw [hmap]
  dsimp [incidenceTransition]
  rw [hu₁₂, Category.assoc]
  refine transitionMatrix2_mul_cocycle emb.one_le_rank _ _ U.toChartDomain ?_ ?_
  · rw [← Category.assoc u₁ u₂, ← hu₁₂, Category.assoc _ W.toChartDomain, W.toChartDomain_comp_chart,
      ← Category.assoc, Scheme.homOfLE_ι, Category.assoc u₁,
      V.toChartDomain_comp_chart, ← Category.assoc u₁ V.1.ι, Scheme.homOfLE_ι]
  · rw [Category.assoc, V.toChartDomain_comp_chart, ← Category.assoc, Scheme.homOfLE_ι,
      U.toChartDomain_comp_chart]

/-- Functor `IncidenceChart emb ⥤ Scheme` assigning `ℙ¹_U` to each open `U` and gluing along
`gl2Hom (incidenceTransition emb h)`. -/
def incidenceFunctor {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    IncidenceChart emb ⥤ Scheme.{u} where
  obj U := projectiveSpaceOver 1 U.1.toScheme
  map {U V} h :=
    gl2Hom (incidenceTransition emb h) (incidenceTransition_isUnit emb h) ≫
      projectiveSpaceBaseMap 1 ((basePointFreeOpen emb).toScheme.homOfLE (leOfHom h))
  map_id U := by
    have hT : gl2Hom (incidenceTransition emb (𝟙 U)) (incidenceTransition_isUnit emb (𝟙 U)) =
        𝟙 (projectiveSpaceOver 1 U.1.toScheme) := by
      have h1 := gl2Hom_one U.1.toScheme
      convert h1 using 2
      exact incidenceTransition_id emb U
    have hB : projectiveSpaceBaseMap 1
          ((basePointFreeOpen emb).toScheme.homOfLE (leOfHom (𝟙 U))) =
        𝟙 (projectiveSpaceOver 1 U.1.toScheme) := by
      rw [show (basePointFreeOpen emb).toScheme.homOfLE (leOfHom (𝟙 U)) = 𝟙 U.1.toScheme by simp]
      exact projectiveSpaceBaseMap_id 1 U.1.toScheme
    rw [hT, hB, Category.id_comp]
  map_comp {U V W} h₁ h₂ := by
    let u₁ := (basePointFreeOpen emb).toScheme.homOfLE (leOfHom h₁)
    let u₂ := (basePointFreeOpen emb).toScheme.homOfLE (leOfHom h₂)
    have hbase := gl2Hom_baseMap u₁ (incidenceTransition emb h₂) (incidenceTransition_isUnit emb h₂)
    rw [Category.assoc, ← Category.assoc (projectiveSpaceBaseMap 1 u₁), ← hbase,
      Category.assoc, ← Category.assoc (gl2Hom (incidenceTransition emb h₁) _), gl2Hom_mul,
      ← projectiveSpaceBaseMap_comp]
    have hcomp_T :
        gl2Hom
            ((incidenceTransition emb h₂).map u₁.appTop.hom * incidenceTransition emb h₁)
            (by
              rw [Matrix.det_mul]
              refine IsUnit.mul ?_ (incidenceTransition_isUnit emb h₁)
              change IsUnit (u₁.appTop.hom.mapMatrix (incidenceTransition emb h₂)).det
              rw [← RingHom.map_det]
              exact (incidenceTransition_isUnit emb h₂).map _) =
          gl2Hom (incidenceTransition emb (h₁ ≫ h₂)) (incidenceTransition_isUnit emb (h₁ ≫ h₂)) := by
      congr 1
      exact (incidenceTransition_comp emb h₁ h₂).symm
    have hcomp_B :
        projectiveSpaceBaseMap 1 (u₁ ≫ u₂) =
          projectiveSpaceBaseMap 1 ((basePointFreeOpen emb).toScheme.homOfLE (leOfHom (h₁ ≫ h₂))) := by
      congr 1
      simp [u₁, u₂]
    rw [hcomp_T, hcomp_B]

set_option backward.isDefEq.respectTransparency false in
/-- Relative gluing datum for the incidence `ℙ¹`-bundle `I ⟶ G°`. -/
def incidenceGluingData {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    (incidenceBaseCover emb).RelativeGluingData where
  functor := incidenceFunctor emb
  natTrans :=
    { app U := (projectiveSpaceOver 1 U.1.toScheme ↘ U.1.toScheme)
      naturality U V h := by
        dsimp [incidenceFunctor, Scheme.Cover.functorOfLocallyDirected]
        rw [Category.assoc, projectiveSpaceBaseMap_fst, ← Category.assoc, gl2Hom_over]
        rfl }
  equifibered {U V} h := by
    let u := (basePointFreeOpen emb).toScheme.homOfLE (leOfHom h)
    let T := incidenceTransition emb h
    have hT := incidenceTransition_isUnit emb h
    obtain ⟨T_inv, hT_inv⟩ := ((Matrix.isUnit_iff_isUnit_det T).mpr hT).exists_left_inv
    have hT_inv_det : IsUnit T_inv.det := by
      have h1 := congrArg Matrix.det hT_inv
      rw [Matrix.det_mul, Matrix.det_one] at h1
      exact isUnit_iff_exists_inv.mpr ⟨_, h1⟩
    have hT_inv_right : T * T_inv = 1 := by
      obtain ⟨R, hR⟩ := ((Matrix.isUnit_iff_isUnit_det T).mpr hT).exists_right_inv
      have hEq : T_inv = R := by
        calc T_inv = T_inv * (T * R) := by rw [hR, Matrix.mul_one]
        _ = (T_inv * T) * R := (Matrix.mul_assoc _ _ _).symm
        _ = R := by rw [hT_inv, Matrix.one_mul]
      rw [hEq, hR]
    let eT : projectiveSpaceOver 1 U.1.toScheme ≅ projectiveSpaceOver 1 U.1.toScheme :=
      { hom := gl2Hom T hT
        inv := gl2Hom T_inv hT_inv_det
        hom_inv_id := by
          rw [gl2Hom_mul]
          have h1 := gl2Hom_one U.1.toScheme
          convert h1 using 2
        inv_hom_id := by
          rw [gl2Hom_mul]
          have h1 := gl2Hom_one U.1.toScheme
          convert h1 using 2 }
    have hpb := isPullback_projectiveSpaceBaseMap 1 u
    have heq : (incidenceFunctor emb).map h = eT.hom ≫ projectiveSpaceBaseMap 1 u := rfl
    rw [heq]
    refine IsPullback.of_iso hpb eT.symm
      (Iso.refl ((incidenceFunctor emb).obj V))
      (Iso.refl ((incidenceBaseCover emb).functorOfLocallyDirected.obj U))
      (Iso.refl ((incidenceBaseCover emb).functorOfLocallyDirected.obj V))
      (by
        dsimp [incidenceFunctor]
        rw [Category.comp_id, ← Category.assoc, eT.inv_hom_id,
          Category.id_comp])
      (by
        dsimp [Scheme.Cover.functorOfLocallyDirected, eT]
        rw [Category.comp_id, gl2Hom_over])
      (by dsimp [incidenceFunctor, Scheme.Cover.functorOfLocallyDirected]; simp) (by rfl)

instance incidenceGluingData_isLocallyDirected {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    ((incidenceGluingData emb).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

instance incidenceGluingData_hasColimit {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    HasColimit (incidenceGluingData emb).functor :=
  inferInstance

/-- The incidence variety `I` over `G°`. -/
def incidenceVariety {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) : Scheme.{u} :=
  (incidenceGluingData emb).glued

/-- The structure morphism `I ⟶ G°`. -/
def incidenceToBase {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    incidenceVariety emb ⟶ (basePointFreeOpen emb).toScheme :=
  (incidenceGluingData emb).toBase

set_option backward.isDefEq.respectTransparency false in
/-- Each fibre `I_s` of `I ⟶ G°` over a field-valued point `Spec K ⟶ G°` is isomorphic to `ℙ¹_K`. -/
theorem incidenceToBase_pullback_iso_projectiveLine {k K : Type u} [Field k] [Field K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme) :
    ∃ e : Limits.pullback (incidenceToBase emb) q ≅ projectiveSpaceOver 1 (Spec (.of K)),
      e.hom ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) = pullback.snd _ _ := by
  obtain ⟨U, x, hx⟩ := (incidenceBaseCover emb).exists_eq (q default)
  have hrange : Set.range q.base ⊆ Set.range U.1.ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default, ← hx]
    exact ⟨x, rfl⟩
  let qU : Spec (.of K) ⟶ U.1.toScheme := IsOpenImmersion.lift U.1.ι q hrange
  have hqU : qU ≫ U.1.ι = q := IsOpenImmersion.lift_fac U.1.ι q hrange
  have hpb1 := (incidenceGluingData emb).isPullback_natTrans_ι_toBase U
  have hpb2 := isPullback_projectiveSpaceBaseMap 1 qU
  have hpb1' : IsPullback (colimit.ι (incidenceGluingData emb).functor U)
      (projectiveSpaceOver 1 U.1.toScheme ↘ U.1.toScheme)
      (incidenceToBase emb) U.1.ι :=
    hpb1.flip
  -- Combine `hpb1'` and `hpb2` via pullback pasting!
  have hpb : IsPullback
      (projectiveSpaceBaseMap 1 qU ≫ colimit.ι (incidenceGluingData emb).functor U)
      (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K))
      (incidenceToBase emb) q := by
    rw [← hqU]
    exact hpb2.paste_horiz hpb1'
  refine ⟨hpb.isoPullback.symm, ?_⟩
  exact hpb.isoPullback_inv_snd

set_option backward.isDefEq.respectTransparency false in
/-- The incidence variety packaged as a `RelativeSmoothCurve G°`. -/
def incidenceCurve {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    RelativeSmoothCurve (basePointFreeOpen emb).toScheme where
  toScheme := incidenceVariety emb
  str := incidenceToBase emb
  smoothRelDim := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @SmoothOfRelativeDimension 1)
      (incidenceBaseCover emb)]
    intro U
    have hPB := (incidenceGluingData emb).isPullback_natTrans_ι_toBase U
    let _ : HasPullback (incidenceToBase emb) ((incidenceBaseCover emb).f U) := hPB.flip.hasPullback
    rw [Scheme.Cover.pullbackHom]
    let e : CategoryTheory.Arrow.mk (pullback.snd (incidenceToBase emb)
          ((incidenceBaseCover emb).f U)) ≅
        CategoryTheory.Arrow.mk ((incidenceGluingData emb).natTrans.app U) :=
      CategoryTheory.Arrow.isoMk hPB.flip.isoPullback.symm (Iso.refl _)
        (hPB.flip.isoPullback_inv_snd.trans (Category.comp_id _).symm)
    rw [MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension 1) e]
    exact projectiveSpaceOver.smoothOfRelativeDimension 1 U.1.toScheme
  proper := by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) (incidenceBaseCover emb)]
    intro U
    have hPB := (incidenceGluingData emb).isPullback_natTrans_ι_toBase U
    let _ : HasPullback (incidenceToBase emb) ((incidenceBaseCover emb).f U) := hPB.flip.hasPullback
    rw [Scheme.Cover.pullbackHom]
    let e : CategoryTheory.Arrow.mk (pullback.snd (incidenceToBase emb)
          ((incidenceBaseCover emb).f U)) ≅
        CategoryTheory.Arrow.mk ((incidenceGluingData emb).natTrans.app U) :=
      CategoryTheory.Arrow.isoMk hPB.flip.isoPullback.symm (Iso.refl _)
        (hPB.flip.isoPullback_inv_snd.trans (Category.comp_id _).symm)
    rw [MorphismProperty.arrow_mk_iso_iff (@IsProper) e]
    exact isProper_projectiveSpaceOver 1 U.1.toScheme
  geometricallyConnected := by
    rw [GeometricallyConnected.eq_geometrically,
      geometrically_iff_of_isClosedUnderIsomorphisms]
    intro K _ y
    obtain ⟨e, _⟩ := incidenceToBase_pullback_iso_projectiveLine emb y
    have hc : ConnectedSpace (projectiveSpaceOver 1 (Spec (.of K))) := by
      have _ : IsIntegral (projectiveSpaceOver 1 (Spec (.of K))) := isIntegral_projectiveSpace_one K
      infer_instance
    exact e.hom.homeomorph.connectedSpace_iff.mpr hc

/-! ### Universal projection `p : C ×_k G° ⟶ I` and `RelativeCurveCover` -/

/-- Base morphism `G° ⟶ Spec k`. -/
def basePointFreeOver {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    (basePointFreeOpen emb).toScheme ⟶ Spec (.of k) :=
  (basePointFreeOpen emb).ι ≫ (schemeOver.over (r - 1) (r + 1) (Spec (.of k))).hom

/-- The trivial curve family `C ×_k G° ⟶ G°` over `G°`. -/
def curveFamily {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    RelativeSmoothCurve (basePointFreeOpen emb).toScheme where
  toScheme := Limits.pullback (basePointFreeOver emb) emb.curve.str
  str := pullback.fst (basePointFreeOver emb) emb.curve.str
  smoothRelDim :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback (basePointFreeOver emb) emb.curve.str).flip
      emb.curve.smoothRelDim
  proper :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback (basePointFreeOver emb) emb.curve.str).flip
      emb.curve.proper
  geometricallyConnected :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @GeometricallyConnected)
      (IsPullback.of_hasPullback (basePointFreeOver emb) emb.curve.str).flip
      emb.curve.geometricallyConnected

set_option backward.isDefEq.respectTransparency false in
/-- A `T`-valued point of `𝔸(ChartIndex ι; Spec k)` landing inside `chartBpfOpen emb ι` yields
generating sections on `C ×_k T`. -/
theorem generatesStalks_of_mem_chartBpfOpen {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    {T : Scheme.{u}} (y_ι : T ⟶ 𝔸(ChartIndex.{u} ι; Spec (.of k)))
    (hy : ∀ t : T, y_ι.base t ∈ chartBpfOpen emb ι) :
    let strT := y_ι ≫ (𝔸(ChartIndex.{u} ι; Spec (.of k)) ↘ Spec (.of k))
    let C_T := Limits.pullback strT emb.curve.str
    let pT : C_T ⟶ T := pullback.fst _ _
    let pC : C_T ⟶ emb.curve.toScheme := pullback.snd _ _
    let M := chartMatrix2 emb.one_le_rank ι
      (y_ι ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) (Spec (.of k)))
    GeneratesStalks (fun a => ∑ j : Fin (r + 1),
      pT.appTop (M a j) • pullbackGlobalSections pC emb.bundle (emb.sections j)) := by
  let S := 𝔸(ChartIndex.{u} ι; Spec (.of k))
  let strT := y_ι ≫ (S ↘ Spec (.of k))
  let C_T := Limits.pullback strT emb.curve.str
  let pT : C_T ⟶ T := pullback.fst _ _
  let pC : C_T ⟶ emb.curve.toScheme := pullback.snd _ _
  let X_ι := Limits.pullback (S ↘ Spec (.of k)) emb.curve.str
  let pS : X_ι ⟶ S := pullback.fst _ _
  let pC_ι : X_ι ⟶ emb.curve.toScheme := pullback.snd _ _
  let qC : C_T ⟶ X_ι := pullback.lift (pT ≫ y_ι) pC (by rw [Category.assoc, pullback.condition])
  have hqC_pS : qC ≫ pS = pT ≫ y_ι := pullback.lift_fst _ _ _
  have hqC_pC : qC ≫ pC_ι = pC := pullback.lift_snd _ _ _
  let L_X := (Scheme.Modules.pullback pC_ι).obj emb.bundle
  let L_T := (Scheme.Modules.pullback pC).obj emb.bundle
  let _ : IsInvertibleModule X_ι L_X := inferInstance
  let _ : IsInvertibleModule C_T L_T := inferInstance
  let c₀ := AffineSpace.toSpecMvPoly (ChartIndex.{u} ι) (Spec (.of k))
  let M₀ := chartMatrix2 emb.one_le_rank ι c₀
  let M := chartMatrix2 emb.one_le_rank ι (y_ι ≫ c₀)
  have ha_eq : ∀ a j, pT.appTop (M a j) = qC.appTop (pS.appTop (M₀ a j)) := fun a j => by
    have hM := chartMatrix2_map emb.one_le_rank ι y_ι c₀
    change pT.appTop (M a j) = _
    rw [show M = M₀.map y_ι.appTop.hom from hM]
    change (y_ι.appTop ≫ pT.appTop) (M₀ a j) = (pS.appTop ≫ qC.appTop) (M₀ a j)
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hqC_pS]
  have hnv_eq : ∀ a : Fin 2,
      nvOpen L_T (∑ j : Fin (r + 1), pT.appTop (M a j) •
        pullbackGlobalSections pC emb.bundle (emb.sections j)) =
        qC ⁻¹ᵁ nvOpen L_X (chartTautologicalSections emb ι a) := fun a => by
    rw [← Stacks.RatioPullback.nvOpen_pullbackGlobalSections qC L_X
      (chartTautologicalSections emb ι a)]
    exact (nvOpen_pullback_linearComb_eq qC pC_ι pC hqC_pC emb.sections emb.generates
      (fun a' j => pS.appTop (M₀ a' j)) (fun a' j => pT.appTop (M a' j)) ha_eq a).symm
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun w => ?_
  have hnot_Z : pS.base (qC.base w) ∈ (chartBpfOpen emb ι : Set S) := by
    have heq : pS.base (qC.base w) = y_ι.base (pT.base w) :=
      congrArg (fun f : C_T ⟶ S => f w) hqC_pS
    rw [heq]
    exact hy (pT.base w)
  have hcov_X : qC.base w ∈ (nvOpen L_X (chartTautologicalSections emb ι 0) : Set X_ι) ∨
      qC.base w ∈ (nvOpen L_X (chartTautologicalSections emb ι 1) : Set X_ι) := by
    by_contra hcon
    simp only [not_or] at hcon
    exact hnot_Z ⟨qC.base w, ⟨hcon.1, hcon.2⟩, rfl⟩
  rcases hcov_X with h0 | h1
  · exact ⟨0, (hnv_eq 0).ge h0⟩
  · exact ⟨1, (hnv_eq 1).ge h1⟩

/-- The curve family `C ×_k U` over `U : IncidenceChart emb`. -/
abbrev chartCurve {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (U : IncidenceChart emb) : Scheme.{u} :=
  Limits.pullback (U.1.ι ≫ basePointFreeOver emb) emb.curve.str

/-- The canonical pair of generating global sections on `chartCurve emb U`. -/
def chartCurveSections {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (U : IncidenceChart emb) :
    Fin 2 → Γ((Scheme.Modules.pullback
      (pullback.snd (U.1.ι ≫ basePointFreeOver emb) emb.curve.str)).obj emb.bundle, ⊤) :=
  let pU : chartCurve emb U ⟶ U.1.toScheme := pullback.fst _ _
  let pC : chartCurve emb U ⟶ emb.curve.toScheme := pullback.snd _ _
  let M := chartMatrix2 emb.one_le_rank U.idx U.toChartDomain
  fun a => ∑ j : Fin (r + 1), pU.appTop (M a j) • pullbackGlobalSections pC emb.bundle (emb.sections j)

theorem chartCurveSections_generates {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (U : IncidenceChart emb) :
    GeneratesStalks (chartCurveSections emb U) := by
  have hstr : U.toChart ≫ (𝔸(ChartIndex.{u} U.idx; Spec (.of k)) ↘ Spec (.of k)) =
      U.1.ι ≫ basePointFreeOver emb := by
    rw [← grassmannianChartOver_over (r - 1) (r + 1) (Spec (.of k)) U.idx, ← Category.assoc,
      U.toChart_comp_chartOver, Category.assoc]
    rfl
  have hmem : ∀ t : U.1.toScheme, U.toChart.base t ∈ chartBpfOpen emb U.idx := by
    intro t
    have hx : (basePointFreeOpen emb).ι (U.1.ι t) ∈ bpfChartImage emb U.idx :=
      U.le_chartOpenBpf t.2
    obtain ⟨z, hz, hzx⟩ := hx
    have hzx' : (grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) U.idx) (U.toChart t) =
        (grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) U.idx) z := by
      change (U.toChart ≫ grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) U.idx) t = _
      rw [U.toChart_comp_chartOver]
      exact hzx.symm
    have heq := (grassmannianChartOver (r - 1) (r + 1) (Spec (.of k)) U.idx).injective hzx'
    simpa [heq] using hz
  have hgen := generatesStalks_of_mem_chartBpfOpen emb U.idx U.toChart hmem
  have hgen' : GeneratesStalks (fun a => ∑ j, (pullback.fst (U.toChart ≫
      (𝔸(ChartIndex.{u} U.idx; Spec (.of k)) ↘ Spec (.of k))) emb.curve.str).appTop
        (chartMatrix2 emb.one_le_rank U.idx
          (U.toChart ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} U.idx) (Spec (.of k))) a j) •
      pullbackGlobalSections (pullback.snd (U.toChart ≫
        (𝔸(ChartIndex.{u} U.idx; Spec (.of k)) ↘ Spec (.of k))) emb.curve.str)
        emb.bundle (emb.sections j)) := hgen
  dsimp only [chartCurveSections, IncidenceChart.toChartDomain]
  exact (generatesStalks_pullback_congrHom emb hstr
    (chartMatrix2 emb.one_le_rank U.idx
      (U.toChart ≫ AffineSpace.toSpecMvPoly (ChartIndex.{u} U.idx) (Spec (.of k))))).mp hgen'

/-- Chartwise projection `chartCurve emb U ⟶ ℙ¹_U`. -/
def chartCurveProj {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (U : IncidenceChart emb) :
    chartCurve emb U ⟶ projectiveSpaceOver 1 U.1.toScheme :=
  toProjectiveSpaceOver (chartCurveSections emb U) (chartCurveSections_generates emb U)
    (pullback.fst (U.1.ι ≫ basePointFreeOver emb) emb.curve.str)

/-- Restriction `chartCurve emb U ⟶ chartCurve emb V` for `h : U ⟶ V`. -/
def chartCurveMap {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) {U V : IncidenceChart emb} (h : U ⟶ V) :
    chartCurve emb U ⟶ chartCurve emb V :=
  pullback.map (U.1.ι ≫ basePointFreeOver emb) emb.curve.str
    (V.1.ι ≫ basePointFreeOver emb) emb.curve.str
    ((basePointFreeOpen emb).toScheme.homOfLE (leOfHom h)) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← Category.assoc, Scheme.homOfLE_ι]) (by simp)

set_option backward.isDefEq.respectTransparency false in
theorem chartCurveProj_naturality {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) {U V : IncidenceChart emb} (h : U ⟶ V) :
    chartCurveProj emb U ≫ (incidenceFunctor emb).map h =
      chartCurveMap emb h ≫ chartCurveProj emb V := by
  let u := (basePointFreeOpen emb).toScheme.homOfLE (leOfHom h)
  let pU : chartCurve emb U ⟶ U.1.toScheme := pullback.fst _ _
  let pC_U : chartCurve emb U ⟶ emb.curve.toScheme := pullback.snd _ _
  let pV : chartCurve emb V ⟶ V.1.toScheme := pullback.fst _ _
  let pC_V : chartCurve emb V ⟶ emb.curve.toScheme := pullback.snd _ _
  let L_U := (Scheme.Modules.pullback pC_U).obj emb.bundle
  let L_V := (Scheme.Modules.pullback pC_V).obj emb.bundle
  let _ : IsInvertibleModule (chartCurve emb U) L_U := inferInstance
  let _ : IsInvertibleModule (chartCurve emb V) L_V := inferInstance
  let T := incidenceTransition emb h
  have hT := incidenceTransition_isUnit emb h
  let hT_mul := (incidenceTransition_spec emb h).2
  apply pullback.hom_ext
  · have hL : (chartCurveProj emb U ≫ (incidenceFunctor emb).map h) ≫
        (projectiveSpaceOver 1 V.1.toScheme ↘ V.1.toScheme) = pU ≫ u := by
      dsimp only [incidenceFunctor]
      rw [Category.assoc, Category.assoc, projectiveSpaceBaseMap_fst,
        ← Category.assoc (gl2Hom T hT), gl2Hom_over]
      have hpU : chartCurveProj emb U ≫ (projectiveSpaceOver 1 U.1.toScheme ↘ U.1.toScheme) = pU :=
        toProjectiveSpaceOver_fst _ _ _
      rw [← Category.assoc, hpU]
    have hR : (chartCurveMap emb h ≫ chartCurveProj emb V) ≫
        (projectiveSpaceOver 1 V.1.toScheme ↘ V.1.toScheme) = pU ≫ u := by
      rw [Category.assoc]
      have hpV : chartCurveProj emb V ≫ (projectiveSpaceOver 1 V.1.toScheme ↘ V.1.toScheme) = pV :=
        toProjectiveSpaceOver_fst _ _ _
      rw [hpV]
      exact pullback.lift_fst _ _ _
    exact hL.trans hR.symm
  · change (chartCurveProj emb U ≫ gl2Hom T hT ≫ projectiveSpaceBaseMap 1 u) ≫
        projectiveSpaceOver.toIntegralAtUniverse 1 V.1.toScheme =
      (chartCurveMap emb h ≫ chartCurveProj emb V) ≫
        projectiveSpaceOver.toIntegralAtUniverse 1 V.1.toScheme
    rw [Category.assoc, Category.assoc, projectiveSpaceBaseMap_snd,
      ← Category.assoc (chartCurveProj emb U), chartCurveProj,
      toProjectiveSpaceOver_comp_gl2Hom pU _ _ T hT, toProjectiveSpaceOver_snd,
      Category.assoc, chartCurveProj, toProjectiveSpaceOver_snd]
    -- Compare the two maps `chartCurve emb U ⟶ ℙ¹_ℤ` via `pointsOfHom` and `crossMultiplies_pullback_linearComb`.
    let σ_U' := fun a => ∑ b, pU.appTop (T a b) • chartCurveSections emb U b
    have hσ_U' : σ_U' = fun a => ∑ j : Fin (r + 1),
        pU.appTop (chartMatrix2 emb.one_le_rank V.idx (u ≫ V.toChartDomain) a j) •
          pullbackGlobalSections pC_U emb.bundle (emb.sections j) := by
      funext a
      dsimp [σ_U', chartCurveSections]
      have hexp : ∀ b, pU.appTop (T a b) • ∑ j, pU.appTop (chartMatrix2 emb.one_le_rank U.idx
            U.toChartDomain b j) • pullbackGlobalSections pC_U emb.bundle (emb.sections j) =
          ∑ j, pU.appTop (T a b * chartMatrix2 emb.one_le_rank U.idx U.toChartDomain b j) •
            pullbackGlobalSections pC_U emb.bundle (emb.sections j) := fun b => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, map_mul]
      rw [Finset.sum_congr rfl fun b _ => hexp b, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hEntry : (T * chartMatrix2 emb.one_le_rank U.idx U.toChartDomain) a j =
          chartMatrix2 emb.one_le_rank V.idx (u ≫ V.toChartDomain) a j :=
        congrFun (congrFun hT_mul.symm a) j
      rw [← Finset.sum_smul, ← map_sum, ← Matrix.mul_apply, hEntry]
    let gV := toProjectiveSpaceAtUniverse (chartCurveSections emb V)
      (chartCurveSections_generates emb V)
    let t_V : GeneratingTuple (chartCurve emb V) 1 :=
      ⟨L_V, inferInstance, chartCurveSections emb V, chartCurveSections_generates emb V⟩
    have hpb_comp : chartCurveMap emb h ≫ gV =
        toProjectiveSpaceAtUniverse (pullbackTuple (chartCurveMap emb h) t_V).coord
          (pullbackTuple (chartCurveMap emb h) t_V).generates :=
      comp_toProjectiveSpaceAtUniverse (chartCurveMap emb h) t_V
    rw [hpb_comp]
    have hcross := crossMultiplies_pullback_linearComb (chartCurveMap emb h) pC_V pC_U
      (by simp [chartCurveMap, pC_V, pC_U]) emb.sections emb.generates
      (fun a j => pV.appTop (chartMatrix2 emb.one_le_rank V.idx V.toChartDomain a j))
      (fun a j => pU.appTop (chartMatrix2 emb.one_le_rank V.idx (u ≫ V.toChartDomain) a j))
      (fun a j => by
        have hentry := congrFun (congrFun (chartMatrix2_map emb.one_le_rank V.idx u V.toChartDomain) a) j
        dsimp only [Matrix.map_apply] at hentry
        rw [hentry]
        have hsq : chartCurveMap emb h ≫ pV = pU ≫ u := pullback.lift_fst _ _ _
        have hring : pV.appTop ≫ (chartCurveMap emb h).appTop = u.appTop ≫ pU.appTop := by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hsq]
        exact (congrArg (fun φ : Γ(V.1.toScheme, ⊤) ⟶ Γ(chartCurve emb U, ⊤) =>
          φ (chartMatrix2 emb.one_le_rank V.idx V.toChartDomain a j)) hring).symm)
    have hσ_eq : (fun a => ∑ j, pU.appTop (chartMatrix2 emb.one_le_rank V.idx
        (u ≫ V.toChartDomain) a j) • pullbackGlobalSections pC_U emb.bundle (emb.sections j)) =
        σ_U' := hσ_U'.symm
    have hgen_U' : GeneratesStalks σ_U' :=
      generatesStalks_matrixMul pU T hT (chartCurveSections_generates emb U)
    have hgen_U'' : GeneratesStalks (fun a => ∑ j, pU.appTop (chartMatrix2 emb.one_le_rank V.idx
        (u ≫ V.toChartDomain) a j) • pullbackGlobalSections pC_U emb.bundle (emb.sections j)) :=
      hσ_eq ▸ hgen_U'
    have hcross' := hcross.symm
    have heq1 := toProjectiveSpaceAtUniverse_eq_of_crossMultiplies hgen_U''
      (pullbackTuple (chartCurveMap emb h) t_V).generates hcross'
    have hcongr : ∀ {s₁ s₂ : Fin 2 → Γ((Scheme.Modules.pullback pC_U).obj emb.bundle, ⊤)}
        (hs : s₁ = s₂) (h₁ : GeneratesStalks s₁) (h₂ : GeneratesStalks s₂),
        toProjectiveSpaceAtUniverse s₁ h₁ = toProjectiveSpaceAtUniverse s₂ h₂ := by
      rintro s₁ _ rfl h₁ h₂
      rfl
    have heq2 := hcongr hσ_eq hgen_U'' hgen_U'
    exact heq2.symm.trans heq1

set_option backward.isDefEq.respectTransparency false in
/-- The chartwise `𝒰.X U ≅ chartCurve emb U` isomorphism for `universalProjection`. -/
def universalChartIso {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (U : IncidenceChart emb) :
    ((incidenceBaseCover emb).pullback₁ (curveFamily emb).str).X U ≅ chartCurve emb U where
  hom := pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.snd _ _)
    (by
      dsimp only [Precoverage.ZeroHypercover.pullback₁, PreZeroHypercover.pullback₁,
        incidenceBaseCover, curveFamily]
      rw [← Category.assoc,
        ← (pullback.condition :
          pullback.fst (pullback.fst (basePointFreeOver emb) emb.curve.str) U.1.ι ≫ _ = _),
        Category.assoc, pullback.condition, Category.assoc])
  inv := pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ U.1.ι) (pullback.snd _ _)
      (by dsimp only [chartCurve]; rw [Category.assoc]; exact pullback.condition))
    (pullback.fst _ _)
    (by
      dsimp only [Precoverage.ZeroHypercover.pullback₁, PreZeroHypercover.pullback₁,
        incidenceBaseCover, curveFamily]
      exact pullback.lift_fst _ _ _)
  hom_inv_id := by
    dsimp only [Precoverage.ZeroHypercover.pullback₁, PreZeroHypercover.pullback₁,
      curveFamily, chartCurve]
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp]
        rw [← Category.assoc (pullback.lift (pullback.lift (pullback.fst _ _ ≫ U.1.ι)
              (pullback.snd _ _) _) (pullback.fst _ _) _)
            (pullback.fst (pullback.fst (basePointFreeOver emb) emb.curve.str) U.1.ι),
          pullback.lift_fst, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
        exact pullback.condition.symm
      · simp only [Category.assoc, Category.id_comp]
        rw [← Category.assoc (pullback.lift (pullback.lift (pullback.fst _ _ ≫ U.1.ι)
              (pullback.snd _ _) _) (pullback.fst _ _) _)
            (pullback.fst (pullback.fst (basePointFreeOver emb) emb.curve.str) U.1.ι),
          pullback.lift_fst, pullback.lift_snd, pullback.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
  inv_hom_id := by
    dsimp only [Precoverage.ZeroHypercover.pullback₁, PreZeroHypercover.pullback₁,
      curveFamily, chartCurve]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
    · simp only [Category.assoc, Category.id_comp]
      rw [pullback.lift_snd, ← Category.assoc, pullback.lift_fst, pullback.lift_snd]

def universalChartHom {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (U : IncidenceChart emb) :
    ((incidenceBaseCover emb).pullback₁ (curveFamily emb).str).X U ⟶
      (incidenceCurve emb).toScheme :=
  (universalChartIso emb U).hom ≫ chartCurveProj emb U ≫
    colimit.ι (incidenceGluingData emb).functor U

set_option backward.isDefEq.respectTransparency false in
theorem universalChartHom_compat {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (U V : IncidenceChart emb) :
    pullback.fst (((incidenceBaseCover emb).pullback₁ (curveFamily emb).str).f U)
        (((incidenceBaseCover emb).pullback₁ (curveFamily emb).str).f V) ≫
        universalChartHom emb U =
      pullback.snd (((incidenceBaseCover emb).pullback₁ (curveFamily emb).str).f U)
        (((incidenceBaseCover emb).pullback₁ (curveFamily emb).str).f V) ≫
        universalChartHom emb V := by
  let 𝒰 := (incidenceBaseCover emb).pullback₁ (curveFamily emb).str
  let Z := Limits.pullback (𝒰.f U) (𝒰.f V)
  let zU : Z ⟶ U.1.toScheme := pullback.fst _ _ ≫ pullback.snd _ _
  let zV : Z ⟶ V.1.toScheme := pullback.snd _ _ ≫ pullback.snd _ _
  have hz_eq : zU ≫ U.1.ι = zV ≫ V.1.ι := by
    dsimp only [zU, zV, 𝒰, Precoverage.ZeroHypercover.pullback₁, PreZeroHypercover.pullback₁]
    rw [Category.assoc,
      ← (pullback.condition : pullback.fst (curveFamily emb).str U.1.ι ≫ _ = _),
      ← Category.assoc,
      (pullback.condition :
        pullback.fst (pullback.fst (curveFamily emb).str U.1.ι)
          (pullback.fst (curveFamily emb).str V.1.ι) ≫ _ = _),
      Category.assoc,
      (pullback.condition : pullback.fst (curveFamily emb).str V.1.ι ≫ _ = _),
      ← Category.assoc]
  let W : IncidenceChart emb := ⟨U.1 ⊓ V.1, let ⟨ι, h⟩ := U.2; ⟨ι, inf_le_left.trans h⟩⟩
  let hWU : W ⟶ U := homOfLE (inf_le_left : W.1 ≤ U.1)
  let hWV : W ⟶ V := homOfLE (inf_le_right : W.1 ≤ V.1)
  have hrangeW : Set.range zU.base ⊆ Set.range ((basePointFreeOpen emb).toScheme.homOfLE
      (inf_le_left : W.1 ≤ U.1)).base := by
    rintro _ ⟨z, rfl⟩
    have hV : U.1.ι (zU z) ∈ V.1 := by
      have hz2 : U.1.ι (zU z) = V.1.ι (zV z) :=
        congrArg (fun q : Z ⟶ (basePointFreeOpen emb).toScheme => q z) hz_eq
      rw [hz2]
      exact (zV z).2
    refine ⟨⟨(zU z).1, (zU z).2, hV⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩
  let zW : Z ⟶ W.1.toScheme :=
    IsOpenImmersion.lift ((basePointFreeOpen emb).toScheme.homOfLE (leOfHom hWU)) zU hrangeW
  have hzW_U : zW ≫ (basePointFreeOpen emb).toScheme.homOfLE (leOfHom hWU) = zU :=
    IsOpenImmersion.lift_fac _ _ _
  have hzW_V : zW ≫ (basePointFreeOpen emb).toScheme.homOfLE (leOfHom hWV) = zV := by
    apply (cancel_mono V.1.ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, ← hz_eq, ← hzW_U, Category.assoc, Scheme.homOfLE_ι]
  let zC : Z ⟶ emb.curve.toScheme :=
    pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.snd _ _
  have hzC_V : zC = pullback.snd _ _ ≫ pullback.fst _ _ ≫ pullback.snd _ _ := by
    have hcond : pullback.fst (𝒰.f U) (𝒰.f V) ≫ pullback.fst (curveFamily emb).str U.1.ι =
        pullback.snd (𝒰.f U) (𝒰.f V) ≫ pullback.fst (curveFamily emb).str V.1.ι :=
      pullback.condition
    dsimp only [zC]
    rw [← Category.assoc, ← Category.assoc, hcond, Category.assoc]
  let qW : Z ⟶ chartCurve emb W := pullback.lift zW zC (by
    have hzW_ι : zW ≫ W.1.ι = zU ≫ U.1.ι := by
      rw [← hzW_U, Category.assoc, Scheme.homOfLE_ι]
    rw [← Category.assoc, hzW_ι]
    dsimp only [zU, zC, 𝒰, Precoverage.ZeroHypercover.pullback₁, PreZeroHypercover.pullback₁]
    rw [Category.assoc (pullback.fst _ _),
      ← (pullback.condition : pullback.fst (curveFamily emb).str U.1.ι ≫ _ = _)]
    dsimp only [curveFamily]
    simp only [Category.assoc]
    congr 2
    exact pullback.condition)
  have hqW_U : qW ≫ chartCurveMap emb hWU =
      pullback.fst (𝒰.f U) (𝒰.f V) ≫ (universalChartIso emb U).hom := by
    dsimp only [chartCurveMap, universalChartIso]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        hzW_U, Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        pullback.lift_snd, pullback.lift_snd]
  have hqW_V : qW ≫ chartCurveMap emb hWV =
      pullback.snd (𝒰.f U) (𝒰.f V) ≫ (universalChartIso emb V).hom := by
    dsimp only [chartCurveMap, universalChartIso]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        hzW_V, Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        pullback.lift_snd, pullback.lift_snd, hzC_V]
  have hcommon : ∀ (A : IncidenceChart emb) (hWA : W ⟶ A) (kZ : Z ⟶ 𝒰.X A),
      qW ≫ chartCurveMap emb hWA = kZ ≫ (universalChartIso emb A).hom →
      kZ ≫ universalChartHom emb A =
        qW ≫ chartCurveProj emb W ≫ colimit.ι (incidenceGluingData emb).functor W := by
    intro A hWA kZ hkZ
    dsimp [universalChartHom]
    rw [← Category.assoc kZ, ← hkZ, Category.assoc, ← Category.assoc (chartCurveMap emb hWA),
      ← chartCurveProj_naturality emb hWA, Category.assoc]
    change qW ≫ chartCurveProj emb W ≫
        (incidenceGluingData emb).functor.map hWA ≫ colimit.ι (incidenceGluingData emb).functor A = _
    rw [colimit.w (incidenceGluingData emb).functor hWA]
  rw [hcommon U hWU _ hqW_U, hcommon V hWV _ hqW_V]

/-- Glued universal projection `p : C ×_k G° ⟶ I` over `G°`. -/
def universalProjection {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    (curveFamily emb).toScheme ⟶ (incidenceCurve emb).toScheme :=
  ((incidenceBaseCover emb).pullback₁ (curveFamily emb).str).glueMorphisms
    (universalChartHom emb) (universalChartHom_compat emb)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem universalProjection_over {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    universalProjection emb ≫ (incidenceCurve emb).str = (curveFamily emb).str := by
  let 𝒰 := (incidenceBaseCover emb).pullback₁ (curveFamily emb).str
  refine 𝒰.hom_ext fun (U : IncidenceChart emb) => ?_
  have hgl : ((incidenceBaseCover emb).pullback₁ (curveFamily emb).str).f U ≫
      universalProjection emb = universalChartHom emb U := by
    dsimp only [universalProjection]
    exact CategoryTheory.Precoverage.ZeroHypercover.f_glueMorphisms
      ((incidenceBaseCover emb).pullback₁ (curveFamily emb).str)
      (universalChartHom emb) (universalChartHom_compat emb) U
  dsimp only [𝒰]
  rw [← Category.assoc, hgl]
  change ((universalChartIso emb U).hom ≫ chartCurveProj emb U ≫
      colimit.ι (incidenceGluingData emb).functor U) ≫ (incidenceGluingData emb).toBase =
    ((incidenceBaseCover emb).pullback₁ (curveFamily emb).str).f U ≫ (curveFamily emb).str
  rw [Category.assoc, Category.assoc, (incidenceGluingData emb).ι_toBase U]
  dsimp only [incidenceGluingData, incidenceBaseCover]
  dsimp only [Precoverage.ZeroHypercover.pullback₁, PreZeroHypercover.pullback₁]
  have hproj : chartCurveProj emb U ≫ (projectiveSpaceOver 1 U.1.toScheme ↘ U.1.toScheme) =
      pullback.fst (U.1.ι ≫ basePointFreeOver emb) emb.curve.str :=
    toProjectiveSpaceOver_fst _ _ _
  rw [← Category.assoc (chartCurveProj emb U), hproj,
    ← Category.assoc (universalChartIso emb U).hom]
  exact (congrArg (· ≫ U.1.ι) (pullback.lift_fst _ _ _)).trans pullback.condition.symm

/-- Chart pullback identity for `universalProjection`: over `U : IncidenceChart emb`,
`universalProjection` fits into a commutative square with `chartCurveProj emb U`. -/
theorem universalChartIso_inv_comp_universalProjection {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (U : IncidenceChart emb) :
    (universalChartIso emb U).inv ≫
        pullback.fst (curveFamily emb).str U.1.ι ≫ universalProjection emb =
      chartCurveProj emb U ≫ colimit.ι (incidenceGluingData emb).functor U := by
  let 𝒰 := (incidenceBaseCover emb).pullback₁ (curveFamily emb).str
  have h1 : 𝒰.f U = pullback.fst (curveFamily emb).str U.1.ι := rfl
  rw [← h1]
  have hgl := CategoryTheory.Precoverage.ZeroHypercover.f_glueMorphisms 𝒰
    (universalChartHom emb) (universalChartHom_compat emb) U
  dsimp [universalProjection]
  rw [hgl]
  dsimp [universalChartHom]
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rfl

/-! ### Banned-free Tag `0BWJ` flatness (`flat_of_locallyQuasiFinite`) and `universalCurveCover` -/

private theorem fiberι_cast {X S : Scheme.{u}} (p : X ⟶ S) {s t : S} (hst : s = t)
    (y : p.fiber s) : p.fiberι t (hst ▸ y) = p.fiberι s y := by
  subst hst; rfl

private theorem topologicalKrullDimAt_congr_fiber {X S : Scheme.{u}} (p : X ⟶ S)
    {s t : S} (hst : s = t) (y : p.fiber s) :
    topologicalKrullDimAt (p.fiber s) y =
      topologicalKrullDimAt (p.fiber t) (hst ▸ y) := by
  subst hst; rfl

private theorem topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension {X S : Scheme.{u}}
    (p : X ⟶ S) (n : ℕ) [SmoothOfRelativeDimension n p] (s : S) (z : p.fiber s) :
    topologicalKrullDimAt (p.fiber s) z = (n : WithBot ℕ∞) := by
  have hmem : p.fiberι s z ∈ p ⁻¹' {s} := by
    rw [← p.range_fiberι s]
    exact ⟨z, rfl⟩
  have h : p.base (p.fiberι s z) = s := hmem
  let x := p.fiberι s z
  have hz : (h ▸ p.asFiber x : p.fiber s) = z :=
    (p.fiberι s).isEmbedding.injective (by
      rw [fiberι_cast p h, p.fiberι_asFiber x])
  rw [← hz, ← topologicalKrullDimAt_congr_fiber p h (p.asFiber x)]
  exact fiberDimensionAt_eq_of_smoothOfRelativeDimension p n x

private theorem eq_of_add_eq_natCast_aux {a : ℕ∞} {b c : WithBot ℕ∞} {n : ℕ}
    (hb : (a : WithBot ℕ∞) + b = (n : WithBot ℕ∞))
    (hc : (a : WithBot ℕ∞) + c = (n : WithBot ℕ∞)) : b = c := by
  induction b using WithBot.recBotCoe with
  | bot => rw [WithBot.add_bot] at hb; simp at hb
  | coe b =>
    induction c using WithBot.recBotCoe with
    | bot => rw [WithBot.add_bot] at hc; simp at hc
    | coe c =>
      rw [← WithBot.coe_add] at hb hc
      have hb' : a + b = (n : ℕ∞) := by exact_mod_cast hb
      have hc' : a + c = (n : ℕ∞) := by exact_mod_cast hc
      have ha : a ≠ ⊤ := by
        rintro rfl
        rw [top_add] at hb'
        simp at hb'
      exact congrArg _ (WithTop.add_left_cancel ha (hb'.trans hc'.symm))

set_option backward.isDefEq.respectTransparency false in
theorem flat_of_locallyQuasiFinite_smooth {S X Y : Scheme.{u}} (pX : X ⟶ S) (f : Y ⟶ X)
    (n : ℕ) [IsLocallyNoetherian S] [SmoothOfRelativeDimension n pX]
    [SmoothOfRelativeDimension n (f ≫ pX)] [LocallyQuasiFinite f] : Flat f := by
  have _ : Smooth pX := SmoothOfRelativeDimension.smooth n pX
  have _ : Smooth (f ≫ pX) := SmoothOfRelativeDimension.smooth n (f ≫ pX)
  have _ : LocallyOfFiniteType pX := inferInstance
  have _ : LocallyOfFiniteType (f ≫ pX) := inferInstance
  have _ : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian pX
  have _ : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (f ≫ pX)
  have _ : Flat (f ≫ pX) := inferInstance
  refine flat_of_flat_fiberHom f pX fun s => ?_
  let g := Stacks.Flatness.fiberHom f pX s
  have _ : LocallyQuasiFinite g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyQuasiFinite)
      (Stacks.Flatness.isPullback_fiberHom f pX s).flip inferInstance
  let k := ↥(S.residueField s)
  let fX : pX.fiber s ⟶ Spec (.of k) := pX.fiberToSpecResidueField s
  let fY : (f ≫ pX).fiber s ⟶ Spec (.of k) := (f ≫ pX).fiberToSpecResidueField s
  have hsmX : SmoothOfRelativeDimension n (pX.fiberToSpecResidueField s) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := n)).of_isPullback
      (IsPullback.of_hasPullback pX (S.fromSpecResidueField s)) inferInstance
  have hsmY : SmoothOfRelativeDimension n ((f ≫ pX).fiberToSpecResidueField s) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := n)).of_isPullback
      (IsPullback.of_hasPullback (f ≫ pX) (S.fromSpecResidueField s)) inferInstance
  have _ : Smooth fX := SmoothOfRelativeDimension.smooth n (pX.fiberToSpecResidueField s)
  have _ : Smooth fY := SmoothOfRelativeDimension.smooth n ((f ≫ pX).fiberToSpecResidueField s)
  refine Flat.of_stalkMap g fun z => ?_
  have _ : IsRegularLocalRing ((pX.fiber s).presheaf.stalk (g.base z)) :=
    isRegularLocalRing_stalk_of_smooth_over_field fX (g.base z)
  have _ : IsRegularLocalRing (((f ≫ pX).fiber s).presheaf.stalk z) :=
    isRegularLocalRing_stalk_of_smooth_over_field fY z
  let _ : Algebra ((pX.fiber s).presheaf.stalk (g.base z))
      (((f ≫ pX).fiber s).presheaf.stalk z) :=
    (g.stalkMap z).hom.toAlgebra
  have hfib_zero : ringKrullDim ((((f ≫ pX).fiber s).presheaf.stalk z) ⧸
      Ideal.map (g.stalkMap z).hom
        (IsLocalRing.maximalIdeal ((pX.fiber s).presheaf.stalk (g.base z)))) = 0 := by
    have _ : IsArtinianRing ((g.fiber (g.base z)).presheaf.stalk (g.asFiber z)) := by
      obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
        (show g.asFiber z ∈ (⊤ : (g.fiber (g.base z)).Opens) from trivial)
      have _ : IsArtinianRing Γ(g.fiber (g.base z), U) :=
        IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨U, hU⟩
      let _ : Algebra Γ(g.fiber (g.base z), U)
          ((g.fiber (g.base z)).presheaf.stalk (g.asFiber z)) :=
        (g.fiber (g.base z)).presheaf.algebra_section_stalk ⟨g.asFiber z, hxU⟩
      have _ : IsLocalization.AtPrime ((g.fiber (g.base z)).presheaf.stalk (g.asFiber z))
          (hU.primeIdealOf ⟨g.asFiber z, hxU⟩).asIdeal :=
        hU.isLocalization_stalk ⟨g.asFiber z, hxU⟩
      exact IsArtinianRing.localization_artinian
        (hU.primeIdealOf ⟨g.asFiber z, hxU⟩).asIdeal.primeCompl _
    rw [ringKrullDim_eq_of_ringEquiv (quotientStalkEquivFiberStalk g z)]
    exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  have hdim_eq : ringKrullDim (((f ≫ pX).fiber s).presheaf.stalk z) =
      ringKrullDim ((pX.fiber s).presheaf.stalk (g.base z)) := by
    have hpX_dim : topologicalKrullDimAt (pX.fiber s) (g.base z) = (n : WithBot ℕ∞) :=
      topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension pX n s (g.base z)
    have hpY_dim : topologicalKrullDimAt ((f ≫ pX).fiber s) z = (n : WithBot ℕ∞) :=
      topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension (f ≫ pX) n s z
    have hdX := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k (pX.fiber s)
      (pX.fiberToSpecResidueField s) (g.base z)
    have hdY := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k ((f ≫ pX).fiber s)
      ((f ≫ pX).fiberToSpecResidueField s) z
    have htr : let _ : Algebra k ((pX.fiber s).residueField (g.base z)) :=
          ((Scheme.ΓSpecIso (.of k)).inv ≫ (pX.fiberToSpecResidueField s).appTop ≫
            (pX.fiber s).Γevaluation (g.base z)).hom.toAlgebra
        let _ : Algebra k (((f ≫ pX).fiber s).residueField z) :=
          ((Scheme.ΓSpecIso (.of k)).inv ≫ ((f ≫ pX).fiberToSpecResidueField s).appTop ≫
            ((f ≫ pX).fiber s).Γevaluation z).hom.toAlgebra
        Algebra.trdeg k (((f ≫ pX).fiber s).residueField z) =
          Algebra.trdeg k ((pX.fiber s).residueField (g.base z)) := by
      intro _ _
      let _ : Algebra ((pX.fiber s).residueField (g.base z))
          (((f ≫ pX).fiber s).residueField z) :=
        (g.residueFieldMap z).hom.toAlgebra
      have _ : IsScalarTower k ((pX.fiber s).residueField (g.base z))
          (((f ≫ pX).fiber s).residueField z) := by
        refine IsScalarTower.of_algebraMap_eq fun a => ?_
        have hcomp : g ≫ pX.fiberToSpecResidueField s = (f ≫ pX).fiberToSpecResidueField s :=
          Stacks.Flatness.fiberHom_fiberToSpecResidueField f pX s
        have hnat := Scheme.Γevaluation_naturality_apply g z
          ((pX.fiberToSpecResidueField s).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a))
        have hcomp_app : ((pX.fiberToSpecResidueField s).appTop ≫ g.appTop)
            ((Scheme.ΓSpecIso (.of k)).inv.hom a) =
            (((f ≫ pX).fiberToSpecResidueField s).appTop)
              ((Scheme.ΓSpecIso (.of k)).inv.hom a) := by
          rw [← Scheme.Hom.comp_appTop, hcomp]
        change (((f ≫ pX).fiber s).Γevaluation z).hom
            ((((f ≫ pX).fiberToSpecResidueField s).appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)) =
          (g.residueFieldMap z).hom (((pX.fiber s).Γevaluation (g.base z)).hom
            (((pX.fiberToSpecResidueField s).appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)))
        rw [← hcomp_app]
        exact hnat.symm
      have _ : Module.Finite ((pX.fiber s).residueField (g.base z))
          (((f ≫ pX).fiber s).residueField z) :=
        g.finite_residueField_of_quasiFiniteAt z (g.quasiFiniteAt z)
      have h0 : Algebra.trdeg ((pX.fiber s).residueField (g.base z))
          (((f ≫ pX).fiber s).residueField z) = 0 :=
        trdeg_eq_zero_iff.mpr (Algebra.IsAlgebraic.of_finite _ _)
      have hsum := trdeg_add_eq (A := ↥(((f ≫ pX).fiber s).residueField z)) k
        ↥((pX.fiber s).residueField (g.base z))
      rw [h0, add_zero] at hsum
      exact hsum.symm
    dsimp only at hdX hdY htr
    rw [hpX_dim] at hdX
    rw [hpY_dim, htr] at hdY
    exact eq_of_add_eq_natCast_aux hdY.symm hdX.symm
  let _ : Algebra ((pX.fiber s).presheaf.stalk (g.base z))
      (((f ≫ pX).fiber s).presheaf.stalk z) :=
    (g.stalkMap z).hom.toAlgebra
  have _ : IsLocalHom (algebraMap ((pX.fiber s).presheaf.stalk (g.base z))
      (((f ≫ pX).fiber s).presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap z).hom)
  change (algebraMap ((pX.fiber s).presheaf.stalk (g.base z))
      (((f ≫ pX).fiber s).presheaf.stalk z)).Flat
  have hfib_zero' : ringKrullDim (((f ≫ pX).fiber s).presheaf.stalk z ⧸
      Ideal.map (algebraMap ((pX.fiber s).presheaf.stalk (g.base z))
          (((f ≫ pX).fiber s).presheaf.stalk z))
        (IsLocalRing.maximalIdeal ((pX.fiber s).presheaf.stalk (g.base z)))) = 0 :=
    hfib_zero
  rw [RingHom.flat_algebraMap_iff]
  refine Module.Flat.of_isMaximalCohenMacaulay_of_ringKrullDim_eq_add
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      _).2 ?_
  rw [hfib_zero', add_zero, hdim_eq]

/-- `universalProjection emb` is locally of finite presentation (hence locally of finite type). -/
instance locallyOfFinitePresentation_universalProjection {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    LocallyOfFinitePresentation (universalProjection emb) := by
  have _ : LocallyOfFinitePresentation (universalProjection emb ≫ (incidenceCurve emb).str) := by
    rw [universalProjection_over]
    have _ : Smooth (curveFamily emb).str := SmoothOfRelativeDimension.smooth 1 _
    infer_instance
  have _ : LocallyOfFiniteType (incidenceCurve emb).str := by
    have _ : Smooth (incidenceCurve emb).str := SmoothOfRelativeDimension.smooth 1 _
    infer_instance
  exact locallyOfFinitePresentation_of_comp (universalProjection emb) (incidenceCurve emb).str

/-- `universalProjection emb` is proper. -/
instance isProper_universalProjection {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    IsProper (universalProjection emb) := by
  have _ : IsProper (universalProjection emb ≫ (incidenceCurve emb).str) := by
    rw [universalProjection_over]
    exact (curveFamily emb).proper
  have _ : IsProper (incidenceCurve emb).str := (incidenceCurve emb).proper
  have _ : IsSeparated (incidenceCurve emb).str := inferInstance
  exact IsProper.of_comp (universalProjection emb) (incidenceCurve emb).str

set_option backward.isDefEq.respectTransparency false in
/-- For any field-valued point `q : Spec K ⟶ G°` lying in a chart `U`, the fibre of
`universalProjection emb` over `q` is isomorphic to the explicit pencil morphism `C_K ⟶ ℙ¹_K`
on `C_K := pullback (q ≫ basePointFreeOver emb) emb.curve.str`. -/
theorem universalProjection_pullback_iso_chart {k K : Type u} [Field k] [Field K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
    (U : IncidenceChart emb) (qU : Spec (.of K) ⟶ U.1.toScheme)
    (hqU : qU ≫ U.1.ι = q) :
    let strK := q ≫ basePointFreeOver emb
    let C_K := Limits.pullback strK emb.curve.str
    let pK : C_K ⟶ Spec (.of K) := pullback.fst _ _
    let pC : C_K ⟶ emb.curve.toScheme := pullback.snd _ _
    let M := chartMatrix2 emb.one_le_rank U.idx (qU ≫ U.toChartDomain)
    let σ : Fin 2 → Γ((Scheme.Modules.pullback pC).obj emb.bundle, ⊤) := fun a =>
      ∑ j : Fin (r + 1), pK.appTop (M a j) • pullbackGlobalSections pC emb.bundle (emb.sections j)
    ∃ (hgen : GeneratesStalks σ)
      (eC : Limits.pullback (curveFamily emb).str q ≅ C_K)
      (eI : Limits.pullback (incidenceCurve emb).str q ≅ projectiveSpaceOver 1 (Spec (.of K))),
      eC.hom ≫ pK = pullback.snd (curveFamily emb).str q ∧
      eI.hom ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) =
        pullback.snd (incidenceCurve emb).str q ∧
      eC.hom ≫ toProjectiveSpaceOver σ hgen pK =
        pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
          (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ eI.hom := by
  let strK := q ≫ basePointFreeOver emb
  let C_K := Limits.pullback strK emb.curve.str
  let pK : C_K ⟶ Spec (.of K) := pullback.fst _ _
  let pC : C_K ⟶ emb.curve.toScheme := pullback.snd _ _
  let M := chartMatrix2 emb.one_le_rank U.idx (qU ≫ U.toChartDomain)
  let σ : Fin 2 → Γ((Scheme.Modules.pullback pC).obj emb.bundle, ⊤) := fun a =>
    ∑ j : Fin (r + 1), pK.appTop (M a j) • pullbackGlobalSections pC emb.bundle (emb.sections j)
  let qC : C_K ⟶ chartCurve emb U :=
    pullback.map strK emb.curve.str (U.1.ι ≫ basePointFreeOver emb) emb.curve.str qU (𝟙 _)
      (𝟙 _) (by rw [Category.comp_id, ← Category.assoc, hqU]) (by simp)
  let pU : chartCurve emb U ⟶ U.1.toScheme := pullback.fst _ _
  let pC_U : chartCurve emb U ⟶ emb.curve.toScheme := pullback.snd _ _
  have hqC_fst : qC ≫ pU = pK ≫ qU := pullback.lift_fst _ _ _
  have hqC_snd : qC ≫ pC_U = pC := by
    dsimp [qC]
    rw [pullback.lift_snd, Category.comp_id]
  have hgen : GeneratesStalks σ := by
    have hpb := generatesStalks_pullbackGlobalSections' qC
      ((Scheme.Modules.pullback pC_U).obj emb.bundle) (chartCurveSections emb U)
      (chartCurveSections_generates emb U)
    have hnv : ∀ a : Fin 2,
        nvOpen ((Scheme.Modules.pullback qC).obj ((Scheme.Modules.pullback pC_U).obj emb.bundle))
          (pullbackGlobalSections qC _ (chartCurveSections emb U a)) =
          nvOpen ((Scheme.Modules.pullback pC).obj emb.bundle) (σ a) := fun a =>
      nvOpen_pullback_linearComb_eq qC pC_U pC hqC_snd emb.sections emb.generates
        (fun a' j => pU.appTop (chartMatrix2 emb.one_le_rank U.idx U.toChartDomain a' j))
        (fun a' j => pK.appTop (M a' j))
        (fun a' j => by
          have hentry := congrFun (congrFun (chartMatrix2_map emb.one_le_rank U.idx qU U.toChartDomain) a') j
          dsimp only [Matrix.map_apply] at hentry
          change pK.appTop (M a' j) = _
          dsimp only [M]
          rw [hentry]
          have hring : qU.appTop ≫ pK.appTop = pU.appTop ≫ qC.appTop := by
            rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hqC_fst]
          exact congrArg (fun φ : Γ(U.1.toScheme, ⊤) ⟶ Γ(C_K, ⊤) => φ _) hring) a
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem σ fun w => ?_
    obtain ⟨a, ha⟩ := exists_mem_nvCover_of_generatesStalks _ hpb w
    exact ⟨a, (hnv a).le ha⟩
  let eC : Limits.pullback (curveFamily emb).str q ≅ C_K :=
    { hom := pullback.lift (pullback.snd _ _)
        (pullback.fst _ _ ≫ pullback.snd (basePointFreeOver emb) emb.curve.str)
        (by
          have hcond1 : pullback.fst (curveFamily emb).str q ≫ (curveFamily emb).str =
              pullback.snd (curveFamily emb).str q ≫ q := pullback.condition
          have hcond2 : pullback.snd (basePointFreeOver emb) emb.curve.str ≫ emb.curve.str =
              (curveFamily emb).str ≫ basePointFreeOver emb := by
            dsimp only [curveFamily]; exact pullback.condition.symm
          dsimp only [strK]
          rw [Category.assoc, hcond2, ← Category.assoc (pullback.fst (curveFamily emb).str q),
            hcond1, Category.assoc])
      inv := pullback.lift
        (pullback.lift (pK ≫ q) pC (by
          dsimp only [pK, pC, strK]
          rw [Category.assoc]
          exact pullback.condition))
        pK (pullback.lift_fst _ _ _)
      hom_inv_id := by
        dsimp only [C_K, strK, pK, pC, curveFamily]
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp only [Category.assoc, Category.id_comp]
            rw [← Category.assoc (pullback.lift (pullback.lift (pullback.fst _ _ ≫ q)
                  (pullback.snd _ _) _) (pullback.fst _ _) _)
                (pullback.fst (pullback.fst (basePointFreeOver emb) emb.curve.str) q),
              pullback.lift_fst, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
            exact pullback.condition.symm
          · simp only [Category.assoc, Category.id_comp]
            rw [← Category.assoc (pullback.lift (pullback.lift (pullback.fst _ _ ≫ q)
                  (pullback.snd _ _) _) (pullback.fst _ _) _)
                (pullback.fst (pullback.fst (basePointFreeOver emb) emb.curve.str) q),
              pullback.lift_fst, pullback.lift_snd, pullback.lift_snd]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
      inv_hom_id := by
        dsimp only [C_K, strK, pK, pC, curveFamily]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        · simp only [Category.assoc, Category.id_comp]
          rw [pullback.lift_snd, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] }
  have hpb1 := (incidenceGluingData emb).isPullback_natTrans_ι_toBase U
  have hpb1' : IsPullback (colimit.ι (incidenceGluingData emb).functor U)
      (projectiveSpaceOver 1 U.1.toScheme ↘ U.1.toScheme)
      (incidenceCurve emb).str U.1.ι :=
    hpb1.flip
  have hpb2 := isPullback_projectiveSpaceBaseMap 1 qU
  have hpbI : IsPullback
      (projectiveSpaceBaseMap 1 qU ≫ colimit.ι (incidenceGluingData emb).functor U)
      (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K))
      (incidenceCurve emb).str q := by
    rw [← hqU]
    exact hpb2.paste_horiz hpb1'
  let eI : Limits.pullback (incidenceCurve emb).str q ≅ projectiveSpaceOver 1 (Spec (.of K)) :=
    hpbI.isoPullback.symm
  refine ⟨hgen, eC, eI, pullback.lift_fst _ _ _, hpbI.isoPullback_inv_snd, ?_⟩
  have hsq_proj : qC ≫ chartCurveProj emb U =
      toProjectiveSpaceOver σ hgen pK ≫ projectiveSpaceBaseMap 1 qU := by
    apply pullback.hom_ext
    · have hpU : chartCurveProj emb U ≫ (projectiveSpaceOver 1 U.1.toScheme ↘ U.1.toScheme) = pU :=
        toProjectiveSpaceOver_fst _ _ _
      change (qC ≫ chartCurveProj emb U) ≫ (projectiveSpaceOver 1 U.1.toScheme ↘ U.1.toScheme) =
        (toProjectiveSpaceOver σ hgen pK ≫ projectiveSpaceBaseMap 1 qU) ≫
          (projectiveSpaceOver 1 U.1.toScheme ↘ U.1.toScheme)
      rw [Category.assoc, hpU, Category.assoc, projectiveSpaceBaseMap_fst, ← Category.assoc,
        show toProjectiveSpaceOver σ hgen pK ≫
          (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) = pK from
          toProjectiveSpaceOver_fst σ hgen pK,
        hqC_fst]
    · dsimp only [chartCurveProj]
      rw [Category.assoc, toProjectiveSpaceOver_snd, Category.assoc, projectiveSpaceBaseMap_snd,
        toProjectiveSpaceOver_snd]
      let t_U : GeneratingTuple (chartCurve emb U) 1 :=
        ⟨(Scheme.Modules.pullback pC_U).obj emb.bundle, inferInstance,
          chartCurveSections emb U, chartCurveSections_generates emb U⟩
      have hcomp_pts : qC ≫ toProjectiveSpaceAtUniverse (chartCurveSections emb U)
          (chartCurveSections_generates emb U) =
          toProjectiveSpaceAtUniverse (pullbackTuple qC t_U).coord
            (pullbackTuple qC t_U).generates :=
        comp_toProjectiveSpaceAtUniverse qC t_U
      rw [hcomp_pts]
      refine toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ ?_
      exact crossMultiplies_pullback_linearComb qC pC_U pC hqC_snd emb.sections emb.generates
        (fun a' j => pU.appTop (chartMatrix2 emb.one_le_rank U.idx U.toChartDomain a' j))
        (fun a' j => pK.appTop (M a' j))
        (fun a' j => by
          have hentry := congrFun (congrFun (chartMatrix2_map emb.one_le_rank U.idx qU U.toChartDomain) a') j
          dsimp only [Matrix.map_apply] at hentry
          change pK.appTop (M a' j) = _
          dsimp only [M]
          rw [hentry]
          have hring : qU.appTop ≫ pK.appTop = pU.appTop ≫ qC.appTop := by
            rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hqC_fst]
          exact congrArg (fun φ : Γ(U.1.toScheme, ⊤) ⟶ Γ(C_K, ⊤) => φ _) hring)
  have heC_qC : eC.inv ≫ pullback.fst (curveFamily emb).str q =
      qC ≫ (universalChartIso emb U).inv ≫ pullback.fst (curveFamily emb).str U.1.ι := by
    have hL : eC.inv ≫ pullback.fst (curveFamily emb).str q =
        pullback.lift (pK ≫ q) pC (by
          dsimp only [pK, pC, strK]
          rw [Category.assoc]
          exact pullback.condition) := by
      dsimp only [eC]
      exact pullback.lift_fst _ _ _
    have hR : (universalChartIso emb U).inv ≫ pullback.fst (curveFamily emb).str U.1.ι =
        pullback.lift (pU ≫ U.1.ι) pC_U (by
          dsimp only [pU, pC_U]
          rw [Category.assoc]
          exact pullback.condition) := by
      dsimp only [universalChartIso, pU, pC_U]
      exact pullback.lift_fst _ _ _
    rw [hL, hR]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc qC, hqC_fst, Category.assoc, hqU]
    · simp only [Category.assoc, pullback.lift_snd]
      exact hqC_snd.symm
  have hmap_fst : pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        pullback.fst (incidenceCurve emb).str q =
      pullback.fst (curveFamily emb).str q ≫ universalProjection emb :=
    pullback.lift_fst _ _ _
  have heI_inv_fst : eI.inv ≫ pullback.fst (incidenceCurve emb).str q =
      projectiveSpaceBaseMap 1 qU ≫ colimit.ι (incidenceGluingData emb).functor U :=
    hpbI.isoPullback_hom_fst
  have heI_inv_snd : eI.inv ≫ pullback.snd (incidenceCurve emb).str q =
      (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) :=
    hpbI.isoPullback_hom_snd
  have hconj : toProjectiveSpaceOver σ hgen pK ≫ eI.inv =
      eC.inv ≫ pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, heI_inv_fst, ← Category.assoc, ← hsq_proj,
        Category.assoc, ← universalChartIso_inv_comp_universalProjection emb U,
        hmap_fst, ← Category.assoc eC.inv, heC_qC]
      simp only [Category.assoc]
    · rw [Category.assoc, Category.assoc, heI_inv_snd,
        show toProjectiveSpaceOver σ hgen pK ≫
          (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) = pK from
          toProjectiveSpaceOver_fst σ hgen pK,
        pullback.lift_snd, Category.comp_id, pullback.lift_snd]
  calc
    eC.hom ≫ toProjectiveSpaceOver σ hgen pK
        = eC.hom ≫ (toProjectiveSpaceOver σ hgen pK ≫ eI.inv) ≫ eI.hom := by simp
    _ = (eC.hom ≫ eC.inv) ≫ pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
          (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ eI.hom := by
          rw [hconj]; simp only [Category.assoc]
    _ = pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
          (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ eI.hom := by simp

set_option backward.isDefEq.respectTransparency false in
/-- For a non-degenerate curve embedding over a field `K` and a `2 × (r + 1)` matrix `M` over `K`
with an invertible `2 × 2` minor, the morphism `pK : C ⟶ ℙ¹_K` has finite fibres and is
surjective. -/
theorem finite_preimage_singleton_and_surjective_of_pencil {K : Type u} [Field K] {r : ℕ}
    (embK : NonDegenerateCurveEmbedding K r)
    (M : Matrix (Fin 2) (Fin (r + 1)) K)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (hM_unit : IsUnit (M.submatrix id (ι ∘ Fin.cast (by have := embK.one_le_rank; omega :
      2 = (r + 1) - (r - 1)))).det)
    {s : Fin 2 → Γ(embK.bundle, ⊤)}
    (hs_eq : ∀ a, s a = ∑ j : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str (M a j) • embK.sections j)
    (hs_gen : GeneratesStalks s) :
    let pK := toProjectiveSpaceOver s hs_gen embK.curve.str
    (∀ y : projectiveSpaceOver 1 (Spec (.of K)), (pK ⁻¹' {y}).Finite) ∧ Surjective pK := by
  let pK := toProjectiveSpaceOver s hs_gen embK.curve.str
  have _ : IsProper pK := by
    have _ : IsProper (pK ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K))) := by
      rw [show pK ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) = embK.curve.str from
        toProjectiveSpaceOver_fst s hs_gen embK.curve.str]
      exact embK.curve.proper
    have _ : IsProper (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) :=
      isProper_projectiveSpaceOver 1 (Spec (.of K))
    have _ : IsSeparated (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) := inferInstance
    exact IsProper.of_comp pK (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K))
  have hs_indep : ∀ c₀ c₁ : K,
      NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str c₀ • s 0 +
        NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str c₁ • s 1 = 0 →
      c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ hsum
    let coeff : Fin (r + 1) → K := fun j => c₀ * M 0 j + c₁ * M 1 j
    have hcomb : (∑ j : Fin (r + 1),
        NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str (coeff j) • embK.sections j) = 0 := by
      have hexp : ∀ j : Fin (r + 1),
          NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str (coeff j) • embK.sections j =
            NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str c₀ •
              (NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str (M 0 j) • embK.sections j) +
            NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str c₁ •
              (NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str (M 1 j) • embK.sections j) := by
        intro j
        simp only [coeff, NonDegenerateCurveEmbedding.scalarOfHom_add,
          NonDegenerateCurveEmbedding.scalarOfHom_mul, add_smul, smul_smul]
      rw [Finset.sum_congr rfl (fun j _ => hexp j), Finset.sum_add_distrib, ← Finset.smul_sum,
        ← Finset.smul_sum, ← hs_eq 0, ← hs_eq 1]
      exact hsum
    have hzero := embK.linearIndependent coeff hcomb
    let h2 : 2 = (r + 1) - (r - 1) := by have := embK.one_le_rank; omega
    let N : Matrix (Fin 2) (Fin 2) K := M.submatrix id (ι ∘ Fin.cast h2)
    obtain ⟨N_inv, hN_inv⟩ := ((Matrix.isUnit_iff_isUnit_det N).mpr hM_unit).exists_right_inv
    let v : Fin 2 → K := ![c₀, c₁]
    have hvN : Matrix.vecMul v N = 0 := by
      ext b
      have hjb := congrFun hzero (ι (Fin.cast h2 b))
      simpa [Matrix.vecMul, dotProduct, v, N, coeff, Fin.sum_univ_two, mul_comm] using hjb
    have hv : v = 0 := by
      calc
        v = Matrix.vecMul v 1 := (Matrix.vecMul_one v).symm
        _ = Matrix.vecMul v (N * N_inv) := by rw [hN_inv]
        _ = Matrix.vecMul (Matrix.vecMul v N) N_inv := by rw [Matrix.vecMul_vecMul]
        _ = 0 := by rw [hvN, Matrix.zero_vecMul]
    exact ⟨congrFun hv 0, congrFun hv 1⟩
  have hne_univ : ∀ y : projectiveSpaceOver 1 (Spec (.of K)), pK ⁻¹' {y} ≠ Set.univ := by
    intro y huniv
    let x₀ : embK.curve.toScheme := Nonempty.some inferInstance
    obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks s hs_gen x₀
    have hpre_std : pK ⁻¹ᵁ projectiveSpaceOver.standardChart 1 (Spec (.of K)) i = nvCover s i :=
      Stacks.AmpleImmersionReduction.preimage_standardChart s hs_gen pK
        (fun k => ι_toProjectiveSpaceOver s hs_gen embK.curve.str k) i
    have hy_std : y ∈ projectiveSpaceOver.standardChart 1 (Spec (.of K)) i := by
      have hx_in : x₀ ∈ pK ⁻¹ᵁ projectiveSpaceOver.standardChart 1 (Spec (.of K)) i :=
        hpre_std.symm ▸ hi
      have hpx : pK x₀ = y := (huniv ▸ Set.mem_univ x₀ : x₀ ∈ pK ⁻¹' {y})
      simpa [hpx] using hx_in
    have hnv_top : nvCover s i = ⊤ := by
      refine le_antisymm le_top fun w _ => ?_
      have hpw : pK w = y := (huniv ▸ Set.mem_univ w : w ∈ pK ⁻¹' {y})
      rw [← hpre_std]
      change pK w ∈ projectiveSpaceOver.standardChart 1 (Spec (.of K)) i
      rw [hpw]
      exact hy_std
    let j : Fin 2 := if i = 0 then 1 else 0
    have hij : j ≠ i := by fin_cases i <;> decide
    let f : Γ(embK.curve.toScheme, ⊤) := resO (le_of_eq hnv_top.symm) (ratio s i j)
    have hf_smul : f • s i = s j := by
      have h1 := resO_smul_resT (le_of_eq hnv_top.symm) (ratio s i j) (s i)
      rw [ratio_smul s i j, resM_resT] at h1
      have hres_top : ∀ m : Γ(embK.bundle, ⊤), resT ⊤ m = m := fun m => by
        dsimp [resT]
        change (embK.bundle.presheaf.map (𝟙 (op ⊤))) m = m
        simp
      simpa [f, hres_top] using h1
    have _ : GeometricallyIntegral embK.curve.str := smoothCurve_geometricallyIntegral embK.curve
    have _ : IsProper embK.curve.str := embK.curve.proper
    have hiso_glob : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ embK.curve.str.appTop) :=
      isIso_globalSections_of_geometricallyIntegral K embK.curve.str
    obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso
      ((Scheme.ΓSpecIso (.of K)).inv ≫ embK.curve.str.appTop)).2 f
    fin_cases i
    · dsimp [j] at hf_smul
      have hc' : NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str c = f := hc
      have hlin : NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str c • s 0 +
          NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str (-1) • s 1 = 0 := by
        rw [hc', hf_smul, NonDegenerateCurveEmbedding.scalarOfHom_neg,
          NonDegenerateCurveEmbedding.scalarOfHom_one, neg_smul, one_smul, add_neg_cancel]
      exact one_ne_zero (neg_eq_zero.mp (hs_indep c (-1) hlin).2)
    · dsimp [j] at hf_smul
      have hc' : NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str c = f := hc
      have hlin : NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str (-1) • s 0 +
          NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str c • s 1 = 0 := by
        rw [hc', hf_smul, NonDegenerateCurveEmbedding.scalarOfHom_neg,
          NonDegenerateCurveEmbedding.scalarOfHom_one, neg_smul, one_smul, neg_add_cancel]
      exact one_ne_zero (neg_eq_zero.mp (hs_indep (-1) c hlin).1)
  have hfin : ∀ y : projectiveSpaceOver 1 (Spec (.of K)), (pK ⁻¹' {y}).Finite := by
    intro y
    by_cases hy_cl : IsClosed ({y} : Set (projectiveSpaceOver 1 (Spec (.of K))))
    · have hpre_cl : IsClosed (pK ⁻¹' {y}) := hy_cl.preimage pK.continuous
      exact finite_of_isClosed_ne_univ_smoothCurve embK.curve hpre_cl (hne_univ y)
    · have hsub : (pK ⁻¹' {y}).Subsingleton := by
        intro z₁ hz₁ z₂ hz₂
        have hz_gen : ∀ z ∈ pK ⁻¹' {y}, z = genericPoint embK.curve.toScheme := by
          intro z hz
          by_contra hne
          have hcl_ne : closure ({z} : Set embK.curve.toScheme) ≠ Set.univ := by
            intro huniv
            exact hne (IsGenericPoint.eq (genericPoint_spec embK.curve.toScheme)
              (isGenericPoint_def.mpr huniv)).symm
          have hcl_closed : IsClosed ({z} : Set embK.curve.toScheme) := by
            rw [← closure_eq_iff_isClosed]
            apply Set.Subset.antisymm _ subset_closure
            intro w hw
            by_contra hw_ne
            have _ : IrreducibleSpace embK.curve.toScheme :=
              irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace embK.curve.str
            let Xw : IrreducibleCloseds embK.curve.toScheme :=
              ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
            let Xz : IrreducibleCloseds embK.curve.toScheme :=
              ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
            have hle : Xw ≤ Xz := closure_minimal (Set.singleton_subset_iff.mpr hw) isClosed_closure
            have hne_wz : Xw ≠ Xz := fun heq => by
              have hcl_eq : closure ({w} : Set embK.curve.toScheme) = closure {z} :=
                congrArg IrreducibleCloseds.carrier heq
              exact hw_ne ((inseparable_iff_mem_closure.mpr
                ⟨by rw [hcl_eq]; exact subset_closure rfl, hw⟩).eq.symm)
            let topI : IrreducibleCloseds embK.curve.toScheme :=
              ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
            have hlt_top : Xz < topI := lt_of_le_of_ne (Set.subset_univ _) fun htop =>
              hcl_ne (congrArg IrreducibleCloseds.carrier htop)
            let p : LTSeries (IrreducibleCloseds embK.curve.toScheme) :=
              ⟨2, ![Xw, Xz, topI], fun i => by fin_cases i <;> [exact lt_of_le_of_ne hle hne_wz; exact hlt_top]⟩
            have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim embK.curve.toScheme :=
              le_iSup (fun s : LTSeries (IrreducibleCloseds embK.curve.toScheme) => (s.length : WithBot ℕ∞)) p
            rw [smoothCurve_topologicalKrullDim_eq_one embK.curve] at h2
            norm_num at h2
          have himg_cl : IsClosed (pK.base '' ({z} : Set embK.curve.toScheme)) :=
            pK.isClosedMap _ hcl_closed
          rw [Set.image_singleton, show pK.base z = y from hz] at himg_cl
          exact hy_cl himg_cl
        rw [hz_gen z₁ hz₁, hz_gen z₂ hz₂]
      exact hsub.finite
  refine ⟨hfin, ?_⟩
  let C := embK.curve.toScheme
  let P1 := projectiveSpaceOver 1 (Spec (.of K))
  have hpK_gen : IsGenericPoint (pK (genericPoint C)) Set.univ := by
    let y := pK (genericPoint C)
    by_contra hy_ng
    have hcl_ne : closure ({y} : Set P1) ≠ Set.univ := fun huniv =>
      hy_ng (isGenericPoint_def.mpr huniv)
    have hy_cl : IsClosed ({y} : Set P1) := by
      rw [← closure_eq_iff_isClosed]
      apply Set.Subset.antisymm _ subset_closure
      intro w hw
      by_contra hw_ne
      have _ : IsIntegral (projectiveLine K).toScheme := smoothCurve_isIntegral (projectiveLine K)
      have _ : IrreducibleSpace (projectiveLine K).toScheme :=
        irreducibleSpace_of_smooth_of_connectedSpace_of_compactSpace (projectiveLine K).str
      let Xw : IrreducibleCloseds (projectiveLine K).toScheme :=
        ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
      let Xy : IrreducibleCloseds (projectiveLine K).toScheme :=
        ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
      have hle : Xw ≤ Xy := closure_minimal (Set.singleton_subset_iff.mpr hw) isClosed_closure
      have hne_wy : Xw ≠ Xy := fun heq => by
        have hcl_eq : closure ({w} : Set (projectiveLine K).toScheme) = closure {y} :=
          congrArg IrreducibleCloseds.carrier heq
        exact hw_ne ((inseparable_iff_mem_closure.mpr
          ⟨by rw [hcl_eq]; exact subset_closure rfl, hw⟩).eq.symm)
      let topI : IrreducibleCloseds (projectiveLine K).toScheme :=
        ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
      have hlt_top : Xy < topI := lt_of_le_of_ne (Set.subset_univ _) fun htop =>
        hcl_ne (congrArg IrreducibleCloseds.carrier htop)
      let ser : LTSeries (IrreducibleCloseds (projectiveLine K).toScheme) :=
        ⟨2, ![Xw, Xy, topI], fun i => by fin_cases i <;> [exact lt_of_le_of_ne hle hne_wy; exact hlt_top]⟩
      have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (projectiveLine K).toScheme :=
        le_iSup (fun s : LTSeries (IrreducibleCloseds (projectiveLine K).toScheme) => (s.length : WithBot ℕ∞)) ser
      rw [smoothCurve_topologicalKrullDim_eq_one (projectiveLine K)] at h2
      norm_num at h2
    have himg_sub : pK.base '' Set.univ ⊆ ({y} : Set P1) := by
      have hC_gen : (Set.univ : Set C) = closure {genericPoint C} :=
        (genericPoint_closure C).symm
      rw [hC_gen]
      refine (image_closure_subset_closure_image pK.continuous).trans ?_
      rw [Set.image_singleton, hy_cl.closure_eq]
    apply hne_univ y
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact himg_sub ⟨z, Set.mem_univ z, rfl⟩
  rw [surjective_iff, ← Set.range_eq_univ, ← Set.image_univ]
  have hcl_img : IsClosed (pK.base '' Set.univ) := pK.isClosedMap _ isClosed_univ
  rw [← hcl_img.closure_eq]
  apply Set.eq_univ_iff_forall.mpr
  intro y
  have hgen_cl : (Set.univ : Set P1) = closure {pK (genericPoint C)} := hpK_gen.symm
  have hsub : closure {pK (genericPoint C)} ⊆ closure (pK.base '' Set.univ) :=
    closure_mono (Set.singleton_subset_iff.mpr ⟨genericPoint C, Set.mem_univ _, rfl⟩)
  exact hsub (hgen_cl ▸ Set.mem_univ y)

set_option backward.isDefEq.respectTransparency false in
/-- For any field-valued point `q : Spec K ⟶ G°` over `Spec k`, the fibre of
`universalProjection emb` over `q` is isomorphic to an explicit pencil morphism on
`(emb.baseChange K).curve ⟶ ℙ¹_K` coming from a chart matrix `M` with an invertible `2 × 2` minor. -/
theorem universalProjection_fibre_iso_pencil {k K : Type u} [Field k] [Field K] [Algebra k K]
    {r : ℕ} (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
    (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    ∃ (M : Matrix (Fin 2) (Fin (r + 1)) K)
      (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
      (_hM_unit : IsUnit (M.submatrix id
        (ι ∘ Fin.cast (by have := emb.one_le_rank; omega : 2 = (r + 1) - (r - 1)))).det)
      (s : Fin 2 → Γ((emb.baseChange K).bundle, ⊤))
      (_hs_eq : ∀ a, s a = ∑ j : Fin (r + 1),
        NonDegenerateCurveEmbedding.scalarOfHom (emb.baseChange K).curve.str (M a j) •
          (emb.baseChange K).sections j)
      (hs_gen : GeneratesStalks s)
      (eC : Limits.pullback (curveFamily emb).str q ≅ (emb.baseChange K).curve.toScheme)
      (eI : Limits.pullback (incidenceCurve emb).str q ≅ projectiveSpaceOver 1 (Spec (.of K))),
      eC.hom ≫ (emb.baseChange K).curve.str = pullback.snd (curveFamily emb).str q ∧
      eI.hom ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) =
        pullback.snd (incidenceCurve emb).str q ∧
      eC.hom ≫ toProjectiveSpaceOver s hs_gen (emb.baseChange K).curve.str =
        pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
          (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ eI.hom := by
  obtain ⟨U, x, hx⟩ := (incidenceBaseCover emb).exists_eq (q default)
  have hrange : Set.range q.base ⊆ Set.range U.1.ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w default, ← hx]
    exact ⟨x, rfl⟩
  let qU : Spec (.of K) ⟶ U.1.toScheme := IsOpenImmersion.lift U.1.ι q hrange
  have hqU : qU ≫ U.1.ι = q := IsOpenImmersion.lift_fac U.1.ι q hrange
  obtain ⟨hgen_pb, eC1, eI, heC1_str, heI_str, hcomm1⟩ :=
    universalProjection_pullback_iso_chart emb q U qU hqU
  let M_Γ := chartMatrix2 emb.one_le_rank U.idx (qU ≫ U.toChartDomain)
  let M : Matrix (Fin 2) (Fin (r + 1)) K := M_Γ.map (Scheme.ΓSpecIso (.of K)).hom
  have hM_unit : IsUnit (M.submatrix id
      (U.idx ∘ Fin.cast (by have := emb.one_le_rank; omega : 2 = (r + 1) - (r - 1)))).det := by
    have hsub : M.submatrix id
        (U.idx ∘ Fin.cast (by have := emb.one_le_rank; omega : 2 = (r + 1) - (r - 1))) = 1 := by
      ext a b
      have hself := congrFun (congrFun (chartMatrix2_self emb.one_le_rank U.idx
        (qU ≫ U.toChartDomain)) a) b
      have hself' : (M_Γ.submatrix id
          (U.idx ∘ Fin.cast (by have := emb.one_le_rank; omega : 2 = (r + 1) - (r - 1))) a b) =
          (1 : Matrix (Fin 2) (Fin 2) Γ(Spec (.of K), ⊤)) a b :=
        hself
      dsimp only [M]
      change (Scheme.ΓSpecIso (.of K)).hom
        (M_Γ.submatrix id (U.idx ∘ Fin.cast _) a b) = (1 : Matrix (Fin 2) (Fin 2) K) a b
      rw [hself']
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    rw [hsub, Matrix.det_one]
    exact isUnit_one
  let pK_pb : Limits.pullback (q ≫ basePointFreeOver emb) emb.curve.str ⟶ Spec (.of K) :=
    pullback.fst _ _
  let pC_pb : Limits.pullback (q ≫ basePointFreeOver emb) emb.curve.str ⟶ emb.curve.toScheme :=
    pullback.snd _ _
  let pK_bc : (emb.baseChange K).curve.toScheme ⟶ Spec (.of K) := (emb.baseChange K).curve.str
  let pC_bc : (emb.baseChange K).curve.toScheme ⟶ emb.curve.toScheme :=
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k K))) emb.curve.str
  let eBC : Limits.pullback (q ≫ basePointFreeOver emb) emb.curve.str ≅
      (emb.baseChange K).curve.toScheme :=
    { hom := pullback.lift pK_pb pC_pb (by
        dsimp only [pK_pb, pC_pb]
        rw [← hq, pullback.condition])
      inv := pullback.lift pK_bc pC_bc (by
        dsimp only [pK_bc, pC_bc, SmoothCurve.baseChange, NonDegenerateCurveEmbedding.baseChange]
        rw [hq, pullback.condition])
      hom_inv_id := by
        dsimp only [pK_pb, pC_pb, pK_bc, pC_bc, SmoothCurve.baseChange,
          NonDegenerateCurveEmbedding.baseChange]
        apply pullback.hom_ext <;> simp
      inv_hom_id := by
        dsimp only [pK_pb, pC_pb, pK_bc, pC_bc, SmoothCurve.baseChange,
          NonDegenerateCurveEmbedding.baseChange]
        apply pullback.hom_ext <;> simp }
  have heBC_hom_fst : eBC.hom ≫ pK_bc = pK_pb := pullback.lift_fst _ _ _
  have heBC_inv_fst : eBC.inv ≫ pK_pb = pK_bc := pullback.lift_fst _ _ _
  have heBC_inv_snd : eBC.inv ≫ pC_pb = pC_bc := pullback.lift_snd _ _ _
  let σ_pb : Fin 2 → Γ((Scheme.Modules.pullback pC_pb).obj emb.bundle, ⊤) := fun a =>
    ∑ j : Fin (r + 1), pK_pb.appTop (M_Γ a j) • pullbackGlobalSections pC_pb emb.bundle (emb.sections j)
  let s : Fin 2 → Γ((emb.baseChange K).bundle, ⊤) := fun a =>
    ∑ j : Fin (r + 1), NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a j) •
      (emb.baseChange K).sections j
  have hs_eq : ∀ a, s a = ∑ j : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a j) • (emb.baseChange K).sections j :=
    fun _ => rfl
  have hcoeff : ∀ a j, (eBC.inv.appTop (pK_pb.appTop (M_Γ a j))) =
      NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a j) := by
    intro a j
    change (pK_pb.appTop ≫ eBC.inv.appTop) (M_Γ a j) =
      pK_bc.appTop ((Scheme.ΓSpecIso (.of K)).inv ((Scheme.ΓSpecIso (.of K)).hom (M_Γ a j)))
    rw [← Scheme.Hom.comp_appTop, heBC_inv_fst]
    congr 1
    exact ((Scheme.ΓSpecIso (.of K)).hom_inv_id_apply (M_Γ a j)).symm
  have hnv : ∀ a : Fin 2,
      nvOpen ((Scheme.Modules.pullback eBC.inv).obj ((Scheme.Modules.pullback pC_pb).obj emb.bundle))
        (pullbackGlobalSections eBC.inv _ (σ_pb a)) =
        nvOpen (emb.baseChange K).bundle (s a) := fun a =>
    nvOpen_pullback_linearComb_eq eBC.inv pC_pb pC_bc heBC_inv_snd emb.sections emb.generates
      (fun a' j => pK_pb.appTop (M_Γ a' j))
      (fun a' j => NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a' j))
      (fun a' j => (hcoeff a' j).symm) a
  have hs_gen : GeneratesStalks s := by
    have hpb := AlgebraicGeometry.generatesStalks_pullbackGlobalSections' eBC.inv
      ((Scheme.Modules.pullback pC_pb).obj emb.bundle) σ_pb hgen_pb
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem s fun w => ?_
    obtain ⟨a, ha⟩ := exists_mem_nvCover_of_generatesStalks _ hpb w
    exact ⟨a, (hnv a).le ha⟩
  have hproj_eq : eBC.inv ≫ toProjectiveSpaceOver σ_pb hgen_pb pK_pb =
      toProjectiveSpaceOver s hs_gen pK_bc := by
    apply pullback.hom_ext
    · rw [Category.assoc, toProjectiveSpaceOver_fst, heBC_inv_fst, toProjectiveSpaceOver_fst]
    · rw [Category.assoc, toProjectiveSpaceOver_snd, toProjectiveSpaceOver_snd]
      let t_pb : GeneratingTuple (Limits.pullback (q ≫ basePointFreeOver emb) emb.curve.str) 1 :=
        ⟨(Scheme.Modules.pullback pC_pb).obj emb.bundle, inferInstance, σ_pb, hgen_pb⟩
      have hcomp_pts : eBC.inv ≫ toProjectiveSpaceAtUniverse σ_pb hgen_pb =
          toProjectiveSpaceAtUniverse (pullbackTuple eBC.inv t_pb).coord
            (pullbackTuple eBC.inv t_pb).generates :=
        comp_toProjectiveSpaceAtUniverse eBC.inv t_pb
      rw [hcomp_pts]
      refine toProjectiveSpaceAtUniverse_eq_of_crossMultiplies _ _ ?_
      exact crossMultiplies_pullback_linearComb eBC.inv pC_pb pC_bc heBC_inv_snd
        emb.sections emb.generates
        (fun a' j => pK_pb.appTop (M_Γ a' j))
        (fun a' j => NonDegenerateCurveEmbedding.scalarOfHom pK_bc (M a' j))
        (fun a' j => (hcoeff a' j).symm)
  refine ⟨M, U.idx, hM_unit, s, hs_eq, hs_gen, eC1.trans eBC, eI, ?_, heI_str, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, heBC_hom_fst, heC1_str]
  · have hproj_eq' : toProjectiveSpaceOver σ_pb hgen_pb pK_pb =
        eBC.hom ≫ toProjectiveSpaceOver s hs_gen pK_bc := by
      rw [← hproj_eq, ← Category.assoc, eBC.hom_inv_id, Category.id_comp]
    rw [Iso.trans_hom, Category.assoc, ← hproj_eq', hcomm1]

set_option backward.isDefEq.respectTransparency false in
/-- `universalProjection emb` is locally quasi-finite. -/
instance locallyQuasiFinite_universalProjection {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    LocallyQuasiFinite (universalProjection emb) := by
  refine LocallyQuasiFinite.of_finite_preimage_singleton (universalProjection emb) fun y => ?_
  let G0 := (basePointFreeOpen emb).toScheme
  let x : G0 := (incidenceCurve emb).str y
  let K := G0.residueField x
  let q : Spec (.of K) ⟶ G0 := G0.fromSpecResidueField x
  let _ : Algebra k K := (Spec.preimage (q ≫ basePointFreeOver emb)).hom.toAlgebra
  have hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
    (Spec.map_preimage (q ≫ basePointFreeOver emb)).symm
  obtain ⟨M, ι, hM_unit, s, hs_eq, hs_gen, eC, eI, _, _, hcomm⟩ :=
    universalProjection_fibre_iso_pencil emb q hq
  let pK := toProjectiveSpaceOver s hs_gen (emb.baseChange K).curve.str
  have hfin := (finite_preimage_singleton_and_surjective_of_pencil (emb.baseChange K) M ι hM_unit
    hs_eq hs_gen).1
  have hy_mem : y ∈ Set.range ((incidenceCurve emb).str.fiberι x) := by
    rw [(incidenceCurve emb).str.range_fiberι x]
    rfl
  obtain ⟨y', hy'⟩ := hy_mem
  have hsub : (universalProjection emb) ⁻¹' {y} ⊆
      ((curveFamily emb).str.fiberι x).base ''
        ((eC.hom ≫ pK) ⁻¹' {eI.hom y'}) := by
    intro z hz
    have hz_mem : z ∈ Set.range ((curveFamily emb).str.fiberι x) := by
      rw [(curveFamily emb).str.range_fiberι x]
      change (curveFamily emb).str z = x
      have hzo : ((universalProjection emb ≫ (incidenceCurve emb).str) z) =
          (incidenceCurve emb).str y := by
        change (incidenceCurve emb).str (universalProjection emb z) = _
        rw [(hz : universalProjection emb z = y)]
      simpa [universalProjection_over] using hzo
    obtain ⟨z', rfl⟩ := hz_mem
    refine ⟨z', ?_, rfl⟩
    change (eC.hom ≫ pK) z' = eI.hom y'
    have hmap : pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) z' = y' := by
      apply ((incidenceCurve emb).str.fiberι x).isEmbedding.injective
      have hfst : pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
            (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
            pullback.fst (incidenceCurve emb).str q =
          pullback.fst (curveFamily emb).str q ≫ universalProjection emb :=
        pullback.lift_fst _ _ _
      change ((pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
          (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        pullback.fst (incidenceCurve emb).str q) z') = (incidenceCurve emb).str.fiberι x y'
      rw [hfst, hy']
      exact hz
    have hcommz := congrArg (fun φ : (curveFamily emb).str.fiber x ⟶ projectiveSpaceOver 1 (Spec (.of K)) =>
      φ z') hcomm
    have heI_pt : eI.hom ((pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp)) z') = eI.hom y' :=
      congrArg (eI.hom) hmap
    exact hcommz.trans heI_pt
  have hfib_fin : ((eC.hom ≫ pK) ⁻¹' {eI.hom y'}).Finite := by
    have heq : (eC.hom ≫ pK) ⁻¹' {eI.hom y'} = eC.hom.base ⁻¹' (pK ⁻¹' {eI.hom y'}) := rfl
    rw [heq]
    exact (hfin (eI.hom y')).preimage eC.hom.homeomorph.injective.injOn
  exact (hfib_fin.image _).subset hsub

/-- `universalProjection emb` is flat, by the banned-free Tag `0BWJ` miracle flatness lemma. -/
instance flat_universalProjection {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    Flat (universalProjection emb) := by
  have _ : IsLocallyNoetherian (basePointFreeOpen emb).toScheme :=
    isLocallyNoetherian_of_isOpenImmersion (basePointFreeOpen emb).ι
  have _ : SmoothOfRelativeDimension 1 (universalProjection emb ≫ (incidenceCurve emb).str) := by
    rw [universalProjection_over]
    exact (curveFamily emb).smoothRelDim
  exact flat_of_locallyQuasiFinite_smooth (incidenceCurve emb).str (universalProjection emb) 1

set_option backward.isDefEq.respectTransparency false in
/-- `universalProjection emb` is surjective. -/
theorem surjective_universalProjection {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    Surjective (universalProjection emb) := by
  rw [surjective_iff]
  intro y
  let G0 := (basePointFreeOpen emb).toScheme
  let x : G0 := (incidenceCurve emb).str y
  let K := G0.residueField x
  let q : Spec (.of K) ⟶ G0 := G0.fromSpecResidueField x
  let _ : Algebra k K := (Spec.preimage (q ≫ basePointFreeOver emb)).hom.toAlgebra
  have hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
    (Spec.map_preimage (q ≫ basePointFreeOver emb)).symm
  obtain ⟨M, ι, hM_unit, s, hs_eq, hs_gen, eC, eI, _, _, hcomm⟩ :=
    universalProjection_fibre_iso_pencil emb q hq
  let pK := toProjectiveSpaceOver s hs_gen (emb.baseChange K).curve.str
  have hsurj := (finite_preimage_singleton_and_surjective_of_pencil (emb.baseChange K) M ι hM_unit
    hs_eq hs_gen).2
  have hy_mem : y ∈ Set.range ((incidenceCurve emb).str.fiberι x) := by
    rw [(incidenceCurve emb).str.range_fiberι x]
    rfl
  obtain ⟨y', hy'⟩ := hy_mem
  obtain ⟨w, hw⟩ := ((surjective_iff pK).mp hsurj) (eI.hom y')
  let z' : ↥(Limits.pullback (curveFamily emb).str q) := eC.inv w
  refine ⟨(curveFamily emb).str.fiberι x z', ?_⟩
  have hmap : pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
      (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) z' = y' := by
    apply eI.hom.homeomorph.injective
    have hcommz := congrArg (fun φ : Limits.pullback (curveFamily emb).str q ⟶
        projectiveSpaceOver 1 (Spec (.of K)) => φ z') hcomm
    have hez : eC.hom z' = w := by
      change (eC.inv ≫ eC.hom) w = w
      simp
    change (pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ eI.hom) z' = eI.hom y'
    rw [← hcommz]
    change pK (eC.hom z') = eI.hom y'
    rw [hez, hw]
  have hfst : pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        pullback.fst (incidenceCurve emb).str q =
      pullback.fst (curveFamily emb).str q ≫ universalProjection emb :=
    pullback.lift_fst _ _ _
  change (pullback.fst (curveFamily emb).str q ≫ universalProjection emb) z' = y
  rw [← hfst]
  change (incidenceCurve emb).str.fiberι x
    (pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
      (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) z') = y
  rw [hmap, hy']

/-- `universalProjection emb` is finite. -/
instance isFinite_universalProjection {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    IsFinite (universalProjection emb) :=
  IsFinite.of_isProper_of_locallyQuasiFinite (universalProjection emb)

/-- `basePointFreeOpen emb` is locally Noetherian. -/
instance isLocallyNoetherian_basePointFreeOpen {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    IsLocallyNoetherian (basePointFreeOpen emb).toScheme :=
  isLocallyNoetherian_of_isOpenImmersion (basePointFreeOpen emb).ι

/-- The base-point-free locus `G°` is preconnected. -/
theorem preconnectedSpace_basePointFreeOpen {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    PreconnectedSpace (basePointFreeOpen emb).toScheme := by
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  have hU1 : IsOpen ((basePointFreeOpen emb).ι.base '' s) :=
    (basePointFreeOpen emb).ι.isOpenEmbedding.isOpenMap s hs.isOpen
  have hU2 : IsOpen ((basePointFreeOpen emb).ι.base '' sᶜ) :=
    (basePointFreeOpen emb).ι.isOpenEmbedding.isOpenMap sᶜ hs.compl.isOpen
  by_cases h1 : ((basePointFreeOpen emb).ι.base '' s).Nonempty
  · right
    by_contra hs_ne
    have h2 : ((basePointFreeOpen emb).ι.base '' sᶜ).Nonempty := by
      have : sᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hc => hs_ne (Set.compl_empty_iff.mp hc)
      exact this.image _
    have _ : IrreducibleSpace (schemeOver (r - 1) (r + 1) (Spec (.of k))) := inferInstance
    obtain ⟨y, _, hy1, hy2⟩ :=
      (IrreducibleSpace.isIrreducible_univ _).isPreirreducible _ _ hU1 hU2 (by simpa using h1)
        (by simpa using h2)
    obtain ⟨x1, hx1, hfx1⟩ := hy1
    obtain ⟨x2, hx2, hfx2⟩ := hy2
    have hx_eq : x1 = x2 :=
      (basePointFreeOpen emb).ι.isOpenEmbedding.injective (hfx1.trans hfx2.symm)
    exact hx2 (hx_eq ▸ hx1)
  · left
    rw [Set.not_nonempty_iff_eq_empty] at h1
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hmem : (basePointFreeOpen emb).ι.base x ∈ (basePointFreeOpen emb).ι.base '' s :=
      ⟨x, hx, rfl⟩
    rw [h1] at hmem
    exact hmem

/-- The incidence variety `I` is preconnected. -/
theorem preconnectedSpace_incidenceCurve {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    PreconnectedSpace (incidenceCurve emb).toScheme := by
  have _ : PreconnectedSpace (basePointFreeOpen emb).toScheme :=
    preconnectedSpace_basePointFreeOpen emb
  let f : (incidenceCurve emb).toScheme ⟶ (basePointFreeOpen emb).toScheme :=
    (incidenceCurve emb).str
  have hsurj : Function.Surjective f.base := by
    intro x
    let K := (basePointFreeOpen emb).toScheme.residueField x
    let q := (basePointFreeOpen emb).toScheme.fromSpecResidueField x
    obtain ⟨e, _⟩ := incidenceToBase_pullback_iso_projectiveLine emb q
    have _ : IsIntegral (projectiveSpaceOver 1 (Spec (.of K))) :=
      isIntegral_projectiveSpace_one K
    let w : projectiveSpaceOver 1 (Spec (.of K)) := Nonempty.some inferInstance
    refine ⟨pullback.fst (incidenceToBase emb) q (e.inv w), ?_⟩
    have hcond := congrArg (fun φ : Limits.pullback (incidenceToBase emb) q ⟶
        (basePointFreeOpen emb).toScheme =>
      φ (e.inv w)) (pullback.condition (f := incidenceToBase emb) (g := q))
    change incidenceToBase emb (pullback.fst (incidenceToBase emb) q (e.inv w)) =
      q (pullback.snd (incidenceToBase emb) q (e.inv w)) at hcond
    change incidenceToBase emb (pullback.fst (incidenceToBase emb) q (e.inv w)) = x
    rw [hcond, Subsingleton.elim (pullback.snd (incidenceToBase emb) q (e.inv w)) default]
    exact (basePointFreeOpen emb).toScheme.fromSpecResidueField_apply x default
  have hfib : ∀ x : (basePointFreeOpen emb).toScheme, _root_.IsPreconnected (f.base ⁻¹' {x}) := by
    intro x
    rw [← f.range_fiberι x]
    have hconn : ConnectedSpace (f.fiber x) := by
      let K := (basePointFreeOpen emb).toScheme.residueField x
      let q := (basePointFreeOpen emb).toScheme.fromSpecResidueField x
      obtain ⟨e, _⟩ := incidenceToBase_pullback_iso_projectiveLine emb q
      have hc : ConnectedSpace (projectiveSpaceOver 1 (Spec (.of K))) := by
        have _ : IsIntegral (projectiveSpaceOver 1 (Spec (.of K))) :=
          isIntegral_projectiveSpace_one K
        infer_instance
      exact e.symm.hom.homeomorph.connectedSpace_iff.mp hc
    have himg : _root_.IsPreconnected (Set.range (f.fiberι x).base) := by
      simpa [Set.image_univ] using isPreconnected_univ.image (f.fiberι x).base
        (f.fiberι x).continuous.continuousOn
    exact himg
  have _ : IsProper f := (incidenceCurve emb).proper
  have hcl : IsClosedMap f.base := f.isClosedMap
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  have hsplit : ∀ x : (basePointFreeOpen emb).toScheme, f.base ⁻¹' {x} ⊆ s ∨ f.base ⁻¹' {x} ⊆ sᶜ := by
    intro x
    exact (hfib x).subset_or_subset hs.isOpen hs.compl.isOpen disjoint_compl_right
      (fun z _ => Classical.em (z ∈ s))
  have hcl1 : IsClosed (f.base '' s) := hcl s hs.isClosed
  have hcl2 : IsClosed (f.base '' sᶜ) := hcl sᶜ hs.compl.isClosed
  have hcompl : (f.base '' s)ᶜ = f.base '' sᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hsurj x
      refine ⟨y, ?_, hy⟩
      intro hys
      exact hx ⟨y, hys, hy⟩
    · rintro ⟨y, hyc, hy⟩ ⟨z, hzs, hz⟩
      rcases hsplit x with hsub | hsub
      · exact hyc (hsub (by simp [hy]))
      · exact hsub (by simp [hz]) hzs
  have hclopen : IsClopen (f.base '' s) :=
    ⟨hcl1, by rw [← isClosed_compl_iff, hcompl]; exact hcl2⟩
  rcases preconnectedSpace_iff_clopen.mp ‹PreconnectedSpace _› _ hclopen with h0 | huniv
  · left
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    have : f.base y ∈ f.base '' s := ⟨y, hy, rfl⟩
    rw [h0] at this
    exact this
  · right
    have hempty : f.base '' sᶜ = ∅ := by
      rw [← hcompl, huniv, Set.compl_univ]
    ext y
    simp only [Set.mem_univ, iff_true]
    by_contra hy
    have : f.base y ∈ f.base '' sᶜ := ⟨y, hy, rfl⟩
    rw [hempty] at this
    exact this

/-- Common finite locally free degree of `universalProjection emb`. -/
def universalDegree {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) : ℕ :=
  let _ := Classical.propDecidable (Nonempty (incidenceCurve emb).toScheme)
  if h : Nonempty (incidenceCurve emb).toScheme then
    (universalProjection emb).finrank h.some
  else 1

theorem universalDegree_pos {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) : 0 < universalDegree emb := by
  classical
  dsimp [universalDegree]
  split_ifs with h
  · have hge : ∀ y, 1 ≤ (universalProjection emb).finrank y :=
      (Scheme.Hom.one_le_finrank_iff_surjective (f := universalProjection emb)).mpr
        (surjective_universalProjection emb)
    exact hge h.some
  · exact Nat.one_pos

theorem universalProjection_finrank_eq {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) (y : (incidenceCurve emb).toScheme) :
    (universalProjection emb).finrank y = universalDegree emb := by
  have hne : Nonempty (incidenceCurve emb).toScheme := ⟨y⟩
  dsimp [universalDegree]
  rw [dite_eq_left hne]
  have _ : PreconnectedSpace (incidenceCurve emb).toScheme := preconnectedSpace_incidenceCurve emb
  exact (universalProjection emb).isLocallyConstant_finrank.apply_eq_of_isPreconnected
    isPreconnected_univ (Set.mem_univ y) (Set.mem_univ hne.some)

/-- The universal curve cover `p : C ×_k G° ⟶ I` over the base-point-free Grassmannian open `G°`. -/
def universalCurveCover {k : Type u} [Field k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    RelativeCurveCover (basePointFreeOpen emb).toScheme (curveFamily emb) (incidenceCurve emb) where
  toHom := universalProjection emb
  «over» := universalProjection_over emb
  deg := universalDegree emb
  deg_pos := universalDegree_pos emb
  flat := inferInstance
  finite := inferInstance
  finrank_eq := universalProjection_finrank_eq emb

set_option backward.isDefEq.respectTransparency false in
/-- Package an explicit basepoint-free pencil `M : Matrix (Fin 2) (Fin (r + 1)) K` with an
invertible `2 × 2` minor into a `CurveCover K embK.curve (projectiveLine K)`. -/
def pencilCurveCover {K : Type u} [Field K] {r : ℕ}
    (embK : NonDegenerateCurveEmbedding K r)
    (M : Matrix (Fin 2) (Fin (r + 1)) K)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (hM_unit : IsUnit (M.submatrix id
      (ι ∘ Fin.cast (by have := embK.one_le_rank; omega : 2 = (r + 1) - (r - 1)))).det)
    (s : Fin 2 → Γ(embK.bundle, ⊤))
    (hs_eq : ∀ a, s a = ∑ j : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str (M a j) • embK.sections j)
    (hs_gen : GeneratesStalks s) :
    CurveCover K embK.curve (projectiveLine K) :=
  let pK := toProjectiveSpaceOver s hs_gen embK.curve.str
  have hprop : IsProper pK := by
    have _ : IsProper (pK ≫ (projectiveLine K).str) := by
      rw [show pK ≫ (projectiveLine K).str = embK.curve.str from
        toProjectiveSpaceOver_fst s hs_gen embK.curve.str]
      exact embK.curve.proper
    have _ : IsProper (projectiveLine K).str := (projectiveLine K).proper
    have _ : IsSeparated (projectiveLine K).str := inferInstance
    exact IsProper.of_comp pK (projectiveLine K).str
  have hfs := finite_preimage_singleton_and_surjective_of_pencil embK M ι hM_unit hs_eq hs_gen
  have hlqf : LocallyQuasiFinite pK := LocallyQuasiFinite.of_finite_preimage_singleton pK hfs.1
  have hfin : IsFinite pK := IsFinite.of_isProper_of_locallyQuasiFinite pK
  have hlfp : LocallyOfFinitePresentation pK := by
    have _ : LocallyOfFinitePresentation (pK ≫ (projectiveLine K).str) := by
      rw [show pK ≫ (projectiveLine K).str = embK.curve.str from
        toProjectiveSpaceOver_fst s hs_gen embK.curve.str]
      have _ : Smooth embK.curve.str := SmoothOfRelativeDimension.smooth 1 _
      infer_instance
    have _ : LocallyOfFiniteType (projectiveLine K).str := by
      have _ : Smooth (projectiveLine K).str := SmoothOfRelativeDimension.smooth 1 _
      infer_instance
    exact locallyOfFinitePresentation_of_comp pK (projectiveLine K).str
  have hflat : Flat pK := by
    have _ : SmoothOfRelativeDimension 1 (pK ≫ (projectiveLine K).str) := by
      rw [show pK ≫ (projectiveLine K).str = embK.curve.str from
        toProjectiveSpaceOver_fst s hs_gen embK.curve.str]
      exact embK.curve.smoothRelDim
    exact flat_of_locallyQuasiFinite_smooth (projectiveLine K).str pK 1
  have hpre : PreconnectedSpace (projectiveLine K).toScheme := by
    have _ : IsIntegral (projectiveLine K).toScheme := smoothCurve_isIntegral (projectiveLine K)
    infer_instance
  let y₀ : (projectiveLine K).toScheme := Nonempty.some inferInstance
  { toHom := pK
    «over» := toProjectiveSpaceOver_fst s hs_gen embK.curve.str
    deg := pK.finrank y₀
    deg_pos := (Scheme.Hom.one_le_finrank_iff_surjective (f := pK)).mpr hfs.2 y₀
    flat := hflat
    finite := hfin
    finrank_eq := fun y => pK.isLocallyConstant_finrank.apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ y) (Set.mem_univ y₀) }

private theorem pencilCurveCover_toHom {K : Type u} [Field K] {r : ℕ}
    (embK : NonDegenerateCurveEmbedding K r)
    (M : Matrix (Fin 2) (Fin (r + 1)) K)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (hM_unit : IsUnit (M.submatrix id
      (ι ∘ Fin.cast (by have := embK.one_le_rank; omega : 2 = (r + 1) - (r - 1)))).det)
    (s : Fin 2 → Γ(embK.bundle, ⊤))
    (hs_eq : ∀ a, s a = ∑ j : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom embK.curve.str (M a j) • embK.sections j)
    (hs_gen : GeneratesStalks s) :
    (pencilCurveCover embK M ι hM_unit s hs_eq hs_gen).toHom =
      toProjectiveSpaceOver s hs_gen embK.curve.str :=
  rfl

/-- Explicit pencil-cover data realizing the fibre of `universalProjection emb` at a point `q`. -/
structure FibrePencilData {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme) where
  M : Matrix (Fin 2) (Fin (r + 1)) K
  ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1)
  hM_unit : IsUnit (M.submatrix id
    (ι ∘ Fin.cast (by have := emb.one_le_rank; omega : 2 = (r + 1) - (r - 1)))).det
  s : Fin 2 → Γ((emb.baseChange K).bundle, ⊤)
  hs_eq : ∀ a, s a = ∑ j : Fin (r + 1),
    NonDegenerateCurveEmbedding.scalarOfHom (emb.baseChange K).curve.str (M a j) •
      (emb.baseChange K).sections j
  hs_gen : GeneratesStalks s
  eC : Limits.pullback (curveFamily emb).str q ≅ (emb.baseChange K).curve.toScheme
  eI : Limits.pullback (incidenceCurve emb).str q ≅ projectiveSpaceOver 1 (Spec (.of K))
  heC_str : eC.hom ≫ (emb.baseChange K).curve.str = pullback.snd (curveFamily emb).str q
  heI_str : eI.hom ≫ (projectiveSpaceOver 1 (Spec (.of K)) ↘ Spec (.of K)) =
    pullback.snd (incidenceCurve emb).str q
  hcomm : eC.hom ≫ toProjectiveSpaceOver s hs_gen (emb.baseChange K).curve.str =
    pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
      (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ eI.hom

/-- Extract a chosen `FibrePencilData` from `universalProjection_fibre_iso_pencil`. -/
def fibrePencilData {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
    (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    FibrePencilData emb q :=
  Classical.choice <| by
    obtain ⟨M, ι, hM_unit, s, hs_eq, hs_gen, eC, eI, heC, heI, hcomm⟩ :=
      universalProjection_fibre_iso_pencil emb q hq
    exact ⟨⟨M, ι, hM_unit, s, hs_eq, hs_gen, eC, eI, heC, heI, hcomm⟩⟩

/-- Specialization of `universalCurveCover emb` at a `K`-point `q : Spec K ⟶ G°` over `Spec k`,
packaged as a `CurveCover K (emb.curve.baseChange K) (projectiveLine K)`. -/
def curveCoverOfPoint {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
    (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    CurveCover K (emb.curve.baseChange K) (projectiveLine K) :=
  let d := fibrePencilData emb q hq
  pencilCurveCover (emb.baseChange K) d.M d.ι d.hM_unit d.s d.hs_eq d.hs_gen

private theorem isSimplyBranched_fibre_iff_pencilCurveCover {k K : Type u} [Field k] [Field K]
    [Algebra k K] {r : ℕ} (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
    (M : Matrix (Fin 2) (Fin (r + 1)) K)
    (ι : Fin ((r + 1) - (r - 1)) ↪ Fin (r + 1))
    (hM_unit : IsUnit (M.submatrix id
      (ι ∘ Fin.cast (by have := (emb.baseChange K).one_le_rank; omega : 2 = (r + 1) - (r - 1)))).det)
    (s : Fin 2 → Γ((emb.baseChange K).bundle, ⊤))
    (hs_eq : ∀ a, s a = ∑ j : Fin (r + 1),
      NonDegenerateCurveEmbedding.scalarOfHom (emb.baseChange K).curve.str (M a j) •
        (emb.baseChange K).sections j)
    (hs_gen : GeneratesStalks s)
    (eC : Limits.pullback (curveFamily emb).str q ≅ (emb.baseChange K).curve.toScheme)
    (eI : Limits.pullback (incidenceCurve emb).str q ≅ projectiveSpaceOver 1 (Spec (.of K)))
    (hcomm : eC.hom ≫ toProjectiveSpaceOver s hs_gen (emb.baseChange K).curve.str =
      pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ eI.hom) :
    ((universalCurveCover emb).fibre q).IsSimplyBranched ↔
      (pencilCurveCover (emb.baseChange K) M ι hM_unit s hs_eq hs_gen).IsSimplyBranched := by
  let symC := Limits.pullbackSymmetry q (curveFamily emb).str
  let symI := Limits.pullbackSymmetry q (incidenceCurve emb).str
  let eI_line : Limits.pullback (incidenceCurve emb).str q ≅ (projectiveLine K).toScheme := eI
  let eC' : ((curveFamily emb).fibre q).toScheme ≅ (emb.baseChange K).curve.toScheme :=
    symC.trans eC
  let eI' : ((incidenceCurve emb).fibre q).toScheme ≅ (projectiveLine K).toScheme :=
    symI.trans eI_line
  have hsym : ((universalCurveCover emb).fibre q).toHom ≫ symI.hom =
      symC.hom ≫ Limits.pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
        (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    dsimp only [RelativeCurveCover.fibre, RelativeCurveCover.baseChange,
      RelativeSmoothCurve.fibre, symC, symI]
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd,
        Category.assoc symC.hom, pullback.lift_fst, ← Category.assoc,
        pullbackSymmetry_hom_comp_fst]
      rfl
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst,
        Category.assoc symC.hom, pullback.lift_snd, Category.comp_id, Category.comp_id,
        pullbackSymmetry_hom_comp_snd]
  have hcomm_line :
      eC.hom ≫ (pencilCurveCover (emb.baseChange K) M ι hM_unit s hs_eq hs_gen).toHom =
        Limits.pullback.map (curveFamily emb).str q (incidenceCurve emb).str q
          (universalProjection emb) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ eI_line.hom :=
    hcomm
  have hcomm' : ((universalCurveCover emb).fibre q).toHom ≫ eI'.hom =
      eC'.hom ≫ (pencilCurveCover (emb.baseChange K) M ι hM_unit s hs_eq hs_gen).toHom := by
    have h1 : ((universalCurveCover emb).fibre q).toHom ≫ eI'.hom =
        (((universalCurveCover emb).fibre q).toHom ≫ symI.hom) ≫ eI_line.hom := by
      dsimp only [eI', RelativeCurveCover.fibre, RelativeCurveCover.baseChange,
        RelativeSmoothCurve.fibre]
      rw [Iso.trans_hom, ← Category.assoc]
    have h4 : symC.hom ≫
          (eC.hom ≫ (pencilCurveCover (emb.baseChange K) M ι hM_unit s hs_eq hs_gen).toHom) =
        eC'.hom ≫ (pencilCurveCover (emb.baseChange K) M ι hM_unit s hs_eq hs_gen).toHom := by
      dsimp only [eC', RelativeSmoothCurve.fibre]
      rw [Iso.trans_hom, Category.assoc]
    dsimp only [RelativeSmoothCurve.fibre] at h1 hsym h4 ⊢
    refine h1.trans ?_
    refine (congrArg (· ≫ eI_line.hom) hsym).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (symC.hom ≫ ·) hcomm_line.symm).trans ?_
    exact h4
  constructor
  · intro h
    exact CurveCover.isSimplyBranched_of_isoCover ((universalCurveCover emb).fibre q)
      _ eC' eI' hcomm' h
  · intro h
    refine CurveCover.isSimplyBranched_of_isoCover _ ((universalCurveCover emb).fibre q)
      eC'.symm eI'.symm ?_ h
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← hcomm',
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `((universalCurveCover emb).fibre q).IsSimplyBranched` is equivalent to
`(curveCoverOfPoint emb q hq).IsSimplyBranched`. -/
theorem isSimplyBranched_universalCurveCover_fibre_iff_point {k K : Type u}
    [Field k] [Field K] [Algebra k K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
    (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    ((universalCurveCover emb).fibre q).IsSimplyBranched ↔
      (curveCoverOfPoint emb q hq).IsSimplyBranched := by
  dsimp only [curveCoverOfPoint]
  let d := fibrePencilData emb q hq
  exact isSimplyBranched_fibre_iff_pencilCurveCover emb q d.M d.ι d.hM_unit d.s d.hs_eq d.hs_gen
    d.eC d.eI d.hcomm

set_option backward.isDefEq.respectTransparency false in
/-- The `simplyBranchedLocus` is independent of field extension at any `K`-point `q : Spec K ⟶ G°`:
`((universalCurveCover emb).fibre q).IsSimplyBranched` holds iff the stalk-fibre at `q default`
is simply branched. -/
theorem isSimplyBranched_fibre_iff_residueField {k K : Type u} [Field k] [Field K] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme) :
    ((universalCurveCover emb).fibre q).IsSimplyBranched ↔
      ((universalCurveCover emb).fibre
        ((basePointFreeOpen emb).toScheme.fromSpecResidueField (q default))).IsSimplyBranched := by
  let s : (basePointFreeOpen emb).toScheme := q (IsLocalRing.closedPoint K)
  have hs_eq : s = q default := congrArg q (Subsingleton.elim _ _)
  rw [← hs_eq]
  let κ := IsLocalRing.ResidueField ((basePointFreeOpen emb).toScheme.presheaf.stalk s)
  let qs : Spec (.of κ) ⟶ (basePointFreeOpen emb).toScheme :=
    (basePointFreeOpen emb).toScheme.fromSpecResidueField s
  let ψ : CommRingCat.of κ ⟶ CommRingCat.of K :=
    (basePointFreeOpen emb).toScheme.descResidueField (Scheme.stalkClosedPointTo q)
  have hq_fac : Spec.map ψ ≫ qs = q :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K
      (basePointFreeOpen emb).toScheme q
  let _ : Algebra κ K := ψ.hom.toAlgebra
  let cov := universalCurveCover emb
  let C_s := (curveFamily emb).fibre qs
  let D_s := (incidenceCurve emb).fibre qs
  let C_q := (curveFamily emb).fibre q
  let D_q := (incidenceCurve emb).fibre q
  let πs := cov.fibre qs
  let πq : CurveCover K C_q D_q := cov.fibre q
  let φκK := Spec.map (CommRingCat.ofHom (algebraMap κ K))
  have hφ_eq : φκK = Spec.map ψ := rfl
  have hC1 : IsPullback (pullback.snd qs (curveFamily emb).str) C_s.str
      (curveFamily emb).str qs :=
    (IsPullback.of_hasPullback qs (curveFamily emb).str).flip
  have hC2 : IsPullback (pullback.snd φκK C_s.str) (C_s.baseChange K).str C_s.str φκK :=
    (IsPullback.of_hasPullback φκK C_s.str).flip
  have hCpb : IsPullback
      (pullback.snd φκK C_s.str ≫ pullback.snd qs (curveFamily emb).str)
      (C_s.baseChange K).str (curveFamily emb).str q := by
    simpa [hφ_eq, hq_fac] using hC2.paste_horiz hC1
  have hD1 : IsPullback (pullback.snd qs (incidenceCurve emb).str) D_s.str
      (incidenceCurve emb).str qs :=
    (IsPullback.of_hasPullback qs (incidenceCurve emb).str).flip
  have hD2 : IsPullback (pullback.snd φκK D_s.str) (D_s.baseChange K).str D_s.str φκK :=
    (IsPullback.of_hasPullback φκK D_s.str).flip
  have hDpb : IsPullback
      (pullback.snd φκK D_s.str ≫ pullback.snd qs (incidenceCurve emb).str)
      (D_s.baseChange K).str (incidenceCurve emb).str q := by
    simpa [hφ_eq, hq_fac] using hD2.paste_horiz hD1
  let eC : (C_s.baseChange K).toScheme ≅ C_q.toScheme := hCpb.flip.isoPullback
  let eD : (D_s.baseChange K).toScheme ≅ D_q.toScheme := hDpb.flip.isoPullback
  have heC : eC.hom ≫ C_q.str = (C_s.baseChange K).str := hCpb.flip.isoPullback_hom_fst
  have heD : eD.hom ≫ D_q.str = (D_s.baseChange K).str := hDpb.flip.isoPullback_hom_fst
  have hcomm : (πs.baseChange K).toHom ≫ eD.hom = eC.hom ≫ πq.toHom := by
    apply pullback.hom_ext
    · have h_over_s : (πs.baseChange K).toHom ≫ (D_s.baseChange K).str = (C_s.baseChange K).str :=
        (πs.baseChange K).over
      have h_over_q : πq.toHom ≫ D_q.str = C_q.str := πq.over
      change ((πs.baseChange K).toHom ≫ eD.hom) ≫ D_q.str = (eC.hom ≫ πq.toHom) ≫ D_q.str
      rw [Category.assoc, heD, h_over_s, Category.assoc eC.hom, h_over_q, heC]
    · dsimp only [πs, πq, cov, CurveCover.baseChange, RelativeCurveCover.fibre,
        RelativeCurveCover.baseChange]
      rw [Category.assoc, hDpb.flip.isoPullback_hom_snd]
      rw [← Category.assoc _ (pullback.snd φκK D_s.str), pullback.lift_snd]
      rw [Category.assoc (pullback.snd φκK C_s.str), pullback.lift_snd]
      rw [Category.assoc eC.hom, pullback.lift_snd, ← Category.assoc eC.hom,
        hCpb.flip.isoPullback_hom_snd, Category.assoc]
  have hiso_iff : (πs.baseChange K).IsSimplyBranched ↔ πq.IsSimplyBranched := by
    constructor
    · exact CurveCover.isSimplyBranched_of_isoCover (πs.baseChange K) πq eC eD hcomm
    · refine CurveCover.isSimplyBranched_of_isoCover πq (πs.baseChange K)
        eC.symm eD.symm ?_
      rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← hcomm,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change πq.IsSimplyBranched ↔ πs.IsSimplyBranched
  rw [← hiso_iff, CurveCover.isSimplyBranched_baseChange_iff K πs]

/-- Decoupled interface for Lemma 2.11 (Zariski openness of the simply branched locus in a
relative curve cover), discharged unconditionally in `SimplyBranched.FixedSource` via
`SimplyBranched.isOpen_simplyBranched` from `SimplyBranched.Deformation.SimplyBranchedOpen`. -/
abbrev IsOpenSimplyBranchedHypothesis (k : Type u) [Field k] [CharZero k] : Prop :=
  ∀ {S : Scheme.{u}} (_sStr : S ⟶ Spec (.of k)) [IsLocallyNoetherian S]
    {X D : RelativeSmoothCurve S} (cov : RelativeCurveCover S X D),
    IsOpen { s : S | (cov.fibre (S.fromSpecResidueField s)).IsSimplyBranched }

/-- The simply branched locus inside the base-point-free Grassmannian open `G°`. -/
def simplyBranchedLocus {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r) :
    Set (basePointFreeOpen emb).toScheme :=
  { s | ((universalCurveCover emb).fibre
      ((basePointFreeOpen emb).toScheme.fromSpecResidueField s)).IsSimplyBranched }

/-- Openness of `Ω_C ⊆ G°` given the §2 deformation openness theorem (`IsOpenSimplyBranchedHypothesis k`). -/
theorem isOpen_simplyBranchedLocus {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (hOpen : IsOpenSimplyBranchedHypothesis k) :
    IsOpen (simplyBranchedLocus emb) :=
  hOpen (basePointFreeOver emb) (universalCurveCover emb)

/-- Openness of the image of `Ω_C` inside `Gr(r - 1, r + 1)_k`. -/
theorem isOpen_simplyBranchedLocus_grassmannian {k : Type u} [Field k] [CharZero k] {r : ℕ}
    (emb : NonDegenerateCurveEmbedding k r)
    (hOpen : IsOpenSimplyBranchedHypothesis k) :
    IsOpen ((basePointFreeOpen emb).ι.base '' simplyBranchedLocus emb) :=
  (basePointFreeOpen emb).ι.isOpenEmbedding.isOpenMap _ (isOpen_simplyBranchedLocus emb hOpen)

/-- Membership of `q default` in `simplyBranchedLocus emb` is equivalent to `curveCoverOfPoint emb q hq`
being simply branched. -/
theorem mem_simplyBranchedLocus_iff_point {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}
    [CharZero k] (emb : NonDegenerateCurveEmbedding k r)
    (q : Spec (.of K) ⟶ (basePointFreeOpen emb).toScheme)
    (hq : q ≫ basePointFreeOver emb = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    q default ∈ simplyBranchedLocus emb ↔ (curveCoverOfPoint emb q hq).IsSimplyBranched := by
  change ((universalCurveCover emb).fibre _).IsSimplyBranched ↔ _
  rw [← isSimplyBranched_fibre_iff_residueField emb q,
    isSimplyBranched_universalCurveCover_fibre_iff_point emb q hq]

end IncidenceVarietyAndOpenness

end SimplyBranched
