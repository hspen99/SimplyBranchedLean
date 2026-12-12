/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ComponentTraceInfChart
public import Mathlib.Algebra.Polynomial.Laurent
public import StacksFrontier.Algebra.Homology.RestrictScalarsHomology
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.ProjectiveLine
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
public import StacksFrontier.AlgebraicGeometry.ProjectiveCohomology.CechCohomologyIso
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.ModuleValuedAlternatingComparison
public import StacksFrontier.Topology.Sheaves.Cohomology.CechOfSheavesOfModules.SliceScalarAction

/-!
# Global Sections of Supported Ideal Sheaves and Genus of Hyperelliptic Curves

Provides:
1. `subschemeGlobalSectionsEquivQuotient`: `Γ(I.subscheme, ⊤) ≃ₐ[k] Γ(X, U) / I.ideal U` when
   `I.support ⊆ U` for an affine open `U`.
2. `subschemeGlobalSectionsEquivProd`: `Γ(I.subscheme, ⊤) ≃ₐ[k] (Γ(X, U₁) / I(U₁)) × (Γ(X, U₂) / I(U₂))`
   when `I.support ⊆ U₁ ∪ U₂` and `I.support ∩ U₁ ∩ U₂ = ∅`.
3. `genus_projectiveLine`: `genus (projectiveLine k).str = 0`.
4. `hyperelliptic_two_mul_genus_eq`: `2 * genus C.str = f.natDegree + f.natDegree % 2 - 2`,
   computed directly from the 2-open affine Čech complex of `{π⁻¹(𝔸¹), π⁻¹(U_∞)}` without
   Riemann–Hurwitz or Kähler differentials.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-! ## Section 1: Global Sections of Ideal Sheaves Supported in One or Two Affine Opens -/

/-- If `I.support ⊆ U` for an affine open `U`, then `Γ(I.subscheme, ⊤) ≃ₐ[k] Γ(X, U) / I.ideal U`. -/
def subschemeGlobalSectionsEquivQuotient {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (I : X.IdealSheafData) (U : X.affineOpens)
    (hsub : (I.support : Set X) ⊆ (U.1 : Set X)) :
    let _ : Algebra k Γ(I.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (I.subschemeι ≫ p).appTop).hom.toAlgebra
    let _ : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    Γ(I.subscheme, ⊤) ≃ₐ[k] (Γ(X, U.1) ⧸ I.ideal U) := by
  let _ : Algebra k Γ(I.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (I.subschemeι ≫ p).appTop).hom.toAlgebra
  let _ : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have hpre : I.subschemeι ⁻¹ᵁ U.1 = ⊤ := by
    refine TopologicalSpace.Opens.ext (Set.eq_univ_iff_forall.mpr fun z => ?_)
    exact hsub (by rw [← I.range_subschemeι]; exact ⟨z, rfl⟩)
  let eRing : Γ(I.subscheme, ⊤) ≃+* (Γ(X, U.1) ⧸ I.ideal U) :=
    (I.subscheme.presheaf.mapIso (eqToIso hpre).op ≪≫
      I.subschemeObjIso U).commRingCatIsoToRingEquiv
  refine AlgEquiv.ofRingEquiv (f := eRing) fun a => ?_
  have hnat := I.subschemeι.naturality (homOfLE (le_top : U.1 ≤ ⊤)).op
  have happ : I.subschemeι.app U.1 =
      CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)) ≫ (I.subschemeObjIso U).inv :=
    I.subschemeι_app U
  apply (I.subschemeObjIso U).commRingCatIsoToRingEquiv.symm.injective
  have h1 : ((I.subschemeObjIso U).inv (eRing (algebraMap k Γ(I.subscheme, ⊤) a))) =
      I.subscheme.presheaf.map (eqToHom hpre).op
        ((I.subschemeι ≫ p).appTop ((Scheme.ΓSpecIso (.of k)).inv a)) := by
    change ((I.subschemeObjIso U).hom ≫ (I.subschemeObjIso U).inv) _ = _
    rw [Iso.hom_inv_id]; rfl
  change (I.subschemeObjIso U).inv (eRing (algebraMap k Γ(I.subscheme, ⊤) a)) =
    (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)) ≫ (I.subschemeObjIso U).inv)
      (X.presheaf.map (homOfLE le_top).op (p.appTop ((Scheme.ΓSpecIso (.of k)).inv a)))
  rw [h1, ← happ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hn := congrArg (fun φ => φ (p.appTop ((Scheme.ΓSpecIso (.of k)).inv a))) hnat
  simp only [CommRingCat.comp_apply] at hn
  rw [hn]
  exact congrArg (fun m => I.subscheme.presheaf.map m _) (Subsingleton.elim _ _)

/-- If `I.support ⊆ U₁ ∪ U₂` and `I.support ∩ U₁ ∩ U₂ = ∅` for affine opens `U₁, U₂`, then
`Γ(I.subscheme, ⊤) ≃ₐ[k] (Γ(X, U₁) / I.ideal U₁) × (Γ(X, U₂) / I.ideal U₂)`. -/
def subschemeGlobalSectionsEquivProd {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (I : X.IdealSheafData) (U₁ U₂ : X.affineOpens)
    (hcov : (I.support : Set X) ⊆ (U₁.1 : Set X) ∪ (U₂.1 : Set X))
    (hdisj : (I.support : Set X) ∩ ((U₁.1 : Set X) ∩ (U₂.1 : Set X)) = ∅) :
    let _ : Algebra k Γ(I.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (I.subschemeι ≫ p).appTop).hom.toAlgebra
    let _ : Algebra k Γ(X, U₁.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    let _ : Algebra k Γ(X, U₂.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    Γ(I.subscheme, ⊤) ≃ₐ[k] ((Γ(X, U₁.1) ⧸ I.ideal U₁) × (Γ(X, U₂.1) ⧸ I.ideal U₂)) := by
  let _ : Algebra k Γ(I.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (I.subschemeι ≫ p).appTop).hom.toAlgebra
  let _ : Algebra k Γ(X, U₁.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  let _ : Algebra k Γ(X, U₂.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  let Z := I.subscheme
  let W₁ : Z.Opens := I.subschemeι ⁻¹ᵁ U₁.1
  let W₂ : Z.Opens := I.subschemeι ⁻¹ᵁ U₂.1
  have hsup : W₁ ⊔ W₂ = ⊤ := by
    refine TopologicalSpace.Opens.ext (Set.eq_univ_iff_forall.mpr fun z => ?_)
    exact hcov (by rw [← I.range_subschemeι]; exact ⟨z, rfl⟩)
  have hinf : W₁ ⊓ W₂ = ⊥ := by
    refine TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun z ⟨h1, h2⟩ => ?_)
    have hm : I.subschemeι z ∈ (I.support : Set X) ∩ ((U₁.1 : Set X) ∩ (U₂.1 : Set X)) :=
      ⟨by rw [← I.range_subschemeι]; exact ⟨z, rfl⟩, h1, h2⟩
    rw [hdisj] at hm; exact hm
  let Uf : Bool → Z.Opens := fun b => if b then W₁ else W₂
  have hcover : (⊤ : Z.Opens) ≤ iSup Uf := fun z _ => by
    rcases (TopologicalSpace.Opens.mem_sup.mp (hsup.symm ▸ trivial : z ∈ W₁ ⊔ W₂)) with h1 | h2
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, h1⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, h2⟩
  let r1 : Γ(Z, ⊤) →+* Γ(Z, W₁) := (Z.presheaf.map (homOfLE le_top : W₁ ⟶ ⊤).op).hom
  let r2 : Γ(Z, ⊤) →+* Γ(Z, W₂) := (Z.presheaf.map (homOfLE le_top : W₂ ⟶ ⊤).op).hom
  let fwd0 : Γ(Z, ⊤) →+* Γ(Z, W₁) × Γ(Z, W₂) := RingHom.prod r1 r2
  have hbij : Function.Bijective fwd0 := by
    constructor
    · intro s t hst
      have h1 : r1 s = r1 t := congrArg Prod.fst hst
      have h2 : r2 s = r2 t := congrArg Prod.snd hst
      let sf : ∀ b : Bool, ToType (Z.presheaf.obj (op (Uf b))) :=
        fun b => (Z.presheaf.map (homOfLE le_top : Uf b ⟶ ⊤).op) s
      have hcompat : TopCat.Presheaf.IsCompatible Z.presheaf Uf sf := fun i j => by
        dsimp only [sf]; simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
      obtain ⟨_, -, huniq⟩ := Z.sheaf.existsUnique_gluing' Uf ⊤ (fun b => homOfLE le_top)
        hcover sf hcompat
      exact (huniq s fun _ => rfl).trans
        (huniq t fun b => by cases b <;> [exact h2.symm; exact h1.symm]).symm
    · rintro ⟨s₁, s₂⟩
      let sf : ∀ b : Bool, ToType (Z.presheaf.obj (op (Uf b))) :=
        fun b => match b with | true => s₁ | false => s₂
      have hcompat : TopCat.Presheaf.IsCompatible Z.presheaf Uf sf := fun i j => by
        cases i <;> cases j
        · rfl
        · exact (CommRingCat.subsingleton_of_isTerminal
            (Z.sheaf.isTerminalOfEqEmpty (by change W₂ ⊓ W₁ = ⊥; rw [inf_comm, hinf]))).elim _ _
        · exact (CommRingCat.subsingleton_of_isTerminal
            (Z.sheaf.isTerminalOfEqEmpty hinf)).elim _ _
        · rfl
      obtain ⟨s, hs, -⟩ := Z.sheaf.existsUnique_gluing' Uf ⊤ (fun b => homOfLE le_top)
        hcover sf hcompat
      exact ⟨s, Prod.ext (hs true) (hs false)⟩
  let eProd : Γ(Z, ⊤) ≃+* (Γ(X, U₁.1) ⧸ I.ideal U₁) × (Γ(X, U₂.1) ⧸ I.ideal U₂) :=
    (RingEquiv.ofBijective fwd0 hbij).trans
      (RingEquiv.prodCongr (I.subschemeObjIso U₁).commRingCatIsoToRingEquiv
        (I.subschemeObjIso U₂).commRingCatIsoToRingEquiv)
  refine AlgEquiv.ofRingEquiv (f := eProd) fun a => ?_
  have hcomp_i : ∀ (U : X.affineOpens),
      (I.subschemeObjIso U).hom (Z.presheaf.map (homOfLE le_top).op
        ((I.subschemeι ≫ p).appTop ((Scheme.ΓSpecIso (.of k)).inv a))) =
      Ideal.Quotient.mk (I.ideal U)
        (X.presheaf.map (homOfLE le_top).op (p.appTop ((Scheme.ΓSpecIso (.of k)).inv a))) := fun U => by
    apply (I.subschemeObjIso U).commRingCatIsoToRingEquiv.symm.injective
    have h1 : (I.subschemeObjIso U).inv ((I.subschemeObjIso U).hom
        (Z.presheaf.map (homOfLE le_top).op
          ((I.subschemeι ≫ p).appTop ((Scheme.ΓSpecIso (.of k)).inv a)))) =
        Z.presheaf.map (homOfLE le_top).op
          ((I.subschemeι ≫ p).appTop ((Scheme.ΓSpecIso (.of k)).inv a)) := by
      change ((I.subschemeObjIso U).hom ≫ (I.subschemeObjIso U).inv) _ = _
      rw [Iso.hom_inv_id]; rfl
    change (I.subschemeObjIso U).inv ((I.subschemeObjIso U).hom _) =
      (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)) ≫ (I.subschemeObjIso U).inv)
        (X.presheaf.map (homOfLE le_top).op (p.appTop ((Scheme.ΓSpecIso (.of k)).inv a)))
    rw [h1, ← I.subschemeι_app U, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have hn := congrArg (fun φ => φ (p.appTop ((Scheme.ΓSpecIso (.of k)).inv a)))
      (I.subschemeι.naturality (homOfLE (le_top : U.1 ≤ ⊤)).op)
    simp only [CommRingCat.comp_apply] at hn
    rw [hn]
    exact congrArg (fun m => I.subscheme.presheaf.map m _) (Subsingleton.elim _ _)
  exact Prod.ext (hcomp_i U₁) (hcomp_i U₂)

/-! ## Section 2: Genus of `ℙ¹` and 2-Open Affine Čech Computation -/

/-- The genus of the projective line `ℙ¹_k` is zero. -/
lemma genus_projectiveLine (k : Type u) [Field k] :
    genus (projectiveLine k).str = 0 := by
  have hpb : IsPullback (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k 1)
      (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 1) (projectiveLine k).str
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) by simp]
    exact IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id]
      exact Stacks.AlgebraicGeometry.ProjPolyChart.projCompare_fst k 1⟩
  exact (@genus_baseChange k k _ _ _ _ _ (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k 1)
    (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 1)
    (projectiveLine k).str hpb (projectiveLine k).proper).symm.trans
      (Stacks.Curves.genus_projToSpecCoeff_one k)

/-- If a cochain complex `K` of `k`-vector spaces satisfies `Subsingleton (K.X 2)` and
`ψ : K.X 1 →ₗ[k] W` is surjective with `ker ψ = range (K.d 0 1)`, then
`dim_k H¹(K) = dim_k W`. -/
private lemma finrank_homology_one_of_subsingleton_X2 {k : Type u} [Field k]
    (K : CochainComplex (ModuleCat.{u} k) ℕ) (hsub : Subsingleton (K.X 2))
    {W : Type u} [AddCommGroup W] [Module k W]
    (ψ : K.X 1 →ₗ[k] W) (hsurj : Function.Surjective ψ)
    (hker : LinearMap.ker ψ = LinearMap.range (K.d 0 1).hom) :
    Module.finrank k (K.homology 1) = Module.finrank k W := by
  have hd12 : K.d 1 2 = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => hsub.elim _ _
  let iso : K.homology 1 ≅
      ModuleCat.of k ((K.sc' 0 1 2).X₂ ⧸ LinearMap.range (K.sc' 0 1 2).f.hom) :=
    K.isoHomologyι 1 2 (by simp) hd12 ≪≫
      K.opcyclesIsoSc' 0 1 2 (by simp) (by simp) ≪≫
      ShortComplex.moduleCatOpcyclesIso _
  let eqQuot : ((K.sc' 0 1 2).X₂ ⧸ LinearMap.range (K.sc' 0 1 2).f.hom) ≃ₗ[k] W :=
    (Submodule.quotEquivOfEq _ _ (by
      change LinearMap.range (K.d 0 1).hom = LinearMap.ker ψ
      exact hker.symm)).trans
      (LinearMap.quotKerEquivOfSurjective ψ hsurj)
  exact (iso.toLinearEquiv.trans eqQuot).finrank_eq

/-- Composition of two presheaf restriction maps along inclusions of opens. -/
private lemma presheaf_map_comp_apply {X : Scheme.{u}} {U V W : X.Opens}
    (hUV : V ≤ U) (hVW : W ≤ V) (x : Γ(X, U)) :
    X.presheaf.map (homOfLE hVW).op (X.presheaf.map (homOfLE hUV).op x) =
      X.presheaf.map (homOfLE (hVW.trans hUV)).op x := by
  change (X.presheaf.map (homOfLE hUV).op ≫ X.presheaf.map (homOfLE hVW).op) x = _
  rw [← Functor.map_comp]
  exact congrArg (fun m => X.presheaf.map m x) (Subsingleton.elim _ _)

/-- Round-trip restriction along mutually contained opens is the identity. -/
private lemma presheaf_map_comp_id_apply {X : Scheme.{u}} {U V : X.Opens}
    (h1 : V ≤ U) (h2 : U ≤ V) (x : Γ(X, U)) :
    X.presheaf.map (homOfLE h2).op (X.presheaf.map (homOfLE h1).op x) = x := by
  change (X.presheaf.map (homOfLE h1).op ≫ X.presheaf.map (homOfLE h2).op) x = x
  rw [← Functor.map_comp,
    show (homOfLE h1).op ≫ (homOfLE h2).op = 𝟙 (op U) from Subsingleton.elim _ _,
    X.presheaf.map_id]
  rfl

/-- **2-open affine Čech formula for the genus**: if `X` is covered by two affine opens `V0, V1`
with affine intersection `V0 ⊓ V1`, and `ψ : Γ(X, V0 ⊓ V1) →ₗ[k] W` is surjective with kernel
consisting of elements `res1 b - res0 a`, then `genus f = dim_k W`. -/
private lemma genus_eq_finrank_of_two_affine_cover {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (V0 V1 : X.Opens)
    (hV0aff : IsAffineOpen V0) (hV1aff : IsAffineOpen V1) (hV01aff : IsAffineOpen (V0 ⊓ V1))
    (hsup : V0 ⊔ V1 = ⊤)
    {W : Type u} [AddCommGroup W] [Module k W]
    (ψ : let _ : Algebra k Γ(X, V0 ⊓ V1) :=
           ((X.presheaf.map (homOfLE (le_top : V0 ⊓ V1 ≤ ⊤)).op).hom.comp
             ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).toAlgebra
         Γ(X, V0 ⊓ V1) →ₗ[k] W)
    (hsurj : Function.Surjective ψ)
    (hker : ∀ z : Γ(X, V0 ⊓ V1), ψ z = 0 ↔
      ∃ (a : Γ(X, V0)) (b : Γ(X, V1)),
        X.presheaf.map (homOfLE (inf_le_right : V0 ⊓ V1 ≤ V1)).op b -
          X.presheaf.map (homOfLE (inf_le_left : V0 ⊓ V1 ≤ V0)).op a = z) :
    genus f = Module.finrank k W := by
  let _ : Algebra k Γ(X, V0 ⊓ V1) :=
    ((X.presheaf.map (homOfLE (le_top : V0 ⊓ V1 ≤ ⊤)).op).hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).toAlgebra
  let Ui : ULift.{u} (Fin 2) → X.Opens := fun i => if i.down = 0 then V0 else V1
  have hU : (⊤ : X.Opens) = ⨆ i, Ui i := by
    apply le_antisymm _ le_top
    rw [← hsup]
    exact sup_le (le_iSup_of_le ⟨0⟩ (by simp [Ui])) (le_iSup_of_le ⟨1⟩ (by simp [Ui]))
  have haffine : ∀ (r : ℕ) (s : Fin (r + 1) → ULift.{u} (Fin 2)), IsAffineOpen (⨅ j, Ui (s j)) := by
    intro r s
    by_cases h0 : ∃ j, (s j).down = 0
    · obtain ⟨j0, hj0⟩ := h0
      by_cases h1 : ∃ j, (s j).down ≠ 0
      · obtain ⟨j1, hj1⟩ := h1
        have heq : (⨅ j, Ui (s j)) = V0 ⊓ V1 := by
          apply le_antisymm
          · exact le_inf (iInf_le_of_le j0 (by simp [Ui, hj0]))
              (iInf_le_of_le j1 (by simp [Ui, hj1]))
          · refine le_iInf fun j => ?_
            by_cases hj : (s j).down = 0
            · simp [Ui, hj]
            · simp [Ui, hj]
        exact heq.symm ▸ hV01aff
      · push Not at h1
        have heq : (⨅ j, Ui (s j)) = V0 := by
          have : (fun j => Ui (s j)) = fun _ => V0 := funext fun j => by simp [Ui, h1 j]
          rw [this, iInf_const]
        exact heq.symm ▸ hV0aff
    · push Not at h0
      have heq : (⨅ j, Ui (s j)) = V1 := by
        have : (fun j => Ui (s j)) = fun _ => V1 := funext fun j => by simp [Ui, h0 j]
        rw [this, iInf_const]
      exact heq.symm ▸ hV1aff
  let φk : k →+* Stacks.Cohomology.CechSheaf.SectionRing X.ringCatSheaf ⊤ :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
  let Kord := Stacks.Cohomology.CechSheaf.orderedModuleComplex
    (⊤ : X.Opens) Ui hU (SheafOfModules.unit X.ringCatSheaf)
  let K : CochainComplex (ModuleCat.{u} k) ℕ :=
    ((ModuleCat.restrictScalars.{u} φk).mapHomologicalComplex (ComplexShape.up ℕ)).obj Kord
  let isoH1 : structureSheafCohomology f 1 ≅ K.homology 1 :=
    structureSheafCohomologyIsoCohomologyOverField k f 1 ≪≫
      (ModuleCat.restrictScalars.{u} φk).mapIso
        ((Stacks.Cohomology.CechIso.cechHomologyIsoRightDerived X ⊤ Ui hU haffine
            (SheafOfModules.unit X.ringCatSheaf) 1) ≪≫
          (Stacks.Cohomology.CechSheaf.orderedCechHomologyModuleIso
            (⊤ : X.Opens) Ui hU (SheafOfModules.unit X.ringCatSheaf) 1).symm) ≪≫
      (Stacks.Homology.RestrictScalars.restrictScalarsHomologyIso φk Kord 1).symm
  have hempty2 : IsEmpty (CechCochains.OrdIndex (I := ULift.{u} (Fin 2)) 2) := ⟨fun ⟨g, hg⟩ => by
    have h01 : (g 0).down.val < (g 1).down.val := hg (show (0 : Fin 3) < 1 by decide)
    have h12 : (g 1).down.val < (g 2).down.val := hg (show (1 : Fin 3) < 2 by decide)
    have hlt := (g 2).down.isLt
    omega⟩
  have hsub2 : Subsingleton (K.X 2) := ⟨fun _ _ =>
    funext fun i => (hempty2.false i).elim⟩
  let i01 : CechCochains.OrdIndex (I := ULift.{u} (Fin 2)) 1 :=
    ⟨fun j => if j = 0 then ⟨0⟩ else ⟨1⟩, fun a b hab => by
      have hlt : a.val < b.val := hab
      have hb_lt : b.val < 2 := b.isLt
      have ha : a = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hb : b = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
      subst ha; subst hb; show (0 : Fin 2) < 1; decide⟩
  let i0 : CechCochains.OrdIndex (I := ULift.{u} (Fin 2)) 0 :=
    ⟨fun _ => ⟨0⟩, fun a b hab => absurd (show a.val < b.val from hab) (by have := b.isLt; omega)⟩
  let i1 : CechCochains.OrdIndex (I := ULift.{u} (Fin 2)) 0 :=
    ⟨fun _ => ⟨1⟩, fun a b hab => absurd (show a.val < b.val from hab) (by have := b.isLt; omega)⟩
  have hi01_uniq : ∀ i : CechCochains.OrdIndex (I := ULift.{u} (Fin 2)) 1, i = i01 := fun ⟨g, hg⟩ => by
    apply Subtype.ext; funext j
    have hlt : (g 0).down.val < (g 1).down.val := hg (show (0 : Fin 2) < 1 by decide)
    have h1 : (g 1).down.val < 2 := (g 1).down.isLt
    by_cases hj : j = 0
    · subst hj
      exact ULift.down_injective (Fin.ext (by
        change (g 0).down.val = (0 : Fin 2).val; simp only [Fin.val_zero]; omega))
    · have hjv : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      have hj1 : j = 1 := Fin.ext (by have := j.isLt; simp only [Fin.val_one]; omega)
      subst hj1
      exact ULift.down_injective (Fin.ext (by
        change (g 1).down.val = (1 : Fin 2).val; simp only [Fin.val_one]; omega))
  have hinter01 : CechCochains.inter (X := TopCat.of X) Ui i01.1 = V0 ⊓ V1 := by
    apply le_antisymm
    · exact le_inf (iInf_le_of_le (0 : Fin 2) (by simp [Ui, i01]))
        (iInf_le_of_le (1 : Fin 2) (by simp [Ui, i01]))
    · refine le_iInf fun j => ?_
      by_cases hj : j = 0
      · subst hj; simp [Ui, i01]
      · simp [Ui, i01, hj]
  have hinter0 : CechCochains.inter (X := TopCat.of X) Ui i0.1 = V0 := by
    change (⨅ _ : Fin 1, V0) = V0; exact iInf_const
  have hinter1 : CechCochains.inter (X := TopCat.of X) Ui i1.1 = V1 := by
    change (⨅ _ : Fin 1, V1) = V1; exact iInf_const
  have hi01_le : ∀ i : CechCochains.OrdIndex (I := ULift.{u} (Fin 2)) 1,
      CechCochains.inter (X := TopCat.of X) Ui i.1 ≤ V0 ⊓ V1 := fun i =>
    (hi01_uniq i ▸ hinter01).le
  let W01 : X.Opens := CechCochains.inter (X := TopCat.of X) Ui i01.1
  let eX1 : K.X 1 ≃ₗ[k] Γ(X, V0 ⊓ V1) :=
    { toFun := fun s => X.presheaf.map (homOfLE hinter01.ge).op (s i01 : Γ(X, W01))
      invFun := fun x i => X.presheaf.map (homOfLE (hi01_le i)).op x
      map_add' := fun s t =>
        let s01 : Γ(X, W01) := s i01
        let t01 : Γ(X, W01) := t i01
        map_add (X.presheaf.map (homOfLE hinter01.ge).op).hom s01 t01
      map_smul' := fun a s => by
        let s01 : Γ(X, W01) := s i01
        let as01 : Γ(X, W01) := (a • s) i01
        let _ : Module (Stacks.Cohomology.CechSheaf.SectionRing X.ringCatSheaf ⊤)
            (ToType ((Stacks.Cohomology.CechSheaf.abSections
              (SheafOfModules.unit X.ringCatSheaf)).obj (op W01))) :=
          Stacks.Cohomology.CechSheaf.sectionsModuleOfLE (⊤ : X.Opens)
            (SheafOfModules.unit X.ringCatSheaf)
            (Stacks.Cohomology.CechSheaf.cechInter_le_covered ⊤ Ui hU i01.1)
        have h1 : (a • s) i01 = φk a • s i01 :=
          Stacks.Cohomology.CechSheaf.ordCochain_smul_apply (⊤ : X.Opens) Ui hU
            (SheafOfModules.unit X.ringCatSheaf) 1 (φk a) s i01
        have h2 : (φk a • s i01 : Γ(X, W01)) =
            X.presheaf.map (homOfLE (Stacks.Cohomology.CechSheaf.cechInter_le_covered ⊤ Ui hU i01.1)).op
              (φk a) * s01 :=
          Stacks.Cohomology.CechSheaf.smul_sectionsModuleOfLE_val (⊤ : X.Opens)
            (SheafOfModules.unit X.ringCatSheaf)
            (Stacks.Cohomology.CechSheaf.cechInter_le_covered ⊤ Ui hU i01.1) (φk a) (s i01)
        have h3 : X.presheaf.map (homOfLE hinter01.ge).op as01 =
            X.presheaf.map (homOfLE hinter01.ge).op
              (X.presheaf.map (homOfLE (Stacks.Cohomology.CechSheaf.cechInter_le_covered ⊤ Ui hU i01.1)).op
                (φk a) * s01) :=
          congrArg (fun z : Γ(X, W01) => X.presheaf.map (homOfLE hinter01.ge).op z) (h1.trans h2)
        rw [map_mul] at h3
        exact h3.trans (congrArg (· * _) (presheaf_map_comp_apply _ _ (φk a)))
      left_inv := fun s => by
        change (fun i => X.presheaf.map (homOfLE (hi01_le i)).op
          (X.presheaf.map (homOfLE hinter01.ge).op (s i01))) = (fun i => s i)
        funext i; obtain rfl := hi01_uniq i
        exact presheaf_map_comp_id_apply hinter01.ge (hi01_le i01) (s i01)
      right_inv := fun x => presheaf_map_comp_id_apply (hi01_le i01) hinter01.ge x }
  have hi01_0 : (⟨i01.1 ∘ (0 : Fin 2).succAbove, CechCochains.strictMono_omit i01.2 0⟩ :
      CechCochains.OrdIndex (I := ULift.{u} (Fin 2)) 0) = i1 := by
    apply Subtype.ext; funext j
    obtain rfl : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
    apply ULift.down_injective; dsimp only [i01, i1, Function.comp_apply]; decide
  have hi01_1 : (⟨i01.1 ∘ (1 : Fin 2).succAbove, CechCochains.strictMono_omit i01.2 1⟩ :
      CechCochains.OrdIndex (I := ULift.{u} (Fin 2)) 0) = i0 := by
    apply Subtype.ext; funext j
    obtain rfl : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
    apply ULift.down_injective; dsimp only [i01, i0, Function.comp_apply]; decide
  have hd_eval : ∀ s : K.X 0,
      eX1 ((K.d 0 1).hom s) =
        X.presheaf.map (homOfLE (inf_le_right : V0 ⊓ V1 ≤ V1)).op
          (X.presheaf.map (homOfLE hinter1.ge).op (s i1)) -
        X.presheaf.map (homOfLE (inf_le_left : V0 ⊓ V1 ≤ V0)).op
          (X.presheaf.map (homOfLE hinter0.ge).op (s i0)) := fun s => by
    have hd01 : Kord.d 0 1 =
        Stacks.Cohomology.CechSheaf.ordModuleDiff (⊤ : X.Opens) Ui hU
          (SheafOfModules.unit X.ringCatSheaf) 0 :=
      Stacks.Cohomology.CechSheaf.orderedModuleComplex_d _ _ _ _ 0
    have hD : (K.d 0 1).hom s =
        CechCochains.ordD (X := TopCat.of X) Ui
          (Stacks.Cohomology.CechSheaf.abSections (SheafOfModules.unit X.ringCatSheaf)) 0 s :=
      congrArg (fun m => ConcreteCategory.hom ((ModuleCat.restrictScalars.{u} φk).map m) s) hd01
    have hDi01 : (((K.d 0 1).hom s) i01 : Γ(X, _)) =
        X.presheaf.map (homOfLE (CechCochains.inter_le_omit Ui i01.1 0)).op
          (s ⟨i01.1 ∘ (0 : Fin 2).succAbove, CechCochains.strictMono_omit i01.2 0⟩) -
        X.presheaf.map (homOfLE (CechCochains.inter_le_omit Ui i01.1 1)).op
          (s ⟨i01.1 ∘ (1 : Fin 2).succAbove, CechCochains.strictMono_omit i01.2 1⟩) := by
      have h0 : (((K.d 0 1).hom s) i01 : Γ(X, _)) = ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) •
          X.presheaf.map (homOfLE (CechCochains.inter_le_omit Ui i01.1 j)).op
            (s ⟨i01.1 ∘ j.succAbove, CechCochains.strictMono_omit i01.2 j⟩) :=
        congrArg (fun t => t i01) hD
      simpa only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        neg_zsmul, one_zsmul, ← sub_eq_add_neg] using h0
    have hrestr_eq : ∀ {a b : CechCochains.OrdIndex (I := ULift.{u} (Fin 2)) 0} (hab : a = b)
        (ha : V0 ⊓ V1 ≤ CechCochains.inter (X := TopCat.of X) Ui a.1)
        (hb : V0 ⊓ V1 ≤ CechCochains.inter (X := TopCat.of X) Ui b.1),
        X.presheaf.map (homOfLE ha).op (s a) = X.presheaf.map (homOfLE hb).op (s b) := by
      intro a b hab; subst hab; intros; rfl
    have hmap := congrArg (X.presheaf.map (homOfLE hinter01.ge).op) hDi01
    rw [map_sub] at hmap
    refine hmap.trans (congrArg₂ (· - ·) ?_ ?_)
    · exact (presheaf_map_comp_apply (CechCochains.inter_le_omit Ui i01.1 0) hinter01.ge
        (s ⟨i01.1 ∘ (0 : Fin 2).succAbove, CechCochains.strictMono_omit i01.2 0⟩)).trans
        ((hrestr_eq hi01_0 _ _).trans
          (presheaf_map_comp_apply hinter1.ge (inf_le_right : V0 ⊓ V1 ≤ V1) (s i1)).symm)
    · exact (presheaf_map_comp_apply (CechCochains.inter_le_omit Ui i01.1 1) hinter01.ge
        (s ⟨i01.1 ∘ (1 : Fin 2).succAbove, CechCochains.strictMono_omit i01.2 1⟩)).trans
        ((hrestr_eq hi01_1 _ _).trans
          (presheaf_map_comp_apply hinter0.ge (inf_le_left : V0 ⊓ V1 ≤ V0) (s i0)).symm)
  have hker' : LinearMap.ker (ψ.comp eX1.toLinearMap) = LinearMap.range (K.d 0 1).hom := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.mem_range]
    rw [hker (eX1 x)]
    constructor
    · rintro ⟨a, b, hab⟩
      let s : K.X 0 := fun i =>
        if h0 : (i.1 0).down = 0 then
          X.presheaf.map (homOfLE (iInf_le_of_le (0 : Fin 1) (by simp [Ui, h0]) :
            CechCochains.inter (X := TopCat.of X) Ui i.1 ≤ V0)).op a
        else
          X.presheaf.map (homOfLE (iInf_le_of_le (0 : Fin 1) (by simp [Ui, h0]) :
            CechCochains.inter (X := TopCat.of X) Ui i.1 ≤ V1)).op b
      have hs0_val : (s i0 : Γ(X, _)) =
          X.presheaf.map (homOfLE (iInf_le_of_le (0 : Fin 1) (by simp [Ui, i0]) :
            CechCochains.inter (X := TopCat.of X) Ui i0.1 ≤ V0)).op a :=
        dite_eq_left (rfl : (i0.1 0).down = 0)
      have hs1_val : (s i1 : Γ(X, _)) =
          X.presheaf.map (homOfLE (iInf_le_of_le (0 : Fin 1) (by simp [Ui, i1]) :
            CechCochains.inter (X := TopCat.of X) Ui i1.1 ≤ V1)).op b :=
        dite_eq_right (show (i1.1 0).down ≠ 0 by dsimp only [i1]; decide)
      have hs0 : X.presheaf.map (homOfLE hinter0.ge).op (s i0) = a :=
        (congrArg (X.presheaf.map (homOfLE hinter0.ge).op) hs0_val).trans
          (presheaf_map_comp_id_apply _ hinter0.ge a)
      have hs1 : X.presheaf.map (homOfLE hinter1.ge).op (s i1) = b :=
        (congrArg (X.presheaf.map (homOfLE hinter1.ge).op) hs1_val).trans
          (presheaf_map_comp_id_apply _ hinter1.ge b)
      refine ⟨s, eX1.injective ?_⟩
      exact (hd_eval s).trans
        ((congrArg₂ (· - ·)
          (congrArg (X.presheaf.map (homOfLE (inf_le_right : V0 ⊓ V1 ≤ V1)).op) hs1)
          (congrArg (X.presheaf.map (homOfLE (inf_le_left : V0 ⊓ V1 ≤ V0)).op) hs0)).trans hab)
    · rintro ⟨s, rfl⟩
      exact ⟨X.presheaf.map (homOfLE hinter0.ge).op (s i0),
        X.presheaf.map (homOfLE hinter1.ge).op (s i1), (hd_eval s).symm⟩
  rw [genus_eq_finrank_structureSheafCohomology, isoH1.toLinearEquiv.finrank_eq]
  exact finrank_homology_one_of_subsingleton_X2 K hsub2 (ψ.comp eX1.toLinearMap)
    (hsurj.comp eX1.surjective) hker'

/-! ## Section 3: Laurent Polynomial Decomposition and Genus of Hyperelliptic Curves -/

private lemma coeff_toLaurent_of_neg {k : Type u} [Field k] (p : Polynomial k)
    {m : ℤ} (hm : m < 0) : (Polynomial.toLaurent p).coeff m = 0 := by
  by_contra hne
  have hmem : m ∈ (Polynomial.toLaurent p).coeff.support := Finsupp.mem_support_iff.mpr hne
  rw [LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map] at hmem
  obtain ⟨n, -, rfl⟩ := hmem
  exact absurd hm (not_lt.mpr (Int.natCast_nonneg n))

private lemma laurent_eq_invert_sub_toLaurent {k : Type u} [Field k] (p : LaurentPolynomial k) :
    ∃ p₀ p₁ : Polynomial k,
      LaurentPolynomial.invert (Polynomial.toLaurent p₁) - Polynomial.toLaurent p₀ = p := by
  let p₀ : Polynomial k :=
    - ∑ m ∈ p.coeff.support.filter (fun m => ¬ m < 0), Polynomial.monomial m.toNat (p.coeff m)
  let p₁ : Polynomial k :=
    ∑ m ∈ p.coeff.support.filter (fun m => m < 0), Polynomial.monomial (-m).toNat (p.coeff m)
  refine ⟨p₀, p₁, ?_⟩
  have hp0 : - Polynomial.toLaurent p₀ =
      ∑ m ∈ p.coeff.support.filter (fun m => ¬ m < 0), AddMonoidAlgebra.single m (p.coeff m) := by
    dsimp only [p₀]; rw [map_neg, neg_neg, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 ≤ m := not_lt.mp (Finset.mem_filter.mp hm).2
    rw [Polynomial.toLaurent_C_mul_T, Int.toNat_of_nonneg hm0, ← LaurentPolynomial.single_eq_C_mul_T]
  have hp1 : LaurentPolynomial.invert (Polynomial.toLaurent p₁) =
      ∑ m ∈ p.coeff.support.filter (fun m => m < 0), AddMonoidAlgebra.single m (p.coeff m) := by
    dsimp only [p₁]; rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 ≤ -m := by have := (Finset.mem_filter.mp hm).2; omega
    rw [Polynomial.toLaurent_C_mul_T, map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, Int.toNat_of_nonneg hm0, neg_neg,
      ← LaurentPolynomial.single_eq_C_mul_T]
  rw [sub_eq_add_neg, hp1, hp0, Finset.sum_filter_add_sum_filter_not]
  exact AddMonoidAlgebra.sum_coeff_single p

private lemma laurent_eq_invert_mul_T_sub_toLaurent {k : Type u} [Field k] (d : ℕ)
    (q : LaurentPolynomial k)
    (hq : ∀ i : Fin (d - 1), q.coeff (-(i.1 + 1 : ℤ)) = 0) :
    ∃ q₀ q₁ : Polynomial k,
      LaurentPolynomial.invert (Polynomial.toLaurent q₁) * LaurentPolynomial.T (-(d : ℤ)) -
        Polynomial.toLaurent q₀ = q := by
  let q₀ : Polynomial k :=
    - ∑ m ∈ q.coeff.support.filter (fun m => ¬ m < 0), Polynomial.monomial m.toNat (q.coeff m)
  let q₁ : Polynomial k :=
    ∑ m ∈ q.coeff.support.filter (fun m => m < 0),
      Polynomial.monomial (-m - (d : ℤ)).toNat (q.coeff m)
  refine ⟨q₀, q₁, ?_⟩
  have hq0 : - Polynomial.toLaurent q₀ =
      ∑ m ∈ q.coeff.support.filter (fun m => ¬ m < 0), AddMonoidAlgebra.single m (q.coeff m) := by
    dsimp only [q₀]; rw [map_neg, neg_neg, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 ≤ m := not_lt.mp (Finset.mem_filter.mp hm).2
    rw [Polynomial.toLaurent_C_mul_T, Int.toNat_of_nonneg hm0, ← LaurentPolynomial.single_eq_C_mul_T]
  have hq1 : LaurentPolynomial.invert (Polynomial.toLaurent q₁) * LaurentPolynomial.T (-(d : ℤ)) =
      ∑ m ∈ q.coeff.support.filter (fun m => m < 0), AddMonoidAlgebra.single m (q.coeff m) := by
    dsimp only [q₁]; rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hsupp, hlt⟩ := Finset.mem_filter.mp hm
    have hmd : 0 ≤ -m - (d : ℤ) := by
      by_contra hneg
      have hle1 : 0 ≤ -m - 1 := by omega
      have hto1 : ((-m - 1).toNat : ℤ) = -m - 1 := Int.toNat_of_nonneg hle1
      have hi_lt : (-m - 1).toNat < d - 1 := by omega
      have h0 : q.coeff m = 0 := by
        have := hq ⟨(-m - 1).toNat, hi_lt⟩
        rwa [show -(((-m - 1).toNat : ℤ) + 1) = m by omega] at this
      exact Finsupp.mem_support_iff.mp hsupp h0
    rw [Polynomial.toLaurent_C_mul_T, map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, LaurentPolynomial.mul_T_assoc, Int.toNat_of_nonneg hmd,
      show -(-m - (d : ℤ)) + -(d : ℤ) = m by omega, ← LaurentPolynomial.single_eq_C_mul_T]
  rw [sub_eq_add_neg, hq1, hq0, Finset.sum_filter_add_sum_filter_not]
  exact AddMonoidAlgebra.sum_coeff_single q

/-- **Genus of a smooth hyperelliptic curve**: `2 * genus C.str = f.natDegree + f.natDegree % 2 - 2`. -/
theorem hyperelliptic_two_mul_genus_eq {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {C : SmoothCurve k} (π : CurveCover k C (projectiveLine k)) (c : k) (f : Polynomial k)
    (hmodel : IsHyperellipticAffineModel π c f) :
    2 * genus C.str = f.natDegree + f.natDegree % 2 - 2 := by
  obtain ⟨e0, e1, he0, he1, hw1_eq⟩ := exists_hyperellipticInfChart h2 π c f hmodel
  obtain ⟨-, -, -, hf_deg1, -⟩ := hmodel
  let U0 : (projectiveLine k).toScheme.Opens := A1Open (Spec (.of k))
  let U1 : (projectiveLine k).toScheme.Opens := InfOpen (Spec (.of k))
  have haff_hom : IsAffineHom π.toHom := @IsFinite.toIsAffineHom _ _ π.toHom π.finite
  let V0 : C.toScheme.Opens := π.toHom ⁻¹ᵁ U0
  let V1 : C.toScheme.Opens := π.toHom ⁻¹ᵁ U1
  have hV0aff : IsAffineOpen V0 :=
    @IsAffineHom.isAffine_preimage _ _ π.toHom haff_hom U0 (isAffineOpen_A1Open k)
  have hV1aff : IsAffineOpen V1 :=
    @IsAffineHom.isAffine_preimage _ _ π.toHom haff_hom U1 (isAffineOpen_InfOpen k)
  have hsup : V0 ⊔ V1 = ⊤ := by
    have hU01 : U0 ⊔ U1 = ⊤ := A1Open_sup_InfOpen_eq_top k
    refine TopologicalSpace.Opens.ext (Set.eq_univ_iff_forall.mpr fun x => ?_)
    have hx : π.toHom.base x ∈ U0 ⊔ U1 := by rw [hU01]; trivial
    exact TopologicalSpace.Opens.mem_sup.mp hx
  let B0 := Γ(C.toScheme, V0); let B1 := Γ(C.toScheme, V1); let B01 := Γ(C.toScheme, V0 ⊓ V1)
  let R0 := HyperellipticAffineRing c f
  let fInf := ctHyperellipticInfPoly f
  let R1 := HyperellipticAffineRing c fInf
  let d := (f.natDegree + 1) / 2
  let eR0 : R0 ≃+* B0 :=
    ((Scheme.ΓSpecIso (.of R0)).symm ≪≫ schemeIsoAppTop e0 ≪≫ V0.topIso).commRingCatIsoToRingEquiv
  let eR1 : R1 ≃+* B1 :=
    ((Scheme.ΓSpecIso (.of R1)).symm ≪≫ schemeIsoAppTop e1 ≪≫ V1.topIso).commRingCatIsoToRingEquiv
  let _ : Algebra k[X] B0 :=
    ((Scheme.ΓSpecIso (.of k[X])).inv ≫ (A1SpecIso k).hom.appTop ≫ U0.topIso.hom ≫
      π.toHom.app U0).hom.toAlgebra
  let _ : Algebra k[X] B1 :=
    ((Scheme.ΓSpecIso (.of k[X])).inv ≫ (InfSpecIso k).hom.appTop ≫ U1.topIso.hom ≫
      π.toHom.app U1).hom.toAlgebra
  let res0 : B0 →+* B01 := (C.toScheme.presheaf.map (homOfLE (inf_le_left : V0 ⊓ V1 ≤ V0)).op).hom
  let res1 : B1 →+* B01 := (C.toScheme.presheaf.map (homOfLE (inf_le_right : V0 ⊓ V1 ≤ V1)).op).hom
  let _ : Algebra B0 B01 := res0.toAlgebra
  let _ : Algebra k B01 :=
    ((C.toScheme.presheaf.map (homOfLE (le_top : V0 ⊓ V1 ≤ ⊤)).op).hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ ⊤ (by simp)).hom).toAlgebra
  let x0 : B0 := π.toHom.app U0 (A1Coord k)
  let u1 : B1 := π.toHom.app U1 (InfCoord k)
  let y0 : B0 := eR0 (hyperellipticY c f)
  let w1 : B1 := eR1 (hyperellipticY c fInf)
  have hx0_eq : algebraMap k[X] B0 Polynomial.X = x0 := rfl
  have hu1_eq : algebraMap k[X] B1 Polynomial.X = u1 := rfl
  have heR0_alg : ∀ p : k[X], eR0 (algebraMap k[X] R0 p) = algebraMap k[X] B0 p := fun p => by
    let eA1 : ↑U0 ≅ Spec (.of k[X]) := A1SpecIso k
    let e0' : ↑V0 ≅ Spec (.of R0) := e0
    have he0' : e0'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] R0)) =
        π.toHom.resLE U0 V0 le_rfl ≫ eA1.hom := he0
    have hcomp := congrArg (fun g => (Scheme.ΓSpecIso (.of k[X])).inv ≫ g.appTop ≫ V0.topIso.hom) he0'
    simp only [Scheme.Hom.comp_appTop, Category.assoc] at hcomp
    have htop0 : (π.toHom.resLE U0 V0 le_rfl).appTop ≫ V0.topIso.hom =
        U0.topIso.hom ≫ π.toHom.app U0 := by
      rw [opens_topIso_hom_appTop_eq le_rfl (π.toHom.resLE U0 V0 le_rfl)
        (Scheme.Hom.resLE_comp_ι π.toHom le_rfl), Scheme.Hom.appLE_eq_app]
    rw [← Category.assoc (Scheme.ΓSpecIso (.of k[X])).inv,
      ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k[X] R0)),
      Category.assoc, htop0] at hcomp
    exact congrArg (fun φ => φ.hom p) hcomp
  have heR1_alg : ∀ p : k[X], eR1 (algebraMap k[X] R1 p) = algebraMap k[X] B1 p := fun p => by
    let eInf : ↑U1 ≅ Spec (.of k[X]) := InfSpecIso k
    let e1' : ↑V1 ≅ Spec (.of R1) := e1
    have he1' : e1'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] R1)) =
        π.toHom.resLE U1 V1 le_rfl ≫ eInf.hom := he1
    have hcomp := congrArg (fun g => (Scheme.ΓSpecIso (.of k[X])).inv ≫ g.appTop ≫ V1.topIso.hom) he1'
    simp only [Scheme.Hom.comp_appTop, Category.assoc] at hcomp
    have htop1 : (π.toHom.resLE U1 V1 le_rfl).appTop ≫ V1.topIso.hom =
        U1.topIso.hom ≫ π.toHom.app U1 := by
      rw [opens_topIso_hom_appTop_eq le_rfl (π.toHom.resLE U1 V1 le_rfl)
        (Scheme.Hom.resLE_comp_ι π.toHom le_rfl), Scheme.Hom.appLE_eq_app]
    rw [← Category.assoc (Scheme.ΓSpecIso (.of k[X])).inv,
      ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k[X] R1)),
      Category.assoc, htop1] at hcomp
    exact congrArg (fun φ => φ.hom p) hcomp
  have hbo0 : V0 ⊓ V1 = C.toScheme.basicOpen x0 :=
    (congrArg (π.toHom ⁻¹ᵁ ·) (A1Open_inf_InfOpen_eq_basicOpen_A1Coord k :
      U0 ⊓ U1 = (projectiveLine k).toScheme.basicOpen (A1Coord k))).trans
      (Scheme.preimage_basicOpen π.toHom (A1Coord k))
  have hV01aff : IsAffineOpen (V0 ⊓ V1) := hbo0.symm ▸ hV0aff.basicOpen x0
  have _ : IsLocalization.Away x0 B01 :=
    hV0aff.isLocalization_of_eq_basicOpen x0 (homOfLE (inf_le_left : V0 ⊓ V1 ≤ V0)) hbo0
  have _ : Nonempty V0 := by
    obtain ⟨p0⟩ : Nonempty (Spec (.of k[X])) := inferInstance
    obtain ⟨x, hx⟩ := Surjective.surj (f := π.toHom) (((A1SpecIso k).inv ≫ U0.ι).base p0)
    exact ⟨⟨x, show π.toHom.base x ∈ U0 by rw [hx]; exact ((A1SpecIso k).inv.base p0).2⟩⟩
  have hint_C : IsIntegral C.toScheme := SimplyBranched.smoothCurve_isIntegral C
  have _ : IsDomain B0 := @IsIntegral.component_integral C.toScheme hint_C V0 ‹Nonempty V0›
  have hx0_ne : x0 ≠ 0 := by
    rw [← hx0_eq, ← heR0_alg Polynomial.X]
    exact fun h0 => Polynomial.X_ne_zero (hyperelliptic_algebraMap_injective c f
      ((eR0.injective (h0.trans (map_zero eR0).symm)).trans (map_zero _).symm))
  have hres0_inj : Function.Injective res0 := IsLocalization.injective B01 fun _ hy => by
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hx0_ne)
  have hxu : res0 x0 * res1 u1 = 1 := by
    have hP1 : (projectiveLine k).toScheme.presheaf.map
          (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op (A1Coord k) *
        (projectiveLine k).toScheme.presheaf.map
          (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op (InfCoord k) = 1 :=
      A1Coord_mul_InfCoord_eq_one k
    have h1 := congrArg (π.toHom.app (U0 ⊓ U1)).hom hP1
    rw [map_mul, map_one] at h1
    have hn0 : (π.toHom.app (U0 ⊓ U1)).hom
        ((projectiveLine k).toScheme.presheaf.map
          (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op (A1Coord k)) = res0 x0 :=
      congrArg (fun φ => φ.hom (A1Coord k))
        (π.toHom.naturality (homOfLE (inf_le_left : U0 ⊓ U1 ≤ U0)).op)
    have hn1 : (π.toHom.app (U0 ⊓ U1)).hom
        ((projectiveLine k).toScheme.presheaf.map
          (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op (InfCoord k)) = res1 u1 :=
      congrArg (fun φ => φ.hom (InfCoord k))
        (π.toHom.naturality (homOfLE (inf_le_right : U0 ⊓ U1 ≤ U1)).op)
    rw [hn0, hn1] at h1; exact h1
  have hres0_C : ∀ a : k, res0 (eR0 (algebraMap k[X] R0 (Polynomial.C a))) =
      algebraMap k B01 a := fun a => by
    have h0 : algebraMap k[X] B0 (Polynomial.C a) =
        C.toScheme.presheaf.map (homOfLE le_top).op
          (C.str.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) :=
      chart_C_eq_str_res π (A1SpecIso k) (ddmmA1SpecIso_hom_over k) a
    rw [heR0_alg, h0]
    refine (presheaf_map_comp_apply (le_top : V0 ≤ ⊤) (inf_le_left : V0 ⊓ V1 ≤ V0) _).trans ?_
    exact congrArg (C.toScheme.presheaf.map (homOfLE (le_top : V0 ⊓ V1 ≤ ⊤)).op)
      (RingHom.congr_fun (comp_appTop_hom_eq_comp_appLE_hom' k C.str) a)
  have hres1_C : ∀ a : k, res1 (eR1 (algebraMap k[X] R1 (Polynomial.C a))) =
      algebraMap k B01 a := fun a => by
    have h1 : algebraMap k[X] B1 (Polynomial.C a) =
        C.toScheme.presheaf.map (homOfLE le_top).op
          (C.str.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) :=
      chart_C_eq_str_res π (InfSpecIso k) (InfSpecIso_hom_over k) a
    rw [heR1_alg, h1]
    refine (presheaf_map_comp_apply (le_top : V1 ≤ ⊤) (inf_le_right : V0 ⊓ V1 ≤ V1) _).trans ?_
    exact congrArg (C.toScheme.presheaf.map (homOfLE (le_top : V0 ⊓ V1 ≤ ⊤)).op)
      (RingHom.congr_fun (comp_appTop_hom_eq_comp_appLE_hom' k C.str) a)
  -- Identify `B01 ≃ₗ[k] k[T;T⁻¹] × k[T;T⁻¹]` via `(p, q) ↦ ev p + ev q * res0 y0`.
  let ux : B01ˣ := ⟨res0 x0, res1 u1, hxu, by rw [mul_comm, hxu]⟩
  let ev : LaurentPolynomial k →ₐ[k] B01 :=
    { toRingHom := LaurentPolynomial.eval₂ (algebraMap k B01) ux
      commutes' := fun a => LaurentPolynomial.eval₂_C (algebraMap k B01) ux a }
  have hev_toLaurent : ∀ p : k[X],
      ev (Polynomial.toLaurent p) = res0 (eR0 (algebraMap k[X] R0 p)) := by
    have hhom : ev.toRingHom.comp Polynomial.toLaurent =
        (res0.comp eR0.toRingHom).comp (algebraMap k[X] R0) := by
      apply Polynomial.ringHom_ext
      · intro a
        change ev (Polynomial.toLaurent (Polynomial.C a)) =
          res0 (eR0 (algebraMap k[X] R0 (Polynomial.C a)))
        rw [Polynomial.toLaurent_C]
        exact (LaurentPolynomial.eval₂_C (algebraMap k B01) ux a).trans (hres0_C a).symm
      · change ev (Polynomial.toLaurent Polynomial.X) =
          res0 (eR0 (algebraMap k[X] R0 Polynomial.X))
        rw [Polynomial.toLaurent_X, heR0_alg, hx0_eq]
        change LaurentPolynomial.eval₂ (algebraMap k B01) ux (LaurentPolynomial.T ((1 : ℕ) : ℤ)) =
          res0 x0
        rw [LaurentPolynomial.eval₂_T_n, pow_one]
    exact fun p => RingHom.congr_fun hhom p
  have hev_invert_toLaurent : ∀ p : k[X],
      ev (LaurentPolynomial.invert (Polynomial.toLaurent p)) =
        res1 (eR1 (algebraMap k[X] R1 p)) := by
    have hhom : (ev.toRingHom.comp LaurentPolynomial.invert.toAlgHom.toRingHom).comp
          Polynomial.toLaurent =
        (res1.comp eR1.toRingHom).comp (algebraMap k[X] R1) := by
      apply Polynomial.ringHom_ext
      · intro a
        change ev (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C a))) =
          res1 (eR1 (algebraMap k[X] R1 (Polynomial.C a)))
        rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
        exact (LaurentPolynomial.eval₂_C (algebraMap k B01) ux a).trans (hres1_C a).symm
      · change ev (LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X)) =
          res1 (eR1 (algebraMap k[X] R1 Polynomial.X))
        rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T, heR1_alg, hu1_eq]
        change LaurentPolynomial.eval₂ (algebraMap k B01) ux
          (LaurentPolynomial.T (-((1 : ℕ) : ℤ))) = res1 u1
        rw [LaurentPolynomial.eval₂_T_neg_n, pow_one]; rfl
    exact fun p => RingHom.congr_fun hhom p
  let toB01 : (LaurentPolynomial k × LaurentPolynomial k) →ₗ[k] B01 :=
    { toFun := fun pq => ev pq.1 + ev pq.2 * res0 y0
      map_add' := fun pq₁ pq₂ => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun a pq => by
        change ev (a • pq.1) + ev (a • pq.2) * res0 y0 =
          algebraMap k B01 a * (ev pq.1 + ev pq.2 * res0 y0)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, AlgHom.commutes]
        ring }
  have htoB01_bij : Function.Bijective toB01 := by
    constructor
    · intro pq₁ pq₂ hEq
      have hsub : toB01 (pq₁ - pq₂) = 0 := by rw [map_sub, hEq, sub_self]
      set p := pq₁.1 - pq₂.1
      set q := pq₁.2 - pq₂.2
      have hpq0 : ev p + ev q * res0 y0 = 0 := hsub
      obtain ⟨n₁, p', hp'⟩ := LaurentPolynomial.exists_T_pow p
      obtain ⟨n₂, q', hq'⟩ := LaurentPolynomial.exists_T_pow q
      let n := max n₁ n₂
      have hn₁ : n₁ ≤ n := le_max_left n₁ n₂
      have hn₂ : n₂ ≤ n := le_max_right n₁ n₂
      let p₀ : k[X] := p' * Polynomial.X ^ (n - n₁)
      let q₀ : k[X] := q' * Polynomial.X ^ (n - n₂)
      have hp₀ : Polynomial.toLaurent p₀ = p * LaurentPolynomial.T (n : ℤ) := by
        dsimp only [p₀]
        rw [map_mul, hp', Polynomial.toLaurent_X_pow, LaurentPolynomial.mul_T_assoc]
        congr 2; omega
      have hq₀ : Polynomial.toLaurent q₀ = q * LaurentPolynomial.T (n : ℤ) := by
        dsimp only [q₀]
        rw [map_mul, hq', Polynomial.toLaurent_X_pow, LaurentPolynomial.mul_T_assoc]
        congr 2; omega
      have hmul0 : res0 (eR0 (algebraMap k[X] R0 p₀ +
          algebraMap k[X] R0 q₀ * hyperellipticY c f)) = 0 := by
        rw [map_add eR0, map_add res0, map_mul eR0, map_mul res0, ← hev_toLaurent p₀,
          ← hev_toLaurent q₀, hp₀, hq₀, map_mul, map_mul]
        change ev p * ev (LaurentPolynomial.T (n : ℤ)) +
            ev q * ev (LaurentPolynomial.T (n : ℤ)) * res0 y0 = 0
        linear_combination ev (LaurentPolynomial.T (n : ℤ)) * hpq0
      have hR0 : algebraMap k[X] R0 p₀ + algebraMap k[X] R0 q₀ * hyperellipticY c f =
          algebraMap k[X] R0 0 + algebraMap k[X] R0 0 * hyperellipticY c f := by
        rw [map_zero, zero_mul, add_zero]
        exact eR0.injective ((hres0_inj (hmul0.trans (map_zero res0).symm)).trans
          (map_zero eR0).symm)
      obtain ⟨hp₀0, hq₀0⟩ := hyperelliptic_coords_inj c f hR0
      have hp0 : p = 0 := by
        have h1 : p * LaurentPolynomial.T (n : ℤ) = 0 := by rw [← hp₀, hp₀0, map_zero]
        calc p = p * LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-(n : ℤ)) := by
              rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
          _ = 0 := by rw [h1, zero_mul]
      have hq0 : q = 0 := by
        have h1 : q * LaurentPolynomial.T (n : ℤ) = 0 := by rw [← hq₀, hq₀0, map_zero]
        calc q = q * LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-(n : ℤ)) := by
              rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
          _ = 0 := by rw [h1, zero_mul]
      exact Prod.ext (sub_eq_zero.mp hp0) (sub_eq_zero.mp hq0)
    · intro z
      obtain ⟨n, b, hmul⟩ := IsLocalization.Away.surj x0 z
      set r := eR0.symm b
      set a₀ := (hyperellipticBasis c f).repr r 0
      set a₁ := (hyperellipticBasis c f).repr r 1
      refine ⟨(Polynomial.toLaurent a₀ * LaurentPolynomial.T (-(n : ℤ)),
        Polynomial.toLaurent a₁ * LaurentPolynomial.T (-(n : ℤ))), ?_⟩
      have hb : res0 b = ev (Polynomial.toLaurent a₀) + ev (Polynomial.toLaurent a₁) * res0 y0 := by
        have hbr : b = eR0 (algebraMap k[X] R0 a₀ + algebraMap k[X] R0 a₁ * hyperellipticY c f) := by
          rw [← hyperelliptic_eq_add_mul_Y c f r]; exact (eR0.apply_symm_apply b).symm
        rw [hbr, map_add, map_mul, map_add, map_mul, hev_toLaurent, hev_toLaurent]
      have hTn : res0 x0 ^ n * ev (LaurentPolynomial.T (-(n : ℤ))) = 1 := by
        change res0 x0 ^ n * LaurentPolynomial.eval₂ (algebraMap k B01) ux
          (LaurentPolynomial.T (-(n : ℤ))) = 1
        rw [LaurentPolynomial.eval₂_T_neg_n]
        change res0 x0 ^ n * res1 u1 ^ n = 1
        rw [← mul_pow, hxu, one_pow]
      change ev (Polynomial.toLaurent a₀ * LaurentPolynomial.T (-(n : ℤ))) +
        ev (Polynomial.toLaurent a₁ * LaurentPolynomial.T (-(n : ℤ))) * res0 y0 = z
      rw [map_mul, map_mul]
      have hzm : z * res0 x0 ^ n =
          ev (Polynomial.toLaurent a₀) + ev (Polynomial.toLaurent a₁) * res0 y0 :=
        hmul.trans hb
      calc ev (Polynomial.toLaurent a₀) * ev (LaurentPolynomial.T (-(n : ℤ))) +
            ev (Polynomial.toLaurent a₁) * ev (LaurentPolynomial.T (-(n : ℤ))) * res0 y0
          = (ev (Polynomial.toLaurent a₀) + ev (Polynomial.toLaurent a₁) * res0 y0) *
              ev (LaurentPolynomial.T (-(n : ℤ))) := by ring
        _ = (z * res0 x0 ^ n) * ev (LaurentPolynomial.T (-(n : ℤ))) := by rw [← hzm]
        _ = z * (res0 x0 ^ n * ev (LaurentPolynomial.T (-(n : ℤ)))) := by ring
        _ = z := by rw [hTn, mul_one]
  let eLP : (LaurentPolynomial k × LaurentPolynomial k) ≃ₗ[k] B01 :=
    LinearEquiv.ofBijective toB01 htoB01_bij
  -- Explicit chart images in `k[T;T⁻¹] × k[T;T⁻¹]`.
  have hres0_img : ∀ a₀ a₁ : k[X],
      toB01 (Polynomial.toLaurent a₀, Polynomial.toLaurent a₁) =
        res0 (eR0 (algebraMap k[X] R0 a₀ + algebraMap k[X] R0 a₁ * hyperellipticY c f)) := by
    intro a₀ a₁
    change ev (Polynomial.toLaurent a₀) + ev (Polynomial.toLaurent a₁) * res0 y0 = _
    rw [map_add, map_mul, map_add, map_mul, hev_toLaurent, hev_toLaurent]
  have hres1_img : ∀ b₀ b₁ : k[X],
      toB01 (LaurentPolynomial.invert (Polynomial.toLaurent b₀),
          LaurentPolynomial.invert (Polynomial.toLaurent b₁) * LaurentPolynomial.T (-(d : ℤ))) =
        res1 (eR1 (algebraMap k[X] R1 b₀ + algebraMap k[X] R1 b₁ * hyperellipticY c fInf)) := by
    intro b₀ b₁
    have hTd : ev (LaurentPolynomial.T (-(d : ℤ))) = res1 u1 ^ d :=
      LaurentPolynomial.eval₂_T_neg_n (algebraMap k B01) ux d
    change ev (LaurentPolynomial.invert (Polynomial.toLaurent b₀)) +
      ev (LaurentPolynomial.invert (Polynomial.toLaurent b₁) * LaurentPolynomial.T (-(d : ℤ))) *
        res0 y0 = _
    rw [map_mul, hTd, hev_invert_toLaurent, hev_invert_toLaurent, map_add, map_mul,
      map_add, map_mul]
    have hw1' : res1 w1 = res0 y0 * res1 u1 ^ d := hw1_eq
    change _ = res1 (eR1 (algebraMap k[X] R1 b₀)) + res1 (eR1 (algebraMap k[X] R1 b₁)) * res1 w1
    rw [hw1']; ring
  -- Cokernel map `ψLP : k[T;T⁻¹] × k[T;T⁻¹] →ₗ[k] (Fin (d - 1) → k)` extracting `T^{-1}, …, T^{-(d-1)}`
  -- from the `y`-coordinate.
  let ψLP : (LaurentPolynomial k × LaurentPolynomial k) →ₗ[k] (Fin (d - 1) → k) :=
    { toFun := fun pq i => pq.2.coeff (-(i.1 + 1 : ℤ))
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  have hψLP_surj : Function.Surjective ψLP := fun v => by
    refine ⟨(0, ∑ j : Fin (d - 1), AddMonoidAlgebra.single (-(j.1 + 1 : ℤ)) (v j)), ?_⟩
    funext i
    change (∑ j : Fin (d - 1), AddMonoidAlgebra.single (-(j.1 + 1 : ℤ)) (v j)).coeff
      (-(i.1 + 1 : ℤ)) = v i
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro j _ hj
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      intro hEq; exact hj (Fin.ext (by omega))
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hψ_ker : ∀ z : B01, (ψLP.comp eLP.symm.toLinearMap) z = 0 ↔
      ∃ (a : B0) (b : B1), res1 b - res0 a = z := fun z => by
    set pq := eLP.symm z
    have hz : toB01 pq = z := eLP.apply_symm_apply z
    change ψLP pq = 0 ↔ _
    constructor
    · intro h0
      have hq : ∀ i : Fin (d - 1), pq.2.coeff (-(i.1 + 1 : ℤ)) = 0 := fun i =>
        congrFun h0 i
      obtain ⟨p₀, p₁, hp⟩ := laurent_eq_invert_sub_toLaurent pq.1
      obtain ⟨q₀, q₁, hq'⟩ := laurent_eq_invert_mul_T_sub_toLaurent d pq.2 hq
      refine ⟨eR0 (algebraMap k[X] R0 p₀ + algebraMap k[X] R0 q₀ * hyperellipticY c f),
        eR1 (algebraMap k[X] R1 p₁ + algebraMap k[X] R1 q₁ * hyperellipticY c fInf), ?_⟩
      rw [← hres0_img p₀ q₀, ← hres1_img p₁ q₁, ← map_sub]
      rw [show (LaurentPolynomial.invert (Polynomial.toLaurent p₁),
          LaurentPolynomial.invert (Polynomial.toLaurent q₁) * LaurentPolynomial.T (-(d : ℤ))) -
          (Polynomial.toLaurent p₀, Polynomial.toLaurent q₀) = pq from Prod.ext hp hq']
      exact hz
    · rintro ⟨a, b, hab⟩
      set ra := eR0.symm a
      set rb := eR1.symm b
      set a₀ := (hyperellipticBasis c f).repr ra 0
      set a₁ := (hyperellipticBasis c f).repr ra 1
      set b₀ := (hyperellipticBasis c fInf).repr rb 0
      set b₁ := (hyperellipticBasis c fInf).repr rb 1
      have ha_eq : res0 a = toB01 (Polynomial.toLaurent a₀, Polynomial.toLaurent a₁) := by
        rw [hres0_img a₀ a₁, ← hyperelliptic_eq_add_mul_Y c f ra, eR0.apply_symm_apply]
      have hb_eq : res1 b = toB01 (LaurentPolynomial.invert (Polynomial.toLaurent b₀),
          LaurentPolynomial.invert (Polynomial.toLaurent b₁) * LaurentPolynomial.T (-(d : ℤ))) := by
        rw [hres1_img b₀ b₁, ← hyperelliptic_eq_add_mul_Y c fInf rb, eR1.apply_symm_apply]
      have hpq_eq : pq =
          (LaurentPolynomial.invert (Polynomial.toLaurent b₀) - Polynomial.toLaurent a₀,
            LaurentPolynomial.invert (Polynomial.toLaurent b₁) * LaurentPolynomial.T (-(d : ℤ)) -
              Polynomial.toLaurent a₁) := by
        apply htoB01_bij.1
        rw [hz, ← hab, ha_eq, hb_eq, ← map_sub]; rfl
      funext i
      change pq.2.coeff (-(i.1 + 1 : ℤ)) = 0
      rw [hpq_eq]
      dsimp only
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        coeff_toLaurent_of_neg a₁ (by omega), sub_zero]
      rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
        LaurentPolynomial.invert_apply]
      exact coeff_toLaurent_of_neg b₁ (by have := i.isLt; omega)
  have hgenus : genus C.str = d - 1 := by
    have hfin := genus_eq_finrank_of_two_affine_cover C.str V0 V1 hV0aff hV1aff hV01aff hsup
      (ψLP.comp eLP.symm.toLinearMap) (hψLP_surj.comp eLP.symm.surjective) hψ_ker
    rw [hfin, Module.finrank_fin_fun]
  rw [hgenus]
  dsimp only [d]
  omega

end SimplyBranched.Conductors.DDMM
