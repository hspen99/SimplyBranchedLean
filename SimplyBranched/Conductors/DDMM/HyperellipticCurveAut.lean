/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticCurveCover
public import SimplyBranched.Conductors.DDMM.ClusterModelP1BaseChange

/-!
# Affine-Linear Automorphisms of `ℙ¹_k` and Smooth Hyperelliptic Curves

For any field `k`, `a : kˣ`, `γ : k`, `b : kˣ`:
1. Abstract 2-chart `SubringGlueData` morphism constructor (`TwoChartInfData`, `TwoChartInfData.glueHom`).
2. `polyAffineEquiv a γ : k[X] ≃ₐ[k] k[X]` (`X ↦ a X + γ`) and `ratAffineEquiv k a γ : RatFunc k ≃+* RatFunc k`.
3. `p1AffineIso k a γ : (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme` over `Spec k`,
   with `p1AffineIso_restrict_A1` and `p1AffineIso_one_eq_p1TranslationIso`.
4. `smoothHyperellipticCurveIsoOfAffine`: given `g₁.comp (C a * X + C γ) = C (b ^ 2) * g₂`,
   constructs `(smoothHyperellipticCurve g₂).toScheme ≅ (smoothHyperellipticCurve g₁).toScheme`
   over `Spec k` covering `p1AffineIso k a γ`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched
open scoped Polynomial

universe u

/-! ## Section 0: Abstract Two-Chart `SubringGlueData` Morphism Helpers -/

section TwoChartInfGluing

variable {k : Type u} [Field k]

lemma subringGlue_isReduced {F : Type u} [Field F] [Algebra k F] (D : SubringGlueData k F) :
    IsReduced D.glued := by
  have _ : ∀ i : D.toSchemeGlueData.openCover.I₀, IsReduced (D.toSchemeGlueData.openCover.X i) :=
    fun i => by change IsReduced (Spec (.of (D.A i))); infer_instance
  exact IsReduced.of_openCover _ D.toSchemeGlueData.openCover

lemma subringGlue_ι_isDominant {F : Type u} [Field F] [Algebra k F]
    (D : SubringGlueData k F) [IrreducibleSpace D.glued] (i : D.J) : IsDominant (D.ι i) := by
  have _ : IsOpenImmersion (D.ι i) := D.toSchemeGlueData.ι_isOpenImmersion i
  have _ : Nonempty (Spec (.of (D.A i))) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  exact isDominant_of_openImmersion_irreducible (D.ι i)

lemma subringGlue_comp_eq_id {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
    (D₁ : SubringGlueData k F₁) (D₂ : SubringGlueData k F₂) [IrreducibleSpace D₂.glued]
    (i₀ : D₁.J) (j₀ : D₂.J) {f : D₂.glued ⟶ D₁.glued} {g : D₁.glued ⟶ D₂.glued}
    (hf_over : f ≫ D₁.str = D₂.str) (hg_over : g ≫ D₂.str = D₁.str)
    {φ : D₁.A i₀ →+* D₂.A j₀} {ψ : D₂.A j₀ →+* D₁.A i₀}
    (hf0 : D₂.ι j₀ ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ D₁.ι i₀)
    (hg0 : D₁.ι i₀ ≫ g = Spec.map (CommRingCat.ofHom ψ) ≫ D₂.ι j₀)
    (hcomp : ∀ z : D₂.A j₀, φ (ψ z) = z) :
    f ≫ g = 𝟙 D₂.glued := by
  have _ : IsReduced D₂.glued := subringGlue_isReduced D₂
  have _ : IsDominant (D₂.ι j₀) := subringGlue_ι_isDominant D₂ j₀
  refine ext_of_isDominant_of_isSeparated D₂.str
    (by rw [Category.assoc, hg_over, hf_over, Category.id_comp]) (D₂.ι j₀) ?_
  rw [Category.comp_id, ← Category.assoc, hf0, Category.assoc, hg0, ← Category.assoc, ← Spec.map_comp]
  refine (congrArg (· ≫ D₂.ι j₀) ?_).trans (Category.id_comp _)
  rw [← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hcomp))

lemma uliftBool_eq (b : ULift.{u} Bool) : b = ⟨false⟩ ∨ b = ⟨true⟩ :=
  match b with | ⟨false⟩ => Or.inl rfl | ⟨true⟩ => Or.inr rfl

/-- Restrict a `k`-algebra map `Φ : F₁ →ₐ[k] F₂` to a ring map `A →+* B` between subalgebras. -/
def subalgebraMapOfAlgHom {F₁ F₂ : Type u} [CommRing F₁] [CommRing F₂] [Algebra k F₁] [Algebra k F₂]
    (Φ : F₁ →ₐ[k] F₂) {A : Subalgebra k F₁} {B : Subalgebra k F₂} (h : ∀ x ∈ A, Φ x ∈ B) : A →+* B where
  toFun x := ⟨Φ x.1, h x.1 x.2⟩
  map_one' := Subtype.ext (map_one Φ)
  map_mul' _ _ := Subtype.ext (map_mul Φ _ _)
  map_zero' := Subtype.ext (map_zero Φ)
  map_add' _ _ := Subtype.ext (map_add Φ _ _)

/-- Basic-open localization subalgebra `A[f₂⁻¹] ≤ F₂`. -/
abbrev twoChartB2 {F₂ : Type u} [Field F₂] [Algebra k F₂] (A : Subalgebra k F₂) (f₂ : A) :
    Subalgebra k F₂ := A ⊔ Algebra.adjoin k {(f₂ : F₂)⁻¹}

lemma twoChart_glue_compat_symm {C : Type*} [Category C] {V₁ V₂ U₁ U₂ X : C}
    (t₁₂ : V₁ ⟶ V₂) (t₂₁ : V₂ ⟶ V₁) (f₁₂ : V₁ ⟶ U₁) (f₂₁ : V₂ ⟶ U₂) (g₁ : U₁ ⟶ X) (g₂ : U₂ ⟶ X)
    (ht : t₁₂ ≫ t₂₁ = 𝟙 V₁) (h : f₂₁ ≫ g₂ = (t₂₁ ≫ f₁₂) ≫ g₁) : f₁₂ ≫ g₁ = (t₁₂ ≫ f₂₁) ≫ g₂ := by
  calc f₁₂ ≫ g₁ = (t₁₂ ≫ t₂₁) ≫ f₁₂ ≫ g₁ := by rw [ht, Category.id_comp]
    _ = t₁₂ ≫ (t₂₁ ≫ f₁₂) ≫ g₁ := by simp only [Category.assoc]
    _ = (t₁₂ ≫ f₂₁) ≫ g₂ := by rw [← h, Category.assoc]

lemma twoChart_glue_compat_diag {C : Type*} [Category C] {V U X : C}
    (t : V ⟶ V) (f : V ⟶ U) (g : U ⟶ X) (ht : t = 𝟙 V) : f ≫ g = (t ≫ f) ≫ g := by
  rw [ht, Category.id_comp]

/-- Data specifying a glued `k`-morphism `D₂.glued ⟶ D₁.glued` between two 2-chart
`SubringGlueData` objects: chart `j₀` maps into `i₀`, and chart `j₁` is covered by
`{D(D₂.loc j₁ j₀), D(f₂)}` mapping into `i₀` and `i₁` respectively. -/
structure TwoChartInfData {k : Type u} [Field k] {F₁ F₂ : Type u}
    [CommRing F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
    (D₁ : SubringGlueData k F₁) (D₂ : SubringGlueData k F₂)
    (i₀ i₁ : D₁.J) (j₀ j₁ : D₂.J) where
  f₂ : D₂.A j₁
  hf₂_ne : (f₂ : F₂) ≠ 0
  hcov : ∀ P : PrimeSpectrum (D₂.A j₁), D₂.loc j₁ j₀ ∉ P.asIdeal ∨ f₂ ∉ P.asIdeal
  Φ : F₁ →ₐ[k] F₂
  h0 : ∀ x ∈ D₁.A i₀, Φ x ∈ D₂.A j₀
  h1 : ∀ x ∈ D₁.A i₁, Φ x ∈ twoChartB2 (D₂.A j₁) f₂

variable {F₁ F₂ : Type u} [CommRing F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
variable {D₁ : SubringGlueData k F₁} {D₂ : SubringGlueData k F₂}
variable {i₀ i₁ : D₁.J} {j₀ j₁ : D₂.J}

/-- Two-element basic-open cover `{D(D₂.loc j₁ j₀), D(f₂)}` of `Spec (D₂.A j₁)`. -/
def TwoChartInfData.infCover (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) :
    (Spec (.of (D₂.A j₁))).OpenCover :=
  specOpenCoverOfLocalizations (R := k) (F := F₂) (A := D₂.A j₁) (ι := ULift.{u} Bool)
    (fun b => match b with | ⟨false⟩ => (D₂.A j₁ ⊔ D₂.A j₀) | ⟨true⟩ => twoChartB2 (D₂.A j₁) M.f₂)
    (fun b => by rcases b with ⟨_ | _⟩ <;> exact le_sup_left)
    (fun b => match b with | ⟨false⟩ => D₂.loc j₁ j₀ | ⟨true⟩ => M.f₂)
    (fun b => by
      rcases b with ⟨_ | _⟩
      · exact D₂.isLoc j₁ j₀
      · exact isLocalization_away_sup_adjoin_inv (le_sup_left : D₂.A j₁ ≤ twoChartB2 (D₂.A j₁) M.f₂)
          M.f₂ M.hf₂_ne
          ((le_sup_right : Algebra.adjoin k {(M.f₂ : F₂)⁻¹} ≤ twoChartB2 (D₂.A j₁) M.f₂)
            (Algebra.subset_adjoin (Set.mem_singleton _))) le_rfl)
    (fun P => by
      rcases M.hcov P with h1 | h2
      · exact ⟨⟨false⟩, h1⟩
      · exact ⟨⟨true⟩, h2⟩)

/-- Chart morphism on `Spec (D₂.A j₀) ⟶ D₁.glued`. -/
def TwoChartInfData.chart0 (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) :
    Spec (.of (D₂.A j₀)) ⟶ D₁.glued :=
  Spec.map (CommRingCat.ofHom (subalgebraMapOfAlgHom M.Φ M.h0)) ≫ D₁.ι i₀

/-- Chart morphisms on the 2-element open cover of `Spec (D₂.A j₁)` into `D₁.glued`. -/
def TwoChartInfData.infChartMap (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) (b : ULift.{u} Bool) :
    M.infCover.X b ⟶ D₁.glued :=
  match b with
  | ⟨false⟩ =>
    Spec.map (CommRingCat.ofHom
      ((Subalgebra.inclusion (le_sup_right : D₂.A j₀ ≤ D₂.A j₁ ⊔ D₂.A j₀)).toRingHom.comp
        (subalgebraMapOfAlgHom M.Φ M.h0))) ≫ D₁.ι i₀
  | ⟨true⟩ =>
    Spec.map (CommRingCat.ofHom (subalgebraMapOfAlgHom M.Φ M.h1)) ≫ D₁.ι i₁

lemma TwoChartInfData.infChartMap_overlap (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) :
    pullback.fst (M.infCover.f ⟨false⟩) (M.infCover.f ⟨true⟩) ≫ M.infChartMap ⟨false⟩ =
      pullback.snd (M.infCover.f ⟨false⟩) (M.infCover.f ⟨true⟩) ≫ M.infChartMap ⟨true⟩ := by
  let 𝒱 := M.infCover
  let B1 : Subalgebra k F₂ := D₂.A j₁ ⊔ D₂.A j₀
  let B2 : Subalgebra k F₂ := twoChartB2 (D₂.A j₁) M.f₂
  let B12 : Subalgebra k F₂ := B1 ⊔ B2
  let P : Scheme := pullback (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩)
  let j : Spec (.of B12) ⟶ P :=
    pullback.lift
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom))
      (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom))
      (by
        dsimp only [𝒱, TwoChartInfData.infCover, specOpenCoverOfLocalizations]
        rw [← Spec.map_comp, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl)))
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
      let d1 : B1 := ⟨M.f₂.1, (le_sup_left : D₂.A j₁ ≤ B1) M.f₂.2⟩
      have _ : IsLocalization.Away d1 B12 :=
        isLocalization_away_sup_adjoin_inv (le_sup_left : B1 ≤ B12) d1 M.hf₂_ne
          ((le_sup_right : B2 ≤ B12)
            ((le_sup_right : Algebra.adjoin k {(M.f₂ : F₂)⁻¹} ≤ B2)
              (Algebra.subset_adjoin (Set.mem_singleton _))))
          (sup_le le_sup_left
            (sup_le ((le_sup_left : D₂.A j₁ ≤ B1).trans le_sup_left) le_sup_right))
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
  refine ext_of_isDominant_of_isSeparated D₁.str ?_ j ?_
  · have h_false : M.infChartMap ⟨false⟩ ≫ D₁.str =
        𝒱.f ⟨false⟩ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (D₂.A j₁))) := by
      dsimp only [TwoChartInfData.infChartMap, 𝒱, TwoChartInfData.infCover, specOpenCoverOfLocalizations]
      rw [Category.assoc, D₁.ι_str, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext (M.Φ.commutes c)))
    have h_true : M.infChartMap ⟨true⟩ ≫ D₁.str =
        𝒱.f ⟨true⟩ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (D₂.A j₁))) := by
      dsimp only [TwoChartInfData.infChartMap, 𝒱, TwoChartInfData.infCover, specOpenCoverOfLocalizations]
      rw [Category.assoc, D₁.ι_str, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext (M.Φ.commutes c)))
    rw [Category.assoc, h_false, Category.assoc, h_true, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  · have hΦ12 : ∀ x, x ∈ (D₁.A i₀ ⊔ D₁.A i₁ : Subalgebra k F₁) → M.Φ x ∈ B12 := fun x hx => by
      let S : Subalgebra k F₁ :=
        { carrier := {y : F₁ | M.Φ y ∈ B12}
          mul_mem' := fun ha hb => by show M.Φ _ ∈ B12; rw [map_mul]; exact mul_mem ha hb
          one_mem' := by show M.Φ 1 ∈ B12; rw [map_one]; exact one_mem B12
          add_mem' := fun ha hb => by show M.Φ _ ∈ B12; rw [map_add]; exact add_mem ha hb
          zero_mem' := by show M.Φ 0 ∈ B12; rw [map_zero]; exact zero_mem B12
          algebraMap_mem' := fun c => by show M.Φ (algebraMap k F₁ c) ∈ B12; rw [M.Φ.commutes]; exact B12.algebraMap_mem c }
      exact (sup_le
        (fun y hy => (le_sup_left : B1 ≤ B12) ((le_sup_right : D₂.A j₀ ≤ B1) (M.h0 y hy)))
        (fun y hy => (le_sup_right : B2 ≤ B12) (M.h1 y hy)) : D₁.A i₀ ⊔ D₁.A i₁ ≤ S) hx
    let φ12 : (D₁.A i₀ ⊔ D₁.A i₁ : Subalgebra k F₁) →+* B12 := subalgebraMapOfAlgHom M.Φ hΦ12
    have hL : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B1 ≤ B12)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          ((Subalgebra.inclusion (le_sup_right : D₂.A j₀ ≤ B1)).toRingHom.comp
            (subalgebraMapOfAlgHom M.Φ M.h0))) =
        Spec.map (CommRingCat.ofHom φ12) ≫ D₁.toSchemeGlueData.f i₀ i₁ := by
      dsimp only [SubringGlueData.toSchemeGlueData]
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))
    have hR : Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B2 ≤ B12)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (subalgebraMapOfAlgHom M.Φ M.h1)) =
        Spec.map (CommRingCat.ofHom φ12) ≫
          D₁.toSchemeGlueData.t i₀ i₁ ≫ D₁.toSchemeGlueData.f i₁ i₀ := by
      dsimp only [SubringGlueData.toSchemeGlueData]
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))
    have hLHS : j ≫ pullback.fst (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ M.infChartMap ⟨false⟩ =
        Spec.map (CommRingCat.ofHom φ12) ≫ D₁.toSchemeGlueData.f i₀ i₁ ≫ D₁.ι i₀ :=
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ M.infChartMap ⟨false⟩) hj_fst).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ D₁.ι i₀) hL).trans (Category.assoc _ _ _)
    have hRHS : j ≫ pullback.snd (𝒱.f ⟨false⟩) (𝒱.f ⟨true⟩) ≫ M.infChartMap ⟨true⟩ =
        Spec.map (CommRingCat.ofHom φ12) ≫
          D₁.toSchemeGlueData.t i₀ i₁ ≫ D₁.toSchemeGlueData.f i₁ i₀ ≫ D₁.ι i₁ :=
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ M.infChartMap ⟨true⟩) hj_snd).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ D₁.ι i₁) hR).trans
          ((Category.assoc _ _ _).trans
            (congrArg (Spec.map (CommRingCat.ofHom φ12) ≫ ·) (Category.assoc _ _ _)))
    exact hLHS.trans ((congrArg (Spec.map (CommRingCat.ofHom φ12) ≫ ·)
      (D₁.toSchemeGlueData.glue_condition i₀ i₁).symm).trans hRHS.symm)

/-- Glued morphism `Spec (D₂.A j₁) ⟶ D₁.glued` on the infinity chart. -/
def TwoChartInfData.infMap (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) :
    Spec (.of (D₂.A j₁)) ⟶ D₁.glued :=
  Scheme.Cover.glueMorphisms M.infCover (fun b => M.infChartMap b) (by
    intro b₁ b₂
    rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
    · have _ : IsOpenImmersion (M.infCover.f ⟨false⟩) := M.infCover.map_prop ⟨false⟩
      rw [(cancel_mono (M.infCover.f ⟨false⟩)).mp (pullback.condition (f := M.infCover.f ⟨false⟩) (g := M.infCover.f ⟨false⟩))]
    · exact M.infChartMap_overlap
    · rw [← cancel_epi (pullbackSymmetry (M.infCover.f ⟨false⟩) (M.infCover.f ⟨true⟩)).hom]
      change (pullbackSymmetry _ _).hom ≫ pullback.fst _ _ ≫ M.infChartMap ⟨true⟩ =
        (pullbackSymmetry _ _).hom ≫ pullback.snd _ _ ≫ M.infChartMap ⟨false⟩
      rw [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      exact M.infChartMap_overlap.symm
    · have _ : IsOpenImmersion (M.infCover.f ⟨true⟩) := M.infCover.map_prop ⟨true⟩
      rw [(cancel_mono (M.infCover.f ⟨true⟩)).mp (pullback.condition (f := M.infCover.f ⟨true⟩) (g := M.infCover.f ⟨true⟩))])

lemma TwoChartInfData.ι_false_infMap (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) :
    M.infCover.f ⟨false⟩ ≫ M.infMap = M.infChartMap ⟨false⟩ :=
  Scheme.Cover.ι_glueMorphisms M.infCover _ _ ⟨false⟩

lemma TwoChartInfData.ι_true_infMap (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) :
    M.infCover.f ⟨true⟩ ≫ M.infMap = M.infChartMap ⟨true⟩ :=
  Scheme.Cover.ι_glueMorphisms M.infCover _ _ ⟨true⟩

lemma TwoChartInfData.infMap_over (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) :
    M.infMap ≫ D₁.str = Spec.map (CommRingCat.ofHom (algebraMap k (D₂.A j₁))) := by
  refine Scheme.Cover.hom_ext M.infCover _ _ fun b => ?_
  rcases b with ⟨_ | _⟩
  · rw [← Category.assoc, M.ι_false_infMap]
    dsimp only [TwoChartInfData.infChartMap, TwoChartInfData.infCover, specOpenCoverOfLocalizations]
    rw [Category.assoc, D₁.ι_str, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext (M.Φ.commutes c)))
  · rw [← Category.assoc, M.ι_true_infMap]
    dsimp only [TwoChartInfData.infChartMap, TwoChartInfData.infCover, specOpenCoverOfLocalizations]
    rw [Category.assoc, D₁.ι_str, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext (M.Φ.commutes c)))

lemma TwoChartInfData.overlap (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) :
    D₂.toSchemeGlueData.f j₁ j₀ ≫ M.infMap =
      (D₂.toSchemeGlueData.t j₁ j₀ ≫ D₂.toSchemeGlueData.f j₀ j₁) ≫ M.chart0 := by
  have h1 : D₂.toSchemeGlueData.f j₁ j₀ ≫ M.infMap = M.infChartMap ⟨false⟩ := M.ι_false_infMap
  have hspec :
      Spec.map (CommRingCat.ofHom
        ((Subalgebra.inclusion (le_sup_right : D₂.A j₀ ≤ D₂.A j₁ ⊔ D₂.A j₀)).toRingHom.comp
          (subalgebraMapOfAlgHom M.Φ M.h0))) =
      (D₂.toSchemeGlueData.t j₁ j₀ ≫ D₂.toSchemeGlueData.f j₀ j₁) ≫
        Spec.map (CommRingCat.ofHom (subalgebraMapOfAlgHom M.Φ M.h0)) := by
    dsimp only [SubringGlueData.toSchemeGlueData]
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))
  exact h1.trans ((congrArg (· ≫ D₁.ι i₀) hspec).trans (Category.assoc _ _ _))

/-- Glued morphism `D₂.glued ⟶ D₁.glued` from `TwoChartInfData`. -/
def TwoChartInfData.glueHom (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) (hj : ∀ j : D₂.J, j = j₀ ∨ j = j₁)
    (g : ∀ j : D₂.J, Spec (.of (D₂.A j)) ⟶ D₁.glued) (hg0 : g j₀ = M.chart0) (hg1 : g j₁ = M.infMap) :
    D₂.glued ⟶ D₁.glued :=
  Multicoequalizer.desc D₂.toSchemeGlueData.diagram _ g (by
    rintro ⟨a, b⟩
    change D₂.toSchemeGlueData.f a b ≫ g a = (D₂.toSchemeGlueData.t a b ≫ D₂.toSchemeGlueData.f b a) ≫ g b
    rcases hj a with ha | ha <;> rcases hj b with hb | hb <;> subst a <;> subst b
    · exact twoChart_glue_compat_diag _ _ _ (D₂.toSchemeGlueData.t_id j₀)
    · rw [hg0, hg1]; exact twoChart_glue_compat_symm _ _ _ _ _ _ (D₂.toSchemeGlueData.t_inv j₀ j₁) M.overlap
    · rw [hg0, hg1]; exact M.overlap
    · exact twoChart_glue_compat_diag _ _ _ (D₂.toSchemeGlueData.t_id j₁))

lemma TwoChartInfData.ι_glueHom_j₀ (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) (hj : ∀ j : D₂.J, j = j₀ ∨ j = j₁)
    (g : ∀ j : D₂.J, Spec (.of (D₂.A j)) ⟶ D₁.glued) (hg0 : g j₀ = M.chart0) (hg1 : g j₁ = M.infMap) :
    D₂.ι j₀ ≫ M.glueHom hj g hg0 hg1 = M.chart0 :=
  (Multicoequalizer.π_desc D₂.toSchemeGlueData.diagram _ g _ j₀).trans hg0

lemma TwoChartInfData.glueHom_over (M : TwoChartInfData D₁ D₂ i₀ i₁ j₀ j₁) (hj : ∀ j : D₂.J, j = j₀ ∨ j = j₁)
    (g : ∀ j : D₂.J, Spec (.of (D₂.A j)) ⟶ D₁.glued) (hg0 : g j₀ = M.chart0) (hg1 : g j₁ = M.infMap) :
    M.glueHom hj g hg0 hg1 ≫ D₁.str = D₂.str := by
  refine D₂.glued_hom_ext fun j => ?_
  rcases hj j with hj' | hj' <;> subst j
  · rw [← Category.assoc, M.ι_glueHom_j₀ hj g hg0 hg1, D₂.ι_str]
    dsimp only [TwoChartInfData.chart0]; rw [Category.assoc, D₁.ι_str, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => Subtype.ext (M.Φ.commutes c)))
  · have h1 : D₂.ι j₁ ≫ M.glueHom hj g hg0 hg1 = M.infMap :=
      (Multicoequalizer.π_desc D₂.toSchemeGlueData.diagram _ g _ j₁).trans hg1
    rw [← Category.assoc, h1, D₂.ι_str]; exact M.infMap_over

end TwoChartInfGluing

/-! ## Section 1: Affine-Linear Automorphisms of `k[X]`, `RatFunc k`, and `ℙ¹_k` -/

section P1AffineIso

variable {k : Type u} [Field k]

/-- Affine-linear automorphism `X ↦ a * X + γ` of `k[X]`. -/
def polyAffineEquiv (a : kˣ) (γ : k) : k[X] ≃ₐ[k] k[X] :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ))
    (Polynomial.aeval (Polynomial.C (a⁻¹ : kˣ).1 * Polynomial.X + Polynomial.C (-(a⁻¹ : kˣ).1 * γ)))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
        Polynomial.aeval_X, map_add, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      calc _ = Polynomial.C ((a⁻¹ : kˣ).1 * a.1) * Polynomial.X +
            Polynomial.C ((a⁻¹ : kˣ).1 * γ + -(a⁻¹ : kˣ).1 * γ) := by
            simp only [map_mul, map_neg, map_add]; ring
        _ = Polynomial.X := by rw [a.inv_mul]; simp)
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
        Polynomial.aeval_X, map_add, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      calc _ = Polynomial.C (a.1 * (a⁻¹ : kˣ).1) * Polynomial.X +
            Polynomial.C (-(a.1 * (a⁻¹ : kˣ).1) * γ + γ) := by
            simp only [map_mul, map_neg, map_add]; ring
        _ = Polynomial.X := by rw [a.mul_inv]; simp)

lemma polyAffineEquiv_X (a : kˣ) (γ : k) :
    polyAffineEquiv a γ Polynomial.X = Polynomial.C a.1 * Polynomial.X + Polynomial.C γ :=
  Polynomial.aeval_X _

lemma polyAffineEquiv_one (γ : k) : polyAffineEquiv (1 : kˣ) γ = polyTranslationEquiv γ := by
  apply AlgEquiv.coe_toAlgHom_injective; apply Polynomial.algHom_ext
  change polyAffineEquiv (1 : kˣ) γ Polynomial.X = polyTranslationEquiv γ Polynomial.X
  rw [polyAffineEquiv_X]
  change Polynomial.C (1 : k) * Polynomial.X + Polynomial.C γ =
    Polynomial.aeval (Polynomial.X + Polynomial.C γ) Polynomial.X
  rw [Polynomial.aeval_X, map_one, one_mul]

lemma polyAffineEquiv_symm (a : kˣ) (γ : k) :
    (polyAffineEquiv a γ).symm = polyAffineEquiv a⁻¹ (-(a⁻¹ : kˣ).1 * γ) := by
  apply AlgEquiv.coe_toAlgHom_injective; apply Polynomial.algHom_ext; rfl

/-- Affine-linear automorphism `X ↦ a * X + γ` of `RatFunc k`. -/
def ratAffineEquiv (k : Type u) [Field k] (a : kˣ) (γ : k) : RatFunc k ≃+* RatFunc k :=
  IsFractionRing.ringEquivOfRingEquiv (polyAffineEquiv a γ).toRingEquiv

lemma ratAffineEquiv_algebraMap (a : kˣ) (γ : k) (p : k[X]) :
    ratAffineEquiv k a γ (algebraMap k[X] (RatFunc k) p) = algebraMap k[X] (RatFunc k) (polyAffineEquiv a γ p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

lemma ratAffineEquiv_ratC (a : kˣ) (γ : k) (c : k) : ratAffineEquiv k a γ (ratC c) = ratC c := by
  change ratAffineEquiv k a γ (algebraMap k[X] (RatFunc k) (Polynomial.C c)) = _
  rw [ratAffineEquiv_algebraMap, ← Polynomial.algebraMap_eq, (polyAffineEquiv a γ).commutes]; rfl

lemma ratAffineEquiv_ratX (a : kˣ) (γ : k) : ratAffineEquiv k a γ (ratX k) = ratC a.1 * ratX k + ratC γ := by
  change ratAffineEquiv k a γ (algebraMap k[X] (RatFunc k) Polynomial.X) = _
  rw [ratAffineEquiv_algebraMap, polyAffineEquiv_X, map_add, map_mul]; rfl

lemma ratAffineEquiv_symm (a : kˣ) (γ : k) :
    (ratAffineEquiv k a γ).symm = ratAffineEquiv k a⁻¹ (-(a⁻¹ : kˣ).1 * γ) := by
  change IsFractionRing.ringEquivOfRingEquiv (polyAffineEquiv a γ).symm.toRingEquiv = _
  rw [polyAffineEquiv_symm]; rfl

/-- `k`-algebra hom `RatFunc k →ₐ[k] RatFunc k` induced by `ratAffineEquiv`. -/
def ratAffineAlgHom (k : Type u) [Field k] (a : kˣ) (γ : k) : RatFunc k →ₐ[k] RatFunc k where
  toRingHom := (ratAffineEquiv k a γ).toRingHom
  commutes' c := ratAffineEquiv_ratC a γ c

lemma ratAffineEquiv_mem_p1A1Ring (a : kˣ) (γ : k) {x : RatFunc k} (hx : x ∈ p1A1Ring k) :
    ratAffineEquiv k a γ x ∈ p1A1Ring k :=
  Algebra.adjoin_induction
    (fun _ hy => by
      rw [Set.mem_singleton_iff.mp hy, ratAffineEquiv_ratX]
      exact add_mem (mul_mem ((p1A1Ring k).algebraMap_mem a.1) (Algebra.subset_adjoin (Set.mem_singleton _)))
        ((p1A1Ring k).algebraMap_mem γ))
    (fun c => by change ratAffineEquiv k a γ (ratC c) ∈ p1A1Ring k; rw [ratAffineEquiv_ratC]; exact (p1A1Ring k).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) hx

/-- Ring map `p1A1Ring k →+* p1A1Ring k` induced by `X ↦ a X + γ`. -/
def p1A1AffineHom (k : Type u) [Field k] (a : kˣ) (γ : k) : p1A1Ring k →+* p1A1Ring k where
  toFun x := ⟨ratAffineEquiv k a γ x.1, ratAffineEquiv_mem_p1A1Ring a γ x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def p1AffF2 (k : Type u) [Field k] (a : kˣ) (γ : k) : p1InfRing k :=
  ⟨ratC a.1 + ratC γ * (ratX k)⁻¹,
    add_mem ((p1InfRing k).algebraMap_mem a.1)
      (mul_mem ((p1InfRing k).algebraMap_mem γ) (Algebra.subset_adjoin (Set.mem_singleton _)))⟩

lemma p1AffF2_ne_zero (k : Type u) [Field k] (a : kˣ) (γ : k) :
    ((p1AffF2 k a γ : p1InfRing k) : RatFunc k) ≠ 0 := by
  intro h0
  have hmul : ratC a.1 * ratX k + ratC γ = 0 := by
    have := congrArg (· * ratX k) h0
    dsimp only [p1AffF2] at this
    rw [add_mul, mul_assoc, inv_mul_cancel₀ (ratX_ne_zero k), mul_one, zero_mul] at this
    exact this
  have hne : ratAffineEquiv k a γ (ratX k) ≠ 0 := (map_ne_zero _).mpr (ratX_ne_zero k)
  rw [ratAffineEquiv_ratX] at hne
  exact hne hmul

lemma ratAffineEquiv_mem_p1InfB2 (k : Type u) [Field k] (a : kˣ) (γ : k)
    {x : RatFunc k} (hx : x ∈ p1InfRing k) :
    ratAffineEquiv k a γ x ∈ twoChartB2 (p1InfRing k) (p1AffF2 k a γ) :=
  Algebra.adjoin_induction
    (fun _ hy => by
      rw [Set.mem_singleton_iff.mp hy, map_inv₀, ratAffineEquiv_ratX]
      have hinv : (ratC a.1 * ratX k + ratC γ)⁻¹ = (ratX k)⁻¹ * ((p1AffF2 k a γ : p1InfRing k) : RatFunc k)⁻¹ := by
        dsimp only [p1AffF2]; rw [← mul_inv]; congr 1
        calc ratC a.1 * ratX k + ratC γ
            = ratC a.1 * ratX k + ratC γ * ((ratX k)⁻¹ * ratX k) := by rw [inv_mul_cancel₀ (ratX_ne_zero k), mul_one]
          _ = ratX k * (ratC a.1 + ratC γ * (ratX k)⁻¹) := by ring
      rw [hinv]
      exact mul_mem
        ((le_sup_left : p1InfRing k ≤ twoChartB2 (p1InfRing k) (p1AffF2 k a γ))
          (Algebra.subset_adjoin (Set.mem_singleton _)))
        ((le_sup_right : Algebra.adjoin k {((p1AffF2 k a γ : p1InfRing k) : RatFunc k)⁻¹} ≤
            twoChartB2 (p1InfRing k) (p1AffF2 k a γ))
          (Algebra.subset_adjoin (Set.mem_singleton _))))
    (fun c => by
      change ratAffineEquiv k a γ (ratC c) ∈ twoChartB2 (p1InfRing k) (p1AffF2 k a γ)
      rw [ratAffineEquiv_ratC]; exact (twoChartB2 _ _).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) hx

/-- `TwoChartInfData` for the affine-linear endomorphism `X ↦ a X + γ` of `p1GlueData k`. -/
def p1AffData (k : Type u) [Field k] (a : kˣ) (γ : k) :
    TwoChartInfData (p1GlueData k) (p1GlueData k) ⟨false⟩ ⟨true⟩ ⟨false⟩ ⟨true⟩ where
  f₂ := p1AffF2 k a γ
  hf₂_ne := p1AffF2_ne_zero k a γ
  hcov P := by
    let Q : Ideal (p1InfRing k) := P.asIdeal
    let u : p1InfRing k := (p1GlueData k).loc ⟨true⟩ ⟨false⟩
    by_cases h1 : u ∈ Q
    · right; intro h2
      have heq : (1 : p1InfRing k) = algebraMap k (p1InfRing k) (a⁻¹ : kˣ).1 * p1AffF2 k a γ -
          algebraMap k (p1InfRing k) ((a⁻¹ : kˣ).1 * γ) * u := by
        apply Subtype.ext
        change (1 : RatFunc k) = ratC (a⁻¹ : kˣ).1 * (ratC a.1 + ratC γ * (ratX k)⁻¹) -
          ratC ((a⁻¹ : kˣ).1 * γ) * (ratX k)⁻¹
        rw [mul_add, ← map_mul, a.inv_mul, map_one, map_mul]; ring
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr (heq ▸ sub_mem
        (Ideal.mul_mem_left Q _ h2) (Ideal.mul_mem_left Q _ h1)))
    · exact Or.inl h1
  Φ := ratAffineAlgHom k a γ
  h0 _ hx := ratAffineEquiv_mem_p1A1Ring a γ hx
  h1 _ hx := ratAffineEquiv_mem_p1InfB2 k a γ hx

def p1AffChart (k : Type u) [Field k] (a : kˣ) (γ : k) (b : ULift.{u} Bool) :
    Spec (.of ((p1GlueData k).A b)) ⟶ (p1GlueData k).glued :=
  match b with | ⟨false⟩ => (p1AffData k a γ).chart0 | ⟨true⟩ => (p1AffData k a γ).infMap

def p1GlueAffineHom (k : Type u) [Field k] (a : kˣ) (γ : k) :
    (p1GlueData k).glued ⟶ (p1GlueData k).glued :=
  (p1AffData k a γ).glueHom uliftBool_eq (p1AffChart k a γ) rfl rfl

lemma ι_false_p1GlueAffineHom (k : Type u) [Field k] (a : kˣ) (γ : k) :
    (p1GlueData k).ι ⟨false⟩ ≫ p1GlueAffineHom k a γ =
      Spec.map (CommRingCat.ofHom (p1A1AffineHom k a γ)) ≫ (p1GlueData k).ι ⟨false⟩ :=
  ((p1AffData k a γ).ι_glueHom_j₀ uliftBool_eq (p1AffChart k a γ) rfl rfl).trans
    (congrArg (· ≫ (p1GlueData k).ι ⟨false⟩)
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))))

lemma p1GlueAffineHom_over (k : Type u) [Field k] (a : kˣ) (γ : k) :
    p1GlueAffineHom k a γ ≫ (p1GlueData k).str = (p1GlueData k).str :=
  (p1AffData k a γ).glueHom_over uliftBool_eq (p1AffChart k a γ) rfl rfl

lemma p1GlueAffineHom_comp_id (k : Type u) [Field k] (a : kˣ) (γ : k) :
    p1GlueAffineHom k a γ ≫ p1GlueAffineHom k a⁻¹ (-(a⁻¹ : kˣ).1 * γ) = 𝟙 (p1GlueData k).glued :=
  subringGlue_comp_eq_id (p1GlueData k) (p1GlueData k) ⟨false⟩ ⟨false⟩
    (p1GlueAffineHom_over k a γ) (p1GlueAffineHom_over k a⁻¹ (-(a⁻¹ : kˣ).1 * γ))
    (ι_false_p1GlueAffineHom k a γ) (ι_false_p1GlueAffineHom k a⁻¹ (-(a⁻¹ : kˣ).1 * γ)) fun x =>
      Subtype.ext (by
        change ratAffineEquiv k a γ (ratAffineEquiv k a⁻¹ (-(a⁻¹ : kˣ).1 * γ) x.1) = x.1
        rw [← ratAffineEquiv_symm]; exact (ratAffineEquiv k a γ).apply_symm_apply x.1)

/-- Affine-linear `k`-automorphism `p1AffineIso k a γ : ℙ¹_k ≅ ℙ¹_k` restricting to `X ↦ a X + γ`
on `A1Open (Spec k)`. -/
def p1AffineIso (k : Type u) [Field k] (a : kˣ) (γ : k) :
    (projectiveLine k).toScheme ≅ (projectiveLine k).toScheme :=
  (p1GlueIsoProjectiveLine k).symm ≪≫
    { hom := p1GlueAffineHom k a γ
      inv := p1GlueAffineHom k a⁻¹ (-(a⁻¹ : kˣ).1 * γ)
      hom_inv_id := p1GlueAffineHom_comp_id k a γ
      inv_hom_id := by
        have h := p1GlueAffineHom_comp_id k a⁻¹ (-(a⁻¹ : kˣ).1 * γ)
        have hγ : -((a⁻¹)⁻¹ : kˣ).1 * (-(a⁻¹ : kˣ).1 * γ) = γ := by
          rw [inv_inv]
          calc -a.1 * (-(a⁻¹ : kˣ).1 * γ) = (a.1 * (a⁻¹ : kˣ).1) * γ := by ring
            _ = γ := by rw [a.mul_inv, one_mul]
        rw [hγ, inv_inv] at h
        exact h } ≪≫
    p1GlueIsoProjectiveLine k

lemma p1AffineIso_over (k : Type u) [Field k] (a : kˣ) (γ : k) :
    (p1AffineIso k a γ).hom ≫ (projectiveLine k).str = (projectiveLine k).str := by
  dsimp only [p1AffineIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, p1GlueIsoProjectiveLine_over, p1GlueAffineHom_over]
  rw [← p1GlueIsoProjectiveLine_over, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
lemma p1AffineIso_restrict_A1 (k : Type u) [Field k] (a : kˣ) (γ : k) :
    (A1Open (Spec (.of k))).ι ≫ (p1AffineIso k a γ).hom =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom (polyAffineEquiv a γ).toRingHom) ≫
        (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι := by
  have hι := ι_false_p1GlueIsoProjectiveLine k
  have hinv : (A1Open (Spec (.of k))).ι ≫ (p1GlueIsoProjectiveLine k).inv =
      (A1SpecIso k).hom ≫ Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring k).symm.toRingHom) ≫
        (p1GlueData k).ι ⟨false⟩ :=
    ι_false_projectiveLineToP1Glue k
  dsimp only [p1AffineIso]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← Category.assoc, hinv]
  simp only [Category.assoc]
  rw [← Category.assoc ((p1GlueData k).ι ⟨false⟩), ι_false_p1GlueAffineHom, Category.assoc, hι]
  simp only [← Spec.map_comp_assoc]
  congr 2; apply congrArg Spec.map; apply CommRingCat.hom_ext
  refine RingHom.ext fun p => ?_
  apply (polyEquivP1A1Ring k).injective
  change (polyEquivP1A1Ring k) ((polyEquivP1A1Ring k).symm
      (p1A1AffineHom k a γ (polyEquivP1A1Ring k p))) =
    polyEquivP1A1Ring k (polyAffineEquiv a γ p)
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Subalgebra.coe_add, hp₁, hp₂]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow]
    change ratAffineEquiv k a γ ((polyEquivP1A1Ring k (Polynomial.C c) : p1A1Ring k) : RatFunc k) *
        (ratAffineEquiv k a γ ((polyEquivP1A1Ring k Polynomial.X : p1A1Ring k) : RatFunc k)) ^ n = _
    have hC : ∀ d : k, ((polyEquivP1A1Ring k (Polynomial.C d) : p1A1Ring k) : RatFunc k) = ratC d :=
      fun d => congrArg (Subtype.val : p1A1Ring k → RatFunc k) ((polyEquivP1A1Ring k).commutes d)
    have hAC : polyAffineEquiv a γ (Polynomial.C c) = Polynomial.C c :=
      (polyAffineEquiv a γ).commutes c
    rw [hAC, polyAffineEquiv_X, map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul,
      hC c, hC a.1, hC γ, polyEquivP1A1Ring_X k, ratAffineEquiv_ratC, ratAffineEquiv_ratX]

lemma p1AffineIso_one_eq_p1TranslationIso (k : Type u) [Field k] (γ : k) :
    p1AffineIso k 1 γ = p1TranslationIso k γ := by
  ext1
  have _ : IsReduced (p1GlueData k).glued := subringGlue_isReduced (p1GlueData k)
  have _ : IsReduced (projectiveLine k).toScheme :=
    isReduced_of_isOpenImmersion (p1GlueIsoProjectiveLine k).inv
  have _ : IrreducibleSpace (projectiveLine k).toScheme :=
    (p1GlueIsoProjectiveLine k).hom.homeomorph.irreducibleSpace_iff.mp inferInstance
  let ιA1 : (A1Open (Spec (.of k))).toScheme ⟶ (projectiveLine k).toScheme :=
    (A1Open (Spec (.of k))).ι
  have _ : IsOpenImmersion ιA1 := inferInstanceAs (IsOpenImmersion (A1Open (Spec (.of k))).ι)
  have _ : IsDominant ιA1 := by
    have _ : Nonempty (A1Open (Spec (.of k))).toScheme :=
      ⟨(A1SpecIso k).inv.base ⟨⊥, Ideal.isPrime_bot⟩⟩
    exact isDominant_of_openImmersion_irreducible ιA1
  refine ext_of_isDominant_of_isSeparated (projectiveLine k).str
    (by rw [p1AffineIso_over, p1TranslationIso_over]) ιA1 ?_
  change (A1Open (Spec (.of k))).ι ≫ (p1AffineIso k 1 γ).hom =
    (A1Open (Spec (.of k))).ι ≫ (p1TranslationIso k γ).hom
  rw [p1AffineIso_restrict_A1, p1TranslationIso_restrict_A1, polyAffineEquiv_one]

end P1AffineIso

/-! ## Section 2: Isomorphisms of Smooth Hyperelliptic Curves Induced by Affine Transformations -/

section SmoothHyperellipticIso

variable {k : Type u} [Field k]

/-- Field isomorphism `HyperCurveField g₁ ≃+* HyperCurveField g₂` sending `x ↦ a x + γ, y ↦ b y`
when `g₁(a X + γ) = b² g₂(X)`. -/
def hyperFieldAffineEquiv {g₁ g₂ : k[X]} (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    HyperCurveField g₁ ≃+* HyperCurveField g₂ :=
  have hrel_rat : ratAffineEquiv k a γ (fRat 1 g₁) = (ratC b.1) ^ 2 * fRat 1 g₂ := by
    rw [fRat_eq_algebraMap, fRat_eq_algebraMap, map_one, one_mul, one_mul,
      ratAffineEquiv_algebraMap]
    have hcomp : polyAffineEquiv a γ g₁ = g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) := by
      change Polynomial.aeval _ g₁ = _
      rw [Polynomial.aeval_def]; rfl
    rw [hcomp, hrel, map_mul, ← map_pow]; rfl
  let fwd : HyperCurveField g₁ →+* HyperCurveField g₂ :=
    { toFun := fun z => ⟨ratAffineEquiv k a γ z.fst, ratC b.1 * ratAffineEquiv k a γ z.snd⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y => by
        ext
        · simp only [quadExt_mul_fst, map_add, map_mul, hrel_rat]; ring
        · simp only [quadExt_mul_snd, map_add, map_mul]; ring
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp [map_add, mul_add] }
  let inv : HyperCurveField g₂ →+* HyperCurveField g₁ :=
    { toFun := fun z => ⟨(ratAffineEquiv k a γ).symm z.fst, ratC (b⁻¹ : kˣ).1 * (ratAffineEquiv k a γ).symm z.snd⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y => by
        have hrel_inv : (ratAffineEquiv k a γ).symm (fRat 1 g₂) = (ratC (b⁻¹ : kˣ).1) ^ 2 * fRat 1 g₁ := by
          apply (ratAffineEquiv k a γ).injective
          rw [RingEquiv.apply_symm_apply, map_mul, map_pow, ratAffineEquiv_ratC, hrel_rat, ← mul_assoc,
            ← mul_pow, ← map_mul, b.inv_mul, map_one, one_pow, one_mul]
        ext
        · simp only [quadExt_mul_fst, map_add, map_mul, hrel_inv]; ring
        · simp only [quadExt_mul_snd, map_add, map_mul]; ring
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp [map_add, mul_add] }
  RingEquiv.ofRingHom fwd inv
    (by
      ext z
      · exact (ratAffineEquiv k a γ).apply_symm_apply z.fst
      · change ratC b.1 * ratAffineEquiv k a γ (ratC (b⁻¹ : kˣ).1 * (ratAffineEquiv k a γ).symm z.snd) = z.snd
        rw [map_mul, ratAffineEquiv_ratC, RingEquiv.apply_symm_apply, ← mul_assoc, ← map_mul, b.mul_inv, map_one, one_mul])
    (by
      ext z
      · exact (ratAffineEquiv k a γ).symm_apply_apply z.fst
      · change ratC (b⁻¹ : kˣ).1 * (ratAffineEquiv k a γ).symm (ratC b.1 * ratAffineEquiv k a γ z.snd) = z.snd
        have hratC_symm : (ratAffineEquiv k a γ).symm (ratC b.1) = ratC b.1 :=
          (ratAffineEquiv k a γ).injective (by rw [RingEquiv.apply_symm_apply, ratAffineEquiv_ratC])
        rw [map_mul, hratC_symm, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, b.inv_mul, map_one, one_mul])

def hyperFieldAffineAlgHom {g₁ g₂ : k[X]} (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    HyperCurveField g₁ →ₐ[k] HyperCurveField g₂ where
  toRingHom := (hyperFieldAffineEquiv a γ b hrel).toRingHom
  commutes' c := QuadExt.ext (ratAffineEquiv_ratC a γ c)
    (by change ratC b.1 * ratAffineEquiv k a γ 0 = 0; rw [map_zero, mul_zero])

def hyperAffF2 (g : k[X]) (a : kˣ) (γ : k) : hyperInfSubalgebra g :=
  ⟨⟨ratC a.1 + ratC γ * (ratX k)⁻¹, 0⟩,
    add_mem ((p1InfRing k).algebraMap_mem a.1)
      (mul_mem ((p1InfRing k).algebraMap_mem γ) (Algebra.subset_adjoin (Set.mem_singleton _))),
    by simp [zero_mem]⟩

lemma hyperAffF2_ne_zero (g : k[X]) (a : kˣ) (γ : k) :
    ((hyperAffF2 g a γ : hyperInfSubalgebra g) : HyperCurveField g) ≠ 0 :=
  fun h0 => p1AffF2_ne_zero k a γ (congrArg QuadExt.fst h0)

lemma hyperFieldAffine_mem_A1 {g₁ g₂ : k[X]} (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂)
    {z : HyperCurveField g₁} (hz : z ∈ hyperA1Subalgebra g₁) :
    hyperFieldAffineAlgHom a γ b hrel z ∈ hyperA1Subalgebra g₂ :=
  ⟨ratAffineEquiv_mem_p1A1Ring a γ hz.1,
    mul_mem ((p1A1Ring k).algebraMap_mem b.1) (ratAffineEquiv_mem_p1A1Ring a γ hz.2)⟩

lemma hyperFieldAffine_mem_InfB2 {g₁ g₂ : k[X]}
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree)
    (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂)
    {z : HyperCurveField g₁} (hz : z ∈ hyperInfSubalgebra g₁) :
    let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
    hyperFieldAffineAlgHom a γ b hrel z ∈ twoChartB2 (hyperInfSubalgebra g₂) (hyperAffF2 g₂ a γ) := by
  let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
  let B₂ : Subalgebra k (HyperCurveField g₂) := twoChartB2 (hyperInfSubalgebra g₂) (hyperAffF2 g₂ a γ)
  have hx0 : ratX k ≠ 0 := ratX_ne_zero k
  have hf₂_fst_ne : ratC a.1 + ratC γ * (ratX k)⁻¹ ≠ 0 := p1AffF2_ne_zero k a γ
  have hf₂_ne : ((hyperAffF2 g₂ a γ : hyperInfSubalgebra g₂) : HyperCurveField g₂) ≠ 0 :=
    hyperAffF2_ne_zero g₂ a γ
  have hfactor : ratC a.1 * ratX k + ratC γ = ratX k * (ratC a.1 + ratC γ * (ratX k)⁻¹) := by
    calc ratC a.1 * ratX k + ratC γ
        = ratC a.1 * ratX k + ratC γ * ((ratX k)⁻¹ * ratX k) := by rw [inv_mul_cancel₀ hx0, mul_one]
      _ = ratX k * (ratC a.1 + ratC γ * (ratX k)⁻¹) := by ring
  have hf₂_inv : ((hyperAffF2 g₂ a γ : hyperInfSubalgebra g₂) : HyperCurveField g₂)⁻¹ =
      ⟨(ratC a.1 + ratC γ * (ratX k)⁻¹)⁻¹, 0⟩ := by
    apply mul_left_cancel₀ hf₂_ne; rw [mul_inv_cancel₀ hf₂_ne]; symm
    apply QuadExt.ext
    · change (ratC a.1 + ratC γ * (ratX k)⁻¹) * (ratC a.1 + ratC γ * (ratX k)⁻¹)⁻¹ + fRat 1 g₂ * 0 * 0 = 1
      rw [mul_zero, add_zero, mul_inv_cancel₀ hf₂_fst_ne]
    · change (ratC a.1 + ratC γ * (ratX k)⁻¹) * 0 + 0 * (ratC a.1 + ratC γ * (ratX k)⁻¹)⁻¹ = 0
      rw [mul_zero, zero_mul, add_zero]
  have hf₂_inv_mem : ((hyperAffF2 g₂ a γ : hyperInfSubalgebra g₂) : HyperCurveField g₂)⁻¹ ∈ B₂ :=
    (le_sup_right : Algebra.adjoin k {((hyperAffF2 g₂ a γ : hyperInfSubalgebra g₂) : HyperCurveField g₂)⁻¹} ≤ B₂)
      (Algebra.subset_adjoin (Set.mem_singleton _))
  have hm_eq : halfDegCeil g₁ = halfDegCeil g₂ := by
    have h1 := congrArg Polynomial.natDegree hrel
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X a.1 a.ne_zero,
      mul_one, Polynomial.natDegree_C_mul (pow_ne_zero 2 b.ne_zero)] at h1
    dsimp [halfDegCeil]; rw [h1]
  have hP1Inf_B₂ : ∀ x, x ∈ p1InfRing k → (⟨ratAffineEquiv k a γ x, 0⟩ : HyperCurveField g₂) ∈ B₂ := fun x hx =>
    Algebra.adjoin_induction
      (fun _ hy => by
        rw [Set.mem_singleton_iff.mp hy, map_inv₀, ratAffineEquiv_ratX]
        have hinv : (⟨(ratC a.1 * ratX k + ratC γ)⁻¹, 0⟩ : HyperCurveField g₂) =
            (⟨(ratX k)⁻¹, 0⟩ : HyperCurveField g₂) *
              ((hyperAffF2 g₂ a γ : hyperInfSubalgebra g₂) : HyperCurveField g₂)⁻¹ := by
          rw [hf₂_inv]; apply QuadExt.ext
          · simp only [quadExt_mul_fst, mul_zero, add_zero]
            rw [hfactor, mul_inv]
          · simp
        rw [hinv]
        exact mul_mem
          ((le_sup_left : hyperInfSubalgebra g₂ ≤ B₂)
            ⟨Algebra.subset_adjoin (Set.mem_singleton _), by simp [zero_mem]⟩) hf₂_inv_mem)
      (fun c => by
        change (⟨ratAffineEquiv k a γ (ratC c), 0⟩ : HyperCurveField g₂) ∈ B₂
        rw [ratAffineEquiv_ratC]; exact B₂.algebraMap_mem c)
      (fun u v _ _ h1 h2 => by
        have heq : (⟨ratAffineEquiv k a γ (u + v), 0⟩ : HyperCurveField g₂) =
            ⟨ratAffineEquiv k a γ u, 0⟩ + ⟨ratAffineEquiv k a γ v, 0⟩ := by ext <;> simp
        rw [heq]; exact add_mem h1 h2)
      (fun u v _ _ h1 h2 => by
        have heq : (⟨ratAffineEquiv k a γ (u * v), 0⟩ : HyperCurveField g₂) =
            ⟨ratAffineEquiv k a γ u, 0⟩ * ⟨ratAffineEquiv k a γ v, 0⟩ := by ext <;> simp
        rw [heq]; exact mul_mem h1 h2) hx
  let gen₂ : hyperInfSubalgebra g₂ := ⟨⟨0, ((ratX k) ^ halfDegCeil g₂)⁻¹⟩, zero_mem _, by
    rw [inv_mul_cancel₀ (pow_ne_zero _ hx0)]; exact one_mem _⟩
  have hpow_inv : ∀ m : ℕ, (((hyperAffF2 g₂ a γ : hyperInfSubalgebra g₂) : HyperCurveField g₂)⁻¹) ^ m =
      ⟨((ratC a.1 + ratC γ * (ratX k)⁻¹)⁻¹) ^ m, 0⟩ := fun m => by
    rw [hf₂_inv]; induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih => rw [pow_succ, ih, pow_succ]; apply QuadExt.ext <;> simp
  have hdecomp : hyperFieldAffineAlgHom a γ b hrel z =
      ⟨ratAffineEquiv k a γ z.fst, 0⟩ + algebraMap k (HyperCurveField g₂) b.1 *
        ⟨ratAffineEquiv k a γ (z.snd * (ratX k) ^ halfDegCeil g₁), 0⟩ * (gen₂ : HyperCurveField g₂) *
        (((hyperAffF2 g₂ a γ : hyperInfSubalgebra g₂) : HyperCurveField g₂)⁻¹) ^ halfDegCeil g₂ := by
    have hfst_val : (hyperFieldAffineAlgHom a γ b hrel z).fst = ratAffineEquiv k a γ z.fst := rfl
    have hsnd_val : (hyperFieldAffineAlgHom a γ b hrel z).snd = ratC b.1 * ratAffineEquiv k a γ z.snd := rfl
    have hgen_val : (gen₂ : HyperCurveField g₂) = ⟨0, ((ratX k) ^ halfDegCeil g₂)⁻¹⟩ := rfl
    have hc_val : algebraMap k (HyperCurveField g₂) b.1 = ⟨ratC b.1, 0⟩ := QuadExt.ext rfl rfl
    rw [hpow_inv, hgen_val, hc_val]
    apply QuadExt.ext
    · rw [hfst_val]; simp only [quadExt_add_fst, quadExt_mul_fst, quadExt_mul_snd]; ring
    · rw [hsnd_val]; simp only [quadExt_add_snd, quadExt_mul_snd, quadExt_mul_fst]
      rw [map_mul, map_pow, ratAffineEquiv_ratX, hm_eq, hfactor, mul_pow, inv_pow]
      calc ratC b.1 * ratAffineEquiv k a γ z.snd
          = ratC b.1 * ratAffineEquiv k a γ z.snd *
              ((ratX k) ^ halfDegCeil g₂ * ((ratX k) ^ halfDegCeil g₂)⁻¹) *
              ((ratC a.1 + ratC γ * (ratX k)⁻¹) ^ halfDegCeil g₂ *
                ((ratC a.1 + ratC γ * (ratX k)⁻¹) ^ halfDegCeil g₂)⁻¹) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hx0), mul_one,
              mul_inv_cancel₀ (pow_ne_zero _ hf₂_fst_ne), mul_one]
        _ = _ := by ring
  rw [hdecomp]
  exact add_mem (hP1Inf_B₂ z.fst hz.1) (mul_mem (mul_mem (mul_mem (B₂.algebraMap_mem b.1)
    (hP1Inf_B₂ _ hz.2)) ((le_sup_left : hyperInfSubalgebra g₂ ≤ B₂) gen₂.2)) (pow_mem hf₂_inv_mem _))

/-- `TwoChartInfData` for the hyperelliptic morphism `C_{g₂} ⟶ C_{g₁}` induced by `x ↦ a x + γ, y ↦ b y`. -/
def hyperAffData {g₁ g₂ : k[X]}
    (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree)
    (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
    let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
    TwoChartInfData
      (smoothHyperellipticGlueData g₁ hg₁_mon hg₁_sep hg₁_deg)
      (smoothHyperellipticGlueData g₂ hg₂_mon hg₂_sep hg₂_deg)
      ⟨false⟩ ⟨true⟩ ⟨false⟩ ⟨true⟩ :=
  let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
  let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
  { f₂ := hyperAffF2 g₂ a γ
    hf₂_ne := hyperAffF2_ne_zero g₂ a γ
    hcov := fun P => by
      let DC₂ := smoothHyperellipticGlueData g₂ hg₂_mon hg₂_sep hg₂_deg
      let Q : Ideal (hyperInfSubalgebra g₂) := P.asIdeal
      let u : hyperInfSubalgebra g₂ := DC₂.loc ⟨true⟩ ⟨false⟩
      by_cases h1 : u ∈ Q
      · right; intro h2
        have hloc : (u : HyperCurveField g₂) = ⟨(ratX k)⁻¹, 0⟩ := rfl
        have hc1 : algebraMap k (HyperCurveField g₂) (a⁻¹ : kˣ).1 = ⟨ratC (a⁻¹ : kˣ).1, 0⟩ :=
          QuadExt.ext rfl rfl
        have hc2 : algebraMap k (HyperCurveField g₂) ((a⁻¹ : kˣ).1 * γ) =
            ⟨ratC ((a⁻¹ : kˣ).1 * γ), 0⟩ := QuadExt.ext rfl rfl
        have heq : (1 : hyperInfSubalgebra g₂) =
            algebraMap k (hyperInfSubalgebra g₂) (a⁻¹ : kˣ).1 * hyperAffF2 g₂ a γ -
              algebraMap k (hyperInfSubalgebra g₂) ((a⁻¹ : kˣ).1 * γ) * u := by
          apply Subtype.ext
          rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_one,
            Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, hloc, hc1, hc2]
          apply QuadExt.ext
          · simp only [quadExt_one_fst, quadExt_sub_fst, quadExt_mul_fst, hyperAffF2]
            rw [mul_zero, add_zero, add_zero, mul_add, ← map_mul, a.inv_mul, map_one, map_mul]
            ring
          · simp only [quadExt_one_snd, quadExt_sub_snd, quadExt_mul_snd, hyperAffF2]; ring
        exact P.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr (heq ▸ sub_mem
          (Ideal.mul_mem_left Q _ h2) (Ideal.mul_mem_left Q _ h1)))
      · exact Or.inl h1
    Φ := hyperFieldAffineAlgHom a γ b hrel
    h0 := fun _ hx => hyperFieldAffine_mem_A1 a γ b hrel hx
    h1 := fun _ hx => hyperFieldAffine_mem_InfB2 hg₂_mon hg₂_sep hg₂_deg a γ b hrel hx }

def hyperAffChart {g₁ g₂ : k[X]}
    (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree) (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂)
    (j : ULift.{u} Bool) :
    let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
    let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
    Spec (.of ((smoothHyperellipticGlueData g₂ hg₂_mon hg₂_sep hg₂_deg).A j)) ⟶
      (smoothHyperellipticGlueData g₁ hg₁_mon hg₁_sep hg₁_deg).glued :=
  let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
  let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
  match j with
  | ⟨false⟩ => (hyperAffData hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel).chart0
  | ⟨true⟩ => (hyperAffData hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel).infMap

/-- Induced morphism `C_{g₂} ⟶ C_{g₁}` covering `p1GlueAffineHom k a γ` when `g₁(a X + γ) = b² g₂(X)`. -/
def smoothHyperellipticGlueHomOfAffine {g₁ g₂ : k[X]}
    (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree) (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
    let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
    (smoothHyperellipticGlueData g₂ hg₂_mon hg₂_sep hg₂_deg).glued ⟶
      (smoothHyperellipticGlueData g₁ hg₁_mon hg₁_sep hg₁_deg).glued :=
  let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
  let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
  (hyperAffData hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel).glueHom uliftBool_eq
    (hyperAffChart hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel) rfl rfl

lemma ι_false_smoothHyperellipticGlueHomOfAffine {g₁ g₂ : k[X]}
    (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree) (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
    let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
    let DC₁ := smoothHyperellipticGlueData g₁ hg₁_mon hg₁_sep hg₁_deg
    let DC₂ := smoothHyperellipticGlueData g₂ hg₂_mon hg₂_sep hg₂_deg
    let φ0 : DC₁.A ⟨false⟩ →+* DC₂.A ⟨false⟩ :=
      { toFun := fun z => ⟨hyperFieldAffineEquiv a γ b hrel z.1, ratAffineEquiv_mem_p1A1Ring a γ z.2.1,
          mul_mem ((p1A1Ring k).algebraMap_mem b.1) (ratAffineEquiv_mem_p1A1Ring a γ z.2.2)⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    DC₂.ι ⟨false⟩ ≫ smoothHyperellipticGlueHomOfAffine hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel =
      Spec.map (CommRingCat.ofHom φ0) ≫ DC₁.ι ⟨false⟩ := by
  let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
  let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
  exact ((hyperAffData hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel).ι_glueHom_j₀
    uliftBool_eq (hyperAffChart hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel) rfl rfl).trans
    (congrArg (· ≫ (smoothHyperellipticGlueData g₁ hg₁_mon hg₁_sep hg₁_deg).ι ⟨false⟩)
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))))

lemma smoothHyperellipticGlueHomOfAffine_over {g₁ g₂ : k[X]}
    (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree) (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
    let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
    smoothHyperellipticGlueHomOfAffine hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel ≫
        (smoothHyperellipticGlueData g₁ hg₁_mon hg₁_sep hg₁_deg).str =
      (smoothHyperellipticGlueData g₂ hg₂_mon hg₂_sep hg₂_deg).str :=
  let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
  let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
  (hyperAffData hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel).glueHom_over uliftBool_eq
    (hyperAffChart hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel) rfl rfl

lemma hrel_inv_of_affine {g₁ g₂ : k[X]} (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    g₂.comp (Polynomial.C (a⁻¹ : kˣ).1 * Polynomial.X + Polynomial.C (-(a⁻¹ : kˣ).1 * γ)) =
      Polynomial.C ((b⁻¹ : kˣ).1 ^ 2) * g₁ := by
  have h1 := congrArg (fun p : k[X] =>
    p.comp (Polynomial.C (a⁻¹ : kˣ).1 * Polynomial.X + Polynomial.C (-(a⁻¹ : kˣ).1 * γ))) hrel
  rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp] at h1
  have hlin : (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ).comp
      (Polynomial.C (a⁻¹ : kˣ).1 * Polynomial.X + Polynomial.C (-(a⁻¹ : kˣ).1 * γ)) = Polynomial.X := by
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    calc _ = Polynomial.C (a.1 * (a⁻¹ : kˣ).1) * Polynomial.X +
          Polynomial.C (-(a.1 * (a⁻¹ : kˣ).1) * γ + γ) := by simp only [map_mul, map_neg, map_add]; ring
      _ = Polynomial.X := by rw [a.mul_inv]; simp
  rw [hlin, Polynomial.comp_X] at h1
  have h2 := congrArg (Polynomial.C ((b⁻¹ : kˣ).1 ^ 2) * ·) h1
  rw [← mul_assoc, ← Polynomial.C_mul, ← mul_pow, b.inv_mul, one_pow, map_one, one_mul] at h2; exact h2.symm

/-- Smooth hyperelliptic curve isomorphism `C_{g₂} ≅ C_{g₁}` covering `p1AffineIso k a γ`
when `g₁(a X + γ) = b² g₂(X)`. -/
def smoothHyperellipticCurveIsoOfAffine (h2 : (2 : k) ≠ 0) {g₁ g₂ : k[X]}
    (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree) (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    (smoothHyperellipticCurve h2 g₂ hg₂_mon hg₂_sep hg₂_deg).toScheme ≅
      (smoothHyperellipticCurve h2 g₁ hg₁_mon hg₁_sep hg₁_deg).toScheme :=
  let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
  let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
  let D₁ := smoothHyperellipticGlueData g₁ hg₁_mon hg₁_sep hg₁_deg
  let D₂ := smoothHyperellipticGlueData g₂ hg₂_mon hg₂_sep hg₂_deg
  let γ' : k := -(a⁻¹ : kˣ).1 * γ
  have hrel' := hrel_inv_of_affine a γ b hrel
  { hom := smoothHyperellipticGlueHomOfAffine hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel
    inv := smoothHyperellipticGlueHomOfAffine hg₂_mon hg₂_sep hg₂_deg hg₁_mon hg₁_sep hg₁_deg a⁻¹ γ' b⁻¹ hrel'
    hom_inv_id := by
      have _ : IsIntegral D₂.glued := smoothCurve_isIntegral (smoothHyperellipticCurve h2 g₂ hg₂_mon hg₂_sep hg₂_deg)
      change _ = 𝟙 D₂.glued
      exact subringGlue_comp_eq_id D₁ D₂ ⟨false⟩ ⟨false⟩
        (smoothHyperellipticGlueHomOfAffine_over hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel)
        (smoothHyperellipticGlueHomOfAffine_over hg₂_mon hg₂_sep hg₂_deg hg₁_mon hg₁_sep hg₁_deg a⁻¹ γ' b⁻¹ hrel')
        (ι_false_smoothHyperellipticGlueHomOfAffine hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel)
        (ι_false_smoothHyperellipticGlueHomOfAffine hg₂_mon hg₂_sep hg₂_deg hg₁_mon hg₁_sep hg₁_deg a⁻¹ γ' b⁻¹ hrel')
        fun z => Subtype.ext (by
          apply QuadExt.ext
          · change ratAffineEquiv k a γ (ratAffineEquiv k a⁻¹ γ' z.1.fst) = z.1.fst
            rw [← ratAffineEquiv_symm]; exact (ratAffineEquiv k a γ).apply_symm_apply z.1.fst
          · change ratC b.1 * ratAffineEquiv k a γ (ratC (b⁻¹ : kˣ).1 * ratAffineEquiv k a⁻¹ γ' z.1.snd) = z.1.snd
            rw [map_mul, ratAffineEquiv_ratC, ← ratAffineEquiv_symm, (ratAffineEquiv k a γ).apply_symm_apply,
              ← mul_assoc, ← map_mul, b.mul_inv, map_one, one_mul])
    inv_hom_id := by
      have _ : IsIntegral D₁.glued := smoothCurve_isIntegral (smoothHyperellipticCurve h2 g₁ hg₁_mon hg₁_sep hg₁_deg)
      change _ = 𝟙 D₁.glued
      exact subringGlue_comp_eq_id D₂ D₁ ⟨false⟩ ⟨false⟩
        (smoothHyperellipticGlueHomOfAffine_over hg₂_mon hg₂_sep hg₂_deg hg₁_mon hg₁_sep hg₁_deg a⁻¹ γ' b⁻¹ hrel')
        (smoothHyperellipticGlueHomOfAffine_over hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel)
        (ι_false_smoothHyperellipticGlueHomOfAffine hg₂_mon hg₂_sep hg₂_deg hg₁_mon hg₁_sep hg₁_deg a⁻¹ γ' b⁻¹ hrel')
        (ι_false_smoothHyperellipticGlueHomOfAffine hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel)
        fun z => Subtype.ext (by
          apply QuadExt.ext
          · change ratAffineEquiv k a⁻¹ γ' (ratAffineEquiv k a γ z.1.fst) = z.1.fst
            rw [← ratAffineEquiv_symm]; exact (ratAffineEquiv k a γ).symm_apply_apply z.1.fst
          · change ratC (b⁻¹ : kˣ).1 * ratAffineEquiv k a⁻¹ γ' (ratC b.1 * ratAffineEquiv k a γ z.1.snd) = z.1.snd
            rw [map_mul, ratAffineEquiv_ratC, ← ratAffineEquiv_symm, (ratAffineEquiv k a γ).symm_apply_apply,
              ← mul_assoc, ← map_mul, b.inv_mul, map_one, one_mul]) }

lemma smoothHyperellipticCurveIsoOfAffine_over (h2 : (2 : k) ≠ 0) {g₁ g₂ : k[X]}
    (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree) (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    (smoothHyperellipticCurveIsoOfAffine h2 hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel).hom ≫
        (smoothHyperellipticCurve h2 g₁ hg₁_mon hg₁_sep hg₁_deg).str =
      (smoothHyperellipticCurve h2 g₂ hg₂_mon hg₂_sep hg₂_deg).str :=
  smoothHyperellipticGlueHomOfAffine_over hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel

set_option backward.isDefEq.respectTransparency false in
lemma smoothHyperellipticCurveIsoOfAffine_cover (h2 : (2 : k) ≠ 0) {g₁ g₂ : k[X]}
    (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree) (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₂) :
    (smoothHyperellipticCurveIsoOfAffine h2 hg₁_mon hg₁_sep hg₁_deg hg₂_mon hg₂_sep hg₂_deg a γ b hrel).hom ≫
        (smoothHyperellipticCover h2 g₁ hg₁_mon hg₁_sep hg₁_deg).toHom =
      (smoothHyperellipticCover h2 g₂ hg₂_mon hg₂_sep hg₂_deg).toHom ≫ (p1AffineIso k a γ).hom := by
  let _ : Field (HyperCurveField g₁) := quadExtRatFuncField one_ne_zero hg₁_mon hg₁_sep hg₁_deg
  let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
  let D₂ := smoothHyperellipticGlueData g₂ hg₂_mon hg₂_sep hg₂_deg
  have _ : IsReduced D₂.glued := subringGlue_isReduced D₂
  have _ : IsIntegral D₂.glued := smoothCurve_isIntegral (smoothHyperellipticCurve h2 g₂ hg₂_mon hg₂_sep hg₂_deg)
  have _ : IsDominant (D₂.ι ⟨false⟩) := subringGlue_ι_isDominant D₂ ⟨false⟩
  refine ext_of_isDominant_of_isSeparated (projectiveLine k).str
    (by rw [Category.assoc, (smoothHyperellipticCover h2 g₁ hg₁_mon hg₁_sep hg₁_deg).over,
          smoothHyperellipticCurveIsoOfAffine_over, Category.assoc, p1AffineIso_over,
          (smoothHyperellipticCover h2 g₂ hg₂_mon hg₂_sep hg₂_deg).over])
    (D₂.ι ⟨false⟩) ?_
  dsimp only [smoothHyperellipticCurveIsoOfAffine, smoothHyperellipticCover, p1AffineIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (D₂.ι ⟨false⟩), ι_false_smoothHyperellipticGlueHomOfAffine, Category.assoc,
    ← Category.assoc ((smoothHyperellipticGlueData g₁ hg₁_mon hg₁_sep hg₁_deg).ι ⟨false⟩),
    ι_smoothHyperellipticGlueCover, Category.assoc, ← Category.assoc (D₂.ι ⟨false⟩),
    ι_smoothHyperellipticGlueCover, Category.assoc, ← Category.assoc ((p1GlueData k).ι ⟨false⟩),
    ι_false_p1GlueAffineHom, Category.assoc]
  simp only [← Spec.map_comp_assoc]
  refine congrArg (· ≫ (p1GlueData k).ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom)
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext ?_)))
  exact QuadExt.ext rfl (by change ratC b.1 * ratAffineEquiv k a γ 0 = 0; rw [map_zero, mul_zero])

end SmoothHyperellipticIso

end SimplyBranched.Conductors.DDMM
