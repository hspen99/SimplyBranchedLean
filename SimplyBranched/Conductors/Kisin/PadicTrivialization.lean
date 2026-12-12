/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.Kisin.PadicTopologyHelpers
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# `p`-Adic Local Trivialization of Finite Étale Schemes with Addition and Galois Action

For a finite étale morphism `e : Y ⟶ U` over an affine `K`-scheme `U` (where `K / ℚ_[p]` is a
finite extension) equipped with an addition morphism `addY : Y ×_U Y ⟶ Y` over `U`, and a base
point `t₀ ∈ U(K)`:

1. Choose a finite Galois splitting field `L / K` inside `K̄` over which every geometric point
   `y_j ∈ Y_{t₀}(K̄)` is defined.
2. Base-change `e : Y ⟶ U` to `e_L : Y_L ⟶ U_L` over `Spec L`, and apply
   `SimplyBranched.Padic.exists_section_in_padic_nhds_of_etale` to each `y_j ∈ Y_L(L)` to obtain
   continuous local sections `σ_j : W → Y_L(L)` on a `p`-adic open neighborhood `W ⊆ U(K)` of `t₀`.
3. Using Hausdorffness (`T2Space`) of `Y_L(L)`, openness of the diagonal
   `Δ : Y_L ⟶ Y_L ×_{U_L} Y_L` (`FormallyUnramified.isOpenImmersion_diagonal`), and local
   constancy of `e.finrank`, shrink `W` to a `p`-adic open neighborhood `W' ∋ t₀` in `U(K)` on
   which `y_j ↦ σ_j(t)` induces a `Gal(K̄/K)`-equivariant `addY`-preserving bijection
   `Y_{t₀}(K̄) ≃ Y_t(K̄)` for every `t ∈ W'`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.Padic SimplyBranched.WildConductor
open scoped TensorProduct

universe u

section PadicTrivialization

/-- Diamond-free wrapper around a finite Galois intermediate field `L` of `AlgebraicClosure K`,
carrying the unique spectral norm extending `K`. -/
private def SplitField {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (AlgebraicClosure K)) : Type u :=
  L

namespace SplitField

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : IntermediateField K (AlgebraicClosure K))

private instance instNontriviallyNormedField : NontriviallyNormedField (SplitField L) :=
  spectralNorm.nontriviallyNormedField K L

private instance instNormedAlgebra : NormedAlgebra K (SplitField L) :=
  spectralNorm.normedAlgebra K L

private instance instFiniteDimensional [FiniteDimensional K L] :
    FiniteDimensional K (SplitField L) :=
  inferInstanceAs (FiniteDimensional K L)

private instance instCompleteSpace [FiniteDimensional K L] : CompleteSpace (SplitField L) :=
  FiniteDimensional.complete K (SplitField L)

private instance instNormal [Normal K L] : Normal K (SplitField L) :=
  inferInstanceAs (Normal K L)

private instance instIsGalois [IsGalois K L] : IsGalois K (SplitField L) :=
  inferInstanceAs (IsGalois K L)

private instance instAlgebraAlgCl : Algebra (SplitField L) (AlgebraicClosure K) :=
  inferInstanceAs (Algebra L (AlgebraicClosure K))

private instance instIsScalarTower : IsScalarTower K (SplitField L) (AlgebraicClosure K) :=
  inferInstanceAs (IsScalarTower K L (AlgebraicClosure K))

end SplitField

/-- Two morphisms into an affine scheme agree if they induce the same map on global sections. -/
private lemma hom_ext_of_appTop {X Y : Scheme.{u}} [IsAffine Y] {f g : X ⟶ Y}
    (h : f.appTop = g.appTop) : f = g := by
  apply (cancel_mono Y.isoSpec.hom).mp
  rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality f, Scheme.toSpecΓ_naturality g, h]

/-- Two `L`-points of an affine scheme `Z` agree if they become equal after base change to a field
extension `E / L`. -/
private lemma hom_ext_of_comp_algebraMap {L E : Type u} [Field L] [Field E] [Algebra L E]
    {Z : Scheme.{u}} [IsAffine Z] {f g : Spec (.of L) ⟶ Z}
    (h : Spec.map (CommRingCat.ofHom (algebraMap L E)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap L E)) ≫ g) : f = g := by
  have hΓ := congrArg (fun m : Spec (.of E) ⟶ Z =>
    m.appTop ≫ (Scheme.ΓSpecIso (.of E)).hom) h
  have hstep : ∀ m : Spec (.of L) ⟶ Z,
      (Spec.map (CommRingCat.ofHom (algebraMap L E)) ≫ m).appTop ≫
          (Scheme.ΓSpecIso (.of E)).hom =
        (m.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom) ≫
          CommRingCat.ofHom (algebraMap L E) := fun m => by
    rw [Scheme.Hom.comp_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap L E)), Category.assoc]
  rw [hstep f, hstep g] at hΓ
  refine hom_ext_of_appTop ?_
  apply CommRingCat.hom_ext
  ext a
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L)).hom).1
  apply (algebraMap L E).injective
  exact congrArg (fun ψ : Γ(Z, ⊤) ⟶ CommRingCat.of E => ψ.hom a) hΓ

/-- Sections pulled back along `pullback.snd g pL` evaluate to constants on `L`-points over `Spec L`. -/
private lemma continuous_affine_pullback_snd_const {L : Type u} [NontriviallyNormedField L]
    {Z S : Scheme.{u}} (g : Z ⟶ S) (pL : Spec (.of L) ⟶ S) [IsAffine (pullback g pL)]
    {T : Type*} [TopologicalSpace T]
    (f : T → KPointOver (pullback.snd g pL)) (b : Γ(Spec (.of L), ⊤)) :
    Continuous (fun t => affineChartEval (pullback.snd g pL) (f t) ((pullback.snd g pL).appTop b)) := by
  have hEq : (fun t => affineChartEval (pullback.snd g pL) (f t) ((pullback.snd g pL).appTop b)) =
      fun _ => ((Scheme.ΓSpecIso (.of L)).hom.hom b) := by
    funext t
    have h1 : (pullback.snd g pL).appTop ≫ (f t).1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) =
        𝟙 Γ(Spec (.of L), ⊤) := by
      rw [appTop_eq_appLE (pullback.snd g pL) (le_preimage_top _ ⊤),
        Scheme.Hom.appLE_comp_appLE,
        appLE_congr_hom (f t).2 (le_preimage_top _ ⊤)
          (le_preimage_top (𝟙 (Spec (.of L))) ⊤),
        ← appTop_eq_appLE (𝟙 (Spec (.of L))) (le_preimage_top _ ⊤), Scheme.Hom.id_appTop]
    have h4 := congrArg (fun ψ : Γ(Spec (.of L), ⊤) ⟶ CommRingCat.of L => ψ.hom b)
      (congrArg (· ≫ (Scheme.ΓSpecIso (.of L)).hom) h1)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Category.assoc, Category.id_comp] at h4
    exact h4
  rw [hEq]
  exact continuous_const

/-- For a finite morphism `e : Y ⟶ U` over an affine `K`-scheme `U` (`char K = 0`) and `t₀ ∈ U(K)`,
there is a finite Galois intermediate field `L0 / K` inside `AlgebraicClosure K` over which every
geometric fibre point `y ∈ Y_{t₀}(K̄)` is defined. -/
private lemma exists_splittingField_of_finite {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {U Y : Scheme.{u}} {strU : U ⟶ Spec (.of K)} [IsAffine U]
    (e : Y ⟶ U) [IsFinite e] [Etale e] (t₀ : KPointOver strU) :
    ∃ (L0 : IntermediateField K (AlgebraicClosure K)),
      FiniteDimensional K L0 ∧ Normal K L0 ∧ IsGalois K L0 ∧
      ∀ y : GeomFibrePoint e t₀, ∃ f : Spec (.of (SplitField L0)) ⟶ Y,
        Spec.map (CommRingCat.ofHom (algebraMap (SplitField L0) (AlgebraicClosure K))) ≫ f = y.1 := by
  classical
  have _ : IsAffine Y := isAffine_of_isAffineHom e
  let yStr : Y ⟶ Spec (.of K) := e ≫ strU
  have hfin0 : Finite (GeomFibrePoint e t₀) := (finite_and_natCard_geomFibrePoint e t₀).1
  let _ : Fintype (GeomFibrePoint e t₀) := Fintype.ofFinite _
  let _ : Algebra K Γ(U, ⊤) := chartAlg strU ⊤
  let _ : Algebra K Γ(Y, ⊤) := chartAlg yStr ⊤
  let _ : Algebra Γ(U, ⊤) Γ(Y, ⊤) := e.appTop.hom.toAlgebra
  have hfin_UY : Module.Finite Γ(U, ⊤) Γ(Y, ⊤) := by
    rw [← RingHom.finite_algebraMap]
    have hsp : IsFinite (Spec.map e.appTop) := by
      have hcomm : e ≫ U.isoSpec.hom = Y.isoSpec.hom ≫ Spec.map e.appTop :=
        Scheme.toSpecΓ_naturality e
      have heq : Spec.map e.appTop = Y.isoSpec.inv ≫ e ≫ U.isoSpec.hom := by
        rw [hcomm, Iso.inv_hom_id_assoc]
      rw [heq]
      infer_instance
    exact (IsFinite.SpecMap_iff e.appTop).mp hsp
  obtain ⟨sGen, hsGen⟩ := hfin_UY.fg_top
  let φY : GeomFibrePoint e t₀ → (Γ(Y, ⊤) →ₐ[K] AlgebraicClosure K) := fun y =>
    { toRingHom := (y.1.appTop ≫ (Scheme.ΓSpecIso (.of (AlgebraicClosure K))).hom).hom
      commutes' := fun c => by
        have hcomp : y.1 ≫ yStr = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := by
          dsimp only [yStr]
          rw [← Category.assoc, y.2, Category.assoc, t₀.2, Category.comp_id]
        have hΓ : yStr.appTop ≫ y.1.appTop =
            (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))).appTop := by
          rw [← Scheme.Hom.comp_appTop, hcomp]
        have h4 : (Scheme.ΓSpecIso (.of K)).inv ≫ yStr.appTop ≫ y.1.appTop ≫
              (Scheme.ΓSpecIso (.of (AlgebraicClosure K))).hom =
            CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) := by
          rw [← Category.assoc yStr.appTop, hΓ, ← Category.assoc,
            show (Scheme.ΓSpecIso (.of K)).inv ≫
              (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))).appTop =
              CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) ≫
                (Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv from
              (Scheme.ΓSpecIso_inv_naturality _).symm,
            Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have h5 := congrArg (fun ψ : CommRingCat.of K ⟶ CommRingCat.of (AlgebraicClosure K) => ψ.hom c) h4
        change ((y.1.appTop ≫ (Scheme.ΓSpecIso (.of (AlgebraicClosure K))).hom).hom)
          (((Scheme.ΓSpecIso (.of K)).inv ≫ yStr.appLE ⊤ ⊤ (le_preimage_top yStr ⊤)).hom c) =
            algebraMap K (AlgebraicClosure K) c
        rw [← appTop_eq_appLE yStr (le_preimage_top yStr ⊤)]
        simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
          Category.assoc] using h5 }
  have hφY_e : ∀ (y : GeomFibrePoint e t₀) (r : Γ(U, ⊤)),
      φY y (e.appTop r) = algebraMap K (AlgebraicClosure K) (affineChartEval strU t₀ r) := by
    intro y r
    have h1 : e.appTop ≫ y.1.appTop =
        t₀.1.appTop ≫ (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))).appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, y.2]
    have h2 : e.appTop ≫ y.1.appTop ≫ (Scheme.ΓSpecIso (.of (AlgebraicClosure K))).hom =
        (t₀.1.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom) ≫
          CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) := by
      rw [← Category.assoc, h1, Category.assoc,
        Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))),
        Category.assoc]
    have h3 := congrArg (fun ψ : Γ(U, ⊤) ⟶ CommRingCat.of (AlgebraicClosure K) => ψ.hom r) h2
    have htop_eq : t₀.1.appTop = t₀.1.appLE ⊤ ⊤ (kPoint_top_le_preimage (U := ⊤) trivial) :=
      appTop_eq_appLE t₀.1 _
    rw [htop_eq] at h3
    exact h3
  let Sgen : Finset (AlgebraicClosure K) :=
    Finset.univ.biUnion fun y : GeomFibrePoint e t₀ => sGen.image (φY y)
  let E : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.adjoin K (Sgen : Set (AlgebraicClosure K))
  have _ : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let L0 : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K E (AlgebraicClosure K)
  have hfinL0 : FiniteDimensional K L0 := normalClosure.is_finiteDimensional K E (AlgebraicClosure K)
  have hnormL0 : Normal K L0 := normalClosure.normal K E (AlgebraicClosure K)
  have hgalL0 : IsGalois K L0 := ⟨⟩
  have hφY_mem : ∀ (y : GeomFibrePoint e t₀) (a : Γ(Y, ⊤)), φY y a ∈ L0 := by
    intro y a
    have ha : a ∈ Submodule.span Γ(U, ⊤) (sGen : Set Γ(Y, ⊤)) := hsGen.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun g hg => ?_) (by rw [map_zero]; exact L0.zero_mem)
      (fun u v _ _ hu hv => by rw [map_add]; exact L0.add_mem hu hv)
      (fun r u _ hu => ?_) ha
    · exact IntermediateField.le_normalClosure E
        (IntermediateField.subset_adjoin K (Sgen : Set (AlgebraicClosure K))
          (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩)))
    · change φY y (e.appTop r * u) ∈ L0
      rw [map_mul, hφY_e y r]
      exact L0.mul_mem (L0.algebraMap_mem _) hu
  refine ⟨L0, hfinL0, hnormL0, hgalL0, fun y => ?_⟩
  let φL : Γ(Y, ⊤) →+* SplitField L0 :=
    { toFun := fun a => (⟨φY y a, hφY_mem y a⟩ : L0)
      map_one' := Subtype.ext (map_one (φY y))
      map_mul' := fun a b => Subtype.ext (map_mul (φY y) a b)
      map_zero' := Subtype.ext (map_zero (φY y))
      map_add' := fun a b => Subtype.ext (map_add (φY y) a b) }
  refine ⟨Spec.map (CommRingCat.ofHom φL) ≫ Y.isoSpec.inv, ?_⟩
  apply hom_ext_of_appTop
  have hYinv : Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
    have hnat : Y.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).hom := by
      simp [Scheme.isoSpec_hom]
    have hcomp : Y.isoSpec.hom.appTop ≫ Y.isoSpec.inv.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
    rw [hnat] at hcomp
    calc Y.isoSpec.inv.appTop
        = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ ((Scheme.ΓSpecIso Γ(Y, ⊤)).hom ≫ Y.isoSpec.inv.appTop) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by rw [hcomp, Category.comp_id]
  have hcomp_mor :
      Spec.map (CommRingCat.ofHom (algebraMap (SplitField L0) (AlgebraicClosure K))) ≫
          Spec.map (CommRingCat.ofHom φL) ≫ Y.isoSpec.inv =
        Spec.map (y.1.appTop ≫ (Scheme.ΓSpecIso (.of (AlgebraicClosure K))).hom) ≫ Y.isoSpec.inv := by
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
  rw [hcomp_mor, Scheme.Hom.comp_appTop, hYinv, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Local `p`-adic trivialization of a finite étale group scheme**:
For a finite étale morphism `e : Y ⟶ U` over an affine `K`-scheme `U` (where `K / ℚ_[p]` is a
finite extension) equipped with an addition morphism `addY : Y ×_U Y ⟶ Y` over `U`, and any base
point `t₀ ∈ U(K)`, there is a `p`-adic open neighborhood `W ⊆ U(K)` of `t₀` on which `Y_t(K̄)` is
bijectively equivalent to `Y_{t₀}(K̄)` preserving both the `Gal(K̄/K)`-action and `addY`. -/
theorem exists_padic_nhds_geomFibre_equiv
    (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {U Y : Scheme.{u}} {strU : U ⟶ Spec (.of K)} [IsAffine U]
    (e : Y ⟶ U) [IsFinite e] [Etale e]
    (addY : pullback e e ⟶ Y) (haddY : addY ≫ e = pullback.fst e e ≫ e)
    (t₀ : KPointOver strU) :
    ∃ W : Set (KPointOver strU),
      @IsOpen _ (padicTopology strU) W ∧ t₀ ∈ W ∧
      ∀ t ∈ W, ∃ f : GeomFibrePoint e t₀ ≃ GeomFibrePoint e t,
        (∀ (σ : Field.absoluteGaloisGroup K) (y : GeomFibrePoint e t₀),
          f (geomFibreGalAct e σ y) = geomFibreGalAct e σ (f y)) ∧
        (∀ y₁ y₂ : GeomFibrePoint e t₀,
          f (geomFibreAdd e addY haddY y₁ y₂) =
            geomFibreAdd e addY haddY (f y₁) (f y₂)) := by
  classical
  let _ := padicTopology strU
  have _ : IsAffine Y := isAffine_of_isAffineHom e
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let yStr : Y ⟶ Spec (.of K) := e ≫ strU
  have hfin0 : Finite (GeomFibrePoint e t₀) := (finite_and_natCard_geomFibrePoint e t₀).1
  let _ : Fintype (GeomFibrePoint e t₀) := Fintype.ofFinite _
  -- Step 1: Construct a finite Galois splitting field `L / K` inside `AlgebraicClosure K` for `Y_{t₀}`.
  obtain ⟨L0, hfinL0, hnormL0, hgalL0, hyL_exists⟩ := exists_splittingField_of_finite e t₀
  have _ : FiniteDimensional K L0 := hfinL0
  have _ : Normal K L0 := hnormL0
  have _ : IsGalois K L0 := hgalL0
  let L := SplitField L0
  choose yL_mor hyL_comp using hyL_exists
  -- Step 2: Base-change `U`, `Y`, `e`, `addY` to `Spec L`.
  let pL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let pLKbar : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of L) :=
    Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K)))
  have hpLKbar : pLKbar ≫ pL = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := by
    dsimp only [pLKbar, pL]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let UL : Scheme.{u} := pullback strU pL
  let uLStr : UL ⟶ Spec (.of L) := pullback.snd strU pL
  let YL : Scheme.{u} := pullback yStr pL
  let yLStr : YL ⟶ Spec (.of L) := pullback.snd yStr pL
  let eL : YL ⟶ UL := pullback.map yStr pL strU pL e (𝟙 (Spec (.of L))) (𝟙 (Spec (.of K)))
    (by simp [yStr]) (by simp)
  have heL_str : eL ≫ uLStr = yLStr := by
    dsimp only [eL, uLStr, yLStr]
    rw [pullback.lift_snd, Category.comp_id]
  have hpb_eL : IsPullback eL (pullback.fst yStr pL) (pullback.fst strU pL) e := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback strU pL).flip
    have htot : IsPullback (eL ≫ uLStr) (pullback.fst yStr pL) pL (e ≫ strU) := by
      rw [heL_str]
      exact (IsPullback.of_hasPullback yStr pL).flip
    exact htot
  have _ : IsFinite eL :=
    MorphismProperty.of_isPullback hpb_eL.flip (inferInstance : IsFinite e)
  have _ : Etale eL :=
    MorphismProperty.of_isPullback hpb_eL.flip (inferInstance : Etale e)
  have _ : IsAffine UL := inferInstance
  have _ : IsAffine YL := inferInstance
  let _ := padicTopology uLStr
  let _ := padicTopology yLStr
  -- Base-change `addY` to `addYL : pullback eL eL ⟶ YL` over `UL`.
  let projP : pullback eL eL ⟶ pullback e e :=
    pullback.map eL eL e e (pullback.fst yStr pL) (pullback.fst yStr pL) (pullback.fst strU pL)
      (by simp [eL]) (by simp [eL])
  let addYL : pullback eL eL ⟶ YL :=
    pullback.lift (projP ≫ addY) (pullback.fst eL eL ≫ yLStr) (by
      have haddY_str : addY ≫ yStr = pullback.fst e e ≫ yStr := by
        dsimp only [yStr]
        rw [← Category.assoc, haddY, Category.assoc]
      rw [Category.assoc, haddY_str, ← Category.assoc,
        show projP ≫ pullback.fst e e = pullback.fst eL eL ≫ pullback.fst yStr pL from
          pullback.lift_fst _ _ _,
        Category.assoc, Category.assoc]
      congr 1
      exact pullback.condition)
  have haddYL_eL : addYL ≫ eL = pullback.fst eL eL ≫ eL := by
    apply pullback.hom_ext
    · rw [Category.assoc, show eL ≫ pullback.fst strU pL = pullback.fst yStr pL ≫ e from
        pullback.lift_fst _ _ _, ← Category.assoc, pullback.lift_fst, Category.assoc, haddY,
        ← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
        show eL ≫ pullback.fst strU pL = pullback.fst yStr pL ≫ e from pullback.lift_fst _ _ _]
    · rw [Category.assoc, show eL ≫ pullback.snd strU pL = yLStr from heL_str,
        pullback.lift_snd, Category.assoc, heL_str]
  have haddYL_str : addYL ≫ yLStr = pullback.fst eL eL ≫ yLStr := pullback.lift_snd _ _ _
  -- Inclusion `ιU : U(K) → U_L(L)` is continuous.
  let ιU : KPointOver strU → KPointOver uLStr := fun t =>
    ⟨pullback.lift (pL ≫ t.1) (𝟙 _) (by rw [Category.assoc, t.2, Category.comp_id, Category.id_comp]),
      pullback.lift_snd _ _ _⟩
  have hιU_cont : @Continuous (KPointOver strU) (KPointOver uLStr)
      (padicTopology strU) (padicTopology uLStr) ιU := by
    refine continuous_to_affine_pullback strU pL uLStr ιU (fun a => ?_)
      (continuous_affine_pullback_snd_const strU pL ιU)
    have hEq : (fun t => affineChartEval uLStr (ιU t) ((pullback.fst strU pL).appTop a)) =
        (fun t => algebraMap K L (affineChartEval strU t a)) := by
      funext t
      have h1 : (pullback.fst strU pL).appTop ≫ (ιU t).1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) =
          t.1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) ≫ pL.appTop := by
        rw [appTop_eq_appLE (pullback.fst strU pL) (le_preimage_top _ ⊤),
          appTop_eq_appLE pL (le_preimage_top _ ⊤),
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
        exact appLE_congr_hom (pullback.lift_fst _ _ _) _ _
      have h4 : ((pullback.fst strU pL).appTop ≫ (ιU t).1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial)) ≫
            (Scheme.ΓSpecIso (.of L)).hom =
          (t.1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) ≫ (Scheme.ΓSpecIso (.of K)).hom) ≫
            CommRingCat.ofHom (algebraMap K L) := by
        rw [h1, Category.assoc, Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K L)),
          Category.assoc]
      exact congrArg (fun ψ : Γ(U, ⊤) ⟶ CommRingCat.of L => ψ.hom a) h4
    rw [hEq]
    have hKL_cont : Continuous (algebraMap K L) := by
      let fLin : K →ₗ[K] L := Algebra.linearMap K L
      exact fLin.continuous_of_finiteDimensional
    exact hKL_cont.comp ((continuous_to_affine_kPointOver_iff strU id).mp continuous_id a)
  -- Pushforward of `L`-points of `Y_L` lying over `ιU t` to `GeomFibrePoint e t`.
  let toGeom : ∀ (t : KPointOver strU) (z : KPointOver yLStr),
      KPointOver.map eL heL_str z = ιU t → GeomFibrePoint e t := fun t z hz =>
    ⟨pLKbar ≫ z.1 ≫ pullback.fst yStr pL, by
      have hz1 : z.1 ≫ eL = (ιU t).1 := congrArg Subtype.val hz
      rw [Category.assoc, Category.assoc,
        show pullback.fst yStr pL ≫ e = eL ≫ pullback.fst strU pL from (pullback.lift_fst _ _ _).symm,
        ← Category.assoc z.1, hz1, pullback.lift_fst, ← Category.assoc, hpLKbar]⟩
  have htoGeom_inj : ∀ (t : KPointOver strU) (z₁ z₂ : KPointOver yLStr)
      (hz₁ : KPointOver.map eL heL_str z₁ = ιU t) (hz₂ : KPointOver.map eL heL_str z₂ = ιU t),
      toGeom t z₁ hz₁ = toGeom t z₂ hz₂ → z₁ = z₂ := fun t z₁ z₂ hz₁ hz₂ hEq =>
    Subtype.ext (pullback.hom_ext (hom_ext_of_comp_algebraMap (congrArg Subtype.val hEq))
      (z₁.2.trans z₂.2.symm))
  -- Lift each `y ∈ Y_{t₀}(K̄)` to an `L`-point `yL y : KPointOver yLStr` over `ιU t₀`.
  have hyL_e : ∀ y : GeomFibrePoint e t₀, yL_mor y ≫ e = pL ≫ t₀.1 := fun y =>
    hom_ext_of_comp_algebraMap <| by
      rw [← Category.assoc, hyL_comp y, y.2, ← Category.assoc, hpLKbar]
  let yL : GeomFibrePoint e t₀ → KPointOver yLStr := fun y =>
    ⟨pullback.lift (yL_mor y) (𝟙 _) (by
      dsimp only [yStr]
      rw [← Category.assoc, hyL_e y, Category.assoc, t₀.2, Category.comp_id, Category.id_comp]),
      pullback.lift_snd _ _ _⟩
  have hyL_over : ∀ y : GeomFibrePoint e t₀, KPointOver.map eL heL_str (yL y) = ιU t₀ := fun y => by
    apply Subtype.ext
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ eL ≫ pullback.fst strU pL = _
      rw [show eL ≫ pullback.fst strU pL = pullback.fst yStr pL ≫ e from pullback.lift_fst _ _ _,
        ← Category.assoc, pullback.lift_fst, hyL_e y, pullback.lift_fst]
    · change pullback.lift _ _ _ ≫ eL ≫ pullback.snd strU pL = _
      rw [show eL ≫ pullback.snd strU pL = yLStr from heL_str, pullback.lift_snd, pullback.lift_snd]
  have hyL_toGeom : ∀ y : GeomFibrePoint e t₀, toGeom t₀ (yL y) (hyL_over y) = y := fun y => by
    apply Subtype.ext
    change pLKbar ≫ (yL y).1 ≫ pullback.fst yStr pL = y.1
    rw [pullback.lift_fst, hyL_comp y]
  -- Step 3: Continuous `Gal(L/K)`-action on `Y_L(L)`.
  let galActYL : (L ≃ₐ[K] L) → KPointOver yLStr → KPointOver yLStr := fun τ z =>
    ⟨pullback.lift (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ z.1 ≫ pullback.fst yStr pL) (𝟙 _) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc z.1, z.2,
        Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext c
      exact τ.commutes c),
      pullback.lift_snd _ _ _⟩
  have hgalActYL_cont : ∀ τ : L ≃ₐ[K] L,
      @Continuous (KPointOver yLStr) (KPointOver yLStr) (padicTopology yLStr) (padicTopology yLStr)
        (galActYL τ) := by
    intro τ
    refine continuous_to_affine_pullback yStr pL yLStr (galActYL τ) (fun a => ?_)
      (continuous_affine_pullback_snd_const yStr pL (galActYL τ))
    have hEq : (fun z : KPointOver yLStr =>
          affineChartEval yLStr (galActYL τ z) ((pullback.fst yStr pL).appTop a)) =
        (fun z => τ (affineChartEval yLStr z ((pullback.fst yStr pL).appTop a))) := by
      funext z
      have h1 : (pullback.fst yStr pL).appTop ≫
            (galActYL τ z).1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) =
          ((pullback.fst yStr pL).appTop ≫ z.1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial)) ≫
            (Spec.map (CommRingCat.ofHom τ.toRingHom)).appTop := by
        rw [appTop_eq_appLE (pullback.fst yStr pL) (le_preimage_top _ ⊤),
          appTop_eq_appLE (Spec.map (CommRingCat.ofHom τ.toRingHom)) (le_preimage_top _ ⊤),
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
          Scheme.Hom.appLE_comp_appLE]
        exact appLE_congr_hom ((pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm) _ _
      exact congrArg (fun ψ : Γ(Y, ⊤) ⟶ CommRingCat.of L => ψ.hom a)
        (by
          rw [← Category.assoc, h1, Category.assoc,
            Scheme.ΓSpecIso_naturality (CommRingCat.ofHom τ.toRingHom), ← Category.assoc] :
          ((pullback.fst yStr pL).appTop ≫
            (galActYL τ z).1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial)) ≫
            (Scheme.ΓSpecIso (.of L)).hom =
          ((pullback.fst yStr pL).appTop ≫ z.1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) ≫
            (Scheme.ΓSpecIso (.of L)).hom) ≫ CommRingCat.ofHom τ.toRingHom)
    rw [hEq]
    have hτ_cont : Continuous (τ : L → L) :=
      τ.toLinearMap.continuous_of_finiteDimensional
    exact hτ_cont.comp ((continuous_to_affine_kPointOver_iff yLStr id).mp continuous_id _)
  have hgalActYL_over : ∀ (τ : L ≃ₐ[K] L) (t : KPointOver strU) (z : KPointOver yLStr),
      KPointOver.map eL heL_str z = ιU t →
      KPointOver.map eL heL_str (galActYL τ z) = ιU t := by
    intro τ t z hz
    have hz1 : z.1 ≫ eL = (ιU t).1 := congrArg Subtype.val hz
    apply Subtype.ext
    apply pullback.hom_ext
    · change (galActYL τ z).1 ≫ eL ≫ pullback.fst strU pL = _
      rw [show eL ≫ pullback.fst strU pL = pullback.fst yStr pL ≫ e from pullback.lift_fst _ _ _,
        ← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
        show pullback.fst yStr pL ≫ e = eL ≫ pullback.fst strU pL from (pullback.lift_fst _ _ _).symm,
        ← Category.assoc z.1, hz1, pullback.lift_fst, ← Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext c
      exact τ.commutes c
    · change (galActYL τ z).1 ≫ eL ≫ pullback.snd strU pL = _
      rw [show eL ≫ pullback.snd strU pL = yLStr from heL_str, pullback.lift_snd, pullback.lift_snd]
  have hgalActYL_toGeom : ∀ (σ : Field.absoluteGaloisGroup K) (t : KPointOver strU)
      (z : KPointOver yLStr) (hz : KPointOver.map eL heL_str z = ιU t),
      let τ : L ≃ₐ[K] L := AlgEquiv.restrictNormalHom L (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      toGeom t (galActYL τ z) (hgalActYL_over τ t z hz) =
        geomFibreGalAct e σ (toGeom t z hz) := by
    intro σ t z hz τ
    apply Subtype.ext
    change pLKbar ≫ (galActYL τ z).1 ≫ pullback.fst yStr pL =
      Spec.map (CommRingCat.ofHom (absGalHom σ)) ≫ pLKbar ≫ z.1 ≫ pullback.fst yStr pL
    rw [pullback.lift_fst, ← Category.assoc pLKbar, ← Category.assoc (Spec.map _)]
    congr 1
    dsimp only [pLKbar]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext a
    exact AlgEquiv.restrictNormal_commutes (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) L a
  -- Step 4: Apply `exists_section_in_padic_nhds_of_etale` to each `yL j` (`j ∈ Y_{t₀}(K̄)`).
  have hsec_exists : ∀ j : GeomFibrePoint e t₀,
      ∃ (W_j : Set (KPointOver uLStr)), @IsOpen _ (padicTopology uLStr) W_j ∧ ιU t₀ ∈ W_j ∧
        ∃ σ_j : W_j → KPointOver yLStr,
          Continuous σ_j ∧ (∀ h0 : ιU t₀ ∈ W_j, σ_j ⟨ιU t₀, h0⟩ = yL j) ∧
          ∀ w : W_j, KPointOver.map eL heL_str (σ_j w) = w.1 := by
    intro j
    have h0 := exists_section_in_padic_nhds_of_etale eL heL_str (yL j)
    rwa [hyL_over j] at h0
  choose W_j hW_j_open ht₀_Wj σ_j hσ_j_cont hσ_j_base hσ_j_sec using hsec_exists
  -- Common `p`-adic open `W₀ ⊆ U(K)` on which all `σ_j (ιU t)` are defined and `|Y_t(K̄)| = |Y_{t₀}(K̄)|`.
  let Udeg : U.Opens :=
    ⟨{ x : U | e.finrank x = e.finrank (t₀.1 (specFieldPoint K)) },
      (e.isLocallyConstant_finrank).isOpen_fiber _⟩
  let W_deg : Set (KPointOver strU) := { t : KPointOver strU | t.1 (specFieldPoint K) ∈ Udeg }
  have hW_deg_open : IsOpen W_deg := isOpen_padic_of_opens strU Udeg
  have ht₀_deg : t₀ ∈ W_deg := rfl
  let W₀ : Set (KPointOver strU) :=
    W_deg ∩ ⋂ j : GeomFibrePoint e t₀, ιU ⁻¹' W_j j
  have hW₀_open : IsOpen W₀ :=
    hW_deg_open.inter (isOpen_iInter_of_finite fun j => (hW_j_open j).preimage hιU_cont)
  have ht₀_W₀ : t₀ ∈ W₀ := ⟨ht₀_deg, Set.mem_iInter.mpr fun j => ht₀_Wj j⟩
  -- Continuous sections `s j : W₀ → KPointOver yLStr`.
  let s : GeomFibrePoint e t₀ → W₀ → KPointOver yLStr := fun j t =>
    σ_j j ⟨ιU t.1, Set.mem_iInter.mp t.2.2 j⟩
  have hs_cont : ∀ j, Continuous (s j) := fun j =>
    (hσ_j_cont j).comp ((hιU_cont.comp continuous_subtype_val).subtype_mk _)
  have hs_base : ∀ j, s j ⟨t₀, ht₀_W₀⟩ = yL j := fun j => hσ_j_base j _
  have hs_over : ∀ (j : GeomFibrePoint e t₀) (t : W₀),
      KPointOver.map eL heL_str (s j t) = ιU t.1 := fun j t => hσ_j_sec j _
  -- Step 5: Shrink `W₀` to an open subset `V ⊆ W₀` preserving distinctness, `Gal(L/K)`, and `addYL`.
  have _ : T2Space (KPointOver yLStr) := t2Space_padic_of_isAffine yLStr
  -- (a) Distinctness: for each `i ≠ j`, `{ t : W₀ | s i t ≠ s j t }` is open in `W₀`.
  let V_inj : Set W₀ := ⋂ (i : GeomFibrePoint e t₀) (j : GeomFibrePoint e t₀) (_ : i ≠ j),
    { t : W₀ | s i t ≠ s j t }
  have hV_inj_open : IsOpen V_inj :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (hs_cont i) (hs_cont j)
  have ht₀_V_inj : (⟨t₀, ht₀_W₀⟩ : W₀) ∈ V_inj := by
    simp only [V_inj, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i j hij hEq
    rw [hs_base i, hs_base j] at hEq
    have h1 := hyL_toGeom i
    have h2 := hyL_toGeom j
    apply hij
    rw [← h1, ← h2]
    apply Subtype.ext
    change pLKbar ≫ (yL i).1 ≫ pullback.fst yStr pL = pLKbar ≫ (yL j).1 ≫ pullback.fst yStr pL
    rw [hEq]
  -- (b) `Gal(L/K)`-equivariance: lift each `τ : L ≃ₐ[K] L` to a chosen `σ_τ ∈ Gal(K̄/K)`.
  have _ : Finite (L ≃ₐ[K] L) := inferInstance
  let liftGal : (L ≃ₐ[K] L) → Field.absoluteGaloisGroup K := fun τ =>
    AlgEquiv.liftNormal τ (AlgebraicClosure K)
  have hliftGal_res : ∀ τ : L ≃ₐ[K] L,
      AlgEquiv.restrictNormalHom L (liftGal τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) = τ := fun τ => by
    ext x
    exact (algebraMap L (AlgebraicClosure K)).injective
      ((AlgEquiv.restrictNormal_commutes
        (liftGal τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) L x).trans
        (AlgEquiv.liftNormal_commutes τ (AlgebraicClosure K) x))
  let V_gal : Set W₀ := ⋂ (τ : L ≃ₐ[K] L) (j : GeomFibrePoint e t₀),
    { t : W₀ | galActYL τ (s j t) = s (geomFibreGalAct e (liftGal τ) j) t }
  have hV_gal_open : IsOpen V_gal :=
    isOpen_iInter_of_finite fun τ => isOpen_iInter_of_finite fun j =>
      isOpen_eq_of_etale_sections eL (fun t => galActYL τ (s j t))
        (s (geomFibreGalAct e (liftGal τ) j))
        ((hgalActYL_cont τ).comp (hs_cont j))
        (hs_cont _)
        (fun t => by
          have h1 := congrArg Subtype.val (hgalActYL_over τ t.1 (s j t) (hs_over j t))
          have h2 := congrArg Subtype.val (hs_over (geomFibreGalAct e (liftGal τ) j) t)
          exact h1.trans h2.symm)
  have ht₀_V_gal : (⟨t₀, ht₀_W₀⟩ : W₀) ∈ V_gal := by
    simp only [V_gal, Set.mem_iInter, Set.mem_ofPred_eq]
    intro τ j
    rw [hs_base j, hs_base]
    apply htoGeom_inj t₀ _ _ (hgalActYL_over τ t₀ (yL j) (hyL_over j)) (hyL_over _)
    rw [hyL_toGeom]
    have hact := hgalActYL_toGeom (liftGal τ) t₀ (yL j) (hyL_over j)
    rw [hliftGal_res τ, hyL_toGeom] at hact
    exact hact
  -- (c) Addition preservation: for each `i, j`, `addYL (s i t, s j t) = s (i + j) t`.
  have hs_comm_eL : ∀ (i j : GeomFibrePoint e t₀) (t : W₀), (s i t).1 ≫ eL = (s j t).1 ≫ eL :=
    fun i j t => (congrArg Subtype.val (hs_over i t)).trans (congrArg Subtype.val (hs_over j t)).symm
  let addPair : ∀ (i j : GeomFibrePoint e t₀), W₀ → KPointOver yLStr := fun i j t =>
    ⟨pullback.lift (s i t).1 (s j t).1 (hs_comm_eL i j t) ≫ addYL, by
      rw [Category.assoc, haddYL_str, ← Category.assoc, pullback.lift_fst, (s i t).2]⟩
  have haddPair_cont : ∀ i j, Continuous (addPair i j) := fun i j => by
    let pStr : pullback eL eL ⟶ Spec (.of L) := pullback.fst eL eL ≫ yLStr
    let _ := padicTopology pStr
    have hp_cont := continuous_padic_pullback_lift eL eL (s i) (s j) (hs_cont i) (hs_cont j)
      (hs_comm_eL i j)
    exact (continuous_padicMap addYL haddYL_str).comp hp_cont
  have haddPair_over : ∀ (i j : GeomFibrePoint e t₀) (t : W₀),
      KPointOver.map eL heL_str (addPair i j t) = ιU t.1 := fun i j t => by
    apply Subtype.ext
    change (pullback.lift (s i t).1 (s j t).1 (hs_comm_eL i j t) ≫ addYL) ≫ eL = (ιU t.1).1
    rw [Category.assoc, haddYL_eL, ← Category.assoc, pullback.lift_fst]
    exact congrArg Subtype.val (hs_over i t)
  have haddPair_toGeom : ∀ (i j : GeomFibrePoint e t₀) (t : W₀),
      toGeom t.1 (addPair i j t) (haddPair_over i j t) =
        geomFibreAdd e addY haddY
          (toGeom t.1 (s i t) (hs_over i t)) (toGeom t.1 (s j t) (hs_over j t)) := by
    intro i j t
    apply Subtype.ext
    change pLKbar ≫ (pullback.lift (s i t).1 (s j t).1 (hs_comm_eL i j t) ≫ addYL) ≫
        pullback.fst yStr pL =
      pullback.lift _ _ _ ≫ addY
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc pLKbar, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
      change pLKbar ≫ (pullback.lift (s i t).1 (s j t).1 (hs_comm_eL i j t) ≫
        pullback.fst eL eL ≫ pullback.fst yStr pL) = pLKbar ≫ (s i t).1 ≫ pullback.fst yStr pL
      congr 1
      rw [← Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      change pLKbar ≫ (pullback.lift (s i t).1 (s j t).1 (hs_comm_eL i j t) ≫
        pullback.snd eL eL ≫ pullback.fst yStr pL) = pLKbar ≫ (s j t).1 ≫ pullback.fst yStr pL
      congr 1
      rw [← Category.assoc, pullback.lift_snd]
  let V_add : Set W₀ := ⋂ (i : GeomFibrePoint e t₀) (j : GeomFibrePoint e t₀),
    { t : W₀ | addPair i j t = s (geomFibreAdd e addY haddY i j) t }
  have hV_add_open : IsOpen V_add :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_eq_of_etale_sections eL (addPair i j) (s (geomFibreAdd e addY haddY i j))
        (haddPair_cont i j) (hs_cont _)
        (fun t => (congrArg Subtype.val (haddPair_over i j t)).trans
          (congrArg Subtype.val (hs_over _ t)).symm)
  have ht₀_V_add : (⟨t₀, ht₀_W₀⟩ : W₀) ∈ V_add := by
    simp only [V_add, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i j
    apply htoGeom_inj t₀ _ _ (haddPair_over i j ⟨t₀, ht₀_W₀⟩) (hs_over _ ⟨t₀, ht₀_W₀⟩)
    rw [haddPair_toGeom i j ⟨t₀, ht₀_W₀⟩]
    have h1 : toGeom t₀ (s i ⟨t₀, ht₀_W₀⟩) (hs_over i ⟨t₀, ht₀_W₀⟩) = i := by
      refine Eq.trans ?_ (hyL_toGeom i)
      apply Subtype.ext
      change pLKbar ≫ (s i ⟨t₀, ht₀_W₀⟩).1 ≫ pullback.fst yStr pL =
        pLKbar ≫ (yL i).1 ≫ pullback.fst yStr pL
      rw [hs_base i]
    have h2 : toGeom t₀ (s j ⟨t₀, ht₀_W₀⟩) (hs_over j ⟨t₀, ht₀_W₀⟩) = j := by
      refine Eq.trans ?_ (hyL_toGeom j)
      apply Subtype.ext
      change pLKbar ≫ (s j ⟨t₀, ht₀_W₀⟩).1 ≫ pullback.fst yStr pL =
        pLKbar ≫ (yL j).1 ≫ pullback.fst yStr pL
      rw [hs_base j]
    have h3 : toGeom t₀ (s (geomFibreAdd e addY haddY i j) ⟨t₀, ht₀_W₀⟩)
        (hs_over (geomFibreAdd e addY haddY i j) ⟨t₀, ht₀_W₀⟩) =
        geomFibreAdd e addY haddY i j := by
      refine Eq.trans ?_ (hyL_toGeom (geomFibreAdd e addY haddY i j))
      apply Subtype.ext
      change pLKbar ≫ (s _ ⟨t₀, ht₀_W₀⟩).1 ≫ pullback.fst yStr pL =
        pLKbar ≫ (yL _).1 ≫ pullback.fst yStr pL
      rw [hs_base]
    rw [h1, h2, h3]
  -- Step 6: Package `W' := Subtype.val '' (V_inj ∩ V_gal ∩ V_add)` as an open neighborhood of `t₀`.
  let V : Set W₀ := V_inj ∩ (V_gal ∩ V_add)
  have hV_open : IsOpen V := hV_inj_open.inter (hV_gal_open.inter hV_add_open)
  let W' : Set (KPointOver strU) := Subtype.val '' V
  have hW'_open : IsOpen W' := hW₀_open.isOpenMap_subtype_val V hV_open
  have ht₀_W' : t₀ ∈ W' := ⟨⟨t₀, ht₀_W₀⟩, ⟨ht₀_V_inj, ht₀_V_gal, ht₀_V_add⟩, rfl⟩
  refine ⟨W', hW'_open, ht₀_W', ?_⟩
  rintro t ⟨tw, ⟨ht_inj, ht_gal, ht_add⟩, rfl⟩
  let gFun : GeomFibrePoint e t₀ → GeomFibrePoint e tw.1 := fun j =>
    toGeom tw.1 (s j tw) (hs_over j tw)
  have hg_inj : Function.Injective gFun := by
    intro i j hEq
    by_contra hne
    have hne_s : s i tw ≠ s j tw :=
      (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp ht_inj i) j) hne)
    exact hne_s (htoGeom_inj tw.1 (s i tw) (s j tw) (hs_over i tw) (hs_over j tw) hEq)
  have _ : Finite (GeomFibrePoint e tw.1) := (finite_and_natCard_geomFibrePoint e tw.1).1
  let _ : Fintype (GeomFibrePoint e tw.1) := Fintype.ofFinite (GeomFibrePoint e tw.1)
  have hcard_eq : Fintype.card (GeomFibrePoint e t₀) = Fintype.card (GeomFibrePoint e tw.1) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      (finite_and_natCard_geomFibrePoint e t₀).2, (finite_and_natCard_geomFibrePoint e tw.1).2]
    exact tw.2.1.symm
  have hg_bij : Function.Bijective gFun :=
    (Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hg_inj, hcard_eq⟩
  refine ⟨Equiv.ofBijective gFun hg_bij, ?_, ?_⟩
  · intro σ j
    let τ : L ≃ₐ[K] L :=
      AlgEquiv.restrictNormalHom L (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    have hgal_t : galActYL τ (s j tw) = s (geomFibreGalAct e (liftGal τ) j) tw :=
      Set.mem_iInter.mp (Set.mem_iInter.mp ht_gal τ) j
    -- Since `j` factors through `Spec L`, `σ` and `liftGal τ` agree on `j`!
    have hj_eq : geomFibreGalAct e σ j = geomFibreGalAct e (liftGal τ) j := by
      have h1 := hgalActYL_toGeom σ t₀ (yL j) (hyL_over j)
      have h2 := hgalActYL_toGeom (liftGal τ) t₀ (yL j) (hyL_over j)
      rw [hliftGal_res τ, hyL_toGeom] at h2
      rw [hyL_toGeom] at h1
      exact h1.symm.trans h2
    change gFun (geomFibreGalAct e σ j) = geomFibreGalAct e σ (gFun j)
    rw [hj_eq]
    dsimp only [gFun]
    rw [← hgalActYL_toGeom σ tw.1 (s j tw) (hs_over j tw)]
    apply Subtype.ext
    change pLKbar ≫ (s (geomFibreGalAct e (liftGal τ) j) tw).1 ≫ pullback.fst yStr pL =
      pLKbar ≫ (galActYL τ (s j tw)).1 ≫ pullback.fst yStr pL
    rw [hgal_t]
  · intro i j
    have hadd_t : addPair i j tw = s (geomFibreAdd e addY haddY i j) tw :=
      Set.mem_iInter.mp (Set.mem_iInter.mp ht_add i) j
    change gFun (geomFibreAdd e addY haddY i j) = geomFibreAdd e addY haddY (gFun i) (gFun j)
    dsimp only [gFun]
    rw [← haddPair_toGeom i j tw]
    apply Subtype.ext
    change pLKbar ≫ (s (geomFibreAdd e addY haddY i j) tw).1 ≫ pullback.fst yStr pL =
      pLKbar ≫ (addPair i j tw).1 ≫ pullback.fst yStr pL
    rw [hadd_t]

end PadicTrivialization

end SimplyBranched.Conductors.Kisin
