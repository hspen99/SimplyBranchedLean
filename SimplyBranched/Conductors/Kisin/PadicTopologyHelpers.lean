/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.PadicTopology
public import SimplyBranched.Conductors.WildConductor
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GeometricFibreDegree
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Geometric Fibre Points and Affine `p`-Adic Topology Helpers

Auxiliary definitions and topological lemmas for `PadicTrivialization` and `FibreStalkComparison`
(`FibreStalkComparison`):
* `GeomFibrePoint`, `geomFibreAdd`, `geomFibreGalAct`, and `finite_and_natCard_geomFibrePoint`.
* `isOpen_padic_of_opens`, `t2Space_padic_of_isAffine`, `continuous_to_affine_pullback`,
  `continuous_padic_pullback_lift`, and `isOpen_eq_of_etale_sections`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.Padic SimplyBranched.WildConductor
open scoped TensorProduct

universe u

/-! ## Section 1: Geometric Fibre Points, Addition, Galois Action, and Cardinality -/

section GeomFibrePoints

/-- The geometric fibre `Y_t(K̄)` of `e : Y ⟶ U` over `t ∈ U(K)`. -/
abbrev GeomFibrePoint {K : Type u} [Field K] {U Y : Scheme.{u}} {strU : U ⟶ Spec (.of K)}
    (e : Y ⟶ U) (t : KPointOver strU) : Type u :=
  { y : Spec (.of (AlgebraicClosure K)) ⟶ Y //
      y ≫ e = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ t.1 }

/-- Addition on `Y_t(K̄)` induced by `addY : Y ×_U Y ⟶ Y`. -/
def geomFibreAdd {K : Type u} [Field K] {U Y : Scheme.{u}} {strU : U ⟶ Spec (.of K)}
    (e : Y ⟶ U) (addY : pullback e e ⟶ Y) (haddY : addY ≫ e = pullback.fst e e ≫ e)
    {t : KPointOver strU} (y₁ y₂ : GeomFibrePoint e t) : GeomFibrePoint e t :=
  ⟨pullback.lift y₁.1 y₂.1 (y₁.2.trans y₂.2.symm) ≫ addY, by
    rw [Category.assoc, haddY, ← Category.assoc, pullback.lift_fst, y₁.2]⟩

/-- Left `Gal(K̄/K)`-action on `Y_t(K̄)` via precomposition with `Spec(σ)`. -/
def geomFibreGalAct {K : Type u} [Field K] {U Y : Scheme.{u}} {strU : U ⟶ Spec (.of K)}
    (e : Y ⟶ U) {t : KPointOver strU} (σ : Field.absoluteGaloisGroup K)
    (y : GeomFibrePoint e t) : GeomFibrePoint e t :=
  ⟨Spec.map (CommRingCat.ofHom (absGalHom σ)) ≫ y.1, by
    rw [Category.assoc, y.2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    have hcomm : (absGalHom σ).comp (algebraMap K (AlgebraicClosure K)) =
        algebraMap K (AlgebraicClosure K) := by
      ext c
      exact (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).commutes c
    rw [hcomm]⟩

/-- For any finite étale `e : Y ⟶ U`, the geometric fibre `GeomFibrePoint e t` is finite and its
cardinality equals `e.finrank (t.1 (specFieldPoint K))`. -/
theorem finite_and_natCard_geomFibrePoint {K : Type u} [Field K]
    {U Y : Scheme.{u}} {strU : U ⟶ Spec (.of K)} (e : Y ⟶ U) [IsFinite e] [Etale e]
    (t : KPointOver strU) :
    Finite (GeomFibrePoint e t) ∧
      Nat.card (GeomFibrePoint e t) = e.finrank (t.1 (specFieldPoint K)) := by
  let Ω := AlgebraicClosure K
  let tbar : Spec (.of Ω) ⟶ U := Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ t.1
  let P := pullback e tbar
  let g : P ⟶ Spec (.of Ω) := pullback.snd e tbar
  have _ : IsFinite g := inferInstance
  have _ : Etale g := inferInstance
  have _ : IsAffine P := isAffine_of_isAffineHom g
  let secEquiv : GeomFibrePoint e t ≃ { σ : Spec (.of Ω) ⟶ P // σ ≫ g = 𝟙 _ } :=
    { toFun := fun y => ⟨pullback.lift y.1 (𝟙 _) (by simpa [tbar] using y.2), pullback.lift_snd _ _ _⟩
      invFun := fun σ => ⟨σ.1 ≫ pullback.fst e tbar, by
        rw [Category.assoc, pullback.condition, ← Category.assoc, σ.2, Category.id_comp]⟩
      left_inv := fun y => Subtype.ext (pullback.lift_fst _ _ _)
      right_inv := fun σ => Subtype.ext (pullback.hom_ext (by simp) (by simp; exact σ.2.symm)) }
  -- Finiteness via `Algebra.IsFiniteSplit` on `Γ(P, ⊤)`.
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (P.isoSpec.inv ≫ g)
  have hfin_ψ : IsFinite (Spec.map ψ) := hψ ▸ inferInstance
  have het_ψ : Etale (Spec.map ψ) := hψ ▸ inferInstance
  let _ : Algebra Ω Γ(P, ⊤) := ψ.hom.toAlgebra
  have halg : algebraMap Ω Γ(P, ⊤) = ψ.hom := RingHom.algebraMap_toAlgebra _
  have _ : Module.Finite Ω Γ(P, ⊤) := by
    rw [← RingHom.finite_algebraMap, halg]
    exact (IsFinite.SpecMap_iff ψ).mp hfin_ψ
  have _ : Algebra.Etale Ω Γ(P, ⊤) := by
    rw [← RingHom.etale_algebraMap, halg]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp het_ψ
  have _ : Algebra.IsFiniteSplit Ω Γ(P, ⊤) := inferInstance
  obtain ⟨n, ⟨eSplit⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun Ω Γ(P, ⊤)
  have _ : Finite (PrimeSpectrum Γ(P, ⊤)) := by
    let epts : PrimeSpectrum Γ(P, ⊤) ≃ Fin n :=
      (PrimeSpectrum.comapEquiv eSplit.toRingEquiv).toEquiv.trans <|
        (PrimeSpectrum.sigmaToPiHomeo (fun _ : Fin n => Ω)).toEquiv.symm.trans <|
          (Equiv.sigmaEquivProd (Fin n) (PrimeSpectrum Ω)).trans <|
            Equiv.prodUnique (Fin n) (PrimeSpectrum Ω)
    exact Finite.of_equiv (Fin n) epts.symm
  have _ : Finite (Γ(P, ⊤) →ₐ[Ω] Ω) :=
    Finite.of_equiv (PrimeSpectrum Γ(P, ⊤)) (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω Γ(P, ⊤)).symm
  let algEquivSec : { σ : Spec (.of Ω) ⟶ P // σ ≫ g = 𝟙 _ } ≃ (Γ(P, ⊤) →ₐ[Ω] Ω) :=
    { toFun := fun σ =>
        { toRingHom := (Spec.preimage (σ.1 ≫ P.isoSpec.hom)).hom
          commutes' := fun r => by
            have h1 : ψ ≫ Spec.preimage (σ.1 ≫ P.isoSpec.hom) = 𝟙 _ := by
              have h2 : (σ.1 ≫ P.isoSpec.hom) ≫ Spec.map ψ = 𝟙 _ := by
                rw [hψ, Category.assoc, Iso.hom_inv_id_assoc, σ.2]
              have h3 := congrArg Spec.preimage h2
              rwa [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at h3
            have h4 := congrArg (fun φ : CommRingCat.of Ω ⟶ CommRingCat.of Ω => φ.hom r) h1
            simpa only [halg, CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
              RingHom.id_apply, Algebra.algebraMap_self, RingHom.toFun_eq_coe] using h4 }
      invFun := fun f =>
        ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ P.isoSpec.inv, by
          rw [Category.assoc, ← hψ, ← Spec.map_comp, Spec.map_eq_id]
          ext r
          change f (ψ.hom r) = r
          simpa [halg] using f.commutes r⟩
      left_inv := fun σ => Subtype.ext (by simp)
      right_inv := fun f => AlgHom.ext fun x => by simp }
  have hFin : Finite (GeomFibrePoint e t) :=
    Finite.of_equiv (Γ(P, ⊤) →ₐ[Ω] Ω) (secEquiv.trans algEquivSec).symm
  -- Cardinality equals `e.finrank (t.1 (specFieldPoint K))`.
  have hpt : Stacks.Morphisms.IsFiniteLocallyFreeOfRank g
      (Nat.card { σ : Spec (.of Ω) ⟶ P // σ ≫ g = 𝟙 _ }) :=
    Stacks.Morphisms.isFiniteLocallyFreeOfRank_natCard_sections g
  have hcard : Nat.card (GeomFibrePoint e t) = g.finrank default := by
    rw [Nat.card_congr secEquiv]
    exact ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq g _).mp hpt default).symm
  have hfinrank_eq : g.finrank default = e.finrank (t.1 (specFieldPoint K)) := by
    rw [Scheme.Hom.finrank_pullback_snd e tbar default]
    congr 1
    change t.1 ((Spec.map (CommRingCat.ofHom (algebraMap K Ω))) default) = t.1 (specFieldPoint K)
    rw [Subsingleton.elim ((Spec.map (CommRingCat.ofHom (algebraMap K Ω))) default) (specFieldPoint K)]
  exact ⟨hFin, hcard.trans hfinrank_eq⟩

end GeomFibrePoints

/-! ## Section 2: `p`-Adic Topology on Affine Schemes and Pullbacks -/

section AffinePadicTopology

/-- Every Zariski open subset of a scheme induces a `p`-adic open subset of `KPointOver`. -/
lemma isOpen_padic_of_opens {F : Type u} [Field F] [TopologicalSpace F]
    {S : Scheme.{u}} (str : S ⟶ Spec (.of F)) (V : S.Opens) :
    @IsOpen _ (padicTopology str)
      { x : KPointOver str | x.1 (specFieldPoint F) ∈ V } := by
  let _ := padicTopology str
  rw [@isOpen_iff_mem_nhds _ (padicTopology str)]
  intro x hx
  obtain ⟨_, ⟨_, hW, rfl⟩, hxW, hWV⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
  exact Filter.mem_of_superset ((isOpen_chartDomain str hW).mem_nhds hxW) fun _ hy => hWV hy

/-- On an affine `F`-scheme `Z`, `chartEquiv` at `⊤` gives a homeomorphism
`KPointOver zStr ≃ₜ (Γ(Z, ⊤) →ₐ[F] F)`. -/
def affineChartEval {F : Type u} [Field F] {Z : Scheme.{u}} [IsAffine Z]
    (zStr : Z ⟶ Spec (.of F)) (x : KPointOver zStr) :
    let _ := chartAlg zStr ⊤
    Γ(Z, ⊤) →ₐ[F] F :=
  chartEquiv zStr (isAffineOpen_top Z) ⟨x, trivial⟩

lemma affineChartEval_injective {F : Type u} [Field F] {Z : Scheme.{u}} [IsAffine Z]
    (zStr : Z ⟶ Spec (.of F)) :
    Function.Injective (affineChartEval zStr) := by
  intro x₁ x₂ h
  have hsub := (chartEquiv zStr (isAffineOpen_top Z)).injective h
  exact congrArg Subtype.val hsub

/-- On an affine scheme over a `T2Space` topological division ring `F`, `padicTopology` is `T2Space`. -/
lemma t2Space_padic_of_isAffine {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T2Space F] {Z : Scheme.{u}} [IsAffine Z]
    (zStr : Z ⟶ Spec (.of F)) :
    @T2Space (KPointOver zStr) (padicTopology zStr) := by
  let _ := padicTopology zStr
  let _ := chartAlg zStr ⊤
  let _ := algHomPadicTopology F Γ(Z, ⊤)
  have hcont_eval : Continuous (fun x : KPointOver zStr => affineChartEval zStr x) := by
    have hc := continuous_chartEval zStr (isAffineOpen_top Z)
    have hcomp : Continuous (fun x : KPointOver zStr => (⟨x, trivial⟩ :
        { y : KPointOver zStr // y.1 (specFieldPoint F) ∈ (⊤ : Z.Opens) })) :=
      continuous_id.subtype_mk fun _ => trivial
    exact hc.comp hcomp
  have hcont_pi : Continuous (fun x : KPointOver zStr => (affineChartEval zStr x : Γ(Z, ⊤) → F)) :=
    (algHomPadic_isInducing F Γ(Z, ⊤)).continuous.comp hcont_eval
  have hinj_pi : Function.Injective (fun x : KPointOver zStr => (affineChartEval zStr x : Γ(Z, ⊤) → F)) :=
    AlgHom.coe_fn_injective.comp (affineChartEval_injective zStr)
  exact T2Space.of_injective_continuous hinj_pi hcont_pi

/-- Continuity into `KPointOver zStr` for an affine `F`-scheme `Z` is equivalent to continuity of
evaluation at every global section `r : Γ(Z, ⊤)`. -/
lemma continuous_to_affine_kPointOver_iff {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T1Space F] {Z : Scheme.{u}} [IsAffine Z]
    (zStr : Z ⟶ Spec (.of F)) {X : Type*} [TopologicalSpace X] (f : X → KPointOver zStr) :
    @Continuous X (KPointOver zStr) _ (padicTopology zStr) f ↔
      ∀ r : Γ(Z, ⊤), Continuous (fun x => affineChartEval zStr (f x) r) := by
  let _ := padicTopology zStr
  let _ := chartAlg zStr ⊤
  let _ := algHomPadicTopology F Γ(Z, ⊤)
  constructor
  · intro hf r
    have hc := (continuous_chartEval zStr (isAffineOpen_top Z)).comp
      (hf.subtype_mk fun _ => trivial)
    exact (algHomPadic_continuous_eval r).comp hc
  · intro h
    refine continuous_of_chart zStr (isAffineOpen_top Z) (fun _ => trivial) ?_
    exact (algHomPadic_continuous_iff _).mpr h

/-- Global sections of the pullback `pullback f g` of affine schemes are generated as a subring by
the images of `(pullback.fst f g).appTop` and `(pullback.snd f g).appTop`. -/
lemma affine_pullback_subring_closure_eq_top {X Y S : Scheme.{u}}
    [IsAffine X] [IsAffine Y] [IsAffine S] (f : X ⟶ S) (g : Y ⟶ S) :
    Subring.closure
      (Set.range (pullback.fst f g).appTop.hom ∪ Set.range (pullback.snd f g).appTop.hom) = ⊤ := by
  let R := Γ(S, ⊤)
  let A := Γ(X, ⊤)
  let B := Γ(Y, ⊤)
  let _ : Algebra R A := f.appTop.hom.toAlgebra
  let _ : Algebra R B := g.appTop.hom.toAlgebra
  have hf_spec : f ≫ S.isoSpec.hom = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    change f ≫ S.toSpecΓ = X.toSpecΓ ≫ Spec.map f.appTop
    exact Scheme.toSpecΓ_naturality f
  have hg_spec : g ≫ S.isoSpec.hom = Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    change g ≫ S.toSpecΓ = Y.toSpecΓ ≫ Spec.map g.appTop
    exact Scheme.toSpecΓ_naturality g
  let e1 : pullback f g ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    asIso (pullback.map f g _ _ X.isoSpec.hom Y.isoSpec.hom S.isoSpec.hom hf_spec hg_spec)
  let eP : pullback f g ≅ Spec (.of (A ⊗[R] B)) := e1 ≪≫ pullbackSpecIso R A B
  let φ : CommRingCat.of (A ⊗[R] B) ≅ Γ(pullback f g, ⊤) :=
    (Scheme.ΓSpecIso (.of (A ⊗[R] B))).symm ≪≫ Scheme.Γ.mapIso eP.op
  have hfst_eq : (pullback.fst f g).appTop =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)) ≫ φ.hom := by
    have hsp : eP.inv ≫ pullback.fst f g =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B))) ≫
          X.isoSpec.inv := by
      rw [Iso.eq_comp_inv]
      dsimp only [eP]
      rw [Iso.trans_inv, Category.assoc, Category.assoc]
      have hfst1 : e1.inv ≫ pullback.fst f g ≫ X.isoSpec.hom = pullback.fst _ _ := by
        have hlift : e1.hom ≫ pullback.fst _ _ = pullback.fst f g ≫ X.isoSpec.hom :=
          pullback.lift_fst _ _ _
        rw [← hlift, Iso.inv_hom_id_assoc]
      rw [hfst1]
      exact pullbackSpecIso_inv_fst R A B
    have hΓ := congrArg (fun h : Spec (.of (A ⊗[R] B)) ⟶ X => h.appTop) hsp
    have hX : X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
      have hnat : X.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).hom := by
        simp [Scheme.isoSpec_hom]
      have hcomp : X.isoSpec.hom.appTop ≫ X.isoSpec.inv.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      rw [hnat] at hcomp
      calc X.isoSpec.inv.appTop
          = (Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ ((Scheme.ΓSpecIso Γ(X, ⊤)).hom ≫ X.isoSpec.inv.appTop) := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by rw [hcomp, Category.comp_id]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hX] at hΓ
    have h2 : (pullback.fst f g).appTop ≫ eP.inv.appTop =
        CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)) ≫
          (Scheme.ΓSpecIso (.of (A ⊗[R] B))).symm.hom := by
      rw [hΓ]
      exact (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)))).symm
    have heP_inv_hom : eP.inv.appTop ≫ eP.hom.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
    calc (pullback.fst f g).appTop
        = ((pullback.fst f g).appTop ≫ eP.inv.appTop) ≫ eP.hom.appTop := by
          rw [Category.assoc, heP_inv_hom, Category.comp_id]
      _ = CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B)) ≫ φ.hom := by
          rw [h2, Category.assoc]
          rfl
  have hsnd_eq : (pullback.snd f g).appTop =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom ≫ φ.hom := by
    have hsp : eP.inv ≫ pullback.snd f g =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom) ≫
          Y.isoSpec.inv := by
      rw [Iso.eq_comp_inv]
      dsimp only [eP]
      rw [Iso.trans_inv, Category.assoc, Category.assoc]
      have hsnd1 : e1.inv ≫ pullback.snd f g ≫ Y.isoSpec.hom = pullback.snd _ _ := by
        have hlift : e1.hom ≫ pullback.snd _ _ = pullback.snd f g ≫ Y.isoSpec.hom :=
          pullback.lift_snd _ _ _
        rw [← hlift, Iso.inv_hom_id_assoc]
      rw [hsnd1]
      exact pullbackSpecIso_inv_snd R A B
    have hΓ := congrArg (fun h : Spec (.of (A ⊗[R] B)) ⟶ Y => h.appTop) hsp
    have hY : Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
      have hnat : Y.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).hom := by
        simp [Scheme.isoSpec_hom]
      have hcomp : Y.isoSpec.hom.appTop ≫ Y.isoSpec.inv.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      rw [hnat] at hcomp
      calc Y.isoSpec.inv.appTop
          = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ ((Scheme.ΓSpecIso Γ(Y, ⊤)).hom ≫ Y.isoSpec.inv.appTop) := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by rw [hcomp, Category.comp_id]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hY] at hΓ
    have h2 : (pullback.snd f g).appTop ≫ eP.inv.appTop =
        CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom ≫
          (Scheme.ΓSpecIso (.of (A ⊗[R] B))).symm.hom := by
      rw [hΓ]
      exact (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom)).symm
    have heP_inv_hom : eP.inv.appTop ≫ eP.hom.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
    calc (pullback.snd f g).appTop
        = ((pullback.snd f g).appTop ≫ eP.inv.appTop) ≫ eP.hom.appTop := by
          rw [Category.assoc, heP_inv_hom, Category.comp_id]
      _ = CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom ≫ φ.hom := by
          rw [h2, Category.assoc]
          rfl
  rw [eq_top_iff]
  intro r _
  have hsurj : Function.Surjective φ.hom.hom :=
    (ConcreteCategory.bijective_of_isIso φ.hom).2
  obtain ⟨t, rfl⟩ := hsurj r
  refine TensorProduct.inductionOn (motive := fun t => φ.hom.hom t ∈ Subring.closure _) t
    (fun a b => ?_)
    (fun x y hx hy => by rw [map_add]; exact Subring.add_mem _ hx hy)
  have htmul : a ⊗ₜ[R] b =
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B) a) *
      ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom b) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [htmul, map_mul]
  refine Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨a, ?_⟩))
    (Subring.subset_closure (Or.inr ⟨b, ?_⟩))
  · exact congrArg (fun ψ : CommRingCat.of A ⟶ Γ(pullback f g, ⊤) => ψ.hom a) hfst_eq
  · exact congrArg (fun ψ : CommRingCat.of B ⟶ Γ(pullback f g, ⊤) => ψ.hom b) hsnd_eq

/-- Universal continuity criterion for maps into an affine pullback `P = pullback f g`:
continuity of evaluations on `fst.appTop` and `snd.appTop` implies continuity of the map. -/
lemma continuous_to_affine_pullback {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T1Space F]
    {X Y S : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) (pStr : pullback f g ⟶ Spec (.of F))
    {W : Type*} [TopologicalSpace W] (h : W → KPointOver pStr)
    (hfst : ∀ a : Γ(X, ⊤), Continuous (fun w => affineChartEval pStr (h w) ((pullback.fst f g).appTop a)))
    (hsnd : ∀ b : Γ(Y, ⊤), Continuous (fun w => affineChartEval pStr (h w) ((pullback.snd f g).appTop b))) :
    @Continuous W (KPointOver pStr) _ (padicTopology pStr) h := by
  rw [continuous_to_affine_kPointOver_iff]
  let C : Subring Γ(pullback f g, ⊤) :=
    { carrier := { r | Continuous (fun w => affineChartEval pStr (h w) r) }
      mul_mem' := fun hr₁ hr₂ =>
        (hr₁.mul hr₂).congr fun w => (map_mul (affineChartEval pStr (h w)) _ _).symm
      one_mem' :=
        (continuous_const : Continuous fun _ : W => (1 : F)).congr fun w =>
          (map_one (affineChartEval pStr (h w))).symm
      add_mem' := fun hr₁ hr₂ =>
        (hr₁.add hr₂).congr fun w => (map_add (affineChartEval pStr (h w)) _ _).symm
      zero_mem' :=
        (continuous_const : Continuous fun _ : W => (0 : F)).congr fun w =>
          (map_zero (affineChartEval pStr (h w))).symm
      neg_mem' := fun hr =>
        hr.neg.congr fun w => (map_neg (affineChartEval pStr (h w)) _).symm }
  have hle : Subring.closure
      (Set.range (pullback.fst f g).appTop.hom ∪ Set.range (pullback.snd f g).appTop.hom) ≤ C := by
    rw [Subring.closure_le]
    rintro r (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact hfst a
    · exact hsnd b
  rw [affine_pullback_subring_closure_eq_top f g, top_le_iff] at hle
  intro r
  have hr : r ∈ C := hle ▸ Subring.mem_top r
  exact hr

/-- `g.appTop` equals `g.appLE ⊤ ⊤ _`. -/
lemma appTop_eq_appLE {X Y : Scheme.{u}} (g : X ⟶ Y) (h : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤) :
    g.appTop = g.appLE ⊤ ⊤ h :=
  (Scheme.Hom.appLE_eq_app g (U := ⊤)).symm

/-- Evaluation of `affineChartEval` on a pullback section `x` at `g.appTop r` equals evaluating
`x.1 ≫ g` on `r`. -/
lemma affineChartEval_appTop {F : Type u} [Field F] {Z₁ Z₂ : Scheme.{u}}
    [IsAffine Z₁] [IsAffine Z₂] (z₁Str : Z₁ ⟶ Spec (.of F)) (z₂Str : Z₂ ⟶ Spec (.of F))
    (g : Z₁ ⟶ Z₂) (hg : g ≫ z₂Str = z₁Str) (x : KPointOver z₁Str) (r : Γ(Z₂, ⊤)) :
    affineChartEval z₁Str x (g.appTop r) = affineChartEval z₂Str (KPointOver.map g hg x) r := by
  change ((x.1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) ≫
      (Scheme.ΓSpecIso (.of F)).hom).hom) (g.appTop r) =
    (((x.1 ≫ g).appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) ≫
      (Scheme.ΓSpecIso (.of F)).hom).hom) r
  have h1 : g.appTop ≫ x.1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) =
      (x.1 ≫ g).appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) := by
    rw [appTop_eq_appLE g (le_preimage_top g ⊤), Scheme.Hom.appLE_comp_appLE]
  have h3 := congrArg (fun ψ : Γ(Z₂, ⊤) ⟶ CommRingCat.of F => ψ.hom r)
    (congrArg (· ≫ (Scheme.ΓSpecIso (.of F)).hom) h1)
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply, Category.assoc] using h3

/-- Pairing two continuous maps into affine `F`-schemes over an affine base is continuous. -/
lemma continuous_padic_pullback_lift {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T1Space F]
    {Z₁ Z₂ S : Scheme.{u}} [IsAffine Z₁] [IsAffine Z₂] [IsAffine S]
    {z₁Str : Z₁ ⟶ Spec (.of F)} {z₂Str : Z₂ ⟶ Spec (.of F)}
    (g₁ : Z₁ ⟶ S) (g₂ : Z₂ ⟶ S)
    {W : Type*} [TopologicalSpace W]
    (f₁ : W → KPointOver z₁Str) (f₂ : W → KPointOver z₂Str)
    (hf₁ : @Continuous W (KPointOver z₁Str) _ (padicTopology z₁Str) f₁)
    (hf₂ : @Continuous W (KPointOver z₂Str) _ (padicTopology z₂Str) f₂)
    (hcomm : ∀ w, (f₁ w).1 ≫ g₁ = (f₂ w).1 ≫ g₂) :
    let pStr : pullback g₁ g₂ ⟶ Spec (.of F) := pullback.fst g₁ g₂ ≫ z₁Str
    @Continuous W (KPointOver pStr) _ (padicTopology pStr)
      (fun w => ⟨pullback.lift (f₁ w).1 (f₂ w).1 (hcomm w), by
        dsimp only [pStr]
        rw [← Category.assoc, pullback.lift_fst, (f₁ w).2]⟩) := by
  intro pStr
  let h : W → KPointOver pStr := fun w => ⟨pullback.lift (f₁ w).1 (f₂ w).1 (hcomm w), by
    dsimp only [pStr]
    rw [← Category.assoc, pullback.lift_fst, (f₁ w).2]⟩
  refine continuous_to_affine_pullback g₁ g₂ pStr h (fun a => ?_) (fun b => ?_)
  · have hEq : (fun w => affineChartEval pStr (h w) ((pullback.fst g₁ g₂).appTop a)) =
        (fun w => affineChartEval z₁Str (f₁ w) a) := by
      funext w
      rw [affineChartEval_appTop pStr z₁Str (pullback.fst g₁ g₂) rfl (h w) a]
      congr 2
      apply Subtype.ext
      exact pullback.lift_fst (f₁ w).1 (f₂ w).1 (hcomm w)
    rw [hEq]
    exact (continuous_to_affine_kPointOver_iff z₁Str f₁).mp hf₁ a
  · have hEq : (fun w => affineChartEval pStr (h w) ((pullback.snd g₁ g₂).appTop b)) =
        (fun w => affineChartEval z₂Str (f₂ w) b) := by
      funext w
      have hcomm_str : (pullback.lift (f₁ w).1 (f₂ w).1 (hcomm w) ≫ pullback.snd g₁ g₂) = (f₂ w).1 :=
        pullback.lift_snd (f₁ w).1 (f₂ w).1 (hcomm w)
      change (((h w).1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) ≫
          (Scheme.ΓSpecIso (.of F)).hom).hom) ((pullback.snd g₁ g₂).appTop b) =
        (((f₂ w).1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) ≫
          (Scheme.ΓSpecIso (.of F)).hom).hom) b
      have h1 : (pullback.snd g₁ g₂).appTop ≫ (h w).1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) =
          (f₂ w).1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) := by
        rw [appTop_eq_appLE (pullback.snd g₁ g₂) (le_preimage_top _ ⊤), Scheme.Hom.appLE_comp_appLE]
        exact appLE_congr_hom hcomm_str _ _
      have h3 := congrArg (fun ψ : Γ(Z₂, ⊤) ⟶ CommRingCat.of F => ψ.hom b)
        (congrArg (· ≫ (Scheme.ΓSpecIso (.of F)).hom) h1)
      simpa only [CommRingCat.hom_comp, RingHom.comp_apply, Category.assoc] using h3
    rw [hEq]
    exact (continuous_to_affine_kPointOver_iff z₂Str f₂).mp hf₂ b

/-- For an étale morphism `e : Y ⟶ U` of affine `F`-schemes, the locus where two continuous
sections `f₁, f₂ : W → Y(F)` over the same map `W → U(F)` agree is **open** in `W`. -/
lemma isOpen_eq_of_etale_sections {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T1Space F]
    {U Y : Scheme.{u}} [IsAffine U] [IsAffine Y]
    {yStr : Y ⟶ Spec (.of F)} (e : Y ⟶ U) [Etale e]
    {W : Type*} [TopologicalSpace W]
    (f₁ f₂ : W → KPointOver yStr)
    (hf₁ : @Continuous W (KPointOver yStr) _ (padicTopology yStr) f₁)
    (hf₂ : @Continuous W (KPointOver yStr) _ (padicTopology yStr) f₂)
    (hcomm : ∀ w, (f₁ w).1 ≫ e = (f₂ w).1 ≫ e) :
    IsOpen { w : W | f₁ w = f₂ w } := by
  let P := pullback e e
  let pStr : P ⟶ Spec (.of F) := pullback.fst e e ≫ yStr
  let pair : W → KPointOver pStr := fun w =>
    ⟨pullback.lift (f₁ w).1 (f₂ w).1 (hcomm w), by
      dsimp only [pStr]
      rw [← Category.assoc, pullback.lift_fst, (f₁ w).2]⟩
  have hpair_cont : @Continuous W (KPointOver pStr) _ (padicTopology pStr) pair :=
    continuous_padic_pullback_lift e e f₁ f₂ hf₁ hf₂ hcomm
  let Δ : Y ⟶ P := pullback.diagonal e
  have _ : IsOpenImmersion Δ := inferInstance
  let O : P.Opens := Δ.opensRange
  have hO_open : @IsOpen (KPointOver pStr) (padicTopology pStr)
      { z : KPointOver pStr | z.1 (specFieldPoint F) ∈ O } :=
    isOpen_padic_of_opens pStr O
  have hset_eq : { w : W | f₁ w = f₂ w } = pair ⁻¹' { z : KPointOver pStr | z.1 (specFieldPoint F) ∈ O } := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro hEq
      have hfac : (pair w).1 = (f₁ w).1 ≫ Δ := by
        apply pullback.hom_ext
        · simp [pair, Δ]
        · simp [pair, Δ, hEq]
      rw [hfac]
      exact ⟨(f₁ w).1 (specFieldPoint F), rfl⟩
    · intro hmem
      have hsub : Set.range (pair w).1 ⊆ Set.range Δ := by
        rintro _ ⟨pt, rfl⟩
        rw [Subsingleton.elim pt (specFieldPoint F)]
        exact hmem
      let z : Spec (.of F) ⟶ Y := IsOpenImmersion.lift Δ (pair w).1 hsub
      have hz : z ≫ Δ = (pair w).1 := IsOpenImmersion.lift_fac Δ (pair w).1 hsub
      apply Subtype.ext
      have h1 : z = (f₁ w).1 := by
        calc z = z ≫ (Δ ≫ pullback.fst e e) := by simp [Δ]
          _ = (z ≫ Δ) ≫ pullback.fst e e := (Category.assoc _ _ _).symm
          _ = (f₁ w).1 := by rw [hz]; exact pullback.lift_fst _ _ _
      have h2 : z = (f₂ w).1 := by
        calc z = z ≫ (Δ ≫ pullback.snd e e) := by simp [Δ]
          _ = (z ≫ Δ) ≫ pullback.snd e e := (Category.assoc _ _ _).symm
          _ = (f₂ w).1 := by rw [hz]; exact pullback.lift_snd _ _ _
      exact h1.symm.trans h2
  rw [hset_eq]
  let _ := padicTopology pStr
  exact hO_open.preimage hpair_cont

end AffinePadicTopology

end SimplyBranched.Conductors.Kisin
