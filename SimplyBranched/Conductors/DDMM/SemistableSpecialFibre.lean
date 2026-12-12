/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SemistableSpecialAut

/-!
# Nodal & Branch Equivariance, `SpecialFibreActionData`, and `SemistableModel`

Completes the inertia action on the geometric special fibre and assembles the full
semistable model `clusterSemistableModel : SemistableModel p L H`:
1. `anParentUnitPoly_eval_inertia` and `anScaleBar_inertia_ratio`: exact transformation of
   the nodal slope `a_t / uP(α_{s, t})` under every `σ ∈ G₀(L/K)`.
2. `clusterCompIso_p_dst`: `clusterCompIso σ (dst e)` maps `p_dst e` to `p_dst (σ • e)` for all `σ ∈ G₀(L/K)`.
3. `clusterNodeIso_smul`: 3-line equivariance of nodal points `(specialAut σ) (nodeIso e) = nodeIso (σ • e)`.
4. `clusterCompIso_p_src` and `clusterWild_branch_pres`: 5-line branch equivariance.
5. `clusterSpecialFibreAction` and `clusterSemistableModel : SemistableModel p L H`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section AbstractSpecialFibreHelpers

private lemma eval_polyAffineEquiv {k : Type u} [Field k] (a : kˣ) (γ x : k) (q : k[X]) :
    (polyAffineEquiv a γ q).eval x = q.eval (a.1 * x + γ) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
  | monomial n c0 =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq,
      AlgEquiv.commutes, Polynomial.algebraMap_eq, polyAffineEquiv_X]
    simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul]

private lemma polyEquivP1A1Ring_symm_ratAffineEquiv {k : Type u} [Field k] (a : kˣ) (γ : k)
    (x : p1A1Ring k) :
    (polyEquivP1A1Ring k).symm ⟨ratAffineEquiv k a γ x.1, ratAffineEquiv_mem_p1A1Ring a γ x.2⟩ =
      polyAffineEquiv a γ ((polyEquivP1A1Ring k).symm x) := by
  apply (polyEquivP1A1Ring k).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [polyEquivP1A1Ring_coe_eq, ← ratAffineEquiv_algebraMap, ← polyEquivP1A1Ring_coe_eq,
    AlgEquiv.apply_symm_apply]

private lemma scheme_comp_base_eq_of_hom {X₁ X₂ A C₀ C₂ : Scheme.{u}}
    {u₁ : X₁ ⟶ C₀} {f : C₀ ⟶ C₂} {s₁ : X₁ ⟶ A} {s₂ : X₂ ⟶ A} {ι : A ⟶ C₂}
    {x₁ : X₁} {x₂ : X₂}
    (hhom : u₁ ≫ f = s₁ ≫ ι) (hpt : s₁.base x₁ = s₂.base x₂) :
    f.base (u₁.base x₁) = (s₂ ≫ ι).base x₂ := by
  rw [← Scheme.Hom.comp_apply, hhom, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hpt]

private lemma smoothHyperelliptic_eqToHom_affine_base_eq {k : Type u} [Field k] (h2 : (2 : k) ≠ 0)
    {g₀ g₁ g₂ d₁ d₂ : k[X]}
    (hg₀_mon : g₀.Monic) (hg₀_sep : g₀.Separable) (hg₀_deg : 1 ≤ g₀.natDegree)
    (hg₁_mon : g₁.Monic) (hg₁_sep : g₁.Separable) (hg₁_deg : 1 ≤ g₁.natDegree)
    (hg₂_mon : g₂.Monic) (hg₂_sep : g₂.Separable) (hg₂_deg : 1 ≤ g₂.natDegree)
    (hg : g₁ = g₂) (a : kˣ) (γ : k) (b : kˣ)
    (hrel : g₁.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) = Polynomial.C (b.1 ^ 2) * g₀)
    (hscheme_eq : (smoothHyperellipticCurve h2 g₁ hg₁_mon hg₁_sep hg₁_deg).toScheme =
      (smoothHyperellipticCurve h2 g₂ hg₂_mon hg₂_sep hg₂_deg).toScheme)
    (P₁ : PrimeSpectrum (QuadExt (Localization.Away d₁) (algebraMap k[X] (Localization.Away d₁) g₀)))
    (P₂ : PrimeSpectrum (QuadExt (Localization.Away d₂) (algebraMap k[X] (Localization.Away d₂) g₂)))
    (hker : ∀ (p₁ p₂ : k[X]),
      (⟨algebraMap k[X] (Localization.Away d₁) (polyAffineEquiv a γ p₁),
        algebraMap k[X] (Localization.Away d₁) (Polynomial.C b.1 * polyAffineEquiv a γ p₂)⟩ :
        QuadExt (Localization.Away d₁) (algebraMap k[X] (Localization.Away d₁) g₀)) ∈ P₁.asIdeal ↔
      (⟨algebraMap k[X] (Localization.Away d₂) p₁,
        algebraMap k[X] (Localization.Away d₂) p₂⟩ :
        QuadExt (Localization.Away d₂) (algebraMap k[X] (Localization.Away d₂) g₂)) ∈ P₂.asIdeal) :
    let _ : Field (HyperCurveField g₀) := quadExtRatFuncField one_ne_zero hg₀_mon hg₀_sep hg₀_deg
    let _ : Field (HyperCurveField g₂) := quadExtRatFuncField one_ne_zero hg₂_mon hg₂_sep hg₂_deg
    let DC₀ := smoothHyperellipticGlueData g₀ hg₀_mon hg₀_sep hg₀_deg
    let DC₂ := smoothHyperellipticGlueData g₂ hg₂_mon hg₂_sep hg₂_deg
    let R₀ := HyperellipticAffineRing 1 g₀
    let S₀ := Localization.Away (algebraMap k[X] R₀ d₁)
    let _ : Algebra k S₀ := ((algebraMap R₀ S₀).comp (algebraMap k R₀)).toAlgebra
    let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] (Localization.Away d₁)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] (Localization.Away d₁) g₀)) :=
      ((algebraMap (Localization.Away d₁) _).comp (algebraMap k (Localization.Away d₁))).toAlgebra
    let R₂ := HyperellipticAffineRing 1 g₂
    let S₂ := Localization.Away (algebraMap k[X] R₂ d₂)
    let _ : Algebra k S₂ := ((algebraMap R₂ S₂).comp (algebraMap k R₂)).toAlgebra
    let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] (Localization.Away d₂)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] (Localization.Away d₂) g₂)) :=
      ((algebraMap (Localization.Away d₂) _).comp (algebraMap k (Localization.Away d₂))).toAlgebra
    let φ₀ : DC₀.A ⟨false⟩ →+* QuadExt (Localization.Away d₁) (algebraMap k[X] (Localization.Away d₁) g₀) :=
      (quadExtAwayEquiv g₀ d₁).symm.toRingHom.comp ((algebraMap R₀ S₀).comp (hyperA1Equiv g₀).symm.toRingHom)
    let φ₂ : DC₂.A ⟨false⟩ →+* QuadExt (Localization.Away d₂) (algebraMap k[X] (Localization.Away d₂) g₂) :=
      (quadExtAwayEquiv g₂ d₂).symm.toRingHom.comp ((algebraMap R₂ S₂).comp (hyperA1Equiv g₂).symm.toRingHom)
    ((smoothHyperellipticCurveIsoOfAffine h2 hg₁_mon hg₁_sep hg₁_deg hg₀_mon hg₀_sep hg₀_deg a γ b hrel).hom ≫
      eqToHom hscheme_eq).base ((Spec.map (CommRingCat.ofHom φ₀) ≫ DC₀.ι ⟨false⟩).base P₁) =
      (Spec.map (CommRingCat.ofHom φ₂) ≫ DC₂.ι ⟨false⟩).base P₂ := by
  subst hg
  intro _ _ DC₀ DC₂ R₀ S₀ _ _ _ R₂ S₂ _ _ _ φ₀ φ₂
  let φ_aff : DC₂.A ⟨false⟩ →+* DC₀.A ⟨false⟩ :=
    { toFun := fun z => ⟨hyperFieldAffineEquiv a γ b hrel z.1, ratAffineEquiv_mem_p1A1Ring a γ z.2.1,
        mul_mem ((p1A1Ring k).algebraMap_mem b.1) (ratAffineEquiv_mem_p1A1Ring a γ z.2.2)⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let ψ : DC₂.A ⟨false⟩ →+* QuadExt (Localization.Away d₁) (algebraMap k[X] (Localization.Away d₁) g₀) :=
    φ₀.comp φ_aff
  have hcomp_id : (smoothHyperellipticCurveIsoOfAffine h2 hg₁_mon hg₁_sep hg₁_deg hg₀_mon hg₀_sep hg₀_deg a γ b hrel).hom ≫
      eqToHom hscheme_eq =
      (smoothHyperellipticCurveIsoOfAffine h2 hg₁_mon hg₁_sep hg₁_deg hg₀_mon hg₀_sep hg₀_deg a γ b hrel).hom :=
    (congrArg ((smoothHyperellipticCurveIsoOfAffine h2 hg₁_mon hg₁_sep hg₁_deg hg₀_mon hg₀_sep hg₀_deg a γ b hrel).hom ≫ ·)
      (eqToHom_refl _ _)).trans (Category.comp_id _)
  have hhom : (Spec.map (CommRingCat.ofHom φ₀) ≫ DC₀.ι ⟨false⟩) ≫
      ((smoothHyperellipticCurveIsoOfAffine h2 hg₁_mon hg₁_sep hg₁_deg hg₀_mon hg₀_sep hg₀_deg a γ b hrel).hom ≫
        eqToHom hscheme_eq) =
      Spec.map (CommRingCat.ofHom ψ) ≫ DC₂.ι ⟨false⟩ := by
    refine (congrArg ((Spec.map (CommRingCat.ofHom φ₀) ≫ DC₀.ι ⟨false⟩) ≫ ·) hcomp_id).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Spec.map (CommRingCat.ofHom φ₀) ≫ ·)
      (ι_false_smoothHyperellipticGlueHomOfAffine hg₁_mon hg₁_sep hg₁_deg hg₀_mon hg₀_sep hg₀_deg a γ b hrel)).trans ?_
    exact spec_map_comp_eq_of_apply (DC₂.ι ⟨false⟩) φ_aff φ₀ ψ fun _ => rfl
  refine scheme_comp_base_eq_of_hom hhom ?_
  apply PrimeSpectrum.ext; ext z
  have hL := quadExtAwayEquiv_symm_hyperA1Equiv_symm g₀ d₁
    ⟨hyperFieldAffineEquiv a γ b hrel z.1,
      ratAffineEquiv_mem_p1A1Ring a γ z.2.1,
      mul_mem ((p1A1Ring k).algebraMap_mem b.1) (ratAffineEquiv_mem_p1A1Ring a γ z.2.2)⟩
  have hR := quadExtAwayEquiv_symm_hyperA1Equiv_symm g₁ d₂ z
  refine (iff_of_eq (congrArg (· ∈ P₁.asIdeal) hL)).trans
    (Iff.trans ?_ (iff_of_eq (congrArg (· ∈ P₂.asIdeal) hR)).symm)
  have h1 : (polyEquivP1A1Ring k).symm ⟨(hyperFieldAffineEquiv a γ b hrel z.1).fst,
      ratAffineEquiv_mem_p1A1Ring a γ z.2.1⟩ =
      polyAffineEquiv a γ ((polyEquivP1A1Ring k).symm ⟨z.1.fst, z.2.1⟩) :=
    polyEquivP1A1Ring_symm_ratAffineEquiv a γ ⟨z.1.fst, z.2.1⟩
  have h2_snd : (polyEquivP1A1Ring k).symm ⟨(hyperFieldAffineEquiv a γ b hrel z.1).snd,
      mul_mem ((p1A1Ring k).algebraMap_mem b.1) (ratAffineEquiv_mem_p1A1Ring a γ z.2.2)⟩ =
      Polynomial.C b.1 * polyAffineEquiv a γ ((polyEquivP1A1Ring k).symm ⟨z.1.snd, z.2.2⟩) := by
    apply (polyEquivP1A1Ring k).injective
    rw [AlgEquiv.apply_symm_apply, map_mul, ← Polynomial.algebraMap_eq, AlgEquiv.commutes]
    apply Subtype.ext
    change ratC b.1 * ratAffineEquiv k a γ z.1.snd =
      ratC b.1 * ((polyEquivP1A1Ring k (polyAffineEquiv a γ ((polyEquivP1A1Ring k).symm ⟨z.1.snd, z.2.2⟩)) :
        p1A1Ring k) : RatFunc k)
    congr 1
    rw [polyEquivP1A1Ring_coe_eq, ← ratAffineEquiv_algebraMap, ← polyEquivP1A1Ring_coe_eq,
      AlgEquiv.apply_symm_apply]
  rw [h1, h2_snd]
  exact hker ((polyEquivP1A1Ring k).symm ⟨z.1.fst, z.2.1⟩) ((polyEquivP1A1Ring k).symm ⟨z.1.snd, z.2.2⟩)

private lemma p1_eqToHom_affine_base_eq {k : Type u} [Field k] {d₁ d₂ : k[X]}
    (a : kˣ) (γ : k)
    (hscheme_eq : (projectiveLine k).toScheme = (projectiveLine k).toScheme)
    (P₁ : PrimeSpectrum (Localization.Away d₁))
    (P₂ : PrimeSpectrum (Localization.Away d₂))
    (hker : ∀ p : k[X],
      algebraMap k[X] (Localization.Away d₁) (polyAffineEquiv a γ p) ∈ P₁.asIdeal ↔
      algebraMap k[X] (Localization.Away d₂) p ∈ P₂.asIdeal) :
    let P1 := p1GlueData k
    let φ₁ : P1.A ⟨false⟩ →+* Localization.Away d₁ :=
      (algebraMap k[X] (Localization.Away d₁)).comp (polyEquivP1A1Ring k).symm.toRingHom
    let φ₂ : P1.A ⟨false⟩ →+* Localization.Away d₂ :=
      (algebraMap k[X] (Localization.Away d₂)).comp (polyEquivP1A1Ring k).symm.toRingHom
    ((p1AffineIso k a γ).hom ≫ eqToHom hscheme_eq).base
        ((Spec.map (CommRingCat.ofHom φ₁) ≫ P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom).base P₁) =
      (Spec.map (CommRingCat.ofHom φ₂) ≫ P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom).base P₂ := by
  intro P1 φ₁ φ₂
  let ψ : P1.A ⟨false⟩ →+* Localization.Away d₁ := φ₁.comp (p1A1AffineHom k a γ)
  have hcomp_id : (p1AffineIso k a γ).hom ≫ eqToHom hscheme_eq = (p1AffineIso k a γ).hom :=
    (congrArg ((p1AffineIso k a γ).hom ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)
  have hhom : (Spec.map (CommRingCat.ofHom φ₁) ≫ P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom) ≫
      ((p1AffineIso k a γ).hom ≫ eqToHom hscheme_eq) =
      Spec.map (CommRingCat.ofHom ψ) ≫ P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom := by
    refine (congrArg ((Spec.map (CommRingCat.ofHom φ₁) ≫ P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom) ≫ ·) hcomp_id).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Spec.map (CommRingCat.ofHom φ₁) ≫ ·) (p1Glue_ι_false_p1AffineIso a γ)).trans ?_
    exact spec_map_comp_eq_of_apply (P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom)
      (p1A1AffineHom k a γ) φ₁ ψ fun _ => rfl
  refine scheme_comp_base_eq_of_hom hhom ?_
  apply PrimeSpectrum.ext; ext z
  change algebraMap k[X] (Localization.Away d₁)
      ((polyEquivP1A1Ring k).symm ⟨ratAffineEquiv k a γ z.1, ratAffineEquiv_mem_p1A1Ring a γ z.2⟩) ∈ P₁.asIdeal ↔
    algebraMap k[X] (Localization.Away d₂) ((polyEquivP1A1Ring k).symm z) ∈ P₂.asIdeal
  rw [polyEquivP1A1Ring_symm_ratAffineEquiv a γ z]
  exact hker ((polyEquivP1A1Ring k).symm z)

private lemma eqToHom_comp_family {α : Type*} {F : α → Scheme.{u}} {Y : Scheme.{u}}
    (G : ∀ a, F a ⟶ Y) {a₁ a₂ : α} (h : a₁ = a₂) :
    eqToHom (congrArg F h) ≫ G a₂ = G a₁ := by
  subst h; exact Category.id_comp _

private lemma clusterCompIso_base_transport {V : Type*} {F : V → Scheme.{u}}
    (smulV : V → V) (iso : ∀ v, F v ⟶ F (smulV v))
    {v₁ v₁' v₂ v₂' : V} (hv₁ : v₁ = v₁') (hv₂ : v₂ = v₂')
    (hsm : smulV v₁ = v₂) (hsm' : smulV v₁' = v₂')
    {y₁ : F v₁} {y₁' : F v₁'} {y₂ : F v₂} {y₂' : F v₂'}
    (hy₁ : y₁ = (eqToHom (congrArg F hv₁.symm)).base y₁')
    (hy₂ : y₂ = (eqToHom (congrArg F hv₂.symm)).base y₂')
    (hmain : (iso v₁' ≫ eqToHom (congrArg F hsm')).base y₁' = y₂') :
    (iso v₁ ≫ eqToHom (congrArg F hsm)).base y₁ = y₂ := by
  subst hv₁; subst hv₂
  rw [hy₁, hy₂]
  simp only [eqToHom_refl, Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.id_apply]
  exact hmain

private def boolProdProj {k : Type*} [CommSemiring k] (b : Bool) : k × k →ₐ[k] k :=
  match b with | false => AlgHom.fst k k k | true => AlgHom.snd k k k

private lemma boolProdProj_surjective {k : Type*} [CommSemiring k] (b : Bool) :
    Function.Surjective (boolProdProj (k := k) b) := by
  cases b
  · exact Prod.fst_surjective
  · exact Prod.snd_surjective

private lemma clusterEdgeSrc_ne_dst_cluster {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {L : IntermediateField K (NormedAlgCl K)}
    (f : K[X]) (e0 : ClusterEdge L f) :
    (vertexCluster f (clusterEdgeSrc L f e0)).1 ≠ (vertexCluster f (clusterEdgeDst L f e0)).1 := by
  rcases e0 with t | ⟨t, b⟩
  · have hlt := Finset.card_lt_card (isChildCluster_clusterParent t.1.2.1 t.2.1).2.2.1
    have hv1 : (vertexCluster f (clusterEdgeSrc L f (Sum.inl t))).1 = t.1.1 := by
      dsimp [clusterEdgeSrc, clusterVertexOfProper]; split_ifs <;> rfl
    have hv2 : (vertexCluster f (clusterEdgeDst L f (Sum.inl t))).1 = clusterParent (polyRootSetIn L f) t.1.1 := by
      dsimp [clusterEdgeDst, clusterVertexOfProper]; split_ifs <;> rfl
    rw [hv1, hv2]; exact fun heq => ne_of_lt hlt (congrArg Finset.card heq)
  · have hlt := Finset.card_lt_card (isChildCluster_clusterParent t.1.2.1 t.2.1).2.2.1
    have hv1 : (vertexCluster f (clusterEdgeSrc L f (Sum.inr (t, b)))).1 = t.1.1 := by
      dsimp [clusterEdgeSrc, clusterVertexOfProper]; split_ifs <;> rfl
    have hv2 : (vertexCluster f (clusterEdgeDst L f (Sum.inr (t, b)))).1 = clusterParent (polyRootSetIn L f) t.1.1 := by
      dsimp [clusterEdgeDst, clusterVertexOfProper]; split_ifs <;> rfl
    rw [hv1, hv2]; exact fun heq => ne_of_lt hlt (congrArg Finset.card heq)

end AbstractSpecialFibreHelpers

section SemistableSpecialFibre

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 1: Nodal Slope Transformation Under `G₀(L/K)` -/

private lemma anParentUnitPoly_eval_inertia (σ : inertiaSubgroup p K L)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (anParentUnitPoly ϖ hϖ f ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2⟩).eval
        (childCenterBar ϖ hϖ f (parentProper f ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2⟩)
          (properClusterAction σ.1 t.1).1) =
      (inertiaScaleA ϖ hϖ f σ (parentProper f t)).1 ^
          (∑ w ∈ (properChildren f (parentProper f t)).erase t.1.1, w.card / 2) *
        (anParentUnitPoly ϖ hϖ f t).eval (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) := by
  let s := parentProper f t
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } :=
    ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2⟩
  let s' := parentProper f t'
  change (anParentUnitPoly ϖ hϖ f t').eval (childCenterBar ϖ hϖ f s' t'.1.1) =
    (inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ (properChildren f s).erase t.1.1, w.card / 2) *
      (anParentUnitPoly ϖ hϖ f t).eval (childCenterBar ϖ hϖ f s t.1.1)
  have hs'_eq : s' = properClusterAction σ.1 s := Subtype.ext (clusterParent_image_galois L f σ.1 t.1.2.1 t.2)
  have hch_t : IsChildCluster (polyRootSetIn L f) s.1 t.1.1 := isChildCluster_clusterParent t.1.2.1 t.2
  have hinj : ∀ w₁ w₂ : Finset L, w₁.image σ.1 = w₂.image σ.1 → w₁ = w₂ := fun w₁ w₂ h => by
    ext x
    have hmem : σ.1 x ∈ w₁.image σ.1 ↔ σ.1 x ∈ w₂.image σ.1 := by rw [h]
    simp only [Finset.mem_image] at hmem
    exact ⟨fun hx => by obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨x, hx, rfl⟩; exact σ.1.injective hyx ▸ hy,
      fun hx => by obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨x, hx, rfl⟩; exact σ.1.injective hyx ▸ hy⟩
  have himg : ((properChildren f s).erase t.1.1).image (fun w => w.image σ.1) = (properChildren f s').erase t'.1.1 := by
    ext u; simp only [Finset.mem_image, Finset.mem_erase, properChildren, Finset.mem_filter, clusterChildren, Finset.mem_powerset]
    constructor
    · rintro ⟨w, ⟨hne, ⟨_, hw⟩, h2⟩, rfl⟩
      have hw' := (isChildCluster_image_galois_iff L f σ.1).mpr hw
      exact ⟨fun heq => hne (hinj w t.1.1 heq), ⟨hw'.2.1.1, by rw [hs'_eq]; exact hw'⟩,
        by rw [Finset.card_image_of_injective _ σ.1.injective]; exact h2⟩
    · rintro ⟨hne, ⟨_, hu⟩, h2⟩
      let w := u.image σ.1.symm
      have hweq : w.image σ.1 = u := by
        ext x; simp only [w, Finset.mem_image]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hx⟩ => by rw [← hx, AlgEquiv.apply_symm_apply]; exact hz,
          fun hx => ⟨σ.1.symm x, ⟨x, hx, rfl⟩, AlgEquiv.apply_symm_apply _ _⟩⟩
      have hu' : IsChildCluster (polyRootSetIn L f) (s.1.image σ.1) (w.image σ.1) := by
        have hs'1 : s'.1 = s.1.image σ.1 := congrArg Subtype.val hs'_eq
        rw [← hs'1, hweq]; exact hu
      have hw := (isChildCluster_image_galois_iff L f σ.1).mp hu'
      exact ⟨w, ⟨fun heq => hne (by rw [← hweq, heq]; rfl), ⟨hw.2.1.1, hw⟩,
        by rw [← hweq, Finset.card_image_of_injective _ σ.1.injective] at h2; exact h2⟩, hweq⟩
  dsimp only [anParentUnitPoly]
  rw [Polynomial.eval_prod, Polynomial.eval_prod, ← himg, Finset.prod_image (fun w₁ _ w₂ _ h => hinj w₁ w₂ h),
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hwc : IsChildCluster (polyRootSetIn L f) s.1 w :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1).2
  rw [Finset.card_image_of_injective _ σ.1.injective, Polynomial.eval_pow, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_C, ← mul_pow]
  congr 1
  have hs'_par : parentProper f t' = properClusterAction σ.1 s := hs'_eq
  have ht'_val : t'.1.1 = t.1.1.image σ.1 := rfl
  change childCenterBar ϖ hϖ f s' t'.1.1 - childCenterBar ϖ hϖ f (parentProper f t') (w.image σ.1) =
    (inertiaScaleA ϖ hϖ f σ s).1 * (childCenterBar ϖ hϖ f s t.1.1 - childCenterBar ϖ hϖ f s w)
  rw [hs'_eq, hs'_par, ht'_val, ← childCenterBar_inertia_map ϖ hϖ f σ s hch_t,
    ← childCenterBar_inertia_map ϖ hϖ f σ s hwc]
  ring

private lemma anScaleBar_mul_beta_inertia (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t *
        ((if inertiaSign S σ (parentProper f t) then (-1 : residueAlgCl L) else 1) *
          ((inertiaUnitBar ϖ hϖ σ) ^
            ((clusterDepth ϖ hϖ f (parentProper f t) / 2) * ((parentProper f t).1.card : ℤ))).1) =
      anScaleBar (p := p) ϖ hϖ f hp hc S heven_d
          ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2⟩ *
        ((if inertiaSign S σ t.1 then (-1 : residueAlgCl L) else 1) *
          ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f t.1 / 2) * (t.1.1.card : ℤ))).1) *
        ((inertiaUnitBar ϖ hϖ σ) ^
          (-(((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2) * (t.1.1.card : ℤ)))).1 := by
  let s := parentProper f t
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } :=
    ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2⟩
  let H : ℤ := ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s) / 2) * (t.1.1.card : ℤ)
  change anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t *
      ((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
        ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1) =
    anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t' *
      ((if inertiaSign S σ t.1 then (-1 : residueAlgCl L) else 1) *
        ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f t.1 / 2) * (t.1.1.card : ℤ))).1) *
      ((inertiaUnitBar ϖ hϖ σ) ^ (-H)).1
  let s' := parentProper f t'
  have hs'_eq : s' = properClusterAction σ.1 s := Subtype.ext (clusterParent_image_galois L f σ.1 t.1.2.1 t.2)
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hσϖ_ne : σ⁻¹.1 (ϖ : L) ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne
  let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
  let γ' := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t').choose
  have hγ_ne : γ ≠ 0 := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hγ'_ne : γ' ≠ 0 := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t').choose_spec.1
  have hγ_lt : ‖γ / S.β s - 1‖ < 1 := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.2.2
  have hγ'_lt : ‖γ' / S.β s' - 1‖ < 1 := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t').choose_spec.2.2
  have hnorm_β : ∀ u : ProperCluster L f, ‖S.β u / σ⁻¹.1 (S.β (properClusterAction σ.1 u))‖ = 1 := fun u => by
    have h2 : ‖(2 : L)‖ = 1 := norm_two_eq_one_of_residue_charP hp
    have hr := inertiaSign_ratio_sq_lt_one hc heven S σ u
    have h1 : ‖(S.β u / σ⁻¹.1 (S.β (properClusterAction σ.1 u))) *
        (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f u / 2) * (u.1.card : ℤ))‖ = 1 := by
      rcases norm_sub_one_or_add_one_of_sq_lt_one h2 hr with h | h
      · exact norm_eq_one_of_norm_sub_lt_one norm_one h
      · have hneg1 : ∀ x : L, ‖-x - 1‖ = ‖x + 1‖ := fun x => by
          rw [show -x - 1 = -(x + 1) by ring, norm_neg]
        rw [← norm_neg]; exact norm_eq_one_of_norm_sub_lt_one norm_one (by rwa [hneg1])
    have hfac : ‖(σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f u / 2) * (u.1.card : ℤ))‖ = 1 := by
      rw [norm_zpow, norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne), one_zpow]
    rw [norm_mul, hfac, mul_one] at h1; exact h1
  have hnorm_βs : ‖S.β s / σ⁻¹.1 (S.β s')‖ = 1 := by rw [hs'_eq]; exact hnorm_β s
  have hnorm_βt : ‖S.β t.1 / σ⁻¹.1 (S.β t'.1)‖ = 1 := hnorm_β t.1
  have hβs' : resBar L ⟨S.β s / σ⁻¹.1 (S.β s'), mem_normRingOfIntegers_iff.mpr hnorm_βs.le⟩ =
      (if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
        ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1 := by
    have hsub : (⟨S.β s / σ⁻¹.1 (S.β s'), mem_normRingOfIntegers_iff.mpr hnorm_βs.le⟩ : normRingOfIntegers L) =
        ⟨S.β s / σ⁻¹.1 (S.β (properClusterAction σ.1 s)), mem_normRingOfIntegers_iff.mpr (by rw [← hs'_eq]; exact hnorm_βs.le)⟩ :=
      Subtype.ext (by change S.β s / σ⁻¹.1 (S.β s') = S.β s / σ⁻¹.1 (S.β (properClusterAction σ.1 s)); rw [hs'_eq])
    rw [hsub]; exact resBar_beta_inertia_ratio ϖ hϖ c f hp hc heven S σ s
  rw [← hβs', ← resBar_beta_inertia_ratio ϖ hϖ c f hp hc heven S σ t.1]
  have ha'_gal : anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t' =
      resBar L ⟨σ⁻¹.1 (anScaleRatio (p := p) ϖ hϖ f hp S t'), mem_normRingOfIntegers_iff.mpr
        (by rw [galois_norm_eq, norm_anScaleRatio_eq_one (p := p) ϖ hϖ f hp hc S heven_d t'])⟩ :=
    (resBar_galRingEquiv_inertia σ⁻¹ _).symm
  let rγ : normRingOfIntegers L := ⟨γ / S.β s, mem_normRingOfIntegers_iff.mpr (norm_eq_one_of_norm_sub_lt_one norm_one hγ_lt).le⟩
  let rγ' : normRingOfIntegers L := ⟨σ⁻¹.1 (γ' / S.β s'),
    mem_normRingOfIntegers_iff.mpr (by rw [galois_norm_eq]; exact (norm_eq_one_of_norm_sub_lt_one norm_one hγ'_lt).le)⟩
  have hrγ : resBar L rγ = 1 := by rw [← map_one (resBar L), resBar_eq_iff]; exact hγ_lt
  have hrγ' : resBar L rγ' = 1 := by
    rw [← map_one (resBar L), resBar_eq_iff]; change ‖σ⁻¹.1 (γ' / S.β s') - 1‖ < 1
    rw [← map_one σ⁻¹.1, ← map_sub, galois_norm_eq]; exact hγ'_lt
  let aL : normRingOfIntegers L := ⟨anScaleRatio (p := p) ϖ hϖ f hp S t,
    mem_normRingOfIntegers_iff.mpr (norm_anScaleRatio_eq_one (p := p) ϖ hϖ f hp hc S heven_d t).le⟩
  let bS : normRingOfIntegers L := ⟨S.β s / σ⁻¹.1 (S.β s'), mem_normRingOfIntegers_iff.mpr hnorm_βs.le⟩
  let aR : normRingOfIntegers L := ⟨σ⁻¹.1 (anScaleRatio (p := p) ϖ hϖ f hp S t'), mem_normRingOfIntegers_iff.mpr
    (by rw [galois_norm_eq, norm_anScaleRatio_eq_one (p := p) ϖ hϖ f hp hc S heven_d t'])⟩
  let bT : normRingOfIntegers L := ⟨S.β t.1 / σ⁻¹.1 (S.β t'.1), mem_normRingOfIntegers_iff.mpr hnorm_βt.le⟩
  let uH : normRingOfIntegers L := ⟨((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ (-H), mem_normRingOfIntegers_iff.mpr
    (by rw [norm_zpow, norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne), one_zpow])⟩
  have hLHS_res : anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t * resBar L bS = resBar L (aL * bS * rγ) := by
    have haL : anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t = resBar L aL := rfl
    rw [haL, map_mul, map_mul, hrγ, mul_one]
  have hRHS_res : anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t' * resBar L bT *
      ((inertiaUnitBar ϖ hϖ σ) ^ (-H)).1 = resBar L (aR * bT * uH * rγ') := by
    rw [ha'_gal, inertiaUnitBar_zpow_val, map_mul, map_mul, map_mul, hrγ', mul_one]
  rw [hLHS_res, hRHS_res]; congr 1; apply Subtype.ext
  change anScaleRatio (p := p) ϖ hϖ f hp S t * (S.β s / σ⁻¹.1 (S.β s')) * (γ / S.β s) =
    σ⁻¹.1 (anScaleRatio (p := p) ϖ hϖ f hp S t') * (S.β t.1 / σ⁻¹.1 (S.β t'.1)) *
      ((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ (-H) * σ⁻¹.1 (γ' / S.β s')
  have ht'_card : t'.1.1.card = t.1.1.card := Finset.card_image_of_injective _ σ.1.injective
  have hdt' : clusterDepth ϖ hϖ f t'.1 = clusterDepth ϖ hϖ f t.1 := clusterDepth_galois ϖ hϖ f σ.1 t.1
  have hds' : clusterDepth ϖ hϖ f s' = clusterDepth ϖ hϖ f s := by rw [hs'_eq]; exact clusterDepth_galois ϖ hϖ f σ.1 s
  have hexp' : -((clusterDepth ϖ hϖ f t'.1 - clusterDepth ϖ hϖ f s') / 2) * (t'.1.1.card : ℤ) = -H := by
    dsimp only [H]; rw [ht'_card, hdt', hds', neg_mul]
  have haL_eq : anScaleRatio (p := p) ϖ hϖ f hp S t = S.β t.1 * (ϖ : L) ^ (-H) / γ :=
    congrArg (fun e => S.β t.1 * (ϖ : L) ^ e / γ) (neg_mul _ _)
  have haR_eq : anScaleRatio (p := p) ϖ hϖ f hp S t' = S.β t'.1 * (ϖ : L) ^ (-H) / γ' :=
    congrArg (fun e => S.β t'.1 * (ϖ : L) ^ e / γ') hexp'
  rw [haL_eq, haR_eq, map_div₀, map_div₀, map_mul, map_zpow₀, zpow_neg, zpow_neg, zpow_neg, div_zpow, inv_div]
  have hne1 : (ϖ : L) ^ H ≠ 0 := zpow_ne_zero H hϖ_ne
  have hne2 : (σ⁻¹.1 (ϖ : L)) ^ H ≠ 0 := zpow_ne_zero H hσϖ_ne
  have hne_βs' : σ⁻¹.1 (S.β s') ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr (S.β_ne s')
  have hne_βt' : σ⁻¹.1 (S.β t'.1) ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr (S.β_ne t'.1)
  have hne_γ' : σ⁻¹.1 γ' ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hγ'_ne
  field_simp [hγ_ne, hne_γ', S.β_ne s, hne_βs', hne_βt', hne1, hne2]

private lemma anScaleBar_inertia_ratio (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (ht_ev : Even t.1.1.card) :
    (inertiaScaleB ϖ hϖ f S σ (parentProper f t)).1 *
        (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t *
          ((anParentUnitPoly ϖ hϖ f t).eval (childCenterBar ϖ hϖ f (parentProper f t) t.1.1))⁻¹) =
      (if inertiaSign S σ t.1 then (-1 : residueAlgCl L) else 1) *
        (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d
            ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2⟩ *
          ((anParentUnitPoly ϖ hϖ f ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2⟩).eval
            (childCenterBar ϖ hϖ f (parentProper f ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2⟩)
              (properClusterAction σ.1 t.1).1))⁻¹) := by
  let s := parentProper f t
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } :=
    ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2⟩
  let s' := parentProper f t'
  let H : ℤ := ((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s) / 2) * (t.1.1.card : ℤ)
  have hres_a_mul : anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t *
      ((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
        ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1) =
    anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t' *
      ((if inertiaSign S σ t.1 then (-1 : residueAlgCl L) else 1) *
        ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f t.1 / 2) * (t.1.1.card : ℤ))).1) *
      ((inertiaUnitBar ϖ hϖ σ) ^ (-H)).1 :=
    anScaleBar_mul_beta_inertia ϖ hϖ c f hp hc heven heven_d S σ t
  have heval : (anParentUnitPoly ϖ hϖ f t').eval (childCenterBar ϖ hϖ f s' t'.1.1) =
      (inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ (properChildren f s).erase t.1.1, w.card / 2) *
        (anParentUnitPoly ϖ hϖ f t).eval (childCenterBar ϖ hϖ f s t.1.1) :=
    anParentUnitPoly_eval_inertia ϖ hϖ f σ t
  change (inertiaScaleB ϖ hϖ f S σ s).1 *
      (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t *
        ((anParentUnitPoly ϖ hϖ f t).eval (childCenterBar ϖ hϖ f s t.1.1))⁻¹) =
    (if inertiaSign S σ t.1 then (-1 : residueAlgCl L) else 1) *
      (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t' *
        ((anParentUnitPoly ϖ hϖ f t').eval (childCenterBar ϖ hϖ f s' t'.1.1))⁻¹)
  rw [heval, mul_inv]
  have hcard_s : (s.1.card : ℤ) = ((compPoly ϖ hϖ f s).natDegree : ℤ) +
      2 * ((∑ w ∈ (properChildren f s).erase t.1.1, w.card / 2 : ℕ) + (t.1.1.card / 2 : ℕ)) := by
    have h1 := halfDegCeil_compPoly_add_sum_half_card ϖ hϖ f s
    have hmod := compPoly_natDegree_mod_two ϖ hϖ f s
    have ht_mem : t.1.1 ∈ properChildren f s := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t.1.2.1.1, isChildCluster_clusterParent t.1.2.1 t.2⟩, t.1.2.2⟩
    have hsum := Finset.add_sum_erase (properChildren f s) (fun w => w.card / 2) ht_mem
    dsimp only [halfDegCeil] at h1; omega
  obtain ⟨ds2, hds2⟩ := heven_d s
  have hds_half : clusterDepth ϖ hϖ f s / 2 = ds2 := by omega
  have hdt_ev : 2 * (clusterDepth ϖ hϖ f t.1 / 2) = clusterDepth ϖ hϖ f t.1 := by obtain ⟨m, hm⟩ := heven_d t.1; omega
  have hdiff_ev : (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f s) / 2 =
      clusterDepth ϖ hϖ f t.1 / 2 - clusterDepth ϖ hϖ f s / 2 := by omega
  have ht_2k : (t.1.1.card : ℤ) = 2 * ((t.1.1.card / 2 : ℕ) : ℤ) := by obtain ⟨m, hm⟩ := ht_ev; omega
  have hu_rhs : ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f t.1 / 2) * (t.1.1.card : ℤ))).1 *
      ((inertiaUnitBar ϖ hϖ σ) ^ (-H)).1 =
      ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (t.1.1.card : ℤ))).1 := by
    simp only [Units.val_zpow_eq_zpow_val, ← zpow_add₀ (Units.ne_zero _)]
    congr 1; dsimp only [H]; rw [hdiff_ev]; ring
  have hu_lhs : ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * ((compPoly ϖ hϖ f s).natDegree : ℤ))).1 *
      ((inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ (properChildren f s).erase t.1.1, w.card / 2)) *
      ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (t.1.1.card : ℤ))).1 =
      ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1 := by
    dsimp only [inertiaScaleA]
    simp only [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (Units.ne_zero _)]
    congr 1; rw [hcard_s, ht_2k, hds_half, hds2]; ring
  have hkey : ((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
      ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * ((compPoly ϖ hϖ f s).natDegree : ℤ))).1) *
      anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t *
      ((inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ (properChildren f s).erase t.1.1, w.card / 2)) =
      (if inertiaSign S σ t.1 then (-1 : residueAlgCl L) else 1) * anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t' := by
    apply mul_right_cancel₀ (Units.ne_zero ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (t.1.1.card : ℤ))))
    calc _ = anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t * ((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
            (((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * ((compPoly ϖ hϖ f s).natDegree : ℤ))).1 *
              ((inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ (properChildren f s).erase t.1.1, w.card / 2)) *
              ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (t.1.1.card : ℤ))).1)) := by ring
      _ = anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t * ((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
            ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1) := by rw [hu_lhs]
      _ = anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t' * ((if inertiaSign S σ t.1 then (-1 : residueAlgCl L) else 1) *
            ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f t.1 / 2) * (t.1.1.card : ℤ))).1) *
          ((inertiaUnitBar ϖ hϖ σ) ^ (-H)).1 := hres_a_mul
      _ = (if inertiaSign S σ t.1 then (-1 : residueAlgCl L) else 1) * anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t' *
            (((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f t.1 / 2) * (t.1.1.card : ℤ))).1 *
              ((inertiaUnitBar ϖ hϖ σ) ^ (-H)).1) := by ring
      _ = _ := by rw [hu_rhs]
  dsimp only [inertiaScaleB]; rw [Units.val_mul]
  have hsign_eq : (if inertiaSign S σ s then (-1 : (residueAlgCl L)ˣ) else 1).1 =
      (if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) := by cases inertiaSign S σ s <;> rfl
  have ha_ne : (inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ (properChildren f s).erase t.1.1, w.card / 2) ≠ 0 :=
    pow_ne_zero _ (Units.ne_zero _)
  rw [hsign_eq]
  calc _ = (((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
          ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * ((compPoly ϖ hϖ f s).natDegree : ℤ))).1) *
          anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t *
          ((inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ (properChildren f s).erase t.1.1, w.card / 2))) *
          ((inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ (properChildren f s).erase t.1.1, w.card / 2))⁻¹ *
          ((anParentUnitPoly ϖ hϖ f t).eval (childCenterBar ϖ hϖ f s t.1.1))⁻¹ := by
        rw [mul_assoc _ _ ((inertiaScaleA ϖ hϖ f σ s).1 ^ _)⁻¹, mul_inv_cancel₀ ha_ne, mul_one]; ring
    _ = _ := by rw [hkey]; ring

/-! ## Section 2: Destination Equivariance `clusterCompIso_p_dst`, `nodeIso_smul`, and `wild_branch_pres` -/

private lemma evAnEvenParent_ker_iff (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (b0 : Bool) (t1 : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (hev1 : Even t1.1.1.card) (q₁ q₂ : (residueAlgCl L)[X]) :
    (⟨algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t1)) q₁,
      algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t1)) q₂⟩ :
      QuadExt (Localization.Away (denomAnUxBar ϖ hϖ f t1))
        (algebraMap (residueAlgCl L)[X] _ (compPoly ϖ hϖ f (parentProper f t1)))) ∈
      RingHom.ker (((match b0 with
        | false => AlgHom.fst (residueAlgCl L) (residueAlgCl L) (residueAlgCl L)
        | true => AlgHom.snd (residueAlgCl L) (residueAlgCl L) (residueAlgCl L)).comp
          (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t1 hev1)).toRingHom) ↔
    (if b0 then
      q₁.eval (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1) -
        (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t1 *
          ((anParentUnitPoly ϖ hϖ f t1).eval (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1))⁻¹) *
        q₂.eval (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1) = 0
    else
      q₁.eval (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1) +
        (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t1 *
          ((anParentUnitPoly ϖ hϖ f t1).eval (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1))⁻¹) *
        q₂.eval (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1) = 0) := by
  have hU : (denomAnUxBar ϖ hϖ f t1).eval (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1) ≠ 0 :=
    coverAnEven_hU ϖ hϖ f t1
  cases b0
  · change evalLocAt (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1) hU (algebraMap _ _ q₁) +
        (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t1 *
          ((anParentUnitPoly ϖ hϖ f t1).eval (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1))⁻¹) *
        evalLocAt (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1) hU (algebraMap _ _ q₂) = 0 ↔ _
    rw [evalLocAt_algebraMap, evalLocAt_algebraMap, ite_eq_right Bool.false_ne_true]
  · change evalLocAt (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1) hU (algebraMap _ _ q₁) -
        (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t1 *
          ((anParentUnitPoly ϖ hϖ f t1).eval (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1))⁻¹) *
        evalLocAt (childCenterBar ϖ hϖ f (parentProper f t1) t1.1.1) hU (algebraMap _ _ q₂) = 0 ↔ _
    rw [evalLocAt_algebraMap, evalLocAt_algebraMap, ite_eq_left rfl]

private lemma clusterCompIso_p_dst_odd (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Odd t.1.card }) :
    ((clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeDst L f (Sum.inl t))).hom ≫
      eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
        (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ (Sum.inl t)).symm)).base
      (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inl t)) =
      clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2
        ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ (Sum.inl t)) := by
  let t0 : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
  let t0' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } :=
    ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1⟩
  have ht'_odd : Odd t0'.1.1.card := by
    change Odd (t.1.1.image σ.1).card; rw [Finset.card_image_of_injective _ σ.1.injective]; exact t.2.2
  let s := parentProper f t0
  let s' := parentProper f t0'
  have hs'_eq : s' = properClusterAction σ.1 s := Subtype.ext (clusterParent_image_galois L f σ.1 t.1.2.1 t.2.1)
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2.1
  have hα_map : (inertiaScaleA ϖ hϖ f σ s).1 * childCenterBar ϖ hϖ f s t0.1.1 + inertiaShiftGamma ϖ hϖ f σ s =
      childCenterBar ϖ hϖ f s' t0'.1.1 := by rw [hs'_eq]; exact childCenterBar_inertia_map ϖ hϖ f σ s hch_t
  have hnot : ¬ IsUberEven (polyRootSetIn L f) s.1 := fun h => (Nat.not_even_iff_odd.mpr t.2.2) (h.2 t.1.1 hch_t)
  have hnot' : ¬ IsUberEven (polyRootSetIn L f) s'.1 := fun h =>
    (Nat.not_even_iff_odd.mpr ht'_odd) (h.2 t0'.1.1 (isChildCluster_clusterParent t0'.1.2.1 t0'.2))
  let s_nu : NonUberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hnot⟩
  let s_img : NonUberEvenCluster L f := ⟨s.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s.2.1,
    by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2.2,
    fun h => hnot ((isUberEven_image_galois_iff L f σ.1).mp h)⟩
  let s'_nu : NonUberEvenCluster L f := ⟨s'.1, s'.2.1, s'.2.2, hnot'⟩
  let v₁' : ClusterVertex L f := Sum.inl s_nu
  let v₂' : ClusterVertex L f := Sum.inl s'_nu
  have hv₁ : clusterEdgeDst L f (Sum.inl t) = v₁' := by
    change clusterVertexOfProper L f s false = v₁'; dsimp only [clusterVertexOfProper]; exact dite_eq_right hnot
  have hv₂ : clusterEdgeDst L f ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ (Sum.inl t)) = v₂' := by
    change clusterVertexOfProper L f s' false = v₂'; dsimp only [clusterVertexOfProper]; exact dite_eq_right hnot'
  have ht_mem : t0.1.1 ∈ properChildren f (vertexCluster f v₁') :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t.1.2.1.1, hch_t⟩, t.1.2.2⟩
  have ht_mem' : t0'.1.1 ∈ properChildren f (vertexCluster f v₂') :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t0'.1.2.1.1,
      isChildCluster_clusterParent t0'.1.2.1 t0'.2⟩, t0'.1.2.2⟩
  let P₁ : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v₁' (some (some ⟨t0, ht_mem⟩))) :=
    ⟨RingHom.ker (evAnOddParent ϖ hϖ f t0 t.2.2).toRingHom,
      (RingHom.ker_isMaximal_of_surjective _ (evAnOddParent_surjective ϖ hϖ f t0 t.2.2)).isPrime⟩
  let P₂ : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v₂' (some (some ⟨t0', ht_mem'⟩))) :=
    ⟨RingHom.ker (evAnOddParent ϖ hϖ f t0' ht'_odd).toRingHom,
      (RingHom.ker_isMaximal_of_surjective _ (evAnOddParent_surjective ϖ hϖ f t0' ht'_odd)).isPrime⟩
  have hsm' : (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v₁' = v₂' := by
    rw [← hv₁, ← hv₂]; exact (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ (Sum.inl t)).symm
  refine clusterCompIso_base_transport (F := fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
    (fun v => (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)
    (fun v => (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ v).hom)
    hv₁ hv₂ (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ (Sum.inl t)).symm hsm'
    (y₁' := (compChartOpen ϖ hϖ f hp hR2 v₁' (some (some ⟨t0, ht_mem⟩))).base P₁)
    (y₂' := (compChartOpen ϖ hϖ f hp hR2 v₂' (some (some ⟨t0', ht_mem'⟩))).base P₂) rfl rfl ?_
  refine smoothHyperelliptic_eqToHom_affine_base_eq (resBar_two_ne_zero (L := L) hp)
    (compPoly_monic ϖ hϖ f s) (compPoly_separable ϖ hϖ f s) (compPoly_natDegree_pos ϖ hϖ f s_nu)
    (compPoly_monic ϖ hϖ f (properClusterAction σ.1 s)) (compPoly_separable ϖ hϖ f (properClusterAction σ.1 s))
    (compPoly_natDegree_pos ϖ hϖ f s_img)
    (compPoly_monic ϖ hϖ f s') (compPoly_separable ϖ hϖ f s') (compPoly_natDegree_pos ϖ hϖ f s'_nu)
    (congrArg (compPoly ϖ hϖ f) hs'_eq.symm)
    (inertiaScaleA ϖ hϖ f σ s) (inertiaShiftGamma ϖ hϖ f σ s) (inertiaScaleB ϖ hϖ f S σ s)
    (compPoly_comp_inertia ϖ hϖ f S heven_d σ s)
    (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme) hsm') P₁ P₂ fun p₁ _ => ?_
  have hU : (denomAnUxBar ϖ hϖ f t0).eval (childCenterBar ϖ hϖ f s t0.1.1) ≠ 0 := coverAnEven_hU ϖ hϖ f t0
  have hU' : (denomAnUxBar ϖ hϖ f t0').eval (childCenterBar ϖ hϖ f s' t0'.1.1) ≠ 0 := coverAnEven_hU ϖ hϖ f t0'
  change evalLocAt (childCenterBar ϖ hϖ f s t0.1.1) hU
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t0))
        (polyAffineEquiv (inertiaScaleA ϖ hϖ f σ s) (inertiaShiftGamma ϖ hϖ f σ s) p₁)) = 0 ↔
    evalLocAt (childCenterBar ϖ hϖ f s' t0'.1.1) hU'
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t0')) p₁) = 0
  rw [evalLocAt_algebraMap, evalLocAt_algebraMap, eval_polyAffineEquiv, hα_map]

private lemma clusterCompIso_p_dst_even_uber (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Even t.1.card }) (b : Bool)
    (hub : IsUberEven (polyRootSetIn L f) (parentProper f ⟨t.1, t.2.1⟩).1) :
    ((clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeDst L f (Sum.inr (t, b)))).hom ≫
      eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
        (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ (Sum.inr (t, b))).symm)).base
      (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inr (t, b))) =
      clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2
        ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ (Sum.inr (t, b))) := by
  let t0 : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
  let t0' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } :=
    ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1⟩
  have ht'_ev : Even t0'.1.1.card := by
    change Even (t.1.1.image σ.1).card; rw [Finset.card_image_of_injective _ σ.1.injective]; exact t.2.2
  let s := parentProper f t0
  let s' := parentProper f t0'
  have hs'_eq : s' = properClusterAction σ.1 s := Subtype.ext (clusterParent_image_galois L f σ.1 t.1.2.1 t.2.1)
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2.1
  have hα_map : (inertiaScaleA ϖ hϖ f σ s).1 * childCenterBar ϖ hϖ f s t0.1.1 + inertiaShiftGamma ϖ hϖ f σ s =
      childCenterBar ϖ hϖ f s' t0'.1.1 := by rw [hs'_eq]; exact childCenterBar_inertia_map ϖ hϖ f σ s hch_t
  have hub' : IsUberEven (polyRootSetIn L f) s'.1 := by rw [hs'_eq]; exact (isUberEven_image_galois_iff L f σ.1).mpr hub
  let v₁' : ClusterVertex L f := Sum.inr (⟨s.1, s.2.1, s.2.2, hub⟩, b)
  let v₂' : ClusterVertex L f := Sum.inr (⟨s'.1, s'.2.1, s'.2.2, hub'⟩, xor (inertiaSign S σ t.1) b)
  have hv₁ : clusterEdgeDst L f (Sum.inr (t, b)) = v₁' := by
    change clusterVertexOfProper L f s b = v₁'; dsimp only [clusterVertexOfProper]; exact dite_eq_left hub
  have hv₂ : clusterEdgeDst L f ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ (Sum.inr (t, b))) = v₂' := by
    change clusterVertexOfProper L f s' (xor (inertiaSign S σ t.1) b) = v₂'
    dsimp only [clusterVertexOfProper]; exact dite_eq_left hub'
  have ht_mem : t0.1.1 ∈ properChildren f (vertexCluster f v₁') :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t.1.2.1.1, hch_t⟩, t.1.2.2⟩
  have ht_mem' : t0'.1.1 ∈ properChildren f (vertexCluster f v₂') :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t0'.1.2.1.1,
      isChildCluster_clusterParent t0'.1.2.1 t0'.2⟩, t0'.1.2.2⟩
  let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnUxBar ϖ hϖ f t0)) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t0))).comp Polynomial.C).toAlgebra
  let _ : Algebra (residueAlgCl L) (Localization.Away (denomAnUxBar ϖ hϖ f t0')) :=
    ((algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t0'))).comp Polynomial.C).toAlgebra
  have hU : (denomAnUxBar ϖ hϖ f t0).eval (childCenterBar ϖ hϖ f s t0.1.1) ≠ 0 := coverAnEven_hU ϖ hϖ f t0
  have hU' : (denomAnUxBar ϖ hϖ f t0').eval (childCenterBar ϖ hϖ f s' t0'.1.1) ≠ 0 := coverAnEven_hU ϖ hϖ f t0'
  let P₁ : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v₁' (some (some ⟨t0, ht_mem⟩))) :=
    ⟨RingHom.ker (evalLocAt (childCenterBar ϖ hϖ f s t0.1.1) hU).toRingHom,
      (RingHom.ker_isMaximal_of_surjective _ fun r => ⟨algebraMap (residueAlgCl L) _ r, AlgHom.commutes _ r⟩).isPrime⟩
  let P₂ : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v₂' (some (some ⟨t0', ht_mem'⟩))) :=
    ⟨RingHom.ker (evalLocAt (childCenterBar ϖ hϖ f s' t0'.1.1) hU').toRingHom,
      (RingHom.ker_isMaximal_of_surjective _ fun r => ⟨algebraMap (residueAlgCl L) _ r, AlgHom.commutes _ r⟩).isPrime⟩
  have hsm' : (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v₁' = v₂' := by
    rw [← hv₁, ← hv₂]; exact (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ (Sum.inr (t, b))).symm
  have hy₁ : clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inr (t, b)) =
      (eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme) hv₁.symm)).base
        ((compChartOpen ϖ hϖ f hp hR2 v₁' (some (some ⟨t0, ht_mem⟩))).base P₁) := by
    dsimp only [clusterNormPDst, compCurveCast]; rw [dite_eq_left hub]
  have hy₂ : clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2
      ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ (Sum.inr (t, b))) =
      (eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme) hv₂.symm)).base
        ((compChartOpen ϖ hϖ f hp hR2 v₂' (some (some ⟨t0', ht_mem'⟩))).base P₂) := by
    let t_smul : { u : ProperCluster L f // u.1 ≠ polyRootSetIn L f ∧ Even u.1.card } :=
      ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1, ht'_ev⟩
    have hub'_d : IsUberEven (polyRootSetIn L f) (parentProper f ⟨t_smul.1, t_smul.2.1⟩).1 := hub'
    change clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inr (t_smul, xor (inertiaSign S σ t.1) b)) = _
    dsimp only [clusterNormPDst, compCurveCast]; rw [dite_eq_left hub'_d]
  refine clusterCompIso_base_transport (F := fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
    (fun v => (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)
    (fun v => (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ v).hom)
    hv₁ hv₂ (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ (Sum.inr (t, b))).symm hsm'
    (y₁' := (compChartOpen ϖ hϖ f hp hR2 v₁' (some (some ⟨t0, ht_mem⟩))).base P₁)
    (y₂' := (compChartOpen ϖ hϖ f hp hR2 v₂' (some (some ⟨t0', ht_mem'⟩))).base P₂) hy₁ hy₂ ?_
  refine p1_eqToHom_affine_base_eq (inertiaScaleA ϖ hϖ f σ s) (inertiaShiftGamma ϖ hϖ f σ s)
    (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme) hsm') P₁ P₂ fun p => ?_
  change evalLocAt (childCenterBar ϖ hϖ f s t0.1.1) hU
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t0))
        (polyAffineEquiv (inertiaScaleA ϖ hϖ f σ s) (inertiaShiftGamma ϖ hϖ f σ s) p)) = 0 ↔
    evalLocAt (childCenterBar ϖ hϖ f s' t0'.1.1) hU'
      (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t0')) p) = 0
  rw [evalLocAt_algebraMap, evalLocAt_algebraMap, eval_polyAffineEquiv, hα_map]

private lemma bool_xor_sign_zero_iff {k : Type*} [CommRing k]
    (u b : Bool) (x y c₁ c₂ s : k) (hs : s * c₁ = (if u then (-1 : k) else 1) * c₂) :
    (if b then x - c₁ * (s * y) = 0 else x + c₁ * (s * y) = 0) ↔
      (if xor u b then x - c₂ * y = 0 else x + c₂ * y = 0) := by
  have h : c₁ * (s * y) = (if u then (-1 : k) else 1) * (c₂ * y) := by
    calc c₁ * (s * y) = (s * c₁) * y := by ring
      _ = _ := by rw [hs]; ring
  rw [h]
  cases u <;> cases b <;> simp [sub_eq_add_neg]

private lemma clusterCompIso_p_dst_even_nonUber (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Even t.1.card }) (b : Bool)
    (hub : ¬ IsUberEven (polyRootSetIn L f) (parentProper f ⟨t.1, t.2.1⟩).1) :
    ((clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeDst L f (Sum.inr (t, b)))).hom ≫
      eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
        (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ (Sum.inr (t, b))).symm)).base
      (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inr (t, b))) =
      clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2
        ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ (Sum.inr (t, b))) := by
  let t0 : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t.1, t.2.1⟩
  let t0' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } :=
    ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1⟩
  have ht'_ev : Even t0'.1.1.card := by
    change Even (t.1.1.image σ.1).card; rw [Finset.card_image_of_injective _ σ.1.injective]; exact t.2.2
  let s := parentProper f t0
  let s' := parentProper f t0'
  have hs'_eq : s' = properClusterAction σ.1 s := Subtype.ext (clusterParent_image_galois L f σ.1 t.1.2.1 t.2.1)
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2.1
  have hα_map : (inertiaScaleA ϖ hϖ f σ s).1 * childCenterBar ϖ hϖ f s t0.1.1 + inertiaShiftGamma ϖ hϖ f σ s =
      childCenterBar ϖ hϖ f s' t0'.1.1 := by rw [hs'_eq]; exact childCenterBar_inertia_map ϖ hϖ f σ s hch_t
  have hub' : ¬ IsUberEven (polyRootSetIn L f) s'.1 := fun h =>
    hub ((isUberEven_image_galois_iff L f σ.1).mp (by
      change IsUberEven (polyRootSetIn L f) (properClusterAction σ.1 s).1; rw [← hs'_eq]; exact h))
  let s_nu : NonUberEvenCluster L f := ⟨s.1, s.2.1, s.2.2, hub⟩
  let s_img : NonUberEvenCluster L f := ⟨s.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s.2.1,
    by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2.2,
    fun h => hub ((isUberEven_image_galois_iff L f σ.1).mp h)⟩
  let s'_nu : NonUberEvenCluster L f := ⟨s'.1, s'.2.1, s'.2.2, hub'⟩
  let v₁' : ClusterVertex L f := Sum.inl s_nu
  let v₂' : ClusterVertex L f := Sum.inl s'_nu
  have hv₁ : clusterEdgeDst L f (Sum.inr (t, b)) = v₁' := by
    change clusterVertexOfProper L f s b = v₁'; dsimp only [clusterVertexOfProper]; exact dite_eq_right hub
  have hv₂ : clusterEdgeDst L f ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ (Sum.inr (t, b))) = v₂' := by
    change clusterVertexOfProper L f s' (xor (inertiaSign S σ t.1) b) = v₂'
    dsimp only [clusterVertexOfProper]; exact dite_eq_right hub'
  have ht_mem : t0.1.1 ∈ properChildren f (vertexCluster f v₁') :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t.1.2.1.1, hch_t⟩, t.1.2.2⟩
  have ht_mem' : t0'.1.1 ∈ properChildren f (vertexCluster f v₂') :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t0'.1.2.1.1,
      isChildCluster_clusterParent t0'.1.2.1 t0'.2⟩, t0'.1.2.2⟩
  let proj := boolProdProj (k := residueAlgCl L) b
  let proj' := boolProdProj (k := residueAlgCl L) (xor (inertiaSign S σ t.1) b)
  have hproj₁ : Function.Surjective proj := boolProdProj_surjective b
  have hproj₂ : Function.Surjective proj' := boolProdProj_surjective (xor (inertiaSign S σ t.1) b)
  have hsurj₁ : Function.Surjective (proj.comp (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t0 t.2.2)).toRingHom :=
    hproj₁.comp (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t0 t.2.2)
  have hsurj₂ : Function.Surjective (proj'.comp (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t0' ht'_ev)).toRingHom :=
    hproj₂.comp (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t0' ht'_ev)
  let P₁ : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v₁' (some (some ⟨t0, ht_mem⟩))) :=
    ⟨RingHom.ker (proj.comp (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t0 t.2.2)).toRingHom,
      (RingHom.ker_isMaximal_of_surjective _ hsurj₁).isPrime⟩
  let P₂ : PrimeSpectrum (compChartRing ϖ hϖ f hR2 v₂' (some (some ⟨t0', ht_mem'⟩))) :=
    ⟨RingHom.ker (proj'.comp (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t0' ht'_ev)).toRingHom,
      (RingHom.ker_isMaximal_of_surjective _ hsurj₂).isPrime⟩
  have hsm' : (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v₁' = v₂' := by
    rw [← hv₁, ← hv₂]; exact (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ (Sum.inr (t, b))).symm
  have hy₁ : clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inr (t, b)) =
      (eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme) hv₁.symm)).base
        ((compChartOpen ϖ hϖ f hp hR2 v₁' (some (some ⟨t0, ht_mem⟩))).base P₁) := by
    dsimp only [clusterNormPDst, compCurveCast]; rw [dite_eq_right hub]; rfl
  have hy₂ : clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2
      ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ (Sum.inr (t, b))) =
      (eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme) hv₂.symm)).base
        ((compChartOpen ϖ hϖ f hp hR2 v₂' (some (some ⟨t0', ht_mem'⟩))).base P₂) := by
    let t_smul : { u : ProperCluster L f // u.1 ≠ polyRootSetIn L f ∧ Even u.1.card } :=
      ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1, ht'_ev⟩
    have hub'_d : ¬ IsUberEven (polyRootSetIn L f) (parentProper f ⟨t_smul.1, t_smul.2.1⟩).1 := hub'
    change clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 (Sum.inr (t_smul, xor (inertiaSign S σ t.1) b)) = _
    dsimp only [clusterNormPDst, compCurveCast]; rw [dite_eq_right hub'_d]; rfl
  refine clusterCompIso_base_transport (F := fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
    (fun v => (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)
    (fun v => (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ v).hom)
    hv₁ hv₂ (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ (Sum.inr (t, b))).symm hsm'
    (y₁' := (compChartOpen ϖ hϖ f hp hR2 v₁' (some (some ⟨t0, ht_mem⟩))).base P₁)
    (y₂' := (compChartOpen ϖ hϖ f hp hR2 v₂' (some (some ⟨t0', ht_mem'⟩))).base P₂) hy₁ hy₂ ?_
  refine smoothHyperelliptic_eqToHom_affine_base_eq (resBar_two_ne_zero (L := L) hp)
    (d₁ := denomAnUxBar ϖ hϖ f t0) (d₂ := denomAnUxBar ϖ hϖ f t0')
    (compPoly_monic ϖ hϖ f s) (compPoly_separable ϖ hϖ f s) (compPoly_natDegree_pos ϖ hϖ f s_nu)
    (compPoly_monic ϖ hϖ f (properClusterAction σ.1 s)) (compPoly_separable ϖ hϖ f (properClusterAction σ.1 s))
    (compPoly_natDegree_pos ϖ hϖ f s_img)
    (compPoly_monic ϖ hϖ f s') (compPoly_separable ϖ hϖ f s') (compPoly_natDegree_pos ϖ hϖ f s'_nu)
    (congrArg (compPoly ϖ hϖ f) hs'_eq.symm)
    (inertiaScaleA ϖ hϖ f σ s) (inertiaShiftGamma ϖ hϖ f σ s) (inertiaScaleB ϖ hϖ f S σ s)
    (compPoly_comp_inertia ϖ hϖ f S heven_d σ s)
    (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme) hsm') P₁ P₂ fun p₁ p₂ => ?_
  have hslope : (inertiaScaleB ϖ hϖ f S σ s).1 *
      (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t0 *
        ((anParentUnitPoly ϖ hϖ f t0).eval (childCenterBar ϖ hϖ f (parentProper f t0) t0.1.1))⁻¹) =
      (if inertiaSign S σ t.1 then (-1 : residueAlgCl L) else 1) *
        (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t0' *
          ((anParentUnitPoly ϖ hϖ f t0').eval (childCenterBar ϖ hϖ f (parentProper f t0') t0'.1.1))⁻¹) :=
    anScaleBar_inertia_ratio ϖ hϖ c f hp hc heven heven_d S σ t0 t.2.2
  have hα_map' : (inertiaScaleA ϖ hϖ f σ s).1 * childCenterBar ϖ hϖ f (parentProper f t0) t0.1.1 +
      inertiaShiftGamma ϖ hϖ f σ s = childCenterBar ϖ hϖ f (parentProper f t0') t0'.1.1 := hα_map
  have h1 : (polyAffineEquiv (inertiaScaleA ϖ hϖ f σ s) (inertiaShiftGamma ϖ hϖ f σ s) p₁).eval
      (childCenterBar ϖ hϖ f (parentProper f t0) t0.1.1) =
      p₁.eval (childCenterBar ϖ hϖ f (parentProper f t0') t0'.1.1) := by
    rw [eval_polyAffineEquiv, hα_map']
  have h2 : (Polynomial.C (inertiaScaleB ϖ hϖ f S σ s).1 *
      polyAffineEquiv (inertiaScaleA ϖ hϖ f σ s) (inertiaShiftGamma ϖ hϖ f σ s) p₂).eval
      (childCenterBar ϖ hϖ f (parentProper f t0) t0.1.1) =
      (inertiaScaleB ϖ hϖ f S σ s).1 * p₂.eval (childCenterBar ϖ hϖ f (parentProper f t0') t0'.1.1) := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_polyAffineEquiv, hα_map']
  refine (evAnEvenParent_ker_iff (p := p) ϖ hϖ c f hp hc S heven_d b t0 t.2.2 _ _).trans
    (Iff.trans ?_ (evAnEvenParent_ker_iff (p := p) ϖ hϖ c f hp hc S heven_d (xor (inertiaSign S σ t.1) b) t0' ht'_ev p₁ p₂).symm)
  rw [h1, h2]
  exact bool_xor_sign_zero_iff (inertiaSign S σ t.1) b _ _ _ _ _ hslope

/-- For every `σ ∈ G₀(L/K)` and edge `e`, `clusterCompIso σ (dst e)` sends `p_dst e` to `p_dst (σ • e)`. -/
lemma clusterCompIso_p_dst (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) (e : ClusterEdge L f) :
    ((clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeDst L f e)).hom ≫
      eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
        (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ e).symm)).base
      (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e) =
      clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2
        ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e) := by
  rcases e with t | ⟨t, b⟩
  · exact clusterCompIso_p_dst_odd ϖ hϖ c f hp hc heven heven_d S hR2 σ t
  · by_cases hub : IsUberEven (polyRootSetIn L f) (parentProper f ⟨t.1, t.2.1⟩).1
    · exact clusterCompIso_p_dst_even_uber ϖ hϖ c f hp hc heven heven_d S hR2 σ t b hub
    · exact clusterCompIso_p_dst_even_nonUber ϖ hϖ c f hp hc heven heven_d S hR2 σ t b hub

/-- Nodal equivariance `(specialAut σ) (nodeIso e) = nodeIso (σ • e)`. -/
lemma clusterNodeIso_smul (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) (e : ClusterEdge L f) :
    (clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom.base
        (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1 =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e)).1 := by
  have h1 := (clusterNorm_node_fiber (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    e (clusterEdgeDst L f e) (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 e)).mpr (Or.inr rfl)
  have h2 := (clusterNorm_node_fiber (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e)
    (clusterEdgeDst L f ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e))
    (clusterNormPDst (p := p) ϖ hϖ c f hp hc S heven_d hR2 ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e))).mpr (Or.inr rfl)
  rw [← h1, ← Scheme.Hom.comp_apply, ← clusterCompIso_ν ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2 σ (clusterEdgeDst L f e),
    ← h2, ← clusterCompIso_p_dst ϖ hϖ c f hp hc heven heven_d S hR2 σ e]
  have heq : (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeDst L f e)).hom ≫
      clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ (clusterEdgeDst L f e)) =
      ((clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeDst L f e)).hom ≫
        eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
          (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ e).symm)) ≫
      clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (clusterEdgeDst L f ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e)) := by
    rw [Category.assoc, eqToHom_comp_family (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
      (clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S σ e).symm]
  rw [heq, Scheme.Hom.comp_apply]

/-- Source branch equivariance from `clusterCompIso_ν`, `clusterNodeIso_smul`, and `ν_node_fiber`. -/
lemma clusterCompIso_p_src (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) (e : ClusterEdge L f) :
    ((clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeSrc L f e)).hom ≫
      eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
        (clusterEdgeSrc_inertia_smul ϖ hϖ f hp hc heven S σ e).symm)).base
      (clusterNormPSrc ϖ hϖ f hp hR2 e) =
      clusterNormPSrc ϖ hϖ f hp hR2 ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e) := by
  let e' := (clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e
  let y' := ((clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeSrc L f e)).hom ≫
      eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
        (clusterEdgeSrc_inertia_smul ϖ hϖ f hp hc heven S σ e).symm)).base
      (clusterNormPSrc ϖ hϖ f hp hR2 e)
  have hmaps : (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (clusterEdgeSrc L f e')).base y' =
      (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e').1 := by
    have heq : ((clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeSrc L f e)).hom ≫
        eqToHom (congrArg (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme)
          (clusterEdgeSrc_inertia_smul ϖ hϖ f hp hc heven S σ e).symm)) ≫
        clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (clusterEdgeSrc L f e') =
        (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (clusterEdgeSrc L f e)).hom ≫
        clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
          ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ (clusterEdgeSrc L f e)) := by
      rw [Category.assoc, eqToHom_comp_family
        (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
        (clusterEdgeSrc_inertia_smul ϖ hϖ f hp hc heven S σ e).symm]
    dsimp only [y']
    rw [← Scheme.Hom.comp_apply, heq, clusterCompIso_ν, Scheme.Hom.comp_apply,
      (clusterNorm_node_fiber (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e _ _).mpr (Or.inl rfl),
      clusterNodeIso_smul]
  rcases (clusterNorm_node_fiber (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e' _ y').mp hmaps with h1 | h2
  · exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  · exact absurd (congrArg (fun z : Σ v : ClusterVertex L f, _ => (vertexCluster f z.1).1) h2)
      (clusterEdgeSrc_ne_dst_cluster f e')

/-- Complete `SpecialFibreActionData` for the cluster-tree semistable model. -/
def clusterSpecialFibreAction {H : SmoothCurve K} {π_H : CurveCover K H (projectiveLine K)}
    (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (hchart : IsHyperellipticChartA1 π_H c f) :
    SpecialFibreActionData
      (clusterIntegralModel (p := p) ϖ hϖ π_H c f hp hchart hf_splits S heven_d)
      (clusterDualGraph ϖ hϖ f hp hc heven heven_d S)
      (clusterSpecialFibreNorm (p := p) ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2 hchart) where
  specialAut := clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  specialAut_one := clusterSpecialAut_one (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  specialAut_mul := clusterSpecialAut_mul (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  specialAut_over := clusterSpecialAut_over (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  specialAut_compat := clusterSpecialAut_compat (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  compIso := clusterCompIso ϖ hϖ f hp hc heven heven_d S
  compIso_over := clusterCompIso_over ϖ hϖ f hp hc heven heven_d S
  compIso_eq_compAut _ _ _ := rfl
  compIso_ν := clusterCompIso_ν ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2
  nodeIso_smul := clusterNodeIso_smul ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2
  wild_branch_pres σ e :=
    ⟨clusterCompIso_p_src ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2 (wildToInertia σ) e,
     clusterCompIso_p_dst ϖ hϖ c f hp hc heven heven_d S hR2 (wildToInertia σ) e⟩

/-- The cluster-tree `SemistableModel p L H`. -/
def clusterSemistableModel {H : SmoothCurve K} {π_H : CurveCover K H (projectiveLine K)}
    (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (hchart : IsHyperellipticChartA1 π_H c f) :
    SemistableModel p L H where
  model := clusterIntegralModel (p := p) ϖ hϖ π_H c f hp hchart hf_splits S heven_d
  graph := clusterDualGraph ϖ hϖ f hp hc heven heven_d S
  norm := clusterSpecialFibreNorm (p := p) ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2 hchart
  action := clusterSpecialFibreAction (p := p) ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2 hchart

end SemistableSpecialFibre

end SimplyBranched.Conductors.DDMM
