/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticModelDef
public import SimplyBranched.Conductors.DDMM.HyperellipticGenusZeroRings
public import SimplyBranched.Conductors.BranchPolynomial
public import SimplyBranched.Conductors.ElladicInvariance
public import SimplyBranched.Conductors.WildConductor
public import SimplyBranched.FixedSource.CurveFoundations
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import StacksFrontier.AlgebraicGeometry.CurveAffineOrHProjective.Basic

/-!
# Genus-0 Geometric Base Change Isomorphism (`geomBaseChange H ≅ ℙ¹_{K̄}`)

Proves that if a degree-2 cover `π_H : H → ℙ¹_K` of smooth proper geometrically connected curves
over a characteristic-0 field `K` admits an affine hyperelliptic model `y² = c·f(x)` with
`f.natDegree = 2`, then the geometric base change `geomBaseChange H` is isomorphic to `ℙ¹_{K̄}`.

## Architecture (Valuative Extension Strategy)
1. `baseChange_deg2_open_iso_A1_basicOpen`: base-changes `π_H⁻¹(𝔸¹_K)` over `Spec K` to
   `k := AlgebraicClosure K`, normalizes to `y₁² = (x - r₁)(x - r₂)` via
   `hyperellipticBaseChangeEquiv`, and identifies the nonempty open subscheme
   `D(x - r₂) ⊆ H_k` with `D(T² - 1) ⊆ ℙ¹_k` over `Spec k` via `degTwoLocalizationEquiv`.
2. `smoothCurve_stalk_valuationRing`: proves every stalk `𝒪_{C, x}` of a `SmoothCurve k` is a
   `ValuationRing` (Noetherian normal local domain of Krull dimension `≤ 1`, uniformly handling
   both closed points and the generic point).
3. `smoothCurve_extend_morphism`: extends any `Spec k`-morphism from a nonempty open subscheme
   `U ⊆ C` of a `SmoothCurve k` into a proper `k`-scheme `Y` to all of `C`, via
   `IsProper.eq_valuativeCriterion`, `spread_out_of_isGermInjective'`, `ext_of_isDominant_of_isSeparated`,
   and `Scheme.Cover.glueMorphisms`.
4. `geomBaseChange_iso_P1_of_deg_two`: applies `smoothCurve_extend_morphism` symmetrically to
   `H_k ⇄ ℙ¹_k`, concludes mutual inverses by `ext_of_isDominant_of_isSeparated`, and bridges
   `geomBaseChange H ≅ H.baseChange (AlgebraicClosure K)` via `Limits.pullbackSymmetry`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TopologicalSpace
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped TensorProduct

universe u

/-! ## Section 1: Open Birational Isomorphism `V_H ≅ V_{ℙ¹}` over `AlgebraicClosure K` -/

set_option backward.isDefEq.respectTransparency false in
/-- Base-changing a degree-2 hyperelliptic affine model `y² = c·f(x)` (`deg f = 2`) to
`k := AlgebraicClosure K` produces nonempty open subschemes `V_H ⊆ H_k` and `V_{ℙ¹} ⊆ ℙ¹_k`
with a `Spec k`-isomorphism `V_H ≅ V_{ℙ¹}`. -/
lemma baseChange_deg2_open_iso_A1_basicOpen {K : Type u} [Field K] [CharZero K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (c : K) (f : Polynomial K) (hmodel : IsHyperellipticAffineModel π_H c f)
    (hf2 : f.natDegree = 2) :
    let k := AlgebraicClosure K
    ∃ (V_H : (H.baseChange k).toScheme.Opens) (V_P1 : (projectiveLine k).toScheme.Opens),
      Nonempty V_H ∧ Nonempty V_P1 ∧
      ∃ e_V : V_H.toScheme ≅ V_P1.toScheme,
        e_V.hom ≫ V_P1.ι ≫ (projectiveLine k).str = V_H.ι ≫ (H.baseChange k).str := by
  obtain ⟨hc0, hf_monic, hf_sep, _, ⟨⟨e, he⟩⟩⟩ := hmodel
  let k := AlgebraicClosure K
  let V : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K))
  let W : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ V
  let R := HyperellipticAffineRing c f
  have he_K : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) = W.ι ≫ H.str := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap K R)) =
        Spec.map (CommRingCat.ofHom (algebraMap K[X] R)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    rw [h1, ← Category.assoc, he, Category.assoc, ddmmA1SpecIso_hom_over K, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι π_H.toHom le_rfl, Category.assoc, π_H.over]
  let H_k := H.baseChange k
  let g_ext : Spec (.of k) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K k))
  let p_H : H_k.toScheme ⟶ H.toScheme := pullback.snd g_ext H.str
  let W_k : H_k.toScheme.Opens := p_H ⁻¹ᵁ W
  have hpb1 : IsPullback (p_H ∣_ W) W_k.ι W.ι p_H := isPullback_morphismRestrict p_H W
  have hpb2 : IsPullback p_H H_k.str H.str g_ext := (IsPullback.of_hasPullback g_ext H.str).flip
  let iso1 : W_k.toScheme ≅ pullback g_ext (W.ι ≫ H.str) :=
    (hpb1.paste_vert hpb2).flip.isoPullback
  let iso2 : pullback g_ext (W.ι ≫ H.str) ≅
      pullback g_ext (Spec.map (CommRingCat.ofHom (algebraMap K R))) :=
    pullbackMapIso' (Iso.refl (Spec (.of k))) e (Iso.refl (Spec (.of K))) (by simp)
      (by rw [Iso.refl_hom, Category.comp_id]; exact he_K.symm)
  let iso3 : pullback g_ext (Spec.map (CommRingCat.ofHom (algebraMap K R))) ≅
      Spec (.of (k ⊗[K] R)) :=
    pullbackSpecIso K k R
  let iso_Wk : W_k.toScheme ≅ Spec (.of (k ⊗[K] R)) := iso1 ≪≫ iso2 ≪≫ iso3
  have hWk_over : iso_Wk.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] R))) =
      W_k.ι ≫ H_k.str := by
    have h2 : iso2.hom ≫ pullback.fst g_ext (Spec.map (CommRingCat.ofHom (algebraMap K R))) =
        pullback.fst g_ext (W.ι ≫ H.str) := by
      dsimp only [iso2, pullbackMapIso', asIso_hom]
      exact (pullback.map_fst _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
    dsimp only [iso_Wk]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
      pullbackSpecIso_hom_fst', h2]
    exact (hpb1.paste_vert hpb2).flip.isoPullback_hom_fst
  obtain ⟨r₁, r₂, hr, hfk⟩ := degTwoSplitRoots f hf_monic hf_sep hf2
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K k c) Nat.zero_lt_two
  have hs0 : s ≠ 0 := fun h0 =>
    hc0 ((algebraMap K k).injective (by rw [← hs, h0, zero_pow (by norm_num), map_zero]))
  let g_poly : Polynomial k := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  let A_k := HyperellipticAffineRing (1 : k) g_poly
  let xA : A_k := hyperellipticX (1 : k) g_poly
  let e_alg : (k ⊗[K] R) ≃ₐ[k] A_k := hyperellipticBaseChangeEquiv c f s r₁ r₂ hs hs0 hfk
  let LocP1 := Localization.Away (Polynomial.X ^ 2 - 1 : Polynomial k)
  let LocH := Localization.Away (xA - algebraMap k A_k r₂)
  let e_loc : LocP1 ≃+* LocH := degTwoLocalizationEquiv hr
  let e_alg_spec : Spec (.of A_k) ≅ Spec (.of (k ⊗[K] R)) :=
    Scheme.Spec.mapIso e_alg.toRingEquiv.toCommRingCatIso.op
  let ι_loc_H : Spec (.of LocH) ⟶ H_k.toScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap A_k LocH)) ≫ e_alg_spec.hom ≫ iso_Wk.inv ≫ W_k.ι
  let ι_loc_P1 : Spec (.of LocP1) ⟶ (projectiveLine k).toScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap k[X] LocP1)) ≫ (A1SpecIso k).inv ≫
      (A1Open (Spec (.of k))).ι
  let V_H : H_k.toScheme.Opens := ι_loc_H.opensRange
  let V_P1 : (projectiveLine k).toScheme.Opens := ι_loc_P1.opensRange
  have _ : Nontrivial LocP1 := nontrivial_away_T2_sub_one k
  have _ : Nontrivial LocH := nontrivial_away_hyperellipticX_sub r₁ r₂
  obtain ⟨zH⟩ : Nonempty (PrimeSpectrum LocH) := inferInstance
  obtain ⟨zP1⟩ : Nonempty (PrimeSpectrum LocP1) := inferInstance
  have hVH_ne : Nonempty V_H := ⟨⟨ι_loc_H.base zH, ⟨zH, rfl⟩⟩⟩
  have hVP1_ne : Nonempty V_P1 := ⟨⟨ι_loc_P1.base zP1, ⟨zP1, rfl⟩⟩⟩
  let e_loc_spec : Spec (.of LocH) ≅ Spec (.of LocP1) :=
    Scheme.Spec.mapIso e_loc.toCommRingCatIso.op
  let e_V : V_H.toScheme ≅ V_P1.toScheme :=
    ι_loc_H.isoOpensRange.symm ≪≫ e_loc_spec ≪≫ ι_loc_P1.isoOpensRange
  have hP1_str : ι_loc_P1 ≫ (projectiveLine k).str =
      Spec.map (CommRingCat.ofHom ((algebraMap k[X] LocP1).comp (algebraMap k k[X]))) := by
    have hA1 : (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι ≫ (projectiveLine k).str =
        Spec.map (CommRingCat.ofHom (algebraMap k k[X])) :=
      (Iso.inv_comp_eq (A1SpecIso k)).mpr (ddmmA1SpecIso_hom_over k).symm
    dsimp only [ι_loc_P1]
    rw [Category.assoc, Category.assoc, hA1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hH_str : ι_loc_H ≫ H_k.str =
      Spec.map (CommRingCat.ofHom ((algebraMap A_k LocH).comp
        (e_alg.toRingHom.comp (algebraMap k (k ⊗[K] R))))) := by
    have hWk_inv : iso_Wk.inv ≫ W_k.ι ≫ H_k.str =
        Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] R))) :=
      (Iso.inv_comp_eq iso_Wk).mpr hWk_over.symm
    dsimp only [ι_loc_H, e_alg_spec]
    rw [Category.assoc, Category.assoc, Category.assoc, hWk_inv]
    change Spec.map (CommRingCat.ofHom (algebraMap A_k LocH)) ≫
        Spec.map (CommRingCat.ofHom e_alg.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] R))) = _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  have hloc_str : e_loc_spec.hom ≫ ι_loc_P1 ≫ (projectiveLine k).str = ι_loc_H ≫ H_k.str := by
    rw [hP1_str, hH_str]
    change Spec.map (CommRingCat.ofHom e_loc.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ((algebraMap k[X] LocP1).comp (algebraMap k k[X]))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext; intro a
    change e_loc (algebraMap k[X] LocP1 (Polynomial.C a)) =
      algebraMap A_k LocH (e_alg (algebraMap k (k ⊗[K] R) a))
    rw [e_alg.commutes a]
    exact degTwoLocalizationEquiv_commutes hr a
  refine ⟨V_H, V_P1, hVH_ne, hVP1_ne, e_V, ?_⟩
  change (ι_loc_H.isoOpensRange.inv ≫ e_loc_spec.hom ≫ ι_loc_P1.isoOpensRange.hom) ≫
      ι_loc_P1.opensRange.ι ≫ (projectiveLine k).str =
    ι_loc_H.opensRange.ι ≫ H_k.str
  rw [Category.assoc, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι_assoc, hloc_str]
  exact Scheme.Hom.isoOpensRange_inv_comp_assoc ι_loc_H H_k.str

/-! ## Section 2: Stalks of Smooth Curves Are Valuation Rings -/

/-- Every stalk `𝒪_{C, x}` of a `SmoothCurve k` (including the stalk at the generic point)
is a `ValuationRing`. -/
lemma smoothCurve_stalk_valuationRing {k : Type u} [Field k] (C : SmoothCurve k)
    (x : C.toScheme) : ValuationRing (C.toScheme.presheaf.stalk x) := by
  have _ : IsIntegral C.toScheme := smoothCurve_isIntegral C
  have _ : IsLocallyNoetherian C.toScheme := LocallyOfFiniteType.isLocallyNoetherian C.str
  have _ : IsNormal C.toScheme := isNormal_of_smooth_over_field C.str
  have hIC : IsIntegrallyClosed (C.toScheme.presheaf.stalk x) := IsNormal.stalk_normal x
  have _ : Ring.KrullDimLE 1 (C.toScheme.presheaf.stalk x) :=
    krullDimLE_one_stalk_of_topologicalKrullDim_le_one C.toScheme
      (smoothCurve_topologicalKrullDim_eq_one C).le x
  have h42 := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (C.toScheme.presheaf.stalk x)).out 4 2
  exact h42.mp ⟨hIC, fun P hP0 hPp => IsLocalRing.eq_maximalIdeal (hPp.isMaximal_of_ne_bot hP0)⟩

/-! ## Section 3: Extension of Morphisms from Open Subschemes of Smooth Curves -/

set_option backward.isDefEq.respectTransparency false in
/-- Every `Spec k`-morphism from a nonempty open subscheme `U` of a `SmoothCurve k` into a
proper `k`-scheme `Y` extends to a `Spec k`-morphism `C ⟶ Y`. -/
lemma smoothCurve_extend_morphism {k : Type u} [Field k] (C : SmoothCurve k)
    (U : C.toScheme.Opens) (hUne : Nonempty U)
    {Y : Scheme.{u}} (strY : Y ⟶ Spec (.of k)) [IsProper strY]
    (f₀ : U.toScheme ⟶ Y) (hf₀ : f₀ ≫ strY = U.ι ≫ C.str) :
    ∃ Φ : C.toScheme ⟶ Y, Φ ≫ strY = C.str ∧ U.ι ≫ Φ = f₀ := by
  have _ : IsIntegral C.toScheme := smoothCurve_isIntegral C
  let η : C.toScheme := genericPoint C.toScheme
  have hη_spec : IsGenericPoint η Set.univ := genericPoint_spec C.toScheme
  have hη_mem : ∀ W : C.toScheme.Opens, Nonempty W → η ∈ W := fun W ⟨⟨w, hw⟩⟩ =>
    (hη_spec.mem_open_set_iff W.isOpen).mpr ⟨w, trivial, hw⟩
  have hηU : η ∈ U := hη_mem U hUne
  let i₁ : Spec C.toScheme.functionField ⟶ Y := U.fromSpecStalkOfMem η hηU ≫ f₀
  have hi₁_over : i₁ ≫ strY = C.toScheme.fromSpecStalk η ≫ C.str := by
    dsimp only [i₁]
    rw [Category.assoc, hf₀, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
  have hvc : ValuativeCriterion strY := by
    have hprop : @IsProper _ _ strY := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hprop
    exact hprop.1.1.1
  have hex : ValuativeCriterion.Existence strY := hvc.existence
  have hlocal : ∀ x : C.toScheme,
      ∃ (V : C.toScheme.Opens) (hxV : x ∈ V) (g : V.toScheme ⟶ Y),
        g ≫ strY = V.ι ≫ C.str ∧
        V.fromSpecStalkOfMem η (hη_mem V ⟨⟨x, hxV⟩⟩) ≫ g = i₁ := by
    intro x
    have _ : ValuationRing (C.toScheme.presheaf.stalk x) := smoothCurve_stalk_valuationRing C x
    have hspec_x : η ⤳ x := hη_spec.specializes trivial
    have halg_x : CommRingCat.ofHom
        (algebraMap (C.toScheme.presheaf.stalk x) C.toScheme.functionField) =
        C.toScheme.presheaf.stalkSpecializes hspec_x :=
      CommRingCat.hom_ext (RingHom.algebraMap_toAlgebra _)
    let sq : ValuativeCommSq strY :=
      { R := C.toScheme.presheaf.stalk x
        K := C.toScheme.functionField
        i₁ := i₁
        i₂ := C.toScheme.fromSpecStalk x ≫ C.str
        commSq := ⟨by
          rw [hi₁_over, halg_x, ← Category.assoc,
            Scheme.SpecMap_stalkSpecializes_fromSpecStalk hspec_x]⟩ }
    obtain ⟨L⟩ := (hex sq).exists_lift
    obtain ⟨V, hxV, g, hg1, hg2⟩ := spread_out_of_isGermInjective' C.str strY L.l L.fac_right
    have hηV : η ∈ V := hη_mem V ⟨⟨x, hxV⟩⟩
    have hfrom : Spec.map (C.toScheme.presheaf.stalkSpecializes hspec_x) ≫
        V.fromSpecStalkOfMem x hxV = V.fromSpecStalkOfMem η hηV := by
      apply (cancel_mono V.ι).mp
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk hspec_x,
        Scheme.Opens.fromSpecStalkOfMem_ι]
    have hgen : V.fromSpecStalkOfMem η hηV ≫ g = i₁ := by
      rw [← hfrom, Category.assoc, ← hg1, ← halg_x]
      exact L.fac_left
    exact ⟨V, hxV, g, hg2, hgen⟩
  choose V_fam hxV_fam g_fam hg_over hg_gen using hlocal
  let W : Option C.toScheme → C.toScheme.Opens
    | none => U
    | some x => V_fam x
  let morph : ∀ i : Option C.toScheme, (W i).toScheme ⟶ Y
    | none => f₀
    | some x => g_fam x
  have hW_ne : ∀ i : Option C.toScheme, Nonempty (W i)
    | none => hUne
    | some x => ⟨⟨x, hxV_fam x⟩⟩
  have hW_over : ∀ i : Option C.toScheme, morph i ≫ strY = (W i).ι ≫ C.str
    | none => hf₀
    | some x => hg_over x
  have hW_gen : ∀ i : Option C.toScheme,
      (W i).fromSpecStalkOfMem η (hη_mem (W i) (hW_ne i)) ≫ morph i = i₁
    | none => rfl
    | some x => hg_gen x
  have hcov : IsOpenCover W := by
    apply IsOpenCover.mk
    rw [eq_top_iff]
    intro x _
    rw [Opens.mem_iSup]
    exact ⟨some x, hxV_fam x⟩
  let 𝒰 : C.toScheme.OpenCover := C.toScheme.openCoverOfIsOpenCover W hcov
  have hdom_η : IsDominant (C.toScheme.fromSpecStalk η) := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range, ← Set.univ_subset_iff, ← hη_spec.def]
    refine closure_mono (Set.singleton_subset_iff.mpr ?_)
    exact ⟨IsLocalRing.closedPoint C.toScheme.functionField,
      Scheme.fromSpecStalk_closedPoint (X := C.toScheme) (x := η)⟩
  have hcompat : ∀ i j : Option C.toScheme,
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ morph i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ morph j := by
    intro i j
    let e_ij : (W i ⊓ W j).toScheme ≅ pullback (W i).ι (W j).ι :=
      (isPullback_opens_inf (W i) (W j)).isoPullback
    let Wij : C.toScheme.Opens := W i ⊓ W j
    have hηij : η ∈ W i ⊓ W j := ⟨hη_mem (W i) (hW_ne i), hη_mem (W j) (hW_ne j)⟩
    have _ : Nonempty (W i ⊓ W j).toScheme := (⟨⟨η, hηij⟩⟩ : Nonempty Wij)
    have _ : IsIntegral (W i ⊓ W j).toScheme := isIntegral_of_isOpenImmersion (W i ⊓ W j).ι
    have _ : IsReduced (W i ⊓ W j).toScheme := isReduced_of_isIntegral (W i ⊓ W j).toScheme
    have _ : IsDominant ((W i ⊓ W j).fromSpecStalkOfMem η hηij) := by
      have _ : IsDominant ((W i ⊓ W j).fromSpecStalkOfMem η hηij ≫ (W i ⊓ W j).ι) := by
        rw [Scheme.Opens.fromSpecStalkOfMem_ι]
        exact hdom_η
      exact IsDominant.of_comp_of_isOpenImmersion _ (W i ⊓ W j).ι
    change pullback.fst (W i).ι (W j).ι ≫ morph i = pullback.snd (W i).ι (W j).ι ≫ morph j
    rw [← cancel_epi e_ij.hom]
    refine ext_of_isDominant_of_isSeparated strY ?_
        ((W i ⊓ W j).fromSpecStalkOfMem η hηij) ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        hW_over i, hW_over j, ← Category.assoc (pullback.fst _ _),
        ← Category.assoc (pullback.snd _ _), pullback.condition]
    · have hf_left : (W i ⊓ W j).fromSpecStalkOfMem η hηij ≫ e_ij.hom ≫
          pullback.fst (W i).ι (W j).ι = (W i).fromSpecStalkOfMem η (hη_mem (W i) (hW_ne i)) := by
        apply (cancel_mono (W i).ι).mp
        dsimp only [e_ij]
        rw [Category.assoc, Category.assoc,
          (isPullback_opens_inf (W i) (W j)).isoPullback_hom_fst_assoc,
          Scheme.homOfLE_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
          Scheme.Opens.fromSpecStalkOfMem_ι]
      have hf_right : (W i ⊓ W j).fromSpecStalkOfMem η hηij ≫ e_ij.hom ≫
          pullback.snd (W i).ι (W j).ι = (W j).fromSpecStalkOfMem η (hη_mem (W j) (hW_ne j)) := by
        apply (cancel_mono (W j).ι).mp
        dsimp only [e_ij]
        rw [Category.assoc, Category.assoc,
          (isPullback_opens_inf (W i) (W j)).isoPullback_hom_snd_assoc,
          Scheme.homOfLE_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
          Scheme.Opens.fromSpecStalkOfMem_ι]
      rw [← Category.assoc e_ij.hom (pullback.fst _ _) (morph i),
        ← Category.assoc ((W i ⊓ W j).fromSpecStalkOfMem η hηij) _ (morph i), hf_left,
        ← Category.assoc e_ij.hom (pullback.snd _ _) (morph j),
        ← Category.assoc ((W i ⊓ W j).fromSpecStalkOfMem η hηij) _ (morph j), hf_right,
        hW_gen i, hW_gen j]
  let Φ : C.toScheme ⟶ Y := 𝒰.glueMorphisms morph hcompat
  have hΦU : U.ι ≫ Φ = f₀ := 𝒰.ι_glueMorphisms morph hcompat none
  have hΦ_over : Φ ≫ strY = C.str := by
    apply 𝒰.hom_ext
    intro i
    rw [← Category.assoc, 𝒰.ι_glueMorphisms morph hcompat i]
    exact hW_over i
  exact ⟨Φ, hΦ_over, hΦU⟩

/-! ## Section 4: Main Genus-0 Theorem -/

/-- If a cover `π_H : H → ℙ¹_K` over a characteristic-0 field `K` admits an affine
hyperelliptic model `y² = c·f(x)` with `f.natDegree = 2`, then the geometric base change
`geomBaseChange H` is isomorphic as a scheme to `(projectiveLine (AlgebraicClosure K)).toScheme`. -/
theorem geomBaseChange_iso_P1_of_deg_two {K : Type u} [Field K] [CharZero K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (c : K) (f : Polynomial K)
    (hmodel : IsHyperellipticAffineModel π_H c f) (hf2 : f.natDegree = 2) :
    Nonempty (CategoryTheory.Iso (geomBaseChange H)
      (projectiveLine (AlgebraicClosure K)).toScheme) := by
  let k := AlgebraicClosure K
  let H_k := H.baseChange k
  let P1_k := projectiveLine k
  obtain ⟨V_H, V_P1, hVH_ne, hVP1_ne, e_V, he_V⟩ :=
    baseChange_deg2_open_iso_A1_basicOpen π_H c f hmodel hf2
  have he_V_inv : e_V.inv ≫ V_H.ι ≫ H_k.str = V_P1.ι ≫ P1_k.str :=
    (Iso.inv_comp_eq e_V).mpr he_V.symm
  obtain ⟨Φ, hΦ_over, hΦ_V⟩ := smoothCurve_extend_morphism H_k V_H hVH_ne P1_k.str
    (e_V.hom ≫ V_P1.ι) (by rw [Category.assoc, he_V])
  obtain ⟨Ψ, hΨ_over, hΨ_V⟩ := smoothCurve_extend_morphism P1_k V_P1 hVP1_ne H_k.str
    (e_V.inv ≫ V_H.ι) (by rw [Category.assoc, he_V_inv])
  have hdom_open : ∀ (C : SmoothCurve k) (V : C.toScheme.Opens), Nonempty V → IsDominant V.ι := by
    intro C V ⟨⟨v, hv⟩⟩
    have _ : IsIntegral C.toScheme := smoothCurve_isIntegral C
    refine ⟨?_⟩
    rw [DenseRange, Scheme.Opens.range_ι]
    exact V.isOpen.dense ⟨v, hv⟩
  have hΦΨ : Φ ≫ Ψ = 𝟙 H_k.toScheme := by
    have _ : IsIntegral H_k.toScheme := smoothCurve_isIntegral H_k
    have _ : IsReduced H_k.toScheme := isReduced_of_isIntegral H_k.toScheme
    have _ : IsDominant V_H.ι := hdom_open H_k V_H hVH_ne
    refine ext_of_isDominant_of_isSeparated H_k.str
      (by rw [Category.assoc, hΨ_over, hΦ_over, Category.id_comp]) V_H.ι ?_
    rw [← Category.assoc, hΦ_V, Category.assoc, hΨ_V, Iso.hom_inv_id_assoc, Category.comp_id]
  have hΨΦ : Ψ ≫ Φ = 𝟙 P1_k.toScheme := by
    have _ : IsIntegral P1_k.toScheme := smoothCurve_isIntegral P1_k
    have _ : IsReduced P1_k.toScheme := isReduced_of_isIntegral P1_k.toScheme
    have _ : IsDominant V_P1.ι := hdom_open P1_k V_P1 hVP1_ne
    refine ext_of_isDominant_of_isSeparated P1_k.str
      (by rw [Category.assoc, hΦ_over, hΨ_over, Category.id_comp]) V_P1.ι ?_
    rw [← Category.assoc, hΨ_V, Category.assoc, hΦ_V, Iso.inv_hom_id_assoc, Category.comp_id]
  let e_base : H_k.toScheme ≅ P1_k.toScheme :=
    { hom := Φ
      inv := Ψ
      hom_inv_id := hΦΨ
      inv_hom_id := hΨΦ }
  let e_sym : geomBaseChange H ≅ H_k.toScheme :=
    Limits.pullbackSymmetry H.str (Spec.map (CommRingCat.ofHom (algebraMap K k)))
  exact ⟨e_sym ≪≫ e_base⟩

end SimplyBranched.Conductors.DDMM
