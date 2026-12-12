/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticModelDef
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-!
# Hyperelliptic Affine Equation (`y² = c·f(x)`)

Given a degree-2 cover `π_H : H → ℙ¹_K` of smooth curves over a field `K` of characteristic `0`,
this file constructs an affine hyperelliptic model `y² = c·f(x)` over `𝔸¹_K ⊆ ℙ¹_K` with
`c ≠ 0`, `f` monic separable, and `1 ≤ f.natDegree`:

* `affinePreimage_ring_properties`: scheme-to-ring bridge on `W := π_H⁻¹(𝔸¹_K)`, showing `W` is
  nonempty affine and `B := Γ(H, W)` is an integrally closed finite flat `K[X]`-domain of generic
  rank `2`.
* `quadratic_basis_and_square_completion`: pure commutative algebra over the PID `K[X]` in
  characteristic `0`, producing `g : K[X]` and `y : B` with `y² = g(X)` and `{1, y}` a `K[X]`-basis
  of `B`.
* `squarefree_of_quadratic_basis`: deduces `g ≠ 0` and `Squarefree g` from `IsIntegrallyClosed B`.
* `hyperellipticLift_bijective`: shows `hyperellipticLift c f y hy : HyperellipticAffineRing c f →ₐ[K[X]] B`
  is bijective whenever `{1, y}` is a `K[X]`-basis of `B`.
* `deg_pos_of_geomIntegral`: rules out `f.natDegree = 0` via base change to `AlgebraicClosure K`
  and geometric integrality of `H`.
* `exists_hyperelliptic_affine_model`: main theorem assembling the pieces.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped TensorProduct

universe u

/-! ## Section 1: Scheme-to-Ring Bridge on `π_H⁻¹(𝔸¹_K)` -/

/-- The preimage `W := π_H⁻¹(𝔸¹_K)` of a degree-2 cover `π_H : H → ℙ¹_K` is a nonempty affine
open whose coordinate ring `B := Γ(H, W)` is an integrally closed finite flat `K[X]`-domain of
generic rank `2`. -/
lemma affinePreimage_ring_properties {K : Type u} [Field K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hdeg : π_H.deg = 2) :
    let V := A1Open (Spec (.of K))
    let W : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ V
    let B := H.toScheme.presheaf.obj (op W)
    let φ : CommRingCat.of (Polynomial K) ⟶ B :=
      (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
        (π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom).appTop ≫ W.topIso.hom
    IsAffineOpen W ∧
      Nonempty W ∧
      IsDomain B ∧
      IsIntegrallyClosed B ∧
      (let _ : Algebra (Polynomial K) B := φ.hom.toAlgebra
       Module.Finite (Polynomial K) B ∧
       Module.Flat (Polynomial K) B ∧
       Module.finrank (FractionRing (Polynomial K))
         (TensorProduct (Polynomial K) (FractionRing (Polynomial K)) B) = 2) ∧
      ∀ (hW : IsAffineOpen W),
        hW.isoSpec.hom ≫ Spec.map φ = π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom := by
  let V : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K))
  let W : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ V
  let B := H.toScheme.presheaf.obj (op W)
  let φ : CommRingCat.of (Polynomial K) ⟶ B :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
      (π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom).appTop ≫ W.topIso.hom
  let eA1 : V.toScheme ≅ Spec (.of (Polynomial K)) := A1SpecIso K
  have hV : IsAffineOpen V :=
    @IsAffine.of_isIso _ _ eA1.hom (Iso.isIso_hom eA1) inferInstance
  let p₀ : PrimeSpectrum (Polynomial K) := ⟨⊥, Ideal.isPrime_bot⟩
  let v : V.toScheme := (A1SpecIso K).inv.base p₀
  have haff_hom : IsAffineHom π_H.toHom :=
    @IsFinite.toIsAffineHom _ _ π_H.toHom π_H.finite
  have hW : IsAffineOpen W :=
    @IsAffineHom.isAffine_preimage _ _ π_H.toHom haff_hom V hV
  obtain ⟨x, hx⟩ := (inferInstance : Surjective π_H.toHom).surj v.1
  have hne : Nonempty W := ⟨⟨x, by
    change π_H.toHom.base x ∈ V
    rw [hx]
    exact v.2⟩⟩
  have hint_H : IsIntegral H.toScheme := SimplyBranched.smoothCurve_isIntegral H
  have hdom : IsDomain B :=
    @IsIntegral.component_integral H.toScheme hint_H W hne
  have hnorm_H : IsNormal H.toScheme := isNormal_of_smooth_over_field H.str
  have hic : IsIntegrallyClosed B :=
    (@isNormal_iff_forall_affineOpen_normal H.toScheme hint_H).mp hnorm_H ⟨W, hW⟩ hne
  have hcomm : ∀ (hW' : IsAffineOpen W),
      hW'.isoSpec.hom ≫ Spec.map φ = π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom := by
    intro hW'
    apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
        (hW'.isoSpec.hom ≫ Spec.map φ).appTop =
      (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
        (π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom).appTop
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, hW'.isoSpec_hom_appTop,
      ← Category.assoc (Scheme.ΓSpecIso B).inv, Iso.inv_hom_id, Category.id_comp]
    dsimp only [φ]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hres_comm : π_H.toHom.resLE V W le_rfl ≫ V.ι = W.ι ≫ π_H.toHom := by
    dsimp only [W]
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact (isPullback_morphismRestrict π_H.toHom V).w
  have htop_eq : (π_H.toHom.resLE V W le_rfl).appTop ≫ W.topIso.hom =
      V.topIso.hom ≫ π_H.toHom.appLE V W le_rfl :=
    opens_topIso_hom_appTop_eq le_rfl (π_H.toHom.resLE V W le_rfl) hres_comm
  let ψ_iso : CommRingCat.of (Polynomial K) ⟶ (projectiveLine K).toScheme.presheaf.obj (op V) :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ eA1.hom.appTop ≫ V.topIso.hom
  let ψ_inv : (projectiveLine K).toScheme.presheaf.obj (op V) ⟶ CommRingCat.of (Polynomial K) :=
    V.topIso.inv ≫ eA1.inv.appTop ≫ (Scheme.ΓSpecIso (.of (Polynomial K))).hom
  have hψ_left : ψ_iso ≫ ψ_inv = 𝟙 (CommRingCat.of (Polynomial K)) := by
    dsimp only [ψ_iso, ψ_inv]
    have hA1 : eA1.hom.appTop ≫ eA1.inv.appTop =
        𝟙 ((Spec (.of (Polynomial K))).presheaf.obj (op ⊤)) := by
      rw [← Scheme.Hom.comp_appTop, eA1.inv_hom_id]
      exact Scheme.Γ.map_id _
    rw [Category.assoc, Category.assoc, ← Category.assoc V.topIso.hom, Iso.hom_inv_id,
      Category.id_comp, ← Category.assoc eA1.hom.appTop, hA1, Category.id_comp, Iso.inv_hom_id]
  have hψ_right : ψ_inv ≫ ψ_iso = 𝟙 ((projectiveLine K).toScheme.presheaf.obj (op V)) := by
    dsimp only [ψ_iso, ψ_inv]
    have hA1 : eA1.inv.appTop ≫ eA1.hom.appTop = 𝟙 (V.toScheme.presheaf.obj (op ⊤)) := by
      rw [← Scheme.Hom.comp_appTop, eA1.hom_inv_id]
      exact Scheme.Γ.map_id _
    rw [Category.assoc, Category.assoc,
      ← Category.assoc (Scheme.ΓSpecIso (.of (Polynomial K))).hom, Iso.hom_inv_id,
      Category.id_comp, ← Category.assoc eA1.inv.appTop, hA1, Category.id_comp, Iso.inv_hom_id]
  have hφ_eq : φ = ψ_iso ≫ π_H.toHom.appLE V W le_rfl := by
    change (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
        (π_H.toHom.resLE V W le_rfl ≫ eA1.hom).appTop ≫ W.topIso.hom = _
    dsimp only [ψ_iso]
    rw [Scheme.Hom.comp_appTop, Category.assoc, htop_eq,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
  have hψ_bij : Function.Bijective ψ_iso.hom := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ψ_inv.hom, ?_, ?_⟩
    · intro a
      exact congrArg (fun g : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of (Polynomial K) =>
        g.hom a) hψ_left
    · intro b
      exact congrArg (fun g : (projectiveLine K).toScheme.presheaf.obj (op V) ⟶
          (projectiveLine K).toScheme.presheaf.obj (op V) =>
        g.hom b) hψ_right
  have hψ_fin : ψ_iso.hom.Finite := RingHom.Finite.of_surjective ψ_iso.hom hψ_bij.surjective
  have hψ_flat : ψ_iso.hom.Flat := RingHom.Flat.of_bijective hψ_bij
  have happ_fin : (π_H.toHom.appLE V W le_rfl).hom.Finite := by
    dsimp only [W]
    rw [Scheme.Hom.appLE_eq_app]
    exact @IsFinite.finite_app _ _ π_H.toHom π_H.finite V hV
  have happ_flat : (π_H.toHom.appLE V W le_rfl).hom.Flat :=
    @Scheme.Hom.flat_appLE _ _ π_H.toHom (inferInstance : Flat π_H.toHom) V hV W hW le_rfl
  have hφ_comp : φ.hom = (π_H.toHom.appLE V W le_rfl).hom.comp ψ_iso.hom := by
    rw [hφ_eq]; rfl
  have hfin_φ : φ.hom.Finite := by rw [hφ_comp]; exact RingHom.Finite.comp happ_fin hψ_fin
  have hflat_φ : φ.hom.Flat := by rw [hφ_comp]; exact RingHom.Flat.comp hψ_flat happ_flat
  have hfin_Spec : IsFinite (Spec.map φ) := (IsFinite.SpecMap_iff φ).mpr hfin_φ
  have hflat_Spec : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr hflat_φ
  let _ : Algebra (Polynomial K) B := φ.hom.toAlgebra
  have hfin_mod : Module.Finite (Polynomial K) B := RingHom.finite_algebraMap.mp hfin_φ
  have hflat_mod : Module.Flat (Polynomial K) B := RingHom.flat_algebraMap_iff.mp hflat_φ
  have halg_rank :
      Module.finrank (FractionRing (Polynomial K))
        (TensorProduct (Polynomial K) (FractionRing (Polynomial K)) B) =
      (Scheme.Hom.finrank (Spec.map φ)) p₀ := by
    rw [Scheme.Hom.finrank_SpecMap_eq_finrank hfin_φ hflat_φ]
    change _ = Module.rankAtStalk B p₀
    rw [Module.rankAtStalk_eq_finrank_tensorProduct p₀]
    have hprime : p₀.asIdeal.primeCompl = nonZeroDivisors (Polynomial K) := Ideal.primeCompl_bot
    have hLoc : IsLocalization (nonZeroDivisors (Polynomial K))
        (Localization.AtPrime p₀.asIdeal) :=
      hprime ▸ (inferInstance : IsLocalization p₀.asIdeal.primeCompl
        (Localization.AtPrime p₀.asIdeal))
    let eLoc : Localization.AtPrime p₀.asIdeal ≃ₐ[Polynomial K] FractionRing (Polynomial K) :=
      @IsLocalization.algEquiv (Polynomial K) _ (nonZeroDivisors (Polynomial K))
        (Localization.AtPrime p₀.asIdeal) _ _ hLoc (FractionRing (Polynomial K)) _ _ _
    let eTens : TensorProduct (Polynomial K) (Localization.AtPrime p₀.asIdeal) B ≃ₐ[Polynomial K]
        TensorProduct (Polynomial K) (FractionRing (Polynomial K)) B :=
      Algebra.TensorProduct.congr eLoc (AlgEquiv.refl : B ≃ₐ[Polynomial K] B)
    refine (Algebra.finrank_eq_of_equiv_equiv eLoc.toRingEquiv eTens.toRingEquiv ?_).symm
    ext x
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe]
    change (algebraMap (FractionRing (Polynomial K))
        (TensorProduct (Polynomial K) (FractionRing (Polynomial K)) B)) (eLoc x) =
      eTens ((algebraMap (Localization.AtPrime p₀.asIdeal)
        (TensorProduct (Polynomial K) (Localization.AtPrime p₀.asIdeal) B)) x)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
    simp [eTens]
  have hres_flat : Flat (π_H.toHom.resLE V W le_rfl) :=
    @Flat.instResLE _ _ π_H.toHom W V le_rfl (inferInstance : Flat π_H.toHom)
  have hres_fin : IsFinite (π_H.toHom.resLE V W le_rfl) := by
    dsimp only [W]
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact @IsFinite.instMorphismRestrict _ _ π_H.toHom V π_H.finite
  have hgeom_rank : (Scheme.Hom.finrank (Spec.map φ)) p₀ = 2 := by
    have h1 := @Scheme.Hom.finrank_comp_left_of_isIso _ _ _
      hW.isoSpec.hom (Spec.map φ) inferInstance hflat_Spec hfin_Spec
    have h1' : (Scheme.Hom.finrank (Spec.map φ)) p₀ =
        (Scheme.Hom.finrank (π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom)) p₀ := by
      rw [← hcomm hW]
      exact (congrFun h1 p₀).symm
    have hsq : CommSq (𝟙 W.toScheme) (π_H.toHom.resLE V W le_rfl ≫ eA1.hom)
        (π_H.toHom.resLE V W le_rfl) eA1.inv :=
      ⟨by rw [Category.id_comp, Category.assoc, eA1.hom_inv_id, Category.comp_id]⟩
    have hpb1 : IsPullback (𝟙 W.toScheme) (π_H.toHom.resLE V W le_rfl ≫ eA1.hom)
        (π_H.toHom.resLE V W le_rfl) eA1.inv :=
      @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (IsIso.id _) (Iso.isIso_inv eA1) hsq
    have h2 : (Scheme.Hom.finrank (π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom)) p₀ =
        (Scheme.Hom.finrank (π_H.toHom.resLE V W le_rfl)) ((A1SpecIso K).inv.base p₀) :=
      @Scheme.Hom.finrank_of_isPullback _ _ _ _ _ _ _ _ hpb1 hres_flat hres_fin p₀
    have h3 : (Scheme.Hom.finrank (π_H.toHom.resLE V W le_rfl)) ((A1SpecIso K).inv.base p₀) =
        (Scheme.Hom.finrank π_H.toHom) (V.ι.base ((A1SpecIso K).inv.base p₀)) := by
      dsimp only [W]
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact @Scheme.Hom.finrank_of_isPullback _ _ _ _
        (Scheme.Opens.ι (π_H.toHom ⁻¹ᵁ V)) (morphismRestrict π_H.toHom V) π_H.toHom V.ι
        (isPullback_morphismRestrict π_H.toHom V).flip
        (inferInstance : Flat π_H.toHom) π_H.finite ((A1SpecIso K).inv.base p₀)
    have h4 : (Scheme.Hom.finrank π_H.toHom) (V.ι.base ((A1SpecIso K).inv.base p₀)) = π_H.deg :=
      π_H.finrank_eq _
    rw [h1', h2, h3, h4, hdeg]
  exact ⟨hW, hne, hdom, hic, ⟨hfin_mod, hflat_mod, halg_rank.trans hgeom_rank⟩, hcomm⟩

/-! ## Section 2: Quadratic Basis and Completing the Square over `K[X]` -/

/-- Any finite flat rank-2 domain `B` over `K[X]` (`CharZero K`) has a `K[X]`-basis `{1, y}`
with `y² ∈ K[X]`. -/
lemma quadratic_basis_and_square_completion {K : Type u} [Field K] [CharZero K]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.Flat (Polynomial K) B]
    (hrank : Module.finrank (FractionRing (Polynomial K))
      (TensorProduct (Polynomial K) (FractionRing (Polynomial K)) B) = 2) :
    ∃ (g : Polynomial K) (y : B),
      y ^ 2 = algebraMap (Polynomial K) B g ∧
      (∀ b : B, ∃ a₀ a₁ : Polynomial K,
        b = algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y) ∧
      (∀ a₀ a₁ : Polynomial K,
        algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y = 0 →
          a₀ = 0 ∧ a₁ = 0) := by
  let S₀ : Submodule (Polynomial K) B := (Algebra.linearMap (Polynomial K) B).range
  have _ : IsBezout (Polynomial K) := IsBezout.of_isPrincipalIdealRing (Polynomial K)
  have htfB : Module.IsTorsionFree (Polynomial K) B :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mpr
      ((Module.Flat.flat_iff_torsion_eq_bot_of_isBezout (R := Polynomial K) (M := B)).mp
        inferInstance)
  have hinj : Function.Injective (algebraMap (Polynomial K) B) :=
    (Module.isTorsionFree_iff_algebraMap_injective (R := Polynomial K) (A := B)).mp htfB
  have _ : Module.Free (Polynomial K) B :=
    Module.free_of_finite_type_torsion_free' (R := Polynomial K) (M := B)
  have _ : Module.Finite (Polynomial K) (B ⧸ S₀) := Module.Finite.quotient (Polynomial K) S₀
  have htfM : Module.IsTorsionFree (Polynomial K) (B ⧸ S₀) := by
    rw [Submodule.isTorsionFree_iff_torsion_eq_bot, eq_bot_iff]
    intro m hm
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective S₀ m
    rw [Submodule.mem_torsion_iff] at hm
    obtain ⟨p, hp⟩ := hm
    have hp0 : (p : Polynomial K) ≠ 0 := nonZeroDivisors.coe_ne_zero p
    have hmem : (p : Polynomial K) • b ∈ S₀ := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      exact hp
    obtain ⟨q, hq⟩ := hmem
    change algebraMap (Polynomial K) B q = (p : Polynomial K) • b at hq
    rw [Algebra.smul_def] at hq
    let g₀ : Polynomial K →+* FractionRing B :=
      (algebraMap B (FractionRing B)).comp (algebraMap (Polynomial K) B)
    have hg₀ : Function.Injective g₀ := (IsFractionRing.injective B (FractionRing B)).comp hinj
    let j : FractionRing (Polynomial K) →+* FractionRing B := IsFractionRing.lift hg₀
    have hj_inj : Function.Injective j := RingHom.injective j
    have hj_app : ∀ a : Polynomial K,
        j (algebraMap (Polynomial K) (FractionRing (Polynomial K)) a) = g₀ a :=
      fun a => IsFractionRing.lift_algebraMap (K := FractionRing (Polynomial K)) hg₀ a
    let x : FractionRing (Polynomial K) :=
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) q /
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) p
    have hjx : j x = algebraMap B (FractionRing B) b := by
      dsimp only [x]
      rw [map_div₀, hj_app q, hj_app p]
      have hgp : g₀ p ≠ 0 := fun h0 => hp0 (hg₀ (h0.trans (map_zero g₀).symm))
      have hmul : g₀ q = g₀ p * algebraMap B (FractionRing B) b := by
        dsimp only [g₀]
        rw [RingHom.comp_apply, RingHom.comp_apply, hq, map_mul]
      rw [hmul, mul_div_cancel_left₀ _ hgp]
    have _ : Algebra.IsIntegral (Polynomial K) B := Algebra.IsIntegral.of_finite (Polynomial K) B
    obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := Polynomial K) b
    have hint_x : IsIntegral (Polynomial K) x := by
      refine ⟨P, hP_monic, ?_⟩
      apply hj_inj
      rw [map_zero, Polynomial.hom_eval₂]
      have hcomp_j : j.comp (algebraMap (Polynomial K) (FractionRing (Polynomial K))) = g₀ :=
        RingHom.ext hj_app
      rw [hcomp_j, hjx]
      have h := congrArg (algebraMap B (FractionRing B)) hP_eval
      rw [map_zero, Polynomial.hom_eval₂] at h
      exact h
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_x
    have hb_eq : algebraMap (Polynomial K) B r = b := by
      apply IsFractionRing.injective B (FractionRing B)
      change g₀ r = algebraMap B (FractionRing B) b
      rw [← hj_app r, hr, hjx]
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact ⟨r, hb_eq⟩
  have _ : Module.Free (Polynomial K) (B ⧸ S₀) :=
    Module.free_of_finite_type_torsion_free' (R := Polynomial K) (M := B ⧸ S₀)
  have hrankB : Module.finrank (Polynomial K) B = 2 := by
    have _ := IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors (Polynomial K))
      (FractionRing (Polynomial K)) (M := B)
    have hloc := Module.finrank_of_isLocalizedModule_of_free (FractionRing (Polynomial K))
      (nonZeroDivisors (Polynomial K))
      (TensorProduct.mk (Polynomial K) (FractionRing (Polynomial K)) B 1)
    exact hloc.symm.trans hrank
  have hrankS₀ : Module.finrank (Polynomial K) S₀ = 1 := by
    let eS₀ : Polynomial K ≃ₗ[Polynomial K] S₀ :=
      LinearEquiv.ofInjective (Algebra.linearMap (Polynomial K) B) hinj
    rw [← eS₀.finrank_eq, Module.finrank_self (Polynomial K)]
  have _ : HasRankNullity.{u, u} (Polynomial K) := IsDomain.hasRankNullity
  have hrankM_add : Module.finrank (Polynomial K) (B ⧸ S₀) + Module.finrank (Polynomial K) S₀ =
      Module.finrank (Polynomial K) B :=
    Submodule.finrank_quotient_add_finrank S₀
  have hrankM : Module.finrank (Polynomial K) (B ⧸ S₀) = 1 := by omega
  let bM : Module.Basis (Fin 1) (Polynomial K) (B ⧸ S₀) :=
    Module.finBasisOfFinrankEq (Polynomial K) (B ⧸ S₀) hrankM
  obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective S₀ (bM 0)
  have hspan₀ : ∀ b : B, ∃ a₀ a₁ : Polynomial K,
      b = algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y₀ := by
    intro b
    let a₁ : Polynomial K := bM.repr (Submodule.Quotient.mk b) 0
    have hmk : Submodule.Quotient.mk (p := S₀) b =
        Submodule.Quotient.mk (p := S₀) (a₁ • y₀) := by
      have hsum := (bM.sum_repr (Submodule.Quotient.mk b)).symm
      rw [Fin.sum_univ_one] at hsum
      rw [hsum, ← hy₀, Submodule.Quotient.mk_smul]
    have hdiff : b - a₁ • y₀ ∈ S₀ := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hmk, sub_self]
    obtain ⟨a₀, ha₀⟩ := hdiff
    refine ⟨a₀, a₁, ?_⟩
    change algebraMap (Polynomial K) B a₀ = b - a₁ • y₀ at ha₀
    rw [Algebra.smul_def] at ha₀
    rw [ha₀]
    ring
  have hind₀ : ∀ a₀ a₁ : Polynomial K,
      algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y₀ = 0 →
        a₀ = 0 ∧ a₁ = 0 := by
    intro a₀ a₁ h
    have ha₁ : a₁ = 0 := by
      have hq : Submodule.Quotient.mk (p := S₀)
          (algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y₀) = 0 := by
        rw [h, Submodule.Quotient.mk_zero]
      rw [Submodule.Quotient.mk_add] at hq
      have h0 : Submodule.Quotient.mk (p := S₀) (algebraMap (Polynomial K) B a₀) = 0 :=
        (Submodule.Quotient.mk_eq_zero S₀).mpr ⟨a₀, rfl⟩
      rw [h0, zero_add, ← Algebra.smul_def, Submodule.Quotient.mk_smul, hy₀] at hq
      have hrepr := congrArg bM.repr hq
      rw [map_smul, bM.repr_self, map_zero, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_zero] at hrepr
      exact hrepr
    subst ha₁
    rw [map_zero, zero_mul, add_zero] at h
    exact ⟨hinj (h.trans (map_zero (algebraMap (Polynomial K) B)).symm), rfl⟩
  obtain ⟨c₀, c₁, hc⟩ := hspan₀ (y₀ ^ 2)
  let h : Polynomial K := Polynomial.C (2 : K)⁻¹ * c₁
  let y : B := y₀ - algebraMap (Polynomial K) B h
  let g : Polynomial K := c₀ + h ^ 2
  have h2K : (2 : K) ≠ 0 := by norm_num
  have h2h : 2 * h = c₁ := by
    dsimp only [h]
    rw [← mul_assoc,
      show (2 : Polynomial K) = Polynomial.C (2 : K) from (map_ofNat Polynomial.C 2).symm,
      ← Polynomial.C_mul, mul_inv_cancel₀ h2K, Polynomial.C_1, one_mul]
  have hy_sq : y ^ 2 = algebraMap (Polynomial K) B g := by
    dsimp only [y, g]
    calc (y₀ - algebraMap (Polynomial K) B h) ^ 2
        = y₀ ^ 2 - 2 * algebraMap (Polynomial K) B h * y₀ +
            (algebraMap (Polynomial K) B h) ^ 2 := by ring
      _ = (algebraMap (Polynomial K) B c₀ + algebraMap (Polynomial K) B c₁ * y₀) -
            2 * algebraMap (Polynomial K) B h * y₀ +
            (algebraMap (Polynomial K) B h) ^ 2 := by rw [hc]
      _ = algebraMap (Polynomial K) B (c₀ + h ^ 2) := by
            rw [← h2h, map_add, map_mul, map_ofNat, map_pow]; ring
  have hspan : ∀ b : B, ∃ a₀ a₁ : Polynomial K,
      b = algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y := by
    intro b
    obtain ⟨a₀, a₁, hb⟩ := hspan₀ b
    refine ⟨a₀ + a₁ * h, a₁, ?_⟩
    rw [hb, map_add, map_mul]
    dsimp only [y]
    ring
  have hind : ∀ a₀ a₁ : Polynomial K,
      algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y = 0 →
        a₀ = 0 ∧ a₁ = 0 := by
    intro a₀ a₁ heq
    have heq' : algebraMap (Polynomial K) B (a₀ - a₁ * h) +
        algebraMap (Polynomial K) B a₁ * y₀ = 0 := by
      rw [map_sub, map_mul]
      calc algebraMap (Polynomial K) B a₀ -
              algebraMap (Polynomial K) B a₁ * algebraMap (Polynomial K) B h +
              algebraMap (Polynomial K) B a₁ * y₀
          = algebraMap (Polynomial K) B a₀ +
              algebraMap (Polynomial K) B a₁ * (y₀ - algebraMap (Polynomial K) B h) := by ring
        _ = 0 := heq
    obtain ⟨h1, h2⟩ := hind₀ (a₀ - a₁ * h) a₁ heq'
    refine ⟨?_, h2⟩
    rw [h2, zero_mul, sub_zero] at h1
    exact h1
  exact ⟨g, y, hy_sq, hspan, hind⟩

/-! ## Section 3: Squarefreeness from Integral Closedness and `hyperellipticLift` Isomorphism -/

/-- If `B` is an integrally closed domain over `K[X]` with `K[X]`-basis `{1, y}` satisfying
`y² = g(X)`, then `g ≠ 0` and `g` is squarefree. -/
lemma squarefree_of_quadratic_basis {K : Type u} [Field K]
    {B : Type u} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra (Polynomial K) B] (g : Polynomial K) (y : B)
    (hy_sq : y ^ 2 = algebraMap (Polynomial K) B g)
    (hspan : ∀ b : B, ∃ a₀ a₁ : Polynomial K,
      b = algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y)
    (hind : ∀ a₀ a₁ : Polynomial K,
      algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y = 0 →
        a₀ = 0 ∧ a₁ = 0) :
    g ≠ 0 ∧ Squarefree g := by
  let ι : Polynomial K →+* B := algebraMap (Polynomial K) B
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    refine (hind r 0 ?_).1
    rw [hr, map_zero, zero_mul, add_zero]
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hy2 : y ^ 2 = 0 := by rw [hy_sq, hg0, map_zero]
    have hy0 : y = 0 := sq_eq_zero_iff.mp hy2
    have h01 : ι 0 + ι 1 * y = 0 := by rw [map_zero, hy0, mul_zero, add_zero]
    exact one_ne_zero (hind 0 1 h01).2
  refine ⟨hg_ne, ?_⟩
  intro h hh
  rcases hh with ⟨q₀, hq₀⟩
  have hh_ne : h ≠ 0 := by
    intro h0
    apply hg_ne
    rw [hq₀, h0, zero_mul, zero_mul]
  let F := FractionRing B
  let ιB : B →+* F := algebraMap B F
  have hιB_inj : Function.Injective ιB := IsFractionRing.injective B F
  have hιh_ne : ι h ≠ 0 := fun h0 => hh_ne (hι_inj (h0.trans (map_zero ι).symm))
  have hhF_ne : ιB (ι h) ≠ 0 := fun h0 => hιh_ne (hιB_inj (h0.trans (map_zero ιB).symm))
  let z : F := ιB y * (ιB (ι h))⁻¹
  have hz_sq : z ^ 2 = ιB (ι q₀) := by
    have hg_map : ιB (ι g) = ιB (ι h) ^ 2 * ιB (ι q₀) := by
      rw [hq₀, map_mul, map_mul, map_mul, map_mul, sq]
    calc z ^ 2
        = ιB y ^ 2 * ((ιB (ι h))⁻¹) ^ 2 := by ring
      _ = ιB (y ^ 2) * ((ιB (ι h)) ^ 2)⁻¹ := by rw [map_pow, inv_pow]
      _ = ιB (ι g) * ((ιB (ι h)) ^ 2)⁻¹ := by rw [hy_sq]
      _ = (ιB (ι h) ^ 2 * ιB (ι q₀)) * ((ιB (ι h)) ^ 2)⁻¹ := by rw [hg_map]
      _ = ιB (ι q₀) * (ιB (ι h) ^ 2 * ((ιB (ι h)) ^ 2)⁻¹) := by ring
      _ = ιB (ι q₀) * 1 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hhF_ne)]
      _ = ιB (ι q₀) := mul_one _
  have hz_int : IsIntegral B z := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (ι q₀), Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr hz_sq
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz_int
  have hhw : ι h * w = y := by
    apply hιB_inj
    calc ιB (ι h * w)
        = ιB (ι h) * ιB w := map_mul ιB _ _
      _ = ιB (ι h) * z := by rw [hw]
      _ = ιB (ι h) * (ιB y * (ιB (ι h))⁻¹) := rfl
      _ = ιB y * (ιB (ι h) * (ιB (ι h))⁻¹) := by ring
      _ = ιB y * 1 := by rw [mul_inv_cancel₀ hhF_ne]
      _ = ιB y := mul_one _
  obtain ⟨r, s, rfl⟩ := hspan w
  have hrel : ι (h * r) + ι (h * s - 1) * y = 0 := by
    calc ι (h * r) + ι (h * s - 1) * y
        = ι h * ι r + (ι h * ι s - 1) * y := by rw [map_mul, map_sub, map_mul, map_one]
      _ = ι h * (ι r + ι s * y) - y := by ring
      _ = y - y := by rw [hhw]
      _ = 0 := sub_self y
  have hhs : h * s = 1 := sub_eq_zero.mp (hind (h * r) (h * s - 1) hrel).2
  exact isUnit_iff_exists_inv.mpr ⟨s, hhs⟩

/-- `hyperellipticLift c f y hy` is bijective whenever `{1, y}` is a `K[X]`-basis of `B`. -/
lemma hyperellipticLift_bijective {K : Type u} [Field K]
    {B : Type u} [CommRing B] [Algebra (Polynomial K) B]
    (c : K) (f : Polynomial K) (y : B)
    (hy : y ^ 2 = algebraMap (Polynomial K) B (Polynomial.C c * f))
    (hspan : ∀ b : B, ∃ a₀ a₁ : Polynomial K,
      b = algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y)
    (hind : ∀ a₀ a₁ : Polynomial K,
      algebraMap (Polynomial K) B a₀ + algebraMap (Polynomial K) B a₁ * y = 0 →
        a₀ = 0 ∧ a₁ = 0) :
    Function.Bijective (hyperellipticLift c f y hy) := by
  let ψ := hyperellipticLift c f y hy
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective u
    let q : Polynomial (Polynomial K) := Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * f)
    have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
    have hq_deg : q.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    have hq_ne_one : q ≠ 1 := by
      intro h1
      have hd := congrArg Polynomial.natDegree h1
      rw [hq_deg, Polynomial.natDegree_one] at hd
      omega
    let R := P %ₘ q
    let Q := P /ₘ q
    have hdiv : R + q * Q = P := Polynomial.modByMonic_add_div P q
    have hR_deg : R.natDegree < 2 := by
      rw [← hq_deg]
      exact Polynomial.natDegree_modByMonic_lt P hq_monic hq_ne_one
    have hR_sum : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
      have hs := Polynomial.as_sum_range_C_mul_X_pow' R hR_deg
      simpa [Finset.sum_range_succ, Finset.sum_range_zero] using hs
    have hq_mk : hyperellipticMk c f q = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
    have hP_mk : hyperellipticMk c f P =
        algebraMap (Polynomial K) (HyperellipticAffineRing c f) (R.coeff 0) +
          algebraMap (Polynomial K) (HyperellipticAffineRing c f) (R.coeff 1) *
            hyperellipticY c f := by
      calc hyperellipticMk c f P
          = hyperellipticMk c f (R + q * Q) := by rw [hdiv]
        _ = hyperellipticMk c f R + hyperellipticMk c f q * hyperellipticMk c f Q := by
              rw [map_add, map_mul]
        _ = hyperellipticMk c f R := by rw [hq_mk, zero_mul, add_zero]
        _ = hyperellipticMk c f (Polynomial.C (R.coeff 0) +
              Polynomial.C (R.coeff 1) * Polynomial.X) := by rw [← hR_sum]
        _ = algebraMap (Polynomial K) (HyperellipticAffineRing c f) (R.coeff 0) +
              algebraMap (Polynomial K) (HyperellipticAffineRing c f) (R.coeff 1) *
                hyperellipticY c f := by
              rw [map_add, map_mul]; rfl
    have hψY : ψ (hyperellipticY c f) = y := hyperellipticLift_Y c f y hy
    have hψR : algebraMap (Polynomial K) B (R.coeff 0) +
        algebraMap (Polynomial K) B (R.coeff 1) * y = 0 := by
      have h1 : ψ (hyperellipticMk c f P) = 0 := hu
      rw [hP_mk, map_add, map_mul, ψ.commutes, ψ.commutes, hψY] at h1
      exact h1
    obtain ⟨hc0, hc1⟩ := hind (R.coeff 0) (R.coeff 1) hψR
    change hyperellipticMk c f P = 0
    rw [hP_mk, hc0, hc1, map_zero, zero_mul, add_zero]
  · intro b
    have hψY : ψ (hyperellipticY c f) = y := hyperellipticLift_Y c f y hy
    obtain ⟨a₀, a₁, rfl⟩ := hspan b
    refine ⟨algebraMap (Polynomial K) (HyperellipticAffineRing c f) a₀ +
      algebraMap (Polynomial K) (HyperellipticAffineRing c f) a₁ * hyperellipticY c f, ?_⟩
    rw [map_add, map_mul, ψ.commutes, ψ.commutes, hψY]

/-! ## Section 4: Positive Degree from Geometric Integrality of `H` -/

/-- Geometric integrality of `H` rules out constant `f` (`f.natDegree = 0`) in an affine
hyperelliptic model `y² = c·f(x)` over `K` (`CharZero K`). -/
lemma deg_pos_of_geomIntegral {K : Type u} [Field K] [CharZero K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (c : K) (f : Polynomial K) (hc : c ≠ 0) (hf_monic : f.Monic)
    (e : (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))).toScheme ≅
      Spec (.of (HyperellipticAffineRing c f)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial K) (HyperellipticAffineRing c f))) =
      π_H.toHom.resLE (A1Open (Spec (.of K)))
        (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of K))) le_rfl ≫
        (A1SpecIso K).hom) :
    1 ≤ f.natDegree := by
  classical
  by_contra hdeg
  have hdeg0 : f.natDegree = 0 := by omega
  have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_monic hdeg0
  let V : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K))
  let W : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ V
  let R := HyperellipticAffineRing c f
  let g_R : Spec (.of R) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K R))
  have he_K : e.hom ≫ g_R = W.ι ≫ H.str := by
    have h1 : e.hom ≫ g_R =
        (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) R))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
      dsimp only [g_R]
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h2 : (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) R))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) =
        (π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) :=
      congrArg (fun x => x ≫ _) he
    have h3 : (π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) =
        π_H.toHom.resLE V W le_rfl ≫ (V.ι ≫ (projectiveLine K).str) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun x => π_H.toHom.resLE V W le_rfl ≫ x) (ddmmA1SpecIso_hom_over K))
    have h4 : π_H.toHom.resLE V W le_rfl ≫ (V.ι ≫ (projectiveLine K).str) = W.ι ≫ H.str := by
      have hres : π_H.toHom.resLE V W le_rfl = π_H.toHom ∣_ V := by
        dsimp only [W]
        exact Scheme.Hom.resLE_eq_morphismRestrict π_H.toHom
      have hpb_V : (π_H.toHom ∣_ V) ≫ V.ι = W.ι ≫ π_H.toHom := by
        dsimp only [W]
        exact (isPullback_morphismRestrict π_H.toHom V).w
      rw [hres, ← Category.assoc, hpb_V, Category.assoc, π_H.over]
    exact h1.trans (h2.trans (h3.trans h4))
  let k := AlgebraicClosure K
  have _ : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (algebraMap K k c)
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    have hc_map : algebraMap K k c = 0 := by rw [hs, hs0, mul_zero]
    exact hc ((algebraMap K k).injective (hc_map.trans (map_zero _).symm))
  have h2s_ne0 : (2 : k) * s ≠ 0 := mul_ne_zero (by norm_num) hs_ne0
  let evX : Polynomial K →ₐ[K] k := Polynomial.aeval (0 : k)
  let mkAlg : ∀ (t : k), t * t = algebraMap K k c → (R →ₐ[K] k) := fun t ht =>
    let φ : Polynomial (Polynomial K) →+* k := Polynomial.eval₂RingHom evX.toRingHom t
    let ψ : R →+* k :=
      Ideal.Quotient.lift (hyperellipticIdeal c f) φ (fun a ha => by
        obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton.mp ha
        rw [map_mul]
        have hq : φ (Polynomial.X ^ 2 - Polynomial.C (Polynomial.C c * f)) = 0 := by
          have hcf : Polynomial.C c * f = Polynomial.C c := by rw [hf1, mul_one]
          rw [hcf]
          simp only [φ, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
            Polynomial.eval₂_C]
          change t ^ 2 - evX (Polynomial.C c) = 0
          dsimp only [evX]
          rw [Polynomial.aeval_C, sq, ht, sub_self]
        rw [hq, zero_mul])
    { toRingHom := ψ
      commutes' := fun a => by
        change Ideal.Quotient.lift _ φ _ (Ideal.Quotient.mk _ (Polynomial.C (Polynomial.C a))) = _
        rw [Ideal.Quotient.lift_mk]
        dsimp only [φ]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact evX.commutes a }
  let y_bar : R := hyperellipticY c f
  have hy_bar2 : y_bar ^ 2 = algebraMap K R c := by
    dsimp only [y_bar]
    have hcf : Polynomial.C c * f = Polynomial.C c := by rw [hf1, mul_one]
    rw [hyperellipticY_sq, hcf]
    rfl
  have hmk_val : ∀ (t : k) (ht : t * t = algebraMap K k c), mkAlg t ht y_bar = t := fun t ht => by
    dsimp only [mkAlg, y_bar, hyperellipticY, hyperellipticMk]
    change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ Polynomial.X) = t
    rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have h_contra : ∀ (R' : Type u) [CommRing R'] [Algebra K R']
      (e' : W.toScheme ≅ Spec (.of R'))
      (he' : e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K R')) = W.ι ≫ H.str)
      (yb : R') (hyb : yb ^ 2 = algebraMap K R' c)
      (α_pos α_neg : R' →ₐ[K] k) (hα_pos : α_pos yb = s) (hα_neg : α_neg yb = -s),
      False := by
    intro R' _ _ e' he' yb hyb α_pos α_neg hα_pos hα_neg
    let _ : CommRing (TensorProduct K k R') := Algebra.TensorProduct.instCommRing
    let _ : Algebra K (TensorProduct K k R') := Algebra.TensorProduct.leftAlgebra
    let _ : Algebra k (TensorProduct K k R') := Algebra.TensorProduct.leftAlgebra
    let g_R' : Spec (.of R') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K R'))
    let g_ext : Spec (.of k) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K k))
    let H_k := H.baseChange k
    let p_H : H_k.toScheme ⟶ H.toScheme := pullback.snd g_ext H.str
    let W_k : H_k.toScheme.Opens := p_H ⁻¹ᵁ W
    have hpb_Wk : IsPullback (W_k.ι ≫ pullback.fst g_ext H.str) (p_H ∣_ W)
        g_ext (W.ι ≫ H.str) :=
      (IsPullback.paste_vert
        (isPullback_morphismRestrict p_H W)
        (IsPullback.of_hasPullback g_ext H.str).flip).flip
    let iso_pb1 : W_k.toScheme ≅ pullback g_ext (W.ι ≫ H.str) := hpb_Wk.isoPullback
    let iso_pb2 : pullback g_ext (W.ι ≫ H.str) ≅ pullback g_ext (e'.hom ≫ g_R') :=
      pullback.congrHom rfl he'.symm
    let hom_pb3 : pullback g_ext (e'.hom ≫ g_R') ⟶ pullback g_ext g_R' :=
      pullback.map g_ext (e'.hom ≫ g_R') g_ext g_R' (𝟙 _) e'.hom (𝟙 _) (by simp) (by simp)
    let inv_pb3 : pullback g_ext g_R' ⟶ pullback g_ext (e'.hom ≫ g_R') :=
      pullback.map g_ext g_R' g_ext (e'.hom ≫ g_R') (𝟙 _) e'.inv (𝟙 _)
        (by simp) (by simp [← Category.assoc])
    let iso_pb3 : pullback g_ext (e'.hom ≫ g_R') ≅ pullback g_ext g_R' :=
      { hom := hom_pb3
        inv := inv_pb3
        hom_inv_id := by apply pullback.hom_ext <;> simp [hom_pb3, inv_pb3]
        inv_hom_id := by apply pullback.hom_ext <;> simp [hom_pb3, inv_pb3] }
    let iso_Wk : W_k.toScheme ≅ Spec (.of (TensorProduct K k R')) :=
      iso_pb1.trans (iso_pb2.trans (iso_pb3.trans (pullbackSpecIso K k R')))
    let iso_top_Wk : H_k.toScheme.presheaf.obj (op W_k) ≅ CommRingCat.of (TensorProduct K k R') :=
      W_k.topIso.symm ≪≫
        { hom := iso_Wk.inv.appTop
          inv := iso_Wk.hom.appTop
          hom_inv_id := by
            rw [← Scheme.Hom.comp_appTop, iso_Wk.hom_inv_id, Scheme.Hom.id_appTop]
          inv_hom_id := by
            rw [← Scheme.Hom.comp_appTop, iso_Wk.inv_hom_id, Scheme.Hom.id_appTop] } ≪≫
        Scheme.ΓSpecIso (.of (TensorProduct K k R'))
    let e_ring : H_k.toScheme.presheaf.obj (op W_k) ≃+* TensorProduct K k R' :=
      Iso.commRingCatIsoToRingEquiv iso_top_Wk
    let ψ_pos : TensorProduct K k R' →ₐ[k] k :=
      Algebra.TensorProduct.lift (AlgHom.id k k) α_pos (fun _ _ => Commute.all _ _)
    let ψ_neg : TensorProduct K k R' →ₐ[k] k :=
      Algebra.TensorProduct.lift (AlgHom.id k k) α_neg (fun _ _ => Commute.all _ _)
    have h_nontriv : Nontrivial (TensorProduct K k R') := by
      refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
      have h1 := congrArg ψ_pos h10
      rw [map_one, map_zero] at h1
      exact one_ne_zero h1
    let _ : Nonempty (Spec (.of (TensorProduct K k R'))) := inferInstance
    let _ : Nonempty W_k := ⟨iso_Wk.inv.base (Classical.arbitrary _)⟩
    have _ : IsIntegral H_k.toScheme := SimplyBranched.smoothCurve_isIntegral H_k
    have _ : IsDomain (H_k.toScheme.presheaf.obj (op W_k)) := IsIntegral.component_integral W_k
    have _ : IsDomain (TensorProduct K k R') :=
      MulEquiv.isDomain (H_k.toScheme.presheaf.obj (op W_k)) e_ring.symm.toMulEquiv
    let y : TensorProduct K k R' := (1 : k) ⊗ₜ[K] yb
    let s_k : TensorProduct K k R' := s ⊗ₜ[K] (1 : R')
    have hy_add_ne : y + s_k ≠ 0 := by
      intro h0
      have hval := congrArg ψ_pos h0
      rw [map_zero, map_add] at hval
      have hv1 : ψ_pos y = s := by
        dsimp only [ψ_pos, y]
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul, hα_pos]
      have hv2 : ψ_pos s_k = s := by
        dsimp only [ψ_pos, s_k]
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one]
      rw [hv1, hv2, ← two_mul] at hval
      exact h2s_ne0 hval
    have hy_sub_ne : y - s_k ≠ 0 := by
      intro h0
      have hval := congrArg ψ_neg h0
      rw [map_zero, map_sub] at hval
      have hv1 : ψ_neg y = -s := by
        dsimp only [ψ_neg, y]
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, one_mul, hα_neg]
      have hv2 : ψ_neg s_k = s := by
        dsimp only [ψ_neg, s_k]
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one]
      rw [hv1, hv2] at hval
      have hval' : (2 : k) * s = 0 := by linear_combination -hval
      exact h2s_ne0 hval'
    have hy2 : y ^ 2 = (algebraMap K k c) ⊗ₜ[K] (1 : R') := by
      calc y ^ 2
          = ((1 : k) ^ 2) ⊗ₜ[K] (yb ^ 2) := Algebra.TensorProduct.tmul_pow (1 : k) yb 2
        _ = (1 : k) ⊗ₜ[K] (algebraMap K R' c) := by rw [one_pow, hyb]
        _ = (1 : k) ⊗ₜ[K] (c • (1 : R')) := by rw [Algebra.smul_def, mul_one]
        _ = (c • (1 : k)) ⊗ₜ[K] (1 : R') := (TensorProduct.smul_tmul c (1 : k) (1 : R')).symm
        _ = (algebraMap K k c) ⊗ₜ[K] (1 : R') := by rw [Algebra.smul_def, mul_one]
    have hs_k2 : s_k ^ 2 = (algebraMap K k c) ⊗ₜ[K] (1 : R') := by
      calc s_k ^ 2
          = (s ^ 2) ⊗ₜ[K] ((1 : R') ^ 2) := Algebra.TensorProduct.tmul_pow s (1 : R') 2
        _ = (s * s) ⊗ₜ[K] (1 : R') := by rw [sq, one_pow]
        _ = (algebraMap K k c) ⊗ₜ[K] (1 : R') := by rw [← hs]
    have hmul0 : (y - s_k) * (y + s_k) = 0 := by
      calc (y - s_k) * (y + s_k)
          = y ^ 2 - s_k ^ 2 := by ring
        _ = 0 := by rw [hy2, hs_k2, sub_self]
    exact mul_ne_zero hy_sub_ne hy_add_ne hmul0
  exact h_contra R e he_K y_bar hy_bar2 (mkAlg s hs.symm)
    (mkAlg (-s) (by rw [neg_mul_neg]; exact hs.symm))
    (hmk_val s hs.symm) (hmk_val (-s) (by rw [neg_mul_neg]; exact hs.symm))

/-! ## Section 5: Main Theorem — Existence of an Affine Hyperelliptic Model -/

/-- Every degree-2 cover `π_H : H → ℙ¹_K` of smooth curves over a field `K` of characteristic `0`
admits an affine hyperelliptic model `y² = c·f(x)` over `𝔸¹_K ⊆ ℙ¹_K` with `c ≠ 0`, `f` monic
separable, and `1 ≤ f.natDegree`. -/
theorem exists_hyperelliptic_affine_model {K : Type u} [Field K] [CharZero K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hdeg : π_H.deg = 2) :
    ∃ (c : K) (f : Polynomial K), IsHyperellipticAffineModel π_H c f := by
  classical
  let V := A1Open (Spec (.of K))
  let W : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ V
  let B := H.toScheme.presheaf.obj (op W)
  let φ : CommRingCat.of (Polynomial K) ⟶ B :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
      (π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom).appTop ≫ W.topIso.hom
  obtain ⟨hW, _, hdom, hic, hmod, hcomm⟩ := affinePreimage_ring_properties π_H hdeg
  let _ : Algebra (Polynomial K) B := φ.hom.toAlgebra
  obtain ⟨hfin, hflat, hrank⟩ := hmod
  obtain ⟨g, y, hy_sq, hspan, hind⟩ :=
    quadratic_basis_and_square_completion (K := K) (B := B) hrank
  obtain ⟨hg_ne, hg_sq⟩ := squarefree_of_quadratic_basis (K := K) (B := B) g y hy_sq hspan hind
  let c : K := g.leadingCoeff
  let f : Polynomial K := Polynomial.C c⁻¹ * g
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit (inv_ne_zero hc).isUnit]
    exact inv_mul_cancel₀ hc
  have hcf_eq : Polynomial.C c * f = g := by
    dsimp only [f]
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul]
  have hf_sq : Squarefree f := by
    intro h hh
    apply hg_sq h
    rw [← hcf_eq]
    exact dvd_mul_of_dvd_right hh (Polynomial.C c)
  have _ : PerfectField K := PerfectField.ofCharZero
  have hf_sep : Polynomial.Separable f := PerfectField.separable_iff_squarefree.mpr hf_sq
  have hy_sq' : y ^ 2 = algebraMap (Polynomial K) B (Polynomial.C c * f) := by
    rw [hcf_eq]; exact hy_sq
  let eAlg : HyperellipticAffineRing c f ≃ₐ[Polynomial K] B :=
    AlgEquiv.ofBijective (hyperellipticLift c f y hy_sq')
      (hyperellipticLift_bijective c f y hy_sq' hspan hind)
  let e : W.toScheme ≅ Spec (.of (HyperellipticAffineRing c f)) :=
    hW.isoSpec.trans (Scheme.Spec.mapIso eAlg.toRingEquiv.toCommRingCatIso.op)
  have he : e.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial K) (HyperellipticAffineRing c f))) =
      π_H.toHom.resLE V W le_rfl ≫ (A1SpecIso K).hom := by
    change (hW.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom eAlg.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (Polynomial K) (HyperellipticAffineRing c f))) = _
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hcomp : eAlg.toRingHom.comp
        (algebraMap (Polynomial K) (HyperellipticAffineRing c f)) = φ.hom :=
      RingHom.ext fun p => eAlg.commutes p
    have hφ : CommRingCat.ofHom (eAlg.toRingHom.comp
        (algebraMap (Polynomial K) (HyperellipticAffineRing c f))) = φ := by
      ext1; exact hcomp
    rw [hφ]
    exact hcomm hW
  have hf_deg1 : 1 ≤ f.natDegree := deg_pos_of_geomIntegral π_H c f hc hf_monic e he
  exact ⟨c, f, hc, hf_monic, hf_sep, hf_deg1, ⟨⟨e, he⟩⟩⟩

end SimplyBranched.Conductors.DDMM
