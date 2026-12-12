/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticEquation
public import SimplyBranched.Conductors.DDMM.HyperellipticInfChart
public import SimplyBranched.Conductors.DDMM.HyperellipticInfDescent

/-!
# Even Degree at Infinity for Hyperelliptic Curves (`IsHyperellipticChartA1`)

Given an affine hyperelliptic model `y² = c·f(x)` for a cover `π_H : H → ℙ¹_K` over a field `K`
of characteristic `0` that is étale over `∞ = [0 : 1]`, this file proves that `f.natDegree` is
even and `2 ≤ f.natDegree`, and exports the combined chart theorem `exists_hyperelliptic_chart_A1`:

* `inf_chart_ring_from_model`: scheme-to-ring bridge on `W_∞ := π_H⁻¹(U_∞)`, showing
  `B_∞ := Γ(H, W_∞)` is an integrally closed finite `K[u]`-domain and constructing the overlap
  localization isomorphism `ψ : R₀[X⁻¹] ≃+* B_∞[u⁻¹]` with `ψ(X) · u = 1`.
* `odd_at_infinity_not_etale`: identifies the geometric fibre over `∞` with
  `Spec (QuadExt Ω 0)` when `g(0) = 0`, contradicting `π_H.isEtaleAtGeomPoint (infinityGeomPoint K)`
  via `finrank_geomFibre_eq_deg` and `sum_ramificationIdx_eq_deg`.
* `even_deg_of_etale_at_infinity`: deduces `Even f.natDegree ∧ 2 ≤ f.natDegree`.
* `exists_hyperelliptic_chart_A1`: combines `exists_hyperelliptic_affine_model` and
  `even_deg_of_etale_at_infinity`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped TensorProduct

universe u

/-! ## Section 1: Scheme-to-Ring Bridge on `π_H⁻¹(U_∞)` -/

/-- On `W_∞ := π_H⁻¹(U_∞)`, the coordinate ring `B_∞ := Γ(H, W_∞)` is an integrally closed finite
`K[u]`-domain with `W_∞ ≅ Spec B_∞` over `eInf`, and its localization away from `u` is
ring-isomorphic over `K` to `(HyperellipticAffineRing c f)[X⁻¹]` with `X · u = 1`. -/
lemma inf_chart_ring_from_model {K : Type u} [Field K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (c : K) (f : Polynomial K) (hmodel : IsHyperellipticAffineModel π_H c f)
    (eInf : (InfChart (Spec (.of K))).opensRange.toScheme ≅ Spec (.of (Polynomial K)))
    (heInf_over : eInf.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
      (InfChart (Spec (.of K))).opensRange.ι ≫ (projectiveLine K).str)
    (heInf_bo1 : A1Open (Spec (.of K)) ⊓ (InfChart (Spec (.of K))).opensRange =
      (projectiveLine K).toScheme.basicOpen (A1Coord K))
    (heInf_bo2 : A1Open (Spec (.of K)) ⊓ (InfChart (Spec (.of K))).opensRange =
      (projectiveLine K).toScheme.basicOpen
        ((InfChart (Spec (.of K))).opensRange.topIso.hom
          (eInf.hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X))))
    (heInf_mul :
      ((projectiveLine K).toScheme.presheaf.map
          (homOfLE (inf_le_left : A1Open (Spec (.of K)) ⊓
            (InfChart (Spec (.of K))).opensRange ≤ A1Open (Spec (.of K)))).op).hom (A1Coord K) *
        ((projectiveLine K).toScheme.presheaf.map
          (homOfLE (inf_le_right : A1Open (Spec (.of K)) ⊓
            (InfChart (Spec (.of K))).opensRange ≤
            (InfChart (Spec (.of K))).opensRange)).op).hom
          ((InfChart (Spec (.of K))).opensRange.topIso.hom
            (eInf.hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X))) = 1) :
    let U_inf := (InfChart (Spec (.of K))).opensRange
    let W_inf := π_H.toHom ⁻¹ᵁ U_inf
    let B_inf : Type u := ↑(H.toScheme.presheaf.obj (op W_inf))
    let _ : Algebra (Polynomial K) B_inf :=
      ((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
        eInf.hom.appTop ≫ U_inf.topIso.hom ≫ π_H.toHom.appLE U_inf W_inf le_rfl).hom.toAlgebra
    let R₀ := HyperellipticAffineRing c f
    let x_R0 : R₀ := hyperellipticX c f
    let ι₀ := algebraMap R₀ (Localization.Away x_R0)
    let u_B : B_inf := algebraMap (Polynomial K) B_inf Polynomial.X
    IsDomain B_inf ∧ IsIntegrallyClosed B_inf ∧ Module.Finite (Polynomial K) B_inf ∧
      (∃ eW_B : W_inf.toScheme ≅ Spec (.of B_inf),
        eW_B.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) B_inf)) =
          π_H.toHom.resLE U_inf W_inf le_rfl ≫ eInf.hom) ∧
      (∃ ψ : Localization.Away x_R0 ≃+* Localization.Away u_B,
        ψ (ι₀ x_R0) * algebraMap B_inf (Localization.Away u_B) u_B = 1 ∧
        ∀ a : K,
          ψ (ι₀ (algebraMap (Polynomial K) R₀ (Polynomial.C a))) =
            algebraMap B_inf (Localization.Away u_B)
              (algebraMap (Polynomial K) B_inf (Polynomial.C a))) := by
  let U_inf : (projectiveLine K).toScheme.Opens := (InfChart (Spec (.of K))).opensRange
  let eInf' : U_inf.toScheme ≅ Spec (.of (Polynomial K)) := eInf
  let W_inf : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ U_inf
  let B_inf : Type u := ↑(H.toScheme.presheaf.obj (op W_inf))
  let φ_inf : CommRingCat.of (Polynomial K) ⟶ H.toScheme.presheaf.obj (op W_inf) :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
      eInf'.hom.appTop ≫ U_inf.topIso.hom ≫ π_H.toHom.appLE U_inf W_inf le_rfl
  let _ : Algebra (Polynomial K) B_inf := φ_inf.hom.toAlgebra
  let R₀ := HyperellipticAffineRing c f
  let f₀ : Polynomial K →+* R₀ := algebraMap (Polynomial K) R₀
  let x_R0 : R₀ := hyperellipticX c f
  let ι₀ := algebraMap R₀ (Localization.Away x_R0)
  let u_B : B_inf := algebraMap (Polynomial K) B_inf Polynomial.X
  have hU_inf : IsAffineOpen U_inf :=
    @IsAffine.of_isIso _ _ eInf'.hom (Iso.isIso_hom eInf') inferInstance
  let p₀ : PrimeSpectrum (Polynomial K) := ⟨⊥, Ideal.isPrime_bot⟩
  let u_pt : U_inf.toScheme := eInf'.inv.base p₀
  have haff_hom : IsAffineHom π_H.toHom := @IsFinite.toIsAffineHom _ _ π_H.toHom π_H.finite
  have hW_inf : IsAffineOpen W_inf :=
    @IsAffineHom.isAffine_preimage _ _ π_H.toHom haff_hom U_inf hU_inf
  obtain ⟨x_pt, hx_pt⟩ := (inferInstance : Surjective π_H.toHom).surj u_pt.1
  have hne_W : Nonempty W_inf := ⟨⟨x_pt, by
    change π_H.toHom.base x_pt ∈ U_inf
    rw [hx_pt]
    exact u_pt.2⟩⟩
  have hint_H : IsIntegral H.toScheme := SimplyBranched.smoothCurve_isIntegral H
  have hdom : IsDomain B_inf := @IsIntegral.component_integral H.toScheme hint_H W_inf hne_W
  have hnorm_H : IsNormal H.toScheme := isNormal_of_smooth_over_field H.str
  have hic : IsIntegrallyClosed B_inf :=
    (@isNormal_iff_forall_affineOpen_normal H.toScheme hint_H).mp hnorm_H ⟨W_inf, hW_inf⟩ hne_W
  have hres_comm_inf : π_H.toHom.resLE U_inf W_inf le_rfl ≫ U_inf.ι = W_inf.ι ≫ π_H.toHom :=
    Scheme.Hom.resLE_comp_ι π_H.toHom le_rfl
  have htop_eq_inf : (π_H.toHom.resLE U_inf W_inf le_rfl).appTop ≫ W_inf.topIso.hom =
      U_inf.topIso.hom ≫ π_H.toHom.appLE U_inf W_inf le_rfl :=
    opens_topIso_hom_appTop_eq le_rfl (π_H.toHom.resLE U_inf W_inf le_rfl) hres_comm_inf
  let ψ_inf : CommRingCat.of (Polynomial K) ⟶ (projectiveLine K).toScheme.presheaf.obj (op U_inf) :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ eInf'.hom.appTop ≫ U_inf.topIso.hom
  let ψ_inf_inv : (projectiveLine K).toScheme.presheaf.obj (op U_inf) ⟶
      CommRingCat.of (Polynomial K) :=
    U_inf.topIso.inv ≫ eInf'.inv.appTop ≫ (Scheme.ΓSpecIso (.of (Polynomial K))).hom
  have hψ_inf_left : ψ_inf ≫ ψ_inf_inv = 𝟙 (CommRingCat.of (Polynomial K)) := by
    dsimp only [ψ_inf, ψ_inf_inv]
    have hE : eInf'.hom.appTop ≫ eInf'.inv.appTop =
        𝟙 ((Spec (.of (Polynomial K))).presheaf.obj (op ⊤)) := by
      rw [← Scheme.Hom.comp_appTop, eInf'.inv_hom_id]
      exact Scheme.Γ.map_id _
    rw [Category.assoc, Category.assoc, ← Category.assoc U_inf.topIso.hom, Iso.hom_inv_id,
      Category.id_comp, ← Category.assoc eInf'.hom.appTop, hE, Category.id_comp, Iso.inv_hom_id]
  have hψ_inf_right : ψ_inf_inv ≫ ψ_inf =
      𝟙 ((projectiveLine K).toScheme.presheaf.obj (op U_inf)) := by
    dsimp only [ψ_inf, ψ_inf_inv]
    have hE : eInf'.inv.appTop ≫ eInf'.hom.appTop = 𝟙 (U_inf.toScheme.presheaf.obj (op ⊤)) := by
      rw [← Scheme.Hom.comp_appTop, eInf'.hom_inv_id]
      exact Scheme.Γ.map_id _
    rw [Category.assoc, Category.assoc,
      ← Category.assoc (Scheme.ΓSpecIso (.of (Polynomial K))).hom, Iso.hom_inv_id,
      Category.id_comp, ← Category.assoc eInf'.inv.appTop, hE, Category.id_comp, Iso.inv_hom_id]
  have hψ_inf_bij : Function.Bijective ψ_inf.hom := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ψ_inf_inv.hom, ?_, ?_⟩
    · intro a
      exact congrArg (fun g : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of (Polynomial K) =>
        g.hom a) hψ_inf_left
    · intro b
      exact congrArg (fun g : (projectiveLine K).toScheme.presheaf.obj (op U_inf) ⟶
          (projectiveLine K).toScheme.presheaf.obj (op U_inf) =>
        g.hom b) hψ_inf_right
  have hψ_inf_fin : ψ_inf.hom.Finite :=
    RingHom.Finite.of_surjective ψ_inf.hom hψ_inf_bij.surjective
  have happ_fin : (π_H.toHom.appLE U_inf W_inf le_rfl).hom.Finite := by
    dsimp only [W_inf]
    rw [Scheme.Hom.appLE_eq_app]
    exact @IsFinite.finite_app _ _ π_H.toHom π_H.finite U_inf hU_inf
  have hφ_inf_eq : φ_inf = ψ_inf ≫ π_H.toHom.appLE U_inf W_inf le_rfl := by
    dsimp only [φ_inf, ψ_inf]
    rw [Category.assoc, Category.assoc]
  have hφ_inf_comp : φ_inf.hom = (π_H.toHom.appLE U_inf W_inf le_rfl).hom.comp ψ_inf.hom := by
    rw [hφ_inf_eq]; rfl
  have hfin_φ : φ_inf.hom.Finite := by
    rw [hφ_inf_comp]; exact RingHom.Finite.comp happ_fin hψ_inf_fin
  have hfin : Module.Finite (Polynomial K) B_inf := RingHom.finite_algebraMap.mp hfin_φ
  let eW_B : W_inf.toScheme ≅ Spec (.of B_inf) := hW_inf.isoSpec
  have heW_B : eW_B.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) B_inf)) =
      π_H.toHom.resLE U_inf W_inf le_rfl ≫ eInf'.hom := by
    have hmap_eq : CommRingCat.ofHom (algebraMap (Polynomial K) B_inf) = φ_inf :=
      CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
    rw [hmap_eq]
    apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ (eW_B.hom ≫ Spec.map φ_inf).appTop =
      (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
        (π_H.toHom.resLE U_inf W_inf le_rfl ≫ eInf'.hom).appTop
    have hcan : (Scheme.ΓSpecIso (.of B_inf)).inv ≫
          (Scheme.ΓSpecIso (H.toScheme.presheaf.obj (op W_inf))).hom =
        𝟙 (CommRingCat.of B_inf) :=
      Iso.inv_hom_id (Scheme.ΓSpecIso (.of B_inf))
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      hW_inf.isoSpec_hom_appTop, ← Category.assoc (Scheme.ΓSpecIso _).inv, hcan, Category.id_comp]
    dsimp only [φ_inf]
    have h_step : (eInf'.hom.appTop ≫ U_inf.topIso.hom ≫ π_H.toHom.appLE U_inf W_inf le_rfl) ≫
          W_inf.topIso.inv =
        eInf'.hom.appTop ≫ (π_H.toHom.resLE U_inf W_inf le_rfl).appTop := by
      rw [Category.assoc eInf'.hom.appTop, ← htop_eq_inf,
        Category.assoc (π_H.toHom.resLE U_inf W_inf le_rfl).appTop, Iso.hom_inv_id, Category.comp_id]
    rw [Scheme.Hom.comp_appTop,
      Category.assoc (Scheme.ΓSpecIso (.of (Polynomial K))).inv, h_step]
  let U₀ : (projectiveLine K).toScheme.Opens := A1Open (Spec (.of K))
  let A1_Iso : U₀.toScheme ≅ Spec (.of (Polynomial K)) := A1SpecIso K
  let W₀ : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ U₀
  let B₀ : Type u := ↑(H.toScheme.presheaf.obj (op W₀))
  obtain ⟨_, _, _, _, ⟨⟨e₀_raw, he₀_raw⟩⟩⟩ := hmodel
  let e₀ : W₀.toScheme ≅ Spec (.of R₀) := e₀_raw
  have he₀ : e₀.hom ≫ Spec.map (CommRingCat.ofHom f₀) =
      π_H.toHom.resLE U₀ W₀ le_rfl ≫ A1_Iso.hom := he₀_raw
  have hW₀ : IsAffineOpen W₀ := @IsAffine.of_isIso _ _ e₀.hom (Iso.isIso_hom e₀) inferInstance
  let e₀_top : (Spec (.of R₀)).presheaf.obj (op ⊤) ≅ W₀.toScheme.presheaf.obj (op ⊤) :=
    { hom := e₀.hom.appTop
      inv := e₀.inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, e₀.inv_hom_id]; exact Scheme.Γ.map_id _
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, e₀.hom_inv_id]; exact Scheme.Γ.map_id _ }
  let eR₀_cat : CommRingCat.of R₀ ≅ H.toScheme.presheaf.obj (op W₀) :=
    (Scheme.ΓSpecIso (.of R₀)).symm ≪≫ e₀_top ≪≫ W₀.topIso
  let eR₀ : R₀ ≃+* B₀ := Iso.commRingCatIsoToRingEquiv eR₀_cat
  have hres_comm_0 : π_H.toHom.resLE U₀ W₀ le_rfl ≫ U₀.ι = W₀.ι ≫ π_H.toHom :=
    Scheme.Hom.resLE_comp_ι π_H.toHom le_rfl
  have htop_eq_0 : (π_H.toHom.resLE U₀ W₀ le_rfl).appTop ≫ W₀.topIso.hom =
      U₀.topIso.hom ≫ π_H.toHom.appLE U₀ W₀ le_rfl :=
    opens_topIso_hom_appTop_eq le_rfl (π_H.toHom.resLE U₀ W₀ le_rfl) hres_comm_0
  have heR₀_comp : CommRingCat.ofHom f₀ ≫ eR₀_cat.hom =
      (Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
        A1_Iso.hom.appTop ≫ U₀.topIso.hom ≫ π_H.toHom.appLE U₀ W₀ le_rfl := by
    dsimp only [eR₀_cat, Iso.trans_hom, Iso.symm_hom, e₀_top]
    have hcomp0 : (π_H.toHom.resLE U₀ W₀ le_rfl ≫ A1_Iso.hom).appTop =
        A1_Iso.hom.appTop ≫ (π_H.toHom.resLE U₀ W₀ le_rfl).appTop :=
      Scheme.Hom.comp_appTop _ _
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Category.assoc (Spec.map (CommRingCat.ofHom f₀)).appTop, ← Scheme.Hom.comp_appTop,
      he₀, hcomp0, Category.assoc A1_Iso.hom.appTop, htop_eq_0]
  let x_W0 : B₀ := (π_H.toHom.appLE U₀ W₀ le_rfl).hom (A1Coord K)
  have heR₀_x : eR₀ x_R0 = x_W0 := by
    change (CommRingCat.ofHom f₀ ≫ eR₀_cat.hom).hom Polynomial.X = x_W0
    rw [heR₀_comp]
    rfl
  let S_K := Spec (.of K)
  let P_K := (projectiveLine K).toScheme
  have htop_U₀ : U₀ ≤ (projectiveLine K).str ⁻¹ᵁ ⊤ := le_top
  have htop_W₀ : W₀ ≤ H.str ⁻¹ᵁ ⊤ := le_top
  have htop_Uinf : U_inf ≤ (projectiveLine K).str ⁻¹ᵁ ⊤ := le_top
  have htop_Winf : W_inf ≤ H.str ⁻¹ᵁ ⊤ := le_top
  have h_congr_appLE : ∀ {X Y : Scheme} {f g : X ⟶ Y} (_ : f = g)
      {U : Y.Opens} {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U),
      f.appLE U V hf = g.appLE U V hg := by
    rintro X Y f _ rfl U V hf hg; rfl
  have hU_over : ∀ (U : (projectiveLine K).toScheme.Opens)
      (W : H.toScheme.Opens) (hUW : W ≤ π_H.toHom ⁻¹ᵁ U)
      (htopU : U ≤ (projectiveLine K).str ⁻¹ᵁ ⊤) (htopW : W ≤ H.str ⁻¹ᵁ ⊤),
      ((U.ι ≫ (projectiveLine K).str).appTop ≫ U.topIso.hom) ≫ π_H.toHom.appLE U W hUW =
        S_K.topIso.hom.appTop ≫ (⊤ : S_K.Opens).topIso.hom ≫ H.str.appLE ⊤ W htopW := by
    intro U W hUW htopU htopW
    let gU : U.toScheme ⟶ (⊤ : S_K.Opens).toScheme := (U.ι ≫ (projectiveLine K).str) ≫ S_K.topIso.inv
    have hgU : gU ≫ (⊤ : S_K.Opens).ι = U.ι ≫ (projectiveLine K).str := by
      dsimp only [gU]
      rw [Category.assoc, ← Scheme.topIso_hom S_K, Iso.inv_hom_id, Category.comp_id]
    have htopU' := opens_topIso_hom_appTop_eq htopU gU hgU
    have hgU_app : gU.appTop = S_K.topIso.inv.appTop ≫ (U.ι ≫ (projectiveLine K).str).appTop := by
      dsimp only [gU]; rw [Scheme.Hom.comp_appTop]
    rw [hgU_app, Category.assoc] at htopU'
    have hstrU : (U.ι ≫ (projectiveLine K).str).appTop ≫ U.topIso.hom =
        S_K.topIso.hom.appTop ≫ (⊤ : S_K.Opens).topIso.hom ≫ (projectiveLine K).str.appLE ⊤ U htopU := by
      have h1 := congrArg (fun m => S_K.topIso.hom.appTop ≫ m) htopU'
      rw [← Category.assoc S_K.topIso.hom.appTop, ← Scheme.Hom.comp_appTop, S_K.topIso.inv_hom_id,
        Scheme.Hom.id_appTop, Category.id_comp] at h1
      exact h1
    rw [hstrU, Category.assoc, Category.assoc]
    congr 1; congr 1
    exact (Scheme.Hom.appLE_comp_appLE π_H.toHom (projectiveLine K).str ⊤ U W htopU hUW).trans
      (h_congr_appLE π_H.over _ htopW)
  have hA1_over : A1_Iso.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
      U₀.ι ≫ (projectiveLine K).str := ddmmA1SpecIso_hom_over K
  have heInf_over' : eInf'.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
      U_inf.ι ≫ (projectiveLine K).str := heInf_over
  have heR₀_C : ∀ a : K,
      eR₀ (f₀ (Polynomial.C a)) =
        ((Scheme.ΓSpecIso (.of K)).inv ≫ S_K.topIso.hom.appTop ≫
          (⊤ : S_K.Opens).topIso.hom ≫ H.str.appLE ⊤ W₀ htop_W₀).hom a := by
    intro a
    change (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K) ≫
      CommRingCat.ofHom f₀ ≫ eR₀_cat.hom).hom a = _
    rw [heR₀_comp, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Category.assoc (Spec.map _).appTop, ← Scheme.Hom.comp_appTop, hA1_over,
      ← Category.assoc (U₀.ι ≫ (projectiveLine K).str).appTop,
      hU_over U₀ W₀ le_rfl htop_U₀ htop_W₀]
  have hBinf_C : ∀ a : K,
      algebraMap (Polynomial K) B_inf (Polynomial.C a) =
        ((Scheme.ΓSpecIso (.of K)).inv ≫ S_K.topIso.hom.appTop ≫
          (⊤ : S_K.Opens).topIso.hom ≫ H.str.appLE ⊤ W_inf htop_Winf).hom a := by
    intro a
    change (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K) ≫ φ_inf).hom a = _
    dsimp only [φ_inf]
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Category.assoc (Spec.map _).appTop, ← Scheme.Hom.comp_appTop, heInf_over',
      ← Category.assoc (U_inf.ι ≫ (projectiveLine K).str).appTop,
      hU_over U_inf W_inf le_rfl htop_Uinf htop_Winf]
  let U₀_inf : (projectiveLine K).toScheme.Opens := U₀ ⊓ U_inf
  let W₀_inf : H.toScheme.Opens := π_H.toHom ⁻¹ᵁ U₀_inf
  let B₀_inf : Type u := ↑(H.toScheme.presheaf.obj (op W₀_inf))
  let s_u : (projectiveLine K).toScheme.presheaf.obj (op U_inf) :=
    U_inf.topIso.hom.hom (eInf'.hom.appTop.hom
      ((Scheme.ΓSpecIso (.of (Polynomial K))).inv.hom Polynomial.X))
  have hu_B_eq : u_B = (π_H.toHom.appLE U_inf W_inf le_rfl).hom s_u := rfl
  have hbo1 : U₀_inf = P_K.basicOpen (A1Coord K) := heInf_bo1
  have hbo2 : U₀_inf = P_K.basicOpen s_u := heInf_bo2
  have hpre1 := Scheme.Hom.preimage_basicOpen π_H.toHom (A1Coord K)
  have hpre2 := Scheme.Hom.preimage_basicOpen π_H.toHom s_u
  have hW₀_inf_eq1 : W₀_inf = H.toScheme.basicOpen x_W0 := by
    dsimp only [W₀_inf]
    rw [hbo1]
    refine hpre1.trans ?_
    congr 1
    dsimp only [x_W0, W₀]
    rw [Scheme.Hom.appLE_eq_app]
  have hW₀_inf_eq2 : W₀_inf = H.toScheme.basicOpen u_B := by
    dsimp only [W₀_inf]
    rw [hbo2]
    refine hpre2.trans ?_
    congr 1
    dsimp only [W_inf]
    rw [hu_B_eq, Scheme.Hom.appLE_eq_app]
  let i₁ : W₀_inf ⟶ W₀ := homOfLE (π_H.toHom.preimage_mono inf_le_left)
  let i₂ : W₀_inf ⟶ W_inf := homOfLE (π_H.toHom.preimage_mono inf_le_right)
  have hloc₁ := hW₀.isLocalization_of_eq_basicOpen x_W0 i₁ hW₀_inf_eq1
  have hloc₂ := hW_inf.isLocalization_of_eq_basicOpen u_B i₂ hW₀_inf_eq2
  have hsub_map : Submonoid.map eR₀.toMonoidHom (Submonoid.powers x_R0) = Submonoid.powers x_W0 := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers heR₀_x
  have hψ₁_ex : ∃ ψ₁ : Localization.Away x_R0 ≃+* B₀_inf,
      ψ₁ (ι₀ x_R0) = (H.toScheme.presheaf.map i₁.op).hom x_W0 ∧
      ∀ a : K, ψ₁ (ι₀ (f₀ (Polynomial.C a))) =
        (H.toScheme.presheaf.map i₁.op).hom (eR₀ (f₀ (Polynomial.C a))) := by
    let alg₁ : Algebra B₀ B₀_inf := (H.toScheme.presheaf.map i₁.op).hom.toAlgebra
    have hloc₁' : @IsLocalization.Away B₀ _ x_W0 B₀_inf _ alg₁ := hloc₁
    let ψ₁ : Localization.Away x_R0 ≃+* B₀_inf :=
      @IsLocalization.ringEquivOfRingEquiv R₀ _ (Submonoid.powers x_R0) (Localization.Away x_R0)
        _ _ B₀ _ _ (Submonoid.powers x_W0) B₀_inf _ alg₁ hloc₁' eR₀ hsub_map
    refine ⟨ψ₁, ?_, ?_⟩
    · rw [← heR₀_x]
      exact @IsLocalization.ringEquivOfRingEquiv_eq R₀ _ (Submonoid.powers x_R0)
        (Localization.Away x_R0) _ _ B₀ _ _ (Submonoid.powers x_W0) B₀_inf _ alg₁ hloc₁'
        eR₀ hsub_map x_R0
    · intro a
      exact @IsLocalization.ringEquivOfRingEquiv_eq R₀ _ (Submonoid.powers x_R0)
        (Localization.Away x_R0) _ _ B₀ _ _ (Submonoid.powers x_W0) B₀_inf _ alg₁ hloc₁'
        eR₀ hsub_map (f₀ (Polynomial.C a))
  obtain ⟨ψ₁, hψ₁_x, hψ₁_a⟩ := hψ₁_ex
  have hψ₂_ex : ∃ ψ₂ : B₀_inf ≃+* Localization.Away u_B,
      ψ₂ ((H.toScheme.presheaf.map i₂.op).hom u_B) =
        algebraMap B_inf (Localization.Away u_B) u_B ∧
      ∀ a : K, ψ₂ ((H.toScheme.presheaf.map i₂.op).hom
          (algebraMap (Polynomial K) B_inf (Polynomial.C a))) =
        algebraMap B_inf (Localization.Away u_B)
          (algebraMap (Polynomial K) B_inf (Polynomial.C a)) := by
    let alg₂ : Algebra B_inf B₀_inf := (H.toScheme.presheaf.map i₂.op).hom.toAlgebra
    have hloc₂' : @IsLocalization.Away B_inf _ u_B B₀_inf _ alg₂ := hloc₂
    let e₂ := @IsLocalization.algEquiv B_inf _ (Submonoid.powers u_B) B₀_inf _ alg₂ hloc₂'
      (Localization.Away u_B) _ _ _
    refine ⟨e₂.toRingEquiv, e₂.commutes u_B, fun a => e₂.commutes _⟩
  obtain ⟨ψ₂, hψ₂_u, hψ₂_a⟩ := hψ₂_ex
  let ψ : Localization.Away x_R0 ≃+* Localization.Away u_B := ψ₁.trans ψ₂
  refine ⟨hdom, hic, hfin, ⟨eW_B, heW_B⟩, ⟨ψ, ?_, ?_⟩⟩
  · change ψ₂ (ψ₁ (ι₀ x_R0)) * algebraMap B_inf (Localization.Away u_B) u_B = 1
    rw [hψ₁_x, ← hψ₂_u, ← map_mul]
    have h1 : (H.toScheme.presheaf.map i₁.op).hom x_W0 =
        (π_H.toHom.appLE U₀_inf W₀_inf le_rfl).hom
          ((P_K.presheaf.map (homOfLE inf_le_left).op).hom (A1Coord K)) := by
      dsimp only [x_W0]
      change (π_H.toHom.appLE U₀ W₀ le_rfl ≫ H.toScheme.presheaf.map i₁.op).hom (A1Coord K) =
        (P_K.presheaf.map (homOfLE inf_le_left).op ≫
          π_H.toHom.appLE U₀_inf W₀_inf le_rfl).hom (A1Coord K)
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have h2 : (H.toScheme.presheaf.map i₂.op).hom u_B =
        (π_H.toHom.appLE U₀_inf W₀_inf le_rfl).hom
          ((P_K.presheaf.map (homOfLE inf_le_right).op).hom s_u) := by
      rw [hu_B_eq]
      change (π_H.toHom.appLE U_inf W_inf le_rfl ≫ H.toScheme.presheaf.map i₂.op).hom s_u =
        (P_K.presheaf.map (homOfLE inf_le_right).op ≫
          π_H.toHom.appLE U₀_inf W₀_inf le_rfl).hom s_u
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have hmul : (P_K.presheaf.map (homOfLE inf_le_left).op).hom (A1Coord K) *
        (P_K.presheaf.map (homOfLE inf_le_right).op).hom s_u = 1 := heInf_mul
    rw [h1, h2, ← map_mul, hmul, map_one, map_one]
  · intro a
    change ψ₂ (ψ₁ (ι₀ (f₀ (Polynomial.C a)))) =
      algebraMap B_inf (Localization.Away u_B) (algebraMap (Polynomial K) B_inf (Polynomial.C a))
    rw [hψ₁_a a, ← hψ₂_a a]
    congr 1
    rw [heR₀_C a, hBinf_C a]
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ S_K.topIso.hom.appTop ≫
      (⊤ : S_K.Opens).topIso.hom ≫ H.str.appLE ⊤ W₀ htop_W₀ ≫
      H.toScheme.presheaf.map i₁.op).hom a =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ S_K.topIso.hom.appTop ≫
        (⊤ : S_K.Opens).topIso.hom ≫ H.str.appLE ⊤ W_inf htop_Winf ≫
        H.toScheme.presheaf.map i₂.op).hom a
    rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]

/-! ## Section 2: Odd Degree at Infinity Contradicts Étaleness at `∞` -/

/-- Transporting `pullback f p` along an open chart `U ⊆ Y` (with preimage `f ⁻¹ᵁ U`) through
isomorphisms `eU : U ≅ U'` and `eW : f ⁻¹ᵁ U ≅ W'` over `S` when `p` factors through `U`. -/
private lemma exists_pullbackOpenChartIso
    {X Y U' W' S : Scheme.{u}}
    (f : X ⟶ Y) (p : S ⟶ Y) (U : Y.Opens)
    (g_pt : S ⟶ U.toScheme) (hg1 : g_pt ≫ U.ι = p)
    (eU : U.toScheme ≅ U') (eW : (f ⁻¹ᵁ U).toScheme ≅ W')
    (f' : W' ⟶ U') (p' : S ⟶ U')
    (hf' : eW.hom ≫ f' = f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ eU.hom)
    (hp' : g_pt ≫ eU.hom = p') :
    ∃ e : pullback f p ≅ pullback f' p',
      e.hom ≫ pullback.snd f' p' = pullback.snd f p := by
  have hsub : Set.range (pullback.fst f p).base ⊆ Set.range (f ⁻¹ᵁ U).ι.base := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨(pullback.fst f p).base z, ?_⟩, rfl⟩
    change f.base ((pullback.fst f p).base z) ∈ U
    have heq : pullback.fst f p ≫ f = pullback.snd f p ≫ g_pt ≫ U.ι :=
      (pullback.condition (f := f) (g := p)).trans
        (congrArg (pullback.snd f p ≫ ·) hg1.symm)
    have hpt : (pullback.fst f p ≫ f).base z = (pullback.snd f p ≫ g_pt ≫ U.ι).base z :=
      congrArg (fun φ => φ.base z) heq
    rw [← Scheme.Hom.comp_apply, hpt, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact (g_pt.base ((pullback.snd f p).base z)).2
  let lft : pullback f p ⟶ (f ⁻¹ᵁ U).toScheme :=
    IsOpenImmersion.lift (f ⁻¹ᵁ U).ι (pullback.fst f p) hsub
  have hlft : lft ≫ (f ⁻¹ᵁ U).ι = pullback.fst f p := IsOpenImmersion.lift_fac _ _ _
  have hlft_comm : lft ≫ f.resLE U (f ⁻¹ᵁ U) le_rfl = pullback.snd f p ≫ g_pt := by
    apply (cancel_mono U.ι).mp
    calc (lft ≫ f.resLE U (f ⁻¹ᵁ U) le_rfl) ≫ U.ι
        = lft ≫ (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι) := Category.assoc _ _ _
      _ = lft ≫ ((f ⁻¹ᵁ U).ι ≫ f) := by rw [Scheme.Hom.resLE_comp_ι]
      _ = (lft ≫ (f ⁻¹ᵁ U).ι) ≫ f := (Category.assoc _ _ _).symm
      _ = pullback.fst f p ≫ f := by rw [hlft]
      _ = pullback.snd f p ≫ p := pullback.condition
      _ = pullback.snd f p ≫ (g_pt ≫ U.ι) := by rw [← hg1]
      _ = (pullback.snd f p ≫ g_pt) ≫ U.ι := (Category.assoc _ _ _).symm
  let hom1 : pullback f p ⟶ pullback (f.resLE U (f ⁻¹ᵁ U) le_rfl) g_pt :=
    pullback.lift lft (pullback.snd f p) hlft_comm
  have hinv1_comm : (pullback.fst (f.resLE U (f ⁻¹ᵁ U) le_rfl) g_pt ≫ (f ⁻¹ᵁ U).ι) ≫ f =
      pullback.snd (f.resLE U (f ⁻¹ᵁ U) le_rfl) g_pt ≫ p :=
    calc (pullback.fst _ _ ≫ (f ⁻¹ᵁ U).ι) ≫ f
        = pullback.fst _ _ ≫ ((f ⁻¹ᵁ U).ι ≫ f) := Category.assoc _ _ _
      _ = pullback.fst _ _ ≫ (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι) := by
            rw [Scheme.Hom.resLE_comp_ι]
      _ = (pullback.fst _ _ ≫ f.resLE U (f ⁻¹ᵁ U) le_rfl) ≫ U.ι := (Category.assoc _ _ _).symm
      _ = (pullback.snd _ _ ≫ g_pt) ≫ U.ι := by rw [pullback.condition]
      _ = pullback.snd _ _ ≫ (g_pt ≫ U.ι) := Category.assoc _ _ _
      _ = pullback.snd _ _ ≫ p := by rw [hg1]
  let inv1 : pullback (f.resLE U (f ⁻¹ᵁ U) le_rfl) g_pt ⟶ pullback f p :=
    pullback.lift (pullback.fst _ _ ≫ (f ⁻¹ᵁ U).ι) (pullback.snd _ _) hinv1_comm
  let e1 : pullback f p ≅ pullback (f.resLE U (f ⁻¹ᵁ U) le_rfl) g_pt :=
    { hom := hom1
      inv := inv1
      hom_inv_id := by
        apply pullback.hom_ext
        · calc (hom1 ≫ inv1) ≫ pullback.fst f p
              = hom1 ≫ (inv1 ≫ pullback.fst f p) := Category.assoc _ _ _
            _ = hom1 ≫ (pullback.fst _ _ ≫ (f ⁻¹ᵁ U).ι) := by
                  dsimp only [inv1]; rw [pullback.lift_fst]
            _ = (hom1 ≫ pullback.fst _ _) ≫ (f ⁻¹ᵁ U).ι := (Category.assoc _ _ _).symm
            _ = lft ≫ (f ⁻¹ᵁ U).ι := by dsimp only [hom1]; rw [pullback.lift_fst]
            _ = pullback.fst f p := hlft
            _ = 𝟙 _ ≫ pullback.fst f p := (Category.id_comp _).symm
        · calc (hom1 ≫ inv1) ≫ pullback.snd f p
              = hom1 ≫ (inv1 ≫ pullback.snd f p) := Category.assoc _ _ _
            _ = hom1 ≫ pullback.snd _ _ := by dsimp only [inv1]; rw [pullback.lift_snd]
            _ = pullback.snd f p := by dsimp only [hom1]; rw [pullback.lift_snd]
            _ = 𝟙 _ ≫ pullback.snd f p := (Category.id_comp _).symm
      inv_hom_id := by
        apply pullback.hom_ext
        · apply (cancel_mono (f ⁻¹ᵁ U).ι).mp
          calc ((inv1 ≫ hom1) ≫ pullback.fst _ _) ≫ (f ⁻¹ᵁ U).ι
              = (inv1 ≫ (hom1 ≫ pullback.fst _ _)) ≫ (f ⁻¹ᵁ U).ι := by
                  rw [Category.assoc inv1 hom1]
            _ = (inv1 ≫ lft) ≫ (f ⁻¹ᵁ U).ι := by dsimp only [hom1]; rw [pullback.lift_fst]
            _ = inv1 ≫ (lft ≫ (f ⁻¹ᵁ U).ι) := Category.assoc _ _ _
            _ = inv1 ≫ pullback.fst f p := by rw [hlft]
            _ = pullback.fst _ _ ≫ (f ⁻¹ᵁ U).ι := by dsimp only [inv1]; rw [pullback.lift_fst]
            _ = (𝟙 _ ≫ pullback.fst _ _) ≫ (f ⁻¹ᵁ U).ι := by rw [Category.id_comp]
        · calc (inv1 ≫ hom1) ≫ pullback.snd _ _
              = inv1 ≫ (hom1 ≫ pullback.snd _ _) := Category.assoc _ _ _
            _ = inv1 ≫ pullback.snd f p := by dsimp only [hom1]; rw [pullback.lift_snd]
            _ = pullback.snd _ _ := by dsimp only [inv1]; rw [pullback.lift_snd]
            _ = 𝟙 _ ≫ pullback.snd _ _ := (Category.id_comp _).symm }
  have hinv2_1 : f' ≫ eU.inv = eW.inv ≫ f.resLE U (f ⁻¹ᵁ U) le_rfl := by
    rw [Iso.comp_inv_eq]
    calc f'
        = (eW.inv ≫ eW.hom) ≫ f' := by rw [eW.inv_hom_id, Category.id_comp]
      _ = eW.inv ≫ (eW.hom ≫ f') := Category.assoc _ _ _
      _ = eW.inv ≫ (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ eU.hom) := by rw [hf']
      _ = (eW.inv ≫ f.resLE U (f ⁻¹ᵁ U) le_rfl) ≫ eU.hom := (Category.assoc _ _ _).symm
  have hinv2_2 : p' ≫ eU.inv = 𝟙 S ≫ g_pt := by
    rw [Category.id_comp, Iso.comp_inv_eq]
    exact hp'.symm
  let hom2 : pullback (f.resLE U (f ⁻¹ᵁ U) le_rfl) g_pt ⟶ pullback f' p' :=
    pullback.map _ _ _ _ eW.hom (𝟙 S) eU.hom hf'.symm
      (by rw [Category.id_comp]; exact hp')
  let inv2 : pullback f' p' ⟶ pullback (f.resLE U (f ⁻¹ᵁ U) le_rfl) g_pt :=
    pullback.map _ _ _ _ eW.inv (𝟙 S) eU.inv hinv2_1 hinv2_2
  let e2 : pullback (f.resLE U (f ⁻¹ᵁ U) le_rfl) g_pt ≅ pullback f' p' :=
    { hom := hom2
      inv := inv2
      hom_inv_id := by
        apply pullback.hom_ext
        · calc (hom2 ≫ inv2) ≫ pullback.fst _ _
              = hom2 ≫ (inv2 ≫ pullback.fst _ _) := Category.assoc _ _ _
            _ = hom2 ≫ (pullback.fst _ _ ≫ eW.inv) := by dsimp only [inv2]; rw [pullback.lift_fst]
            _ = (hom2 ≫ pullback.fst _ _) ≫ eW.inv := (Category.assoc _ _ _).symm
            _ = (pullback.fst _ _ ≫ eW.hom) ≫ eW.inv := by dsimp only [hom2]; rw [pullback.lift_fst]
            _ = pullback.fst _ _ ≫ (eW.hom ≫ eW.inv) := Category.assoc _ _ _
            _ = pullback.fst _ _ := by rw [eW.hom_inv_id, Category.comp_id]
            _ = 𝟙 _ ≫ pullback.fst _ _ := (Category.id_comp _).symm
        · calc (hom2 ≫ inv2) ≫ pullback.snd _ _
              = hom2 ≫ (inv2 ≫ pullback.snd _ _) := Category.assoc _ _ _
            _ = hom2 ≫ (pullback.snd _ _ ≫ 𝟙 S) := by dsimp only [inv2]; rw [pullback.lift_snd]
            _ = hom2 ≫ pullback.snd _ _ := by rw [Category.comp_id]
            _ = pullback.snd _ _ ≫ 𝟙 S := by dsimp only [hom2]; rw [pullback.lift_snd]
            _ = pullback.snd _ _ := Category.comp_id _
            _ = 𝟙 _ ≫ pullback.snd _ _ := (Category.id_comp _).symm
      inv_hom_id := by
        apply pullback.hom_ext
        · calc (inv2 ≫ hom2) ≫ pullback.fst _ _
              = inv2 ≫ (hom2 ≫ pullback.fst _ _) := Category.assoc _ _ _
            _ = inv2 ≫ (pullback.fst _ _ ≫ eW.hom) := by dsimp only [hom2]; rw [pullback.lift_fst]
            _ = (inv2 ≫ pullback.fst _ _) ≫ eW.hom := (Category.assoc _ _ _).symm
            _ = (pullback.fst _ _ ≫ eW.inv) ≫ eW.hom := by dsimp only [inv2]; rw [pullback.lift_fst]
            _ = pullback.fst _ _ ≫ (eW.inv ≫ eW.hom) := Category.assoc _ _ _
            _ = pullback.fst _ _ := by rw [eW.inv_hom_id, Category.comp_id]
            _ = 𝟙 _ ≫ pullback.fst _ _ := (Category.id_comp _).symm
        · calc (inv2 ≫ hom2) ≫ pullback.snd _ _
              = inv2 ≫ (hom2 ≫ pullback.snd _ _) := Category.assoc _ _ _
            _ = inv2 ≫ (pullback.snd _ _ ≫ 𝟙 S) := by dsimp only [hom2]; rw [pullback.lift_snd]
            _ = inv2 ≫ pullback.snd _ _ := by rw [Category.comp_id]
            _ = pullback.snd _ _ ≫ 𝟙 S := by dsimp only [inv2]; rw [pullback.lift_snd]
            _ = pullback.snd _ _ := Category.comp_id _
            _ = 𝟙 _ ≫ pullback.snd _ _ := (Category.id_comp _).symm }
  refine ⟨e1 ≪≫ e2, ?_⟩
  calc (e1 ≪≫ e2).hom ≫ pullback.snd f' p'
      = hom1 ≫ (hom2 ≫ pullback.snd f' p') := Category.assoc _ _ _
    _ = hom1 ≫ (pullback.snd _ _ ≫ 𝟙 S) := by dsimp only [hom2]; rw [pullback.lift_snd]
    _ = hom1 ≫ pullback.snd _ _ := by rw [Category.comp_id]
    _ = pullback.snd f p := by dsimp only [hom1]; rw [pullback.lift_snd]

/-- If `π_H⁻¹(U_∞)` is isomorphic over `U_∞ ≅ Spec K[u]` to `Spec (HyperellipticAffineRing c g)`
with `g(0) = 0`, then the geometric fibre over `∞` is `Spec (QuadExt Ω 0)` (a single double point),
so `π_H` is not étale at `infinityGeomPoint K`. -/
lemma odd_at_infinity_not_etale {K : Type u} [Field K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (c : K) (g : Polynomial K) (hg0 : Polynomial.eval (0 : K) g = 0)
    (eInf : (InfChart (Spec (.of K))).opensRange.toScheme ≅ Spec (.of (Polynomial K)))
    (g_inf_pt : Spec (.of (AlgebraicClosure K)) ⟶
      (InfChart (Spec (.of K))).opensRange.toScheme)
    (hg_inf1 : g_inf_pt ≫ (InfChart (Spec (.of K))).opensRange.ι =
      (infinityGeomPoint K).toHom)
    (hg_inf2 : g_inf_pt ≫ eInf.hom =
      Spec.map (CommRingCat.ofHom
        ((algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom (0 : K)))))
    (eW : (π_H.toHom ⁻¹ᵁ (InfChart (Spec (.of K))).opensRange).toScheme ≅
      Spec (.of (HyperellipticAffineRing c g)))
    (heW : eW.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial K) (HyperellipticAffineRing c g))) =
      π_H.toHom.resLE (InfChart (Spec (.of K))).opensRange
        (π_H.toHom ⁻¹ᵁ (InfChart (Spec (.of K))).opensRange) le_rfl ≫
        eInf.hom) :
    ¬ π_H.isEtaleAtGeomPoint (infinityGeomPoint K) := by
  intro hinf
  let ι_K : K →+* (infinityGeomPoint K).field := algebraMap K (AlgebraicClosure K)
  let φ₀ : Polynomial K →+* (infinityGeomPoint K).field :=
    ι_K.comp (Polynomial.evalRingHom (0 : K))
  let _ : Algebra (Polynomial K) (infinityGeomPoint K).field := φ₀.toAlgebra
  let g_pt : Spec (.of (infinityGeomPoint K).field) ⟶
      (InfChart (Spec (.of K))).opensRange.toScheme := g_inf_pt
  have hg_pt1 : g_pt ≫ (InfChart (Spec (.of K))).opensRange.ι =
      (infinityGeomPoint K).toHom := hg_inf1
  have hg_pt2 : g_pt ≫ eInf.hom =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (infinityGeomPoint K).field)) :=
    hg_inf2
  let R_g := HyperellipticAffineRing c g
  let F := geomFibre π_H.toHom (infinityGeomPoint K)
  -- Steps 1–2: Transport `F` across `U_∞` and `eW`/`eInf` to `pullback (Spec R_g) (Spec Ω)`
  obtain ⟨eF12_raw, heF12_raw⟩ :=
    exists_pullbackOpenChartIso π_H.toHom (infinityGeomPoint K).toHom
      (InfChart (Spec (.of K))).opensRange g_pt hg_pt1 eInf eW
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (HyperellipticAffineRing c g))))
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (infinityGeomPoint K).field)))
      heW hg_pt2
  let eF12 : F ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) R_g)))
        (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (infinityGeomPoint K).field))) :=
    eF12_raw
  have heF12_snd : eF12.hom ≫ pullback.snd _ _ = geomFibreProj π_H.toHom (infinityGeomPoint K) :=
    heF12_raw
  -- Step 3: `pullbackSpecIso` to `Spec (R_g ⊗[K[u]] Ω)`
  let eF3 : pullback (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) R_g)))
        (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (infinityGeomPoint K).field))) ≅
      Spec (.of (TensorProduct (Polynomial K) R_g (infinityGeomPoint K).field)) :=
    pullbackSpecIso (Polynomial K) R_g (infinityGeomPoint K).field
  -- Step 4: Identify `R_g ⊗[K[u]] Ω ≃+* QuadExt Ω 0`
  have hφ₀_cg : φ₀ (Polynomial.C c * g) = 0 := by
    dsimp only [φ₀]
    rw [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      hg0, mul_zero, map_zero]
  let _ : Algebra (Polynomial K) (QuadExt (infinityGeomPoint K).field 0) :=
    ((quadExtBaseMap (0 : (infinityGeomPoint K).field)).comp φ₀).toAlgebra
  have hgen_sq : (quadExtGen (0 : (infinityGeomPoint K).field)) ^ 2 =
      algebraMap (Polynomial K) (QuadExt (infinityGeomPoint K).field 0) (Polynomial.C c * g) := by
    rw [quadExtGen_sq]
    change (⟨0, 0⟩ : QuadExt (infinityGeomPoint K).field 0) = ⟨φ₀ (Polynomial.C c * g), 0⟩
    rw [hφ₀_cg]
  let f_Rg : R_g →ₐ[Polynomial K] QuadExt (infinityGeomPoint K).field 0 :=
    hyperellipticLift c g (quadExtGen (0 : (infinityGeomPoint K).field)) hgen_sq
  have hf_Rg_base : ∀ p : Polynomial K,
      f_Rg (algebraMap (Polynomial K) R_g p) = ⟨φ₀ p, 0⟩ := fun p => f_Rg.commutes p
  have hf_Rg_Y : f_Rg (hyperellipticY c g) = ⟨0, 1⟩ := hyperellipticLift_Y c g _ _
  let f_Ω : (infinityGeomPoint K).field →ₐ[Polynomial K] QuadExt (infinityGeomPoint K).field 0 :=
    { toRingHom := quadExtBaseMap (0 : (infinityGeomPoint K).field)
      commutes' := fun _ => rfl }
  let toS : TensorProduct (Polynomial K) R_g (infinityGeomPoint K).field →+*
      QuadExt (infinityGeomPoint K).field 0 :=
    (Algebra.TensorProduct.lift f_Rg f_Ω (fun _ _ => Commute.all _ _)).toRingHom
  have hY2_tmul : ∀ ω : (infinityGeomPoint K).field,
      (hyperellipticY c g * hyperellipticY c g) ⊗ₜ[Polynomial K] ω =
        (0 : TensorProduct (Polynomial K) R_g (infinityGeomPoint K).field) := fun ω => by
    have hsq : hyperellipticY c g * hyperellipticY c g =
        (Polynomial.C c * g) • (1 : R_g) := by
      rw [← sq, hyperellipticY_sq, Algebra.smul_def, mul_one]
    rw [hsq, TensorProduct.smul_tmul]
    change (1 : R_g) ⊗ₜ[Polynomial K] (φ₀ (Polynomial.C c * g) * ω) = 0
    rw [hφ₀_cg, zero_mul, TensorProduct.tmul_zero]
  let fromS : QuadExt (infinityGeomPoint K).field 0 →+*
      TensorProduct (Polynomial K) R_g (infinityGeomPoint K).field :=
    { toFun := fun p =>
        (1 : R_g) ⊗ₜ[Polynomial K] p.fst + (hyperellipticY c g) ⊗ₜ[Polynomial K] p.snd
      map_one' := by
        change (1 : R_g) ⊗ₜ[Polynomial K] (1 : (infinityGeomPoint K).field) +
            (hyperellipticY c g) ⊗ₜ[Polynomial K] 0 = 1
        rw [TensorProduct.tmul_zero, add_zero]; rfl
      map_zero' := by
        change (1 : R_g) ⊗ₜ[Polynomial K] (0 : (infinityGeomPoint K).field) +
            (hyperellipticY c g) ⊗ₜ[Polynomial K] 0 = 0
        rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
      map_add' := fun x y => by
        change (1 : R_g) ⊗ₜ[Polynomial K] (x.fst + y.fst) +
            (hyperellipticY c g) ⊗ₜ[Polynomial K] (x.snd + y.snd) = _
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
        abel
      map_mul' := fun x y => by
        change (1 : R_g) ⊗ₜ[Polynomial K] (x.fst * y.fst + 0 * x.snd * y.snd) +
            (hyperellipticY c g) ⊗ₜ[Polynomial K] (x.fst * y.snd + x.snd * y.fst) =
          ((1 : R_g) ⊗ₜ[Polynomial K] x.fst + (hyperellipticY c g) ⊗ₜ[Polynomial K] x.snd) *
          ((1 : R_g) ⊗ₜ[Polynomial K] y.fst + (hyperellipticY c g) ⊗ₜ[Polynomial K] y.snd)
        rw [zero_mul, zero_mul, add_zero, TensorProduct.tmul_add,
          mul_add, add_mul, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul, mul_one, hY2_tmul, add_zero]
        abel }
  have hto_from : ∀ p : QuadExt (infinityGeomPoint K).field 0, toS (fromS p) = p := by
    intro p
    change toS ((1 : R_g) ⊗ₜ[Polynomial K] p.fst + (hyperellipticY c g) ⊗ₜ[Polynomial K] p.snd) = p
    rw [map_add]
    simp only [toS, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, hf_Rg_Y]
    apply QuadExt.ext <;> simp [f_Ω, quadExtBaseMap]
  have hfrom_to : ∀ z : TensorProduct (Polynomial K) R_g (infinityGeomPoint K).field,
      fromS (toS z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r ω =>
      obtain ⟨p, q, rfl⟩ := hyperelliptic_span c g r
      have hval : toS ((algebraMap (Polynomial K) R_g p +
          algebraMap (Polynomial K) R_g q * hyperellipticY c g) ⊗ₜ[Polynomial K] ω) =
          ⟨φ₀ p * ω, φ₀ q * ω⟩ := by
        simp only [toS, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [Algebra.TensorProduct.lift_tmul, map_add, map_mul, hf_Rg_base, hf_Rg_base, hf_Rg_Y]
        apply QuadExt.ext <;> simp [f_Ω, quadExtBaseMap]
      rw [hval]
      change (1 : R_g) ⊗ₜ[Polynomial K] (φ₀ p * ω) +
          (hyperellipticY c g) ⊗ₜ[Polynomial K] (φ₀ q * ω) = _
      have hp_t : (1 : R_g) ⊗ₜ[Polynomial K] (φ₀ p * ω) =
          (algebraMap (Polynomial K) R_g p) ⊗ₜ[Polynomial K] ω := by
        change (1 : R_g) ⊗ₜ[Polynomial K] (p • ω) = _
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      have hq_t : (hyperellipticY c g) ⊗ₜ[Polynomial K] (φ₀ q * ω) =
          (algebraMap (Polynomial K) R_g q * hyperellipticY c g) ⊗ₜ[Polynomial K] ω := by
        change (hyperellipticY c g) ⊗ₜ[Polynomial K] (q • ω) = _
        rw [← TensorProduct.smul_tmul, Algebra.smul_def]
      rw [hp_t, hq_t, ← TensorProduct.add_tmul]
  let eAlg : TensorProduct (Polynomial K) R_g (infinityGeomPoint K).field ≃+*
      QuadExt (infinityGeomPoint K).field 0 :=
    { toFun := toS
      invFun := fromS
      left_inv := hfrom_to
      right_inv := hto_from
      map_mul' := toS.map_mul
      map_add' := toS.map_add }
  -- Step 5: Compose `eF : F ≅ Spec (QuadExt Ω 0)` over `Spec Ω`
  let eF : F ≅ Spec (.of (QuadExt (infinityGeomPoint K).field 0)) :=
    eF12 ≪≫ eF3 ≪≫ Scheme.Spec.mapIso eAlg.symm.toCommRingCatIso.op
  have heF_proj : eF.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (infinityGeomPoint K).field (QuadExt (infinityGeomPoint K).field 0))) =
      geomFibreProj π_H.toHom (infinityGeomPoint K) := by
    have h4 : (Scheme.Spec.mapIso eAlg.symm.toCommRingCatIso.op).hom ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap (infinityGeomPoint K).field (QuadExt (infinityGeomPoint K).field 0))) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := Polynomial K) (A := R_g)
            (B := (infinityGeomPoint K).field)).toRingHom) := by
      dsimp only [Functor.mapIso_hom, Iso.op_hom, Quiver.Hom.unop_op, Scheme.Spec_map]
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro ω
      change fromS ⟨ω, 0⟩ = (1 : R_g) ⊗ₜ[Polynomial K] ω
      change (1 : R_g) ⊗ₜ[Polynomial K] ω + (hyperellipticY c g) ⊗ₜ[Polynomial K] 0 = _
      rw [TensorProduct.tmul_zero, add_zero]
    dsimp only [eF]
    simp only [Iso.trans_hom, Category.assoc]
    rw [h4]
    have h3 : eF3.hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := Polynomial K) (A := R_g)
            (B := (infinityGeomPoint K).field)).toRingHom) =
        pullback.snd _ _ :=
      pullbackSpecIso_hom_snd (Polynomial K) R_g (infinityGeomPoint K).field
    rw [h3, heF12_snd]
  -- Step 6: Compute `π_H.deg = 2` via `finrank_geomFibre_eq_deg`
  let _ : Algebra (infinityGeomPoint K).field Γ(F, ⊤) :=
    geomFibreSectionsAlgebra π_H.toHom (infinityGeomPoint K)
  let eSec_cat : CommRingCat.of (QuadExt (infinityGeomPoint K).field 0) ≅ Γ(F, ⊤) :=
    (Scheme.ΓSpecIso (.of (QuadExt (infinityGeomPoint K).field 0))).symm ≪≫
      { hom := eF.hom.appTop
        inv := eF.inv.appTop
        hom_inv_id := by rw [← Scheme.Hom.comp_appTop, eF.inv_hom_id, Scheme.Hom.id_appTop]
        inv_hom_id := by rw [← Scheme.Hom.comp_appTop, eF.hom_inv_id, Scheme.Hom.id_appTop] }
  let eSec_ring : QuadExt (infinityGeomPoint K).field 0 ≃+* Γ(F, ⊤) :=
    eSec_cat.commRingCatIsoToRingEquiv
  have hcomm_sec : ∀ ω : (infinityGeomPoint K).field,
      eSec_ring (algebraMap (infinityGeomPoint K).field (QuadExt (infinityGeomPoint K).field 0) ω) =
        algebraMap (infinityGeomPoint K).field Γ(F, ⊤) ω := by
    intro ω
    change eF.hom.appTop
        ((Scheme.ΓSpecIso (.of (QuadExt (infinityGeomPoint K).field 0))).inv
          (algebraMap (infinityGeomPoint K).field (QuadExt (infinityGeomPoint K).field 0) ω)) =
      (geomFibreProj π_H.toHom (infinityGeomPoint K)).appTop
        ((Scheme.ΓSpecIso (.of (infinityGeomPoint K).field)).inv ω)
    have hnat : (Scheme.ΓSpecIso (.of (QuadExt (infinityGeomPoint K).field 0))).inv
          (algebraMap (infinityGeomPoint K).field (QuadExt (infinityGeomPoint K).field 0) ω) =
        (Spec.map (CommRingCat.ofHom
          (algebraMap (infinityGeomPoint K).field (QuadExt (infinityGeomPoint K).field 0)))).appTop
          ((Scheme.ΓSpecIso (.of (infinityGeomPoint K).field)).inv ω) :=
      congrArg
        (fun φ : CommRingCat.of (infinityGeomPoint K).field ⟶
            Γ(Spec (.of (QuadExt (infinityGeomPoint K).field 0)), ⊤) => φ ω)
        (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom
            (algebraMap (infinityGeomPoint K).field (QuadExt (infinityGeomPoint K).field 0))))
    rw [hnat, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, heF_proj]
  let eSec : QuadExt (infinityGeomPoint K).field 0 ≃ₐ[(infinityGeomPoint K).field] Γ(F, ⊤) :=
    AlgEquiv.ofRingEquiv (f := eSec_ring) hcomm_sec
  have hfinrank_S : Module.finrank (infinityGeomPoint K).field
      (QuadExt (infinityGeomPoint K).field 0) = 2 := by
    rw [(quadExtLinearEquivProd (0 : (infinityGeomPoint K).field)).finrank_eq,
      Module.finrank_prod, Module.finrank_self (infinityGeomPoint K).field]
  have hdeg2 : π_H.deg = 2 := by
    have hfr : Module.finrank (infinityGeomPoint K).field Γ(F, ⊤) = π_H.deg :=
      π_H.finrank_geomFibre_eq_deg (infinityGeomPoint K)
    rw [← hfr, ← eSec.toLinearEquiv.finrank_eq, hfinrank_S]
  -- Step 7: Show `PrimeSpectrum (QuadExt Ω 0)` (hence `fibrePts`) is a `Subsingleton`
  have hsub_spec : Subsingleton (PrimeSpectrum (QuadExt (infinityGeomPoint K).field 0)) := by
    refine ⟨fun P Q => ?_⟩
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro x
    have hmem : ∀ (R : PrimeSpectrum (QuadExt (infinityGeomPoint K).field 0))
        (y : QuadExt (infinityGeomPoint K).field 0),
        y ∈ R.asIdeal ↔ y.fst = 0 := by
      intro R y
      constructor
      · intro hy
        by_contra hne
        have hunit : IsUnit y := by
          rw [isUnit_iff_exists_inv]
          refine ⟨⟨y.fst⁻¹, -(y.fst⁻¹ * y.fst⁻¹ * y.snd)⟩, ?_⟩
          apply QuadExt.ext
          · simp [mul_inv_cancel₀ hne]
          · simp only [quadExt_mul_snd, quadExt_one_snd]
            have h1 : y.fst * -(y.fst⁻¹ * y.fst⁻¹ * y.snd) = -(y.fst⁻¹ * y.snd) := by
              calc y.fst * -(y.fst⁻¹ * y.fst⁻¹ * y.snd)
                  = -((y.fst * y.fst⁻¹) * (y.fst⁻¹ * y.snd)) := by ring
                _ = -(y.fst⁻¹ * y.snd) := by rw [mul_inv_cancel₀ hne, one_mul]
            rw [h1]
            ring
        exact R.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem R.asIdeal hy hunit)
      · intro hy0
        have hy2 : y ^ 2 = 0 := by apply QuadExt.ext <;> simp [sq, hy0]
        exact R.isPrime.mem_of_pow_mem 2 (hy2.symm ▸ R.asIdeal.zero_mem)
    rw [hmem P x, hmem Q x]
  have hsub_F : Subsingleton (π_H.fibrePts (infinityGeomPoint K)) := by
    refine ⟨fun x₁ x₂ => ?_⟩
    have hbase : eF.hom.base x₁ = eF.hom.base x₂ := @Subsingleton.elim _ hsub_spec _ _
    have h1 := congrArg eF.inv.base hbase
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, eF.hom_inv_id] at h1
    exact h1
  let _ : Fintype (π_H.fibrePts (infinityGeomPoint K)) := Fintype.ofFinite _
  have hsum := π_H.sum_ramificationIdx_eq_deg (infinityGeomPoint K)
  have hcard : Fintype.card (π_H.fibrePts (infinityGeomPoint K)) = 2 := by
    calc Fintype.card (π_H.fibrePts (infinityGeomPoint K))
        = ∑ _x : π_H.fibrePts (infinityGeomPoint K), 1 := by simp
      _ = ∑ x : π_H.fibrePts (infinityGeomPoint K),
            π_H.ramificationIdx (infinityGeomPoint K) x :=
            Finset.sum_congr rfl fun x _ => (hinf x).symm
      _ = π_H.deg := hsum
      _ = 2 := hdeg2
  have hle : Fintype.card (π_H.fibrePts (infinityGeomPoint K)) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr hsub_F
  omega

/-! ## Section 3: Main Theorems — Even Degree at Infinity and Hyperelliptic Chart on `𝔸¹` -/

/-- If a cover `π_H : H → ℙ¹_K` (`CharZero K`) admits an affine hyperelliptic model `y² = c·f(x)`
and is étale at `∞ = [0 : 1]`, then `f.natDegree` is even and `2 ≤ f.natDegree`. -/
theorem even_deg_of_etale_at_infinity {K : Type u} [Field K] [CharZero K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hinf : π_H.isEtaleAtGeomPoint (infinityGeomPoint K))
    (c : K) (f : Polynomial K) (hmodel : IsHyperellipticAffineModel π_H c f) :
    Even f.natDegree ∧ 2 ≤ f.natDegree := by
  have ⟨hc, hf_monic, _, hf_deg, _⟩ := hmodel
  obtain ⟨eInf, g_inf_pt, heInf_over, heInf_bo1, heInf_bo2, heInf_mul, hg_inf1, hg_inf2⟩ :=
    infChart_overlap_transition (K := K)
  let U_inf := (InfChart (Spec (.of K))).opensRange
  let W_inf := π_H.toHom ⁻¹ᵁ U_inf
  let B_inf : Type u := ↑(H.toScheme.presheaf.obj (op W_inf))
  let algB : Algebra (Polynomial K) B_inf :=
    ((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫
      eInf.hom.appTop ≫ U_inf.topIso.hom ≫ π_H.toHom.appLE U_inf W_inf le_rfl).hom.toAlgebra
  let _ := algB
  obtain ⟨hdom, hic, hfin, ⟨eW_B, heW_B⟩, ⟨ψ, hψ_inv, hψ_K⟩⟩ :=
    inf_chart_ring_from_model π_H c f hmodel eInf heInf_over heInf_bo1 heInf_bo2 heInf_mul
  let g_inf : Polynomial K :=
    Polynomial.X ^ (2 * ((f.natDegree + 1) / 2) - f.natDegree) * f.reverse
  obtain ⟨eRing⟩ :=
    @hyperelliptic_inf_algebra_descent K _ _ c hc f hf_monic B_inf _ hdom hic algB hfin ψ
      hψ_inv hψ_K
  let eW : W_inf.toScheme ≅ Spec (.of (HyperellipticAffineRing c g_inf)) :=
    eW_B.trans (Scheme.Spec.mapIso eRing.toRingEquiv.toCommRingCatIso.op)
  have heW : eW.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (Polynomial K) (HyperellipticAffineRing c g_inf))) =
      π_H.toHom.resLE U_inf W_inf le_rfl ≫ eInf.hom := by
    dsimp only [eW]
    rw [Iso.trans_hom, Category.assoc]
    have hsp : (Scheme.Spec.mapIso eRing.toRingEquiv.toCommRingCatIso.op).hom ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap (Polynomial K) (HyperellipticAffineRing c g_inf))) =
        Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) B_inf)) := by
      dsimp only [Functor.mapIso_hom, Iso.op_hom, Quiver.Hom.unop_op, Scheme.Spec_map]
      rw [← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun p => eRing.commutes p)
    rw [hsp]
    exact heW_B
  have hnot_odd : ¬ Odd f.natDegree := by
    intro hodd
    have hexp1 : 2 * ((f.natDegree + 1) / 2) - f.natDegree = 1 := by
      obtain ⟨m, hm⟩ := hodd
      omega
    have hg0 : Polynomial.eval (0 : K) g_inf = 0 := by
      dsimp only [g_inf]
      rw [hexp1, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, pow_one, zero_mul]
    exact odd_at_infinity_not_etale π_H c g_inf hg0 eInf g_inf_pt hg_inf1 hg_inf2 eW heW hinf
  have heven : Even f.natDegree := Nat.not_odd_iff_even.mp hnot_odd
  exact ⟨heven, by obtain ⟨m, hm⟩ := heven; omega⟩

/-- Every degree-2 cover `π_H : H → ℙ¹_K` (`CharZero K`) that is étale at `∞ = [0 : 1]` admits
an affine hyperelliptic chart `y² = c·f(x)` over `𝔸¹_K` with `c ≠ 0`, `f` monic separable,
`Even f.natDegree`, and `2 ≤ f.natDegree`. -/
theorem exists_hyperelliptic_chart_A1 {K : Type u} [Field K] [CharZero K]
    {H : SmoothCurve K} (π_H : CurveCover K H (projectiveLine K))
    (hdeg : π_H.deg = 2) (hinf : π_H.isEtaleAtGeomPoint (infinityGeomPoint K)) :
    ∃ (c : K) (f : Polynomial K), IsHyperellipticChartA1 π_H c f := by
  obtain ⟨c, f, hmodel⟩ := exists_hyperelliptic_affine_model π_H hdeg
  obtain ⟨heven, hge2⟩ := even_deg_of_etale_at_infinity π_H hinf c f hmodel
  exact ⟨c, f, hmodel, heven, hge2⟩

end SimplyBranched.Conductors.DDMM
