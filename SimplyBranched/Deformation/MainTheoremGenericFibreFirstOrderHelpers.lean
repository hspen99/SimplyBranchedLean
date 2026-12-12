/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.GoodLocusBridge
public import SimplyBranched.Deformation.MainTheoremGenericFibreBase
public import SimplyBranched.Deformation.MainTheoremGenericFibreCharts
public import SimplyBranched.Deformation.MainTheoremGenericFibreCluster
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderBridge
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderStalk
public import SimplyBranched.Deformation.MainTheoremGenericFibreFirstOrderJets

/-! # Helper lemmas for first-order compatibility of formal deformation charts -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SimplyBranched.Deformation SimplyBranched.CurveCover
open AlgebraicGeometry.RingedSpaceThickening (inverseImageBaseRing structureRingMap)
open AlgebraicGeometry.SheafOfModules (germ_hom_smul)
open Stacks.Sites.Conormal (conormalClass kernelIdeal tensorDifferential tensorDifferential_add tensorDifferential_mul tensorDifferential_coefficient)
open Stacks.Sites.FreeAlgebra (underlyingPresheaf freeAlgebraSheafVariable freeAlgebraSheafVariable_comp_desc freeAlgebraSheafCoefficientMap_comp_desc)
open TopCat.Presheaf (exists_germ_eq germ_res_apply stalkCongr_hom germ_stalkSpecializes_apply)
open scoped TensorProduct

universe u
namespace SimplyBranched.Deformation
attribute [local instance] HasDerivedCategory.standard

/-- Evaluation of the canonical presentation map on a generator variable section. -/
lemma presMap_var_apply {X : TopCat.{u}}
    (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B)
    (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    (U : Opens X) (s : E.obj (op U)) :
    ((presMap R B a E α).hom.app (op U)).hom
        ((freeAlgebraSheafVariable (siteTop X) R E).app (op U) s) = α.app (op U) s :=
  congrArg (fun τ : E ⟶ underlyingPresheaf (siteTop X) B => τ.app (op U) s)
    (freeAlgebraSheafVariable_comp_desc (siteTop X) R B E a α)

/-- Evaluation of the canonical presentation map on a coefficient section. -/
lemma presMap_coeff_apply {X : TopCat.{u}}
    (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B)
    (E : X.Presheaf (Type u)) (α : E ⟶ underlyingPresheaf (siteTop X) B)
    (U : Opens X) (r : R.obj.obj (op U)) :
    ((presMap R B a E α).hom.app (op U)).hom
        (((presCoeff R E).hom.app (op U)).hom r) = (a.hom.app (op U)).hom r :=
  congrArg (fun τ : R ⟶ B => (τ.hom.app (op U)).hom r)
    (freeAlgebraSheafCoefficientMap_comp_desc (siteTop X) R B E a α)

/-- Germ image of the tensor differential of an additive relator `v (s₁ + s₂) - v s₁ - v s₂`. -/
lemma presSeq_modGerm_td_add_sub {X : TopCat.{u}}
    (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B)
    (x : X) (U : Opens X) (hx : x ∈ U) (s₁ s₂ : B.obj.obj (op U)) :
    let J := siteTop X; let E := underlyingPresheaf J B; let P := presMap R B a E (𝟙 _)
    let v := (freeAlgebraSheafVariable J R E).app (op U)
    let tdU := tensorDifferential.{u, u, u, u} J R (presFree R E) B (presCoeff R E) P (op U)
    (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (tdU (v (s₁ + s₂) - v s₁ - v s₂)) =
      (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (tdU (v (s₁ + s₂))) -
      (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (tdU (v s₁)) -
      (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (tdU (v s₂)) := by
  intro J E P v tdU
  have htd : tdU (v (s₁ + s₂) - v s₁ - v s₂) = tdU (v (s₁ + s₂)) - tdU (v s₁) - tdU (v s₂) := by
    have ha := congrArg tdU (show v (s₁ + s₂) = (v (s₁ + s₂) - v s₁ - v s₂) + (v s₁ + v s₂) by ring)
    dsimp only [tdU] at ha; rw [tensorDifferential_add, tensorDifferential_add] at ha
    exact (eq_sub_of_add_eq ha.symm).trans (sub_sub _ _ _).symm
  exact (congrArg (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom htd).trans <|
    (map_sub (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom _ _).trans <|
      congrArg (· - _) (map_sub (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom _ _)

/-- Germ image of the tensor differential of a multiplicative relator `v (s₁ * s₂) - v s₁ * v s₂`. -/
lemma presSeq_modGerm_td_mul_sub {X : TopCat.{u}}
    (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B)
    (x : X) (U : Opens X) (hx : x ∈ U) (s₁ s₂ : B.obj.obj (op U)) :
    let J := siteTop X; let E := underlyingPresheaf J B; let P := presMap R B a E (𝟙 _)
    let v := (freeAlgebraSheafVariable J R E).app (op U)
    let tdU := tensorDifferential.{u, u, u, u} J R (presFree R E) B (presCoeff R E) P (op U)
    (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (tdU (v (s₁ * s₂) - v s₁ * v s₂)) =
      (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (tdU (v (s₁ * s₂))) -
      (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (s₁ • tdU (v s₂)) -
      (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (s₂ • tdU (v s₁)) := by
  intro J E P v tdU
  have hpv : ∀ s : B.obj.obj (op U), (P.hom.app (op U)).hom (v s) = s := fun s => presMap_var_apply R B a E (𝟙 _) U s
  have htd : tdU (v (s₁ * s₂) - v s₁ * v s₂) = tdU (v (s₁ * s₂)) - s₁ • tdU (v s₂) - s₂ • tdU (v s₁) := by
    have ha := congrArg tdU (show v (s₁ * s₂) = (v (s₁ * s₂) - v s₁ * v s₂) + v s₁ * v s₂ by ring)
    dsimp only [tdU] at ha; rw [tensorDifferential_add, tensorDifferential_mul, hpv, hpv] at ha
    exact (eq_sub_of_add_eq ha.symm).trans (sub_sub _ _ _).symm
  exact (congrArg (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom htd).trans <|
    (map_sub (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom _ _).trans <|
      congrArg (· - _) (map_sub (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom _ _)

/-- Germ image of the tensor differential of a scalar relator `v (a r) - coeff r`. -/
lemma presSeq_modGerm_td_var_sub_coeff {X : TopCat.{u}}
    (R B : Sheaf (siteTop X) CommRingCat.{u}) (a : R ⟶ B)
    (x : X) (U : Opens X) (hx : x ∈ U) (r : R.obj.obj (op U)) :
    let J := siteTop X; let E := underlyingPresheaf J B; let P := presMap R B a E (𝟙 _)
    let tdU := tensorDifferential.{u, u, u, u} J R (presFree R E) B (presCoeff R E) P (op U)
    (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (tdU ((freeAlgebraSheafVariable J R E).app (op U) ((a.hom.app (op U)).hom r) - ((presCoeff R E).hom.app (op U)).hom r)) =
      (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom (tdU ((freeAlgebraSheafVariable J R E).app (op U) ((a.hom.app (op U)).hom r))) := by
  intro J E P tdU
  have ha := tensorDifferential_add.{u, u, u, u} J R (presFree R E) B (presCoeff R E) P (op U)
    ((freeAlgebraSheafVariable J R E).app (op U) ((a.hom.app (op U)).hom r) - ((presCoeff R E).hom.app (op U)).hom r)
    (((presCoeff R E).hom.app (op U)).hom r)
  rw [sub_add_cancel, tensorDifferential_coefficient, add_zero] at ha
  exact congrArg (modGerm (presSeq R B a E (𝟙 _)).X₂ U x hx).hom ha.symm

/-- Adjoint evaluation of `structureRingMap g` against the pullback-pushforward unit. -/
lemma structureRingMap_unit_apply {X Y : RingedSpace.{u, u}} (g : X ⟶ Y)
    (V : Opens Y.carrier) (s : Y.sheaf.obj.obj (op V)) :
    ((structureRingMap g).hom.app (op ((Opens.map g.hom.base).obj V))).hom
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).unit.app Y.sheaf |>.hom.app (op V)).hom s) =
      (g.hom.c.app (op V)).hom s := by
  have h : (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).unit.app Y.sheaf ≫
      (TopCat.Sheaf.pushforward CommRingCat.{u} g.hom.base).map (structureRingMap g) = ⟨g.hom.c⟩ :=
    (Adjunction.homEquiv_apply _ Y.sheaf X.sheaf (structureRingMap g)).symm.trans
      (Equiv.apply_symm_apply ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).homEquiv Y.sheaf X.sheaf) ⟨g.hom.c⟩)
  exact congrArg (fun φ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} g.hom.base).obj X.sheaf => (φ.hom.app (op V)).hom s) h

/-- Roundtrip identity on stalk maps induced by a scheme isomorphism. -/
lemma iso_stalkMap_inv_hom_apply {X Y : Scheme.{u}} (e : X ≅ Y)
    (x : X) (hy : e.inv.base (e.hom.base x) = x) (a : X.presheaf.stalk x) :
    (e.hom.stalkMap x).hom (((X.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫ e.inv.stalkMap (e.hom.base x)).hom a) = a := by
  obtain ⟨U, hxU, s, rfl⟩ := exists_germ_eq X.presheaf a
  have hx1 : e.inv.base (e.hom.base x) ∈ U := hy.symm ▸ hxU
  have h1 : ((X.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫ e.inv.stalkMap (e.hom.base x)).hom ((X.presheaf.germ U x hxU).hom s) =
      (Y.presheaf.germ (e.inv ⁻¹ᵁ U) (e.hom.base x) hx1).hom ((e.inv.app U).hom s) :=
    (congrArg (e.inv.stalkMap (e.hom.base x)).hom (by rw [stalkCongr_hom]; exact germ_stalkSpecializes_apply X.presheaf hxU _ s)).trans
      (Scheme.Hom.germ_stalkMap_apply e.inv U (e.hom.base x) hx1 s)
  have h2 : (e.hom.stalkMap x).hom ((Y.presheaf.germ (e.inv ⁻¹ᵁ U) (e.hom.base x) hx1).hom ((e.inv.app U).hom s)) =
      (X.presheaf.germ ((e.hom ≫ e.inv) ⁻¹ᵁ U) x hx1).hom (((e.hom ≫ e.inv).app U).hom s) :=
    (Scheme.Hom.germ_stalkMap_apply e.hom (e.inv ⁻¹ᵁ U) x hx1 _).trans
      (congrArg _ (by rw [Scheme.Hom.comp_app]; rfl))
  have hcongr_id : ∀ {f : X ⟶ X} (hf : f = 𝟙 X) (hxf : f.base x ∈ U) (hx' : x ∈ U),
      (X.presheaf.germ (f ⁻¹ᵁ U) x hxf).hom ((f.app U).hom s) =
        (X.presheaf.germ U x hx').hom s := fun hf => by subst hf; intro _ _; rfl
  exact (congrArg (e.hom.stalkMap x).hom h1).trans (h2.trans (hcongr_id e.hom_inv_id hx1 hxU))

/-- Transport of a section germ across a commuting square of schemes `g_sch ≫ p = e ≫ f`. -/
lemma scheme_comp_germ_eq_stalkMap {X Y Z W : Scheme.{u}}
    (g_sch : X ⟶ Y) (p : Y ⟶ Z) (e : X ⟶ W) (f : W ⟶ Z)
    (hsq : g_sch ≫ p = e ≫ f) (x : X) (w : W) (hw : e.base x = w)
    (V : Z.Opens) (hx : (g_sch ≫ p).base x ∈ V) (hy : f.base w ∈ V) (d : Γ(Z, V)) :
    (X.presheaf.germ (g_sch ⁻¹ᵁ (p ⁻¹ᵁ V)) x hx).hom ((g_sch.app (p ⁻¹ᵁ V)).hom ((p.app V).hom d)) =
      ((W.presheaf.stalkCongr (.of_eq hw.symm)).hom ≫ e.stalkMap x).hom
        ((f.stalkMap w).hom ((Z.presheaf.germ V (f.base w) hy).hom d)) := by
  have h1 : (X.presheaf.germ (g_sch ⁻¹ᵁ (p ⁻¹ᵁ V)) x hx).hom ((g_sch.app (p ⁻¹ᵁ V)).hom ((p.app V).hom d)) =
      (X.presheaf.germ ((g_sch ≫ p) ⁻¹ᵁ V) x hx).hom (((g_sch ≫ p).app V).hom d) :=
    congrArg (X.presheaf.germ ((g_sch ≫ p) ⁻¹ᵁ V) x hx).hom (by rw [Scheme.Hom.comp_app]; rfl)
  have hx' : (e ≫ f).base x ∈ V := hsq ▸ hx
  have hcongr : ∀ {φ₁ φ₂ : X ⟶ Z} (hφ : φ₁ = φ₂) (h1 : φ₁.base x ∈ V) (h2 : φ₂.base x ∈ V),
      (X.presheaf.germ (φ₁ ⁻¹ᵁ V) x h1).hom ((φ₁.app V).hom d) =
        (X.presheaf.germ (φ₂ ⁻¹ᵁ V) x h2).hom ((φ₂.app V).hom d) := fun hφ => by subst hφ; intro _ _; rfl
  have h2 : (X.presheaf.germ ((e ≫ f) ⁻¹ᵁ V) x hx').hom (((e ≫ f).app V).hom d) =
      ((e ≫ f).stalkMap x).hom ((Z.presheaf.germ V ((e ≫ f).base x) hx').hom d) :=
    (Scheme.Hom.germ_stalkMap_apply (e ≫ f) V x hx' d).symm
  have h3 : ((e ≫ f).stalkMap x).hom ((Z.presheaf.germ V ((e ≫ f).base x) hx').hom d) =
      (e.stalkMap x).hom ((f.stalkMap (e.base x)).hom ((Z.presheaf.germ V (f.base (e.base x)) hx').hom d)) := by
    rw [Scheme.Hom.stalkMap_comp e f x]; rfl
  have h4 : (W.presheaf.stalkCongr (.of_eq hw.symm)).hom.hom ((f.stalkMap w).hom ((Z.presheaf.germ V (f.base w) hy).hom d)) =
      (f.stalkMap (e.base x)).hom ((Z.presheaf.germ V (f.base (e.base x)) hx').hom d) := by
    subst hw; simp only [stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply]
  exact h1.trans ((hcongr hsq hx hx').trans (h2.trans (h3.trans (congrArg (e.stalkMap x).hom h4.symm))))

lemma sub_sub_congr {M : Type*} [Sub M] {x a b c a' b' c' : M}
    (hx : x = a - b - c) (ha : a = a') (hb : b = b') (hc : c = c') :
    x = a' - b' - c' := by
  subst ha; subst hb; subst hc; exact hx

lemma linear_sub_sub_eq_zero_add {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {x a b c : M} {y₁ y₂ : N}
    (hx : x = a - b - c) (ha : f a = y₁ + y₂) (hb : f b = y₁) (hc : f c = y₂) :
    f x = 0 := by
  rw [hx, map_sub, map_sub, ha, hb, hc, sub_sub, sub_self]

lemma linear_sub_sub_eq_zero_mul {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {x a b c : M} {r₁ r₂ : R} {y₁ y₂ : N}
    (hx : x = a - r₁ • b - r₂ • c) (ha : f a = r₁ • y₂ + r₂ • y₁) (hb : f b = y₂) (hc : f c = y₁) :
    f x = 0 := by
  rw [hx, map_sub, map_sub, map_smul, map_smul, ha, hb, hc, sub_sub, sub_self]

lemma ringHom_linearMap_sub_sub {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (Φ : R →+* S) (θ : M →ₗ[R] R)
    {x a b c : M} (hx : x = a - b - c) :
    Φ (θ x) = Φ (θ a) - Φ (θ b) - Φ (θ c) := by
  rw [hx, θ.map_sub, θ.map_sub, map_sub, map_sub]

lemma ringHom_linearMap_sub_smul_sub {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] (Φ : R →+* S) (θ : M →ₗ[R] R)
    {x a b c : M} {r₁ r₂ : R} (hx : x = a - r₁ • b - r₂ • c) :
    Φ (θ x) = Φ (θ a) - Φ r₁ * Φ (θ b) - Φ r₂ * Φ (θ c) := by
  rw [hx, θ.map_sub, θ.map_sub, θ.map_smul, θ.map_smul, smul_eq_mul, smul_eq_mul, map_sub, map_sub, map_mul, map_mul]

lemma mul_add_comm_left {R : Type*} [CommRing R] (u b₁ b₂ x₁ x₂ : R) :
    u * (b₁ * x₂ + b₂ * x₁) = b₁ * (u * x₂) + b₂ * (u * x₁) := by ring

/-- Two `Ω`-derivations on `B_b` coincide whenever Kähler base change is bijective and they agree on `D_K`. -/
lemma derivation_eq_of_baseChange_bijective {K Ω D_K B_b M : Type u}
    [Field K] [Field Ω] [Algebra K Ω] [CommRing D_K] [CommRing B_b] [AddCommGroup M]
    [Algebra K D_K] [Algebra Ω B_b] [Algebra D_K B_b] [Algebra K B_b]
    [IsScalarTower K Ω B_b] [IsScalarTower K D_K B_b]
    [Module B_b M] [Module Ω M] [IsScalarTower Ω B_b M]
    [Module D_K M] [IsScalarTower D_K B_b M] [Module K M] [IsScalarTower K D_K M]
    (hbij : Function.Bijective (LinearMap.liftBaseChange B_b (KaehlerDifferential.map K Ω D_K B_b)))
    (d₁ d₂ : Derivation Ω B_b M) (hagree : ∀ x : D_K, d₁ (algebraMap D_K B_b x) = d₂ (algebraMap D_K B_b x)) :
    ∀ b : B_b, d₁ b = d₂ b := fun b => by
  let L1 := d₁.liftKaehlerDifferential; let L2 := d₂.liftKaehlerDifferential
  have hcomp : (L1.restrictScalars D_K).comp (KaehlerDifferential.map K Ω D_K B_b) =
      (L2.restrictScalars D_K).comp (KaehlerDifferential.map K Ω D_K B_b) :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun x => by
      change L1 (KaehlerDifferential.map K Ω D_K B_b (KaehlerDifferential.D K D_K x)) =
        L2 (KaehlerDifferential.map K Ω D_K B_b (KaehlerDifferential.D K D_K x))
      rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
      exact hagree x)
  have hL12 : L1 = L2 := by
    have hlbc := congrArg (LinearMap.liftBaseChange B_b) hcomp
    rw [← LinearMap.liftBaseChange_comp, ← LinearMap.liftBaseChange_comp] at hlbc
    exact LinearMap.ext fun ω => by obtain ⟨t, rfl⟩ := hbij.2 ω; exact LinearMap.congr_fun hlbc t
  calc d₁ b = L1 (KaehlerDifferential.D Ω B_b b) := (Derivation.liftKaehlerDifferential_comp_D d₁ b).symm
    _ = L2 (KaehlerDifferential.D Ω B_b b) := LinearMap.congr_fun hL12 _
    _ = d₂ b := Derivation.liftKaehlerDifferential_comp_D d₂ b

lemma eval_lu_zero_sub {R S : Type*} [Ring R] [Ring S] (Φ : R →+* S)
    {sa sb sc : S} {r l_u : R}
    (hev : sa - sb = Φ (r * l_u) + sc) (hl : l_u = 0) : sa - sb = sc := by
  rw [hl, mul_zero, map_zero, zero_add] at hev; exact hev

lemma sub_eq_transport {S : Type*} [Sub S] {a b c a' b' c' : S}
    (h : a - b = c) (ha : a = a') (hb : b = b') (hc : c = c') : a' - b' = c' := by
  subst ha; subst hb; subst hc; exact h

lemma eval_lu_eq_sub {R S : Type*} [Ring R] [Ring S] (Φ : R →+* S)
    {sa₁ sa₀ sa₁' sa₀' sc sc' : S} {r l_u l_u' : R}
    (hev : sa₁ - sa₀ = Φ (r * l_u) + sc)
    (h1 : sa₁ = sa₁') (h0 : sa₀ = sa₀') (hl : l_u = l_u') (hc : sc = sc') :
    sa₁' - sa₀' = Φ (r * l_u') + sc' := by
  subst h1; subst h0; subst hl; subst hc; exact hev

lemma ring_eta_add {R : Type*} [AddCommGroup R]
    {a₁₂ a₁ a₂ b₁₂ b₁ b₂ c₁₂ c₁ c₂ : R}
    (h : (a₁₂ - a₁ - a₂) - (b₁₂ - b₁ - b₂) = c₁₂ - c₁ - c₂) :
    a₁₂ - b₁₂ - c₁₂ = (a₁ - b₁ - c₁) + (a₂ - b₂ - c₂) := by
  have h1 : (a₁₂ - b₁₂ - c₁₂) - ((a₁ - b₁ - c₁) + (a₂ - b₂ - c₂)) =
      ((a₁₂ - a₁ - a₂) - (b₁₂ - b₁ - b₂)) - (c₁₂ - c₁ - c₂) := by abel
  rw [← sub_eq_zero, h1, sub_eq_zero]; exact h

lemma ring_eta_mul {R : Type*} [CommRing R]
    {a₁₂ a₁ a₂ b₁₂ b₁ b₂ c₁₂ c₁ c₂ y₁ y₂ : R}
    (h : (a₁₂ - (y₁ * a₂ + y₂ * a₁)) - (b₁₂ - (y₁ * b₂ + y₂ * b₁)) = c₁₂ - y₁ * c₂ - y₂ * c₁) :
    a₁₂ - b₁₂ - c₁₂ = y₁ * (a₂ - b₂ - c₂) + y₂ * (a₁ - b₁ - c₁) := by
  have h1 : (a₁₂ - b₁₂ - c₁₂) - (y₁ * (a₂ - b₂ - c₂) + y₂ * (a₁ - b₁ - c₁)) =
      ((a₁₂ - (y₁ * a₂ + y₂ * a₁)) - (b₁₂ - (y₁ * b₂ + y₂ * b₁))) - (c₁₂ - y₁ * c₂ - y₂ * c₁) := by ring
  rw [← sub_eq_zero, h1, sub_eq_zero]; exact h

lemma ring_dk_raw {R : Type*} [AddCommGroup R] {a₁ a₀ d f c : R}
    (h : (a₁ - d) - a₀ = f + c) : a₁ - a₀ - c = f + d := by
  have h1 : (a₁ - a₀ - c) - (f + d) = ((a₁ - d) - a₀) - (f + c) := by abel
  rw [← sub_eq_zero, h1, sub_eq_zero]; exact h

attribute [local implicit_reducible] CategoryTheory.sheafCompose

section LocalChartDerivationHelpers
section
variable {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}

set_option backward.isDefEq.respectTransparency false in
lemma unitXΩ_sub_stalk (π : CurveCover K C D) (z : ramSupport π)
    (M : SheafOfModules.{u} (tenRing (triv𝒟₀ π).C_A.toScheme.sheaf))
    (m₁ m₂ : stalkMod M (ptX_K π z)) :
    unitXΩ π z ((stalkFunctorX₀ π z).obj M) (m₁ - m₂) =
      unitXΩ π z ((stalkFunctorX₀ π z).obj M) m₁ -
      unitXΩ π z ((stalkFunctorX₀ π z).obj M) m₂ := by
  dsimp only [unitXΩ]
  exact (congrArg _ (map_sub _ _ _)).trans (map_sub _ _ _)

set_option backward.isDefEq.respectTransparency false in
lemma unitXΩ_germ_smul_stalk (π : CurveCover K C D) (z : ramSupport π)
    {M : SheafOfModules.{u} (tenRing (triv𝒟₀ π).C_A.toScheme.sheaf)}
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U)
    (r : (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj.obj (op U)) (m : M.val.obj (op U)) :
    let Ω := AlgebraicClosure K
    let f_XtoRz : ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z)) →+*
        (C.baseChange Ω).toScheme.presheaf.stalk z.1 :=
      ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    unitXΩ π z ((stalkFunctorX₀ π z).obj M) ((modGerm M U (ptX_K π z) hx).hom (r • m)) =
      f_XtoRz ((TopCat.Presheaf.germ (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj U (ptX_K π z) hx).hom r) •
        unitXΩ π z ((stalkFunctorX₀ π z).obj M) ((modGerm M U (ptX_K π z) hx).hom m) := by
  intro Ω f_XtoRz
  rw [germ_hom_smul (tenRing (triv𝒟₀ π).C_A.toScheme.sheaf) (ptX_K π z) M.val U hx r m,
    ringStalkRingEquiv_germ_abs (ptX_K π z) U hx r]
  exact unitXΩ_smul_comm π z ((stalkFunctorX₀ π z).obj M) _ _

set_option backward.isDefEq.respectTransparency false in
lemma baseChange_cover_stalkMap_germ (π : CurveCover K C D) (z : ramSupport π)
    (V_D : D.toScheme.Opens) (hy_D : (bcProj D).base ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) ∈ V_D)
    (d : Γ(D.toScheme, V_D)) :
    let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
    let hb_eq : π.toHom.base (ptZ_K C π z) = (bcProj D).base (πΩ.toHom.base z.1) :=
      congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base z.1) (isPullback_baseChangeCover Ω π).w
    (πΩ.toHom.stalkMap z.1).hom (((bcProj D).stalkMap (πΩ.toHom.base z.1)).hom ((D.toScheme.presheaf.germ V_D _ hy_D).hom d)) =
      ((bcProj C).stalkMap z.1).hom ((π.toHom.stalkMap (ptZ_K C π z)).hom ((D.toScheme.presheaf.germ V_D _ (hb_eq.symm ▸ hy_D)).hom d)) := by
  intro Ω πΩ hb_eq
  have hx2 : π.toHom.base (ptZ_K C π z) ∈ V_D := hb_eq.symm ▸ hy_D
  have h1 : (πΩ.toHom.stalkMap z.1).hom (((bcProj D).stalkMap (πΩ.toHom.base z.1)).hom ((D.toScheme.presheaf.germ V_D _ hy_D).hom d)) =
      ((C.baseChange Ω).toScheme.presheaf.germ ((πΩ.toHom ≫ bcProj D) ⁻¹ᵁ V_D) z.1 hy_D).hom (((πΩ.toHom ≫ bcProj D).app V_D).hom d) :=
    (congrArg (πΩ.toHom.stalkMap z.1).hom (Scheme.Hom.germ_stalkMap_apply (bcProj D) V_D (πΩ.toHom.base z.1) hy_D d)).trans <|
      (Scheme.Hom.germ_stalkMap_apply πΩ.toHom ((bcProj D) ⁻¹ᵁ V_D) z.1 hy_D _).trans (congrArg _ (by rw [Scheme.Hom.comp_app]; rfl))
  have h2 : ((bcProj C).stalkMap z.1).hom ((π.toHom.stalkMap (ptZ_K C π z)).hom ((D.toScheme.presheaf.germ V_D _ hx2).hom d)) =
      ((C.baseChange Ω).toScheme.presheaf.germ (((bcProj C) ≫ π.toHom) ⁻¹ᵁ V_D) z.1 hx2).hom ((((bcProj C) ≫ π.toHom).app V_D).hom d) :=
    (congrArg ((bcProj C).stalkMap z.1).hom (Scheme.Hom.germ_stalkMap_apply π.toHom V_D (ptZ_K C π z) hx2 d)).trans <|
      (Scheme.Hom.germ_stalkMap_apply (bcProj C) (π.toHom ⁻¹ᵁ V_D) z.1 hx2 _).trans (congrArg _ (by rw [Scheme.Hom.comp_app]; rfl))
  have hcongr : ∀ {f₁ f₂ : (C.baseChange Ω).toScheme ⟶ D.toScheme} (hf : f₁ = f₂) (hx₁ : f₁.base z.1 ∈ V_D) (hx₂ : f₂.base z.1 ∈ V_D),
      ((C.baseChange Ω).toScheme.presheaf.germ (f₁ ⁻¹ᵁ V_D) z.1 hx₁).hom ((f₁.app V_D).hom d) =
        ((C.baseChange Ω).toScheme.presheaf.germ (f₂ ⁻¹ᵁ V_D) z.1 hx₂).hom ((f₂.app V_D).hom d) := fun hf => by subst hf; intro _ _; rfl
  exact h1.trans ((hcongr (isPullback_baseChangeCover Ω π).w.symm hy_D hx2).trans h2.symm)

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_freeLift_add_sub (π : CurveCover K C D) (z : ramSupport π)
    {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j : FirstOrderTestJet π z L Φ₀)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U)
    (s₁ s₂ : (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj.obj (op U)) :
    let Ω := AlgebraicClosure K
    let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier
    let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)
    let v := (freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U)
    psCoeffT₁ Ω (freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom (v (s₁ + s₂) - v s₁ - v s₂))) =
      psCoeffT₁ Ω (liftValB π z j.σ j.hpt ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₁ + (TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₂)) -
      psCoeffT₁ Ω (liftValB π z j.σ j.hpt ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₁)) -
      psCoeffT₁ Ω (liftValB π z j.σ j.hpt ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₂)) := by
  intro Ω B_tot J R₂ v
  have hfv : ∀ s : B_tot.obj.obj (op U),
      freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom (v s)) =
        liftValB π z j.σ j.hpt ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s) := fun s =>
    freeLift_var_eq π z j.σ j.hpt U hx s
  rw [map_sub, map_sub, map_sub, map_sub, map_sub, map_sub, hfv, hfv, hfv, map_add]

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_freeLift_mul_sub (π : CurveCover K C D) (z : ramSupport π)
    {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j : FirstOrderTestJet π z L Φ₀)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U)
    (s₁ s₂ : (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj.obj (op U)) :
    let Ω := AlgebraicClosure K
    let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier
    let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)
    let v := (freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U)
    let f_XtoRz : ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z)) →+* (C.baseChange Ω).toScheme.presheaf.stalk z.1 :=
      ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    let g₁ := (TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₁
    let g₂ := (TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₂
    psCoeffT₁ Ω (freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom (v (s₁ * s₂) - v s₁ * v s₂))) =
      psCoeffT₁ Ω (liftValB π z j.σ j.hpt (g₁ * g₂)) -
        (Φ₀ (f_XtoRz g₁) * psCoeffT₁ Ω (liftValB π z j.σ j.hpt g₂) + Φ₀ (f_XtoRz g₂) * psCoeffT₁ Ω (liftValB π z j.σ j.hpt g₁)) := by
  intro Ω B_tot J R₂ v f_XtoRz g₁ g₂
  have h1 : (TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom (v (s₁ * s₂) - v s₁ * v s₂) =
      (TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom (v (s₁ * s₂)) -
      (TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom (v s₁) *
      (TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom (v s₂) :=
    (map_sub _ _ _).trans (congrArg (_ - ·) (map_mul _ _ _))
  have h2 : freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom (v (s₁ * s₂) - v s₁ * v s₂)) =
      liftValB π z j.σ j.hpt (g₁ * g₂) - liftValB π z j.σ j.hpt g₁ * liftValB π z j.σ j.hpt g₂ := by
    have hfv : ∀ s : B_tot.obj.obj (op U),
        freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom (v s)) =
          liftValB π z j.σ j.hpt ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s) := fun s =>
      freeLift_var_eq π z j.σ j.hpt U hx s
    exact (congrArg (freeLiftPhi j.σ j.hpt) h1).trans <|
      (map_sub _ _ _).trans <|
        (congrArg (· - _) ((hfv (s₁ * s₂)).trans (congrArg (liftValB π z j.σ j.hpt) (map_mul _ s₁ s₂)))).trans <|
          congrArg (_ - ·) ((map_mul _ _ _).trans ((congrArg (· * _) (hfv s₁)).trans (congrArg (_ * ·) (hfv s₂))))
  exact (congrArg (psCoeffT₁ Ω) h2).trans <|
    (map_sub _ _ _).trans <|
      congrArg (_ - ·) ((psCoeffT₁_mul _ _).trans (by rw [aug_liftVal_eq π z Φ₀ j g₁, aug_liftVal_eq π z Φ₀ j g₂]; rfl))

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_h_DK_freeLift_sub (π : CurveCover K C D) (z : ramSupport π)
    {L : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π)}
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j : FirstOrderTestJet π z L Φ₀)
    (U₁ : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx_pt : ptX_K π z ∈ U₁)
    (u₁ : (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)).obj.obj (op U₁))
    {b : ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z))}
    {y : PowerSeries (AlgebraicClosure K)}
    (hb : (TopCat.Presheaf.germ (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj U₁ (ptX_K π z) hx_pt).hom
        (((structureRingMap (trivH₀ π ≫ trivJ₀ K D)).hom.app (op U₁)).hom u₁) = b)
    (hy : psCoeffT₁ (AlgebraicClosure K) (solStalkPhi j.σ j.hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U₁ (ptX_K π z) hx_pt).hom
        ((L.toSolution.toAlgebraExtension.base.hom.app (op U₁)).hom u₁))) = y) :
    psCoeffT₁ (AlgebraicClosure K) (freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf)).obj U₁ (ptX_K π z) hx_pt).hom
        ((freeAlgebraSheafVariable (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf)).app (op U₁) (((structureRingMap (trivH₀ π ≫ trivJ₀ K D)).hom.app (op U₁)).hom u₁) -
         ((presCoeff (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf)).hom.app (op U₁)).hom u₁))) =
      psCoeffT₁ (AlgebraicClosure K) (liftValB π z j.σ j.hpt b) - y := by
  let Ω := AlgebraicClosure K
  let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
  let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier
  let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)
  let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
  have hvar : freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U₁ (ptX_K π z) hx_pt).hom
      ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U₁) ((a₂.hom.app (op U₁)).hom u₁))) =
      liftValB π z j.σ j.hpt b :=
    (freeLift_var_eq π z j.σ j.hpt U₁ hx_pt ((a₂.hom.app (op U₁)).hom u₁)).trans (congrArg (liftValB π z j.σ j.hpt) hb)
  have hcoeff : freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U₁ (ptX_K π z) hx_pt).hom
      (((presCoeff R₂ (underlyingPresheaf J B_tot)).hom.app (op U₁)).hom u₁)) =
      solStalkPhi j.σ j.hpt ((TopCat.Presheaf.germ L.toSolution.thickenedSheaf.obj U₁ (ptX_K π z) hx_pt).hom
        ((L.toSolution.toAlgebraExtension.base.hom.app (op U₁)).hom u₁)) :=
    freeLift_coeff_eq π z j.σ j.hpt U₁ hx_pt u₁
  exact (congrArg (psCoeffT₁ Ω) ((congrArg (freeLiftPhi j.σ j.hpt) (map_sub _ _ _)).trans <|
    (map_sub _ _ _).trans ((congrArg (· - _) hvar).trans (congrArg (_ - ·) hcoeff)))).trans <|
      (map_sub _ _ _).trans (congrArg (_ - ·) hy)

set_option backward.isDefEq.respectTransparency false in
/-- Injectivity of the first map in `ramShortComplex π z` using the uniformizer `ϖ`. -/
lemma ramShortComplex_f_inj (π : CurveCover K C D) (z : ramSupport π)
    (ϖ : (C.baseChange (algCl K)).toScheme.presheaf.stalk z.1) (hϖ : Irreducible ϖ) :
    Function.Injective (ramShortComplex π z).f.hom := fun y₁ y₂ hy => by
  let Ω := algCl K; let πΩ := CurveCover.baseChange Ω π
  let hzΩ := ne_genericPoint_of_mem_ramificationSupportFinset πΩ z.2
  let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1; let _ := schemeStalkAlgebra πΩ.toHom z.1
  let e_KC := (smoothCurve_stalk_kaehlerEquivSelf (C.baseChange Ω) z.1).some
  obtain ⟨v_z, hv_z⟩ := kaehlerEquiv_D_branchUniformizer πΩ hzΩ (ramChartGerm π z) (ramBranchChart π z).hu_irred ϖ hϖ e_KC
  have hf_eq : ∀ y : R_z, (ramShortComplex π z).f.hom y =
      y • KaehlerDifferential.D Ω R_z ((schemeStalkAlgebra πΩ.toHom z.1).algebraMap (ramChartGerm π z)) := fun _ => rfl
  let y₁' : R_z := y₁; let y₂' : R_z := y₂
  have hev := congrArg e_KC ((hf_eq y₁').symm.trans (hy.trans (hf_eq y₂')))
  have hsm : ∀ y : R_z, e_KC (y • KaehlerDifferential.D Ω R_z ((schemeStalkAlgebra πΩ.toHom z.1).algebraMap (ramChartGerm π z))) =
      y * (v_z : R_z) * ϖ ^ (ramificationIdxAt πΩ z.1 hzΩ - 1) := fun y => by
    rw [LinearEquiv.map_smul, hv_z, smul_eq_mul, mul_assoc]
  rw [hsm y₁', hsm y₂'] at hev
  change y₁' = y₂'
  exact mul_right_cancel₀ (mul_ne_zero v_z.ne_zero (pow_ne_zero _ hϖ.ne_zero)) ((mul_assoc y₁' _ _).symm.trans (hev.trans (mul_assoc y₂' _ _)))

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_eval_zero_lu (π : CurveCover K C D) (z : ramSupport π)
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    {r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1}
    (θ : (stalkTotXΩ π z).obj (trivSeqComp π).X₂ ⟶ ModuleCat.of ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1) ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1))
    (hθ : conormalδ π z (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution.toAlgebraExtension - conormalδ π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))).toSolution.toAlgebraExtension =
      r_ext • ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z) + (stalkTotXΩ π z).map (trivSeqComp π).f ≫ θ)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j₁ : FirstOrderTestJet π z (liftFromCompat₁ π 𝒟_inf hcompat1) Φ₀)
    (j₀ : FirstOrderTestJet π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))) Φ₀)
    (hinj_f : Function.Injective (ramShortComplex π z).f.hom)
    (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (hx : ptX_K π z ∈ U)
    (s_P : kernelIdeal (presMap (inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D)) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
      (structureRingMap (trivH₀ π ≫ trivJ₀ K D)) (underlyingPresheaf (siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf) (𝟙 _)).hom (op U)) :
    let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
    let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _); let Ω := AlgebraicClosure K
    (L_u_comp π z).hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P.1))) = 0 →
      psCoeffT₁ Ω (freeLiftPhi j₁.σ j₁.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom s_P.1)) -
        psCoeffT₁ Ω (freeLiftPhi j₀.σ j₀.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom s_P.1)) =
      Φ₀ (θ.hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P.1)))) := fun h0 => by
  let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier; let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
  let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
  let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
  obtain ⟨hev, hlu⟩ := eval_conormal_diff_sec π z 𝒟_inf hcompat1 θ hθ Φ₀ j₁ j₀ U hx s_P
  have hl : ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z).hom (unitXΩ π z _ ((modGerm (trivSeqComp π).X₁ U (ptX_K π z) hx).hom (conormalClass J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U) s_P))) = 0 :=
    hinj_f (hlu.trans (h0.trans (map_zero _).symm))
  exact eval_lu_zero_sub Φ₀ hev hl

set_option backward.isDefEq.respectTransparency false in
/-- Additivity of the extracted discrepancy functional `η_X` on the stalk of `𝒪_{𝒟₀}`. -/
lemma firstOrder_eta_add (π : CurveCover K C D) (z : ramSupport π)
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    {r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1}
    (θ : (stalkTotXΩ π z).obj (trivSeqComp π).X₂ ⟶ ModuleCat.of ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1) ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1))
    (hθ : conormalδ π z (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution.toAlgebraExtension - conormalδ π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))).toSolution.toAlgebraExtension =
      r_ext • ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z) + (stalkTotXΩ π z).map (trivSeqComp π).f ≫ θ)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j₁ : FirstOrderTestJet π z (liftFromCompat₁ π 𝒟_inf hcompat1) Φ₀)
    (j₀ : FirstOrderTestJet π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))) Φ₀)
    (hinj_f : Function.Injective (ramShortComplex π z).f.hom)
    (b₁ b₂ : ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z))) :
    let Ω := AlgebraicClosure K
    let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z))
    let η_X : B_X → PowerSeries Ω := fun b => psCoeffT₁ Ω (liftValB π z j₁.σ j₁.hpt b) - psCoeffT₁ Ω (liftValB π z j₀.σ j₀.hpt b) - Φ₀ (θ.hom (tdX₂B π z b))
    η_X (b₁ + b₂) = η_X b₁ + η_X b₂ := by
  intro Ω B_tot B_X η_X
  let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds (ptX_K π z))) := Classical.decEq _
  let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier
  let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
  let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
  let f_XtoRz : B_X →+* (C.baseChange Ω).toScheme.presheaf.stalk z.1 := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
  have hpv : ∀ (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (s : B_tot.obj.obj (op U)),
      (P_can.hom.app (op U)).hom ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s) = s := fun U s =>
    presMap_var_apply R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _) U s
  let M₂ := (stalkFunctorX₀ π z).obj (trivSeqComp π).X₂
  obtain ⟨U₁, hx₁, s₁, rfl⟩ := exists_germ_eq B_tot.obj b₁; obtain ⟨U₂, hx₂, s₂, rfl⟩ := exists_germ_eq B_tot.obj b₂
  let U := U₁ ⊓ U₂; have hx : ptX_K π z ∈ U := ⟨hx₁, hx₂⟩; let s₁' := (B_tot.obj.map (homOfLE (inf_le_left : U ≤ U₁)).op).hom s₁; let s₂' := (B_tot.obj.map (homOfLE (inf_le_right : U ≤ U₂)).op).hom s₂
  have hs₁ : (TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₁' = (TopCat.Presheaf.germ B_tot.obj U₁ (ptX_K π z) hx₁).hom s₁ := germ_res_apply B_tot.obj (homOfLE inf_le_left) _ hx s₁
  have hs₂ : (TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₂' = (TopCat.Presheaf.germ B_tot.obj U₂ (ptX_K π z) hx₂).hom s₂ := germ_res_apply B_tot.obj (homOfLE inf_le_right) _ hx s₂
  let v := (freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U); let tdU := tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U)
  let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  let s_P : kernelIdeal P_can.hom (op U) := ⟨v (s₁' + s₂') - v s₁' - v s₂', by change (P_can.hom.app (op U)).hom _ = 0; dsimp only [v]; simp only [map_sub, hpv]; ring⟩
  have hm_sp : (modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1) =
      (modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v (s₁' + s₂'))) -
      (modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v s₁')) -
      (modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v s₂')) :=
    presSeq_modGerm_td_add_sub R₂ B_tot a₂ (ptX_K π z) U hx s₁' s₂'
  have hu_sp : unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1)) =
      unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v (s₁' + s₂')))) -
      unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v s₁'))) -
      unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v s₂'))) :=
    (congrArg (unitXΩ π z M₂) hm_sp).trans <|
      (unitXΩ_sub_stalk π z (trivSeqComp π).X₂ _ _).trans <|
        congrArg (· - _) (unitXΩ_sub_stalk π z (trivSeqComp π).X₂ _ _)
  have hlu_a : (L_u_comp π z).hom (unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v (s₁' + s₂'))))) =
      KaehlerDifferential.D Ω R_z (f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₁')) +
      KaehlerDifferential.D Ω R_z (f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₂')) :=
    (L_u_comp_td_var π z U hx (s₁' + s₂')).trans <|
      (congrArg (KaehlerDifferential.D Ω R_z) ((congrArg f_XtoRz (map_add _ s₁' s₂')).trans (map_add f_XtoRz _ _))).trans
        ((KaehlerDifferential.D Ω R_z).map_add _ _)
  have hlu0 : (L_u_comp π z).hom (unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1))) = 0 :=
    linear_sub_sub_eq_zero_add (L_u_comp π z).hom hu_sp hlu_a
      (L_u_comp_td_var π z U hx s₁') (L_u_comp_td_var π z U hx s₂')
  let g₁ := (TopCat.Presheaf.germ B_tot.obj U₁ (ptX_K π z) hx₁).hom s₁
  let g₂ := (TopCat.Presheaf.germ B_tot.obj U₂ (ptX_K π z) hx₂).hom s₂
  have hfl : ∀ {L} (j : FirstOrderTestJet π z L Φ₀),
      psCoeffT₁ Ω (freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom s_P.1)) =
        psCoeffT₁ Ω (liftValB π z j.σ j.hpt (g₁ + g₂)) - psCoeffT₁ Ω (liftValB π z j.σ j.hpt g₁) - psCoeffT₁ Ω (liftValB π z j.σ j.hpt g₂) := fun j =>
    (firstOrder_freeLift_add_sub π z Φ₀ j U hx s₁' s₂').trans (by rw [hs₁, hs₂])
  have htd_sp_B : unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1)) =
      tdX₂B π z (g₁ + g₂) - tdX₂B π z g₁ - tdX₂B π z g₂ :=
    sub_sub_congr hu_sp
      ((tdX₂_germ_eq π z U hx (s₁' + s₂')).trans (congrArg (tdX₂B π z) ((map_add _ s₁' s₂').trans (congrArg₂ (· + ·) hs₁ hs₂))))
      ((tdX₂_germ_eq π z U hx s₁').trans (congrArg (tdX₂B π z) hs₁))
      ((tdX₂_germ_eq π z U hx s₂').trans (congrArg (tdX₂B π z) hs₂))
  have h_rhs : Φ₀ (θ.hom (unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1)))) =
      Φ₀ (θ.hom (tdX₂B π z (g₁ + g₂))) - Φ₀ (θ.hom (tdX₂B π z g₁)) - Φ₀ (θ.hom (tdX₂B π z g₂)) :=
    ringHom_linearMap_sub_sub Φ₀ θ.hom htd_sp_B
  have hev := firstOrder_eval_zero_lu π z 𝒟_inf hcompat1 θ hθ Φ₀ j₁ j₀ hinj_f U hx s_P hlu0
  have hev' := sub_eq_transport hev (hfl j₁) (hfl j₀) h_rhs
  dsimp only [η_X]; exact ring_eta_add hev'

set_option backward.isDefEq.respectTransparency false in
/-- Leibniz rule for the extracted discrepancy functional `η_X` on the stalk of `𝒪_{𝒟₀}`. -/
lemma firstOrder_eta_mul (π : CurveCover K C D) (z : ramSupport π)
    {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    {r_ext : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1}
    (θ : (stalkTotXΩ π z).obj (trivSeqComp π).X₂ ⟶ ModuleCat.of ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1) ((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1))
    (hθ : conormalδ π z (liftFromCompat₁ π 𝒟_inf hcompat1).toSolution.toAlgebraExtension - conormalδ π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))).toSolution.toAlgebraExtension =
      r_ext • ((stalkTotXΩ π z).map (conormalBaseMap π) ≫ L_u_negOne π z) + (stalkTotXΩ π z).map (trivSeqComp π).f ≫ θ)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (j₁ : FirstOrderTestJet π z (liftFromCompat₁ π 𝒟_inf hcompat1) Φ₀)
    (j₀ : FirstOrderTestJet π z (zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))) Φ₀)
    (hinj_f : Function.Injective (ramShortComplex π z).f.hom)
    (b₁ b₂ : ToType (TopCat.Presheaf.stalk (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf.obj (ptX_K π z))) :
    let Ω := AlgebraicClosure K
    let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let B_X := ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z))
    let f_XtoRz : B_X →+* (C.baseChange Ω).toScheme.presheaf.stalk z.1 := ((bcProj C).stalkMap z.1).hom.comp ((trivIso π).hom.stalkMap (ptZ_K C π z)).hom
    let η_X : B_X → PowerSeries Ω := fun b => psCoeffT₁ Ω (liftValB π z j₁.σ j₁.hpt b) - psCoeffT₁ Ω (liftValB π z j₀.σ j₀.hpt b) - Φ₀ (θ.hom (tdX₂B π z b))
    η_X (b₁ * b₂) = Φ₀ (f_XtoRz b₁) * η_X b₂ + Φ₀ (f_XtoRz b₂) * η_X b₁ := by
  intro Ω B_tot B_X f_XtoRz η_X
  let _ : DecidableEq (OrderDual (TopologicalSpace.OpenNhds (ptX_K π z))) := Classical.decEq _
  let J := siteTop (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier
  let R₂ := inverseImageBaseRing (trivH₀ π ≫ trivJ₀ K D); let a₂ := structureRingMap (trivH₀ π ≫ trivJ₀ K D)
  let P_can := presMap R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _)
  have hpv : ∀ (U : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier) (s : B_tot.obj.obj (op U)),
      (P_can.hom.app (op U)).hom ((freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U) s) = s := fun U s =>
    presMap_var_apply R₂ B_tot a₂ (underlyingPresheaf J B_tot) (𝟙 _) U s
  let M₂ := (stalkFunctorX₀ π z).obj (trivSeqComp π).X₂
  obtain ⟨U₁, hx₁, s₁, rfl⟩ := exists_germ_eq B_tot.obj b₁; obtain ⟨U₂, hx₂, s₂, rfl⟩ := exists_germ_eq B_tot.obj b₂
  let U := U₁ ⊓ U₂; have hx : ptX_K π z ∈ U := ⟨hx₁, hx₂⟩; let s₁' := (B_tot.obj.map (homOfLE (inf_le_left : U ≤ U₁)).op).hom s₁; let s₂' := (B_tot.obj.map (homOfLE (inf_le_right : U ≤ U₂)).op).hom s₂
  have hs₁ : (TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₁' = (TopCat.Presheaf.germ B_tot.obj U₁ (ptX_K π z) hx₁).hom s₁ := germ_res_apply B_tot.obj (homOfLE inf_le_left) _ hx s₁
  have hs₂ : (TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₂' = (TopCat.Presheaf.germ B_tot.obj U₂ (ptX_K π z) hx₂).hom s₂ := germ_res_apply B_tot.obj (homOfLE inf_le_right) _ hx s₂
  let v := (freeAlgebraSheafVariable J R₂ (underlyingPresheaf J B_tot)).app (op U); let tdU := tensorDifferential.{u, u, u, u} J R₂ (presFree R₂ (underlyingPresheaf J B_tot)) B_tot (presCoeff R₂ (underlyingPresheaf J B_tot)) P_can (op U)
  let R_z := (C.baseChange Ω).toScheme.presheaf.stalk z.1
  let _ := smoothCurveStalkAlgebra (C.baseChange Ω) z.1
  let s_P : kernelIdeal P_can.hom (op U) := ⟨v (s₁' * s₂') - v s₁' * v s₂', by change (P_can.hom.app (op U)).hom _ = 0; dsimp only [v]; simp only [map_sub, map_mul, hpv, sub_self]⟩
  have hm_sp : (modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1) =
      (modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v (s₁' * s₂'))) -
      (modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (s₁' • tdU (v s₂')) -
      (modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (s₂' • tdU (v s₁')) :=
    presSeq_modGerm_td_mul_sub R₂ B_tot a₂ (ptX_K π z) U hx s₁' s₂'
  have hu_sp : unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1)) =
      unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v (s₁' * s₂')))) -
      f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₁') •
        unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v s₂'))) -
      f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₂') •
        unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v s₁'))) := by
    have hsm1 := unitXΩ_germ_smul_stalk π z (M := (trivSeqComp π).X₂) U hx s₁' (tdU (v s₂'))
    have hsm2 := unitXΩ_germ_smul_stalk π z (M := (trivSeqComp π).X₂) U hx s₂' (tdU (v s₁'))
    exact sub_sub_congr ((congrArg (unitXΩ π z M₂) hm_sp).trans <|
      (unitXΩ_sub_stalk π z (trivSeqComp π).X₂ _ _).trans <|
        congrArg (· - _) (unitXΩ_sub_stalk π z (trivSeqComp π).X₂ _ _)) rfl hsm1 hsm2
  have hlu_a : (L_u_comp π z).hom (unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU (v (s₁' * s₂'))))) =
      f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₁') •
        KaehlerDifferential.D Ω R_z (f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₂')) +
      f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₂') •
        KaehlerDifferential.D Ω R_z (f_XtoRz ((TopCat.Presheaf.germ B_tot.obj U (ptX_K π z) hx).hom s₁')) :=
    (L_u_comp_td_var π z U hx (s₁' * s₂')).trans <|
      (congrArg (KaehlerDifferential.D Ω R_z) ((congrArg f_XtoRz (map_mul _ s₁' s₂')).trans (map_mul f_XtoRz _ _))).trans
        ((KaehlerDifferential.D Ω R_z).leibniz _ _)
  have hlu0 : (L_u_comp π z).hom (unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1))) = 0 :=
    linear_sub_sub_eq_zero_mul (L_u_comp π z).hom hu_sp hlu_a
      (L_u_comp_td_var π z U hx s₂') (L_u_comp_td_var π z U hx s₁')
  let g₁ := (TopCat.Presheaf.germ B_tot.obj U₁ (ptX_K π z) hx₁).hom s₁
  let g₂ := (TopCat.Presheaf.germ B_tot.obj U₂ (ptX_K π z) hx₂).hom s₂
  have hfl : ∀ {L} (j : FirstOrderTestJet π z L Φ₀),
      psCoeffT₁ Ω (freeLiftPhi j.σ j.hpt ((TopCat.Presheaf.germ (presFree R₂ (underlyingPresheaf J B_tot)).obj U (ptX_K π z) hx).hom s_P.1)) =
        psCoeffT₁ Ω (liftValB π z j.σ j.hpt (g₁ * g₂)) -
          (Φ₀ (f_XtoRz g₁) * psCoeffT₁ Ω (liftValB π z j.σ j.hpt g₂) + Φ₀ (f_XtoRz g₂) * psCoeffT₁ Ω (liftValB π z j.σ j.hpt g₁)) := fun j =>
    (firstOrder_freeLift_mul_sub π z Φ₀ j U hx s₁' s₂').trans (by rw [hs₁, hs₂])
  have htd_sp_B : unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1)) =
      tdX₂B π z (g₁ * g₂) - f_XtoRz g₁ • tdX₂B π z g₂ - f_XtoRz g₂ • tdX₂B π z g₁ :=
    sub_sub_congr hu_sp
      ((tdX₂_germ_eq π z U hx (s₁' * s₂')).trans (congrArg (tdX₂B π z) ((map_mul _ s₁' s₂').trans (congrArg₂ (· * ·) hs₁ hs₂))))
      (congrArg₂ (· • ·) (congrArg f_XtoRz hs₁) ((tdX₂_germ_eq π z U hx s₂').trans (congrArg (tdX₂B π z) hs₂)))
      (congrArg₂ (· • ·) (congrArg f_XtoRz hs₂) ((tdX₂_germ_eq π z U hx s₁').trans (congrArg (tdX₂B π z) hs₁)))
  have h_rhs : Φ₀ (θ.hom (unitXΩ π z M₂ ((modGerm (trivSeqComp π).X₂ U (ptX_K π z) hx).hom (tdU s_P.1)))) =
      Φ₀ (θ.hom (tdX₂B π z (g₁ * g₂))) - Φ₀ (f_XtoRz g₁) * Φ₀ (θ.hom (tdX₂B π z g₂)) - Φ₀ (f_XtoRz g₂) * Φ₀ (θ.hom (tdX₂B π z g₁)) :=
    ringHom_linearMap_sub_smul_sub Φ₀ θ.hom htd_sp_B
  have hev := firstOrder_eval_zero_lu π z 𝒟_inf hcompat1 θ hθ Φ₀ j₁ j₀ hinj_f U hx s_P hlu0
  have hev' := sub_eq_transport hev (hfl j₁) (hfl j₀) h_rhs
  dsimp only [η_X]; exact ring_eta_mul hev'

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
lemma firstOrder_hD_proj (π : CurveCover K C D) :
    ((triv𝒟₀ π).cover.toHom ≫ Deformation.baseThickening (TruncPoly.smallExtension (k := K) 0) D) ≫
      Deformation.constCurveToCurve D (TruncPoly K 1) = (trivIso π).inv ≫ π.toHom := by
  have hbt : Deformation.baseThickening (TruncPoly.smallExtension (k := K) 0) D ≫ Deformation.constCurveToCurve D (TruncPoly K 1) =
      Deformation.constCurveToCurve D (TruncPoly K 0) := by
    dsimp only [Deformation.baseThickening, Deformation.constCurveToCurve]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  rw [Category.assoc, hbt, ← truncZeroSchemeIso_inv_eq_constCurveToCurve D]
  calc (triv𝒟₀ π).cover.toHom ≫ (truncZeroSchemeIso D).inv
      = ((trivIso π).inv ≫ (trivIso π).hom) ≫ (triv𝒟₀ π).cover.toHom ≫ (truncZeroSchemeIso D).inv := by
          rw [Iso.inv_hom_id, Category.id_comp]
    _ = (trivIso π).inv ≫ ((trivIso π).hom ≫ (triv𝒟₀ π).cover.toHom) ≫ (truncZeroSchemeIso D).inv := by
          simp only [Category.assoc]
    _ = (trivIso π).inv ≫ (π.toHom ≫ (truncZeroSchemeIso D).hom) ≫ (truncZeroSchemeIso D).inv := by
          rw [trivialZeroSchemeIso_hom_cover]
    _ = (trivIso π).inv ≫ π.toHom := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_h_DK_b_eq (π : CurveCover K C D) (z : ramSupport π)
    (V_D : D.toScheme.Opens) (hy_D : (bcProj D).base ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) ∈ V_D)
    (d : Γ(D.toScheme, V_D)) :
    let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
    let B_tot := (triv𝒟₀ π).C_A.toScheme.toRingedSpace.sheaf
    let g := trivH₀ π ≫ trivJ₀ K D; let a₂ := structureRingMap g
    let pD1 := Deformation.constCurveToCurve D (TruncPoly K 1)
    let V₁ := pD1 ⁻¹ᵁ V_D; let U₁ : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier := (Opens.map g.hom.base).obj V₁
    let s₁ : Γ((constCurve D (TruncPoly K 1)).toScheme, V₁) := (pD1.app V_D).hom d
    let u₁ : (inverseImageBaseRing g).obj.obj (op U₁) := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).unit.app (constCurve D (TruncPoly K 1)).toScheme.sheaf |>.hom.app (op V₁)).hom s₁
    let h_inv_pt : (trivIso π).inv.base (ptX_K π z) = ptZ_K C π z := congrArg (fun f => f.base (ptZ_K C π z)) (trivIso π).hom_inv_id
    let hb_eq : π.toHom.base (ptZ_K C π z) = (bcProj D).base (πΩ.toHom.base z.1) := congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base z.1) (isPullback_baseChangeCover Ω π).w
    let iso_CtoX : C.toScheme.presheaf.stalk (ptZ_K C π z) →+* ToType (TopCat.Presheaf.stalk B_tot.obj (ptX_K π z)) :=
      ((C.toScheme.presheaf.stalkCongr (.of_eq h_inv_pt.symm)).hom ≫ (trivIso π).inv.stalkMap (ptX_K π z)).hom
    let d_C : C.toScheme.presheaf.stalk (ptZ_K C π z) := (π.toHom.stalkMap (ptZ_K C π z)).hom ((D.toScheme.presheaf.germ V_D (π.toHom.base (ptZ_K C π z)) (hb_eq.symm ▸ hy_D)).hom d)
    ∃ hx_pt : ptX_K π z ∈ U₁, (TopCat.Presheaf.germ B_tot.obj U₁ (ptX_K π z) hx_pt).hom ((a₂.hom.app (op U₁)).hom u₁) = iso_CtoX d_C := by
  intro Ω πΩ B_tot g a₂ pD1 V₁ U₁ s₁ u₁ h_inv_pt hb_eq iso_CtoX d_C
  let g_sch : (triv𝒟₀ π).C_A.toScheme ⟶ (constCurve D (TruncPoly K 1)).toScheme := (triv𝒟₀ π).cover.toHom ≫ Deformation.baseThickening (TruncPoly.smallExtension (k := K) 0) D
  have hD_proj : g_sch ≫ pD1 = (trivIso π).inv ≫ π.toHom := firstOrder_hD_proj π
  have hx_pt : ptX_K π z ∈ U₁ := by change (g_sch ≫ pD1).base (ptX_K π z) ∈ V_D; rw [hD_proj, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply, h_inv_pt, hb_eq]; exact hy_D
  refine ⟨hx_pt, ?_⟩
  rw [structureRingMap_unit_apply g V₁ s₁]
  exact scheme_comp_germ_eq_stalkMap g_sch pD1 (trivIso π).inv π.toHom hD_proj (ptX_K π z) (ptZ_K C π z) h_inv_pt V_D hx_pt (hb_eq.symm ▸ hy_D) d

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_h_DK_sigma0 (π : CurveCover K C D) (z : ramSupport π)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (V_D : D.toScheme.Opens) (hy_D : (bcProj D).base ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) ∈ V_D)
    (d : Γ(D.toScheme, V_D))
    (hx_pt : ptX_K π z ∈ (Opens.map (trivH₀ π ≫ trivJ₀ K D).hom.base).obj (Deformation.constCurveToCurve D (TruncPoly K 1) ⁻¹ᵁ V_D)) :
    let Ω := AlgebraicClosure K
    let L₀ : LiftOfDeformation π (TruncPoly.smallExtension (k := K) 0) (triv𝒟₀ π) := zeroLiftOfFirstOrder (DeformationOver.trivial π (TruncPoly.aug 1))
    let j₀ := mkFirstOrderTestJet₀ π z Φ₀ hΦ₀_alg
    let g := trivH₀ π ≫ trivJ₀ K D; let pD1 := Deformation.constCurveToCurve D (TruncPoly K 1)
    let V₁ := pD1 ⁻¹ᵁ V_D; let U₁ : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier := (Opens.map g.hom.base).obj V₁
    let s₁ : Γ((constCurve D (TruncPoly K 1)).toScheme, V₁) := (pD1.app V_D).hom d
    let u₁ : (inverseImageBaseRing g).obj.obj (op U₁) := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).unit.app (constCurve D (TruncPoly K 1)).toScheme.sheaf |>.hom.app (op V₁)).hom s₁
    psCoeffT₁ Ω (solStalkPhi j₀.σ j₀.hpt ((TopCat.Presheaf.germ L₀.toSolution.thickenedSheaf.obj U₁ (ptX_K π z) hx_pt).hom ((L₀.toSolution.toAlgebraExtension.base.hom.app (op U₁)).hom u₁))) = 0 := by
  intro Ω L₀ j₀ g pD1 V₁ U₁ s₁ u₁
  let PS_Ω1 := PowerSeries (TruncPoly Ω 1)
  let _ : IsLocalHom (algebraMap Ω (TruncPoly Ω 1)) := inferInstance
  let _ : IsLocalHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1))) := isLocalHom_powerSeriesMap_of_isLocalHom _
  let _ : IsLocalHom (CommRingCat.ofHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1)))).hom := isLocalHom_powerSeriesMap_of_isLocalHom _
  let hb_eq : π.toHom.base (ptZ_K C π z) = (bcProj D).base ((CurveCover.baseChange Ω π).toHom.base z.1) := congrArg (fun f : (C.baseChange Ω).toScheme ⟶ D.toScheme => f.base z.1) (isPullback_baseChangeCover Ω π).w
  let Φ_0_CΩ := (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1))).comp Φ₀
  let σ₀_toC : Spec (.of PS_Ω1) ⟶ C.toScheme := Spec.map (CommRingCat.ofHom Φ_0_CΩ) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1 ≫ bcProj C
  have hbase := solStalkPhi_base π z j₀.σ j₀.hpt V₁ s₁ hx_pt
  have hcov0 : (j₀.σ ≫ L₀.𝒟'.cover.toHom) ≫ pD1 = Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1)))) ≫ Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1 ≫ bcProj C ≫ π.toHom := by
    rw [Category.assoc, show L₀.𝒟'.cover.toHom ≫ pD1 = Deformation.constCurveToCurve C (TruncPoly K 1) ≫ π.toHom from pullback.lift_snd _ _ _, ← Category.assoc,
      show j₀.σ ≫ Deformation.constCurveToCurve C (TruncPoly K 1) = σ₀_toC from mkFirstOrderTestJet₀_snd π z Φ₀ hΦ₀_alg]
    dsimp only [σ₀_toC, Φ_0_CΩ]; rw [CommRingCat.ofHom_comp, Spec.map_comp]; simp only [Category.assoc]
  let g₀ : Spec (.of (PowerSeries Ω)) ⟶ D.toScheme := Spec.map (CommRingCat.ofHom Φ₀) ≫ (C.baseChange Ω).toScheme.fromSpecStalk z.1 ≫ bcProj C ≫ π.toHom
  have hg₀_mem : g₀.base (IsLocalRing.closedPoint (PowerSeries Ω)) ∈ V_D := by
    change π.toHom.base ((bcProj C).base (((C.baseChange Ω).toScheme.fromSpecStalk z.1).base ((Spec.map (CommRingCat.ofHom Φ₀)).base (IsLocalRing.closedPoint (PowerSeries Ω))))) ∈ V_D
    rw [AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom Φ₀), (C.baseChange Ω).toScheme.fromSpecStalk_closedPoint, hb_eq]
    exact hy_D
  have hmem0 : ((j₀.σ ≫ L₀.𝒟'.cover.toHom) ≫ pD1).base (IsLocalRing.closedPoint PS_Ω1) ∈ V_D := by
    rw [hcov0]
    change g₀.base ((Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1))))).base (IsLocalRing.closedPoint PS_Ω1)) ∈ V_D
    rw [AlgebraicGeometry.Spec_closedPoint (f := CommRingCat.ofHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1))))]
    exact hg₀_mem
  have hmem0_r : (Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1)))) ≫ g₀).base (IsLocalRing.closedPoint PS_Ω1) ∈ V_D := hcov0 ▸ hmem0
  have hcongr0 : (Scheme.stalkClosedPointTo ((j₀.σ ≫ L₀.𝒟'.cover.toHom) ≫ pD1)).hom ((D.toScheme.presheaf.germ V_D _ hmem0).hom d) =
      (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1)))) ≫ g₀)).hom ((D.toScheme.presheaf.germ V_D _ hmem0_r).hom d) := by
    rw [stalkClosedPointTo_congr hcov0, stalkCongr_hom, germ_stalkSpecializes_apply]
  have hval0 : (Scheme.stalkClosedPointTo (j₀.σ ≫ L₀.𝒟'.cover.toHom)).hom ((constCurve D (TruncPoly K 1)).toScheme.presheaf.germ V₁ _ hmem0 s₁) =
      PowerSeries.map (algebraMap Ω (TruncPoly Ω 1)) ((Scheme.stalkClosedPointTo g₀).hom ((D.toScheme.presheaf.germ V_D _ hg₀_mem).hom d)) :=
    (germ_stalkClosedPointTo_comp_congr (j₀.σ ≫ L₀.𝒟'.cover.toHom) pD1 rfl V_D hmem0 hmem0 d).trans <|
      hcongr0.trans (stalkClosedPointTo_specMap_comp (PowerSeries.map (algebraMap Ω (TruncPoly Ω 1))) g₀ V_D hmem0_r hg₀_mem d)
  exact (congrArg (psCoeffT₁ Ω) (hbase.trans hval0)).trans (psCoeffT₁_map_algebraMap _)

set_option backward.isDefEq.respectTransparency false in
lemma firstOrder_h_DK_sigma1 (π : CurveCover K C D) {ξ₀ : Abelian.Ext.{u} (curveCoverCotangentSheaf π) (SheafOfModules.unit C.toScheme.ringCatSheaf) 1}
    (𝒟_inf : DeformationOver π (powerSeriesAug K))
    (hcompat1 : DeformationOver.Isomorphic (𝒟_inf.baseChange (truncToTruncPoly K 1) (aug_comp_truncToTruncPoly K 1)) (firstOrderDeformationOfExtClass π ξ₀))
    (z : ramSupport π) (c : LocalFormalChart π 𝒟_inf z) (hzW : (redToBaseCΩ π 𝒟_inf).base z.1 ∈ c.W)
    (Φ₀ : (C.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk z.1 →+* PowerSeries (AlgebraicClosure K)) [IsLocalHom Φ₀]
    (hΦ₀_alg : ∀ cc : AlgebraicClosure K, Φ₀ ((smoothCurveStalkAlgebra (C.baseChange (AlgebraicClosure K)) z.1).algebraMap cc) = PowerSeries.C cc)
    (hΦ₀_comp : ∀ s : Γ((𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme, c.W),
      Φ₀ (((C.baseChange (AlgebraicClosure K)).toScheme.presheaf.germ _ z.1 hzW).hom (((redToBaseCΩ π 𝒟_inf).appLE c.W ((redToBaseCΩ π 𝒟_inf) ⁻¹ᵁ c.W) le_rfl).hom s)) =
        PowerSeries.map (powerSeriesAug (AlgebraicClosure K)).toRingHom (c.Φ_C s))
    (htau_pt : (tauInf π 𝒟_inf z c).base (IsLocalRing.closedPoint (PowerSeries (TruncPoly (AlgebraicClosure K) 1))) = (redToBaseCΩ π 𝒟_inf).base z.1)
    (hb_cov_pt : (covToBaseDΩ π 𝒟_inf).base ((redToBaseCΩ π 𝒟_inf).base z.1) = (CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1)
    (Φ_D_1 : (D.baseChange (AlgebraicClosure K)).toScheme.presheaf.stalk ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) →+* PowerSeries (TruncPoly (AlgebraicClosure K) 1))
    (hΦ_D_1_cov :
      let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
      let C_psΩ := (𝒟_inf.C_A.baseChange (decompBaseMapKΩ K)).toScheme; let D_Ω := (D.baseChange Ω).toScheme; let τ_inf := tauInf π 𝒟_inf z c
      ∀ (V : D_Ω.Opens) (hxV : πΩ.toHom.base z.1 ∈ V) (s : Γ(D_Ω, V)),
        Φ_D_1 ((D_Ω.presheaf.germ V (πΩ.toHom.base z.1) hxV).hom s) = (Scheme.stalkClosedPointTo τ_inf).hom ((C_psΩ.presheaf.germ (covToBaseDΩ π 𝒟_inf ⁻¹ᵁ V) (τ_inf.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly Ω 1))))
          (by change (covToBaseDΩ π 𝒟_inf).base (τ_inf.base (IsLocalRing.closedPoint (PowerSeries (TruncPoly Ω 1)))) ∈ V; rw [htau_pt, hb_cov_pt]; exact hxV)).hom (((covToBaseDΩ π 𝒟_inf).app V).hom s)))
    (V_D : D.toScheme.Opens) (hy_D : (bcProj D).base ((CurveCover.baseChange (AlgebraicClosure K) π).toHom.base z.1) ∈ V_D)
    (d : Γ(D.toScheme, V_D))
    (hx_pt : ptX_K π z ∈ (Opens.map (trivH₀ π ≫ trivJ₀ K D).hom.base).obj (Deformation.constCurveToCurve D (TruncPoly K 1) ⁻¹ᵁ V_D)) :
    let Ω := AlgebraicClosure K; let πΩ := CurveCover.baseChange Ω π
    let L₁ := liftFromCompat₁ π 𝒟_inf hcompat1
    let j₁ := mkFirstOrderTestJet₁ π z 𝒟_inf hcompat1 c hzW Φ₀ hΦ₀_alg hΦ₀_comp
    let g := trivH₀ π ≫ trivJ₀ K D; let pD1 := Deformation.constCurveToCurve D (TruncPoly K 1)
    let V₁ := pD1 ⁻¹ᵁ V_D; let U₁ : Opens (triv𝒟₀ π).C_A.toScheme.toRingedSpace.carrier := (Opens.map g.hom.base).obj V₁
    let s₁ : Γ((constCurve D (TruncPoly K 1)).toScheme, V₁) := (pD1.app V_D).hom d
    let u₁ : (inverseImageBaseRing g).obj.obj (op U₁) := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.hom.base).unit.app (constCurve D (TruncPoly K 1)).toScheme.sheaf |>.hom.app (op V₁)).hom s₁
    solStalkPhi j₁.σ j₁.hpt ((TopCat.Presheaf.germ L₁.toSolution.thickenedSheaf.obj U₁ (ptX_K π z) hx_pt).hom ((L₁.toSolution.toAlgebraExtension.base.hom.app (op U₁)).hom u₁)) =
      Φ_D_1 (((bcProj D).stalkMap (πΩ.toHom.base z.1)).hom ((D.toScheme.presheaf.germ V_D _ hy_D).hom d)) := by
  intro Ω πΩ L₁ j₁ g pD1 V₁ U₁ s₁ u₁
  let PS_Ω1 := PowerSeries (TruncPoly Ω 1); let τ_inf := tauInf π 𝒟_inf z c
  rw [solStalkPhi_base π z j₁.σ j₁.hpt V₁ s₁ hx_pt]
  have hcov1 : (j₁.σ ≫ L₁.𝒟'.cover.toHom) ≫ pD1 = τ_inf ≫ covToBaseDΩ π 𝒟_inf ≫ bcProj D := by
    have hl : L₁.𝒟'.cover.toHom ≫ pD1 = pullback.snd (Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)) 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom ≫ Deformation.constCurveToCurve D (PowerSeries K) := by
      change (_ ≫ (DeformationOver.constCurveBaseChangeIso D (truncToTruncPoly K 1)).hom) ≫ pD1 = _
      have h1 : (DeformationOver.constCurveBaseChangeIso D (truncToTruncPoly K 1)).hom ≫ pD1 = pullback.snd _ (constCurve D (PowerSeries K)).str ≫ Deformation.constCurveToCurve D (PowerSeries K) := pullback.lift_snd _ _ _
      have h2 : (RelativeCurveCover.baseChange (Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)) 𝒟_inf.cover).toHom ≫ pullback.snd _ (constCurve D (PowerSeries K)).str = pullback.snd _ 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom := by
        dsimp only [RelativeCurveCover.baseChange]; exact pullback.lift_snd _ _ _
      calc _ = (RelativeCurveCover.baseChange (Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)) 𝒟_inf.cover).toHom ≫ (DeformationOver.constCurveBaseChangeIso D (truncToTruncPoly K 1)).hom ≫ pD1 := Category.assoc _ _ _
        _ = ((RelativeCurveCover.baseChange (Spec.map (CommRingCat.ofHom (truncToTruncPoly K 1).toRingHom)) 𝒟_inf.cover).toHom ≫ pullback.snd _ (constCurve D (PowerSeries K)).str) ≫ Deformation.constCurveToCurve D (PowerSeries K) := by rw [h1, ← Category.assoc]
        _ = _ := by rw [h2, Category.assoc]
    have hr : covToBaseDΩ π 𝒟_inf ≫ bcProj D = pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom ≫ Deformation.constCurveToCurve D (PowerSeries K) := by
      dsimp only [covToBaseDΩ]
      have h1 : projConstCurveBaseChangeΩ D ≫ bcProj D = pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str ≫ Deformation.constCurveToCurve D (PowerSeries K) := pullback.lift_snd _ _ _
      have h2 : (RelativeCurveCover.baseChange (decompBaseMapKΩ K) 𝒟_inf.cover).toHom ≫ pullback.snd (decompBaseMapKΩ K) (constCurve D (PowerSeries K)).str = pullback.snd (decompBaseMapKΩ K) 𝒟_inf.C_A.str ≫ 𝒟_inf.cover.toHom := by
        dsimp only [RelativeCurveCover.baseChange]; exact pullback.lift_snd _ _ _
      rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]
    rw [Category.assoc, hl, hr, ← Category.assoc, mkFirstOrderTestJet₁_snd π z 𝒟_inf hcompat1 c hzW Φ₀ hΦ₀_alg hΦ₀_comp]; simp only [Category.assoc]; rfl
  have hmem1 : ((j₁.σ ≫ L₁.𝒟'.cover.toHom) ≫ pD1).base (IsLocalRing.closedPoint PS_Ω1) ∈ V_D := by
    rw [hcov1]
    change (bcProj D).base ((covToBaseDΩ π 𝒟_inf).base (τ_inf.base (IsLocalRing.closedPoint PS_Ω1))) ∈ V_D
    rw [htau_pt, hb_cov_pt]; exact hy_D
  have hmem1_r : (τ_inf ≫ covToBaseDΩ π 𝒟_inf ≫ bcProj D).base (IsLocalRing.closedPoint PS_Ω1) ∈ V_D := hcov1 ▸ hmem1
  have hcongr1 : (Scheme.stalkClosedPointTo ((j₁.σ ≫ L₁.𝒟'.cover.toHom) ≫ pD1)).hom ((D.toScheme.presheaf.germ V_D _ hmem1).hom d) =
      (Scheme.stalkClosedPointTo (τ_inf ≫ covToBaseDΩ π 𝒟_inf ≫ bcProj D)).hom ((D.toScheme.presheaf.germ V_D _ hmem1_r).hom d) := by
    rw [stalkClosedPointTo_congr hcov1, stalkCongr_hom, germ_stalkSpecializes_apply]
  have hmid := (germ_stalkClosedPointTo_comp_congr (j₁.σ ≫ L₁.𝒟'.cover.toHom) pD1 rfl V_D hmem1 _ d).trans <|
    hcongr1.trans (germ_stalkClosedPointTo_comp_congr τ_inf (covToBaseDΩ π 𝒟_inf ≫ bcProj D) rfl V_D hmem1_r _ d).symm
  exact hmid.trans <|
    (congrArg (Scheme.stalkClosedPointTo τ_inf).hom (congrArg _ (by rw [Scheme.Hom.comp_app]; rfl))).trans <|
      (hΦ_D_1_cov ((bcProj D) ⁻¹ᵁ V_D) hy_D (((bcProj D).app V_D).hom d)).symm.trans <|
        congrArg Φ_D_1 (Scheme.Hom.germ_stalkMap_apply (bcProj D) V_D (πΩ.toHom.base z.1) hy_D d).symm

end
end LocalChartDerivationHelpers
end SimplyBranched.Deformation
