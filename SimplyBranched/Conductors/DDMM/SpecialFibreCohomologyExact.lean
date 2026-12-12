/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreCohomologyBase

/-!
# Special-Fibre Étale Cohomology: Normalization Exact Sequence & `H²` Isomorphism

For a semistable model `M : SemistableModel p L H` with special fibre `X₀ = M.specialFibre` and any
commutative ring `Λ`, building on `SimplyBranched.Conductors.DDMM.SpecialFibreCohomologyBase`, this
module constructs the normalization short exact sequence on `H¹` and the pullback isomorphism on `H²`:
- `graphH1ToSpecialFibre : graphH1 M Λ →ₗ[Λ] etaleH1 M.specialFibre Λ`
- `specialFibreH1ToComponents : etaleH1 M.specialFibre Λ →ₗ[Λ] ∀ v, etaleH1 (C v) Λ`
- `graphH1ToSpecialFibre_injective`, `range_graphH1ToSpecialFibre_eq_ker`,
  `specialFibreH1ToComponents_surjective`
- `specialFibreH2EquivComponents : H²(X₀, Λ) ≃ₗ[Λ] ∀ v, H²(C_v, Λ)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u w

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section AbstractDiagramChases

variable {C : Type*} [Category C] [Abelian C]

lemma ext_comp_extClass_eq_zero_of_shortExact {Z : C} {S : ShortComplex C} [HasExt.{w} C]
    (hS : S.ShortExact)
    {V E H₁ : Type*} [AddCommGroup V] [AddCommGroup E] [AddCommGroup H₁]
    (e₁ : Abelian.Ext.{w} Z S.X₁ 1 ≃+ H₁)
    (e₂ : Abelian.Ext.{w} Z S.X₂ 0 ≃+ V)
    (e₃ : Abelian.Ext.{w} Z S.X₃ 0 ≃+ E)
    (d : V →+ E) (δ : E →+ H₁)
    (hd : ∀ x : Abelian.Ext.{w} Z S.X₂ 0,
      e₃ (x.comp (Abelian.Ext.mk₀.{w} S.g) (add_zero 0)) = d (e₂ x))
    (hδ : ∀ g : E, δ g = e₁ ((e₃.symm g).comp hS.extClass (zero_add 1)))
    (f : V) :
    δ (d f) = 0 := by
  have h0 : d f = e₃ ((e₂.symm f).comp (Abelian.Ext.mk₀.{w} S.g) (add_zero 0)) :=
    (congrArg d (e₂.apply_symm_apply f)).symm.trans (hd (e₂.symm f)).symm
  rw [hδ, h0, e₃.symm_apply_apply, Abelian.Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass, Abelian.Ext.comp_zero, map_zero]

lemma ext_comp_extClass_naturality_of_shortExact {Z : C} {S : ShortComplex C} [HasExt.{w} C]
    (hS : S.ShortExact) (φ : S ⟶ S) (x : Abelian.Ext.{w} Z S.X₃ 0) :
    (x.comp (Abelian.Ext.mk₀.{w} φ.τ₃) (add_zero 0)).comp hS.extClass (zero_add 1) =
      (x.comp hS.extClass (zero_add 1)).comp (Abelian.Ext.mk₀.{w} φ.τ₁) (add_zero 1) := by
  have h1 := Abelian.Ext.comp_assoc x (Abelian.Ext.mk₀.{w} φ.τ₃) hS.extClass
    (add_zero 0) (zero_add 1) (rfl : 0 + 0 + 1 = 1)
  have h2 := (hS.extClass_naturality hS φ).symm
  have h3 := Abelian.Ext.comp_assoc x hS.extClass (Abelian.Ext.mk₀.{w} φ.τ₁)
    (zero_add 1) (add_zero 1) (rfl : 0 + 1 + 0 = 1)
  exact (h1.trans (congrArg (x.comp · (zero_add 1)) h2)).trans h3.symm

lemma ext_ker_le_range_of_shortExact {Z : C} {S : ShortComplex C} [HasExt.{w} C]
    (hS : S.ShortExact)
    {V E H₁ : Type*} [AddCommGroup V] [AddCommGroup E] [AddCommGroup H₁]
    (e₁ : Abelian.Ext.{w} Z S.X₁ 1 ≃+ H₁)
    (e₂ : Abelian.Ext.{w} Z S.X₂ 0 ≃+ V)
    (e₃ : Abelian.Ext.{w} Z S.X₃ 0 ≃+ E)
    (d : V →+ E) (δ : E →+ H₁)
    (hd : ∀ x : Abelian.Ext.{w} Z S.X₂ 0,
      e₃ (x.comp (Abelian.Ext.mk₀.{w} S.g) (add_zero 0)) = d (e₂ x))
    (hδ : ∀ g : E, δ g = e₁ ((e₃.symm g).comp hS.extClass (zero_add 1)))
    (g : E) (hg : δ g = 0) :
    ∃ f : V, d f = g := by
  have h0 : (e₃.symm g).comp hS.extClass (zero_add 1) = 0 :=
    e₁.injective ((hδ g).symm.trans (hg.trans (map_zero e₁).symm))
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS (e₃.symm g) (zero_add 1) h0
  exact ⟨e₂ x₂, (hd x₂).symm.trans ((congrArg e₃ hx₂).trans (e₃.apply_symm_apply g))⟩

lemma ext_range_eq_ker_of_shortExact {Z : C} {S : ShortComplex C} [HasExt.{w} C]
    (hS : S.ShortExact)
    {E H₁ B₁ : Type*} [AddCommGroup E] [AddCommGroup H₁] [AddCommGroup B₁]
    (e₁ : Abelian.Ext.{w} Z S.X₁ 1 ≃+ H₁)
    (e₂ : Abelian.Ext.{w} Z S.X₂ 1 ≃+ B₁)
    (e₃ : Abelian.Ext.{w} Z S.X₃ 0 ≃+ E)
    (δ : E →+ H₁) (q : H₁ →+ B₁)
    (hδ : ∀ g : E, δ g = e₁ ((e₃.symm g).comp hS.extClass (zero_add 1)))
    (hq : ∀ x : H₁, q x = e₂ ((e₁.symm x).comp (Abelian.Ext.mk₀.{w} S.f) (add_zero 1)))
    (x : H₁) :
    (∃ g : E, δ g = x) ↔ q x = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [hq, hδ, e₁.symm_apply_apply, Abelian.Ext.comp_assoc_of_third_deg_zero,
      hS.extClass_comp, Abelian.Ext.comp_zero, map_zero]
  · intro hx
    have hf0 : (e₁.symm x).comp (Abelian.Ext.mk₀.{w} S.f) (add_zero 1) = 0 :=
      e₂.injective ((hq x).symm.trans (hx.trans (map_zero e₂).symm))
    obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ Z hS (e₁.symm x) hf0 (zero_add 1)
    refine ⟨e₃ x₃, (hδ (e₃ x₃)).trans ?_⟩
    rw [e₃.symm_apply_apply, hx₃, e₁.apply_symm_apply]

lemma ext_surjective_of_shortExact {Z : C} {S : ShortComplex C} [HasExt.{w} C]
    (hS : S.ShortExact) {n : ℕ}
    (hsub : Subsingleton (Abelian.Ext.{w} Z S.X₃ n))
    {Hₙ Bₙ : Type*} [AddCommGroup Hₙ] [AddCommGroup Bₙ]
    (e₁ : Abelian.Ext.{w} Z S.X₁ n ≃+ Hₙ)
    (e₂ : Abelian.Ext.{w} Z S.X₂ n ≃+ Bₙ)
    (q : Hₙ →+ Bₙ)
    (hq : ∀ x : Hₙ, q x = e₂ ((e₁.symm x).comp (Abelian.Ext.mk₀.{w} S.f) (add_zero n))) :
    Function.Surjective q := by
  intro α
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS (e₂.symm α)
    (@Subsingleton.elim _ hsub _ _)
  refine ⟨e₁ x, (hq (e₁ x)).trans ?_⟩
  rw [e₁.symm_apply_apply, hx, e₂.apply_symm_apply]

lemma ext_bijective_of_shortExact {Z : C} {S : ShortComplex C} [HasExt.{w} C]
    (hS : S.ShortExact) {n₀ n₁ : ℕ} (hn : n₀ + 1 = n₁)
    (hsub₀ : Subsingleton (Abelian.Ext.{w} Z S.X₃ n₀))
    (hsub₁ : Subsingleton (Abelian.Ext.{w} Z S.X₃ n₁))
    {Hₙ Bₙ : Type*} [AddCommGroup Hₙ] [AddCommGroup Bₙ]
    (e₁ : Abelian.Ext.{w} Z S.X₁ n₁ ≃+ Hₙ)
    (e₂ : Abelian.Ext.{w} Z S.X₂ n₁ ≃+ Bₙ)
    (q : Hₙ →+ Bₙ)
    (hq : ∀ x : Hₙ, q x = e₂ ((e₁.symm x).comp (Abelian.Ext.mk₀.{w} S.f) (add_zero n₁))) :
    Function.Bijective q := by
  refine ⟨?_, ext_surjective_of_shortExact hS hsub₁ e₁ e₂ q hq⟩
  intro x y hxy
  have h0 : q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hf0 : (e₁.symm (x - y)).comp (Abelian.Ext.mk₀.{w} S.f) (add_zero n₁) = 0 :=
    e₂.injective ((hq (x - y)).symm.trans (h0.trans (map_zero e₂).symm))
  obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ Z hS (e₁.symm (x - y)) hf0 hn
  have hzero : e₁.symm (x - y) = 0 :=
    hx₃.symm.trans ((congrArg (·.comp hS.extClass hn) (@Subsingleton.elim _ hsub₀ x₃ 0)).trans
      (Abelian.Ext.zero_comp Z n₀ hS.extClass n₁ hn))
  exact sub_eq_zero.mp (e₁.symm.injective (hzero.trans (map_zero e₁.symm).symm))

end AbstractDiagramChases

section ExactSequenceAndH2

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- Short exactness of `normShortComplex M Λ` (typed directly over `normShortComplex M Λ`). -/
lemma normShortComplex_shortExact (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    (normShortComplex M Λ).ShortExact :=
  normShortComplexObj_shortExact M (AddCommGrpCat.of (ULift.{u + 1, 0} Λ))

/-- Identification `H^q(X₀, (normShortComplex M Λ).X₁) ≃+ H^q(X₀, Λ)` (isolating the definitional
identification of `(normShortComplex M Λ).X₁` from `Ext` diagram chases). -/
def normX1HqEquiv (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] (q : ℕ) :
    Sheaf.H.{u + 1} (normShortComplex M Λ).X₁ q ≃+
      Sheaf.H.{u + 1} (etaleConstSheaf M.specialFibre Λ) q :=
  AddEquiv.refl _

theorem normShortComplexSMul_comm₁₂ (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] (r : Λ) :
    etaleConstSheafSMul M.specialFibre Λ r ≫ (normShortComplex M Λ).f =
      (normShortComplex M Λ).f ≫
        biproduct.map (fun v : M.graph.V =>
          (smallEtalePushforwardAb (M.norm.ν_v v)).map
            (etaleConstSheafSMul (M.graph.C v).toScheme Λ r)) := by
  apply biproduct.hom_ext; intro v
  simp only [normShortComplex, normShortComplexObj, Category.assoc, biproduct.map_π,
    biproduct.lift_π, biproduct.lift_π_assoc]
  exact constSheafPushforwardUnit_natural (M.norm.ν_v v) (etaleSMulHom.{u} Λ r)

theorem normShortComplexSMul_comm₂₃ (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] (r : Λ) :
    biproduct.map (fun v : M.graph.V =>
        (smallEtalePushforwardAb (M.norm.ν_v v)).map
          (etaleConstSheafSMul (M.graph.C v).toScheme Λ r)) ≫
      (normShortComplex M Λ).g =
    (normShortComplex M Λ).g ≫
      biproduct.map (fun e : M.graph.E =>
        (smallEtalePushforwardAb (nodeClosedPoint M e)).map
          (etaleConstSheafSMul (Spec (.of (residueAlgCl L))) Λ r)) := by
  apply biproduct.hom_ext; intro e
  let sk := Spec (.of (residueAlgCl L)); let ie := nodeClosedPoint M e
  let A := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  simp only [normShortComplex, normShortComplexObj, biproduct.lift_π, biproduct.lift_π_assoc,
    Category.assoc, biproduct.map_π, Preadditive.comp_sub, Preadditive.sub_comp,
    normEvDst, normEvSrc, biproduct.map_π_assoc]
  have hbranch : ∀ (v : M.graph.V) (pt : sk ⟶ (M.graph.C v).toScheme) (hpt : ie = pt ≫ M.norm.ν_v v),
      (smallEtalePushforwardAb (M.norm.ν_v v)).map (etaleConstSheafSMul (M.graph.C v).toScheme Λ r) ≫
        (smallEtalePushforwardAb (M.norm.ν_v v)).map (constSheafPushforwardUnit pt A) ≫
        (smallEtalePushforwardAbComp' pt (M.norm.ν_v v) ie hpt).hom.app _ =
      (smallEtalePushforwardAb (M.norm.ν_v v)).map (constSheafPushforwardUnit pt A) ≫
        (smallEtalePushforwardAbComp' pt (M.norm.ν_v v) ie hpt).hom.app _ ≫
        (smallEtalePushforwardAb ie).map (etaleConstSheafSMul sk Λ r) := fun v pt hpt => by
    have h1 : (smallEtalePushforwardAb (M.norm.ν_v v)).map (etaleConstSheafSMul (M.graph.C v).toScheme Λ r) ≫
          (smallEtalePushforwardAb (M.norm.ν_v v)).map (constSheafPushforwardUnit pt A) =
        (smallEtalePushforwardAb (M.norm.ν_v v)).map (constSheafPushforwardUnit pt A) ≫
          (smallEtalePushforwardAb (M.norm.ν_v v)).map ((smallEtalePushforwardAb pt).map (etaleConstSheafSMul sk Λ r)) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (smallEtalePushforwardAb (M.norm.ν_v v)).map (constSheafPushforwardUnit_natural pt (etaleSMulHom.{u} Λ r))
    rw [← Category.assoc, h1, Category.assoc]
    exact congrArg ((smallEtalePushforwardAb (M.norm.ν_v v)).map (constSheafPushforwardUnit pt A) ≫ ·)
      ((smallEtalePushforwardAbComp' pt (M.norm.ν_v v) ie hpt).hom.naturality (etaleConstSheafSMul sk Λ r))
  exact congrArg₂ (· - ·)
    (congrArg (biproduct.π _ (M.graph.dst e) ≫ ·) (hbranch (M.graph.dst e) (pDstPoint M e) (pDstPoint_comp_ν M e).symm))
    (congrArg (biproduct.π _ (M.graph.src e) ≫ ·) (hbranch (M.graph.src e) (pSrcPoint M e) (pSrcPoint_comp_ν M e).symm))

/-- Scalar-multiplication endomorphism of `normShortComplex M Λ` for `r : Λ`. -/
def normShortComplexSMul (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] (r : Λ) :
    normShortComplex M Λ ⟶ normShortComplex M Λ where
  τ₁ := etaleConstSheafSMul M.specialFibre Λ r
  τ₂ := biproduct.map fun v =>
    (smallEtalePushforwardAb (M.norm.ν_v v)).map (etaleConstSheafSMul (M.graph.C v).toScheme Λ r)
  τ₃ := biproduct.map fun e =>
    (smallEtalePushforwardAb (nodeClosedPoint M e)).map (etaleConstSheafSMul (Spec (.of (residueAlgCl L))) Λ r)
  comm₁₂ := normShortComplexSMul_comm₁₂ M Λ r
  comm₂₃ := normShortComplexSMul_comm₂₃ M Λ r

lemma normX1HqEquiv_smul (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (q : ℕ) (r : Λ) (z : Sheaf.H.{u + 1} (normShortComplex M Λ).X₁ q) :
    normX1HqEquiv M Λ q
        (z.comp (Abelian.Ext.mk₀.{u + 1} (normShortComplexSMul M Λ r).τ₁) (add_zero q)) =
      r • normX1HqEquiv M Λ q z := rfl

lemma sheafH_map_normX1HqEquiv_symm (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    {G : Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (φ : etaleConstSheaf M.specialFibre Λ ⟶ G) (q : ℕ)
    (x : Sheaf.H.{u + 1} (etaleConstSheaf M.specialFibre Λ) q) :
    Sheaf.H.map.{u + 1} (φ : (normShortComplex M Λ).X₁ ⟶ G) q ((normX1HqEquiv M Λ q).symm x) =
      Sheaf.H.map.{u + 1} φ q x := rfl

theorem edgesToSpecialFibreH1_map_smul (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (r : Λ) (g : M.graph.E → Λ) :
    let hSE := normShortComplex_shortExact M Λ
    normX1HqEquiv M Λ 1 (((normX3H0Equiv M Λ).symm (r • g)).comp hSE.extClass (zero_add 1)) =
      r • normX1HqEquiv M Λ 1 (((normX3H0Equiv M Λ).symm g).comp hSE.extClass (zero_add 1)) := by
  intro hSE
  let A : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let sk := Spec (.of (residueAlgCl L))
  let G_E : M.graph.E → Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1} := fun e =>
    (smallEtalePushforwardAb (nodeClosedPoint M e)).obj (etaleConstObj sk A)
  have hsmul : (normX3H0Equiv M Λ).symm (r • g) =
      Sheaf.H.map.{u + 1} (normShortComplexSMul M Λ r).τ₃ 0 ((normX3H0Equiv M Λ).symm g) := by
    let x : Sheaf.H.{u + 1} (⨁ G_E) 0 := (normX3H0Equiv M Λ).symm g
    let τ₃ : ⨁ G_E ⟶ ⨁ G_E := (normShortComplexSMul M Λ r).τ₃
    apply (normX3H0Equiv M Λ).injective; rw [AddEquiv.apply_symm_apply]; funext e
    let ie := nodeClosedPoint M e; let x_e := Sheaf.H.map.{u + 1} (biproduct.π G_E e) 0 x
    have hπ : τ₃ ≫ biproduct.π G_E e =
        biproduct.π G_E e ≫ (smallEtalePushforwardAb ie).map (etaleConstSheafSMul sk Λ r) :=
      biproduct.map_π (fun e' : M.graph.E =>
        (smallEtalePushforwardAb (nodeClosedPoint M e')).map (etaleConstSheafSMul sk Λ r)) e
    have hmap : Sheaf.H.map.{u + 1} (biproduct.π G_E e) 0 (Sheaf.H.map.{u + 1} τ₃ 0 x) =
        Sheaf.H.map.{u + 1} ((smallEtalePushforwardAb ie).map (etaleConstSheafSMul sk Λ r)) 0 x_e :=
      ((Sheaf.H.map_comp_apply.{u + 1} τ₃ (biproduct.π G_E e) x).symm.trans
        (congrArg (fun m => Sheaf.H.map.{u + 1} m 0 x) hπ)).trans
        (Sheaf.H.map_comp_apply.{u + 1} (biproduct.π G_E e) _ x)
    have hcnat : (smallEtalePullbackAb ie).map
          ((smallEtalePushforwardAb ie).map (etaleConstSheafSMul sk Λ r)) ≫
        smallEtaleCounit ie (etaleConstSheaf sk Λ) =
        smallEtaleCounit ie (etaleConstSheaf sk Λ) ≫ etaleConstSheafSMul sk Λ r :=
      (smallEtaleAdjunctionAb ie).counit.naturality (etaleConstSheafSMul sk Λ r)
    have hnat : sheafHIntegralPushforwardEquiv ie (etaleConstSheaf sk Λ) 0
          (Sheaf.H.map.{u + 1} ((smallEtalePushforwardAb ie).map (etaleConstSheafSMul sk Λ r)) 0 x_e) =
        r • sheafHIntegralPushforwardEquiv ie (etaleConstSheaf sk Λ) 0 x_e :=
      (sheafHIntegralPushforwardEquiv_apply ie (etaleConstSheaf sk Λ) 0 _).trans
        ((etaleCohomologyPullback_mk₀_comp ie ((smallEtalePushforwardAb ie).map (etaleConstSheafSMul sk Λ r))
            (smallEtaleCounit ie (etaleConstSheaf sk Λ)) 0 x_e).trans
          ((congrArg (fun φ => etaleCohomologyPullback ie φ 0 x_e) hcnat).trans
            ((etaleCohomologyPullback_comp_mk₀ ie (smallEtaleCounit ie (etaleConstSheaf sk Λ))
              (etaleConstSheafSMul sk Λ r) 0 x_e).symm.trans
              (congrArg (r • ·) (sheafHIntegralPushforwardEquiv_apply ie (etaleConstSheaf sk Λ) 0 x_e).symm))))
    have happ : etaleH0ConnectedEquiv sk Λ
          (sheafHIntegralPushforwardEquiv ie (etaleConstSheaf sk Λ) 0 x_e) = g e :=
      (normX3H0Equiv_apply M Λ x e).symm.trans (congrFun ((normX3H0Equiv M Λ).apply_symm_apply g) e)
    exact (((congrArg (r • ·) happ).symm.trans ((etaleH0ConnectedEquiv sk Λ).map_smul r _).symm).trans
      (congrArg (etaleH0ConnectedEquiv sk Λ)
        (hnat.symm.trans (congrArg (sheafHIntegralPushforwardEquiv ie (etaleConstSheaf sk Λ) 0) hmap.symm)))).trans
      (normX3H0Equiv_apply M Λ (Sheaf.H.map.{u + 1} τ₃ 0 x) e).symm
  have hsmul' : (normX3H0Equiv M Λ).symm (r • g) =
      ((normX3H0Equiv M Λ).symm g).comp
        (Abelian.Ext.mk₀.{u + 1} (normShortComplexSMul M Λ r).τ₃) (add_zero 0) :=
    hsmul.trans (Sheaf.H.map_apply.{u + 1} (normShortComplexSMul M Λ r).τ₃ ((normX3H0Equiv M Λ).symm g))
  exact (congrArg (normX1HqEquiv M Λ 1)
    ((congrArg (·.comp hSE.extClass (zero_add 1)) hsmul').trans
      (ext_comp_extClass_naturality_of_shortExact hSE (normShortComplexSMul M Λ r)
        ((normX3H0Equiv M Λ).symm g)))).trans
    (normX1HqEquiv_smul M Λ 1 r _)

/-- `Λ`-linear connecting map `(M.graph.E → Λ) →ₗ[Λ] etaleH1 M.specialFibre Λ`. -/
def edgesToSpecialFibreH1 (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    (M.graph.E → Λ) →ₗ[Λ] etaleH1 M.specialFibre Λ where
  toFun g := normX1HqEquiv M Λ 1 (((normX3H0Equiv M Λ).symm g).comp
    (normShortComplex_shortExact M Λ).extClass (zero_add 1))
  map_add' _ _ := by simp only [map_add, Ext.add_comp]; rfl
  map_smul' r g := edgesToSpecialFibreH1_map_smul M Λ r g

lemma edgesToSpecialFibreH1_apply (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (g : M.graph.E → Λ) :
    edgesToSpecialFibreH1 M Λ g = normX1HqEquiv M Λ 1 (((normX3H0Equiv M Λ).symm g).comp
      (normShortComplex_shortExact M Λ).extClass (zero_add 1)) :=
  rfl

lemma normShortComplex_H0_g_comp (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (x : Sheaf.H.{u + 1} (normShortComplex M Λ).X₂ 0) :
    normX3H0Equiv M Λ (x.comp (Abelian.Ext.mk₀.{u + 1} (normShortComplex M Λ).g) (add_zero 0)) =
      graphCoboundaryM M Λ (normX2H0Equiv M Λ x) :=
  (congrArg (normX3H0Equiv M Λ) (Sheaf.H.map_apply.{u + 1} (normShortComplex M Λ).g x).symm).trans
    (normShortComplex_H0_g_eq_coboundary M Λ x)

theorem graphCoboundary_le_ker_edgesToSpecialFibreH1 (M : SemistableModel p L H) (Λ : Type)
    [CommRing Λ] :
    LinearMap.range (graphCoboundaryM M Λ) ≤ LinearMap.ker (edgesToSpecialFibreH1 M Λ) := by
  rintro _ ⟨f, rfl⟩
  exact ext_comp_extClass_eq_zero_of_shortExact (normShortComplex_shortExact M Λ)
    (normX1HqEquiv M Λ 1) (normX2H0Equiv M Λ) (normX3H0Equiv M Λ)
    (graphCoboundaryM M Λ).toAddMonoidHom (edgesToSpecialFibreH1 M Λ).toAddMonoidHom
    (normShortComplex_H0_g_comp M Λ) (edgesToSpecialFibreH1_apply M Λ) f

/-- Canonical `Λ`-linear map `graphH1 M Λ →ₗ[Λ] etaleH1 M.specialFibre Λ` from the normalization
short exact sequence. -/
def graphH1ToSpecialFibre (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    graphH1 M Λ →ₗ[Λ] etaleH1 M.specialFibre Λ :=
  (LinearMap.range (graphCoboundaryM M Λ)).liftQ (edgesToSpecialFibreH1 M Λ)
    (graphCoboundary_le_ker_edgesToSpecialFibreH1 M Λ)

lemma graphH1ToSpecialFibre_mk (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] (g : M.graph.E → Λ) :
    graphH1ToSpecialFibre M Λ (Submodule.Quotient.mk g) =
      normX1HqEquiv M Λ 1 (((normX3H0Equiv M Λ).symm g).comp
        (normShortComplex_shortExact M Λ).extClass (zero_add 1)) :=
  (Submodule.liftQ_apply (LinearMap.range (graphCoboundaryM M Λ)) (edgesToSpecialFibreH1 M Λ) g).trans
    (edgesToSpecialFibreH1_apply M Λ g)

/-- Canonical `Λ`-linear pullback map `etaleH1 M.specialFibre Λ →ₗ[Λ] ∀ v, etaleH1 (C v) Λ`. -/
def specialFibreH1ToComponents (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    etaleH1 M.specialFibre Λ →ₗ[Λ] (∀ v : M.graph.V, etaleH1 (M.graph.C v).toScheme Λ) :=
  LinearMap.pi fun v : M.graph.V => etaleHqPullback (M.norm.ν_v v) Λ 1

lemma normShortComplex_H_f_eq (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (q : ℕ) (x : Sheaf.H.{u + 1} (etaleConstSheaf M.specialFibre Λ) q) (v : M.graph.V) :
    etaleHqPullback (M.norm.ν_v v) Λ q x =
      normX2HqEquiv M Λ q
        (Sheaf.H.map.{u + 1} (normShortComplex M Λ).f q ((normX1HqEquiv M Λ q).symm x)) v := by
  let A : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let G_V : M.graph.V → Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1} := fun w =>
    (smallEtalePushforwardAb (M.norm.ν_v w)).obj (etaleConstObj (M.graph.C w).toScheme A)
  have hfπ : (normShortComplex M Λ).f ≫ biproduct.π G_V v =
      (constSheafPushforwardUnit (M.norm.ν_v v) A : (normShortComplex M Λ).X₁ ⟶ G_V v) :=
    biproduct.lift_π (fun w => constSheafPushforwardUnit (M.norm.ν_v w) A) v
  have hmap : Sheaf.H.map.{u + 1} (biproduct.π G_V v) q
        (Sheaf.H.map.{u + 1} (normShortComplex M Λ).f q ((normX1HqEquiv M Λ q).symm x)) =
      Sheaf.H.map.{u + 1} (constSheafPushforwardUnit (M.norm.ν_v v) A) q x :=
    ((Sheaf.H.map_comp_apply.{u + 1} (normShortComplex M Λ).f (biproduct.π G_V v)
      ((normX1HqEquiv M Λ q).symm x)).symm.trans
      (congrArg (fun m => Sheaf.H.map.{u + 1} m q ((normX1HqEquiv M Λ q).symm x)) hfπ)).trans
      (sheafH_map_normX1HqEquiv_symm M Λ (constSheafPushforwardUnit (M.norm.ν_v v) A) q x)
  exact ((etaleHqPullback_eq_pushforward_unit (M.norm.ν_v v) Λ q x).symm.trans
    (congrArg (sheafHIntegralPushforwardEquiv (M.norm.ν_v v) (etaleConstSheaf (M.graph.C v).toScheme Λ) q) hmap.symm)).trans
    (normX2HqEquiv_apply M Λ q
      (Sheaf.H.map.{u + 1} (normShortComplex M Λ).f q ((normX1HqEquiv M Λ q).symm x)) v).symm

lemma specialFibreH1ToComponents_eq (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (x : etaleH1 M.specialFibre Λ) :
    specialFibreH1ToComponents M Λ x =
      normX2HqEquiv M Λ 1
        (Sheaf.H.map.{u + 1} (normShortComplex M Λ).f 1 ((normX1HqEquiv M Λ 1).symm x)) :=
  funext fun v => normShortComplex_H_f_eq M Λ 1 x v

lemma normShortComplex_H_f_comp (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (q : ℕ) (x : Sheaf.H.{u + 1} (etaleConstSheaf M.specialFibre Λ) q) :
    (fun v : M.graph.V => etaleHqPullback (M.norm.ν_v v) Λ q x) =
      normX2HqEquiv M Λ q
        (((normX1HqEquiv M Λ q).symm x).comp
          (Abelian.Ext.mk₀.{u + 1} (normShortComplex M Λ).f) (add_zero q)) :=
  (funext fun v => normShortComplex_H_f_eq M Λ q x v).trans
    (congrArg (normX2HqEquiv M Λ q)
      (Sheaf.H.map_apply.{u + 1} (normShortComplex M Λ).f ((normX1HqEquiv M Λ q).symm x)))

/-- `graphH1ToSpecialFibre M Λ` is injective. -/
theorem graphH1ToSpecialFibre_injective (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    Function.Injective (graphH1ToSpecialFibre M Λ) := by
  rw [← LinearMap.ker_eq_bot, graphH1ToSpecialFibre]
  apply Submodule.ker_liftQ_eq_bot
  intro g hg
  rw [LinearMap.mem_ker] at hg
  exact ext_ker_le_range_of_shortExact (normShortComplex_shortExact M Λ)
    (normX1HqEquiv M Λ 1) (normX2H0Equiv M Λ) (normX3H0Equiv M Λ)
    (graphCoboundaryM M Λ).toAddMonoidHom (edgesToSpecialFibreH1 M Λ).toAddMonoidHom
    (normShortComplex_H0_g_comp M Λ) (edgesToSpecialFibreH1_apply M Λ) g hg

/-- Exactness at `etaleH1 M.specialFibre Λ`:
`range (graphH1ToSpecialFibre) = ker (specialFibreH1ToComponents)`. -/
theorem range_graphH1ToSpecialFibre_eq_ker (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    LinearMap.range (graphH1ToSpecialFibre M Λ) =
      LinearMap.ker (specialFibreH1ToComponents M Λ) := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  have hrange : (∃ q : graphH1 M Λ, graphH1ToSpecialFibre M Λ q = x) ↔
      ∃ g : M.graph.E → Λ, edgesToSpecialFibreH1 M Λ g = x := by
    constructor
    · rintro ⟨q, rfl⟩
      exact Submodule.Quotient.induction_on _ q fun g =>
        ⟨g, (Submodule.liftQ_apply (LinearMap.range (graphCoboundaryM M Λ))
          (edgesToSpecialFibreH1 M Λ) g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨Submodule.Quotient.mk g,
        Submodule.liftQ_apply (LinearMap.range (graphCoboundaryM M Λ))
          (edgesToSpecialFibreH1 M Λ) g⟩
  rw [hrange]
  exact ext_range_eq_ker_of_shortExact (normShortComplex_shortExact M Λ)
    (normX1HqEquiv M Λ 1) (normX2HqEquiv M Λ 1) (normX3H0Equiv M Λ)
    (edgesToSpecialFibreH1 M Λ).toAddMonoidHom (specialFibreH1ToComponents M Λ).toAddMonoidHom
    (edgesToSpecialFibreH1_apply M Λ) (normShortComplex_H_f_comp M Λ 1) x

/-- `specialFibreH1ToComponents M Λ` is surjective. -/
theorem specialFibreH1ToComponents_surjective (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    Function.Surjective (specialFibreH1ToComponents M Λ) :=
  ext_surjective_of_shortExact (normShortComplex_shortExact M Λ)
    (subsingleton_sheafH_normX3 M Λ 1 le_rfl)
    (normX1HqEquiv M Λ 1) (normX2HqEquiv M Λ 1)
    (specialFibreH1ToComponents M Λ).toAddMonoidHom (normShortComplex_H_f_comp M Λ 1)

/-- Canonical `Λ`-linear pullback map on `H²`. -/
def specialFibreH2ToComponents (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    Sheaf.H.{u + 1} (etaleConstSheaf M.specialFibre Λ) 2 →ₗ[Λ]
      (∀ v : M.graph.V, Sheaf.H.{u + 1} (etaleConstSheaf (M.graph.C v).toScheme Λ) 2) :=
  LinearMap.pi fun v : M.graph.V => etaleHqPullback (M.norm.ν_v v) Λ 2

theorem specialFibreH2ToComponents_bijective (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    Function.Bijective (specialFibreH2ToComponents M Λ) :=
  ext_bijective_of_shortExact (normShortComplex_shortExact M Λ) (rfl : 1 + 1 = 2)
    (subsingleton_sheafH_normX3 M Λ 1 le_rfl) (subsingleton_sheafH_normX3 M Λ 2 (by omega))
    (normX1HqEquiv M Λ 2) (normX2HqEquiv M Λ 2)
    (specialFibreH2ToComponents M Λ).toAddMonoidHom (normShortComplex_H_f_comp M Λ 2)

/-- **Pullback isomorphism on `H²`**: `H²(M.specialFibre, Λ) ≃ₗ[Λ] ∀ v, H²(C_v, Λ)`. -/
def specialFibreH2EquivComponents (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    Sheaf.H.{u + 1} (etaleConstSheaf M.specialFibre Λ) 2 ≃ₗ[Λ]
      (∀ v : M.graph.V, Sheaf.H.{u + 1} (etaleConstSheaf (M.graph.C v).toScheme Λ) 2) :=
  LinearEquiv.ofBijective (specialFibreH2ToComponents M Λ) (specialFibreH2ToComponents_bijective M Λ)

end ExactSequenceAndH2

end SimplyBranched.Conductors.DDMM
