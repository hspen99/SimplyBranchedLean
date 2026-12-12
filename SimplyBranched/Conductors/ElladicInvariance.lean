/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.Conductors.WildConductor

/-!
# Étale Cohomology and Swan Conductor Isomorphism Invariance

Transport of pro-étale cohomology `EllAdicCohomology`, `elladicH1`, and `wildConductorExponent`
along scheme isomorphisms `h : X ≅ Y`, built directly on the generalized isomorphism pullbacks
in `SimplyBranched.Conductors.WildConductor.ElladicCohomology`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace SimplyBranched.Conductors

open SimplyBranched.WildConductor

/-- Isomorphism of pullbacks induced by a triple of compatible isomorphisms. -/
def pullbackMapIso' {C : Type*} [Category C] [HasPullbacks C]
    {W X Y Z S T : C} {f₁ : W ⟶ S} {g₁ : X ⟶ S} {f₂ : Y ⟶ T} {g₂ : Z ⟶ T}
    (e₁ : W ≅ Y) (e₂ : X ≅ Z) (e₃ : S ≅ T)
    (h₁ : f₁ ≫ e₃.hom = e₁.hom ≫ f₂) (h₂ : g₁ ≫ e₃.hom = e₂.hom ≫ g₂) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ :=
  asIso (pullback.map f₁ g₁ f₂ g₂ e₁.hom e₂.hom e₃.hom h₁ h₂)

/-- Linear isomorphism `Y.EllAdicCohomology ℓ n ≃ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n` from `h : X ≅ Y`. -/
def ellAdicIsoOfSchemeIso {X Y : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (h : X ≅ Y) :
    Y.EllAdicCohomology ℓ n ≃ₗ[ℤ_[ℓ]] X.EllAdicCohomology ℓ n :=
  LinearEquiv.ofLinearMap (ellAdicMapOfSchemeIso ℓ n h) (ellAdicMapOfSchemeIso ℓ n h.symm)
    (by
      ext x
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.comp_apply,
        ← ellAdicMapOfSchemeIso_comp, show h ≪≫ h.symm = Iso.refl _ from Iso.ext h.hom_inv_id]
      exact ellAdicAutOfSchemeIso_id X ℓ n x)
    (by
      ext x
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.comp_apply,
        ← ellAdicMapOfSchemeIso_comp, show h.symm ≪≫ h = Iso.refl _ from Iso.ext h.inv_hom_id]
      exact ellAdicAutOfSchemeIso_id Y ℓ n x)

/-- Galois-equivariant `ℚ_[ℓ]`-linear isomorphism `elladicH1 C₂ ℓ ≃ₗ[ℚ_[ℓ]] elladicH1 C₁ ℓ`. -/
def elladicH1IsoOfSchemeIso {K : Type u} [Field K] {C₁ C₂ : SmoothCurve K}
    (eC : C₁.toScheme ≅ C₂.toScheme) (heC : eC.hom ≫ C₂.str = C₁.str) (ℓ : ℕ) [Fact ℓ.Prime] :
    { e : elladicH1 C₂ ℓ ≃ₗ[ℚ_[ℓ]] elladicH1 C₁ ℓ //
      ∀ (σ : Field.absoluteGaloisGroup K) (v : elladicH1 C₂ ℓ),
        elladicH1Rep C₁ ℓ σ (e v) = e (elladicH1Rep C₂ ℓ σ v) } := by
  let e_geom : geomBaseChange C₁ ≅ geomBaseChange C₂ :=
    pullbackMapIso' eC (Iso.refl _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact heC.symm) (by simp)
  let e : elladicH1 C₂ ℓ ≃ₗ[ℚ_[ℓ]] elladicH1 C₁ ℓ :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ_[ℓ] ℚ_[ℓ])
      (ellAdicIsoOfSchemeIso ℓ 1 e_geom)
  refine ⟨e, fun σ v => ?_⟩
  have hgal : baseGalIso C₁ σ ≪≫ e_geom = e_geom ≪≫ baseGalIso C₂ σ := by
    apply Iso.ext; rw [Iso.trans_hom, Iso.trans_hom]
    dsimp only [geomBaseChange, e_geom, pullbackMapIso', baseGalIso]
    apply Limits.pullback.hom_ext <;> simp
  have hmap := congrArg (ellAdicMapOfSchemeIso ℓ 1) hgal
  rw [ellAdicMapOfSchemeIso_comp, ellAdicMapOfSchemeIso_comp] at hmap
  have h_tmul : ∀ (q : ℚ_[ℓ]) (w : (geomBaseChange C₂).EllAdicCohomology ℓ 1),
      e (q ⊗ₜ[ℤ_[ℓ]] w) = q ⊗ₜ[ℤ_[ℓ]] (ellAdicMapOfSchemeIso ℓ 1 e_geom w) := fun q w => by
    erw [TensorProduct.AlgebraTensorModule.congr_tmul]; rfl
  have hrep : ∀ {C : SmoothCurve K} (q : ℚ_[ℓ]) (w : (geomBaseChange C).EllAdicCohomology ℓ 1),
      elladicH1Rep C ℓ σ (q ⊗ₜ[ℤ_[ℓ]] w) =
        q ⊗ₜ[ℤ_[ℓ]] (ellAdicAutOfSchemeIso (geomBaseChange C) ℓ 1 (baseGalIso C σ) w) :=
    fun {C} q w => by erw [TensorProduct.AlgebraTensorModule.map_tmul]; rfl
  induction v using TensorProduct.inductionOn with
  | tmul q w =>
    rw [h_tmul, hrep, hrep, h_tmul]
    exact congrArg (fun z => (q ⊗ₜ[ℤ_[ℓ]] z : elladicH1 C₁ ℓ)) (LinearMap.congr_fun hmap w)
  | add _ _ hx hy =>
    erw [e.map_add, (elladicH1Rep C₁ ℓ σ).map_add, (elladicH1Rep C₂ ℓ σ).map_add, e.map_add, hx, hy]

/-- Invariance of `WildConductor.swanConductor` under equivariant linear equivalences. -/
lemma swanConductor_eq_of_equiv (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ℓ : ℕ} [Fact ℓ.Prime] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ_[ℓ] V₁]
    [AddCommGroup V₂] [Module ℚ_[ℓ] V₂]
    (ρ₁ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) V₁)
    (ρ₂ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroup K) V₂)
    (e : V₁ ≃ₗ[ℚ_[ℓ]] V₂) (he : ∀ σ v, ρ₂ σ (e v) = e (ρ₁ σ v)) :
    swanConductor p K ρ₁ = swanConductor p K ρ₂ := by
  refine swanConductor_congr_codim p K ρ₁ ρ₂ fun u _ => ?_
  let H := absUpperRamificationGroup p K u
  let f : (V₁ ⧸ fixedBySubgroup ρ₁ H) →ₗ[ℚ_[ℓ]] (V₂ ⧸ fixedBySubgroup ρ₂ H) :=
    (fixedBySubgroup ρ₁ H).liftQ ((fixedBySubgroup ρ₂ H).mkQ.comp e.toLinearMap) fun v hv => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      intro g hg; change (ρ₂ g) (e v) = e v; rw [he g v, hv g hg]
  exact (LinearEquiv.ofBijective f ⟨fun x y hxy => by
    obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.eq]
    have hmem : e (x' - y') ∈ fixedBySubgroup ρ₂ H :=
      (Submodule.Quotient.mk_eq_zero _).mp (by simpa [f, map_sub] using sub_eq_zero.mpr hxy)
    intro g hg; exact e.injective (by rw [← he g, hmem g hg]),
    fun y => by
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨Submodule.Quotient.mk (e.symm y'), by simp [f]⟩⟩).finrank_eq

/-- Isomorphic smooth proper curves over `K` have equal wild conductor exponents. -/
lemma wildConductorExponent_eq_of_iso (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {C₁ C₂ : SmoothCurve K} (eC : C₁.toScheme ≅ C₂.toScheme) (heC : eC.hom ≫ C₂.str = C₁.str)
    (ℓ : ℕ) [Fact ℓ.Prime] : wildConductorExponent p C₁ ℓ = wildConductorExponent p C₂ ℓ := by
  obtain ⟨e, he⟩ := elladicH1IsoOfSchemeIso eC heC ℓ
  exact (swanConductor_eq_of_equiv p (elladicH1Rep C₂ ℓ) (elladicH1Rep C₁ ℓ) e he).symm

end SimplyBranched.Conductors
