/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormGlue

/-!
# Abstract Zero-Heartbeat Helpers for `SpecialFibreNormFibersHelpers`

Contains purely polymorphic helpers (with zero concrete `CoverAmbientField` / `coverRing` terms
in scope) used by `SpecialFibreNormFibersHelpers`, `SpecialFibreNormFibers`, and
`SpecialFibreNormProps`:
1. `preimage_opensRange_eq_of_isFinite_specMap`, `TensorAlgHomFinite`,
   `preimage_opensRange_eq_of_tensorAlgHomFinite`, and `subringGlue_preimage_eq_bot_of_inv`.
2. `spec_map_pi_eval_comp_algHomPi`, `locAwayCastEquiv`, `quadExtLocCastEquiv`,
   `eq_rec_heq_right`, `quadExt_oneSheet_congr`, `algHom_snd_val_comp_equiv_apply'`,
   `quadExtLocCastEquiv_apply_of_subalg_heq`, `locAwayCastEquiv_oneSheet_apply_of_subalg_heq`,
   `subalg_quadExt_finite_of_heq`, `tensorAlgHomFinite_*`.
3. `algHomCastDomain{,_apply,_specMap}`, `sigmaPullbackOpenSpecIso{,_snd,_factor_fst}`,
   and `quadExtOne_cancel`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormFibersAbstract

/-- Abstract preimage equality: if `C` is integral, `pC : C ⟶ S` is proper, `ν : C ⟶ X` lies over `S`,
`σ : Spec A ⟶ X` and `ι : Spec R ⟶ C` are open immersions fitting into `ι ≫ ν = Spec.map φ ≫ σ`
with `φ : A →+* R` finite and `Spec R` nonempty, then `ν ⁻¹ᵁ σ.opensRange = ι.opensRange`. -/
lemma preimage_opensRange_eq_of_isFinite_specMap {C X S : Scheme.{u}} [IsIntegral C]
    {R A : Type u} [CommRing R] [CommRing A]
    (ν : C ⟶ X) (pX : X ⟶ S) (pC : C ⟶ S) [IsProper pC] (hν_over : ν ≫ pX = pC)
    (σ : Spec (.of A) ⟶ X) [IsOpenImmersion σ]
    (ι : Spec (.of R) ⟶ C) [IsOpenImmersion ι]
    (φ : A →+* R) (hφ_fin : φ.Finite)
    (hcomm : ι ≫ ν = Spec.map (CommRingCat.ofHom φ) ≫ σ)
    (hne : Nonempty (PrimeSpectrum R)) :
    ν ⁻¹ᵁ σ.opensRange = ι.opensRange := by
  let W := ν ⁻¹ᵁ σ.opensRange
  have hle : ι.opensRange ≤ W := by
    rintro _ ⟨P, rfl⟩
    change ν.base (ι.base P) ∈ σ.opensRange
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
    exact ⟨(Spec.map (CommRingCat.ofHom φ)).base P, rfl⟩
  let j : Spec (.of R) ⟶ W :=
    IsOpenImmersion.lift W.ι ι (by rw [Scheme.Opens.range_ι]; exact hle)
  have hj_comp : j ≫ W.ι = ι := IsOpenImmersion.lift_fac _ _ _
  have _ : IsOpenImmersion j := by
    have _ : IsOpenImmersion (j ≫ W.ι) := by rw [hj_comp]; infer_instance
    exact IsOpenImmersion.of_comp j W.ι
  let fW : W.toScheme ⟶ Spec (.of A) :=
    IsOpenImmersion.lift σ (W.ι ≫ ν) (by rintro _ ⟨⟨w, hw⟩, rfl⟩; exact hw)
  have hfW_comp : fW ≫ σ = W.ι ≫ ν := IsOpenImmersion.lift_fac _ _ _
  have hjfW : j ≫ fW = Spec.map (CommRingCat.ofHom φ) := by
    rw [← cancel_mono σ, Category.assoc, hfW_comp, ← Category.assoc, hj_comp, hcomm]
  have _ : IsFinite (j ≫ fW) := by
    rw [hjfW, IsFinite.SpecMap_iff]; exact hφ_fin
  have _ : IsSeparated (fW ≫ σ ≫ pX) := by
    rw [← Category.assoc, hfW_comp, Category.assoc, hν_over]; infer_instance
  have _ : IsSeparated fW := IsSeparated.of_comp fW (σ ≫ pX)
  have _ : IsFinite j := IsFinite.of_comp j fW
  have _ : IsClosedImmersion j := (IsClosedImmersion.iff_isFinite_and_mono j).mpr ⟨inferInstance, inferInstance⟩
  have hclopen : IsClopen (Set.range j) := ⟨j.isClosedEmbedding.isClosed_range, j.isOpenEmbedding.isOpen_range⟩
  obtain ⟨P₀⟩ := hne
  have hne_j : (Set.range j).Nonempty := ⟨j P₀, ⟨P₀, rfl⟩⟩
  have _ : PreconnectedSpace W :=
    isPreconnected_iff_preconnectedSpace.mp
      (IsPreirreducible.open_subset PreirreducibleSpace.isPreirreducible_univ W.isOpen (Set.subset_univ _)).isPreconnected
  have huniv : Set.range j = Set.univ := (isClopen_iff.mp hclopen).resolve_left hne_j.ne_empty
  apply le_antisymm _ hle
  intro y hy
  have hmem : (⟨y, hy⟩ : W) ∈ Set.range j := by rw [huniv]; trivial
  obtain ⟨P, hP⟩ := hmem
  refine ⟨P, ?_⟩
  have h1 := congrArg W.ι hP
  rw [← Scheme.Hom.comp_apply, hj_comp] at h1; exact h1

/-- Abstract `Spec.map` composition with `Pi.evalRingHom` and `AlgHom.pi`, avoiding unfolding
concrete coordinate rings inside `rfl`. -/
lemma spec_map_pi_eval_comp_algHomPi {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    {ι : Type u} {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
    (f : ∀ i, A →ₐ[k] B i) (s : ι) :
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom B s)) ≫
        Spec.map (CommRingCat.ofHom (AlgHom.pi f).toRingHom) =
      Spec.map (CommRingCat.ofHom (f s).toRingHom) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

/-- Definitional cast `Localization.Away d₁ ≃ₐ[k] Localization.Away d₂` along `d₁ = d₂`. -/
def locAwayCastEquiv {k : Type u} [CommRing k] {d₁ d₂ : k[X]} (hd : d₁ = d₂) :
    let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    Localization.Away d₁ ≃ₐ[k] Localization.Away d₂ := by
  subst hd; intro _ _
  exact { RingEquiv.refl (Localization.Away d₁) with commutes' := fun _ => rfl }

/-- Definitional cast `QuadExt (Away d₁) g₁ ≃ₐ[k] QuadExt (Away d₂) g₂` along `d₁ = d₂, g₁ = g₂`. -/
def quadExtLocCastEquiv {k : Type u} [CommRing k] {d₁ d₂ g₁ g₂ : k[X]} (hd : d₁ = d₂) (hg : g₁ = g₂) :
    let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁)) :=
      ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂)) :=
      ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
    QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁) ≃ₐ[k]
      QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂) := by
  subst hd; subst hg; intro _ _ _ _
  exact { RingEquiv.refl _ with commutes' := fun _ => rfl }

lemma eq_rec_heq_right {ι : Type*} {F : ι → Type*} {i₁ i₂ : ι} (h : i₁ = i₂) (x : F i₂) :
    HEq (h.symm ▸ x : F i₁) x := by
  subst h; exact HEq.rfl

lemma quadExt_oneSheet_congr {A : Type u} [AddGroup A] {h : A} {z₁ z₂ : QuadExt A h}
    (hz : z₁ = z₂) (b : Bool) :
    (if b then z₁.fst - z₁.snd else z₁.fst + z₁.snd) =
      if b then z₂.fst - z₂.snd else z₂.fst + z₂.snd := by
  subst hz; rfl

lemma algHom_snd_val_comp_equiv_apply' {k A B₁ B₂ C : Type u}
    [Field k] [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing C]
    {instA : Algebra k A} {instB₁ : Algebra k B₁} {instB₂ : Algebra k B₂} [Algebra k C] :
    let _ := instA; let _ := instB₁; let _ := instB₂
    ∀ (π₁ : B₁ →ₐ[k] C) (π₂ : B₂ →ₐ[k] C)
      (e : A ≃ₐ[k] AlgFiberProd π₁ π₂) (a : A),
    (((AlgHom.snd k B₁ B₂).comp (Subalgebra.val (AlgFiberProd π₁ π₂))).comp e.toAlgHom) a =
      (e a).1.2 := by
  intro _ _ _ _ _ _ _; rfl

lemma quadExtLocCastEquiv_apply_of_subalg_heq {k O E : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂)
    {d₁ d₂ q₁ q₂ : k[X]} (hd : d₁ = d₂) (hq : q₁ = q₂)
    {f : let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)) :=
           ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
         (S₁ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)}
    {g : let _ : Algebra k (S₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)) :=
           ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
         (S₂ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)}
    (hfg : HEq f g)
    {x₁ : S₁ ⊗[O] k} {x₂ : S₂ ⊗[O] k} (hx : HEq x₁ x₂) :
    quadExtLocCastEquiv hd hq (f x₁) = g x₂ := by
  subst hS; subst hd; subst hq; cases hfg; cases hx; rfl

lemma locAwayCastEquiv_oneSheet_apply_of_subalg_heq {k O E : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂)
    {d₁ d₂ q₁ q₂ : k[X]} (hd : d₁ = d₂) (hq_eq : q₁ = q₂)
    (hq : algebraMap k[X] (Localization.Away d₁) q₁ = 1)
    {f : let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)) :=
           ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
         (S₁ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)}
    {g : let _ : Algebra k (S₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)) :=
           ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
         (S₂ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)}
    (hfg : HEq f g) (b : Bool)
    {x₁ : S₁ ⊗[O] k} {x₂ : S₂ ⊗[O] k} (hx : HEq x₁ x₂) :
    let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)) :=
      ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₁) (1 : Localization.Away d₁)) :=
      ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
    locAwayCastEquiv hd ((quadExtOneSheetProj (k := k) b)
      (quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := Localization.Away d₁)) hq
        (f x₁))) =
    if b then (g x₂).fst - (g x₂).snd else (g x₂).fst + (g x₂).snd := by
  subst hS; subst hd; subst hq_eq; cases hfg; cases hx; intro _ _ _; cases b <;> rfl

/-- Polymorphic `RingHom.Finite` for an `AlgHom` out of `A ⊗[O] k`, so Lean checks
`TensorProduct.instCommRing.toSemiring =?= TensorProduct.instSemiring` ONCE on abstract `(O, k, A)`
with zero concrete `coverRing*` unfolding. -/
def TensorAlgHomFinite {O k E B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing E] [Algebra O E] {S : Subalgebra O E} [CommRing B] [Algebra k B]
    (φ : let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (S ⊗[O] k) →ₐ[k] B) : Prop :=
  let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  RingHom.Finite (A := S ⊗[O] k) φ.toRingHom

lemma TensorAlgHomFinite.comp {O k E B C : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing E] [Algebra O E] {S : Subalgebra O E} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (g : B →ₐ[k] C)
    (f : let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (S ⊗[O] k) →ₐ[k] B)
    (hg : g.toRingHom.Finite) (hf : TensorAlgHomFinite f) :
    let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    TensorAlgHomFinite (g.comp f) := by
  intro _
  dsimp only [TensorAlgHomFinite] at hf ⊢
  exact hg.comp hf

lemma preimage_opensRange_eq_of_tensorAlgHomFinite {C X S₀ : Scheme.{u}} [IsIntegral C]
    {O k E R : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing E] [Algebra O E] {S : Subalgebra O E} [CommRing R] [Algebra k R]
    (ν : C ⟶ X) (pX : X ⟶ S₀) (pC : C ⟶ S₀) [IsProper pC] (hν_over : ν ≫ pX = pC)
    (σ : Spec (.of (S ⊗[O] k)) ⟶ X) [IsOpenImmersion σ]
    (ι : Spec (.of R) ⟶ C) [IsOpenImmersion ι]
    (φ : let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (S ⊗[O] k) →ₐ[k] R)
    (hφ_fin : TensorAlgHomFinite φ)
    (hcomm : let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
             ι ≫ ν = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ σ)
    (hne : Nonempty (PrimeSpectrum R)) :
    ν ⁻¹ᵁ σ.opensRange = ι.opensRange :=
  let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  preimage_opensRange_eq_of_isFinite_specMap ν pX pC hν_over σ ι φ.toRingHom hφ_fin hcomm hne

lemma subalg_quadExt_finite_of_heq {k O E : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂)
    {d₁ d₂ q₁ q₂ : k[X]} (hd : d₁ = d₂) (hq : q₁ = q₂)
    {f : let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)) :=
           ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
         (S₁ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)}
    {g : let _ : Algebra k (S₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)) :=
           ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
         (S₂ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)}
    (hfg : HEq f g)
    (hg : let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)) :=
            ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
          TensorAlgHomFinite g) :
    let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)) :=
      ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
    TensorAlgHomFinite f := by
  subst hS; subst hd; subst hq; cases hfg; exact hg

lemma subalg_quadExt_finite_of_heq_surj {k O E : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂)
    {d₁ d₂ q₁ q₂ : k[X]} (hd : d₁ = d₂) (hq : q₁ = q₂)
    {f : let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)) :=
           ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
         (S₁ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)}
    {g : let _ : Algebra k (S₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
         let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)) :=
           ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
         (S₂ ⊗[O] k) →ₐ[k] QuadExt (Localization.Away d₂) (algebraMap k[X] _ q₂)}
    (hfg : HEq f g) (hsurj : Function.Surjective g) :
    let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ q₁)) :=
      ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
    TensorAlgHomFinite f := by
  subst hS; subst hd; subst hq; cases hfg
  intro _ _
  let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  dsimp only [TensorAlgHomFinite]
  exact RingHom.Finite.of_surjective (A := S₁ ⊗[O] k) f.toRingHom hsurj

lemma tensorAlgHomFinite_of_dite {O k E B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing E] [Algebra O E] {S : Subalgebra O E} [CommRing B] [Algebra k B]
    {P : Prop} [Decidable P]
    (f₁ : P → let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (S ⊗[O] k) →ₐ[k] B)
    (f₂ : ¬ P → let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (S ⊗[O] k) →ₐ[k] B)
    (h₁ : ∀ h : P, TensorAlgHomFinite (f₁ h))
    (h₂ : ∀ h : ¬ P, TensorAlgHomFinite (f₂ h)) :
    TensorAlgHomFinite (dite P f₁ f₂) := by
  by_cases h : P
  · rw [dite_eq_left h]; exact h₁ h
  · rw [dite_eq_right h]; exact h₂ h

lemma tensorAlgHomFinite_dite_left {O k E B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing E] [Algebra O E] {S : Subalgebra O E} [CommRing B] [Algebra k B]
    {P : Prop} [Decidable P]
    {f₁ : P → let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (S ⊗[O] k) →ₐ[k] B}
    {f₂ : ¬ P → let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (S ⊗[O] k) →ₐ[k] B}
    (h : P) (hf : TensorAlgHomFinite (f₁ h)) :
    TensorAlgHomFinite (dite P f₁ f₂) := by
  rw [dite_eq_left h]; exact hf

lemma tensorAlgHomFinite_dite_right {O k E B : Type u} [CommRing O] [CommRing k] [Algebra O k]
    [CommRing E] [Algebra O E] {S : Subalgebra O E} [CommRing B] [Algebra k B]
    {P : Prop} [Decidable P]
    {f₁ : P → let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (S ⊗[O] k) →ₐ[k] B}
    {f₂ : ¬ P → let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra; (S ⊗[O] k) →ₐ[k] B}
    (h : ¬ P) (hf : TensorAlgHomFinite (f₂ h)) :
    TensorAlgHomFinite (dite P f₁ f₂) := by
  rw [dite_eq_right h]; exact hf

lemma tensorAlgHomFinite_equiv {O k E B : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E] {S : Subalgebra O E} [CommRing B]
    {instB : Algebra k B} :
    let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ := instB
    ∀ (e : (S ⊗[O] k) ≃ₐ[k] B), TensorAlgHomFinite e.toAlgHom := by
  intro _ _ e
  dsimp only [TensorAlgHomFinite]
  exact RingHom.Finite.of_surjective (A := S ⊗[O] k) e.toAlgHom.toRingHom e.surjective

lemma tensorAlgHomFinite_snd_val_equiv {O k E B₁ B₂ : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E] {S₀ : Subalgebra O E}
    [CommRing B₁] [CommRing B₂]
    {instB₁ : Algebra k B₁} {instB₂ : Algebra k B₂} :
    let _ : Algebra k (S₀ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ := instB₁; let _ := instB₂
    ∀ (S : Subalgebra k (B₁ × B₂)),
      RingHom.Finite (Subalgebra.val S).toRingHom →
      ∀ (e : (S₀ ⊗[O] k) ≃ₐ[k] S),
      TensorAlgHomFinite
        (((AlgHom.snd k B₁ B₂).comp (Subalgebra.val S)).comp e.toAlgHom) := by
  intro _ _ _ S hfp e
  dsimp only [TensorAlgHomFinite]
  exact ((RingHom.Finite.of_surjective (AlgHom.snd k B₁ B₂).toRingHom Prod.snd_surjective).comp hfp).comp
    (RingHom.Finite.of_surjective (A := S₀ ⊗[O] k) e.toAlgHom.toRingHom e.surjective)

lemma tensorAlgHomFinite_equiv_fst_val_equiv {O k E B₁ B₂ D : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E] {S₀ : Subalgebra O E}
    [CommRing B₁] [CommRing B₂] [CommRing D]
    {instB₁ : Algebra k B₁} {instB₂ : Algebra k B₂}
    {instD : Algebra k D} :
    let _ : Algebra k (S₀ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ := instB₁; let _ := instB₂; let _ := instD
    ∀ (S : Subalgebra k (B₁ × B₂)),
      RingHom.Finite (Subalgebra.val S).toRingHom →
      ∀ (e₁ : B₁ ≃ₐ[k] D) (e₂ : (S₀ ⊗[O] k) ≃ₐ[k] S),
      TensorAlgHomFinite
        ((e₁.toAlgHom.comp ((AlgHom.fst k B₁ B₂).comp (Subalgebra.val S))).comp
          e₂.toAlgHom) := by
  intro _ _ _ _ S hfp e₁ e₂
  dsimp only [TensorAlgHomFinite]
  exact ((RingHom.Finite.of_surjective e₁.toAlgHom.toRingHom e₁.surjective).comp
    ((RingHom.Finite.of_surjective (AlgHom.fst k B₁ B₂).toRingHom Prod.fst_surjective).comp hfp)).comp
    (RingHom.Finite.of_surjective (A := S₀ ⊗[O] k) e₂.toAlgHom.toRingHom e₂.surjective)

lemma tensorAlgHomFinite_equiv_comp_equiv {O k E B C : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E] {S : Subalgebra O E}
    [CommRing B] [CommRing C]
    {instB : Algebra k B} {instC : Algebra k C} :
    let _ : Algebra k (S ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ := instB; let _ := instC
    ∀ (e₁ : B ≃ₐ[k] C) (e₂ : (S ⊗[O] k) ≃ₐ[k] B),
      TensorAlgHomFinite (e₁.toAlgHom.comp e₂.toAlgHom) := by
  intro _ _ _ e₁ e₂
  dsimp only [TensorAlgHomFinite]
  exact (RingHom.Finite.of_surjective e₁.toAlgHom.toRingHom e₁.surjective).comp
    (RingHom.Finite.of_surjective (A := S ⊗[O] k) e₂.toAlgHom.toRingHom e₂.surjective)

lemma id_decidable_falseTrueCases_prop {P : Prop} {β : Sort _} {d : Decidable P}
    (Q : β → Prop)
    (f_false : ∀ (h' : ¬ P), d = Decidable.isFalse h' → β)
    (f_true : ∀ (h' : P), d = Decidable.isTrue h' → β)
    (h_false : ∀ (h' : ¬ P) (hd : d = Decidable.isFalse h'), Q (f_false h' hd))
    (h_true : ∀ (h' : P) (hd : d = Decidable.isTrue h'), Q (f_true h' hd)) :
    Q (id (@Decidable.falseTrueCases P (fun a => d = a → β) f_false f_true d rfl)) := by
  cases d with
  | isFalse h' => exact h_false h' rfl
  | isTrue h' => exact h_true h' rfl

lemma id_decidable_falseTrueCases_isTrue_prop {P : Prop} {β : Sort _} {d : Decidable P}
    (Q : β → Prop)
    (f_false : ∀ (h' : ¬ P), d = Decidable.isFalse h' → β)
    (f_true : ∀ (h' : P), d = Decidable.isTrue h' → β)
    (h : P)
    (h_true : ∀ (h' : P) (hd : d = Decidable.isTrue h'), Q (f_true h' hd)) :
    Q (id (@Decidable.falseTrueCases P (fun a => d = a → β) f_false f_true d rfl)) := by
  cases d with
  | isFalse h' => exact absurd h h'
  | isTrue h' => exact h_true h' rfl

lemma id_decidable_falseTrueCases_isFalse_prop {P : Prop} {β : Sort _} {d : Decidable P}
    (Q : β → Prop)
    (f_false : ∀ (h' : ¬ P), d = Decidable.isFalse h' → β)
    (f_true : ∀ (h' : P), d = Decidable.isTrue h' → β)
    (h : ¬ P)
    (h_false : ∀ (h' : ¬ P) (hd : d = Decidable.isFalse h'), Q (f_false h' hd)) :
    Q (id (@Decidable.falseTrueCases P (fun a => d = a → β) f_false f_true d rfl)) := by
  cases d with
  | isFalse h' => exact h_false h' rfl
  | isTrue h' => exact absurd h' h

lemma eq_rec_prop {α : Sort*} {a b : α} {motive : α → Sort*}
    (Q : ∀ x, motive x → Prop) (h : a = b) (x : motive a) (hx : Q a x) :
    Q b (@Eq.rec α a (fun y _ => motive y) x b h) := by
  cases h; exact hx

/-- Polymorphic empty-preimage criterion on the base-change fibre of a `SubringGlueData`. -/
lemma subringGlue_preimage_eq_bot_of_inv {O k E R F : Type u}
    [CommRing O] [Field k] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing R] [Algebra k R] [Field F] [Algebra k F]
    (D : SubringGlueData O E) (i₀ i : D.J)
    [IsOpenImmersion (subringGlueBaseChart (k := k) D i)]
    {C : Scheme.{u}}
    (νv : C ⟶ pullback D.str (Spec.map (CommRingCat.ofHom (algebraMap O k))))
    (ι₀ : Spec (.of R) ⟶ C) (ψ : R →ₐ[k] F)
    (hdom : DenseRange (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ ι₀).base)
    (φ : let _ : Algebra k (D.A i₀ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (D.A i₀ ⊗[O] k) →ₐ[k] R)
    (hcomm : let _ : Algebra k (D.A i₀ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
             ι₀ ≫ νv = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ subringGlueBaseChart (k := k) D i₀)
    {ϖ : O} (hϖ0 : algebraMap O k ϖ = 0)
    (u : (D.A i₀ ⊔ D.A i : Subalgebra O E))
    (hmul1 : u * ⟨(algebraMap O (D.A i₀) ϖ).1, mem_sup_left_subalg (algebraMap O (D.A i₀) ϖ).2⟩ = 1) :
    νv ⁻¹ᵁ (subringGlueBaseChart (k := k) D i).opensRange = ⊥ := by
  let _ : Algebra k (D.A i₀ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
  rw [eq_bot_iff]; intro y hy
  let W := νv ⁻¹ᵁ (subringGlueBaseChart (k := k) D i).opensRange
  let η : C := (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ ι₀).base ⟨⊥, Ideal.isPrime_bot⟩
  have hη_mem : η ∈ W := by
    obtain ⟨_, ⟨hqW, ⟨q, rfl⟩⟩⟩ := hdom.inter_open_nonempty W W.isOpen ⟨y, hy⟩
    have _ : q.asIdeal.IsPrime := q.isPrime
    have hq_eq : q = ⟨⊥, Ideal.isPrime_bot⟩ := PrimeSpectrum.ext (Ideal.eq_bot_of_prime q.asIdeal)
    rwa [hq_eq] at hqW
  obtain ⟨P_i, hP_i⟩ := hη_mem
  let P_0 : Spec (.of (D.A i₀ ⊗[O] k)) :=
    (Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom)).base ⟨⊥, Ideal.isPrime_bot⟩
  have hP_0 : (subringGlueBaseChart (k := k) D i₀).base P_0 = νv.base η := by
    have hm : Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom) ≫ subringGlueBaseChart (k := k) D i₀ =
        (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ ι₀) ≫ νv := by
      rw [Category.assoc, hcomm, ← Category.assoc, ← Spec.map_comp]
      exact congrArg (· ≫ subringGlueBaseChart (k := k) D i₀)
        (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg (fun m => m.base ⟨⊥, Ideal.isPrime_bot⟩) hm).trans
      (Scheme.Hom.comp_apply _ _ _))
  obtain ⟨Q, hQ⟩ := subringGlue_exists_sup_prime_of_baseChart_eq (k := k) D (hP_0.trans hP_i.symm)
  exact not_mem_prime_of_mul_eq_one Q hmul1
    (hQ (algebraMap O (D.A i₀) ϖ) (algebraMap_tmul_one_mem_of_map_eq_zero P_0 hϖ0))

/-- Transport a `k`-algebra hom `S j₁ ⊗[O] k →ₐ[k] B` along `h : j₁ = j₂` without triggering
`have`/`let` mismatch or unfolding concrete coordinate rings. -/
def algHomCastDomain {ι : Type*} {k O E B : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing B] [Algebra k B]
    {S : ι → Subalgebra O E} {j₁ j₂ : ι} (h : j₁ = j₂)
    (φ : let _ : Algebra k (S j₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (S j₁ ⊗[O] k) →ₐ[k] B) :
    let _ : Algebra k (S j₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    (S j₂ ⊗[O] k) →ₐ[k] B := by
  subst h; exact φ

lemma algHomCastDomain_apply {ι : Type*} {k O E B : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing B] [Algebra k B]
    {S : ι → Subalgebra O E} {j₁ j₂ : ι} (h : j₁ = j₂)
    (φ : let _ : Algebra k (S j₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (S j₁ ⊗[O] k) →ₐ[k] B)
    (x : S j₂ ⊗[O] k) :
    algHomCastDomain h φ x = φ (h.symm ▸ x) := by
  subst h; rfl

lemma algHomCastDomain_specMap {ι : Type*} {k O E B : Type u}
    [CommRing k] [CommRing O] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing B] [Algebra k B]
    {S : ι → Subalgebra O E} {X : Scheme.{u}}
    (σ : ∀ j : ι, Spec (.of (S j ⊗[O] k)) ⟶ X)
    {j₁ j₂ : ι} (h : j₁ = j₂)
    (φ : let _ : Algebra k (S j₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
         (S j₁ ⊗[O] k) →ₐ[k] B) :
    let _ : Algebra k (S j₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    let _ : Algebra k (S j₂ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ σ j₁ =
      Spec.map (CommRingCat.ofHom (algHomCastDomain h φ).toRingHom) ≫ σ j₂ := by
  subst h; intro _ _; rfl

section SigmaPullbackOpenSpec

variable {X : Scheme.{u}} {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {V : Type u} (C : V → Scheme.{u})
  (ν : (∐ C) ⟶ X) (νC : ∀ v : V, C v ⟶ X) (hν : ∀ v : V, Sigma.ι C v ≫ ν = νC v)
  (σ : Spec (.of A) ⟶ X) [IsOpenImmersion σ]
  {I : Type u} [Finite I] (vOf : I → V) (hv_inj : Function.Injective vOf)
  (R : I → Type u) [∀ s, CommRing (R s)] [∀ s, Algebra k (R s)]
  (ι : ∀ s : I, Spec (.of (R s)) ⟶ C (vOf s)) [∀ s, IsOpenImmersion (ι s)]
  (φ : ∀ s : I, A →ₐ[k] R s)
  (hcomm : ∀ s : I, ι s ≫ νC (vOf s) = Spec.map (CommRingCat.ofHom (φ s).toRingHom) ≫ σ)
  (hpre : ∀ (v : V) (y : C v), y ∈ (νC v) ⁻¹ᵁ σ.opensRange →
    ∃ (s : I) (hs : vOf s = v) (P : Spec (.of (R s))), (ι s).base P = hs.symm ▸ y)

/-- Abstract pullback isomorphism `Spec (∀ s, R s) ≅ pullback ν σ` for a coproduct morphism
`ν : (∐ C) ⟶ X` over an affine open `σ : Spec A ⟶ X`. -/
def sigmaPullbackOpenSpecIso : Spec (.of (∀ s : I, R s)) ≅ pullback ν σ := by
  let u : ∀ s : I, Spec (.of (R s)) ⟶ pullback ν σ := fun s =>
    pullback.lift (ι s ≫ Sigma.ι C (vOf s)) (Spec.map (CommRingCat.ofHom (φ s).toRingHom))
      (by rw [Category.assoc, hν (vOf s), hcomm s])
  have _ : ∀ s : I, IsOpenImmersion (u s) := fun s => by
    have _ : IsOpenImmersion (u s ≫ pullback.fst ν σ) := by rw [pullback.lift_fst]; infer_instance
    exact IsOpenImmersion.of_comp (u s) (pullback.fst ν σ)
  have hu_disj : Pairwise (Function.onFun Disjoint (fun s => Set.range (u s).base)) := fun s₁ s₂ hne => by
    change Disjoint (Set.range (u s₁).base) (Set.range (u s₂).base)
    rw [Set.disjoint_iff]
    rintro w ⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩⟩
    have h1 : (pullback.fst ν σ).base ((u s₁).base P₁) = (pullback.fst ν σ).base ((u s₂).base P₂) := by
      rw [hP₁, hP₂]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst, pullback.lift_fst,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
    have hmk := (sigmaι_eq_iff C (vOf s₁) (vOf s₂) _ _).mp h1
    exact hne (hv_inj (congrArg Sigma.fst hmk))
  have _ : IsOpenImmersion (Sigma.desc u) := isOpenImmersion_sigmaDesc _ u hu_disj
  have htop : (Sigma.desc u).opensRange = ⊤ := by
    rw [eq_top_iff]; intro w _
    obtain ⟨⟨v, y⟩, hvy⟩ := (sigmaMk C).surjective ((pullback.fst ν σ).base w)
    rw [sigmaMk_mk] at hvy
    have hy_in : y ∈ (νC v) ⁻¹ᵁ σ.opensRange := by
      change (νC v).base y ∈ σ.opensRange
      rw [← hν v, Scheme.Hom.comp_apply, hvy, ← Scheme.Hom.comp_apply, pullback.condition]
      exact ⟨(pullback.snd ν σ).base w, rfl⟩
    obtain ⟨s, rfl, P, hP⟩ := hpre v y hy_in
    refine ⟨(Sigma.ι (fun s : I => Spec (.of (R s))) s).base P, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    apply (pullback.fst ν σ).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply, hP, hvy]
  have _ : IsIso (Sigma.desc u) := isIso_of_isOpenImmersion_of_opensRange_eq_top _ htop
  exact (asIso (sigmaSpec (fun s : I => CommRingCat.of (R s)))).symm ≪≫ asIso (Sigma.desc u)

lemma sigmaPullbackOpenSpecIso_snd :
    (sigmaPullbackOpenSpecIso C ν νC hν σ vOf hv_inj R ι φ hcomm hpre).hom ≫ pullback.snd ν σ =
      Spec.map (CommRingCat.ofHom (AlgHom.pi φ).toRingHom) := by
  rw [← cancel_epi (sigmaSpec (fun s : I => CommRingCat.of (R s)))]
  apply Sigma.hom_ext; intro s
  dsimp only [sigmaPullbackOpenSpecIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [Category.assoc (inv (sigmaSpec _)), IsIso.hom_inv_id_assoc,
    Sigma.ι_comp_desc_assoc, pullback.lift_snd, ← Category.assoc, ι_sigmaSpec]
  exact (spec_map_pi_eval_comp_algHomPi φ s).symm

lemma sigmaPullbackOpenSpecIso_factor_fst (s : I) :
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom R s)) ≫
        (sigmaPullbackOpenSpecIso C ν νC hν σ vOf hv_inj R ι φ hcomm hpre).hom ≫ pullback.fst ν σ =
      ι s ≫ Sigma.ι C (vOf s) := by
  rw [← ι_sigmaSpec (fun s : I => CommRingCat.of (R s)) s]
  dsimp only [sigmaPullbackOpenSpecIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [Category.assoc, Category.assoc (inv (sigmaSpec _)), IsIso.hom_inv_id_assoc,
    Sigma.ι_comp_desc_assoc, pullback.lift_fst]

end SigmaPullbackOpenSpec

lemma quadExtOne_cancel {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (h2A : IsUnit (2 : A)) {g : A} (hg : g = 1) (p : A × A)
    (hcomm : ∀ r : k,
      ((quadExtOneEquivProd h2A).symm.toRingEquiv) (algebraMap k (A × A) r) =
      let _ : Algebra k (QuadExt A (1 : A)) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
      algebraMap k (QuadExt A (1 : A)) r) :
    let _ : Algebra k (QuadExt A (1 : A)) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
    let _ : Algebra k (QuadExt A g) := ((algebraMap A _).comp (algebraMap k A)).toAlgebra
    quadExtOneEquivProd h2A (quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := A)) hg
      ((quadExtMapEquiv (AlgEquiv.refl (R := k) (A₁ := A)) hg.symm)
        ((AlgEquiv.ofRingEquiv (f := (quadExtOneEquivProd h2A).symm.toRingEquiv) hcomm) p))) = p :=
  (quadExtOneEquivProd h2A).apply_symm_apply p

end SpecialFibreNormFibersAbstract

end SimplyBranched.Conductors.DDMM
