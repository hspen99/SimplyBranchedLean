/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormFibers

/-!
# Finiteness, Surjectivity, and Smooth-Locus Isomorphism of `clusterNorm`

Proves the global and smooth-locus geometric properties of `clusterNorm : ∐ C_v ⟶ X₀`:
1. `clusterNorm_finite : IsFinite clusterNorm`.
2. `clusterNorm_surj : Surjective clusterNorm`.
3. `clusterNorm_smooth_iso`: unique preimage and stalk isomorphism over every non-nodal point.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

/-! ## Section 0: Opaque Algebraic and Categorical Helpers -/

section AbstractNormSmoothHelpers

set_option backward.isDefEq.respectTransparency.types false in
private lemma isFinite_of_openCover {X Y : Scheme.{u}} (f : X ⟶ Y) (𝒰 : Y.OpenCover)
    (h : ∀ i, IsFinite (pullback.snd f (𝒰.f i))) : IsFinite f :=
  (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) 𝒰).mpr h

set_option backward.isDefEq.respectTransparency.types false in
private lemma isFinite_of_iso_comp_specMap {X : Scheme.{u}} {R S : Type u}
    [CommRing R] [CommRing S] {g : X ⟶ Spec (.of R)} (e : Spec (.of S) ≅ X) (φ : R →+* S)
    (he : e.hom ≫ g = Spec.map (CommRingCat.ofHom φ)) (hfin : φ.Finite) :
    IsFinite g := by
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.hom, he, IsFinite.SpecMap_iff]
  exact hfin

private lemma ringHom_finite_of_factor_subalg
    {O k E S A B : Type u} [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing S] [CommRing A] [CommRing B]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂)
    (ι : A →+* B) (hfin : ι.Finite)
    (φ : (S₁ ⊗[O] k) →+* S) (e₁ : (S₂ ⊗[O] k) ≃+* A) (e₂ : S ≃+* B)
    (hcomp : ∀ x : S₂ ⊗[O] k, e₂ (φ (hS.symm ▸ x)) = ι (e₁ x)) :
    φ.Finite := by
  subst hS
  have hfac : φ = e₂.symm.toRingHom.comp (ι.comp e₁.toRingHom) := by
    refine RingHom.ext fun x => e₂.injective ?_
    change e₂ (φ x) = e₂ (e₂.symm (ι (e₁ x)))
    rw [e₂.apply_symm_apply, hcomp x]
  rw [hfac]
  exact (RingHom.Finite.of_surjective _ e₂.symm.surjective).comp
    (hfin.comp (RingHom.Finite.of_surjective _ e₁.surjective))

private lemma specMap_surjective_of_bijective {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hbij : Function.Bijective φ) :
    Function.Surjective (Spec.map (CommRingCat.ofHom φ)).base := by
  let e : R ≃+* S := RingEquiv.ofBijective φ hbij
  intro Q
  refine ⟨(Spec.map (CommRingCat.ofHom e.symm.toRingHom)).base Q, ?_⟩
  apply PrimeSpectrum.ext; ext r
  change e.symm (e r) ∈ Q.asIdeal ↔ r ∈ Q.asIdeal
  rw [e.symm_apply_apply]

private lemma specMap_surjective_of_factor_subalg
    {O k E S A B : Type u} [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing S] [CommRing A] [CommRing B]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂)
    (ι : A →+* B) (hinj : Function.Injective ι) (hfin : ι.Finite)
    (φ : (S₁ ⊗[O] k) →+* S) (e₁ : (S₂ ⊗[O] k) ≃+* A) (e₂ : S ≃+* B)
    (hcomp : ∀ x : S₂ ⊗[O] k, e₂ (φ (hS.symm ▸ x)) = ι (e₁ x)) :
    Function.Surjective (Spec.map (CommRingCat.ofHom (R := S₁ ⊗[O] k) (S := S) φ)).base := by
  subst hS
  let _ : Algebra A B := ι.toAlgebra
  have _ : Module.Finite A B := (RingHom.finite_algebraMap (A := A) (B := B)).mp hfin
  have _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  intro Q
  let Q' : PrimeSpectrum A := PrimeSpectrum.comap e₁.symm.toRingHom Q
  obtain ⟨M, _, hM_prime, hM_under⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (R := A) (S := B) Q'.asIdeal ⊥
    (by
      rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot]
      change RingHom.ker ι ≤ Q'.asIdeal
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le)
  refine ⟨(Spec.map (CommRingCat.ofHom e₂.toRingHom)).base ⟨M, hM_prime⟩, ?_⟩
  apply PrimeSpectrum.ext; ext r
  change e₂ (φ r) ∈ M ↔ r ∈ Q.asIdeal
  rw [hcomp r]
  have hmem : e₁ r ∈ Ideal.under A M ↔ e₁ r ∈ Q'.asIdeal := by rw [hM_under]
  change ι (e₁ r) ∈ M ↔ e₁.symm (e₁ r) ∈ Q.asIdeal at hmem
  rwa [e₁.symm_apply_apply] at hmem

private lemma isIso_specMap_of_bijective {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hbij : Function.Bijective φ) :
    IsIso (Spec.map (CommRingCat.ofHom φ)) := by
  have h : φ = (RingEquiv.ofBijective φ hbij).toRingHom := RingHom.ext fun _ => rfl
  rw [h]
  exact (Scheme.Spec.mapIso (RingEquiv.ofBijective φ hbij).toCommRingCatIso.op).isIso_hom

private lemma isIso_of_iso_comp_specMap_bijective {X : Scheme.{u}} {R S : Type u}
    [CommRing R] [CommRing S] {g : X ⟶ Spec (.of R)} (e : Spec (.of S) ≅ X) (φ : R →+* S)
    (he : e.hom ≫ g = Spec.map (CommRingCat.ofHom φ)) (hbij : Function.Bijective φ) :
    IsIso g := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom φ)) := isIso_specMap_of_bijective φ hbij
  have _ : IsIso (e.hom ≫ g) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left e.hom g

private lemma isIso_stalkMap_of_open_pullback_iso {X Y U : Scheme.{u}}
    (ν : X ⟶ Y) (ι : U ⟶ Y) [IsOpenImmersion ι] [IsIso (pullback.snd ν ι)]
    (w : (pullback ν ι : Scheme.{u})) :
    IsIso (ν.stalkMap ((pullback.fst ν ι) w)) := by
  let e := Scheme.stalkMapIsoOfIsPullback (IsPullback.of_hasPullback ν ι) w
  rw [Arrow.iso_w' e.symm]
  exact IsIso.comp_isIso' (Arrow.leftFunc.mapIso e).isIso_hom
    (IsIso.comp_isIso' (((isIso_iff_isIso_stalkMap (pullback.snd ν ι)).mp inferInstance).2 w)
      (Arrow.rightFunc.mapIso e).isIso_inv)

/-- Abstract localization criterion: if `A ↪ B` is injective and `f_a * B ⊆ A`, then
`includeRight : Away f_a →+* B ⊗[A] Away f_a` is bijective. -/
private lemma tensor_away_includeRight_bijective_of_mul_range
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (f_a : A) (hinj : Function.Injective (algebraMap A B))
    (hmul : ∀ z : B, ∃ a : A, algebraMap A B a = algebraMap A B f_a * z) :
    Function.Bijective (Algebra.TensorProduct.includeRight (R := A) (A := B)
      (B := Localization.Away f_a)).toRingHom := by
  let lift : B → A := fun z => (hmul z).choose
  have hlift : ∀ z : B, algebraMap A B (lift z) = algebraMap A B f_a * z := fun z => (hmul z).choose_spec
  let invF : Localization.Away f_a := IsLocalization.Away.invSelf f_a
  have hmul_inv : algebraMap A (Localization.Away f_a) f_a * invF = 1 :=
    IsLocalization.Away.mul_invSelf f_a
  let mulA : B →ₐ[A] Localization.Away f_a :=
    { toFun := fun z => algebraMap A (Localization.Away f_a) (lift z) * invF
      map_one' := by
        have h1 : lift 1 = f_a := hinj (by rw [hlift, mul_one])
        rw [h1, hmul_inv]
      map_mul' := fun z₁ z₂ => by
        have h1 : lift (z₁ * z₂) * f_a = lift z₁ * lift z₂ :=
          hinj (by rw [map_mul, map_mul, hlift, hlift, hlift]; ring)
        have h2 := congrArg (algebraMap A (Localization.Away f_a)) h1
        rw [map_mul, map_mul] at h2
        calc algebraMap A (Localization.Away f_a) (lift (z₁ * z₂)) * invF
            = algebraMap A (Localization.Away f_a) (lift (z₁ * z₂)) *
                (algebraMap A (Localization.Away f_a) f_a * invF) * invF := by rw [hmul_inv, mul_one]
          _ = (algebraMap A (Localization.Away f_a) (lift (z₁ * z₂)) *
                algebraMap A (Localization.Away f_a) f_a) * invF * invF := by ring
          _ = (algebraMap A (Localization.Away f_a) (lift z₁) * invF) *
                (algebraMap A (Localization.Away f_a) (lift z₂) * invF) := by rw [h2]; ring
      map_zero' := by
        have h0 : lift 0 = 0 := hinj (by rw [hlift, mul_zero, map_zero])
        rw [h0, map_zero, zero_mul]
      map_add' := fun z₁ z₂ => by
        have ha : lift (z₁ + z₂) = lift z₁ + lift z₂ :=
          hinj (by rw [map_add, hlift, hlift, hlift, mul_add])
        rw [ha, map_add, add_mul]
      commutes' := fun a => by
        have h1 : lift (algebraMap A B a) = f_a * a := hinj (by rw [hlift, map_mul])
        change algebraMap A (Localization.Away f_a) (lift (algebraMap A B a)) * invF =
          algebraMap A (Localization.Away f_a) a
        rw [h1, map_mul, mul_comm (algebraMap A (Localization.Away f_a) f_a), mul_assoc, hmul_inv, mul_one] }
  let bwd : (B ⊗[A] Localization.Away f_a) →ₐ[A] Localization.Away f_a :=
    Algebra.TensorProduct.lift mulA (AlgHom.id A (Localization.Away f_a)) (fun _ _ => Commute.all _ _)
  have hleft : ∀ x : Localization.Away f_a, bwd (1 ⊗ₜ[A] x) = x := fun x => by
    dsimp only [bwd]; rw [Algebra.TensorProduct.lift_tmul, map_one, AlgHom.id_apply, one_mul]
  have hright : ∀ w : B ⊗[A] Localization.Away f_a, (1 : B) ⊗ₜ[A] bwd w = w := fun w => by
    refine TensorProduct.inductionOn w (fun z x => ?_)
      (fun w₁ w₂ h₁ h₂ => by rw [map_add, TensorProduct.tmul_add, h₁, h₂])
    dsimp only [bwd]
    rw [Algebra.TensorProduct.lift_tmul]
    dsimp only [AlgHom.id_apply, mulA, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    calc (1 : B) ⊗ₜ[A] (algebraMap A (Localization.Away f_a) (lift z) * invF * x)
        = (1 : B) ⊗ₜ[A] ((lift z) • (invF * x)) := by rw [Algebra.smul_def, mul_assoc]
      _ = ((lift z) • (1 : B)) ⊗ₜ[A] (invF * x) := (TensorProduct.smul_tmul _ _ _).symm
      _ = (f_a • z) ⊗ₜ[A] (invF * x) := by
          congr 1; rw [Algebra.smul_def, Algebra.smul_def, hlift, mul_one]
      _ = z ⊗ₜ[A] (f_a • (invF * x)) := TensorProduct.smul_tmul _ _ _
      _ = z ⊗ₜ[A] x := by rw [Algebra.smul_def, ← mul_assoc, hmul_inv, one_mul]
  exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

/-- If `f_a ∈ AlgFiberProd π₁ π₂` vanishes in one factor (`f_a.1.1 = 0 ∨ f_a.1.2 = 0`), then
`f_a * (D₁ × D₂) ⊆ AlgFiberProd π₁ π₂`. -/
private lemma algFiberProd_mul_range_of_zero {k D₁ D₂ E : Type u} [Field k] [CommRing D₁] [CommRing D₂] [CommRing E]
    {instD₁ : Algebra k D₁} {instD₂ : Algebra k D₂} [Algebra k E] (π₁ : D₁ →ₐ[k] E) (π₂ : D₂ →ₐ[k] E)
    (f_a : AlgFiberProd π₁ π₂) (hzero : f_a.1.1 = 0 ∨ f_a.1.2 = 0) :
    ∀ z : D₁ × D₂, ∃ a : AlgFiberProd π₁ π₂,
      (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom a =
        (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom f_a * z := fun z => by
  have hmem : f_a.1 * z ∈ AlgFiberProd π₁ π₂ := by
    rcases hzero with h1 | h2
    · change π₁ (f_a.1.1 * z.1) = π₂ (f_a.1.2 * z.2)
      have hπ₂ : π₂ f_a.1.2 = 0 := by rw [← f_a.2, h1, map_zero]
      rw [h1, zero_mul, map_zero, map_mul, hπ₂, zero_mul]
    · change π₁ (f_a.1.1 * z.1) = π₂ (f_a.1.2 * z.2)
      have hπ₁ : π₁ f_a.1.1 = 0 := by rw [f_a.2, h2, map_zero]
      rw [h2, zero_mul, map_zero, map_mul, hπ₁, zero_mul]
  exact ⟨⟨f_a.1 * z, hmem⟩, rfl⟩

private def pullbackMapIso {C : Type*} [Category C]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    [HasPullback f₁ g₁] [HasPullback f₂ g₂]
    (e₁ : X₁ ≅ X₂) (e₂ : Y₁ ≅ Y₂) (e₃ : Z₁ ≅ Z₂)
    (h₁ : e₁.hom ≫ f₂ = f₁ ≫ e₃.hom) (h₂ : e₂.hom ≫ g₂ = g₁ ≫ e₃.hom) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.map f₁ g₁ f₂ g₂ e₁.hom e₂.hom e₃.hom h₁.symm h₂.symm
  inv := pullback.map f₂ g₂ f₁ g₁ e₁.inv e₂.inv e₃.inv
    (by rw [← cancel_epi e₁.hom, Iso.hom_inv_id_assoc, ← Category.assoc, h₁, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
    (by rw [← cancel_epi e₂.hom, Iso.hom_inv_id_assoc, ← Category.assoc, h₂, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]

private lemma isIso_pullback_snd_away_of_equiv
    {X Y : Scheme.{u}} {R S A B : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [Algebra A B]
    (ν : X ⟶ Y) (σ : Spec (.of R) ⟶ Y)
    (φ : R →+* S) (ePB : Spec (.of S) ≅ pullback ν σ)
    (hePB : ePB.hom ≫ pullback.snd ν σ = Spec.map (CommRingCat.ofHom φ))
    (eA : R ≃+* A) (eB : S ≃+* B)
    (hcomp : ∀ x, eB (φ x) = algebraMap A B (eA x))
    (f_a : A)
    (hbij : Function.Bijective (Algebra.TensorProduct.includeRight (R := A) (A := B)
      (B := Localization.Away f_a)).toRingHom) :
    IsIso (pullback.snd ν
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (eA.symm f_a)))) ≫ σ)) := by
  let g_loc : R := eA.symm f_a
  let j_loc : Spec (.of (Localization.Away g_loc)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g_loc)))
  have hmap_loc : Submonoid.map eA.toRingHom.toMonoidHom (Submonoid.powers g_loc) = Submonoid.powers f_a := by
    rw [Submonoid.map_powers]; congr 1; exact eA.apply_symm_apply f_a
  let eLoc : Localization.Away g_loc ≃+* Localization.Away f_a :=
    IsLocalization.ringEquivOfRingEquiv _ _ eA hmap_loc
  let pbIso1 : pullback ν (j_loc ≫ σ) ≅ pullback (pullback.snd ν σ) j_loc :=
    (pullbackLeftPullbackSndIso ν σ j_loc).symm
  let pbIso2 : pullback (pullback.snd ν σ) j_loc ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f_a)))) :=
    pullbackMapIso
      (ePB.symm ≪≫ Scheme.Spec.mapIso eB.symm.toCommRingCatIso.op)
      (Scheme.Spec.mapIso eLoc.symm.toCommRingCatIso.op)
      (Scheme.Spec.mapIso eA.symm.toCommRingCatIso.op)
      (by
        rw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [← cancel_epi ePB.hom, Iso.hom_inv_id_assoc, ← Category.assoc, hePB]
        exact spec_map_comp2_eq_comp2 (algebraMap A B) eB.symm.toRingHom eA.symm.toRingHom φ fun y => by
          apply eB.injective
          change eB (eB.symm (algebraMap A B y)) = eB (φ (eA.symm y))
          rw [eB.apply_symm_apply, hcomp (eA.symm y), eA.apply_symm_apply])
      (spec_map_comp2_eq_comp2 (algebraMap A (Localization.Away f_a)) eLoc.symm.toRingHom
        eA.symm.toRingHom (algebraMap R (Localization.Away g_loc)) fun y => by
          apply eLoc.injective
          change eLoc (eLoc.symm (algebraMap A (Localization.Away f_a) y)) =
            eLoc (algebraMap R (Localization.Away g_loc) (eA.symm y))
          rw [eLoc.apply_symm_apply]
          exact ((IsLocalization.ringEquivOfRingEquiv_eq hmap_loc (eA.symm y)).trans
            (congrArg (algebraMap A (Localization.Away f_a)) (eA.apply_symm_apply y))).symm)
  let pbIso3 : pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f_a)))) ≅
      Spec (.of (B ⊗[A] Localization.Away f_a)) :=
    pullbackSpecIso A B (Localization.Away f_a)
  have hcomm_snd : (pbIso1 ≪≫ pbIso2 ≪≫ pbIso3).inv ≫ pullback.snd ν (j_loc ≫ σ) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := B)
        (B := Localization.Away f_a)).toRingHom) ≫
        (Scheme.Spec.mapIso eLoc.symm.toCommRingCatIso.op).inv := by
    dsimp only [Iso.trans_inv, Iso.symm_inv, pbIso1, pbIso2, pbIso3, pullbackMapIso]
    simp only [Category.assoc, pullbackLeftPullbackSndIso_hom_snd, pullback.lift_snd,
      pullbackSpecIso_inv_snd_assoc]
    rfl
  have _ : IsIso (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := B)
      (B := Localization.Away f_a)).toRingHom)) :=
    isIso_specMap_of_bijective _ hbij
  have _ : IsIso ((pbIso1 ≪≫ pbIso2 ≪≫ pbIso3).inv ≫ pullback.snd ν (j_loc ≫ σ)) := by
    rw [hcomm_snd]; infer_instance
  exact IsIso.of_isIso_comp_left (pbIso1 ≪≫ pbIso2 ≪≫ pbIso3).inv _

private lemma prime_comap_symm_asIdeal_ne_of_chart_ne
    {X : Scheme.{u}} {R A : Type u} [CommRing R] [CommRing A]
    (σ : Spec (.of R) ⟶ X) (e : R ≃+* A) (P : Spec (.of R)) (Q : PrimeSpectrum A)
    (hne : σ.base P ≠ σ.base ((Spec.map (CommRingCat.ofHom e.toRingHom)).base Q)) :
    (PrimeSpectrum.comap e.symm.toRingHom (P : PrimeSpectrum R)).asIdeal ≠ Q.asIdeal := fun heq => by
  apply hne; congr 1; apply PrimeSpectrum.ext; ext r
  change r ∈ (P : PrimeSpectrum R).asIdeal ↔ e r ∈ Q.asIdeal
  rw [← heq]
  change r ∈ (P : PrimeSpectrum R).asIdeal ↔ e.symm (e r) ∈ (P : PrimeSpectrum R).asIdeal
  rw [e.symm_apply_apply]

private lemma ringHom_finite_of_bijective_subalg
    {O k E S : Type u} [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing S] [Algebra k S] {S₁ : Subalgebra O E} :
    let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    ∀ (f : (S₁ ⊗[O] k) →ₐ[k] S), Function.Bijective f → (f.toRingHom : (S₁ ⊗[O] k) →+* S).Finite := by
  intro _ f h
  exact RingHom.Finite.of_surjective f.toRingHom h.2

private lemma specMap_surjective_of_bijective_subalg
    {O k E S : Type u} [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing S] [Algebra k S] {S₁ : Subalgebra O E} :
    let _ : Algebra k (S₁ ⊗[O] k) := Algebra.TensorProduct.rightAlgebra
    ∀ (f : (S₁ ⊗[O] k) →ₐ[k] S), Function.Bijective f →
      Function.Surjective (Spec.map (CommRingCat.ofHom (R := S₁ ⊗[O] k) (S := S) f.toRingHom)).base := by
  intro _ f h
  exact specMap_surjective_of_bijective f.toRingHom h

private lemma exists_open_nhd_pullback_iso_of_away
    {X Y : Scheme.{u}} {R S A B : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (ν : X ⟶ Y) (σ : Spec (.of R) ⟶ Y) [IsOpenImmersion σ]
    (φ : R →+* S) (ePB : Spec (.of S) ≅ pullback ν σ)
    (hePB : ePB.hom ≫ pullback.snd ν σ = Spec.map (CommRingCat.ofHom φ))
    (ι : A →+* B) (hinj : Function.Injective ι)
    (eA : R ≃+* A) (eB : S ≃+* B)
    (hcomp : ∀ x : R, eB (φ x) = ι (eA x))
    (P : Spec (.of R)) (f_a : A)
    (hf_not : f_a ∉ (PrimeSpectrum.comap eA.symm.toRingHom (P : PrimeSpectrum R)).asIdeal)
    (hmul : ∀ z : B, ∃ a : A, ι a = ι f_a * z) :
    ∃ (U : Scheme.{u}) (ιU : U ⟶ Y) (_ : IsOpenImmersion ιU) (u : U),
      ιU.base u = σ.base P ∧ IsIso (pullback.snd ν ιU) := by
  let _ : Algebra A B := ι.toAlgebra
  let g_loc : R := eA.symm f_a
  let j_loc : Spec (.of (Localization.Away g_loc)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g_loc)))
  have _ : IsOpenImmersion j_loc := IsOpenImmersion.of_isLocalization g_loc
  have hP_range : P ∈ Set.range j_loc.base := by
    change (P : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away g_loc)))
    rw [PrimeSpectrum.localization_away_comap_range _ g_loc]
    exact hf_not
  obtain ⟨u, hu⟩ := hP_range
  refine ⟨Spec (.of (Localization.Away g_loc)), j_loc ≫ σ, inferInstance, u, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, hu]
  · exact isIso_pullback_snd_away_of_equiv ν σ φ ePB hePB eA eB hcomp f_a
      (tensor_away_includeRight_bijective_of_mul_range f_a hinj hmul)

private lemma exists_open_nhd_pullback_iso_of_subalg_avoid_nodes
    {X Y : Scheme.{u}} {O k E S A B : Type u} {J : Type*}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing E] [Algebra O E]
    [CommRing S] [CommRing A] [CommRing B]
    {S₁ S₂ : Subalgebra O E} (hS : S₁ = S₂)
    (ν : X ⟶ Y) (σ : Spec (.of (S₁ ⊗[O] k)) ⟶ Y) [IsOpenImmersion σ]
    (φ : (S₁ ⊗[O] k) →+* S) (ePB : Spec (.of S) ≅ pullback ν σ)
    (hePB : ePB.hom ≫ pullback.snd ν σ = Spec.map (CommRingCat.ofHom (R := S₁ ⊗[O] k) (S := S) φ))
    (ι : A →+* B) (hinj : Function.Injective ι)
    (eA : (S₂ ⊗[O] k) ≃+* A) (eB : S ≃+* B)
    (hcomp : ∀ x : S₂ ⊗[O] k, eB (φ (hS.symm ▸ x)) = ι (eA x))
    (P : Spec (.of (S₁ ⊗[O] k)))
    (Qnode : J → PrimeSpectrum A)
    (hnot : ∀ j : J, σ.base P ≠ σ.base (hS ▸ ((Spec.map (CommRingCat.ofHom eA.toRingHom)).base (Qnode j))))
    (haway : ∀ Q : PrimeSpectrum A, (∀ j : J, Q.asIdeal ≠ (Qnode j).asIdeal) →
      ∃ f_a : A, f_a ∉ Q.asIdeal ∧ ∀ z : B, ∃ a : A, ι a = ι f_a * z) :
    ∃ (U : Scheme.{u}) (ιU : U ⟶ Y) (_ : IsOpenImmersion ιU) (u : U),
      ιU.base u = σ.base P ∧ IsIso (pullback.snd ν ιU) := by
  subst hS
  let Q : PrimeSpectrum A := PrimeSpectrum.comap eA.symm.toRingHom P
  have hQne : ∀ j : J, Q.asIdeal ≠ (Qnode j).asIdeal := fun j =>
    prime_comap_symm_asIdeal_ne_of_chart_ne σ eA P (Qnode j) (hnot j)
  obtain ⟨f_a, hf_not, hmul⟩ := haway Q hQne
  exact exists_open_nhd_pullback_iso_of_away ν σ φ ePB hePB ι hinj eA eB hcomp P f_a hf_not hmul

private lemma exists_preimage_of_specMap_surjective
    {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    (ν : X ⟶ Y) (σ : Spec (.of R) ⟶ Y) (φ : R →+* S)
    (ePB : Spec (.of S) ≅ pullback ν σ)
    (hePB : ePB.hom ≫ pullback.snd ν σ = Spec.map (CommRingCat.ofHom φ))
    (hsurj : Function.Surjective (Spec.map (CommRingCat.ofHom φ)).base) (P : Spec (.of R)) :
    ∃ a : X, ν.base a = σ.base P := by
  obtain ⟨Q, hQ⟩ := hsurj P
  refine ⟨(pullback.fst ν σ).base (ePB.hom.base Q), ?_⟩
  have hcomp : ePB.hom ≫ pullback.fst ν σ ≫ ν = Spec.map (CommRingCat.ofHom φ) ≫ σ := by
    rw [pullback.condition, ← Category.assoc, hePB]
  have hpt := congrArg (fun f : Spec (.of S) ⟶ Y => f.base Q) hcomp
  simpa only [Scheme.Hom.comp_apply, hQ] using hpt

private lemma exists_away_element_of_ne_node2
    {k D₁ D₂ : Type u} [Field k] [CommRing D₁] [CommRing D₂] {instD₁ : Algebra k D₁} {instD₂ : Algebra k D₂}
    (π₁ : D₁ →ₐ[k] k × k) (π₂ : D₂ →ₐ[k] k × k)
    (h₁ : Function.Surjective π₁) (h₂ : Function.Surjective π₂)
    (Q : PrimeSpectrum (AlgFiberProd π₁ π₂))
    (hneF : Q.asIdeal ≠ nodeIdeal2 π₁ π₂ false) (hneT : Q.asIdeal ≠ nodeIdeal2 π₁ π₂ true) :
    ∃ f_a : AlgFiberProd π₁ π₂, f_a ∉ Q.asIdeal ∧ (f_a.1.1 = 0 ∨ f_a.1.2 = 0) := by
  rcases algFiberProd2_exists_away_of_ne π₁ π₂ h₁ h₂ hneF hneT with ⟨x₁, hx₁, hf⟩ | ⟨y₂, hy₂, hf⟩
  · exact ⟨⟨(x₁, 0), by show _ = _; rw [hx₁, map_zero]⟩, hf, Or.inr rfl⟩
  · exact ⟨⟨(0, y₂), by show _ = _; rw [hy₂, map_zero]⟩, hf, Or.inl rfl⟩

private lemma exists_away_element_of_ne_node1
    {k D₁ D₂ : Type u} [Field k] [CommRing D₁] [CommRing D₂] {instD₁ : Algebra k D₁} {instD₂ : Algebra k D₂}
    (π₁ : D₁ →ₐ[k] k) (π₂ : D₂ →ₐ[k] k)
    (Q : PrimeSpectrum (AlgFiberProd π₁ π₂))
    (hne : Q.asIdeal ≠ nodeIdeal1 π₁ π₂) :
    ∃ f_a : AlgFiberProd π₁ π₂, f_a ∉ Q.asIdeal ∧ (f_a.1.1 = 0 ∨ f_a.1.2 = 0) := by
  rcases algFiberProd1_exists_away_of_ne π₁ π₂ hne with ⟨x₁, hx₁, hf⟩ | ⟨y₂, hy₂, hf⟩
  · exact ⟨⟨(x₁, 0), by show _ = _; rw [hx₁, map_zero]⟩, hf, Or.inr rfl⟩
  · exact ⟨⟨(0, y₂), by show _ = _; rw [hy₂, map_zero]⟩, hf, Or.inl rfl⟩

private lemma exists_away_mul_of_ne_node2
    {k D₁ D₂ : Type u} [Field k] [CommRing D₁] [CommRing D₂] {instD₁ : Algebra k D₁} {instD₂ : Algebra k D₂}
    (π₁ : D₁ →ₐ[k] k × k) (π₂ : D₂ →ₐ[k] k × k)
    (h₁ : Function.Surjective π₁) (h₂ : Function.Surjective π₂)
    (Q : PrimeSpectrum (AlgFiberProd π₁ π₂))
    (hQ : ∀ b : Bool, Q.asIdeal ≠
      (⟨nodeIdeal2 π₁ π₂ b, (nodeIdeal2_isMaximal π₁ π₂ h₁ h₂ b).isPrime⟩ : PrimeSpectrum (AlgFiberProd π₁ π₂)).asIdeal) :
    ∃ f_a : AlgFiberProd π₁ π₂, f_a ∉ Q.asIdeal ∧
      ∀ z : D₁ × D₂, ∃ a : AlgFiberProd π₁ π₂,
        (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom a =
          (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom f_a * z := by
  obtain ⟨f_a, hf, hz⟩ := exists_away_element_of_ne_node2 π₁ π₂ h₁ h₂ Q (hQ false) (hQ true)
  exact ⟨f_a, hf, algFiberProd_mul_range_of_zero π₁ π₂ f_a hz⟩

private lemma exists_away_mul_of_ne_node1
    {k D₁ D₂ : Type u} [Field k] [CommRing D₁] [CommRing D₂] {instD₁ : Algebra k D₁} {instD₂ : Algebra k D₂}
    (π₁ : D₁ →ₐ[k] k) (π₂ : D₂ →ₐ[k] k)
    (Q : PrimeSpectrum (AlgFiberProd π₁ π₂))
    (hQ : ∀ _ : Unit, Q.asIdeal ≠
      (⟨nodeIdeal1 π₁ π₂, (nodeIdeal1_isMaximal π₁ π₂).isPrime⟩ : PrimeSpectrum (AlgFiberProd π₁ π₂)).asIdeal) :
    ∃ f_a : AlgFiberProd π₁ π₂, f_a ∉ Q.asIdeal ∧
      ∀ z : D₁ × D₂, ∃ a : AlgFiberProd π₁ π₂,
        (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom a =
          (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom f_a * z := by
  obtain ⟨f_a, hf, hz⟩ := exists_away_element_of_ne_node1 π₁ π₂ Q (hQ ())
  exact ⟨f_a, hf, algFiberProd_mul_range_of_zero π₁ π₂ f_a hz⟩

end AbstractNormSmoothHelpers

section SpecialFibreNormSmooth

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 1: Finiteness and Surjectivity of `clusterNorm` -/

lemma clusterNorm_finite (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    IsFinite (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  refine isFinite_of_openCover _
    (specChartX₀OpenCover (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) ?_
  change ∀ i : ChartIdx L f, IsFinite (pullback.snd
    (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i))
  intro i
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  let φi : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
        ⊗[normRingOfIntegers L] residueAlgCl L) →+* chartPreimageRing ϖ hϖ f hR2 i :=
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i).toRingHom
  refine isFinite_of_iso_comp_specMap
    (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) φi
    (chartPreimageIso_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i) ?_
  rcases i with ⟨⟨⟩⟩ | s | t
  · exact ringHom_finite_of_bijective_subalg
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩))
      (chartPreimageRingHom_bijective_inf_sm (p := p) ϖ hϖ c f hp hc S heven_d
        hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩) (Or.inl rfl))
  · exact ringHom_finite_of_bijective_subalg
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
      (chartPreimageRingHom_bijective_inf_sm (p := p) ϖ hϖ c f hp hc S heven_d
        hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)) (Or.inr ⟨s, rfl⟩))
  · let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let eP := (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t).toRingEquiv
    by_cases hev : Even t.1.1.card
    · let eAn := (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev).toRingEquiv
      exact ringHom_finite_of_factor_subalg
        (hS := (rfl : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) =
          coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t))
        (Subalgebra.val (AlgFiberProd (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev)
          (evAnEvenChild ϖ hϖ f t hev))).toRingHom
        (algFiberProd_module_finite _ _
          (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t hev)
          (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t hev))
        φi eAn eP
        (chartPreimageAnEquivProd_comp_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hev)
    · have hodd := Nat.not_even_iff_odd.mp hev
      let eAn := (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).toRingEquiv
      exact ringHom_finite_of_factor_subalg
        (hS := (rfl : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) =
          coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t))
        (Subalgebra.val (AlgFiberProd (evAnOddParent ϖ hϖ f t hodd)
          (evAnOddChild ϖ hϖ f t hodd))).toRingHom
        (algFiberProd_module_finite _ _
          (evAnOddParent_surjective ϖ hϖ f t hodd)
          (evAnOddChild_surjective ϖ hϖ f t hodd))
        φi eAn eP
        (chartPreimageAnEquivProd_comp_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hodd)

private lemma clusterNorm_surj_an_even (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hev : Even t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    Function.Surjective (Spec.map (CommRingCat.ofHom
      (R := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
        ⊗[normRingOfIntegers L] residueAlgCl L)
      (S := chartPreimageRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t)))
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).toRingHom)).base := by
  intro _ _
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  exact specMap_surjective_of_factor_subalg
    (hS := (rfl : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t))
    (Subalgebra.val (AlgFiberProd (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev)
      (evAnEvenChild ϖ hϖ f t hev))).toRingHom
    (fun _ _ h => Subtype.ext h)
    (algFiberProd_module_finite _ _
      (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t hev)
      (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t hev))
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).toRingHom
    (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev).toRingEquiv
    (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t).toRingEquiv
    (chartPreimageAnEquivProd_comp_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hev)

private lemma clusterNorm_surj_an_odd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (hodd : Odd t.1.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    Function.Surjective (Spec.map (CommRingCat.ofHom
      (R := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
        ⊗[normRingOfIntegers L] residueAlgCl L)
      (S := chartPreimageRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t)))
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).toRingHom)).base := by
  intro _ _
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  exact specMap_surjective_of_factor_subalg
    (hS := (rfl : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t))
    (Subalgebra.val (AlgFiberProd (evAnOddParent ϖ hϖ f t hodd)
      (evAnOddChild ϖ hϖ f t hodd))).toRingHom
    (fun _ _ h => Subtype.ext h)
    (algFiberProd_module_finite _ _
      (evAnOddParent_surjective ϖ hϖ f t hodd)
      (evAnOddChild_surjective ϖ hϖ f t hodd))
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).toRingHom
    (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).toRingEquiv
    (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t).toRingEquiv
    (chartPreimageAnEquivProd_comp_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hodd)

lemma clusterNorm_surj (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    Surjective (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  refine ⟨fun x => ?_⟩
  obtain ⟨i, P, hP⟩ := specChartX₀_jointly_surjective (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 x
  subst hP
  rcases i with ⟨⟨⟩⟩ | s | t
  · let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    exact exists_preimage_of_specMap_surjective
      (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩))
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)).toRingHom
      (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩))
      (chartPreimageIso_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩))
      (specMap_surjective_of_bijective_subalg
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩))
        (chartPreimageRingHom_bijective_inf_sm (p := p) ϖ hϖ c f hp hc S heven_d
          hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩) (Or.inl rfl))) P
  · let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    exact exists_preimage_of_specMap_surjective
      (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))).toRingHom
      (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
      (chartPreimageIso_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
      (specMap_surjective_of_bijective_subalg
        (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
        (chartPreimageRingHom_bijective_inf_sm (p := p) ϖ hϖ c f hp hc S heven_d
          hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)) (Or.inr ⟨s, rfl⟩))) P
  · let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    refine exists_preimage_of_specMap_surjective
      (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)))
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).toRingHom
      (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)))
      (chartPreimageIso_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)))
      ?_ P
    by_cases hev : Even t.1.1.card
    · exact clusterNorm_surj_an_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hev
    · exact clusterNorm_surj_an_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t
        (Nat.not_even_iff_odd.mp hev)

/-! ## Section 2: Isomorphism Over Smooth Points (`clusterNorm_smooth_iso`) -/

/-- Helper: if `clusterNorm` is an iso over an open neighborhood `ι : U ⟶ X₀` of `x`, then `x` has a
unique preimage and `clusterNorm.stalkMap` is an isomorphism there. -/
private lemma smooth_iso_of_open_pullback_iso (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    {U : Scheme.{u}} (ι : U ⟶ specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2))
    [IsOpenImmersion ι] (u : U)
    (hiso : IsIso (pullback.snd (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) ι)) :
    (∃! q : Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme,
      (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q.1).base q.2 = ι.base u) ∧
    ∀ q : Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme,
      (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q.1).base q.2 = ι.base u →
      IsIso ((clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).stalkMap
        ((Sigma.ι (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme) q.1).base q.2)) := by
  let ν := clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  have _ : IsIso (pullback.snd ν ι) := hiso
  let w : (pullback ν ι : Scheme.{u}) := (inv (pullback.snd ν ι)).base u
  have hw_snd : (pullback.snd ν ι).base w = u := by
    dsimp only [w]; rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  let p₀ := (pullback.fst ν ι).base w
  let q₀ := (sigmaMk (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme)).symm p₀
  have hq₀_mk : (Sigma.ι (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme) q₀.1).base q₀.2 = p₀ := by
    rw [← sigmaMk_mk]; exact (sigmaMk _).apply_symm_apply p₀
  have huniq : ∀ q : Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme,
      (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q.1).base q.2 = ι.base u →
      q = q₀ := fun q hq => by
    have hνq : ν.base ((Sigma.ι (fun v => (clusterCompCurve ϖ hϖ f hp v).toScheme) q.1).base q.2) = ι.base u := by
      rw [← Scheme.Hom.comp_apply, sigma_ι_clusterNorm]; exact hq
    obtain ⟨w', hw'1, hw'2⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback ν ι) _ u hνq
    have hw'_eq : w' = w := by
      have h := congrArg (inv (pullback.snd ν ι)).base (hw'2.trans hw_snd.symm)
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at h
      exact h
    apply (sigmaMk (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme)).injective
    rw [sigmaMk_mk, ← hw'1, hw'_eq]
    exact ((sigmaMk (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme)).apply_symm_apply p₀).symm
  have hq₀_eq : (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q₀.1).base q₀.2 = ι.base u := by
    rw [← sigma_ι_clusterNorm, Scheme.Hom.comp_apply, hq₀_mk]
    dsimp only [p₀]; rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hw_snd]
  refine ⟨⟨q₀, hq₀_eq, huniq⟩, fun q hq => ?_⟩
  rw [huniq q hq, hq₀_mk]
  exact isIso_stalkMap_of_open_pullback_iso ν ι w

private lemma clusterNodeIso_inl_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t0 : ProperCluster L f) (ht0 : t0.1 ≠ polyRootSetIn L f) (hodd : Odd t0.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, ht0⟩
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (Sum.inl ⟨t0, ht0, hodd⟩)).1 =
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base
        ((Spec.map (CommRingCat.ofHom
          (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).toRingEquiv.toRingHom)).base
          ⟨nodeIdeal1 (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd),
            (nodeIdeal1_isMaximal (evAnOddParent ϖ hϖ f t hodd) (evAnOddChild ϖ hϖ f t hodd)).isPrime⟩) := rfl

private lemma clusterNodeIso_inr_eq (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t0 : ProperCluster L f) (ht0 : t0.1 ≠ polyRootSetIn L f) (hev : Even t0.1.card) (b : Bool) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, ht0⟩
    let _ : Algebra (residueAlgCl L)
        (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (Sum.inr (⟨t0, ht0, hev⟩, b))).1 =
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base
        ((Spec.map (CommRingCat.ofHom
          (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev).toRingEquiv.toRingHom)).base
          ⟨nodeIdeal2 (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild ϖ hϖ f t hev) b,
            (nodeIdeal2_isMaximal (evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev) (evAnEvenChild ϖ hϖ f t hev)
              (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t hev)
              (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t hev) b).isPrime⟩) := rfl

private lemma clusterNorm_smooth_iso_an_even (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t0 : ProperCluster L f) (ht0 : t0.1 ≠ polyRootSetIn L f) (hev : Even t0.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, ht0⟩
    ∀ (P : Spec (.of (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
        ⊗[normRingOfIntegers L] residueAlgCl L))),
      (∀ e : ClusterEdge L f,
        (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base P ≠
        (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1) →
      (∃! q : Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme,
        (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q.1).base q.2 =
          (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base P) ∧
      ∀ q : Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme,
        (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q.1).base q.2 =
          (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base P →
        IsIso ((clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).stalkMap
          ((Sigma.ι (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme) q.1).base q.2)) := by
  intro _ t P hnot_node
  let R_t := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
    ⊗[normRingOfIntegers L] residueAlgCl L
  let _ : Algebra (residueAlgCl L) R_t := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
  let π₁ := evAnEvenParent (p := p) ϖ hϖ c f hp hc S heven_d t hev
  let π₂ := evAnEvenChild ϖ hϖ f t hev
  let hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := rfl
  let eA := (coverChartAnEvenEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hev).toRingEquiv
  let eB := (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t).toRingEquiv
  let Qnode : Bool → PrimeSpectrum (AlgFiberProd π₁ π₂) :=
    fun b => ⟨nodeIdeal2 π₁ π₂ b,
      (nodeIdeal2_isMaximal π₁ π₂ (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t hev)
        (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t hev) b).isPrime⟩
  let φt : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
        ⊗[normRingOfIntegers L] residueAlgCl L) →+* chartPreimageRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) :=
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).toRingHom
  have hres : ∃ (U : Scheme.{u})
      (ιU : U ⟶ specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2))
      (_ : IsOpenImmersion ιU) (u : U),
      ιU.base u = (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base P ∧
      IsIso (pullback.snd (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) ιU) := by
    refine exists_open_nhd_pullback_iso_of_subalg_avoid_nodes (J := Bool) (hS := hS)
      (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)))
      φt
      (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)))
      ?_ (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom (fun _ _ h => Subtype.ext h) eA eB ?_ P Qnode ?_ ?_
    · exact chartPreimageIso_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
    · exact chartPreimageAnEquivProd_comp_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hev
    · exact fun b h => hnot_node (Sum.inr (⟨t0, ht0, hev⟩, b))
        (h.trans (clusterNodeIso_inr_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 ht0 hev b).symm)
    · exact exists_away_mul_of_ne_node2 π₁ π₂
        (evAnEvenParent_surjective (p := p) ϖ hϖ c f hp hc S heven_d t hev)
        (evAnEvenChild_surjective (p := p) ϖ hϖ f hp t hev)
  obtain ⟨U, ι, hι, u, hιu, hiso⟩ := hres
  rw [← hιu]
  exact smooth_iso_of_open_pullback_iso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ι u hiso

private lemma clusterNorm_smooth_iso_an_odd (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (t0 : ProperCluster L f) (ht0 : t0.1 ≠ polyRootSetIn L f) (hodd : Odd t0.1.card) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨t0, ht0⟩
    ∀ (P : Spec (.of (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
        ⊗[normRingOfIntegers L] residueAlgCl L))),
      (∀ e : ClusterEdge L f,
        (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base P ≠
        (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1) →
      (∃! q : Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme,
        (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q.1).base q.2 =
          (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base P) ∧
      ∀ q : Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme,
        (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q.1).base q.2 =
          (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base P →
        IsIso ((clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).stalkMap
          ((Sigma.ι (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme) q.1).base q.2)) := by
  intro _ t P hnot_node
  let R_t := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
    ⊗[normRingOfIntegers L] residueAlgCl L
  let _ : Algebra (residueAlgCl L) R_t := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (residueAlgCl L)
      (coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
  let π₁ := evAnOddParent ϖ hϖ f t hodd
  let π₂ := evAnOddChild ϖ hϖ f t hodd
  let hS : coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)) =
      coverRingAn (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_splits t := rfl
  let eA := (coverChartAnOddEquiv (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_splits t hodd).toRingEquiv
  let eB := (chartPreimageAnEquivProd (p := p) ϖ hϖ f hp hR2 t).toRingEquiv
  let Qnode : Unit → PrimeSpectrum (AlgFiberProd π₁ π₂) :=
    fun _ => ⟨nodeIdeal1 π₁ π₂, (nodeIdeal1_isMaximal π₁ π₂).isPrime⟩
  let φt : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
        ⊗[normRingOfIntegers L] residueAlgCl L) →+* chartPreimageRing ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) :=
    (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).toRingHom
  have hres : ∃ (U : Scheme.{u})
      (ιU : U ⟶ specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2))
      (_ : IsOpenImmersion ιU) (u : U),
      ιU.base u = (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))).base P ∧
      IsIso (pullback.snd (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) ιU) := by
    refine exists_open_nhd_pullback_iso_of_subalg_avoid_nodes (J := Unit) (hS := hS)
      (clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)))
      φt
      (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t)))
      ?_ (Subalgebra.val (AlgFiberProd π₁ π₂)).toRingHom (fun _ _ h => Subtype.ext h) eA eB ?_ P Qnode ?_ ?_
    · exact chartPreimageIso_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inr t))
    · exact chartPreimageAnEquivProd_comp_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t hodd
    · exact fun _ h => hnot_node (Sum.inl ⟨t0, ht0, hodd⟩)
        (h.trans (clusterNodeIso_inl_eq (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 t0 ht0 hodd).symm)
    · exact exists_away_mul_of_ne_node1 π₁ π₂
  obtain ⟨U, ι, hι, u, hιu, hiso⟩ := hres
  rw [← hιu]
  exact smooth_iso_of_open_pullback_iso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ι u hiso

lemma clusterNorm_smooth_iso (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (x : specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2))
    (hnot_node : ∀ e : ClusterEdge L f,
      x ≠ (clusterNodeIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 e).1) :
    (∃! q : Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme,
      (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q.1).base q.2 = x) ∧
    ∀ q : Σ v : ClusterVertex L f, (clusterCompCurve ϖ hϖ f hp v).toScheme,
      (clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 q.1).base q.2 = x →
      IsIso ((clusterNorm (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).stalkMap
        ((Sigma.ι (fun v : ClusterVertex L f => (clusterCompCurve ϖ hϖ f hp v).toScheme) q.1).base q.2)) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  obtain ⟨i, P, hP⟩ := specChartX₀_jointly_surjective (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 x
  have _ := specChartX₀_isOpenImmersion (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
        ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
  subst hP
  rcases i with ⟨⟨⟩⟩ | s | ⟨t0, ht0⟩
  · let φ0 : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)
        ⊗[normRingOfIntegers L] residueAlgCl L) →+* chartPreimageRing ϖ hϖ f hR2 (Sum.inl ⟨()⟩) :=
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)).toRingHom
    exact smooth_iso_of_open_pullback_iso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)) P
      (isIso_of_iso_comp_specMap_bijective
        (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩)) φ0
        (chartPreimageIso_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩))
        (chartPreimageRingHom_bijective_inf_sm (p := p) ϖ hϖ c f hp hc S heven_d
          hf_mon hf_sep hf_even hf_splits hR2 (Sum.inl ⟨()⟩) (Or.inl rfl)))
  · let φs : (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))
        ⊗[normRingOfIntegers L] residueAlgCl L) →+* chartPreimageRing ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) :=
      (chartPreimageRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))).toRingHom
    exact smooth_iso_of_open_pullback_iso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
      (specChartX₀ (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))) P
      (isIso_of_iso_comp_specMap_bijective
        (chartPreimageIso (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s))) φs
        (chartPreimageIso_snd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)))
        (chartPreimageRingHom_bijective_inf_sm (p := p) ϖ hϖ c f hp hc S heven_d
          hf_mon hf_sep hf_even hf_splits hR2 (Sum.inr (Sum.inl s)) (Or.inr ⟨s, rfl⟩)))
  · by_cases hev : Even t0.1.card
    · exact clusterNorm_smooth_iso_an_even (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        t0 ht0 hev P hnot_node
    · exact clusterNorm_smooth_iso_an_odd (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
        t0 ht0 (Nat.not_even_iff_odd.mp hev) P hnot_node

end SpecialFibreNormSmooth

end SimplyBranched.Conductors.DDMM
