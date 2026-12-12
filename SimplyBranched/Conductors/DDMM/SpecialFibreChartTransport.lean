/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreSmoothStalks

/-!
# Abstract Base-Change Chart, Stalk, and Dichotomy Transport Helpers

Provides opaque `SubringGlueData` base-change chart open immersions, `PrimeSpectrum` / `Spec.map`
transport lemmas, and `IsNodalPoint` / `IsSmoothPoint` dichotomy bridges for `QuadExt` and
`AlgFiberProd` affine charts. Re-exported publicly by `SpecialFibreNodalPts.lean`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreChartTransport

/-! ## Section 0: Abstract Base-Change Chart, Stalk, and Dichotomy Helpers -/

lemma mem_sup_left_subalg {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S T : Subalgebra R A} {x : A} (hx : x ∈ S) : x ∈ S ⊔ T :=
  (le_sup_left : S ≤ S ⊔ T) hx

lemma mem_sup_right_subalg {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S T : Subalgebra R A} {x : A} (hx : x ∈ T) : x ∈ S ⊔ T :=
  (le_sup_right : T ≤ S ⊔ T) hx

lemma hyperellipticInfPoly_one {k : Type u} [Field k] :
    hyperellipticInfPoly (1 : k[X]) = 1 := by
  ext n; rw [hyperellipticInfPoly_coeff]; cases n <;> simp [halfDegCeil, Polynomial.coeff_one]

lemma quadExtEvalTwo_mk_zero_eq_zero {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (π : A →ₐ[k] k) {h : A} (a : kˣ) (ha : a.1 ^ 2 = π h) {x : A} (hx : π x = 0) :
    quadExtEvalTwo π a ha ⟨x, 0⟩ = (0, 0) := by
  ext <;> dsimp [quadExtEvalTwo] <;> simp [hx]

lemma algebraMap_tmul_one_mem_of_map_eq_zero {O k A : Type u}
    [CommRing O] [CommRing k] [Algebra O k] [CommRing A] [Algebra O A]
    (P : PrimeSpectrum (A ⊗[O] k)) {ϖ : O} (hϖ : algebraMap O k ϖ = 0) :
    (algebraMap O A ϖ) ⊗ₜ[O] (1 : k) ∈ P.asIdeal := by
  rw [show algebraMap O A ϖ = ϖ • (1 : A) by rw [Algebra.smul_def, mul_one],
    TensorProduct.smul_tmul, Algebra.smul_def, hϖ, zero_mul, TensorProduct.tmul_zero]
  exact P.asIdeal.zero_mem

lemma tmul_one_mem_comap_nodeIdeal1 {O k A D₁ D₂ : Type u} [CommRing O] [Field k] [Algebra O k]
    [CommRing A] [Algebra O A] [CommRing D₁] [CommRing D₂] [Algebra k D₁] [Algebra k D₂]
    {π₁ : D₁ →ₐ[k] k} {π₂ : D₂ →ₐ[k] k} (e : A ⊗[O] k ≃+* AlgFiberProd π₁ π₂)
    {a : A} (ha : π₁ (e (a ⊗ₜ[O] (1 : k))).1.1 = 0) :
    a ⊗ₜ[O] (1 : k) ∈
      (((Spec.map (CommRingCat.ofHom e.toRingHom)).base
        ⟨nodeIdeal1 π₁ π₂, (nodeIdeal1_isMaximal π₁ π₂).isPrime⟩) : PrimeSpectrum (A ⊗[O] k)).asIdeal :=
  ha

lemma tmul_one_mem_comap_nodeIdeal2 {O k A D₁ D₂ : Type u} [CommRing O] [Field k] [Algebra O k]
    [CommRing A] [Algebra O A] [CommRing D₁] [CommRing D₂] [Algebra k D₁] [Algebra k D₂]
    {π₁ : D₁ →ₐ[k] k × k} {π₂ : D₂ →ₐ[k] k × k}
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂) (b : Bool)
    (e : A ⊗[O] k ≃+* AlgFiberProd π₁ π₂)
    {a : A} (ha : π₁ (e (a ⊗ₜ[O] (1 : k))).1.1 = (0, 0)) :
    a ⊗ₜ[O] (1 : k) ∈
      (((Spec.map (CommRingCat.ofHom e.toRingHom)).base
        ⟨nodeIdeal2 π₁ π₂ b, (nodeIdeal2_isMaximal π₁ π₂ hsurj₁ hsurj₂ b).isPrime⟩) :
        PrimeSpectrum (A ⊗[O] k)).asIdeal := by
  change (if b then RingHom.snd k k else RingHom.fst k k) (π₁ (e (a ⊗ₜ[O] (1 : k))).1.1) = 0
  rw [ha]; cases b <;> rfl

lemma not_mem_prime_of_mul_eq_one {A : Type u} [CommRing A]
    (P : PrimeSpectrum A) {x y : A} (hxy : y * x = 1) (hx : x ∈ P.asIdeal) : False :=
  P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal (hxy ▸ P.asIdeal.mul_mem_left y hx) isUnit_one)

/-- Abstract base-change chart morphism `Spec (D.A i ⊗[R] k) ⟶ D.glued ×_{Spec R} Spec k`. -/
def subringGlueBaseChart {R F k : Type u} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing k] [Algebra R k] (D : SubringGlueData R F) (i : D.J) :
    Spec (.of (D.A i ⊗[R] k)) ⟶
      pullback D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))) :=
  (pullbackSpecIso R (D.A i) k).inv ≫
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))))
      (Spec.map (CommRingCat.ofHom (algebraMap R k))) D.str
      (Spec.map (CommRingCat.ofHom (algebraMap R k)))
      (D.ι i) (𝟙 _) (𝟙 _) (by rw [D.ι_str i, Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp])

lemma subringGlueBaseChart_map_isPullback {R F k : Type u} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing k] [Algebra R k] (D : SubringGlueData R F) (i : D.J) :
    IsPullback
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))))
        (Spec.map (CommRingCat.ofHom (algebraMap R k))))
      (pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))))
        (Spec.map (CommRingCat.ofHom (algebraMap R k))) D.str
        (Spec.map (CommRingCat.ofHom (algebraMap R k)))
        (D.ι i) (𝟙 _) (𝟙 _) (by rw [D.ι_str i, Category.comp_id])
        (by rw [Category.comp_id, Category.id_comp]))
      (D.ι i) (pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R k)))) := by
  have houter : IsPullback
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))))
        (Spec.map (CommRingCat.ofHom (algebraMap R k))))
      (pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))))
        (Spec.map (CommRingCat.ofHom (algebraMap R k))) D.str
        (Spec.map (CommRingCat.ofHom (algebraMap R k)))
        (D.ι i) (𝟙 _) (𝟙 _) (by rw [D.ι_str i, Category.comp_id])
        (by rw [Category.comp_id, Category.id_comp]) ≫
          pullback.snd D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))))
      (D.ι i ≫ D.str) (Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
    rw [pullback.lift_snd, Category.comp_id, D.ι_str i]
    exact IsPullback.of_hasPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))))
      (Spec.map (CommRingCat.ofHom (algebraMap R k)))
  exact houter.of_bot (by rw [pullback.lift_fst])
    (IsPullback.of_hasPullback D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))))

lemma subringGlueBaseChart_isOpenImmersion {R F k : Type u} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing k] [Algebra R k] (D : SubringGlueData R F) (i : D.J) :
    IsOpenImmersion (subringGlueBaseChart (k := k) D i) := by
  dsimp only [subringGlueBaseChart]
  have _ : IsOpenImmersion (D.ι i) := D.toSchemeGlueData.ι_isOpenImmersion i
  have hpb := subringGlueBaseChart_map_isPullback (k := k) D i
  have _ : IsOpenImmersion (pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))))
      (Spec.map (CommRingCat.ofHom (algebraMap R k))) D.str
      (Spec.map (CommRingCat.ofHom (algebraMap R k)))
      (D.ι i) (𝟙 _) (𝟙 _) (by rw [D.ι_str i, Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp])) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb inferInstance
  infer_instance

lemma subringGlueBaseChart_fst {R F k : Type u} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing k] [Algebra R k] (D : SubringGlueData R F) (i : D.J) :
    subringGlueBaseChart (k := k) D i ≫
        pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R)
        (A := D.A i) (B := k))) ≫ D.ι i := by
  dsimp only [subringGlueBaseChart]
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]

lemma subringGlueBaseChart_snd {R F k : Type u} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing k] [Algebra R k] (D : SubringGlueData R F) (i : D.J) :
    subringGlueBaseChart (k := k) D i ≫
        pullback.snd D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R)
        (A := D.A i) (B := k)).toRingHom) := by
  dsimp only [subringGlueBaseChart]
  rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]; rfl

lemma subringGlueBaseChart_jointly_surjective {R F k : Type u} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing k] [Algebra R k] (D : SubringGlueData R F)
    (x : (pullback D.str (Spec.map (CommRingCat.ofHom (algebraMap R k))) : Scheme.{u})) :
    ∃ (i : D.J) (P : Spec (.of (D.A i ⊗[R] k))), (subringGlueBaseChart (k := k) D i).base P = x := by
  obtain ⟨i, y, hy⟩ := D.toSchemeGlueData.ι_jointly_surjective
    ((pullback.fst D.str (Spec.map (CommRingCat.ofHom (algebraMap R k)))).base x)
  obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback
    (subringGlueBaseChart_map_isPullback (k := k) D i) y x hy
  refine ⟨i, (pullbackSpecIso R (D.A i) k).hom.base z, ?_⟩
  have h1 : ((pullbackSpecIso R (D.A i) k).hom ≫ subringGlueBaseChart (k := k) D i).base z =
      (pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R (D.A i))))
        (Spec.map (CommRingCat.ofHom (algebraMap R k))) D.str
        (Spec.map (CommRingCat.ofHom (algebraMap R k)))
        (D.ι i) (𝟙 _) (𝟙 _) (by rw [D.ι_str i, Category.comp_id])
        (by rw [Category.comp_id, Category.id_comp])).base z := by
    congr 1
    dsimp only [subringGlueBaseChart]
    rw [Iso.hom_inv_id_assoc]
  exact h1.trans hz

def subringGlueBaseChartOpenCover {R F k : Type u} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing k] [Algebra R k] (D : SubringGlueData R F) :
    (pullback D.str (Spec.map (CommRingCat.ofHom (algebraMap R k)))).OpenCover where
  I₀ := D.J
  X i := Spec (.of (D.A i ⊗[R] k))
  f i := subringGlueBaseChart (k := k) D i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => subringGlueBaseChart_jointly_surjective (k := k) D x,
      fun i => subringGlueBaseChart_isOpenImmersion (k := k) D i⟩

lemma subringGlue_exists_sup_prime_of_baseChart_eq {R F k : Type u} [CommRing R] [CommRing F]
    [Algebra R F] [CommRing k] [Algebra R k] (D : SubringGlueData R F) {i₁ i₂ : D.J}
    {P₁ : Spec (.of (D.A i₁ ⊗[R] k))} {P₂ : Spec (.of (D.A i₂ ⊗[R] k))}
    (heq : (subringGlueBaseChart (k := k) D i₁).base P₁ =
      (subringGlueBaseChart (k := k) D i₂).base P₂) :
    ∃ P : PrimeSpectrum (D.A i₁ ⊔ D.A i₂ : Subalgebra R F),
      ∀ x : D.A i₁,
        x ⊗ₜ[R] (1 : k) ∈ (P₁ : PrimeSpectrum (D.A i₁ ⊗[R] k)).asIdeal →
        (⟨x.1, mem_sup_left_subalg x.2⟩ : (D.A i₁ ⊔ D.A i₂ : Subalgebra R F)) ∈ P.asIdeal := by
  let Q₁ : Spec (.of (D.A i₁)) :=
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := R) (A := D.A i₁) (B := k)))).base P₁
  let Q₂ : Spec (.of (D.A i₂)) :=
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := R) (A := D.A i₂) (B := k)))).base P₂
  have hι_eq : (D.ι i₁).base Q₁ = (D.ι i₂).base Q₂ := by
    have h1 := congrArg (fun m => m.base P₁) (subringGlueBaseChart_fst (k := k) D i₁)
    have h2 := congrArg (fun m => m.base P₂) (subringGlueBaseChart_fst (k := k) D i₂)
    change (pullback.fst D.str _).base ((subringGlueBaseChart (k := k) D i₁).base P₁) = (D.ι i₁).base Q₁ at h1
    change (pullback.fst D.str _).base ((subringGlueBaseChart (k := k) D i₂).base P₂) = (D.ι i₂).base Q₂ at h2
    rw [← h1, ← h2, heq]
  have hpb : IsPullback (D.toSchemeGlueData.f i₁ i₂)
      (D.toSchemeGlueData.t i₁ i₂ ≫ D.toSchemeGlueData.f i₂ i₁) (D.ι i₁) (D.ι i₂) :=
    ⟨⟨((Category.assoc _ _ _).trans (D.toSchemeGlueData.glue_condition i₁ i₂)).symm⟩,
      ⟨D.toSchemeGlueData.vPullbackConeIsLimit i₁ i₂⟩⟩
  obtain ⟨P, hP, _⟩ := Scheme.exists_preimage_of_isPullback hpb Q₁ Q₂ hι_eq
  refine ⟨P, fun x hx => ?_⟩
  have hP' : ((D.toSchemeGlueData.f i₁ i₂).base P : PrimeSpectrum (D.A i₁)) =
      (Q₁ : PrimeSpectrum (D.A i₁)) := hP
  have hP_ideal := congrArg PrimeSpectrum.asIdeal hP'
  have hx' : x ∈ (Q₁ : PrimeSpectrum (D.A i₁)).asIdeal := hx
  rw [← hP_ideal] at hx'
  exact hx'

lemma prime_asIdeal_eq_of_chart_equiv {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    (φ : Spec (.of R) ⟶ X) [IsOpenImmersion φ] (e : R ≃+* S) {P₁ P₂ : PrimeSpectrum S}
    (h : φ.base ((Spec.map (CommRingCat.ofHom e.toRingHom)).base P₁) =
      φ.base ((Spec.map (CommRingCat.ofHom e.toRingHom)).base P₂)) :
    P₁.asIdeal = P₂.asIdeal :=
  congrArg PrimeSpectrum.asIdeal
    ((PrimeSpectrum.comap_injective_of_surjective _ e.surjective) (φ.isOpenEmbedding.injective h))

/-- Helper: if `e : R ≃+* S` and `P : PrimeSpectrum S`, then `φ : Spec R ⟶ X` composed with
`Spec.map e` has stalk at `P` isomorphic to `Localization.AtPrime P.asIdeal`. -/
lemma stalk_iso_atPrime_of_chart_equiv {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    (φ : Spec (.of R) ⟶ X) [IsOpenImmersion φ] (e : R ≃+* S) (P : PrimeSpectrum S) :
    Nonempty (X.presheaf.stalk (φ.base ((Spec.map (CommRingCat.ofHom e.toRingHom)).base P)) ≃+*
      Localization.AtPrime P.asIdeal) := by
  let Q : PrimeSpectrum R := (Spec.map (CommRingCat.ofHom e.toRingHom)).base P
  have _ : IsIso (φ.stalkMap Q) := inferInstance
  let e1 : X.presheaf.stalk (φ.base Q) ≃+* (Spec (.of R)).presheaf.stalk Q :=
    (asIso (φ.stalkMap Q)).commRingCatIsoToRingEquiv
  let e2 : (Spec (.of R)).presheaf.stalk Q ≃+* Localization.AtPrime Q.asIdeal :=
    (StructureSheaf.stalkIso R Q).symm.toRingEquiv
  have hQ_eq : Q.asIdeal = Ideal.comap e.toRingHom P.asIdeal := rfl
  have hpm : Submonoid.map e.toRingHom.toMonoidHom Q.asIdeal.primeCompl = P.asIdeal.primeCompl := by
    ext s; simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, hQ_eq, Ideal.mem_comap]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hs => ⟨e.symm s, by simpa using hs, e.apply_symm_apply s⟩⟩
  let e3 : Localization.AtPrime Q.asIdeal ≃+* Localization.AtPrime P.asIdeal :=
    IsLocalization.ringEquivOfRingEquiv _ _ e hpm
  exact ⟨(e1.trans e2).trans e3⟩

lemma stalk_iso_atPrime_of_chart_equiv_eq {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    (φ : Spec (.of R) ⟶ X) [IsOpenImmersion φ] (e : R ≃+* S)
    {x : X} {P₀ : Spec (.of R)} {P : PrimeSpectrum S}
    (hP₀ : φ.base P₀ = x) (hP : (Spec.map (CommRingCat.ofHom e.toRingHom)).base P = P₀) :
    Nonempty (X.presheaf.stalk x ≃+* Localization.AtPrime P.asIdeal) := by
  obtain ⟨eStalk⟩ := stalk_iso_atPrime_of_chart_equiv φ e P
  rw [hP, hP₀] at eStalk
  exact ⟨eStalk⟩

lemma specMap_equiv_symm_cancel {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    (P₀ : PrimeSpectrum R) :
    (Spec.map (CommRingCat.ofHom e.toRingHom)).base
      ((Spec.map (CommRingCat.ofHom e.symm.toRingHom)).base P₀) = P₀ := by
  apply PrimeSpectrum.ext
  change Ideal.comap e.toRingHom (Ideal.comap e.symm.toRingHom P₀.asIdeal) = P₀.asIdeal
  ext z; simp

lemma isMaximal_of_isClosed_chart_equiv {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    (φ : Spec (.of R) ⟶ X) [IsOpenImmersion φ] (e : R ≃+* S)
    {x : X} {P₀ : Spec (.of R)} {P : PrimeSpectrum S}
    (hP₀ : φ.base P₀ = x) (hP : (Spec.map (CommRingCat.ofHom e.toRingHom)).base P = P₀)
    (hcl : IsClosed ({x} : Set X)) : P.asIdeal.IsMaximal := by
  rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  have hpre : ((φ.base : PrimeSpectrum R → X) ∘
      ((Spec.map (CommRingCat.ofHom e.toRingHom)).base : PrimeSpectrum S → PrimeSpectrum R)) ⁻¹'
      ({x} : Set X) = ({P} : Set (PrimeSpectrum S)) := by
    ext Q; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
    constructor
    · intro hQ
      have h1 := φ.isOpenEmbedding.injective (hQ.trans hP₀.symm)
      exact (PrimeSpectrum.comap_injective_of_surjective _ e.surjective) (h1.trans hP.symm)
    · rintro rfl; rw [hP, hP₀]
  rw [← hpre]
  exact hcl.preimage (φ.base.hom.continuous.comp
    (Spec.map (CommRingCat.ofHom e.toRingHom)).base.hom.continuous)

lemma isNodalPoint_of_algFiberProd1_chart {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d₁ g₁ d₂ g₂ : k[X]} (hd₁ : d₁ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₁_sep : g₁.Separable)
    (hd₂ : d₂ ≠ 0) (hg₂ : g₂ ≠ 0) (hg₂_sep : g₂.Separable)
    (π₁ : let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁)) := ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁) →ₐ[k] k)
    (π₂ : let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂)) := ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂) →ₐ[k] k)
    {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : Spec (.of R) ⟶ X) [IsOpenImmersion φ]
    (e : R ≃+* AlgFiberProd π₁ π₂) :
    let P : PrimeSpectrum (AlgFiberProd π₁ π₂) := ⟨nodeIdeal1 π₁ π₂, (nodeIdeal1_isMaximal _ _).isPrime⟩
    IsNodalPoint k X (φ.base ((Spec.map (CommRingCat.ofHom e.toRingHom)).base P)) := by
  intro P; obtain ⟨eStalk⟩ := stalk_iso_atPrime_of_chart_equiv φ e P
  exact (algFiberProd1_quadExt_stalk_dichotomy h2 hd₁ hg₁ hg₁_sep hd₂ hg₂ hg₂_sep π₁ π₂ P eStalk).1 rfl

lemma isNodalPoint_of_algFiberProd2_chart {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d₁ g₁ d₂ g₂ : k[X]} (hd₁ : d₁ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₁_sep : g₁.Separable)
    (hd₂ : d₂ ≠ 0) (hg₂ : g₂ ≠ 0) (hg₂_sep : g₂.Separable)
    (π₁ : let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁)) := ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁) →ₐ[k] k × k)
    (π₂ : let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂)) := ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂) →ₐ[k] k × k)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂) (b : Bool)
    {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : Spec (.of R) ⟶ X) [IsOpenImmersion φ]
    (e : R ≃+* AlgFiberProd π₁ π₂) :
    let P : PrimeSpectrum (AlgFiberProd π₁ π₂) := ⟨nodeIdeal2 π₁ π₂ b, (nodeIdeal2_isMaximal _ _ hsurj₁ hsurj₂ b).isPrime⟩
    IsNodalPoint k X (φ.base ((Spec.map (CommRingCat.ofHom e.toRingHom)).base P)) := by
  intro P; obtain ⟨eStalk⟩ := stalk_iso_atPrime_of_chart_equiv φ e P
  exact (algFiberProd2_quadExt_stalk_dichotomy h2 hd₁ hg₁ hg₁_sep hd₂ hg₂ hg₂_sep π₁ π₂ hsurj₁ hsurj₂ P eStalk).1 b rfl

lemma point_dichotomy_of_quadExt_chart {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d g : k[X]} (hd : d ≠ 0) (hg : g ≠ 0) (hg_sep : g.Separable)
    {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : Spec (.of R) ⟶ X) [IsOpenImmersion φ]
    (e : R ≃+* QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g))
    {x : X} {P₀ : Spec (.of R)} (hP₀ : φ.base P₀ = x) :
    ¬ IsNodalPoint k X x ∧ (IsClosed ({x} : Set X) → IsSmoothPoint k X x) := by
  let P : PrimeSpectrum _ := (Spec.map (CommRingCat.ofHom e.symm.toRingHom)).base P₀
  have hP : (Spec.map (CommRingCat.ofHom e.toRingHom)).base P = P₀ := specMap_equiv_symm_cancel e P₀
  obtain ⟨eStalk⟩ := stalk_iso_atPrime_of_chart_equiv_eq φ e hP₀ hP
  have hdic := stalk_not_nodal_and_smooth_of_quadExt_loc h2 hd hg hg_sep P.asIdeal Iff.rfl eStalk
  exact ⟨hdic.1, fun hcl => hdic.2 (isMaximal_of_isClosed_chart_equiv φ e hP₀ hP hcl)⟩

lemma point_dichotomy_of_algFiberProd1_chart {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d₁ g₁ d₂ g₂ : k[X]} (hd₁ : d₁ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₁_sep : g₁.Separable)
    (hd₂ : d₂ ≠ 0) (hg₂ : g₂ ≠ 0) (hg₂_sep : g₂.Separable)
    (π₁ : let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁)) := ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁) →ₐ[k] k)
    (π₂ : let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂)) := ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂) →ₐ[k] k)
    {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : Spec (.of R) ⟶ X) [IsOpenImmersion φ]
    (e : R ≃+* AlgFiberProd π₁ π₂) {x : X} {P₀ : Spec (.of R)} (hP₀ : φ.base P₀ = x)
    (hne : x ≠ φ.base ((Spec.map (CommRingCat.ofHom e.toRingHom)).base
      ⟨nodeIdeal1 π₁ π₂, (nodeIdeal1_isMaximal _ _).isPrime⟩)) :
    ¬ IsNodalPoint k X x ∧ (IsClosed ({x} : Set X) → IsSmoothPoint k X x) := by
  let P : PrimeSpectrum _ := (Spec.map (CommRingCat.ofHom e.symm.toRingHom)).base P₀
  have hP : (Spec.map (CommRingCat.ofHom e.toRingHom)).base P = P₀ := specMap_equiv_symm_cancel e P₀
  obtain ⟨eStalk⟩ := stalk_iso_atPrime_of_chart_equiv_eq φ e hP₀ hP
  have hne1 : P.asIdeal ≠ nodeIdeal1 π₁ π₂ := fun heq =>
    hne (by rw [← hP₀, ← hP]; congr 1; congr 1; exact PrimeSpectrum.ext heq)
  have hdic := (algFiberProd1_quadExt_stalk_dichotomy h2 hd₁ hg₁ hg₁_sep hd₂ hg₂ hg₂_sep π₁ π₂ P eStalk).2 hne1
  exact ⟨hdic.1, fun hcl => hdic.2 (isMaximal_of_isClosed_chart_equiv φ e hP₀ hP hcl)⟩

lemma point_dichotomy_of_algFiberProd2_chart {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {d₁ g₁ d₂ g₂ : k[X]} (hd₁ : d₁ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₁_sep : g₁.Separable)
    (hd₂ : d₂ ≠ 0) (hg₂ : g₂ ≠ 0) (hg₂_sep : g₂.Separable)
    (π₁ : let _ : Algebra k (Localization.Away d₁) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁)) := ((algebraMap (Localization.Away d₁) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₁) (algebraMap k[X] _ g₁) →ₐ[k] k × k)
    (π₂ : let _ : Algebra k (Localization.Away d₂) := ((algebraMap k[X] _).comp Polynomial.C).toAlgebra
          let _ : Algebra k (QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂)) := ((algebraMap (Localization.Away d₂) _).comp (algebraMap k _)).toAlgebra
          QuadExt (Localization.Away d₂) (algebraMap k[X] _ g₂) →ₐ[k] k × k)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : Spec (.of R) ⟶ X) [IsOpenImmersion φ]
    (e : R ≃+* AlgFiberProd π₁ π₂) {x : X} {P₀ : Spec (.of R)} (hP₀ : φ.base P₀ = x)
    (hne : ∀ b : Bool, x ≠ φ.base ((Spec.map (CommRingCat.ofHom e.toRingHom)).base
      ⟨nodeIdeal2 π₁ π₂ b, (nodeIdeal2_isMaximal _ _ hsurj₁ hsurj₂ b).isPrime⟩)) :
    ¬ IsNodalPoint k X x ∧ (IsClosed ({x} : Set X) → IsSmoothPoint k X x) := by
  let P : PrimeSpectrum _ := (Spec.map (CommRingCat.ofHom e.symm.toRingHom)).base P₀
  have hP : (Spec.map (CommRingCat.ofHom e.toRingHom)).base P = P₀ := specMap_equiv_symm_cancel e P₀
  obtain ⟨eStalk⟩ := stalk_iso_atPrime_of_chart_equiv_eq φ e hP₀ hP
  have hne_b : ∀ b : Bool, P.asIdeal ≠ nodeIdeal2 π₁ π₂ b := fun b heq =>
    hne b (by rw [← hP₀, ← hP]; congr 1; congr 1; exact PrimeSpectrum.ext heq)
  have hdic := (algFiberProd2_quadExt_stalk_dichotomy h2 hd₁ hg₁ hg₁_sep hd₂ hg₂ hg₂_sep
    π₁ π₂ hsurj₁ hsurj₂ P eStalk).2 (hne_b false) (hne_b true)
  exact ⟨hdic.1, fun hcl => hdic.2 (isMaximal_of_isClosed_chart_equiv φ e hP₀ hP hcl)⟩


end SpecialFibreChartTransport

end SimplyBranched.Conductors.DDMM
