/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterChartRings
public import SimplyBranched.Conductors.DDMM.HyperellipticInfChart

/-!
# Two-Chart Subring Gluing of `ℙ¹_F`

Provides a clean `SubringGlueData`-presentation of `ℙ¹_F` inside `RatFunc F` for any field `F`:
1. Reusable dominance, irreducibility, & affine basic-open cover helpers
   (`isDominant_specMap_of_injective`, `isDominant_of_openImmersion_irreducible`,
   `irreducibleSpace_of_isOpenEmbedding`, `specOpenCoverOfLocalizations`).
2. `p1GlueData F : SubringGlueData F (RatFunc F)` gluing `F[x]` and `F[x⁻¹]` along `F[x, x⁻¹]`.
3. `p1GlueIsoProjectiveLine F : (p1GlueData F).glued ≅ (projectiveLine F).toScheme` over `Spec F`,
   matching `A1SpecIso F` on the `x`-chart!
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField TensorProduct

universe u

section DominantAndCovers

/-- `Spec.map φ` is dominant for any injective ring hom `φ : A →+* B` between integral domains. -/
lemma isDominant_specMap_of_injective {A B : Type u} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] (φ : A →+* B) (hφ : Function.Injective φ) :
    IsDominant (Spec.map (CommRingCat.ofHom φ)) := by
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range]
  have hbot_mem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈
      Set.range (Spec.map (CommRingCat.ofHom φ)).base := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap φ ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot φ).mp hφ
  have hcl_bot : closure ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum A)) = Set.univ := by
    rw [PrimeSpectrum.closure_singleton]
    ext p; simp
  exact Set.eq_univ_of_univ_subset (hcl_bot ▸ closure_mono (Set.singleton_subset_iff.mpr hbot_mem))

/-- Any open immersion from a nonempty scheme into an irreducible scheme is dominant. -/
lemma isDominant_of_openImmersion_irreducible {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] [Nonempty X] [IrreducibleSpace Y] : IsDominant f := by
  refine ⟨?_⟩
  have hopen : IsOpen (Set.range f.base) := f.isOpenEmbedding.isOpen_range
  have hne : (Set.range f.base).Nonempty := Set.range_nonempty f.base
  exact hopen.dense hne

/-- Any nonempty topological space with an open embedding into an irreducible space is irreducible. -/
lemma irreducibleSpace_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IrreducibleSpace Y] {f : X → Y} (hf : Topology.IsOpenEmbedding f) [Nonempty X] :
    IrreducibleSpace X where
  isPreirreducible_univ U V hU hV hUne hVne := by
    obtain ⟨u0, _, hu0⟩ := hUne
    obtain ⟨v0, _, hv0⟩ := hVne
    obtain ⟨_, _, ⟨u, hu, rfl⟩, ⟨v, hv, hfv⟩⟩ :=
      PreirreducibleSpace.isPreirreducible_univ (f '' U) (f '' V)
        (hf.isOpenMap U hU) (hf.isOpenMap V hV)
        ⟨f u0, trivial, u0, hu0, rfl⟩ ⟨f v0, trivial, v0, hv0, rfl⟩
    exact ⟨u, trivial, hu, hf.injective hfv ▸ hv⟩
  toNonempty := inferInstance

/-- Build an `OpenCover` of `Spec A` from a family of principal localizations `B i = A[h i⁻¹]`
whose nonvanishing loci cover `PrimeSpectrum A`. -/
def specOpenCoverOfLocalizations {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    {A : Subalgebra R F} {ι : Type u} (B : ι → Subalgebra R F) (hAB : ∀ i, A ≤ B i)
    (h : ι → A)
    (hloc : ∀ i, let _ : Algebra A (B i) := (Subalgebra.inclusion (hAB i)).toAlgebra
      IsLocalization.Away (h i) (B i))
    (hcov : ∀ P : PrimeSpectrum A, ∃ i : ι, h i ∉ P.asIdeal) :
    (Spec (.of A)).OpenCover where
  I₀ := ι
  X i := Spec (.of (B i))
  f i := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hAB i)))
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun P => ?_, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := hcov P
      let _ : Algebra A (B i) := (Subalgebra.inclusion (hAB i)).toAlgebra
      have _ := hloc i
      have hmem : P ∈ (PrimeSpectrum.basicOpen (h i) : Set (PrimeSpectrum A)) := hi
      rw [← PrimeSpectrum.localization_away_comap_range (B i) (h i)] at hmem
      obtain ⟨Q, hQ⟩ := hmem
      exact ⟨i, Q, hQ⟩
    · let _ : Algebra A (B i) := (Subalgebra.inclusion (hAB i)).toAlgebra
      have _ := hloc i
      exact IsOpenImmersion.of_isLocalization (h i)

/-- Equality of `appLE` along equal scheme morphisms. -/
lemma appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst hfg; rfl

/-- Restriction `U.ι.appLE U ⊤` coincides with `U.topIso.inv`. -/
lemma opens_ι_appLE_eq_topIso_inv {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
  erw [Scheme.ofRestrict_appLE]
  change X.presheaf.map _ = X.presheaf.map _
  congr 1

/-- Pullback of sections along `g ≫ U.ι` factors through `U.topIso.inv ≫ g.appTop`. -/
lemma comp_opens_ι_appLE {X Y : Scheme.{u}} (U : X.Opens) (g : Y ⟶ U.toScheme)
    (h : ⊤ ≤ (g ≫ U.ι) ⁻¹ᵁ U) :
    (g ≫ U.ι).appLE U ⊤ h = U.topIso.inv ≫ g.appTop := by
  have h1 := opens_ι_appLE_eq_topIso_inv U
  have h2 : g.appTop = g.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) :=
    (Scheme.Hom.appLE_eq_app g (U := ⊤)).symm
  rw [← h1, h2, Scheme.Hom.appLE_comp_appLE]

/-- `U.ι.appTop ≫ U.topIso.hom` is restriction from `⊤` to `U`. -/
private lemma opens_ι_appTop_comp_topIso_hom {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top).op := by
  have h1 := opens_ι_appLE_eq_topIso_inv U
  have h2 : U.ι.appTop =
      X.presheaf.map (homOfLE le_top).op ≫ U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
    rw [Scheme.Hom.map_appLE]
    exact (Scheme.Hom.appLE_eq_app U.ι (U := ⊤)).symm
  rw [h2, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end DominantAndCovers

section P1SubringGlue

variable (F : Type u) [Field F]

/-- Polynomial subalgebra `F[x] ≤ RatFunc F`. -/
def p1A1Ring : Subalgebra F (RatFunc F) := Algebra.adjoin F {ratX F}

/-- Polynomial subalgebra `F[x⁻¹] ≤ RatFunc F`. -/
def p1InfRing : Subalgebra F (RatFunc F) := Algebra.adjoin F {(ratX F)⁻¹}

lemma ratX_ne_zero : ratX F ≠ 0 := by
  intro h
  have h1 : algebraMap (Polynomial F) (RatFunc F) Polynomial.X =
      algebraMap (Polynomial F) (RatFunc F) 0 := by
    rw [map_zero]; exact h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial F) (RatFunc F) h1)

/-- Canonical `F`-algebra equivalence `F[X] ≃ₐ[F] p1A1Ring F`. -/
def polyEquivP1A1Ring : Polynomial F ≃ₐ[F] p1A1Ring F := by
  let φ : Polynomial F →ₐ[F] p1A1Ring F :=
    Polynomial.aeval (⟨ratX F, Algebra.subset_adjoin (Set.mem_singleton _)⟩ : p1A1Ring F)
  have hinj : Function.Injective φ := fun p q hpq => by
    have h1 : Polynomial.aeval (ratX F) p = Polynomial.aeval (ratX F) q := by
      have h := congrArg (Subalgebra.val (p1A1Ring F)) hpq
      dsimp only [φ] at h
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h
      exact h
    have h2 : algebraMap (Polynomial F) (RatFunc F) p =
        algebraMap (Polynomial F) (RatFunc F) q := by
      have haev : ∀ r : Polynomial F,
          Polynomial.aeval (ratX F) r = algebraMap (Polynomial F) (RatFunc F) r := by
        intro r; induction r using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]; rfl
      rw [← haev p, ← haev q]; exact h1
    exact IsFractionRing.injective (Polynomial F) (RatFunc F) h2
  have hsurj : Function.Surjective φ := by
    intro y
    suffices h : ∀ z : RatFunc F, z ∈ p1A1Ring F → ∃ p : Polynomial F, (φ p : RatFunc F) = z by
      obtain ⟨p, hp⟩ := h y.1 y.2; exact ⟨p, Subtype.ext hp⟩
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro a ha; rw [Set.mem_singleton_iff.mp ha]
      exact ⟨Polynomial.X, by simp [φ]⟩
    · intro c; exact ⟨Polynomial.C c, by simp [φ]⟩
    · rintro a b _ _ ⟨p, hp⟩ ⟨q, hq⟩
      exact ⟨p + q, by rw [map_add, Subalgebra.coe_add, hp, hq]⟩
    · rintro a b _ _ ⟨p, hp⟩ ⟨q, hq⟩
      exact ⟨p * q, by rw [map_mul, Subalgebra.coe_mul, hp, hq]⟩
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

lemma polyEquivP1A1Ring_X : (polyEquivP1A1Ring F Polynomial.X : RatFunc F) = ratX F := by
  change ((Polynomial.aeval
    (⟨ratX F, Algebra.subset_adjoin (Set.mem_singleton _)⟩ : p1A1Ring F)
    Polynomial.X : p1A1Ring F) : RatFunc F) = ratX F
  rw [Polynomial.aeval_X]

/-- Canonical `F`-algebra equivalence `F[u] ≃ₐ[F] p1InfRing F` sending `u ↦ x⁻¹`. -/
def polyEquivP1InfRing : Polynomial F ≃ₐ[F] p1InfRing F := by
  let φ : Polynomial F →ₐ[F] p1InfRing F :=
    Polynomial.aeval (⟨(ratX F)⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩ : p1InfRing F)
  have hinj : Function.Injective φ := fun p q hpq => by
    have hsub : Polynomial.aeval ((ratX F)⁻¹) (p - q) = 0 := by
      have h := congrArg (Subalgebra.val (p1InfRing F)) hpq
      dsimp only [φ] at h
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h
      rw [map_sub, sub_eq_zero]
      exact h
    by_contra hne
    let r := p - q
    have hr0 : r ≠ 0 := sub_ne_zero.mpr hne
    let d := r.natDegree
    have hrev0 : Polynomial.aeval (ratX F) r.reverse = 0 := by
      have h1 : (ratX F) ^ d * Polynomial.aeval ((ratX F)⁻¹) r =
          Polynomial.aeval (ratX F) r.reverse := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def]
        have hdeg : r.reverse.natDegree ≤ d := Polynomial.reverse_natDegree_le r
        rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum,
          Polynomial.eval₂_eq_sum_range' (hn := Nat.lt_succ_of_le hdeg),
          ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [Nat.add_sub_cancel]
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le hi_le, inv_pow]
        have hpow : (ratX F) ^ d * ((ratX F) ^ (d - i))⁻¹ = (ratX F) ^ i := by
          have hd_eq : (ratX F) ^ d = (ratX F) ^ i * (ratX F) ^ (d - i) := by
            rw [← pow_add, show i + (d - i) = d by omega]
          rw [hd_eq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ratX_ne_zero F)), mul_one]
        calc (ratX F) ^ d * (algebraMap F (RatFunc F) (r.coeff (d - i)) * ((ratX F) ^ (d - i))⁻¹)
            = algebraMap F (RatFunc F) (r.coeff (d - i)) *
                ((ratX F) ^ d * ((ratX F) ^ (d - i))⁻¹) := by ring
          _ = algebraMap F (RatFunc F) (r.coeff (d - i)) * (ratX F) ^ i := by rw [hpow]
      rw [hsub, mul_zero] at h1; exact h1.symm
    have hrev_eq0 : r.reverse = 0 := by
      have haev : Polynomial.aeval (ratX F) r.reverse =
          algebraMap (Polynomial F) (RatFunc F) r.reverse := by
        induction r.reverse using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]; rfl
      rw [haev] at hrev0
      exact IsFractionRing.injective (Polynomial F) (RatFunc F) (hrev0.trans (map_zero _).symm)
    have hlead : r.reverse.coeff 0 = r.leadingCoeff := Polynomial.coeff_zero_reverse r
    rw [hrev_eq0, Polynomial.coeff_zero] at hlead
    exact hr0 (Polynomial.leadingCoeff_eq_zero.mp hlead.symm)
  have hsurj : Function.Surjective φ := by
    intro y
    suffices h : ∀ z : RatFunc F, z ∈ p1InfRing F → ∃ p : Polynomial F, (φ p : RatFunc F) = z by
      obtain ⟨p, hp⟩ := h y.1 y.2; exact ⟨p, Subtype.ext hp⟩
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact ⟨Polynomial.X, by simp [φ]⟩
    · intro c; exact ⟨Polynomial.C c, by simp [φ]⟩
    · rintro a b _ _ ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p + q, by rw [map_add, Subalgebra.coe_add, hp, hq]⟩
    · rintro a b _ _ ⟨p, hp⟩ ⟨q, hq⟩; exact ⟨p * q, by rw [map_mul, Subalgebra.coe_mul, hp, hq]⟩
  exact AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

lemma polyEquivP1InfRing_X : (polyEquivP1InfRing F Polynomial.X : RatFunc F) = (ratX F)⁻¹ := by
  change ((Polynomial.aeval
    (⟨(ratX F)⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩ : p1InfRing F)
    Polynomial.X : p1InfRing F) : RatFunc F) = (ratX F)⁻¹
  rw [Polynomial.aeval_X]

lemma isLocalization_away_one_sup_self {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    (A : Subalgebra R K) :
    let _ : Algebra A (A ⊔ A : Subalgebra R K) := (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away (1 : A) (A ⊔ A : Subalgebra R K) := by
  let _ : Algebra A (A ⊔ A : Subalgebra R K) := (Subalgebra.inclusion le_sup_left).toAlgebra
  refine (isLocalization_iff (Submonoid.powers (1 : A)) (A ⊔ A : Subalgebra R K)).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, hn⟩
    change IsUnit (algebraMap A (A ⊔ A : Subalgebra R K) y)
    have hy : y = 1 := by rw [← hn]; exact one_pow n
    rw [hy, map_one]
    exact isUnit_one
  · rintro ⟨z, hz⟩
    refine ⟨(⟨z, by rwa [sup_idem] at hz⟩, 1), Subtype.ext ?_⟩
    change z * (1 : K) = z; rw [mul_one]
  · intro x y hxy
    refine ⟨1, ?_⟩
    change (1 : A) * x = (1 : A) * y
    rw [one_mul, one_mul]
    have hval : (x : K) = (y : K) := congrArg (Subtype.val : (A ⊔ A : Subalgebra R K) → K) hxy
    exact Subtype.ext hval

lemma spec_map_algEquiv_comp_symm {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
  exact RingHom.ext fun x => e.apply_symm_apply x

lemma spec_map_algEquiv_symm_comp {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
  exact RingHom.ext fun x => e.symm_apply_apply x

lemma isLocalization_away_adjoin_inv_pair {K : Type u} [Field K] [Algebra F K]
    (x y : K) (hxy : x * y = 1) :
    let A0 : Subalgebra F K := Algebra.adjoin F {x}
    let A1 : Subalgebra F K := Algebra.adjoin F {y}
    let _ : Algebra A0 (A0 ⊔ A1 : Subalgebra F K) := (Subalgebra.inclusion le_sup_left).toAlgebra
    IsLocalization.Away
      (⟨x, Algebra.subset_adjoin (Set.mem_singleton _)⟩ : A0)
      (A0 ⊔ A1 : Subalgebra F K) := by
  let A0 : Subalgebra F K := Algebra.adjoin F {x}
  let A1 : Subalgebra F K := Algebra.adjoin F {y}
  let _ : Algebra A0 (A0 ⊔ A1 : Subalgebra F K) := (Subalgebra.inclusion le_sup_left).toAlgebra
  let d : A0 := ⟨x, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hu : IsUnit (algebraMap A0 (A0 ⊔ A1 : Subalgebra F K) d) :=
    isUnit_iff_exists_inv.mpr
      ⟨⟨y, (le_sup_right : A1 ≤ A0 ⊔ A1) (Algebra.subset_adjoin (Set.mem_singleton _))⟩,
        Subtype.ext hxy⟩
  let S : Subalgebra F K :=
    { carrier := {z : K | ∃ n : ℕ, x ^ n * z ∈ A0}
      mul_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have heq : x ^ (n + m) * (a * b) = (x ^ n * a) * (x ^ m * b) := by rw [pow_add]; ring
        rw [heq]; exact mul_mem hn hm
      one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact one_mem A0⟩
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have heq : x ^ (n + m) * (a + b) =
            x ^ m * (x ^ n * a) + x ^ n * (x ^ m * b) := by rw [pow_add]; ring
        rw [heq]; exact add_mem (mul_mem (pow_mem d.2 m) hn) (mul_mem (pow_mem d.2 n) hm)
      zero_mem' := ⟨0, by rw [mul_zero]; exact zero_mem A0⟩
      algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, one_mul]; exact A0.algebraMap_mem c⟩ }
  have hS : (A0 ⊔ A1 : Subalgebra F K) ≤ S :=
    sup_le (fun _ hx => ⟨0, by rw [pow_zero, one_mul]; exact hx⟩)
      (Algebra.adjoin_le fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨1, by rw [pow_one, hxy]; exact one_mem A0⟩)
  refine (isLocalization_iff (Submonoid.powers d) (A0 ⊔ A1 : Subalgebra F K)).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩; rw [map_pow]; exact hu.pow n
  · intro z
    obtain ⟨n, hn⟩ := hS z.2
    refine ⟨(⟨_, hn⟩, ⟨d ^ n, n, rfl⟩), Subtype.ext ?_⟩
    change z.1 * ((d ^ n : A0) : K) = x ^ n * z.1
    rw [Subalgebra.coe_pow, mul_comm]
  · intro a b hab
    refine ⟨1, ?_⟩
    change (1 : A0) * a = (1 : A0) * b
    rw [one_mul, one_mul]
    have hval : (a : K) = (b : K) := congrArg (Subtype.val : (A0 ⊔ A1 : Subalgebra F K) → K) hab
    exact Subtype.ext hval

/-- Two-chart `SubringGlueData F (RatFunc F)` for `ℙ¹_F`: `false` = `F[x]`, `true` = `F[x⁻¹]`. -/
def p1GlueData : SubringGlueData F (RatFunc F) where
  J := ULift.{u} Bool
  A b := if b.down then p1InfRing F else p1A1Ring F
  loc b₁ b₂ :=
    if h : b₁.down = b₂.down then 1
    else if hb : b₁.down then
      ⟨(ratX F)⁻¹, by rw [ite_eq_left hb]; exact Algebra.subset_adjoin (Set.mem_singleton _)⟩
    else
      ⟨ratX F, by rw [ite_eq_right hb]; exact Algebra.subset_adjoin (Set.mem_singleton _)⟩
  isLoc b₁ b₂ := by
    rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
    · exact isLocalization_away_one_sup_self (p1A1Ring F)
    · exact isLocalization_away_adjoin_inv_pair F (ratX F) (ratX F)⁻¹ (mul_inv_cancel₀ (ratX_ne_zero F))
    · exact isLocalization_away_adjoin_inv_pair F (ratX F)⁻¹ (ratX F) (inv_mul_cancel₀ (ratX_ne_zero F))
    · exact isLocalization_away_one_sup_self (p1InfRing F)

instance p1Glue_irreducible : IrreducibleSpace (p1GlueData F).glued := by
  let D := p1GlueData F
  have _ : IsOpenImmersion (D.ι ⟨false⟩) := D.toSchemeGlueData.ι_isOpenImmersion ⟨false⟩
  have _ : IsOpenImmersion (D.ι ⟨true⟩) := D.toSchemeGlueData.ι_isOpenImmersion ⟨true⟩
  let U0 : (D.glued).Opens := (D.ι ⟨false⟩).opensRange
  let U1 : (D.glued).Opens := (D.ι ⟨true⟩).opensRange
  have hcov : (Set.univ : Set D.glued) = (U0 : Set D.glued) ∪ (U1 : Set D.glued) := by
    ext x; simp only [Set.mem_univ, Set.mem_union, true_iff]
    obtain ⟨⟨_ | _⟩, y, rfl⟩ := D.toSchemeGlueData.ι_jointly_surjective x
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  have h0_irr : IsIrreducible (U0 : Set D.glued) := by
    simpa only [U0, Scheme.Hom.coe_opensRange, Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (Spec (.of (D.A ⟨false⟩)))).image
        (D.ι ⟨false⟩).base (D.ι ⟨false⟩).continuous.continuousOn
  have h1_irr : IsIrreducible (U1 : Set D.glued) := by
    simpa only [U1, Scheme.Hom.coe_opensRange, Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (Spec (.of (D.A ⟨true⟩)))).image
        (D.ι ⟨true⟩).base (D.ι ⟨true⟩).continuous.continuousOn
  have hdense : ∀ (V : Set D.glued), IsOpen V → V.Nonempty → (V ∩ U0).Nonempty :=
    fun V hV ⟨x, hx⟩ => by
    have h01_ne : ((U0 : Set D.glued) ∩ U1).Nonempty := by
      let p : PrimeSpectrum (p1A1Ring F ⊔ p1InfRing F : Subalgebra F (RatFunc F)) :=
        ⟨⊥, Ideal.isPrime_bot⟩
      refine ⟨(D.toSchemeGlueData.f ⟨false⟩ ⟨true⟩ ≫ D.ι ⟨false⟩).base p, ⟨_, rfl⟩, ?_⟩
      rw [← D.toSchemeGlueData.glue_condition ⟨false⟩ ⟨true⟩]
      exact ⟨_, rfl⟩
    by_cases hx0 : x ∈ (U0 : Set D.glued)
    · exact ⟨x, hx, hx0⟩
    · have hx1 : x ∈ (U1 : Set D.glued) :=
        ((Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ x)).resolve_left hx0
      have h1 := h1_irr.2 V U0 hV U0.isOpen ⟨x, hx1, hx⟩ (by
        obtain ⟨y, hy0, hy1⟩ := h01_ne; exact ⟨y, hy1, hy0⟩)
      obtain ⟨z, _, hzV, hz0⟩ := h1; exact ⟨z, hzV, hz0⟩
  exact
    { isPreirreducible_univ := fun U V hU hV hUne hVne => by
        obtain ⟨a, _, haU⟩ := hUne
        obtain ⟨b, _, hbV⟩ := hVne
        obtain ⟨a', ha'U, ha'0⟩ := hdense U hU ⟨a, haU⟩
        obtain ⟨b', hb'V, hb'0⟩ := hdense V hV ⟨b, hbV⟩
        obtain ⟨z, _, hzU, hzV⟩ := h0_irr.2 U V hU hV ⟨a', ha'0, ha'U⟩ ⟨b', hb'0, hb'V⟩
        exact ⟨z, trivial, hzU, hzV⟩
      toNonempty := ⟨(D.ι ⟨false⟩).base ⟨⊥, Ideal.isPrime_bot⟩⟩ }

/-- The two standard charts `A1Open (Spec F)` and `(InfChart (Spec F)).opensRange` cover `ℙ¹_F`. -/
lemma a1Open_sup_infChart_eq_top :
    A1Open (Spec (.of F)) ⊔ (InfChart (Spec (.of F))).opensRange = ⊤ := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  let p := projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of F))
  let 𝒜 := Stacks.SectionsToProjectiveSpace.coordGrading.{u} 1
  let U0P : (projectiveSpaceAtUniverse.{u} 1).Opens := Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
  let U1P : (projectiveSpaceAtUniverse.{u} 1).Opens := Proj.basicOpen 𝒜 (MvPolynomial.X (1 : Fin 2))
  have h0 : A1Open (Spec (.of F)) = p ⁻¹ᵁ U0P := rfl
  have h1 : (InfChart (Spec (.of F))).opensRange = p ⁻¹ᵁ U1P :=
    InfChart_opensRange (Spec (.of F))
  rw [h0, h1, ← Scheme.Hom.preimage_sup]
  refine top_le_iff.mp fun x _ => ?_
  change p.base x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2)) ∨
    p.base x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X (1 : Fin 2))
  by_contra h; push Not at h
  have h0m : MvPolynomial.X (0 : Fin 2) ∈ (p.base x).asHomogeneousIdeal.toIdeal := by
    by_contra hnot; exact h.1 hnot
  have h1m : MvPolynomial.X (1 : Fin 2) ∈ (p.base x).asHomogeneousIdeal.toIdeal := by
    by_contra hnot; exact h.2 hnot
  apply (p.base x).not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn r hr
  have hr_hom : r.IsHomogeneous n := hr
  rw [r.as_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hd_ne : d ≠ 0 := by
    intro h0d; subst h0d
    have hdeg0 : (0 : Fin 2 →₀ ℕ).degree ≠ n := by simp; omega
    exact MvPolynomial.mem_support_iff.mp hd (hr_hom.coeff_eq_zero hdeg0)
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, 0 < d i := by
    by_contra hall; push Not at hall
    exact hd_ne (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hall i))
  have hfac : MvPolynomial.monomial d (r.coeff d) =
      MvPolynomial.X i * MvPolynomial.monomial (d - Finsupp.single i 1) (r.coeff d) := by
    have hd_eq : d = Finsupp.single i 1 + (d - Finsupp.single i 1) := by
      ext j; by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← hd_eq]
  rw [hfac]
  refine Ideal.mul_mem_right _ _ ?_
  fin_cases i
  · exact h0m
  · exact h1m

/-- Affine chart isomorphism `(InfChart (Spec F)).opensRange ≅ Spec F[X]`. -/
def p1InfSpecIso :
    (InfChart (Spec (.of F))).opensRange.toScheme ≅ Spec (.of (Polynomial F)) :=
  (infChart_overlap_transition (K := F)).choose

lemma p1InfSpecIso_hom_over :
    (p1InfSpecIso F).hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) =
      (InfChart (Spec (.of F))).opensRange.ι ≫ (projectiveLine F).str :=
  (infChart_overlap_transition (K := F)).choose_spec.choose_spec.1

lemma p1InfSpecIso_inv_over :
    (p1InfSpecIso F).inv ≫ (InfChart (Spec (.of F))).opensRange.ι ≫ (projectiveLine F).str =
      Spec.map (CommRingCat.ofHom Polynomial.C) := by
  rw [← p1InfSpecIso_hom_over F, Iso.inv_hom_id_assoc]

/-- Chart map `Spec ((p1GlueData F).A b) ⟶ (projectiveLine F).toScheme`. -/
def p1GlueChartMap (b : ULift.{u} Bool) :
    Spec (.of ((p1GlueData F).A b)) ⟶ (projectiveLine F).toScheme :=
  match b with
  | ⟨false⟩ =>
    Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring F).toRingHom) ≫
      (A1SpecIso F).inv ≫ (A1Open (Spec (.of F))).ι
  | ⟨true⟩ =>
    Spec.map (CommRingCat.ofHom (polyEquivP1InfRing F).toRingHom) ≫
      (p1InfSpecIso F).inv ≫ (InfChart (Spec (.of F))).opensRange.ι

set_option backward.isDefEq.respectTransparency false in
lemma p1Glue_overlap_eq :
    (p1GlueData F).toSchemeGlueData.f ⟨false⟩ ⟨true⟩ ≫ p1GlueChartMap F ⟨false⟩ =
      (p1GlueData F).toSchemeGlueData.t ⟨false⟩ ⟨true⟩ ≫
        (p1GlueData F).toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫ p1GlueChartMap F ⟨true⟩ := by
  let D := p1GlueData F
  let R01 : Subalgebra F (RatFunc F) := p1A1Ring F ⊔ p1InfRing F
  let U₀ : (projectiveLine F).toScheme.Opens := A1Open (Spec (.of F))
  let U_inf : (projectiveLine F).toScheme.Opens := (InfChart (Spec (.of F))).opensRange
  let eInf : U_inf.toScheme ≅ Spec (.of (Polynomial F)) := p1InfSpecIso F
  have htr_spec := (infChart_overlap_transition (K := F)).choose_spec.choose_spec
  let s_u : ↑((projectiveLine F).toScheme.presheaf.obj (op U_inf)) :=
    U_inf.topIso.hom (eInf.hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial F))).inv Polynomial.X))
  have hbo0 : U₀ ⊓ U_inf = (projectiveLine F).toScheme.basicOpen (A1Coord F) := htr_spec.2.1
  have hbo1 : U₀ ⊓ U_inf = (projectiveLine F).toScheme.basicOpen s_u := htr_spec.2.2.1
  have hmul1 :
      ((projectiveLine F).toScheme.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U_inf ≤ U₀)).op).hom
          (A1Coord F) *
        ((projectiveLine F).toScheme.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U_inf ≤ U_inf)).op).hom
          s_u = 1 :=
    htr_spec.2.2.2.1
  have haff0 : IsAffineOpen U₀ := IsAffine.of_isIso (A1SpecIso F).hom
  have haff01 : IsAffineOpen (U₀ ⊓ U_inf) := by rw [hbo0]; exact haff0.basicOpen (A1Coord F)
  have hx_mem : ratX F ∈ R01 :=
    (le_sup_left : p1A1Ring F ≤ R01) (Algebra.subset_adjoin (Set.mem_singleton _))
  have hu_mem : (ratX F)⁻¹ ∈ R01 :=
    (le_sup_right : p1InfRing F ≤ R01) (Algebra.subset_adjoin (Set.mem_singleton _))
  let fL0 : D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩) ⟶ U₀.toScheme :=
    D.toSchemeGlueData.f ⟨false⟩ ⟨true⟩ ≫
      Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring F).toRingHom) ≫ (A1SpecIso F).inv
  let fR0 : D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩) ⟶ U_inf.toScheme :=
    D.toSchemeGlueData.t ⟨false⟩ ⟨true⟩ ≫ D.toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫
      Spec.map (CommRingCat.ofHom (polyEquivP1InfRing F).toRingHom) ≫ eInf.inv
  let fL : D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩) ⟶ (projectiveLine F).toScheme :=
    D.toSchemeGlueData.f ⟨false⟩ ⟨true⟩ ≫ p1GlueChartMap F ⟨false⟩
  let fR : D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩) ⟶ (projectiveLine F).toScheme :=
    D.toSchemeGlueData.t ⟨false⟩ ⟨true⟩ ≫ D.toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫ p1GlueChartMap F ⟨true⟩
  have hfL_eq : fL = fL0 ≫ U₀.ι := by
    dsimp only [fL, fL0, U₀, p1GlueChartMap]; simp only [Category.assoc]
  have hfR_eq : fR = fR0 ≫ U_inf.ι := by
    dsimp only [fR, fR0, U_inf, eInf, p1GlueChartMap]; simp only [Category.assoc]
  have hL_U0 : ⊤ ≤ fL ⁻¹ᵁ U₀ := by rw [hfL_eq]; exact fun q _ => (fL0.base q).2
  have hR_Uinf : ⊤ ≤ fR ⁻¹ᵁ U_inf := by rw [hfR_eq]; exact fun q _ => (fR0.base q).2
  have hpullL : fL.appLE U₀ ⊤ hL_U0 (A1Coord F) =
      (Scheme.ΓSpecIso (.of R01)).inv ⟨ratX F, hx_mem⟩ := by
    rw [appLE_eq_of_eq hfL_eq U₀ ⊤ hL_U0 (fun q _ => (fL0.base q).2),
      comp_opens_ι_appLE U₀ fL0 (fun q _ => (fL0.base q).2), CommRingCat.comp_apply]
    have htop0 : U₀.topIso.inv (A1Coord F) =
        (A1SpecIso F).hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial F))).inv Polynomial.X) := by
      change (U₀.topIso.hom ≫ U₀.topIso.inv) _ = _
      rw [Iso.hom_inv_id, CommRingCat.id_apply]
    rw [htop0]
    dsimp only [fL0]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply]
    have h1 : (A1SpecIso F).inv.appTop
        ((A1SpecIso F).hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial F))).inv Polynomial.X)) =
        (Scheme.ΓSpecIso (.of (Polynomial F))).inv Polynomial.X := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      rfl
    rw [h1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    dsimp only [D, p1GlueData, SubringGlueData.toSchemeGlueData]
    rw [← Spec.map_comp, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply]
    exact congrArg (Scheme.ΓSpecIso (.of R01)).inv (Subtype.ext (polyEquivP1A1Ring_X F))
  have hpullR : fR.appLE U_inf ⊤ hR_Uinf s_u =
      (Scheme.ΓSpecIso (.of R01)).inv ⟨(ratX F)⁻¹, hu_mem⟩ := by
    rw [appLE_eq_of_eq hfR_eq U_inf ⊤ hR_Uinf (fun q _ => (fR0.base q).2),
      comp_opens_ι_appLE U_inf fR0 (fun q _ => (fR0.base q).2), CommRingCat.comp_apply]
    have htopInf : U_inf.topIso.inv s_u =
        eInf.hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial F))).inv Polynomial.X) := by
      change (U_inf.topIso.hom ≫ U_inf.topIso.inv) _ = _
      rw [Iso.hom_inv_id, CommRingCat.id_apply]
    rw [htopInf]
    dsimp only [fR0]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply]
    have h1 : eInf.inv.appTop
        (eInf.hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial F))).inv Polynomial.X)) =
        (Scheme.ΓSpecIso (.of (Polynomial F))).inv Polynomial.X := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      rfl
    rw [h1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    dsimp only [D, p1GlueData, SubringGlueData.toSchemeGlueData]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply]
    exact congrArg (Scheme.ΓSpecIso (.of R01)).inv (Subtype.ext (polyEquivP1InfRing_X F))
  let U01 : (projectiveLine F).toScheme.Opens := U₀ ⊓ U_inf
  have hleL : Set.range fL.base ⊆ Set.range U01.ι.base := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    show fL.base q ∈ U₀ ⊓ U_inf
    rw [hbo0]
    have hx_unit : IsUnit (⟨ratX F, hx_mem⟩ : R01) :=
      isUnit_iff_exists_inv.mpr ⟨⟨(ratX F)⁻¹, hu_mem⟩, Subtype.ext (mul_inv_cancel₀ (ratX_ne_zero F))⟩
    have hq : q ∈ (D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩)).basicOpen
        (fL.appLE U₀ ⊤ hL_U0 (A1Coord F)) := by
      rw [Scheme.mem_basicOpen_top, hpullL]
      exact (hx_unit.map (Scheme.ΓSpecIso (.of R01)).inv.hom).map
        ((Spec (.of R01)).presheaf.germ ⊤ q trivial).hom
    rw [Scheme.basicOpen_appLE] at hq
    exact hq.2
  have hleR : Set.range fR.base ⊆ Set.range U01.ι.base := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    show fR.base q ∈ U₀ ⊓ U_inf
    rw [hbo1]
    have hu_unit : IsUnit (⟨(ratX F)⁻¹, hu_mem⟩ : R01) :=
      isUnit_iff_exists_inv.mpr ⟨⟨ratX F, hx_mem⟩, Subtype.ext (inv_mul_cancel₀ (ratX_ne_zero F))⟩
    have hq : q ∈ (D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩)).basicOpen
        (fR.appLE U_inf ⊤ hR_Uinf s_u) := by
      rw [Scheme.mem_basicOpen_top, hpullR]
      exact (hu_unit.map (Scheme.ΓSpecIso (.of R01)).inv.hom).map
        ((Spec (.of R01)).presheaf.germ ⊤ q trivial).hom
    rw [Scheme.basicOpen_appLE] at hq
    exact hq.2
  have hL01 : ⊤ ≤ fL ⁻¹ᵁ U01 := fun q _ => by
    have h := hleL ⟨q, rfl⟩; rwa [Scheme.Opens.range_ι] at h
  have hR01 : ⊤ ≤ fR ⁻¹ᵁ U01 := fun q _ => by
    have h := hleR ⟨q, rfl⟩; rwa [Scheme.Opens.range_ι] at h
  let gL := IsOpenImmersion.lift U01.ι fL hleL
  let gR := IsOpenImmersion.lift U01.ι fR hleR
  have hfgL : gL ≫ U01.ι = fL := IsOpenImmersion.lift_fac U01.ι fL hleL
  have hfgR : gR ≫ U01.ι = fR := IsOpenImmersion.lift_fac U01.ι fR hleR
  change fL = fR
  rw [← hfgL, ← hfgR]
  congr 1
  rw [← cancel_mono haff01.isoSpec.hom]
  apply AlgebraicGeometry.ext_to_Spec
  have happL : (Scheme.ΓSpecIso Γ((projectiveLine F).toScheme, U01)).inv ≫
      Scheme.Γ.map (gL ≫ haff01.isoSpec.hom).op = fL.appLE U01 ⊤ hL01 := by
    change (Scheme.ΓSpecIso _).inv ≫ (gL ≫ haff01.isoSpec.hom).appTop = _
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, haff01.isoSpec_hom_appTop,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      ← comp_opens_ι_appLE U01 gL (fun q _ => (gL.base q).2)]
    exact appLE_eq_of_eq hfgL U01 ⊤ _ _
  have happR : (Scheme.ΓSpecIso Γ((projectiveLine F).toScheme, U01)).inv ≫
      Scheme.Γ.map (gR ≫ haff01.isoSpec.hom).op = fR.appLE U01 ⊤ hR01 := by
    change (Scheme.ΓSpecIso _).inv ≫ (gR ≫ haff01.isoSpec.hom).appTop = _
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, haff01.isoSpec_hom_appTop,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      ← comp_opens_ι_appLE U01 gR (fun q _ => (gR.base q).2)]
    exact appLE_eq_of_eq hfgR U01 ⊤ _ _
  rw [happL, happR]
  let _ : Algebra Γ((projectiveLine F).toScheme, U₀) Γ((projectiveLine F).toScheme, U01) :=
    ((projectiveLine F).toScheme.presheaf.map (homOfLE (inf_le_left : U01 ≤ U₀)).op).hom.toAlgebra
  have _ : IsLocalization.Away (A1Coord F) Γ((projectiveLine F).toScheme, U01) := by
    let e01 : Γ((projectiveLine F).toScheme, (projectiveLine F).toScheme.basicOpen (A1Coord F)) ≃ₐ[
        Γ((projectiveLine F).toScheme, U₀)] Γ((projectiveLine F).toScheme, U01) :=
      { ((projectiveLine F).toScheme.presheaf.mapIso
          (eqToIso hbo0).op).commRingCatIsoToRingEquiv with
        commutes' := fun x => by
          change ((projectiveLine F).toScheme.presheaf.map (eqToHom hbo0).op)
              (((projectiveLine F).toScheme.presheaf.map
                (homOfLE ((projectiveLine F).toScheme.basicOpen_le (A1Coord F))).op) x) =
            ((projectiveLine F).toScheme.presheaf.map (homOfLE (inf_le_left : U01 ≤ U₀)).op) x
          rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
          rfl }
    exact (IsLocalization.isLocalization_iff_of_algEquiv (Submonoid.powers (A1Coord F)) e01).mp
      (haff0.isLocalization_basicOpen (A1Coord F))
  apply CommRingCat.hom_ext
  refine IsLocalization.ringHom_ext (Submonoid.powers (A1Coord F)) ?_
  let eΓ0 : Polynomial F ≃+* Γ((projectiveLine F).toScheme, U₀) :=
    ((Scheme.ΓSpecIso (.of (Polynomial F))).symm ≪≫
      Scheme.Γ.mapIso (A1SpecIso F).op ≪≫ U₀.topIso).commRingCatIsoToRingEquiv
  apply RingHom.ext; intro t
  obtain ⟨p, rfl⟩ := eΓ0.surjective t
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
    congr 1
    · have hC_eq : eΓ0 (Polynomial.C c) =
          (projectiveLine F).toScheme.presheaf.map (homOfLE le_top).op
            ((projectiveLine F).str.appTop ((Scheme.ΓSpecIso (.of F)).inv c)) := by
        change (A1Open (Spec (.of F))).topIso.hom ((A1SpecIso F).hom.appTop
          ((Scheme.ΓSpecIso (.of (Polynomial F))).inv (algebraMap F (Polynomial F) c))) = _
        have hnat : (Scheme.ΓSpecIso (.of (Polynomial F))).inv (algebraMap F (Polynomial F) c) =
            (Spec.map (CommRingCat.ofHom (algebraMap F (Polynomial F)))).appTop
              ((Scheme.ΓSpecIso (.of F)).inv c) := by
          have h := congrArg (fun φ => φ c)
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap F (Polynomial F))))
          rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
          exact h
        rw [hnat, ← CommRingCat.comp_apply _ (A1SpecIso F).hom.appTop,
          ← Scheme.Hom.comp_appTop, ddmmA1SpecIso_hom_over F,
          Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          ← CommRingCat.comp_apply _ (A1Open (Spec (.of F))).topIso.hom,
          opens_ι_appTop_comp_topIso_hom (A1Open (Spec (.of F)))]
        rfl
      have hresC : ∀ (f : D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩) ⟶ (projectiveLine F).toScheme)
            (hf : ⊤ ≤ f ⁻¹ᵁ U01),
          f.appLE U01 ⊤ hf ((projectiveLine F).toScheme.presheaf.map (homOfLE inf_le_left).op
            (eΓ0 (Polynomial.C c))) =
          (f ≫ (projectiveLine F).str).appTop ((Scheme.ΓSpecIso (.of F)).inv c) := fun f hf => by
        rw [hC_eq, ← CommRingCat.comp_apply _ ((projectiveLine F).toScheme.presheaf.map
              (homOfLE inf_le_left).op),
          ← Functor.map_comp, ← op_comp, homOfLE_comp,
          ← CommRingCat.comp_apply _ (f.appLE U01 ⊤ hf), Scheme.Hom.map_appLE]
        have happ : f.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = f.appTop :=
          Scheme.Hom.appLE_eq_app f (U := ⊤)
        rw [happ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have hoverL : fL ≫ (projectiveLine F).str =
          Spec.map (CommRingCat.ofHom (algebraMap F R01)) := by
        dsimp only [fL, p1GlueChartMap]
        rw [Category.assoc, Category.assoc, Category.assoc, ← ddmmA1SpecIso_hom_over F,
          ← Category.assoc (A1SpecIso F).inv, Iso.inv_hom_id, Category.id_comp]
        dsimp only [D, p1GlueData, SubringGlueData.toSchemeGlueData]
        rw [← Spec.map_comp, ← Spec.map_comp]
        refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
        exact RingHom.ext fun a => Subtype.ext
          (congrArg (Subtype.val : p1A1Ring F → RatFunc F) ((polyEquivP1A1Ring F).commutes a))
      have hoverR : fR ≫ (projectiveLine F).str =
          Spec.map (CommRingCat.ofHom (algebraMap F R01)) := by
        dsimp only [fR, p1GlueChartMap]
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, p1InfSpecIso_inv_over F]
        dsimp only [D, p1GlueData, SubringGlueData.toSchemeGlueData]
        rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
        exact RingHom.ext fun a => Subtype.ext
          (congrArg (Subtype.val : p1InfRing F → RatFunc F) ((polyEquivP1InfRing F).commutes a))
      change fL.appLE U01 ⊤ hL01 ((projectiveLine F).toScheme.presheaf.map
        (homOfLE inf_le_left).op (eΓ0 (Polynomial.C c))) =
        fR.appLE U01 ⊤ hR01 ((projectiveLine F).toScheme.presheaf.map
          (homOfLE inf_le_left).op (eΓ0 (Polynomial.C c)))
      rw [hresC fL hL01, hresC fR hR01, hoverL, hoverR]
    · congr 1
      have hA1_eq : eΓ0 Polynomial.X = A1Coord F := rfl
      rw [hA1_eq]
      let x01 : Γ(D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩), ⊤) :=
        (Scheme.ΓSpecIso (.of R01)).inv ⟨ratX F, hx_mem⟩
      let u01 : Γ(D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩), ⊤) :=
        (Scheme.ΓSpecIso (.of R01)).inv ⟨(ratX F)⁻¹, hu_mem⟩
      have hL_val : fL.appLE U01 ⊤ hL01 ((projectiveLine F).toScheme.presheaf.map
            (homOfLE inf_le_left).op (A1Coord F)) = x01 := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
        exact hpullL
      have hR_su : fR.appLE U01 ⊤ hR01 ((projectiveLine F).toScheme.presheaf.map
            (homOfLE inf_le_right).op s_u) = u01 := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
        exact hpullR
      have hR_mul : fR.appLE U01 ⊤ hR01 ((projectiveLine F).toScheme.presheaf.map
            (homOfLE inf_le_left).op (A1Coord F)) * u01 = 1 := by
        rw [← hR_su, ← map_mul, hmul1, map_one]
      have hL_mul : x01 * u01 = 1 := by
        change (Scheme.ΓSpecIso (.of R01)).inv ⟨ratX F, hx_mem⟩ *
          (Scheme.ΓSpecIso (.of R01)).inv ⟨(ratX F)⁻¹, hu_mem⟩ = 1
        rw [← map_mul, show (⟨ratX F, hx_mem⟩ : R01) * ⟨(ratX F)⁻¹, hu_mem⟩ = 1 from
          Subtype.ext (mul_inv_cancel₀ (ratX_ne_zero F)), map_one]
      have hu : IsUnit u01 := isUnit_iff_exists_inv'.mpr ⟨x01, hL_mul⟩
      change fL.appLE U01 ⊤ hL01 ((projectiveLine F).toScheme.presheaf.map
        (homOfLE inf_le_left).op (A1Coord F)) =
        fR.appLE U01 ⊤ hR01 ((projectiveLine F).toScheme.presheaf.map
          (homOfLE inf_le_left).op (A1Coord F))
      exact hL_val.trans (hu.mul_right_cancel (hR_mul.trans hL_mul.symm)).symm

/-- Forward morphism `(p1GlueData F).glued ⟶ (projectiveLine F).toScheme`. -/
def p1GlueToProjectiveLine : (p1GlueData F).glued ⟶ (projectiveLine F).toScheme :=
  Multicoequalizer.desc (p1GlueData F).toSchemeGlueData.diagram _
    (fun (b : ULift.{u} Bool) => p1GlueChartMap F b)
    (fun (p : ULift.{u} Bool × ULift.{u} Bool) => by
      rcases p with ⟨⟨_ | _⟩, ⟨_ | _⟩⟩
      · change (p1GlueData F).toSchemeGlueData.f ⟨false⟩ ⟨false⟩ ≫ p1GlueChartMap F ⟨false⟩ =
          ((p1GlueData F).toSchemeGlueData.t ⟨false⟩ ⟨false⟩ ≫
            (p1GlueData F).toSchemeGlueData.f ⟨false⟩ ⟨false⟩) ≫ p1GlueChartMap F ⟨false⟩
        rw [(p1GlueData F).toSchemeGlueData.t_id ⟨false⟩, Category.id_comp]
      · change (p1GlueData F).toSchemeGlueData.f ⟨false⟩ ⟨true⟩ ≫ p1GlueChartMap F ⟨false⟩ =
          ((p1GlueData F).toSchemeGlueData.t ⟨false⟩ ⟨true⟩ ≫
            (p1GlueData F).toSchemeGlueData.f ⟨true⟩ ⟨false⟩) ≫ p1GlueChartMap F ⟨true⟩
        exact (p1Glue_overlap_eq F).trans (Category.assoc _ _ _).symm
      · change (p1GlueData F).toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫ p1GlueChartMap F ⟨true⟩ =
          ((p1GlueData F).toSchemeGlueData.t ⟨true⟩ ⟨false⟩ ≫
            (p1GlueData F).toSchemeGlueData.f ⟨false⟩ ⟨true⟩) ≫ p1GlueChartMap F ⟨false⟩
        have hsym := congrArg ((p1GlueData F).toSchemeGlueData.t ⟨true⟩ ⟨false⟩ ≫ ·)
          (p1Glue_overlap_eq F).symm
        exact ((Category.id_comp _).symm.trans <|
          (congrArg (· ≫ _) ((p1GlueData F).toSchemeGlueData.t_inv ⟨true⟩ ⟨false⟩).symm).trans <|
          (Category.assoc _ _ _).trans hsym).trans (Category.assoc _ _ _).symm
      · change (p1GlueData F).toSchemeGlueData.f ⟨true⟩ ⟨true⟩ ≫ p1GlueChartMap F ⟨true⟩ =
          ((p1GlueData F).toSchemeGlueData.t ⟨true⟩ ⟨true⟩ ≫
            (p1GlueData F).toSchemeGlueData.f ⟨true⟩ ⟨true⟩) ≫ p1GlueChartMap F ⟨true⟩
        rw [(p1GlueData F).toSchemeGlueData.t_id ⟨true⟩, Category.id_comp])

lemma ι_false_p1GlueToProjectiveLine :
    (p1GlueData F).ι ⟨false⟩ ≫ p1GlueToProjectiveLine F =
      Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring F).toRingHom) ≫
        (A1SpecIso F).inv ≫ (A1Open (Spec (.of F))).ι := by
  dsimp only [p1GlueToProjectiveLine]
  exact Multicoequalizer.π_desc (p1GlueData F).toSchemeGlueData.diagram _ _ _ ⟨false⟩

lemma ι_true_p1GlueToProjectiveLine :
    (p1GlueData F).ι ⟨true⟩ ≫ p1GlueToProjectiveLine F =
      Spec.map (CommRingCat.ofHom (polyEquivP1InfRing F).toRingHom) ≫
        (p1InfSpecIso F).inv ≫ (InfChart (Spec (.of F))).opensRange.ι := by
  dsimp only [p1GlueToProjectiveLine]
  exact Multicoequalizer.π_desc (p1GlueData F).toSchemeGlueData.diagram _ _ _ ⟨true⟩

/-- Standard two-chart open cover of `(projectiveLine F).toScheme` by `A1Open` and `InfChart`. -/
def p1StdOpenCover : (projectiveLine F).toScheme.OpenCover where
  I₀ := ULift.{u} Bool
  X b := match b with
    | ⟨false⟩ => (A1Open (Spec (.of F))).toScheme
    | ⟨true⟩ => (InfChart (Spec (.of F))).opensRange.toScheme
  f b := match b with
    | ⟨false⟩ => (A1Open (Spec (.of F))).ι
    | ⟨true⟩ => (InfChart (Spec (.of F))).opensRange.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => by
      rcases b with ⟨_ | _⟩
      · exact (A1Open (Spec (.of F))).instIsOpenImmersionι
      · exact (InfChart (Spec (.of F))).opensRange.instIsOpenImmersionι⟩
    have hx : x ∈ A1Open (Spec (.of F)) ⊔ (InfChart (Spec (.of F))).opensRange :=
      (a1Open_sup_infChart_eq_top F).symm ▸ trivial
    rcases hx with h0 | h1
    · exact ⟨⟨false⟩, ⟨x, h0⟩, rfl⟩
    · exact ⟨⟨true⟩, ⟨x, h1⟩, rfl⟩

/-- Backward chart map `(p1StdOpenCover F).X b ⟶ (p1GlueData F).glued`. -/
def p1StdChartToGlue (b : ULift.{u} Bool) :
    (p1StdOpenCover F).X b ⟶ (p1GlueData F).glued :=
  match b with
  | ⟨false⟩ =>
    (A1SpecIso F).hom ≫
      Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring F).symm.toRingHom) ≫
        (p1GlueData F).ι ⟨false⟩
  | ⟨true⟩ =>
    (p1InfSpecIso F).hom ≫
      Spec.map (CommRingCat.ofHom (polyEquivP1InfRing F).symm.toRingHom) ≫
        (p1GlueData F).ι ⟨true⟩

set_option backward.isDefEq.respectTransparency false in
/-- Overlap compatibility for `projectiveLineToP1Glue`. -/
lemma p1StdChartToGlue_overlap :
    let U₀ := A1Open (Spec (.of F))
    let U_inf := (InfChart (Spec (.of F))).opensRange
    pullback.fst U₀.ι U_inf.ι ≫ p1StdChartToGlue F ⟨false⟩ =
      pullback.snd U₀.ι U_inf.ι ≫ p1StdChartToGlue F ⟨true⟩ := by
  let D := p1GlueData F
  let U₀ := A1Open (Spec (.of F))
  let U_inf := (InfChart (Spec (.of F))).opensRange
  let eInf := p1InfSpecIso F
  let e0 : Spec (.of (p1A1Ring F)) ≅ U₀.toScheme :=
    Scheme.Spec.mapIso (polyEquivP1A1Ring F).toRingEquiv.toCommRingCatIso.op ≪≫ (A1SpecIso F).symm
  let e1 : Spec (.of (p1InfRing F)) ≅ U_inf.toScheme :=
    Scheme.Spec.mapIso (polyEquivP1InfRing F).toRingEquiv.toCommRingCatIso.op ≪≫ eInf.symm
  let e0Hom : Spec (.of (p1A1Ring F)) ⟶ U₀.toScheme :=
    Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring F).toRingHom) ≫ (A1SpecIso F).inv
  let e1Hom : Spec (.of (p1InfRing F)) ⟶ U_inf.toScheme :=
    Spec.map (CommRingCat.ofHom (polyEquivP1InfRing F).toRingHom) ≫ eInf.inv
  let P := pullback U₀.ι U_inf.ι
  let j : D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩) ⟶ P :=
    pullback.lift (D.toSchemeGlueData.f ⟨false⟩ ⟨true⟩ ≫ e0Hom)
      (D.toSchemeGlueData.t ⟨false⟩ ⟨true⟩ ≫ D.toSchemeGlueData.f ⟨true⟩ ⟨false⟩ ≫ e1Hom)
      (by simpa only [e0Hom, e1Hom, eInf, p1GlueChartMap, Category.assoc] using p1Glue_overlap_eq F)
  have _ : IsOpenImmersion e0Hom := by
    change IsOpenImmersion e0.hom
    exact IsOpenImmersion.of_isIso e0.hom
  have _ : IsOpenImmersion j := by
    have _ : IsOpenImmersion (j ≫ pullback.fst U₀.ι U_inf.ι) := by
      rw [pullback.lift_fst]
      exact @IsOpenImmersion.comp _ _ _ (D.toSchemeGlueData.f ⟨false⟩ ⟨true⟩) e0Hom
        (D.toSchemeGlueData.f_open ⟨false⟩ ⟨true⟩) inferInstance
    exact IsOpenImmersion.of_comp _ (pullback.fst U₀.ι U_inf.ι)
  have _ : Nonempty (D.toSchemeGlueData.V (⟨false⟩, ⟨true⟩)) :=
    ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (p1A1Ring F ⊔ p1InfRing F : Subalgebra F (RatFunc F)))⟩
  have _ : Nonempty P := ⟨j.base (Classical.arbitrary _)⟩
  have _ : IsIntegral (projectiveLine F).toScheme := SimplyBranched.smoothCurve_isIntegral (projectiveLine F)
  have _ : IrreducibleSpace P :=
    irreducibleSpace_of_isOpenEmbedding (pullback.fst U₀.ι U_inf.ι ≫ U₀.ι).isOpenEmbedding
  have _ : IsDominant j := isDominant_of_openImmersion_irreducible j
  have _ : IsReduced P := isReduced_of_isOpenImmersion (pullback.fst U₀.ι U_inf.ι ≫ U₀.ι)
  refine ext_of_isDominant_of_isSeparated D.str ?_ j ?_
  · have h1 : p1StdChartToGlue F ⟨false⟩ ≫ D.str = U₀.ι ≫ (projectiveLine F).str := by
      dsimp only [p1StdChartToGlue]
      rw [Category.assoc, Category.assoc, D.ι_str, ← Spec.map_comp, ← ddmmA1SpecIso_hom_over F]
      refine congrArg ((A1SpecIso F).hom ≫ ·) (congrArg Spec.map ?_)
      apply CommRingCat.hom_ext
      exact RingHom.ext fun a => (polyEquivP1A1Ring F).symm.commutes a
    have h2 : p1StdChartToGlue F ⟨true⟩ ≫ D.str = U_inf.ι ≫ (projectiveLine F).str := by
      dsimp only [p1StdChartToGlue, U_inf]
      rw [Category.assoc, Category.assoc, D.ι_str, ← Spec.map_comp, ← p1InfSpecIso_hom_over F]
      refine congrArg ((p1InfSpecIso F).hom ≫ ·) (congrArg Spec.map ?_)
      apply CommRingCat.hom_ext
      exact RingHom.ext fun a => (polyEquivP1InfRing F).symm.commutes a
    rw [Category.assoc, h1, Category.assoc, h2, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  · have h0 : e0Hom ≫ p1StdChartToGlue F ⟨false⟩ = D.ι ⟨false⟩ := by
      dsimp only [e0Hom, p1StdChartToGlue]
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
        spec_map_algEquiv_comp_symm (polyEquivP1A1Ring F), Category.id_comp]
    have h1 : e1Hom ≫ p1StdChartToGlue F ⟨true⟩ = D.ι ⟨true⟩ := by
      dsimp only [e1Hom, p1StdChartToGlue]
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
        spec_map_algEquiv_comp_symm (polyEquivP1InfRing F), Category.id_comp]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, h0,
      ← Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, h1]
    exact (D.toSchemeGlueData.glue_condition ⟨false⟩ ⟨true⟩).symm

set_option backward.isDefEq.respectTransparency false in
/-- Backward morphism `(projectiveLine F).toScheme ⟶ (p1GlueData F).glued`. -/
def projectiveLineToP1Glue : (projectiveLine F).toScheme ⟶ (p1GlueData F).glued :=
  Scheme.Cover.glueMorphisms (p1StdOpenCover F) (fun b => p1StdChartToGlue F b) (by
    intro b₁ b₂
    rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩
    · change pullback.fst (A1Open (Spec (.of F))).ι (A1Open (Spec (.of F))).ι ≫ _ =
        pullback.snd (A1Open (Spec (.of F))).ι (A1Open (Spec (.of F))).ι ≫ _
      have hfs : pullback.fst (A1Open (Spec (.of F))).ι (A1Open (Spec (.of F))).ι =
          pullback.snd (A1Open (Spec (.of F))).ι (A1Open (Spec (.of F))).ι :=
        (cancel_mono (A1Open (Spec (.of F))).ι).mp pullback.condition
      rw [hfs]
    · exact p1StdChartToGlue_overlap F
    · change pullback.fst (InfChart (Spec (.of F))).opensRange.ι (A1Open (Spec (.of F))).ι ≫
          p1StdChartToGlue F ⟨true⟩ =
        pullback.snd (InfChart (Spec (.of F))).opensRange.ι (A1Open (Spec (.of F))).ι ≫
          p1StdChartToGlue F ⟨false⟩
      rw [← cancel_epi (pullbackSymmetry (A1Open (Spec (.of F))).ι
        (InfChart (Spec (.of F))).opensRange.ι).hom]
      rw [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
      exact (p1StdChartToGlue_overlap F).symm
    · change pullback.fst (InfChart (Spec (.of F))).opensRange.ι
          (InfChart (Spec (.of F))).opensRange.ι ≫ _ =
        pullback.snd (InfChart (Spec (.of F))).opensRange.ι
          (InfChart (Spec (.of F))).opensRange.ι ≫ _
      have hfs : pullback.fst (InfChart (Spec (.of F))).opensRange.ι
            (InfChart (Spec (.of F))).opensRange.ι =
          pullback.snd (InfChart (Spec (.of F))).opensRange.ι
            (InfChart (Spec (.of F))).opensRange.ι :=
        (cancel_mono (InfChart (Spec (.of F))).opensRange.ι).mp pullback.condition
      rw [hfs])

lemma ι_false_projectiveLineToP1Glue :
    (A1Open (Spec (.of F))).ι ≫ projectiveLineToP1Glue F = p1StdChartToGlue F ⟨false⟩ := by
  dsimp only [projectiveLineToP1Glue]
  exact Scheme.Cover.ι_glueMorphisms (p1StdOpenCover F) _ _ ⟨false⟩

lemma ι_true_projectiveLineToP1Glue :
    (InfChart (Spec (.of F))).opensRange.ι ≫ projectiveLineToP1Glue F = p1StdChartToGlue F ⟨true⟩ := by
  dsimp only [projectiveLineToP1Glue]
  exact Scheme.Cover.ι_glueMorphisms (p1StdOpenCover F) _ _ ⟨true⟩

set_option backward.isDefEq.respectTransparency false in
/-- Canonical `F`-scheme isomorphism `(p1GlueData F).glued ≅ (projectiveLine F).toScheme`
identifying `false`-chart `Spec (p1A1Ring F)` with `A1Open (Spec F)` via `A1SpecIso F`. -/
def p1GlueIsoProjectiveLine : (p1GlueData F).glued ≅ (projectiveLine F).toScheme where
  hom := p1GlueToProjectiveLine F
  inv := projectiveLineToP1Glue F
  hom_inv_id := by
    refine (p1GlueData F).glued_hom_ext fun b => ?_
    rcases b with ⟨_ | _⟩
    · rw [Category.comp_id, ← Category.assoc, ι_false_p1GlueToProjectiveLine F,
        Category.assoc, Category.assoc, ι_false_projectiveLineToP1Glue F]
      dsimp only [p1StdChartToGlue]
      rw [Iso.inv_hom_id_assoc, ← Category.assoc,
        spec_map_algEquiv_comp_symm (polyEquivP1A1Ring F)]
      exact Category.id_comp ((p1GlueData F).ι ⟨false⟩)
    · rw [Category.comp_id, ← Category.assoc, ι_true_p1GlueToProjectiveLine F,
        Category.assoc, Category.assoc, ι_true_projectiveLineToP1Glue F]
      dsimp only [p1StdChartToGlue]
      rw [Iso.inv_hom_id_assoc, ← Category.assoc,
        spec_map_algEquiv_comp_symm (polyEquivP1InfRing F)]
      exact Category.id_comp ((p1GlueData F).ι ⟨true⟩)
  inv_hom_id := by
    refine Scheme.Cover.hom_ext (p1StdOpenCover F) _ _ fun b => ?_
    rcases b with ⟨_ | _⟩
    · change (A1Open (Spec (.of F))).ι ≫ projectiveLineToP1Glue F ≫ p1GlueToProjectiveLine F =
        (A1Open (Spec (.of F))).ι ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, ι_false_projectiveLineToP1Glue F]
      dsimp only [p1StdChartToGlue]
      rw [Category.assoc, Category.assoc, ι_false_p1GlueToProjectiveLine F,
        ← Category.assoc (Spec.map _),
        spec_map_algEquiv_symm_comp (polyEquivP1A1Ring F), Category.id_comp, Iso.hom_inv_id_assoc]
    · change (InfChart (Spec (.of F))).opensRange.ι ≫ projectiveLineToP1Glue F ≫
          p1GlueToProjectiveLine F =
        (InfChart (Spec (.of F))).opensRange.ι ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, ι_true_projectiveLineToP1Glue F]
      dsimp only [p1StdChartToGlue]
      rw [Category.assoc, Category.assoc, ι_true_p1GlueToProjectiveLine F,
        ← Category.assoc (Spec.map _),
        spec_map_algEquiv_symm_comp (polyEquivP1InfRing F), Category.id_comp, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- `p1GlueIsoProjectiveLine F` lies over `Spec F`. -/
lemma p1GlueIsoProjectiveLine_over :
    (p1GlueIsoProjectiveLine F).hom ≫ (projectiveLine F).str = (p1GlueData F).str := by
  refine (p1GlueData F).glued_hom_ext fun b => ?_
  rcases b with ⟨_ | _⟩
  · change (p1GlueData F).ι ⟨false⟩ ≫ p1GlueToProjectiveLine F ≫ (projectiveLine F).str =
      (p1GlueData F).ι ⟨false⟩ ≫ (p1GlueData F).str
    rw [(p1GlueData F).ι_str, ← Category.assoc, ι_false_p1GlueToProjectiveLine F,
      Category.assoc, Category.assoc, ← ddmmA1SpecIso_hom_over F,
      ← Category.assoc (A1SpecIso F).inv, Iso.inv_hom_id, Category.id_comp, ← Spec.map_comp]
    refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
    exact RingHom.ext fun a => (polyEquivP1A1Ring F).commutes a
  · change (p1GlueData F).ι ⟨true⟩ ≫ p1GlueToProjectiveLine F ≫ (projectiveLine F).str =
      (p1GlueData F).ι ⟨true⟩ ≫ (p1GlueData F).str
    rw [(p1GlueData F).ι_str, ← Category.assoc, ι_true_p1GlueToProjectiveLine F,
      Category.assoc, Category.assoc, p1InfSpecIso_inv_over F, ← Spec.map_comp]
    refine congrArg Spec.map ?_; apply CommRingCat.hom_ext
    exact RingHom.ext fun a => (polyEquivP1InfRing F).commutes a

/-- On the `false`-chart `Spec (p1A1Ring F)`, `p1GlueIsoProjectiveLine F` matches `A1SpecIso F`. -/
lemma ι_false_p1GlueIsoProjectiveLine :
    (p1GlueData F).ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine F).hom =
      Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring F).toRingHom) ≫
        (A1SpecIso F).inv ≫ (A1Open (Spec (.of F))).ι :=
  ι_false_p1GlueToProjectiveLine F

end P1SubringGlue

end SimplyBranched.Conductors.DDMM
