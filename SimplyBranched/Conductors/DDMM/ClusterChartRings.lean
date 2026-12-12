/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterDepth
public import SimplyBranched.Conductors.DDMM.SubringGlue
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Cluster-Tree Affine Chart Rings in `RatFunc L`

Defines the canonical `Gal(L/K)`-invariant family of `𝒪_L`-subalgebras of `RatFunc L` forming
the affine charts of the cluster-tree semistable model `ℳ → Spec 𝒪_L` of `ℙ¹_L`:
- `ringInf` (`A_∞`), `ringSm s` (`A_s^{sm}`), `ringAn t` (`A_t^{an}`),
- helper overlap rings `ringPunct s` (`A_s^∘`) and `ringGen` (`L[x, f(x)⁻¹]`),
- `galRatFunc σ : RatFunc L ≃+* RatFunc L` with exact invariance `chartRing_galois_iff`,
- `chartRing_finiteType`, `chartRing_sup_isLoc` (every pairwise compositum is a principal
  localization!), and `clusterModelGlueData : SubringGlueData (normRingOfIntegers L) (RatFunc L)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section ChartRings

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]

/-! ### Section 1: Ambient Function Field `RatFunc L` and Galois Action -/

/-- The coordinate `x` in `RatFunc L`. -/
abbrev ratX (L : Type u) [Field L] : RatFunc L := RatFunc.X

/-- Embedding `L →+* RatFunc L`. -/
abbrev ratC {L : Type u} [Field L] : L →+* RatFunc L := RatFunc.C

/-- Galois automorphism `galRatFunc σ : RatFunc L ≃+* RatFunc L` acting by `σ` on `L` and fixing `X`. -/
def galRatFunc (σ : L ≃ₐ[K] L) : RatFunc L ≃+* RatFunc L :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)

omit [FiniteDimensional K L] in
lemma galRatFunc_ratC (σ : L ≃ₐ[K] L) (a : L) : galRatFunc σ (ratC a) = ratC (σ a) := by
  change IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)
    (algebraMap L[X] (RatFunc L) (Polynomial.C a)) =
    algebraMap L[X] (RatFunc L) (Polynomial.C (σ a))
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

omit [FiniteDimensional K L] in
lemma galRatFunc_ratX (σ : L ≃ₐ[K] L) : galRatFunc σ (ratX L) = ratX L := by
  change IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)
    (algebraMap L[X] (RatFunc L) Polynomial.X) =
    algebraMap L[X] (RatFunc L) Polynomial.X
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

omit [FiniteDimensional K L] in
lemma galRatFunc_one : galRatFunc (1 : L ≃ₐ[K] L) = RingEquiv.refl (RatFunc L) := by
  dsimp only [galRatFunc]
  have h1 : Polynomial.mapEquiv (1 : L ≃ₐ[K] L).toRingEquiv = RingEquiv.refl L[X] := by
    ext p; simp [Polynomial.mapEquiv]
  rw [h1, IsFractionRing.ringEquivOfRingEquiv_refl]

omit [FiniteDimensional K L] in
lemma galRatFunc_mul (σ τ : L ≃ₐ[K] L) :
    galRatFunc (σ * τ) = (galRatFunc τ).trans (galRatFunc σ) := by
  dsimp only [galRatFunc]
  have hm : Polynomial.mapEquiv (σ * τ).toRingEquiv =
      (Polynomial.mapEquiv τ.toRingEquiv).trans (Polynomial.mapEquiv σ.toRingEquiv) := by
    ext p; simp [Polynomial.mapEquiv, Polynomial.map_map]
  rw [hm, IsFractionRing.ringEquivOfRingEquiv_comp (RatFunc L) (RatFunc L) (RatFunc L)]

omit [FiniteDimensional K L] in
lemma galRatFunc_algebraMap_int (σ : L ≃ₐ[K] L) (a : normRingOfIntegers L) :
    galRatFunc σ (algebraMap (normRingOfIntegers L) (RatFunc L) a) =
      algebraMap (normRingOfIntegers L) (RatFunc L) (galRingEquiv σ a) := by
  change galRatFunc σ (ratC (a : L)) = ratC (σ (a : L))
  exact galRatFunc_ratC σ (a : L)

omit [FiniteDimensional K L] in
lemma ratX_sub_ratC_ne_zero (a : L) : ratX L - ratC a ≠ 0 := by
  intro h0
  have h1 : (algebraMap L[X] (RatFunc L)) (Polynomial.X - Polynomial.C a) = 0 := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    exact h0
  have h2 : Polynomial.X - Polynomial.C a = 0 :=
    (IsFractionRing.injective L[X] (RatFunc L)) (h1.trans (map_zero _).symm)
  have := congrArg (Polynomial.eval (a + 1)) h2
  simp at this

omit [FiniteDimensional K L] in
lemma ratC_mem_of_norm_le_one {a : L} (ha : ‖a‖ ≤ 1) (A : Subalgebra (normRingOfIntegers L) (RatFunc L)) :
    ratC a ∈ A :=
  A.algebraMap_mem ⟨a, mem_normRingOfIntegers_iff.mpr ha⟩

/-- If a product of nonzero elements of `A` has its inverse in `A`, then every factor has its inverse in `A`. -/
lemma inv_mem_of_prod_inv_mem' {ι R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (A : Subalgebra R F) {S : Finset ι} {g : ι → F}
    (hmem : ∀ i ∈ S, g i ∈ A) (hne : ∀ i ∈ S, g i ≠ 0)
    (hinv : (∏ i ∈ S, g i)⁻¹ ∈ A) {i : ι} (hi : i ∈ S) :
    (g i)⁻¹ ∈ A := by
  have hprod : ∏ j ∈ S, g j = g i * ∏ j ∈ S.erase i, g j := (Finset.mul_prod_erase S g hi).symm
  have hp0 : ∏ j ∈ S.erase i, g j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hne j (Finset.mem_of_mem_erase hj)
  have hEq : (g i)⁻¹ = (∏ j ∈ S.erase i, g j) * (∏ j ∈ S, g j)⁻¹ := by
    rw [hprod, mul_inv]; field_simp [hne i hi, hp0]
  rw [hEq]
  exact mul_mem (prod_mem fun j hj => hmem j (Finset.mem_of_mem_erase hj)) hinv

/-- General principal localization criterion for subalgebras of a field `F`. -/
lemma isLocalization_away_of_adjoin_inv {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    {A B : Subalgebra R F} (hAB : A ≤ B) (h : A) (hne : (h : F) ≠ 0)
    (hinv : (h : F)⁻¹ ∈ B)
    (hgen : B ≤ (Algebra.adjoin A ({(h : F)⁻¹} : Set F)).restrictScalars R) :
    let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
    IsLocalization.Away h B := by
  let _ : Algebra A B := (Subalgebra.inclusion hAB).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_exists_inv.mpr ⟨⟨(h : F)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩).pow n
  · intro z
    suffices hs : ∀ x : F, x ∈ Algebra.adjoin A ({(h : F)⁻¹} : Set F) →
        ∃ n : ℕ, (h : F) ^ n * x ∈ A by
      obtain ⟨n, hn⟩ := hs z.1 (hgen z.2)
      refine ⟨(⟨_, hn⟩, ⟨h ^ n, n, rfl⟩), Subtype.ext ?_⟩
      change z.1 * (h : F) ^ n = (h : F) ^ n * z.1
      ring
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy; rw [Set.mem_singleton_iff.mp hy]
      exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hne]; exact one_mem A⟩
    · intro a; exact ⟨0, by rw [pow_zero, one_mul]; exact a.2⟩
    · rintro x₁ x₂ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      rw [show (h : F) ^ (n₁ + n₂) * (x₁ + x₂) =
        (h : F) ^ n₂ * ((h : F) ^ n₁ * x₁) + (h : F) ^ n₁ * ((h : F) ^ n₂ * x₂) by
        rw [pow_add]; ring]
      exact add_mem (mul_mem (pow_mem h.2 n₂) h₁) (mul_mem (pow_mem h.2 n₁) h₂)
    · rintro x₁ x₂ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      rw [pow_add, show (h : F) ^ n₁ * (h : F) ^ n₂ * (x₁ * x₂) =
        ((h : F) ^ n₁ * x₁) * ((h : F) ^ n₂ * x₂) by ring]
      exact mul_mem h₁ h₂
  · intro x y hxy
    have hxy' : x = y := Subtype.ext (congrArg (Subtype.val : B → F) hxy)
    exact ⟨1, by rw [hxy']⟩

/-! ### Section 2: Chart Index Type and Explicit Chart Rings -/

/-- Index type for the affine open cover of the cluster-tree model `ℳ` of `ℙ¹_L`:
- `Sum.inl ()`: infinity chart `U_∞`,
- `Sum.inr (Sum.inl s)`: smooth punctured chart `U_s^{sm}` for each proper cluster `s`,
- `Sum.inr (Sum.inr t)`: nodal annulus chart `U_t^{an}` for each non-root proper cluster `t`. -/
abbrev ChartIdx (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) : Type u :=
  ULift.{u} Unit ⊕ ProperCluster L f ⊕ { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }

instance instFintypeChartIdx (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) :
    Fintype (ChartIdx L f) :=
  inferInstance

/-- Action of `σ : L ≃ₐ[K] L` on `ChartIdx L f`. -/
def chartIdxEquiv (f : K[X]) (σ : L ≃ₐ[K] L) : ChartIdx L f ≃ ChartIdx L f where
  toFun
    | Sum.inl u => Sum.inl u
    | Sum.inr (Sum.inl s) => Sum.inr (Sum.inl (properClusterAction σ s))
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr ⟨properClusterAction σ t.1,
        properCluster_ne_root_image σ t.2⟩)
  invFun
    | Sum.inl u => Sum.inl u
    | Sum.inr (Sum.inl s) => Sum.inr (Sum.inl (properClusterAction σ⁻¹ s))
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr ⟨properClusterAction σ⁻¹ t.1,
        properCluster_ne_root_image σ⁻¹ t.2⟩)
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl s) => congrArg (Sum.inr ∘ Sum.inl) <| Subtype.ext <| by
        change (s.1.image σ).image (⇑(σ⁻¹)) = s.1
        rw [← finset_image_mul, inv_mul_cancel]; exact finset_image_one (K := K) s.1
    | Sum.inr (Sum.inr t) => congrArg (Sum.inr ∘ Sum.inr) <| Subtype.ext <| Subtype.ext <| by
        change (t.1.1.image σ).image (⇑(σ⁻¹)) = t.1.1
        rw [← finset_image_mul, inv_mul_cancel]; exact finset_image_one (K := K) t.1.1
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl s) => congrArg (Sum.inr ∘ Sum.inl) <| Subtype.ext <| by
        change (s.1.image (⇑(σ⁻¹))).image σ = s.1
        rw [← finset_image_mul, mul_inv_cancel]; exact finset_image_one (K := K) s.1
    | Sum.inr (Sum.inr t) => congrArg (Sum.inr ∘ Sum.inr) <| Subtype.ext <| Subtype.ext <| by
        change (t.1.1.image (⇑(σ⁻¹))).image σ = t.1.1
        rw [← finset_image_mul, mul_inv_cancel]; exact finset_image_one (K := K) t.1.1

lemma chartIdxEquiv_one (f : K[X]) : chartIdxEquiv (L := L) f 1 = Equiv.refl _ := by
  ext x
  rcases x with u | s | t
  · rfl
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (finset_image_one (K := K) s.1))
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Subtype.ext (finset_image_one (K := K) t.1.1)))

lemma chartIdxEquiv_mul (f : K[X]) (σ τ : L ≃ₐ[K] L) :
    chartIdxEquiv (L := L) f (σ * τ) = (chartIdxEquiv f τ).trans (chartIdxEquiv f σ) := by
  ext x
  rcases x with u | s | t
  · rfl
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (finset_image_mul σ τ s.1))
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Subtype.ext (finset_image_mul σ τ t.1.1)))

variable [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-- Rescaled smooth coordinate `x_s = (x - r_s) / ϖ^{d_s}` for a proper cluster `s`. -/
def xCoord (s : ProperCluster L f) : RatFunc L :=
  (ratX L - ratC (finsetCenter s.1)) / ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s)

/-- Rescaled root offset `a_{s, r} = (r - r_s) / ϖ^{d_s}` (in `𝒪_L` whenever `r ∈ s`). -/
def rootOffset (s : ProperCluster L f) (r : L) : L :=
  (r - finsetCenter s.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s

omit [FiniteDimensional K L] in
lemma norm_rootOffset_le_one (s : ProperCluster L f) {r : L} (hr : r ∈ s.1) :
    ‖rootOffset ϖ hϖ f s r‖ ≤ 1 := by
  dsimp only [rootOffset]
  rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
  exact (div_le_one (clusterDiam_pos f s)).mpr (norm_sub_le_clusterDiam f s hr (finsetCenter_mem s.2.1.2.1))

omit [FiniteDimensional K L] in
lemma norm_extCoeff_lt_one (s : ProperCluster L f) {r : L} (hr : r ∈ polyRootSetIn L f) (hnot : r ∉ s.1) :
    ‖(ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)‖ < 1 := by
  rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
  have hlt := clusterDiam_lt_norm_sub_ext f s (finsetCenter_mem s.2.1.2.1) hr hnot
  exact (div_lt_one (lt_of_lt_of_le (clusterDiam_pos f s) hlt.le)).mpr hlt

/-- Proper-child roots of `s` (roots lying in a child cluster of cardinality `≥ 2`). -/
def properChildRoots (s : ProperCluster L f) : Finset L :=
  ((clusterChildren (polyRootSetIn L f) s.1).filter (fun t => 2 ≤ t.card)).biUnion id

/-- Singleton-child roots of `s` (roots `r ∈ s` with `{r}` a child cluster of `s`). -/
def singChildRoots (s : ProperCluster L f) : Finset L :=
  s.1 \ properChildRoots f s

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma mem_singChildRoots_iff (s : ProperCluster L f) {r : L} :
    r ∈ singChildRoots f s ↔ IsChildCluster (polyRootSetIn L f) s.1 {r} := by
  simp only [singChildRoots, properChildRoots, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_filter, id_eq, clusterChildren, Finset.mem_powerset]
  constructor
  · rintro ⟨hrs, hnot⟩
    obtain ⟨t, ht, hrt⟩ := exists_childCluster_mem s.2.1 s.2.2 hrs
    have hcard : t.card = 1 := by
      have hpos := Finset.Nonempty.card_pos ⟨r, hrt⟩
      by_contra hne
      exact hnot ⟨t, ⟨⟨ht.2.1.1, ht⟩, by omega⟩, hrt⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.mem_singleton.mp hrt]; exact ht
  · intro hsing
    refine ⟨(Finset.ssubset_iff_subset_ne.mp hsing.2.2.1).1 (Finset.mem_singleton_self r), ?_⟩
    rintro ⟨t, ⟨⟨_, ht⟩, ht2⟩, hrt⟩
    have heq : t = {r} := by
      by_contra hne
      have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s.1
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.2.1.1, ht⟩))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsing.2.1.1, hsing⟩)) hne
      exact Finset.disjoint_left.mp hdisj hrt (Finset.mem_singleton_self r)
    rw [heq, Finset.card_singleton] at ht2; omega

/-- Parent proper cluster of a non-root proper cluster `t`. -/
def parentProper (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : ProperCluster L f :=
  ⟨clusterParent (polyRootSetIn L f) t.1.1,
    (isChildCluster_clusterParent t.1.2.1 t.2).1, clusterParent_card_ge_two t.1.2.1 t.2⟩

/-- Annulus coordinate `u_t = (x - r_t) / ϖ^{d_{parent t}}`. -/
def uCoord (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : RatFunc L :=
  (ratX L - ratC (finsetCenter t.1.1)) / ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t))

/-- Annulus coordinate `v_t = ϖ^{d_t} / (x - r_t)`. -/
def vCoord (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : RatFunc L :=
  ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) / (ratX L - ratC (finsetCenter t.1.1))

omit [FiniteDimensional K L] in
lemma uCoord_mul_vCoord (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    uCoord ϖ hϖ f t * vCoord ϖ hϖ f t =
      ratC ((ϖ : L) ^ (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t))) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  dsimp only [uCoord, vCoord]
  rw [zpow_sub₀ hϖ_ne, map_div₀]
  have hne : ratX L - ratC (finsetCenter t.1.1) ≠ 0 := ratX_sub_ratC_ne_zero _
  have hne2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ≠ 0 :=
    (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
  field_simp [hne, hne2]

/-- Root proper cluster `R = polyRootSetIn L f` (assuming `2 ≤ R.card`). -/
def rootProper (hR2 : 2 ≤ (polyRootSetIn L f).card) : ProperCluster L f :=
  ⟨polyRootSetIn L f, isCluster_self (Finset.card_pos.mp (by omega)), hR2⟩

/-- Coordinate `z_∞ = ϖ^{d_R} / (x - r_R)` at `∞`. -/
def zInfCoord (hR2 : 2 ≤ (polyRootSetIn L f).card) : RatFunc L :=
  (xCoord ϖ hϖ f (rootProper f hR2))⁻¹

/-- Denominator inverted on `U_∞`: `∏_{r ∈ R} (1 - a_{R, r} z_∞)`. -/
def denomInf (hR2 : 2 ≤ (polyRootSetIn L f).card) : RatFunc L :=
  ∏ r ∈ polyRootSetIn L f, (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2)

/-- Denominator inverted on `U_s^{sm}`. -/
def denomSm (s : ProperCluster L f) : RatFunc L :=
  (∏ r ∈ properChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))) *
  (∏ r ∈ (polyRootSetIn L f) \ s.1,
    (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s))

/-- Denominator inverted on `U_s^∘` (all roots of `f` punctured). -/
def denomPunct (s : ProperCluster L f) : RatFunc L :=
  (∏ r ∈ s.1, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))) *
  (∏ r ∈ (polyRootSetIn L f) \ s.1,
    (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s))

/-- Denominator `W_t` inverted on `U_t^{an}`. -/
def denomAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : RatFunc L :=
  let s := parentProper f t
  (∏ r ∈ t.1.1, (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)) *
  (∏ r ∈ s.1 \ t.1.1,
    (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s))) *
  (∏ r ∈ (polyRootSetIn L f) \ s.1,
    (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t))

/-- Generic denominator `∏_{r ∈ R} (x - r)` in `RatFunc L`. -/
def denomGen : RatFunc L := ∏ r ∈ polyRootSetIn L f, (ratX L - ratC r)

/-- Infinity chart ring `A_∞ ⊆ RatFunc L`. -/
def ringInf (hR2 : 2 ≤ (polyRootSetIn L f).card) : Subalgebra (normRingOfIntegers L) (RatFunc L) :=
  Algebra.adjoin (normRingOfIntegers L) {zInfCoord ϖ hϖ f hR2, (denomInf ϖ hϖ f hR2)⁻¹}

/-- Smooth chart ring `A_s^{sm} ⊆ RatFunc L`. -/
def ringSm (s : ProperCluster L f) : Subalgebra (normRingOfIntegers L) (RatFunc L) :=
  Algebra.adjoin (normRingOfIntegers L) {xCoord ϖ hϖ f s, (denomSm ϖ hϖ f s)⁻¹}

/-- Nodal annulus chart ring `A_t^{an} ⊆ RatFunc L`. -/
def ringAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    Subalgebra (normRingOfIntegers L) (RatFunc L) :=
  Algebra.adjoin (normRingOfIntegers L) {uCoord ϖ hϖ f t, vCoord ϖ hϖ f t, (denomAn ϖ hϖ f t)⁻¹}

/-- Punctured smooth chart ring `A_s^∘ ⊆ RatFunc L`. -/
def ringPunct (s : ProperCluster L f) : Subalgebra (normRingOfIntegers L) (RatFunc L) :=
  Algebra.adjoin (normRingOfIntegers L) {xCoord ϖ hϖ f s, (denomPunct ϖ hϖ f s)⁻¹}

/-- Generic overlap ring `L[x, f(x)⁻¹] ⊆ RatFunc L`. -/
def ringGen : Subalgebra (normRingOfIntegers L) (RatFunc L) :=
  Algebra.adjoin (normRingOfIntegers L) {ratC ((ϖ : L)⁻¹), ratX L, (denomGen (L := L) f)⁻¹}

/-- Chart ring indexed by `ChartIdx L f`. -/
def chartRing (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    ChartIdx L f → Subalgebra (normRingOfIntegers L) (RatFunc L)
  | Sum.inl _ => ringInf ϖ hϖ f hR2
  | Sum.inr (Sum.inl s) => ringSm ϖ hϖ f s
  | Sum.inr (Sum.inr t) => ringAn ϖ hϖ f t

omit [FiniteDimensional K L] in
lemma chartRing_finiteType (hR2 : 2 ≤ (polyRootSetIn L f).card) (i : ChartIdx L f) :
    Algebra.FiniteType (normRingOfIntegers L) (chartRing ϖ hϖ f hR2 i) := by
  rcases i with _ | s | t
  · exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
  · exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
  · exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)

/-! ### Section 3: Algebraic Identities for Factors, Galois Invariance, and Overlaps -/

omit [FiniteDimensional K L] in
lemma xCoord_sub_rootOffset (s : ProperCluster L f) (r : L) :
    xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r) =
      (ratX L - ratC r) / ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) := by
  dsimp only [xCoord, rootOffset]
  rw [map_div₀, ← sub_div, map_sub]; ring

omit [FiniteDimensional K L] in
lemma one_add_ext_mul_xCoord (s : ProperCluster L f) {r : L} (hr : r ∉ s.1) :
    1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s =
      (ratX L - ratC r) / ratC (finsetCenter s.1 - r) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hsr : finsetCenter s.1 - r ≠ 0 := sub_ne_zero.mpr fun h => hr (h ▸ finsetCenter_mem s.2.1.2.1)
  dsimp only [xCoord]
  rw [map_div₀, map_sub]
  have h1 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
  have h2 : ratC (finsetCenter s.1) - ratC r ≠ 0 := by rw [← map_sub]; exact (map_ne_zero _).mpr hsr
  field_simp [h1, h2]; ring

omit [FiniteDimensional K L] in
lemma one_sub_rootOffset_mul_zInf (hR2 : 2 ≤ (polyRootSetIn L f).card) (r : L) :
    1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2 =
      (ratX L - ratC r) / (ratX L - ratC (finsetCenter (rootProper f hR2).1)) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  dsimp only [zInfCoord, xCoord, rootOffset]
  rw [inv_div, map_div₀, map_sub]
  have h1 : ratX L - ratC (finsetCenter (rootProper f hR2).1) ≠ 0 := ratX_sub_ratC_ne_zero _
  have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) ≠ 0 :=
    (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
  field_simp [h1, h2]; ring

omit [FiniteDimensional K L] in
lemma one_sub_rootOffset_mul_vCoord (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (r : L) :
    1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t =
      (ratX L - ratC r) / (ratX L - ratC (finsetCenter t.1.1)) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  dsimp only [vCoord, rootOffset]
  rw [map_div₀, map_sub]
  have h1 : ratX L - ratC (finsetCenter t.1.1) ≠ 0 := ratX_sub_ratC_ne_zero _
  have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
  field_simp [h1, h2]; ring

omit [FiniteDimensional K L] in
lemma uCoord_sub_offset (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) (r : L) :
    uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) =
      (ratX L - ratC r) / ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) := by
  dsimp only [uCoord]; rw [map_div₀, ← sub_div, map_sub]; ring

omit [FiniteDimensional K L] in
lemma one_add_ext_mul_uCoord (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∉ (parentProper f t).1) :
    1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r)) *
        uCoord ϖ hϖ f t =
      (ratX L - ratC r) / ratC (finsetCenter t.1.1 - r) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hts : t.1.1 ⊆ (parentProper f t).1 :=
    (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
  have htr : finsetCenter t.1.1 - r ≠ 0 := sub_ne_zero.mpr fun h => hr (hts (h ▸ finsetCenter_mem t.1.2.1.2.1))
  dsimp only [uCoord]; rw [map_div₀, map_sub]
  have h1 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ≠ 0 :=
    (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
  have h2 : ratC (finsetCenter t.1.1) - ratC r ≠ 0 := by rw [← map_sub]; exact (map_ne_zero _).mpr htr
  field_simp [h1, h2]; ring

omit [FiniteDimensional K L] in
lemma denomInf_ne_zero (hR2 : 2 ≤ (polyRootSetIn L f).card) : denomInf ϖ hϖ f hR2 ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun r _ => by
    rw [one_sub_rootOffset_mul_zInf]; exact div_ne_zero (ratX_sub_ratC_ne_zero r) (ratX_sub_ratC_ne_zero _)

omit [FiniteDimensional K L] in
lemma denomSm_ne_zero (s : ProperCluster L f) : denomSm ϖ hϖ f s ≠ 0 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => ?_) (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
  · rw [xCoord_sub_rootOffset]
    exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  · rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2]
    exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((map_ne_zero _).mpr
      (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1)))

omit [FiniteDimensional K L] in
lemma denomPunct_ne_zero (s : ProperCluster L f) : denomPunct ϖ hϖ f s ≠ 0 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => ?_) (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
  · rw [xCoord_sub_rootOffset]
    exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  · rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2]
    exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((map_ne_zero _).mpr
      (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s.2.1.2.1)))

omit [FiniteDimensional K L] in
lemma denomAn_ne_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : denomAn ϖ hϖ f t ≠ 0 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hts : t.1.1 ⊆ (parentProper f t).1 :=
    (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => ?_)
    (Finset.prod_ne_zero_iff.mpr fun r _ => ?_)) (Finset.prod_ne_zero_iff.mpr fun r hr => ?_)
  · rw [one_sub_rootOffset_mul_vCoord]
    exact div_ne_zero (ratX_sub_ratC_ne_zero r) (ratX_sub_ratC_ne_zero _)
  · rw [uCoord_sub_offset]
    exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
  · rw [one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr).2]
    exact div_ne_zero (ratX_sub_ratC_ne_zero r) ((map_ne_zero _).mpr
      (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (hts (h ▸ finsetCenter_mem t.1.2.1.2.1))))

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma denomGen_ne_zero : denomGen (L := L) f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun r _ => ratX_sub_ratC_ne_zero r

omit [FiniteDimensional K L] in
/-- Each individual linear factor of `denomInf` is invertible in `ringInf`. -/
lemma inv_infFactor_mem_ringInf (hR2 : 2 ≤ (polyRootSetIn L f).card) {r : L} (hr : r ∈ polyRootSetIn L f) :
    (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2)⁻¹ ∈ ringInf ϖ hϖ f hR2 := by
  let g : L → RatFunc L := fun r' =>
    1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r') * zInfCoord ϖ hϖ f hR2
  have hmem : ∀ r' ∈ polyRootSetIn L f, g r' ∈ ringInf ϖ hϖ f hR2 :=
    fun r' hr' => sub_mem (one_mem _) (mul_mem
      (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f (rootProper f hR2) hr') _)
      (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hne : ∀ r' ∈ polyRootSetIn L f, g r' ≠ 0 := fun r' _ => by
    dsimp only [g]
    rw [one_sub_rootOffset_mul_zInf]
    exact div_ne_zero (ratX_sub_ratC_ne_zero _) (ratX_sub_ratC_ne_zero _)
  have hdinv : (denomInf ϖ hϖ f hR2)⁻¹ ∈ ringInf ϖ hϖ f hR2 :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hprod : denomInf ϖ hϖ f hR2 = g r * ∏ r' ∈ (polyRootSetIn L f).erase r, g r' :=
    (Finset.mul_prod_erase (polyRootSetIn L f) g hr).symm
  have hrest_ne : ∏ r' ∈ (polyRootSetIn L f).erase r, g r' ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r' hr' => hne r' (Finset.mem_of_mem_erase hr')
  have hEq : (g r)⁻¹ = (∏ r' ∈ (polyRootSetIn L f).erase r, g r') * (denomInf ϖ hϖ f hR2)⁻¹ := by
    rw [hprod, mul_inv, mul_left_comm, mul_inv_cancel₀ hrest_ne, mul_one]
  change (g r)⁻¹ ∈ ringInf ϖ hϖ f hR2
  rw [hEq]
  exact mul_mem (prod_mem fun r' hr' => hmem r' (Finset.mem_of_mem_erase hr')) hdinv

omit [FiniteDimensional K L] in
/-- Each individual factor of `denomSm` is invertible in `ringSm s`. -/
lemma inv_smFactors_mem_ringSm (s : ProperCluster L f) :
    (∀ r ∈ properChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))⁻¹ ∈ ringSm ϖ hϖ f s) ∧
    (∀ r ∈ (polyRootSetIn L f) \ s.1,
      (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s)⁻¹ ∈
        ringSm ϖ hϖ f s) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have h1mem : ∀ r ∈ properChildRoots f s, xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r) ∈ ringSm ϖ hϖ f s := fun r hr => by
    have hrs : r ∈ s.1 := by
      obtain ⟨t, ht, hrt⟩ := Finset.mem_biUnion.mp hr
      exact (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2.2.1).1 hrt
    exact sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f s hrs) _)
  have h2mem : ∀ r ∈ (polyRootSetIn L f) \ s.1,
      1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s ∈ ringSm ϖ hϖ f s :=
    fun r hr => add_mem (one_mem _) (mul_mem
      (ratC_mem_of_norm_le_one (norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).le _)
      (Algebra.subset_adjoin (Set.mem_insert _ _)))
  let P1 : RatFunc L := ∏ r ∈ properChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r))
  let P2 : RatFunc L := ∏ r ∈ (polyRootSetIn L f) \ s.1,
    (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s)
  have hp1_mem : P1 ∈ ringSm ϖ hϖ f s := prod_mem h1mem
  have hp2_mem : P2 ∈ ringSm ϖ hϖ f s := prod_mem h2mem
  have hdinv : (P1 * P2)⁻¹ ∈ ringSm ϖ hϖ f s :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hp1_ne : P1 ≠ 0 := left_ne_zero_of_mul (denomSm_ne_zero ϖ hϖ f s)
  have hp2_ne : P2 ≠ 0 := right_ne_zero_of_mul (denomSm_ne_zero ϖ hϖ f s)
  have hp1_inv : P1⁻¹ ∈ ringSm ϖ hϖ f s := by
    have hEq : P1⁻¹ = P2 * (P1 * P2)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hp2_ne, mul_one]
    rw [hEq]; exact mul_mem hp2_mem hdinv
  have hp2_inv : P2⁻¹ ∈ ringSm ϖ hϖ f s := by
    have hEq : P2⁻¹ = P1 * (P1 * P2)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp1_ne, one_mul]
    rw [hEq]; exact mul_mem hp1_mem hdinv
  refine ⟨fun r hr => inv_mem_of_prod_inv_mem' _ h1mem (fun r' _ => by
      rw [xCoord_sub_rootOffset]; exact div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
      hp1_inv hr,
    fun r hr => inv_mem_of_prod_inv_mem' _ h2mem (fun r' hr' => by
      rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr').2]
      exact div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr
        (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr').2 (h ▸ finsetCenter_mem s.2.1.2.1))))
      hp2_inv hr⟩

omit [FiniteDimensional K L] in
/-- Each individual factor of `denomAn t` is invertible in `ringAn t`. -/
lemma inv_anFactors_mem_ringAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (∀ r ∈ t.1.1, (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)⁻¹ ∈ ringAn ϖ hϖ f t) ∧
    (∀ r ∈ (parentProper f t).1 \ t.1.1,
      (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)))⁻¹ ∈
        ringAn ϖ hϖ f t) ∧
    (∀ r ∈ (polyRootSetIn L f) \ (parentProper f t).1,
      (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r)) *
        uCoord ϖ hϖ f t)⁻¹ ∈ ringAn ϖ hϖ f t) := by
  let s := parentProper f t
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hts : t.1.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
  have h1m : ∀ r ∈ t.1.1, 1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t ∈ ringAn ϖ hϖ f t :=
    fun r hr => sub_mem (one_mem _) (mul_mem
      (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f t.1 hr) _)
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have h2m : ∀ r ∈ s.1 \ t.1.1,
      uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ∈ ringAn ϖ hϖ f t :=
    fun r hr => sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) (ratC_mem_of_norm_le_one (by
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
      exact (div_le_one (clusterDiam_pos f s)).mpr
        (norm_sub_le_clusterDiam f s (Finset.mem_sdiff.mp hr).1 (hts (finsetCenter_mem t.1.2.1.2.1)))) _)
  have h3m : ∀ r ∈ (polyRootSetIn L f) \ s.1,
      1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t ∈ ringAn ϖ hϖ f t :=
    fun r hr => add_mem (one_mem _) (mul_mem (ratC_mem_of_norm_le_one (by
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
      have hlt := clusterDiam_lt_norm_sub_ext f s (hts (finsetCenter_mem t.1.2.1.2.1))
        (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
      exact (div_le_one (lt_of_lt_of_le (clusterDiam_pos f s) hlt.le)).mpr hlt.le) _)
      (Algebra.subset_adjoin (Set.mem_insert _ _)))
  let P1 := ∏ r ∈ t.1.1, (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t)
  let P2 := ∏ r ∈ s.1 \ t.1.1, (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s))
  let P3 := ∏ r ∈ (polyRootSetIn L f) \ s.1,
    (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t)
  have hP1m : P1 ∈ ringAn ϖ hϖ f t := prod_mem h1m
  have hP2m : P2 ∈ ringAn ϖ hϖ f t := prod_mem h2m
  have hP3m : P3 ∈ ringAn ϖ hϖ f t := prod_mem h3m
  have hdinv : (denomAn ϖ hϖ f t)⁻¹ ∈ ringAn ϖ hϖ f t :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hdne : P1 * P2 * P3 ≠ 0 := denomAn_ne_zero ϖ hϖ f t
  have hP1ne : P1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hdne)
  have hP2ne : P2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hdne)
  have hP3ne : P3 ≠ 0 := right_ne_zero_of_mul hdne
  have hP1i : P1⁻¹ ∈ ringAn ϖ hϖ f t := by
    have : P1⁻¹ = (P2 * P3) * (P1 * P2 * P3)⁻¹ := by field_simp [hP1ne, hP2ne, hP3ne]
    rw [this]; exact mul_mem (mul_mem hP2m hP3m) hdinv
  have hP2i : P2⁻¹ ∈ ringAn ϖ hϖ f t := by
    have : P2⁻¹ = (P1 * P3) * (P1 * P2 * P3)⁻¹ := by field_simp [hP1ne, hP2ne, hP3ne]
    rw [this]; exact mul_mem (mul_mem hP1m hP3m) hdinv
  have hP3i : P3⁻¹ ∈ ringAn ϖ hϖ f t := by
    have : P3⁻¹ = (P1 * P2) * (P1 * P2 * P3)⁻¹ := by field_simp [hP1ne, hP2ne, hP3ne]
    rw [this]; exact mul_mem (mul_mem hP1m hP2m) hdinv
  refine ⟨fun r hr => inv_mem_of_prod_inv_mem' _ h1m (fun r' _ => by
      rw [one_sub_rootOffset_mul_vCoord]; exact div_ne_zero (ratX_sub_ratC_ne_zero _) (ratX_sub_ratC_ne_zero _)) hP1i hr,
    fun r hr => inv_mem_of_prod_inv_mem' _ h2m (fun r' _ => by
      rw [uCoord_sub_offset]; exact div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))) hP2i hr,
    fun r hr => inv_mem_of_prod_inv_mem' _ h3m (fun r' hr' => by
      rw [one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr').2]
      exact div_ne_zero (ratX_sub_ratC_ne_zero _) ((map_ne_zero _).mpr
        (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr').2 (hts (h ▸ finsetCenter_mem t.1.2.1.2.1))))) hP3i hr⟩

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma galRatFunc_mem_of_generators (τ : L ≃ₐ[K] L)
    {S : Set (RatFunc L)} {B : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    (hS : ∀ y ∈ S, galRatFunc τ y ∈ B) :
    ∀ y ∈ Algebra.adjoin (normRingOfIntegers L) S, galRatFunc τ y ∈ B := by
  intro y hy
  refine Algebra.adjoin_induction hS (fun r => ?_)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact mul_mem h1 h2) hy
  rw [galRatFunc_algebraMap_int]; exact B.algebraMap_mem _

private lemma galRatFunc_mem_ringInf (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (τ : L ≃ₐ[K] L) {y : RatFunc L} (hy : y ∈ ringInf ϖ hϖ f hR2) :
    galRatFunc τ y ∈ ringInf ϖ hϖ f hR2 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hc_norm : ‖τ (ϖ : L) / (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  have hpow_norm : ∀ d : ℤ, ‖(τ (ϖ : L) / (ϖ : L)) ^ d‖ = 1 := fun d => by
    rw [norm_zpow, hc_norm, one_zpow]
  have hτr_mem : τ (finsetCenter (rootProper f hR2).1) ∈ polyRootSetIn L f :=
    (Finset.ext_iff.mp (polyRootSetIn_image_galois L f τ) _).mp
      (Finset.mem_image_of_mem τ (finsetCenter_mem (rootProper f hR2).2.1.2.1))
  refine galRatFunc_mem_of_generators τ ?_ y hy
  rintro x (rfl | rfl)
  · have hz_eq : galRatFunc τ (zInfCoord ϖ hϖ f hR2) =
        ratC ((τ (ϖ : L) / (ϖ : L)) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) *
        zInfCoord ϖ hϖ f hR2 *
        (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) (τ (finsetCenter (rootProper f hR2).1))) *
          zInfCoord ϖ hϖ f hR2)⁻¹ := by
      rw [one_sub_rootOffset_mul_zInf]
      dsimp only [zInfCoord, xCoord]
      rw [inv_div, map_div₀, map_sub, galRatFunc_ratX, galRatFunc_ratC, galRatFunc_ratC,
        map_zpow₀, inv_div, div_zpow, map_div₀]
      have h1 : ratX L - ratC (τ (finsetCenter (rootProper f hR2).1)) ≠ 0 := ratX_sub_ratC_ne_zero _
      have h2 : ratX L - ratC (finsetCenter (rootProper f hR2).1) ≠ 0 := ratX_sub_ratC_ne_zero _
      have h3 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (rootProper f hR2)) ≠ 0 :=
        (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
      field_simp [h1, h2, h3]
    rw [hz_eq]
    exact mul_mem (mul_mem (ratC_mem_of_norm_le_one (hpow_norm _).le _)
      (Algebra.subset_adjoin (Set.mem_insert _ _)))
      (inv_infFactor_mem_ringInf ϖ hϖ f hR2 hτr_mem)
  · rw [map_inv₀]
    have hprod : galRatFunc τ (denomInf ϖ hϖ f hR2) =
        ∏ r ∈ polyRootSetIn L f,
          ((1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2) /
           (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) (τ (finsetCenter (rootProper f hR2).1))) *
             zInfCoord ϖ hϖ f hR2)) := by
      dsimp only [denomInf]
      rw [map_prod]
      trans ∏ r ∈ (polyRootSetIn L f).image τ,
        ((1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2) /
         (1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) (τ (finsetCenter (rootProper f hR2).1))) *
           zInfCoord ϖ hϖ f hR2))
      · rw [Finset.prod_image (fun _ _ _ _ h => τ.injective h)]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [one_sub_rootOffset_mul_zInf, map_div₀, map_sub, map_sub, galRatFunc_ratX,
          galRatFunc_ratC, galRatFunc_ratC, one_sub_rootOffset_mul_zInf, one_sub_rootOffset_mul_zInf,
          div_div_div_cancel_right₀ (ratX_sub_ratC_ne_zero _)]
      · exact Finset.prod_congr (polyRootSetIn_image_galois L f τ) fun _ _ => rfl
    rw [hprod, ← Finset.prod_inv_distrib]
    refine prod_mem fun r hr => ?_
    rw [inv_div, div_eq_mul_inv]
    exact mul_mem (sub_mem (one_mem _) (mul_mem
      (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f (rootProper f hR2) hτr_mem) _)
      (Algebra.subset_adjoin (Set.mem_insert _ _))))
      (inv_infFactor_mem_ringInf ϖ hϖ f hR2 hr)

private lemma galRatFunc_mem_ringSm (τ : L ≃ₐ[K] L) (s : ProperCluster L f)
    {y : RatFunc L} (hy : y ∈ ringSm ϖ hϖ f s) :
    galRatFunc τ y ∈ ringSm ϖ hϖ f (properClusterAction τ s) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hc_norm : ‖τ (ϖ : L) / (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  have hcinv_norm : ‖(ϖ : L) / τ (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  have hpow_norm : ∀ d : ℤ, ‖(τ (ϖ : L) / (ϖ : L)) ^ d‖ = 1 := fun d => by
    rw [norm_zpow, hc_norm, one_zpow]
  let s' := properClusterAction τ s
  have hdep : clusterDepth ϖ hϖ f s' = clusterDepth ϖ hϖ f s := clusterDepth_galois ϖ hϖ f τ s
  refine galRatFunc_mem_of_generators τ ?_ y hy
  rintro x (rfl | rfl)
  · have hx_eq : galRatFunc τ (xCoord ϖ hϖ f s) =
        ratC (((ϖ : L) / τ (ϖ : L)) ^ clusterDepth ϖ hϖ f s) *
          (xCoord ϖ hϖ f s' - ratC (rootOffset ϖ hϖ f s' (τ (finsetCenter s.1)))) := by
      rw [xCoord_sub_rootOffset]
      dsimp only [xCoord]
      rw [map_div₀, map_sub, galRatFunc_ratX, galRatFunc_ratC, galRatFunc_ratC, map_zpow₀,
        hdep, div_zpow, map_div₀]
      have h1 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
      have h2 : ratC (τ (ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 :=
        (map_ne_zero _).mpr (zpow_ne_zero _ ((map_ne_zero_iff _ τ.injective).mpr hϖ_ne))
      field_simp [h1, h2]
    rw [hx_eq]
    exact mul_mem (ratC_mem_of_norm_le_one (by rw [norm_zpow, hcinv_norm, one_zpow]) _)
      (sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
        (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f s'
          (Finset.mem_image_of_mem τ (finsetCenter_mem s.2.1.2.1))) _))
  · rw [map_inv₀]
    have hch_img : (properChildRoots f s).image τ = properChildRoots f s' := by
      ext a
      simp only [Finset.mem_image, properChildRoots, Finset.mem_biUnion, Finset.mem_filter,
        id_eq, clusterChildren, Finset.mem_powerset]
      constructor
      · rintro ⟨r, ⟨w, ⟨⟨_, hw⟩, hw2⟩, hrw⟩, rfl⟩
        exact ⟨w.image τ, ⟨⟨((isChildCluster_image_galois_iff L f τ).mpr hw).2.1.1,
          (isChildCluster_image_galois_iff L f τ).mpr hw⟩,
          by rw [Finset.card_image_of_injective _ τ.injective]; exact hw2⟩, Finset.mem_image_of_mem τ hrw⟩
      · rintro ⟨w', ⟨⟨_, hw'⟩, hw'2⟩, haw'⟩
        let w := w'.image τ.symm
        have hw_eq : w.image τ = w' := by
          ext z
          simp only [w, Finset.mem_image]
          exact ⟨by rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩; rwa [τ.apply_symm_apply],
            fun hz => ⟨τ.symm z, ⟨z, hz, rfl⟩, τ.apply_symm_apply z⟩⟩
        have hw : IsChildCluster (polyRootSetIn L f) s.1 w :=
          (isChildCluster_image_galois_iff L f τ).mp (hw_eq.symm ▸ hw')
        obtain ⟨r, hrw, rfl⟩ := Finset.mem_image.mp (hw_eq.symm ▸ haw')
        exact ⟨r, ⟨w, ⟨⟨hw.2.1.1, hw⟩, by
          rw [← Finset.card_image_of_injective w τ.injective, hw_eq]; exact hw'2⟩, hrw⟩, rfl⟩
    have hsdiff_img : ((polyRootSetIn L f) \ s.1).image τ = (polyRootSetIn L f) \ s'.1 := by
      ext a; simp only [Finset.mem_image, Finset.mem_sdiff, s', properClusterAction]
      constructor
      · rintro ⟨r, ⟨hR, hns⟩, rfl⟩
        exact ⟨by rw [← polyRootSetIn_image_galois L f τ]; exact Finset.mem_image_of_mem τ hR,
          fun ⟨r', hr', h⟩ => hns (τ.injective h ▸ hr')⟩
      · rintro ⟨hR, hns⟩
        rw [← polyRootSetIn_image_galois L f τ] at hR
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hR
        exact ⟨r, ⟨hr, fun hs => hns ⟨r, hs, rfl⟩⟩, rfl⟩
    dsimp only [denomSm]
    rw [map_mul, mul_inv, map_prod, map_prod, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    have hsm := inv_smFactors_mem_ringSm ϖ hϖ f s'
    refine mul_mem (prod_mem fun r hr => ?_) (prod_mem fun r hr => ?_)
    · have hfac : (galRatFunc τ (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)))⁻¹ =
          ratC ((τ (ϖ : L) / (ϖ : L)) ^ clusterDepth ϖ hϖ f s) *
            (xCoord ϖ hϖ f s' - ratC (rootOffset ϖ hϖ f s' (τ r)))⁻¹ := by
        rw [xCoord_sub_rootOffset, xCoord_sub_rootOffset, map_div₀, map_sub, galRatFunc_ratX,
          galRatFunc_ratC, galRatFunc_ratC, map_zpow₀, hdep, inv_div, inv_div, div_zpow, map_div₀]
        have h1 : ratX L - ratC (τ r) ≠ 0 := ratX_sub_ratC_ne_zero _
        have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        field_simp [h1, h2]
      rw [hfac]
      exact mul_mem (ratC_mem_of_norm_le_one (hpow_norm _).le _)
        (hsm.1 (τ r) (hch_img ▸ Finset.mem_image_of_mem τ hr))
    · have hτr_mem : τ r ∈ (polyRootSetIn L f) \ s'.1 := hsdiff_img ▸ Finset.mem_image_of_mem τ hr
      have hrat_norm : ‖(τ (finsetCenter s.1) - τ r) / (finsetCenter s'.1 - τ r)‖ = 1 :=
        norm_eq_one_of_norm_sub_lt_one norm_one
          (cluster_ext_diff_ratio_lt_one f s' (Finset.mem_image_of_mem τ (finsetCenter_mem s.2.1.2.1))
            (finsetCenter_mem s'.2.1.2.1) (Finset.mem_sdiff.mp hτr_mem).1 (Finset.mem_sdiff.mp hτr_mem).2)
      have hfac : (galRatFunc τ (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) *
            xCoord ϖ hϖ f s))⁻¹ =
          ratC ((τ (finsetCenter s.1) - τ r) / (finsetCenter s'.1 - τ r)) *
          (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s' / (finsetCenter s'.1 - τ r)) * xCoord ϖ hϖ f s')⁻¹ := by
        rw [one_add_ext_mul_xCoord ϖ hϖ f s (Finset.mem_sdiff.mp hr).2,
          one_add_ext_mul_xCoord ϖ hϖ f s' (Finset.mem_sdiff.mp hτr_mem).2,
          map_div₀, map_sub (galRatFunc τ), galRatFunc_ratX, galRatFunc_ratC, galRatFunc_ratC,
          map_sub τ, inv_div, inv_div, map_div₀]
        have h1 : ratX L - ratC (τ r) ≠ 0 := ratX_sub_ratC_ne_zero _
        have h2 : ratC (finsetCenter s'.1 - τ r) ≠ 0 := (map_ne_zero _).mpr
          (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hτr_mem).2 (h ▸ finsetCenter_mem s'.2.1.2.1))
        field_simp [h1, h2]
      rw [hfac]
      exact mul_mem (ratC_mem_of_norm_le_one hrat_norm.le _) (hsm.2 (τ r) hτr_mem)

private lemma galRatFunc_mem_ringAn (τ : L ≃ₐ[K] L)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {y : RatFunc L} (hy : y ∈ ringAn ϖ hϖ f t) :
    galRatFunc τ y ∈ ringAn ϖ hϖ f ⟨properClusterAction τ t.1, properCluster_ne_root_image τ t.2⟩ := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hc_norm : ‖τ (ϖ : L) / (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  have hcinv_norm : ‖(ϖ : L) / τ (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  have hpow_norm : ∀ d : ℤ, ‖(τ (ϖ : L) / (ϖ : L)) ^ d‖ = 1 := fun d => by
    rw [norm_zpow, hc_norm, one_zpow]
  let t' : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } :=
    ⟨properClusterAction τ t.1, properCluster_ne_root_image τ t.2⟩
  have hs'_eq : parentProper f t' = properClusterAction τ (parentProper f t) :=
    Subtype.ext (clusterParent_image_galois L f τ t.1.2.1 t.2)
  have hdep_s : clusterDepth ϖ hϖ f (parentProper f t') = clusterDepth ϖ hϖ f (parentProper f t) :=
    hs'_eq ▸ clusterDepth_galois ϖ hϖ f τ (parentProper f t)
  have hdep_t : clusterDepth ϖ hϖ f t'.1 = clusterDepth ϖ hϖ f t.1 :=
    clusterDepth_galois ϖ hϖ f τ t.1
  have han := inv_anFactors_mem_ringAn ϖ hϖ f t'
  have hτrt_mem : τ (finsetCenter t.1.1) ∈ t'.1.1 :=
    Finset.mem_image_of_mem τ (finsetCenter_mem t.1.2.1.2.1)
  refine galRatFunc_mem_of_generators τ ?_ y hy
  rintro x (rfl | rfl | rfl)
  · have hu_eq : galRatFunc τ (uCoord ϖ hϖ f t) =
        ratC (((ϖ : L) / τ (ϖ : L)) ^ clusterDepth ϖ hϖ f (parentProper f t)) * uCoord ϖ hϖ f t' *
          (1 - ratC (rootOffset ϖ hϖ f t'.1 (τ (finsetCenter t.1.1))) * vCoord ϖ hϖ f t') := by
      rw [one_sub_rootOffset_mul_vCoord]
      dsimp only [uCoord]
      rw [map_div₀, map_sub, galRatFunc_ratX, galRatFunc_ratC, galRatFunc_ratC, map_zpow₀,
        hdep_s, div_zpow, map_div₀]
      have h1 : ratX L - ratC (finsetCenter t'.1.1) ≠ 0 := ratX_sub_ratC_ne_zero _
      have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ≠ 0 :=
        (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
      have h3 : ratC (τ (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ≠ 0 :=
        (map_ne_zero _).mpr (zpow_ne_zero _ ((map_ne_zero_iff _ τ.injective).mpr hϖ_ne))
      field_simp [h1, h2, h3]
    rw [hu_eq]
    exact mul_mem (mul_mem (ratC_mem_of_norm_le_one (by rw [norm_zpow, hcinv_norm, one_zpow]) _)
      (Algebra.subset_adjoin (Set.mem_insert _ _)))
      (sub_mem (one_mem _) (mul_mem
        (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f t'.1 hτrt_mem) _)
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  · have hv_eq : galRatFunc τ (vCoord ϖ hϖ f t) =
        ratC ((τ (ϖ : L) / (ϖ : L)) ^ clusterDepth ϖ hϖ f t.1) * vCoord ϖ hϖ f t' *
          (1 - ratC (rootOffset ϖ hϖ f t'.1 (τ (finsetCenter t.1.1))) * vCoord ϖ hϖ f t')⁻¹ := by
      rw [one_sub_rootOffset_mul_vCoord]
      dsimp only [vCoord]
      rw [map_div₀, map_sub, galRatFunc_ratX, galRatFunc_ratC, galRatFunc_ratC, map_zpow₀,
        inv_div, hdep_t, div_zpow, map_div₀]
      have h1 : ratX L - ratC (τ (finsetCenter t.1.1)) ≠ 0 := ratX_sub_ratC_ne_zero _
      have h2 : ratX L - ratC (finsetCenter t'.1.1) ≠ 0 := ratX_sub_ratC_ne_zero _
      have h3 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
      field_simp [h1, h2, h3]
    rw [hv_eq]
    exact mul_mem (mul_mem (ratC_mem_of_norm_le_one (hpow_norm _).le _)
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (han.1 _ hτrt_mem)
  · rw [map_inv₀]
    have hs'_val : (parentProper f t').1 = (parentProper f t).1.image τ :=
      congrArg Subtype.val hs'_eq
    have hsdiff1 : ((parentProper f t).1 \ t.1.1).image τ = (parentProper f t').1 \ t'.1.1 := by
      rw [hs'_val]
      ext a; simp only [Finset.mem_image, Finset.mem_sdiff, t', properClusterAction]
      constructor
      · rintro ⟨r, ⟨hs, hnt⟩, rfl⟩
        exact ⟨⟨r, hs, rfl⟩, fun ⟨r', hr', h⟩ => hnt (τ.injective h ▸ hr')⟩
      · rintro ⟨⟨r, hr, rfl⟩, hnt⟩
        exact ⟨r, ⟨hr, fun ht => hnt ⟨r, ht, rfl⟩⟩, rfl⟩
    have hsdiff2 : ((polyRootSetIn L f) \ (parentProper f t).1).image τ =
        (polyRootSetIn L f) \ (parentProper f t').1 := by
      rw [hs'_val]
      ext a; simp only [Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨r, ⟨hR, hns⟩, rfl⟩
        exact ⟨by rw [← polyRootSetIn_image_galois L f τ]; exact Finset.mem_image_of_mem τ hR,
          fun ⟨r', hr', h⟩ => hns (τ.injective h ▸ hr')⟩
      · rintro ⟨hR, hns⟩
        rw [← polyRootSetIn_image_galois L f τ] at hR
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hR
        exact ⟨r, ⟨hr, fun hs => hns ⟨r, hs, rfl⟩⟩, rfl⟩
    dsimp only [denomAn]
    rw [map_mul, map_mul, mul_inv, mul_inv, map_prod, map_prod, map_prod,
      ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine mul_mem (mul_mem (prod_mem fun r hr => ?_) (prod_mem fun r hr => ?_)) (prod_mem fun r hr => ?_)
    · have hfac : (galRatFunc τ (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t))⁻¹ =
          (1 - ratC (rootOffset ϖ hϖ f t'.1 (τ (finsetCenter t.1.1))) * vCoord ϖ hϖ f t') *
          (1 - ratC (rootOffset ϖ hϖ f t'.1 (τ r)) * vCoord ϖ hϖ f t')⁻¹ := by
        rw [one_sub_rootOffset_mul_vCoord, one_sub_rootOffset_mul_vCoord, one_sub_rootOffset_mul_vCoord,
          map_div₀, map_sub, map_sub, galRatFunc_ratX, galRatFunc_ratC, galRatFunc_ratC,
          inv_div, inv_div]
        have h1 := ratX_sub_ratC_ne_zero (τ r)
        have h2 := ratX_sub_ratC_ne_zero (finsetCenter t'.1.1)
        field_simp [h1, h2]
      rw [hfac]
      exact mul_mem (sub_mem (one_mem _) (mul_mem
        (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f t'.1 hτrt_mem) _)
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
        (han.1 (τ r) (Finset.mem_image_of_mem τ hr))
    · have hfac : (galRatFunc τ (uCoord ϖ hϖ f t -
            ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t))))⁻¹ =
          ratC ((τ (ϖ : L) / (ϖ : L)) ^ clusterDepth ϖ hϖ f (parentProper f t)) *
          (uCoord ϖ hϖ f t' -
            ratC ((τ r - finsetCenter t'.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t')))⁻¹ := by
        rw [uCoord_sub_offset, uCoord_sub_offset, map_div₀, map_sub, galRatFunc_ratX,
          galRatFunc_ratC, galRatFunc_ratC, map_zpow₀, hdep_s, inv_div, inv_div, div_zpow, map_div₀]
        have h1 := ratX_sub_ratC_ne_zero (τ r)
        have h2 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) ≠ 0 :=
          (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
        field_simp [h1, h2]
      rw [hfac]
      exact mul_mem (ratC_mem_of_norm_le_one (hpow_norm _).le _)
        (han.2.1 (τ r) (hsdiff1 ▸ Finset.mem_image_of_mem τ hr))
    · have hτr_mem : τ r ∈ (polyRootSetIn L f) \ (parentProper f t').1 :=
        hsdiff2 ▸ Finset.mem_image_of_mem τ hr
      have hts' : t'.1.1 ⊆ (parentProper f t').1 :=
        (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t'.1.2.1 t'.2).2.2.1).1
      have hrat_norm : ‖(τ (finsetCenter t.1.1) - τ r) / (finsetCenter t'.1.1 - τ r)‖ = 1 :=
        norm_eq_one_of_norm_sub_lt_one norm_one
          (cluster_ext_diff_ratio_lt_one f (parentProper f t') (hts' hτrt_mem)
            (hts' (finsetCenter_mem t'.1.2.1.2.1))
            (Finset.mem_sdiff.mp hτr_mem).1 (Finset.mem_sdiff.mp hτr_mem).2)
      have hfac : (galRatFunc τ (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) /
            (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t))⁻¹ =
          ratC ((τ (finsetCenter t.1.1) - τ r) / (finsetCenter t'.1.1 - τ r)) *
          (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t') /
            (finsetCenter t'.1.1 - τ r)) * uCoord ϖ hϖ f t')⁻¹ := by
        rw [one_add_ext_mul_uCoord ϖ hϖ f t (Finset.mem_sdiff.mp hr).2,
          one_add_ext_mul_uCoord ϖ hϖ f t' (Finset.mem_sdiff.mp hτr_mem).2,
          map_div₀, map_sub (galRatFunc τ), galRatFunc_ratX, galRatFunc_ratC, galRatFunc_ratC,
          map_sub τ, inv_div, inv_div, map_div₀]
        have h1 := ratX_sub_ratC_ne_zero (τ r)
        have h2 : ratC (finsetCenter t'.1.1 - τ r) ≠ 0 := (map_ne_zero _).mpr
          (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hτr_mem).2 (hts' (h ▸ finsetCenter_mem t'.1.2.1.2.1)))
        field_simp [h1, h2]
      rw [hfac]
      exact mul_mem (ratC_mem_of_norm_le_one hrat_norm.le _) (han.2.2 (τ r) hτr_mem)

/-- **Exact `Gal(L/K)`-invariance of every chart ring inside `RatFunc L`**. -/
theorem chartRing_galois_iff (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : L ≃ₐ[K] L) (i : ChartIdx L f) (x : RatFunc L) :
    x ∈ chartRing ϖ hϖ f hR2 (chartIdxEquiv f σ i) ↔
      galRatFunc σ⁻¹ x ∈ chartRing ϖ hϖ f hR2 i := by
  have hfwd : ∀ (τ : L ≃ₐ[K] L) (j : ChartIdx L f) (y : RatFunc L),
      y ∈ chartRing ϖ hϖ f hR2 j → galRatFunc τ y ∈ chartRing ϖ hϖ f hR2 (chartIdxEquiv f τ j) := by
    intro τ j y hy
    rcases j with _ | s | t
    · exact galRatFunc_mem_ringInf ϖ hϖ f hR2 τ hy
    · exact galRatFunc_mem_ringSm ϖ hϖ f τ s hy
    · exact galRatFunc_mem_ringAn ϖ hϖ f τ t hy
  constructor
  · intro hx
    have h := hfwd σ⁻¹ (chartIdxEquiv f σ i) x hx
    rwa [show chartIdxEquiv f σ⁻¹ (chartIdxEquiv f σ i) = i by
      rw [← Equiv.trans_apply, ← chartIdxEquiv_mul, inv_mul_cancel, chartIdxEquiv_one]; rfl] at h
  · intro hx
    have h := hfwd σ i (galRatFunc σ⁻¹ x) hx
    have hinv : galRatFunc σ (galRatFunc σ⁻¹ x) = x := by
      change ((galRatFunc σ⁻¹).trans (galRatFunc σ)) x = x
      rw [← galRatFunc_mul, mul_inv_cancel, galRatFunc_one]; rfl
    rwa [hinv] at h

end ChartRings

end SimplyBranched.Conductors.DDMM
