/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterChartOverlaps
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Properness of the Cluster-Tree Model `ℳ → Spec 𝒪_L`

Proves the helper lemmas and Case 1 (`valuative_lift_from_sm_varpi_zero`) for
`clusterModelStr_isProper : IsProper (clusterModelStr ϖ hϖ f hR2)` using
`IsProper.of_valuativeCriterion` (`Mathlib.AlgebraicGeometry.ValuativeCriterion`).
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section ClusterModelProper

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)} [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])
  (hR2 : 2 ≤ (polyRootSetIn L f).card)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
/-- Extract a ring hom `A →+* V` from `φ : A →+* K_v` once every generator of `A` maps into `V`
and `φ` extends `ψ : 𝒪_L →+* V`. -/
lemma lift_subalgebra_to_valRing {V K_v : Type u} [CommRing V] [IsDomain V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    (ψ : normRingOfIntegers L →+* V)
    {A : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    (φ : A →+* K_v)
    (hcompat : ∀ r : normRingOfIntegers L, φ (algebraMap (normRingOfIntegers L) A r) = algebraMap V K_v (ψ r))
    {S : Set (RatFunc L)} (hA : A = Algebra.adjoin (normRingOfIntegers L) S)
    (hS : ∀ y : RatFunc L, ∀ hy : y ∈ S, ∃ v : V, algebraMap V K_v v = φ ⟨y, hA ▸ Algebra.subset_adjoin hy⟩) :
    ∃ θ : A →+* V, (algebraMap V K_v).comp θ = φ ∧
      ∀ r : normRingOfIntegers L, θ (algebraMap (normRingOfIntegers L) A r) = ψ r := by
  have hinj : Function.Injective (algebraMap V K_v) := IsFractionRing.injective V K_v
  have hall : ∀ a : A, ∃ v : V, algebraMap V K_v v = φ a := by
    intro a
    have ha : a.1 ∈ Algebra.adjoin (normRingOfIntegers L) S := hA ▸ a.2
    suffices hs : ∀ x : RatFunc L, ∀ hx : x ∈ Algebra.adjoin (normRingOfIntegers L) S,
        ∃ v : V, algebraMap V K_v v = φ ⟨x, hA ▸ hx⟩ from hs a.1 ha
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy; exact hS y hy
    · intro r; exact ⟨ψ r, (hcompat r).symm⟩
    · rintro x₁ x₂ hx₁ hx₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
      refine ⟨v₁ + v₂, ?_⟩
      rw [map_add, hv₁, hv₂, ← φ.map_add]; rfl
    · rintro x₁ x₂ hx₁ hx₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
      refine ⟨v₁ * v₂, ?_⟩
      rw [map_mul, hv₁, hv₂, ← φ.map_mul]; rfl
  choose θfun hθfun using hall
  let θ : A →+* V :=
    { toFun := θfun
      map_one' := hinj (by rw [hθfun 1, φ.map_one, map_one])
      map_mul' := fun x y => hinj (by rw [hθfun (x * y), φ.map_mul, map_mul, hθfun x, hθfun y])
      map_zero' := hinj (by rw [hθfun 0, φ.map_zero, map_zero])
      map_add' := fun x y => hinj (by rw [hθfun (x + y), φ.map_add, map_add, hθfun x, hθfun y]) }
  refine ⟨θ, RingHom.ext fun a => hθfun a, fun r => hinj ((hθfun _).trans (hcompat r))⟩

private lemma hasLift_of_sup_hom_glue {R F V K_v : Type u} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing V] [IsDomain V] [ValuationRing V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    (D : SubringGlueData R F)
    {i₁ : Spec (.of K_v) ⟶ D.glued} {i₂ : Spec (.of V) ⟶ Spec (.of R)}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v))) D.str i₂)
    (ψ : R →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (i j : D.J)
    (φ : D.A i →+* K_v) (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ D.ι i)
    (θ : D.A j →+* V) (hθ_ψ : ∀ r : R, θ (algebraMap R (D.A j) r) = ψ r)
    (φ_sup : (D.A i ⊔ D.A j : Subalgebra R F) →+* K_v)
    (hφ_left : φ_sup.comp (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j)).toRingHom = φ)
    (hφ_right : φ_sup.comp (Subalgebra.inclusion (le_sup_right : D.A j ≤ D.A i ⊔ D.A j)).toRingHom =
      (algebraMap V K_v).comp θ) :
    hsq.HasLift := by
  refine ⟨⟨{
    l := Spec.map (CommRingCat.ofHom θ) ≫ D.ι j
    fac_left := by
      rw [hi₁, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hφ_right, ← hφ_left]
      have hL : Spec.map (CommRingCat.ofHom (φ_sup.comp
          (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j)).toRingHom)) ≫ D.ι i =
          Spec.map (CommRingCat.ofHom φ_sup) ≫ D.toSchemeGlueData.f i j ≫ D.ι i := by
        dsimp only [SubringGlueData.toSchemeGlueData]
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hR : Spec.map (CommRingCat.ofHom (φ_sup.comp
          (Subalgebra.inclusion (le_sup_right : D.A j ≤ D.A i ⊔ D.A j)).toRingHom)) ≫ D.ι j =
          Spec.map (CommRingCat.ofHom φ_sup) ≫
            D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i ≫ D.ι j := by
        dsimp only [SubringGlueData.toSchemeGlueData]
        rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (· ≫ D.ι j) (congrArg Spec.map (congrArg CommRingCat.ofHom (RingHom.ext fun _ => rfl)))
      exact hR.trans ((congrArg (Spec.map (CommRingCat.ofHom φ_sup) ≫ ·)
        (D.toSchemeGlueData.glue_condition i j)).trans hL.symm)
    fac_right := by
      rw [Category.assoc, D.ι_str j, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hi₂]
      exact congrArg Spec.map (congrArg CommRingCat.ofHom (RingHom.ext hθ_ψ)) }⟩⟩

/-- Helper: build a `CommSq.HasLift` from a chart `j`, a ring hom `θ : chartRing j →+* V`, and a
ring hom `φ_sup : chartRing i ⊔ chartRing j →+* K_v` extending both `φ` and `algebraMap V K_v ∘ θ`. -/
lemma hasLift_of_sup_hom {V K_v : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2}
    {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v)))
      (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V)
    (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (i j : ChartIdx L f)
    (φ : chartRing ϖ hϖ f hR2 i →+* K_v)
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι i)
    (θ : chartRing ϖ hϖ f hR2 j →+* V)
    (hθ_ψ : ∀ r : normRingOfIntegers L, θ (algebraMap _ _ r) = ψ r)
    (φ_sup : (chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j :
      Subalgebra (normRingOfIntegers L) (RatFunc L)) →+* K_v)
    (hφ_left : φ_sup.comp (Subalgebra.inclusion (le_sup_left : chartRing ϖ hϖ f hR2 i ≤ _)).toRingHom = φ)
    (hφ_right : φ_sup.comp (Subalgebra.inclusion (le_sup_right : chartRing ϖ hϖ f hR2 j ≤ _)).toRingHom =
      (algebraMap V K_v).comp θ) :
    hsq.HasLift :=
  hasLift_of_sup_hom_glue (clusterModelGlueData ϖ hϖ f hR2) hsq ψ hi₂ i j φ hi₁ θ hθ_ψ φ_sup hφ_left hφ_right

/-- Helper: if `x ∈ V` is NOT a nonunit, then `x⁻¹ ∈ V` (`ValuationRing`). If `x ∉ V`, then
`x⁻¹ ∈ maximalIdeal V`. -/
lemma inv_mem_maxIdeal_of_not_isInteger {V K_v : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {x : K_v} (hnot : ¬ ∃ v : V, algebraMap V K_v v = x) :
    ∃ m : V, m ∈ IsLocalRing.maximalIdeal V ∧ algebraMap V K_v m = x⁻¹ := by
  rcases ValuationRing.isInteger_or_isInteger V x with hx | hxinv
  · exact absurd hx hnot
  · obtain ⟨m, hm⟩ := hxinv
    refine ⟨m, ?_, hm⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have hmul : algebraMap V K_v (↑u⁻¹ : V) = x := by
      have h1 : algebraMap V K_v m * algebraMap V K_v (↑u⁻¹ : V) = 1 := by
        rw [← map_mul, ← hu_eq, u.mul_inv, map_one]
      rw [hm] at h1
      exact (eq_inv_of_mul_eq_one_right h1).trans (inv_inv x)
    exact hnot ⟨↑u⁻¹, hmul⟩

lemma isUnit_of_sub_mem_maxIdeal {V : Type*} [CommRing V] [IsLocalRing V]
    {a b : V} (ha : IsUnit a) (hb : b ∈ IsLocalRing.maximalIdeal V) : IsUnit (a + b) := by
  by_contra hnu
  have hab : a + b ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have ha_mem : a ∈ IsLocalRing.maximalIdeal V := by
    have := sub_mem hab hb; simpa using this
  exact ((IsLocalRing.mem_maximalIdeal _).mp ha_mem) ha

lemma isUnit_of_one_add_maxIdeal {V : Type*} [CommRing V] [IsLocalRing V]
    {b : V} (hb : b ∈ IsLocalRing.maximalIdeal V) : IsUnit (1 + b) :=
  isUnit_of_sub_mem_maxIdeal isUnit_one hb

lemma isUnit_of_one_sub_maxIdeal {V : Type*} [CommRing V] [IsLocalRing V]
    {b : V} (hb : b ∈ IsLocalRing.maximalIdeal V) : IsUnit (1 - b) := by
  rw [sub_eq_add_neg]; exact isUnit_of_one_add_maxIdeal (neg_mem hb)

include hϖ in
lemma mem_maxIdeal_map_of_varpi_mem_maxIdeal {V : Type*} [CommRing V] [IsLocalRing V]
    (ψ : normRingOfIntegers L →+* V) (hψϖ : ψ ϖ ∈ IsLocalRing.maximalIdeal V)
    {a : normRingOfIntegers L} (ha : ‖(a : L)‖ < 1) :
    ψ a ∈ IsLocalRing.maximalIdeal V := by
  have ha_mem : a ∈ Ideal.span {ϖ} := by
    rw [← hϖ.maximalIdeal_eq]; exact mem_maximalIdeal_normRingOfIntegers_iff.mpr ha
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ha_mem
  rw [hq, map_mul]
  exact Ideal.mul_mem_right _ _ hψϖ

private lemma ringHom_subtype_prod {R F B ι : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing B] {A : Subalgebra R F} (φ : A →+* B)
    (a : A) (s : Finset ι) (g : ι → F) (ha : (a : F) = ∏ i ∈ s, g i)
    (h : {i // i ∈ s} → A) (hfg : ∀ i : {i // i ∈ s}, (h i : F) = g i.1) :
    φ a = ∏ i ∈ s.attach, φ (h i) := by
  have heq : a = ∏ i ∈ s.attach, h i := by
    apply Subtype.ext
    rw [ha, SubmonoidClass.coe_finsetProd, ← Finset.prod_attach s g]
    exact Finset.prod_congr rfl fun i _ => (hfg i).symm
  rw [heq]
  exact map_prod φ h s.attach

private def rootOffsetInt (s : ProperCluster L f) {r : L} (hr : r ∈ s.1) : normRingOfIntegers L :=
  ⟨rootOffset ϖ hϖ f s r, mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s hr)⟩

private def anMidOffsetInt (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∈ (parentProper f t).1 \ t.1.1) : normRingOfIntegers L :=
  ⟨(r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t),
    mem_normRingOfIntegers_iff.mpr (by
      have hts : t.1.1 ⊆ (parentProper f t).1 :=
        (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
      exact (div_le_one (clusterDiam_pos f (parentProper f t))).mpr
        (norm_sub_le_clusterDiam f (parentProper f t) (Finset.mem_sdiff.mp hr).1
          (hts (finsetCenter_mem t.1.2.1.2.1))))⟩

private lemma isUnit_anMidOffsetInt (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∈ (parentProper f t).1 \ t.1.1) : IsUnit (anMidOffsetInt ϖ hϖ f t hr) := by
  let s' := parentProper f t
  have hch_t' := isChildCluster_clusterParent t.1.2.1 t.2
  obtain ⟨w_ch, hw_ch, hrw⟩ := exists_childCluster_mem s'.2.1 s'.2.2 (Finset.mem_sdiff.mp hr).1
  have hne_ch : w_ch ≠ t.1.1 := fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hrw)
  have hnorm1 : ‖(anMidOffsetInt ϖ hϖ f t hr : L)‖ = 1 := by
    change ‖(r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s'‖ = 1
    rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth,
      norm_sub_eq_clusterDiam_of_diff_child f s' hw_ch hch_t' hne_ch hrw (finsetCenter_mem t.1.2.1.2.1),
      div_self (ne_of_gt (clusterDiam_pos f s'))]
  by_contra hnot
  exact ne_of_lt (mem_maximalIdeal_normRingOfIntegers_iff.mp ((IsLocalRing.mem_maximalIdeal _).mpr hnot)) hnorm1

private def anExtCoeffInt (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∈ (polyRootSetIn L f) \ (parentProper f t).1) : normRingOfIntegers L :=
  ⟨(ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r),
    mem_normRingOfIntegers_iff.mpr (by
      have hts : t.1.1 ⊆ (parentProper f t).1 :=
        (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
      have hlt := clusterDiam_lt_norm_sub_ext f (parentProper f t)
        (hts (finsetCenter_mem t.1.2.1.2.1))
        (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
      exact (div_le_one (lt_of_lt_of_le (clusterDiam_pos f (parentProper f t)) hlt.le)).mpr hlt.le)⟩

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma exists_valRing_inv_of_unit {V K_v : Type u} [CommRing V] [IsDomain V]
    [Field K_v] [Algebra V K_v]
    {A : Subalgebra (normRingOfIntegers L) (RatFunc L)} (φ : A →+* K_v)
    {d : RatFunc L} (hd : d ∈ A) (hd_inv : d⁻¹ ∈ A) (hd_ne : d ≠ 0)
    {u : V} (hu : IsUnit u) (hu_eq : algebraMap V K_v u = φ ⟨d, hd⟩) :
    ∃ v : V, algebraMap V K_v v = φ ⟨d⁻¹, hd_inv⟩ := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨↑v⁻¹, ?_⟩
  have h1 : φ ⟨d, hd⟩ * φ ⟨d⁻¹, hd_inv⟩ = 1 := by
    rw [← φ.map_mul, show (⟨d, hd⟩ : A) * ⟨d⁻¹, hd_inv⟩ = 1 from
      Subtype.ext (mul_inv_cancel₀ hd_ne), φ.map_one]
  have h2 : algebraMap V K_v (↑v : V) * algebraMap V K_v (↑v⁻¹ : V) = 1 := by
    rw [← map_mul, v.mul_inv, map_one]
  rw [hu_eq] at h2
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma mem_of_mem_properChildRoots {s : ProperCluster L f} {r : L}
    (hr : r ∈ properChildRoots f s) : r ∈ s.1 := by
  obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hr
  exact (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2.2.1).1 hrw

private lemma denomSm_mem_ringSm (s : ProperCluster L f) : denomSm ϖ hϖ f s ∈ ringSm ϖ hϖ f s := by
  dsimp only [denomSm]
  refine mul_mem (prod_mem fun r hr => sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f s (mem_of_mem_properChildRoots f hr)) _))
    (prod_mem fun r hr => add_mem (one_mem _) (mul_mem (ratC_mem_of_norm_le_one
      (norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).le _)
      (Algebra.subset_adjoin (Set.mem_insert _ _))))

private lemma denomInf_mem_ringInf : denomInf ϖ hϖ f hR2 ∈ ringInf ϖ hϖ f hR2 := by
  dsimp only [denomInf]
  exact prod_mem fun r hr => sub_mem (one_mem _) (mul_mem
    (ratC_mem_of_norm_le_one (norm_rootOffset_le_one ϖ hϖ f (rootProper f hR2) hr) _)
    (Algebra.subset_adjoin (Set.mem_insert _ _)))

private lemma denomAn_mem_ringAn (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    denomAn ϖ hϖ f t ∈ ringAn ϖ hϖ f t := by
  dsimp only [denomAn]
  refine mul_mem (mul_mem (prod_mem fun r hr => sub_mem (one_mem _) (mul_mem
    ((ringAn ϖ hϖ f t).algebraMap_mem (rootOffsetInt ϖ hϖ f t.1 hr))
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    (prod_mem fun r hr => sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      ((ringAn ϖ hϖ f t).algebraMap_mem (anMidOffsetInt ϖ hϖ f t hr))))
    (prod_mem fun r hr => add_mem (one_mem _) (mul_mem
      ((ringAn ϖ hϖ f t).algebraMap_mem (anExtCoeffInt ϖ hϖ f t hr))
      (Algebra.subset_adjoin (Set.mem_insert _ _))))

private lemma exists_lift_ringSm_to_ringPunct {K_v : Type u} [Field K_v]
    (s : ProperCluster L f) (φ : ringSm ϖ hϖ f s →+* K_v)
    (hsing_unit : IsUnit (φ (singFactorSm ϖ hϖ f s))) :
    ∃ φP : ringPunct ϖ hϖ f s →+* K_v,
      ∀ x : ringSm ϖ hϖ f s, φP ⟨x.1, ringSm_le_ringPunct ϖ hϖ f s x.2⟩ = φ x := by
  let _ : Algebra (ringSm ϖ hϖ f s) (ringPunct ϖ hϖ f s) :=
    (Subalgebra.inclusion (ringSm_le_ringPunct ϖ hϖ f s)).toAlgebra
  have _ := ringPunct_isLoc_ringSm ϖ hϖ f s
  exact ⟨IsLocalization.Away.lift (singFactorSm ϖ hϖ f s) hsing_unit,
    fun x => IsLocalization.Away.lift_eq (singFactorSm ϖ hϖ f s) hsing_unit x⟩

/-- Branch 1 of `valuative_lift_from_sm_varpi_zero`: `ξ = v ∈ V` and all `v - ψ(a_{s, r}) ∈ Vˣ`. -/
private lemma valuative_lift_sm_int_units {V K_v : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2}
    {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v)))
      (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (hψ_max : ψ ϖ ∈ IsLocalRing.maximalIdeal V)
    (s : ProperCluster L f) (φ : ringSm ϖ hϖ f s →+* K_v)
    (hcompat : ∀ r : normRingOfIntegers L, φ (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s)))
    {v : V} (hv : algebraMap V K_v v = φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    (hall : ∀ (r : L) (hrp : r ∈ properChildRoots f s),
      IsUnit (v - ψ (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hrp)))) :
    hsq.HasLift := by
  let xs : ringSm ϖ hϖ f s := ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let u1 : V := ∏ r ∈ (properChildRoots f s).attach,
    (v - ψ (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f r.2)))
  let u2 : V := ∏ r ∈ ((polyRootSetIn L f) \ s.1).attach,
    (1 + ψ ⟨(ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r.1),
      mem_normRingOfIntegers_iff.mpr (norm_extCoeff_lt_one ϖ hϖ f s
        (Finset.mem_sdiff.mp r.2).1 (Finset.mem_sdiff.mp r.2).2).le⟩ * v)
  have hu : IsUnit (u1 * u2) :=
    (IsUnit.prod_iff.mpr fun r _ => hall r.1 r.2).mul
      (IsUnit.prod_iff.mpr fun r _ => isUnit_of_one_add_maxIdeal
        (Ideal.mul_mem_right v _ (mem_maxIdeal_map_of_varpi_mem_maxIdeal ϖ hϖ ψ hψ_max
          (norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1 (Finset.mem_sdiff.mp r.2).2))))
  have hu_eq : algebraMap V K_v (u1 * u2) = φ ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSm ϖ hϖ f s⟩ := by
    let P1 : ringSm ϖ hϖ f s :=
      ⟨∏ r ∈ properChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)),
        prod_mem fun r hr => sub_mem xs.2 ((ringSm ϖ hϖ f s).algebraMap_mem
          (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hr)))⟩
    let P2 : ringSm ϖ hϖ f s :=
      ⟨∏ r ∈ (polyRootSetIn L f) \ s.1,
        (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s),
        prod_mem fun _ hr => add_mem (one_mem _) (mul_mem (ratC_mem_of_norm_le_one
          (norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).le _) xs.2)⟩
    have hmul : P1 * P2 = ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSm ϖ hϖ f s⟩ := Subtype.ext rfl
    have h1 : algebraMap V K_v u1 = φ P1 := by
      dsimp only [u1]
      rw [map_prod (algebraMap V K_v),
        ringHom_subtype_prod φ P1 (properChildRoots f s)
          (fun r => xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)) rfl
          (fun r => xs - algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
            (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f r.2)))
          (fun _ => rfl)]
      exact Finset.prod_congr rfl fun r _ => by rw [map_sub, φ.map_sub, hv, hcompat]
    have h2 : algebraMap V K_v u2 = φ P2 := by
      dsimp only [u2]
      rw [map_prod (algebraMap V K_v),
        ringHom_subtype_prod φ P2 ((polyRootSetIn L f) \ s.1)
          (fun r => 1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s) rfl
          (fun r => 1 + algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
            ⟨(ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r.1),
              mem_normRingOfIntegers_iff.mpr (norm_extCoeff_lt_one ϖ hϖ f s
                (Finset.mem_sdiff.mp r.2).1 (Finset.mem_sdiff.mp r.2).2).le⟩ * xs)
          (fun _ => rfl)]
      exact Finset.prod_congr rfl fun r _ => by
        rw [map_add, map_one, map_mul, φ.map_add, φ.map_one, φ.map_mul, hv, hcompat]
    rw [map_mul, h1, h2, ← φ.map_mul, hmul]
  obtain ⟨θ, hθ_eq, hθ_ψ⟩ := lift_subalgebra_to_valRing ψ φ hcompat rfl (by
    rintro y (rfl | rfl)
    · exact ⟨v, hv⟩
    · exact exists_valRing_inv_of_unit φ (denomSm_mem_ringSm ϖ hϖ f s) _
        (denomSm_ne_zero ϖ hϖ f s) hu hu_eq)
  exact hasLift_of_sup_hom ϖ hϖ f hR2 hsq ψ hi₂ (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inl s))
    φ hi₁ θ hθ_ψ (φ.comp (Subalgebra.equivOfEq _ _ (sup_idem _)).toRingHom)
    (by ext x; rfl) (by ext x; exact (RingHom.congr_fun hθ_eq x).symm)

private lemma ringHom_one_sub_mul {R V A K_v : Type*} [CommRing R] [CommRing V] [CommRing A]
    [CommRing K_v] [Algebra R A] [Algebra V K_v]
    (ψ : R →+* V) (φ : A →+* K_v)
    (hcompat : ∀ r : R, φ (algebraMap R A r) = algebraMap V K_v (ψ r))
    (r : R) {m : V} {x : A} (hm : algebraMap V K_v m = φ x) :
    algebraMap V K_v (1 - ψ r * m) = φ (1 - algebraMap R A r * x) := by
  rw [map_sub, map_one, map_mul, φ.map_sub, φ.map_one, φ.map_mul, hm, hcompat]

private lemma ringHom_sub_map {R V A K_v : Type*} [CommRing R] [CommRing V] [CommRing A]
    [CommRing K_v] [Algebra R A] [Algebra V K_v]
    (ψ : R →+* V) (φ : A →+* K_v)
    (hcompat : ∀ r : R, φ (algebraMap R A r) = algebraMap V K_v (ψ r))
    (r : R) {m : V} {x : A} (hm : algebraMap V K_v m = φ x) :
    algebraMap V K_v (m - ψ r) = φ (x - algebraMap R A r) := by
  rw [map_sub, φ.map_sub, hm, hcompat]

private lemma ringHom_one_add_mul {R V A K_v : Type*} [CommRing R] [CommRing V] [CommRing A]
    [CommRing K_v] [Algebra R A] [Algebra V K_v]
    (ψ : R →+* V) (φ : A →+* K_v)
    (hcompat : ∀ r : R, φ (algebraMap R A r) = algebraMap V K_v (ψ r))
    (r : R) {m : V} {x : A} (hm : algebraMap V K_v m = φ x) :
    algebraMap V K_v (1 + ψ r * m) = φ (1 + algebraMap R A r * x) := by
  rw [map_add, map_one, map_mul, φ.map_add, φ.map_one, φ.map_mul, hm, hcompat]

private lemma denomAn_part1_eq {V K_v : Type u} [CommRing V] [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φAn : ringAn ϖ hϖ f t →+* K_v)
    (hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mv : V}
    (hmv_eq : algebraMap V K_v mv =
      φAn ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩) :
    algebraMap V K_v (∏ r ∈ t.1.1.attach, (1 - ψ (rootOffsetInt ϖ hϖ f t.1 r.2) * mv)) =
      φAn ⟨∏ r ∈ t.1.1, (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t),
        prod_mem fun _ hr => sub_mem (one_mem _) (mul_mem
          ((ringAn ϖ hϖ f t).algebraMap_mem (rootOffsetInt ϖ hϖ f t.1 hr))
          (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))⟩ := by
  let vt : ringAn ϖ hϖ f t := ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  rw [map_prod (algebraMap V K_v),
    ringHom_subtype_prod φAn _ t.1.1
      (fun r => 1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t) rfl
      (fun r => 1 - algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (rootOffsetInt ϖ hϖ f t.1 r.2) * vt)
      (fun _ => rfl)]
  exact Finset.prod_congr rfl fun r _ => ringHom_one_sub_mul ψ φAn hφAn_compat _ hmv_eq

private lemma denomAn_part2_eq {V K_v : Type u} [CommRing V] [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φAn : ringAn ϖ hϖ f t →+* K_v)
    (hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mu : V}
    (hmu_eq : algebraMap V K_v mu = φAn ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) :
    algebraMap V K_v (∏ r ∈ ((parentProper f t).1 \ t.1.1).attach, (mu - ψ (anMidOffsetInt ϖ hϖ f t r.2))) =
      φAn ⟨∏ r ∈ (parentProper f t).1 \ t.1.1,
        (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t))),
        prod_mem fun _ hr => sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
          ((ringAn ϖ hϖ f t).algebraMap_mem (anMidOffsetInt ϖ hϖ f t hr))⟩ := by
  let ut : ringAn ϖ hϖ f t := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  rw [map_prod (algebraMap V K_v),
    ringHom_subtype_prod φAn _ ((parentProper f t).1 \ t.1.1)
      (fun r => uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t))) rfl
      (fun r => ut - algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (anMidOffsetInt ϖ hϖ f t r.2))
      (fun _ => rfl)]
  exact Finset.prod_congr rfl fun r _ => ringHom_sub_map ψ φAn hφAn_compat _ hmu_eq

private lemma denomAn_part3_eq {V K_v : Type u} [CommRing V] [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φAn : ringAn ϖ hϖ f t →+* K_v)
    (hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mu : V}
    (hmu_eq : algebraMap V K_v mu = φAn ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) :
    algebraMap V K_v (∏ r ∈ ((polyRootSetIn L f) \ (parentProper f t).1).attach,
        (1 + ψ (anExtCoeffInt ϖ hϖ f t r.2) * mu)) =
      φAn ⟨∏ r ∈ (polyRootSetIn L f) \ (parentProper f t).1,
        (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t),
        prod_mem fun _ hr => add_mem (one_mem _) (mul_mem
          ((ringAn ϖ hϖ f t).algebraMap_mem (anExtCoeffInt ϖ hϖ f t hr))
          (Algebra.subset_adjoin (Set.mem_insert _ _)))⟩ := by
  let ut : ringAn ϖ hϖ f t := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  rw [map_prod (algebraMap V K_v),
    ringHom_subtype_prod φAn _ ((polyRootSetIn L f) \ (parentProper f t).1)
      (fun r => 1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t) rfl
      (fun r => 1 + algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (anExtCoeffInt ϖ hϖ f t r.2) * ut)
      (fun _ => rfl)]
  exact Finset.prod_congr rfl fun r _ => ringHom_one_add_mul ψ φAn hφAn_compat _ hmu_eq

private lemma denomAn_unit_of_maxIdeal {V K_v : Type u} [CommRing V] [IsLocalRing V]
    [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φAn : ringAn ϖ hϖ f t →+* K_v)
    (hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mu mv : V} (hmu_max : mu ∈ IsLocalRing.maximalIdeal V) (hmv_max : mv ∈ IsLocalRing.maximalIdeal V)
    (hmu_eq : algebraMap V K_v mu = φAn ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    (hmv_eq : algebraMap V K_v mv = φAn ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩) :
    ∃ w : V, IsUnit w ∧ algebraMap V K_v w = φAn ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAn ϖ hϖ f t⟩ := by
  let w1 : V := ∏ r ∈ t.1.1.attach, (1 - ψ (rootOffsetInt ϖ hϖ f t.1 r.2) * mv)
  let w2 : V := ∏ r ∈ ((parentProper f t).1 \ t.1.1).attach, (mu - ψ (anMidOffsetInt ϖ hϖ f t r.2))
  let w3 : V := ∏ r ∈ ((polyRootSetIn L f) \ (parentProper f t).1).attach,
    (1 + ψ (anExtCoeffInt ϖ hϖ f t r.2) * mu)
  refine ⟨w1 * w2 * w3, ?_, ?_⟩
  · refine ((IsUnit.prod_iff.mpr fun r _ =>
        isUnit_of_one_sub_maxIdeal (Ideal.mul_mem_left _ _ hmv_max)).mul
      (IsUnit.prod_iff.mpr fun r _ => by
        rw [show mu - ψ (anMidOffsetInt ϖ hϖ f t r.2) = -(ψ (anMidOffsetInt ϖ hϖ f t r.2)) + mu by ring]
        exact isUnit_of_sub_mem_maxIdeal ((isUnit_anMidOffsetInt ϖ hϖ f t r.2).map ψ).neg hmu_max)).mul
      (IsUnit.prod_iff.mpr fun r _ => isUnit_of_one_add_maxIdeal (Ideal.mul_mem_left _ _ hmu_max))
  · have hP1 := denomAn_part1_eq ϖ hϖ f ψ t φAn hφAn_compat hmv_eq
    have hP2 := denomAn_part2_eq ϖ hϖ f ψ t φAn hφAn_compat hmu_eq
    have hP3 := denomAn_part3_eq ϖ hϖ f ψ t φAn hφAn_compat hmu_eq
    dsimp only [w1, w2, w3]
    rw [map_mul, map_mul, hP1, hP2, hP3, ← φAn.map_mul, ← φAn.map_mul]
    exact congrArg φAn (Subtype.ext rfl)

private lemma lift_ringAn_of_maxIdeal {V K_v : Type u} [CommRing V] [IsDomain V] [IsLocalRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    (ψ : normRingOfIntegers L →+* V)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φAn : ringAn ϖ hϖ f t →+* K_v)
    (hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mu mv : V} (hmu_max : mu ∈ IsLocalRing.maximalIdeal V) (hmv_max : mv ∈ IsLocalRing.maximalIdeal V)
    (hmu_eq : algebraMap V K_v mu = φAn ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    (hmv_eq : algebraMap V K_v mv = φAn ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩) :
    ∃ θ : ringAn ϖ hϖ f t →+* V, (algebraMap V K_v).comp θ = φAn ∧
      ∀ r : normRingOfIntegers L, θ (algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) r) = ψ r := by
  obtain ⟨w, hw, hw_eq⟩ := denomAn_unit_of_maxIdeal ϖ hϖ f ψ t φAn hφAn_compat hmu_max hmv_max hmu_eq hmv_eq
  exact lift_subalgebra_to_valRing ψ φAn hφAn_compat rfl (by
    rintro y (rfl | rfl | rfl)
    · exact ⟨mu, hmu_eq⟩
    · exact ⟨mv, hmv_eq⟩
    · exact exists_valRing_inv_of_unit φAn (denomAn_mem_ringAn ϖ hϖ f t) _
        (denomAn_ne_zero ϖ hϖ f t) hw hw_eq)

private lemma singFactorSm_isUnit_of_nonunit {V K_v : Type u} [CommRing V] [IsLocalRing V]
    [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V) (s : ProperCluster L f)
    (φ : ringSm ϖ hϖ f s →+* K_v)
    (hcompat : ∀ r : normRingOfIntegers L, φ (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {v : V} (hv : algebraMap V K_v v = φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    {r₀ : L} (hr₀ : r₀ ∈ properChildRoots f s)
    (hnu : ¬ IsUnit (v - ψ (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hr₀)))) :
    IsUnit (φ (singFactorSm ϖ hϖ f s)) := by
  let xs : ringSm ϖ hϖ f s := ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  obtain ⟨t_set, ht_mem, hr₀t⟩ := Finset.mem_biUnion.mp hr₀
  have ht_ch : IsChildCluster (polyRootSetIn L f) s.1 t_set :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp ht_mem).1).2
  have ht2 : 2 ≤ t_set.card := (Finset.mem_filter.mp ht_mem).2
  have hfact : ∀ (r : L) (hr : r ∈ singChildRoots f s),
      IsUnit (v - ψ (rootOffsetInt ϖ hϖ f s (Finset.mem_sdiff.mp hr).1)) := fun r hr => by
    have hr_ch := (mem_singChildRoots_iff f s).mp hr
    have hne_ch : t_set ≠ {r} := fun h => by rw [h, Finset.card_singleton] at ht2; omega
    have hdiff_norm : ‖rootOffset ϖ hϖ f s r₀ - rootOffset ϖ hϖ f s r‖ = 1 := by
      dsimp only [rootOffset]; rw [← sub_div, show r₀ - finsetCenter s.1 - (r - finsetCenter s.1) = r₀ - r by ring,
        norm_div, norm_zpow, norm_varpi_zpow_clusterDepth,
        norm_sub_eq_clusterDiam_of_diff_child f s ht_ch hr_ch hne_ch hr₀t (Finset.mem_singleton_self r),
        div_self (ne_of_gt (clusterDiam_pos f s))]
    have hdiff_unit : IsUnit (⟨rootOffset ϖ hϖ f s r₀ - rootOffset ϖ hϖ f s r,
        mem_normRingOfIntegers_iff.mpr hdiff_norm.le⟩ : normRingOfIntegers L) := by
      by_contra hnot
      exact ne_of_lt (mem_maximalIdeal_normRingOfIntegers_iff.mp ((IsLocalRing.mem_maximalIdeal _).mpr hnot)) hdiff_norm
    have hsplit : v - ψ (rootOffsetInt ϖ hϖ f s (Finset.mem_sdiff.mp hr).1) =
        ψ ⟨rootOffset ϖ hϖ f s r₀ - rootOffset ϖ hϖ f s r, mem_normRingOfIntegers_iff.mpr hdiff_norm.le⟩ +
        (v - ψ (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hr₀))) := by
      have : (⟨rootOffset ϖ hϖ f s r₀ - rootOffset ϖ hϖ f s r, mem_normRingOfIntegers_iff.mpr hdiff_norm.le⟩ :
            normRingOfIntegers L) =
          rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hr₀) -
          rootOffsetInt ϖ hϖ f s (Finset.mem_sdiff.mp hr).1 := Subtype.ext rfl
      rw [this, map_sub]; ring
    rw [hsplit]
    exact isUnit_of_sub_mem_maxIdeal (hdiff_unit.map ψ) ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  let uS : V := ∏ r ∈ (singChildRoots f s).attach,
    (v - ψ (rootOffsetInt ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1))
  have huS_unit : IsUnit uS := IsUnit.prod_iff.mpr fun r _ => hfact r.1 r.2
  have huS_eq : algebraMap V K_v uS = φ (singFactorSm ϖ hϖ f s) := by
    dsimp only [uS]
    rw [map_prod (algebraMap V K_v),
      ringHom_subtype_prod φ (singFactorSm ϖ hϖ f s) (singChildRoots f s)
        (fun r => xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)) rfl
        (fun r => xs - algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
          (rootOffsetInt ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1))
        (fun _ => rfl)]
    exact Finset.prod_congr rfl fun r _ => ringHom_sub_map ψ φ hcompat _ hv
  exact huS_eq ▸ huS_unit.map (algebraMap V K_v)

private lemma valuative_an_u_mem_maxIdeal {V K_v : Type u} [CommRing V] [IsLocalRing V]
    [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V) (hψ_max : ψ ϖ ∈ IsLocalRing.maximalIdeal V)
    (s : ProperCluster L f) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (ht_ch : IsChildCluster (polyRootSetIn L f) s.1 t.1.1)
    (φ : ringSm ϖ hϖ f s →+* K_v)
    (hcompat : ∀ r : normRingOfIntegers L, φ (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (φAn : ringAn ϖ hϖ f t →+* K_v)
    (hφAn_ut : φAn ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ =
      φ (⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ -
        algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
          (rootOffsetInt ϖ hϖ f s ((Finset.ssubset_iff_subset_ne.mp ht_ch.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1)))))
    {v : V} (hv : algebraMap V K_v v = φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    {r₀ : L} (hr₀ : r₀ ∈ properChildRoots f s) (hr₀t : r₀ ∈ t.1.1)
    (hnu : ¬ IsUnit (v - ψ (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hr₀)))) :
    ∃ m ∈ IsLocalRing.maximalIdeal V,
      algebraMap V K_v m = φAn ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ := by
  let a_rt : normRingOfIntegers L := rootOffsetInt ϖ hϖ f s
    ((Finset.ssubset_iff_subset_ne.mp ht_ch.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1))
  let a_r0 : normRingOfIntegers L := rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hr₀)
  have hdiff_lt : ‖(a_r0 - a_rt : normRingOfIntegers L).1‖ < 1 := by
    change ‖rootOffset ϖ hϖ f s r₀ - rootOffset ϖ hϖ f s (finsetCenter t.1.1)‖ < 1
    dsimp only [rootOffset]
    rw [← sub_div, show r₀ - finsetCenter s.1 - (finsetCenter t.1.1 - finsetCenter s.1) =
      r₀ - finsetCenter t.1.1 by ring, norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
    exact (div_lt_one (clusterDiam_pos f s)).mpr
      (norm_sub_lt_clusterDiam_of_same_child f s ht_ch hr₀t (finsetCenter_mem t.1.2.1.2.1))
  refine ⟨v - ψ a_rt, ?_, ?_⟩
  · rw [show v - ψ a_rt = (v - ψ a_r0) + ψ (a_r0 - a_rt) by rw [map_sub]; ring]
    exact add_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      (mem_maxIdeal_map_of_varpi_mem_maxIdeal ϖ hϖ ψ hψ_max hdiff_lt)
  · rw [hφAn_ut]
    exact ringHom_sub_map ψ φ hcompat a_rt hv

private lemma valuative_an_v_eq_zero {V K_v : Type u} [CommRing V] [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V) (hψ0 : ψ ϖ = 0)
    (s : ProperCluster L f) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (ht_ch : IsChildCluster (polyRootSetIn L f) s.1 t.1.1)
    (hrt_prop : finsetCenter t.1.1 ∈ properChildRoots f s)
    (φ : ringSm ϖ hϖ f s →+* K_v) (φAn : ringAn ϖ hϖ f t →+* K_v)
    (hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (hφAn_ut : φAn ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ =
      φ (⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ -
        algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
          (rootOffsetInt ϖ hϖ f s ((Finset.ssubset_iff_subset_ne.mp ht_ch.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1))))) :
    φAn ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ = 0 := by
  let ut : ringAn ϖ hϖ f t := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let vt : ringAn ϖ hϖ f t := ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  have hδ_pos : 0 < clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t) :=
    sub_pos.mpr (clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1)
  let δ : ℕ := (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)).toNat
  have hδ_ne : δ ≠ 0 := by omega
  have huv : ut * vt = algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (ϖ ^ δ) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    change uCoord ϖ hϖ f t * vCoord ϖ hϖ f t = ratC ((ϖ : L) ^ δ)
    rw [uCoord_mul_vCoord, show (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) =
      (δ : ℤ) by omega, zpow_natCast]
  have hprod0 : φAn ut * φAn vt = 0 := by
    rw [← φAn.map_mul, huv, hφAn_compat, map_pow, hψ0, zero_pow hδ_ne, map_zero]
  have hu_ne0 : φAn ut ≠ 0 := by
    have hu_inv_sm := (inv_smFactors_mem_ringSm ϖ hϖ f s).1 _ hrt_prop
    have hne_sub : xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s (finsetCenter t.1.1)) ≠ 0 := by
      rw [xCoord_sub_rootOffset]
      exact div_ne_zero (ratX_sub_ratC_ne_zero _)
        ((map_ne_zero _).mpr (zpow_ne_zero _ fun h0 => hϖ.ne_zero (Subtype.ext h0)))
    let a_rt : normRingOfIntegers L := rootOffsetInt ϖ hϖ f s
      ((Finset.ssubset_iff_subset_ne.mp ht_ch.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1))
    have h1 : (⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ -
        algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s) a_rt) *
        ⟨(xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s (finsetCenter t.1.1)))⁻¹, hu_inv_sm⟩ = 1 := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
      exact mul_inv_cancel₀ hne_sub
    have hmul1 : φAn ut * φ ⟨(xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s (finsetCenter t.1.1)))⁻¹, hu_inv_sm⟩ = 1 := by
      rw [hφAn_ut, ← φ.map_mul, h1, φ.map_one]
    exact left_ne_zero_of_mul_eq_one hmul1
  exact (mul_eq_zero.mp hprod0).resolve_left hu_ne0

private lemma ringHom_punct_compat {R F V K_v : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing V] [CommRing K_v] [Algebra V K_v]
    {A P : Subalgebra R F} (hAP : A ≤ P) (ψ : R →+* V) (φA : A →+* K_v) (φP : P →+* K_v)
    (hA : ∀ r : R, φA (algebraMap R A r) = algebraMap V K_v (ψ r))
    (hlift : ∀ x : A, φP ⟨x.1, hAP x.2⟩ = φA x) (r : R) :
    φP (algebraMap R P r) = algebraMap V K_v (ψ r) := by
  have h1 : (algebraMap R P r : P) = ⟨(algebraMap R A r : A).1, hAP (algebraMap R A r).2⟩ :=
    Subtype.ext rfl
  rw [h1, hlift, hA]

private lemma ringHom_inclusion_compat {R F V K_v : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing V] [CommRing K_v] [Algebra V K_v]
    {A B : Subalgebra R F} (hAB : A ≤ B) (ψ : R →+* V) (φB : B →+* K_v)
    (hB : ∀ r : R, φB (algebraMap R B r) = algebraMap V K_v (ψ r)) (r : R) :
    (φB.comp (Subalgebra.inclusion hAB).toRingHom) (algebraMap R A r) = algebraMap V K_v (ψ r) := by
  rw [RingHom.comp_apply]
  have h1 : (Subalgebra.inclusion hAB).toRingHom (algebraMap R A r) = algebraMap R B r :=
    Subtype.ext rfl
  rw [h1, hB]

private lemma ringHom_comp_sup_left {R F K_v : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing K_v] {A B P : Subalgebra R F} (hAP : A ≤ P) (hBP : B ≤ P)
    (φA : A →+* K_v) (φP : P →+* K_v) (h : ∀ x : A, φP ⟨x.1, hAP x.2⟩ = φA x) :
    (φP.comp (Subalgebra.inclusion (sup_le hAP hBP)).toRingHom).comp
      (Subalgebra.inclusion (le_sup_left : A ≤ A ⊔ B)).toRingHom = φA :=
  RingHom.ext fun x => h x

private lemma ringHom_comp_sup_right {R F V K_v : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing V] [CommRing K_v] [Algebra V K_v] {A B P : Subalgebra R F} (hAP : A ≤ P) (hBP : B ≤ P)
    (φP : P →+* K_v) (θ : B →+* V)
    (h : (algebraMap V K_v).comp θ = φP.comp (Subalgebra.inclusion hBP).toRingHom) :
    (φP.comp (Subalgebra.inclusion (sup_le hAP hBP)).toRingHom).comp
      (Subalgebra.inclusion (le_sup_right : B ≤ A ⊔ B)).toRingHom = (algebraMap V K_v).comp θ :=
  RingHom.ext fun x => (RingHom.congr_fun h x).symm

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma algebraMap_normRing_ratFunc (a : normRingOfIntegers L) :
    algebraMap (normRingOfIntegers L) (RatFunc L) a = ratC (a : L) := rfl

private lemma ringAn_uCoord_eq_sm_sub {K_v : Type u} [Field K_v]
    (s : ProperCluster L f) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (ht_ch : IsChildCluster (polyRootSetIn L f) s.1 t.1.1)
    (hAn_le : ringAn ϖ hϖ f t ≤ ringPunct ϖ hϖ f s)
    (φ : ringSm ϖ hϖ f s →+* K_v) (φP : ringPunct ϖ hϖ f s →+* K_v)
    (hφP_lift : ∀ x : ringSm ϖ hϖ f s, φP ⟨x.1, ringSm_le_ringPunct ϖ hϖ f s x.2⟩ = φ x) :
    (φP.comp (Subalgebra.inclusion hAn_le).toRingHom)
      ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ =
    φ (⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ -
      algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
        (rootOffsetInt ϖ hϖ f s ((Finset.ssubset_iff_subset_ne.mp ht_ch.2.2.1).1
          (finsetCenter_mem t.1.2.1.2.1)))) := by
  have hpar_eq : parentProper f t = s := Subtype.ext (clusterParent_eq_of_isChildCluster ht_ch)
  let a_rt : normRingOfIntegers L := rootOffsetInt ϖ hϖ f s
    ((Finset.ssubset_iff_subset_ne.mp ht_ch.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1))
  let x_sub : ringSm ϖ hϖ f s :=
    ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ -
      algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s) a_rt
  have hval : uCoord ϖ hϖ f t = x_sub.1 := by
    dsimp only [x_sub]
    rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, algebraMap_normRing_ratFunc]
    dsimp only [a_rt, rootOffsetInt]
    rw [xCoord_sub_rootOffset, ← hpar_eq]; rfl
  have hu_eq_sm : (Subalgebra.inclusion hAn_le).toRingHom
      ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ =
      ⟨x_sub.1, ringSm_le_ringPunct ϖ hϖ f s x_sub.2⟩ :=
    Subtype.ext hval
  rw [RingHom.comp_apply, hu_eq_sm, hφP_lift]

private lemma valuative_lift_sm_int_nonunit_child {V K_v : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2}
    {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v)))
      (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (hψ0 : ψ ϖ = 0) (hψ_max : ψ ϖ ∈ IsLocalRing.maximalIdeal V)
    (s : ProperCluster L f) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (ht_ch : IsChildCluster (polyRootSetIn L f) s.1 t.1.1)
    (hrt_prop : finsetCenter t.1.1 ∈ properChildRoots f s)
    (φ : ringSm ϖ hϖ f s →+* K_v)
    (hcompat : ∀ r : normRingOfIntegers L, φ (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s)))
    (φP : ringPunct ϖ hϖ f s →+* K_v)
    (hφP_lift : ∀ x : ringSm ϖ hϖ f s, φP ⟨x.1, ringSm_le_ringPunct ϖ hϖ f s x.2⟩ = φ x)
    {v : V} (hv : algebraMap V K_v v = φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    {r₀ : L} (hr₀ : r₀ ∈ properChildRoots f s) (hr₀t : r₀ ∈ t.1.1)
    (hnu : ¬ IsUnit (v - ψ (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hr₀)))) :
    hsq.HasLift := by
  have hpar_eq : parentProper f t = s := Subtype.ext (clusterParent_eq_of_isChildCluster ht_ch)
  have hAn_le : ringAn ϖ hϖ f t ≤ ringPunct ϖ hϖ f s := by
    rw [← hpar_eq]; exact ringAn_le_ringPunct_parent ϖ hϖ f t
  let φAn : ringAn ϖ hϖ f t →+* K_v := φP.comp (Subalgebra.inclusion hAn_le).toRingHom
  have hφP_compat := ringHom_punct_compat (ringSm_le_ringPunct ϖ hϖ f s) ψ φ φP hcompat hφP_lift
  have hφAn_compat := ringHom_inclusion_compat hAn_le ψ φP hφP_compat
  have hφAn_ut := ringAn_uCoord_eq_sm_sub ϖ hϖ f s t ht_ch hAn_le φ φP hφP_lift
  obtain ⟨mu, hmu_max, hmu_eq⟩ :=
    valuative_an_u_mem_maxIdeal ϖ hϖ f ψ hψ_max s t ht_ch φ hcompat φAn hφAn_ut hv hr₀ hr₀t hnu
  have hv_zero := valuative_an_v_eq_zero ϖ hϖ f ψ hψ0 s t ht_ch hrt_prop φ φAn hφAn_compat hφAn_ut
  obtain ⟨θ, hθ_eq, hθ_ψ⟩ := lift_ringAn_of_maxIdeal ϖ hϖ f ψ t φAn hφAn_compat
    hmu_max (zero_mem _) hmu_eq (by rw [map_zero, hv_zero])
  exact hasLift_of_sup_hom ϖ hϖ f hR2 hsq ψ hi₂ (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr t))
    φ hi₁ θ hθ_ψ (φP.comp (Subalgebra.inclusion (sup_le (ringSm_le_ringPunct ϖ hϖ f s) hAn_le)).toRingHom)
    (ringHom_comp_sup_left (ringSm_le_ringPunct ϖ hϖ f s) hAn_le φ φP hφP_lift)
    (ringHom_comp_sup_right (ringSm_le_ringPunct ϖ hϖ f s) hAn_le φP θ hθ_eq)

/-- Branch 2 of `valuative_lift_from_sm_varpi_zero`: `ξ = v ∈ V` and some `r₀ ∈ properChildRoots f s`
has `v - ψ(a_{s, r₀}) ∈ 𝔪_V` — switch to annulus `t^{an}`. -/
private lemma valuative_lift_sm_int_nonunit {V K_v : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2}
    {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v)))
      (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (hψ0 : ψ ϖ = 0) (hψ_max : ψ ϖ ∈ IsLocalRing.maximalIdeal V)
    (s : ProperCluster L f) (φ : ringSm ϖ hϖ f s →+* K_v)
    (hcompat : ∀ r : normRingOfIntegers L, φ (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s)))
    {v : V} (hv : algebraMap V K_v v = φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    {r₀ : L} (hr₀ : r₀ ∈ properChildRoots f s)
    (hnu : ¬ IsUnit (v - ψ (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hr₀)))) :
    hsq.HasLift := by
  obtain ⟨t_set, ht_mem, hr₀t⟩ := Finset.mem_biUnion.mp hr₀
  have ht_ch : IsChildCluster (polyRootSetIn L f) s.1 t_set :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp ht_mem).1).2
  have ht2 : 2 ≤ t_set.card := (Finset.mem_filter.mp ht_mem).2
  have htne : t_set ≠ polyRootSetIn L f := fun heq => by
    have := Finset.card_lt_card ht_ch.2.2.1; have := Finset.card_le_card s.2.1.1; rw [heq] at *; omega
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨⟨t_set, ht_ch.2.1, ht2⟩, htne⟩
  have hrt_prop : finsetCenter t.1.1 ∈ properChildRoots f s :=
    Finset.mem_biUnion.mpr ⟨t_set, ht_mem, finsetCenter_mem t.1.2.1.2.1⟩
  have hsing_unit := singFactorSm_isUnit_of_nonunit ϖ hϖ f ψ s φ hcompat hv hr₀ hnu
  obtain ⟨φP, hφP_lift⟩ := exists_lift_ringSm_to_ringPunct ϖ hϖ f s φ hsing_unit
  exact valuative_lift_sm_int_nonunit_child ϖ hϖ f hR2 hsq ψ hi₂ hψ0 hψ_max s t ht_ch hrt_prop
    φ hcompat hi₁ φP hφP_lift hv hr₀ hr₀t hnu

/-- Branch 3 of `valuative_lift_from_sm_varpi_zero`: `ξ ∉ V` and `s = R` — switch to `ringInf`. -/
private lemma valuative_lift_sm_not_int_root {V K_v : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2}
    {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v)))
      (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (s : ProperCluster L f) (φ : ringSm ϖ hϖ f s →+* K_v)
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s)))
    (φP : ringPunct ϖ hϖ f s →+* K_v)
    (hφP_lift : ∀ x : ringSm ϖ hϖ f s, φP ⟨x.1, ringSm_le_ringPunct ϖ hϖ f s x.2⟩ = φ x)
    (hφP_compat : ∀ r : normRingOfIntegers L, φP (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mv : V} (hmv_max : mv ∈ IsLocalRing.maximalIdeal V)
    (hmv_eq : algebraMap V K_v mv = (φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)⁻¹)
    (hsR : s.1 = polyRootSetIn L f) :
    hsq.HasLift := by
  let xs : ringSm ϖ hϖ f s := ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hs_eq : rootProper f hR2 = s := Subtype.ext hsR.symm
  have hInf_le : ringInf ϖ hϖ f hR2 ≤ ringPunct ϖ hϖ f s := by
    rw [← hs_eq]; exact ringInf_le_ringPunct ϖ hϖ f hR2
  let φInf : ringInf ϖ hϖ f hR2 →+* K_v := φP.comp (Subalgebra.inclusion hInf_le).toRingHom
  have hφInf_compat : ∀ r : normRingOfIntegers L, φInf (algebraMap _ _ r) = algebraMap V K_v (ψ r) :=
    fun r => hφP_compat r
  let zInf : ringInf ϖ hϖ f hR2 := ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hz_eq : φInf zInf = algebraMap V K_v mv := by
    rw [hmv_eq]
    have hmul : φInf zInf * φ xs = 1 := by
      have hxP : φP ⟨xCoord ϖ hϖ f s, ringSm_le_ringPunct ϖ hϖ f s xs.2⟩ = φ xs := hφP_lift xs
      rw [← hxP]; change φP ((Subalgebra.inclusion hInf_le).toRingHom zInf) * φP _ = 1; rw [← φP.map_mul]
      have h1 : (Subalgebra.inclusion hInf_le).toRingHom zInf *
          ⟨xCoord ϖ hϖ f s, ringSm_le_ringPunct ϖ hϖ f s xs.2⟩ = 1 :=
        Subtype.ext (by
          change zInfCoord ϖ hϖ f hR2 * xCoord ϖ hϖ f s = 1
          rw [← hs_eq]; dsimp only [zInfCoord]
          exact inv_mul_cancel₀ (div_ne_zero (ratX_sub_ratC_ne_zero _)
            ((map_ne_zero _).mpr (zpow_ne_zero _ fun h0 => hϖ.ne_zero (Subtype.ext h0)))))
      rw [h1, φP.map_one]
    exact eq_inv_of_mul_eq_one_left hmul
  let wInf : V := ∏ r ∈ (polyRootSetIn L f).attach,
    (1 - ψ (rootOffsetInt ϖ hϖ f (rootProper f hR2) (show r.1 ∈ (rootProper f hR2).1 from r.2)) * mv)
  have hwInf_unit : IsUnit wInf :=
    IsUnit.prod_iff.mpr fun r _ => isUnit_of_one_sub_maxIdeal (Ideal.mul_mem_left _ _ hmv_max)
  have hwInf_eq : algebraMap V K_v wInf = φInf ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInf ϖ hϖ f hR2⟩ := by
    dsimp only [wInf]
    rw [map_prod (algebraMap V K_v),
      ringHom_subtype_prod φInf ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInf ϖ hϖ f hR2⟩ (polyRootSetIn L f)
        (fun r => 1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2) rfl
        (fun r => 1 - algebraMap (normRingOfIntegers L) (ringInf ϖ hϖ f hR2)
          (rootOffsetInt ϖ hϖ f (rootProper f hR2) (show r.1 ∈ (rootProper f hR2).1 from r.2)) * zInf)
        (fun _ => rfl)]
    exact Finset.prod_congr rfl fun r _ => by
      rw [map_sub, map_one, map_mul, φInf.map_sub, φInf.map_one, φInf.map_mul, hz_eq, hφInf_compat]
  obtain ⟨θ, hθ_eq, hθ_ψ⟩ := lift_subalgebra_to_valRing ψ φInf hφInf_compat rfl (by
    rintro y (rfl | rfl)
    · exact ⟨mv, hz_eq.symm⟩
    · exact exists_valRing_inv_of_unit φInf (denomInf_mem_ringInf ϖ hϖ f hR2) _
        (denomInf_ne_zero ϖ hϖ f hR2) hwInf_unit hwInf_eq)
  exact hasLift_of_sup_hom ϖ hϖ f hR2 hsq ψ hi₂ (Sum.inr (Sum.inl s)) (Sum.inl ⟨()⟩)
    φ hi₁ θ hθ_ψ (φP.comp (Subalgebra.inclusion (sup_le (ringSm_le_ringPunct ϖ hϖ f s) hInf_le)).toRingHom)
    (by ext x; exact hφP_lift x) (by ext x; exact (RingHom.congr_fun hθ_eq x).symm)

/-- Branch 4 of `valuative_lift_from_sm_varpi_zero`: `ξ ∉ V` and `s ≠ R` — switch to `ringAn s`. -/
private lemma valuative_lift_sm_not_int_nonroot {V K_v : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2}
    {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v)))
      (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (hψ0 : ψ ϖ = 0)
    (s : ProperCluster L f) (φ : ringSm ϖ hϖ f s →+* K_v)
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s)))
    (φP : ringPunct ϖ hϖ f s →+* K_v)
    (hφP_lift : ∀ x : ringSm ϖ hϖ f s, φP ⟨x.1, ringSm_le_ringPunct ϖ hϖ f s x.2⟩ = φ x)
    (hφP_compat : ∀ r : normRingOfIntegers L, φP (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mv : V} (hmv_max : mv ∈ IsLocalRing.maximalIdeal V)
    (hmv_eq : algebraMap V K_v mv = (φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)⁻¹)
    (hξ_ne : φ ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ ≠ 0)
    (hsR : s.1 ≠ polyRootSetIn L f) :
    hsq.HasLift := by
  let xs : ringSm ϖ hϖ f s := ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨s, hsR⟩
  let φAn : ringAn ϖ hϖ f t →+* K_v := φP.comp (Subalgebra.inclusion (ringAn_le_ringPunct_self ϖ hϖ f t)).toRingHom
  have hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r) :=
    fun r => hφP_compat r
  let ut : ringAn ϖ hϖ f t := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let vt : ringAn ϖ hϖ f t := ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  have hv_eq : φAn vt = algebraMap V K_v mv := by
    rw [hmv_eq]
    have hmul : φAn vt * φ xs = 1 := by
      have hxP : φP ⟨xCoord ϖ hϖ f s, ringSm_le_ringPunct ϖ hϖ f s xs.2⟩ = φ xs := hφP_lift xs
      rw [← hxP]
      change φP ((Subalgebra.inclusion (ringAn_le_ringPunct_self ϖ hϖ f t)).toRingHom vt) * φP _ = 1
      rw [← φP.map_mul]
      have h1 : (Subalgebra.inclusion (ringAn_le_ringPunct_self ϖ hϖ f t)).toRingHom vt *
          ⟨xCoord ϖ hϖ f s, ringSm_le_ringPunct ϖ hϖ f s xs.2⟩ = 1 :=
        Subtype.ext (by
          change vCoord ϖ hϖ f t * xCoord ϖ hϖ f s = 1
          dsimp only [vCoord, xCoord, t]
          have h1' := ratX_sub_ratC_ne_zero (finsetCenter s.1)
          have h2' : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s) ≠ 0 :=
            (map_ne_zero _).mpr (zpow_ne_zero _ fun h0 => hϖ.ne_zero (Subtype.ext h0))
          field_simp [h1', h2'])
      rw [h1, φP.map_one]
    exact eq_inv_of_mul_eq_one_left hmul
  have hu_zero : φAn ut = 0 := by
    have hδ_pos : 0 < clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t) :=
      sub_pos.mpr (clusterDepth_lt_of_ssubset ϖ hϖ f (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1)
    let δ : ℕ := (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)).toNat
    have hδ_ne : δ ≠ 0 := by omega
    have huv : ut * vt = algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (ϖ ^ δ) := Subtype.ext (by
      change uCoord ϖ hϖ f t * vCoord ϖ hϖ f t = ratC ((ϖ : L) ^ δ)
      rw [uCoord_mul_vCoord, show (clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) =
        (δ : ℤ) by omega, zpow_natCast])
    have hprod0 : φAn ut * φAn vt = 0 := by
      rw [← φAn.map_mul, huv, hφAn_compat, map_pow, hψ0, zero_pow hδ_ne, map_zero]
    have hv_ne0 : φAn vt ≠ 0 := by rw [hv_eq, hmv_eq]; exact inv_ne_zero hξ_ne
    exact (mul_eq_zero.mp hprod0).resolve_right hv_ne0
  obtain ⟨θ, hθ_eq, hθ_ψ⟩ := lift_ringAn_of_maxIdeal ϖ hϖ f ψ t φAn hφAn_compat
    (zero_mem _) hmv_max (by rw [map_zero, hu_zero]) hv_eq.symm
  exact hasLift_of_sup_hom ϖ hϖ f hR2 hsq ψ hi₂ (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr t))
    φ hi₁ θ hθ_ψ
    (φP.comp (Subalgebra.inclusion (sup_le (ringSm_le_ringPunct ϖ hϖ f s) (ringAn_le_ringPunct_self ϖ hϖ f t))).toRingHom)
    (by ext x; exact hφP_lift x) (by ext x; exact (RingHom.congr_fun hθ_eq x).symm)

/-- **Case 1 of the valuative criterion**: lift from `ringSm s` when `ψ ϖ = 0` in `V`. -/
lemma valuative_lift_from_sm_varpi_zero {V K_v : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2}
    {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v)))
      (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (hψ0 : ψ ϖ = 0)
    (s : ProperCluster L f)
    (φ : ringSm ϖ hϖ f s →+* K_v)
    (hcompat : ∀ r : normRingOfIntegers L, φ (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι (Sum.inr (Sum.inl s))) :
    hsq.HasLift := by
  have hψ_max : ψ ϖ ∈ IsLocalRing.maximalIdeal V := by rw [hψ0]; exact zero_mem _
  let xs : ringSm ϖ hϖ f s := ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let ξ : K_v := φ xs
  by_cases hξ_int : ∃ v : V, algebraMap V K_v v = ξ
  · obtain ⟨v, hv⟩ := hξ_int
    by_cases hall : ∀ (r : L) (hrp : r ∈ properChildRoots f s),
        IsUnit (v - ψ (rootOffsetInt ϖ hϖ f s (mem_of_mem_properChildRoots f hrp)))
    · exact valuative_lift_sm_int_units ϖ hϖ f hR2 hsq ψ hi₂ hψ_max s φ hcompat hi₁ hv hall
    · push Not at hall
      obtain ⟨r₀, hr₀, hnu⟩ := hall
      exact valuative_lift_sm_int_nonunit ϖ hϖ f hR2 hsq ψ hi₂ hψ0 hψ_max s φ hcompat hi₁ hv hr₀ hnu
  · obtain ⟨mv, hmv_max, hmv_eq⟩ := inv_mem_maxIdeal_of_not_isInteger hξ_int
    have hξ_ne : ξ ≠ 0 := fun h0 => hξ_int ⟨0, by rw [map_zero, h0]⟩
    have hsing_unit : IsUnit (φ (singFactorSm ϖ hϖ f s)) := by
      have hne_fac : ∀ (r : L) (hr : r ∈ singChildRoots f s),
          φ (xs - algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
            (rootOffsetInt ϖ hϖ f s (Finset.mem_sdiff.mp hr).1)) ≠ 0 := fun r hr h0 => by
        rw [φ.map_sub, hcompat, sub_eq_zero] at h0
        exact hξ_int ⟨ψ _, h0.symm⟩
      rw [ringHom_subtype_prod φ (singFactorSm ϖ hϖ f s) (singChildRoots f s)
        (fun r => xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)) rfl
        (fun r => xs - algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
          (rootOffsetInt ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1))
        (fun _ => rfl)]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ => hne_fac r.1 r.2)
    obtain ⟨φP, hφP_lift⟩ := exists_lift_ringSm_to_ringPunct ϖ hϖ f s φ hsing_unit
    have hφP_compat : ∀ r : normRingOfIntegers L, φP (algebraMap _ _ r) = algebraMap V K_v (ψ r) :=
      fun r => (hφP_lift (algebraMap _ _ r)).trans (hcompat r)
    by_cases hsR : s.1 = polyRootSetIn L f
    · exact valuative_lift_sm_not_int_root ϖ hϖ f hR2 hsq ψ hi₂ s φ hi₁ φP hφP_lift hφP_compat hmv_max hmv_eq hsR
    · exact valuative_lift_sm_not_int_nonroot ϖ hϖ f hR2 hsq ψ hi₂ hψ0 s φ hi₁ φP hφP_lift hφP_compat hmv_max hmv_eq hξ_ne hsR

end ClusterModelProper

end SimplyBranched.Conductors.DDMM
