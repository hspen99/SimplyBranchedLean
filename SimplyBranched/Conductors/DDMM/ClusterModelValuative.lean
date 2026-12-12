/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterModelProper

/-!
# Completion of the Valuative Criterion for `clusterModelStr`

Completes the proof of `clusterModelStr_isProper : IsProper (clusterModelStr ϖ hϖ f hR2)`:
1. `valuative_lift_varpi_zero`: lifts when `ψ ϖ = 0` in `V` from any chart `i : ChartIdx L f`.
2. `valuative_lift_from_ringGen`: lifts from `φ_gen : ringGen →+* K_v` when `ψ ϖ ≠ 0`.
3. `clusterModelStr_isProper`: assembles `ValuativeCriterion.Existence` and invokes
   `IsProper.of_valuativeCriterion`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section ClusterModelValuative

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : IntermediateField K (NormedAlgCl K)} [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])
  (hR2 : 2 ≤ (polyRootSetIn L f).card)

/-! ### Abstract RingHom, Subalgebra, and Gluing Helpers -/

private lemma mem_sup_right_val {R F : Type*} [CommRing R] [Ring F] [Algebra R F]
    {A B : Subalgebra R F} {x : F} (hx : x ∈ B) : x ∈ A ⊔ B := (le_sup_right : B ≤ A ⊔ B) hx

private lemma ringHom_map_prod_val {A B ι : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (s : Finset ι) (f : ι → A) : g (∏ i ∈ s, f i) = ∏ i ∈ s, g (f i) := map_prod g f s

private lemma ringHom_map_pow_val {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (a : A) (n : ℕ) : g (a ^ n) = g a ^ n := map_pow g a n

private lemma ringHom_subtype_prod_val {R F B ι : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing B] {A : Subalgebra R F} (φ : A →+* B) (a : A) (s : Finset ι) (g : ι → F)
    (ha : (a : F) = ∏ i ∈ s, g i) (h : {i // i ∈ s} → A) (hfg : ∀ i : {i // i ∈ s}, (h i : F) = g i.1) :
    φ a = ∏ i ∈ s.attach, φ (h i) := by
  have heq : a = ∏ i ∈ s.attach, h i := Subtype.ext (by
    rw [ha, SubmonoidClass.coe_finsetProd, ← Finset.prod_attach s g]
    exact Finset.prod_congr rfl fun i _ => (hfg i).symm)
  rw [heq]; exact ringHom_map_prod_val φ s.attach h

private lemma ringHom_one_sub_mul_val {R V A K_v : Type*} [CommRing R] [CommRing V] [CommRing A]
    [CommRing K_v] [Algebra R A] [Algebra V K_v] (ψ : R →+* V) (φ : A →+* K_v)
    (hcompat : ∀ r : R, φ (algebraMap R A r) = algebraMap V K_v (ψ r))
    (r : R) {m : V} {x : A} (hm : algebraMap V K_v m = φ x) :
    algebraMap V K_v (1 - ψ r * m) = φ (1 - algebraMap R A r * x) := by
  rw [map_sub, map_one, map_mul, φ.map_sub, φ.map_one, φ.map_mul, hm, hcompat]

private lemma ringHom_sub_map_val {R V A K_v : Type*} [CommRing R] [CommRing V] [CommRing A]
    [CommRing K_v] [Algebra R A] [Algebra V K_v] (ψ : R →+* V) (φ : A →+* K_v)
    (hcompat : ∀ r : R, φ (algebraMap R A r) = algebraMap V K_v (ψ r))
    (r : R) {m : V} {x : A} (hm : algebraMap V K_v m = φ x) :
    algebraMap V K_v (m - ψ r) = φ (x - algebraMap R A r) := by
  rw [map_sub, φ.map_sub, hm, hcompat]

private lemma ringHom_one_add_mul_val {R V A K_v : Type*} [CommRing R] [CommRing V] [CommRing A]
    [CommRing K_v] [Algebra R A] [Algebra V K_v] (ψ : R →+* V) (φ : A →+* K_v)
    (hcompat : ∀ r : R, φ (algebraMap R A r) = algebraMap V K_v (ψ r))
    (r : R) {m : V} {x : A} (hm : algebraMap V K_v m = φ x) :
    algebraMap V K_v (1 + ψ r * m) = φ (1 + algebraMap R A r * x) := by
  rw [map_add, map_one, map_mul, φ.map_add, φ.map_one, φ.map_mul, hm, hcompat]

private lemma ringHom_punct_compat_val {R F V K_v : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing V] [CommRing K_v] [Algebra V K_v] {A P : Subalgebra R F} (hAP : A ≤ P)
    (ψ : R →+* V) (φA : A →+* K_v) (φP : P →+* K_v)
    (hA : ∀ r : R, φA (algebraMap R A r) = algebraMap V K_v (ψ r))
    (hlift : ∀ x : A, φP ⟨x.1, hAP x.2⟩ = φA x) (r : R) :
    φP (algebraMap R P r) = algebraMap V K_v (ψ r) := by
  have h1 : (algebraMap R P r : P) = ⟨(algebraMap R A r : A).1, hAP (algebraMap R A r).2⟩ := Subtype.ext rfl
  rw [h1, hlift, hA]

private lemma ringHom_inclusion_compat_val {R F V K_v : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [CommRing V] [CommRing K_v] [Algebra V K_v] {A B : Subalgebra R F} (hAB : A ≤ B)
    (ψ : R →+* V) (φB : B →+* K_v) (hB : ∀ r : R, φB (algebraMap R B r) = algebraMap V K_v (ψ r)) (r : R) :
    (φB.comp (Subalgebra.inclusion hAB).toRingHom) (algebraMap R A r) = algebraMap V K_v (ψ r) := by
  rw [RingHom.comp_apply]
  have h1 : (Subalgebra.inclusion hAB).toRingHom (algebraMap R A r) = algebraMap R B r := Subtype.ext rfl
  rw [h1, hB]

private lemma exists_away_lift {R F K_v : Type*} [CommRing R] [Field F] [Algebra R F] [Field K_v]
    {A P : Subalgebra R F} (hAP : A ≤ P) (h : A)
    (hloc : let _ : Algebra A P := (Subalgebra.inclusion hAP).toAlgebra; IsLocalization.Away h P)
    (φ : A →+* K_v) (hu : IsUnit (φ h)) :
    ∃ φP : P →+* K_v, ∀ x : A, φP ⟨x.1, hAP x.2⟩ = φ x := by
  let _ : Algebra A P := (Subalgebra.inclusion hAP).toAlgebra
  have _ : IsLocalization.Away h P := hloc
  exact ⟨IsLocalization.Away.lift h hu, fun x => IsLocalization.Away.lift_eq h hu x⟩

private lemma spec_comp_ι_eq_of_sup {R F K_v : Type u} [CommRing R] [CommRing F] [Algebra R F]
    [Field K_v] (D : SubringGlueData R F) {i j : D.J}
    (φi : D.A i →+* K_v) (φj : D.A j →+* K_v)
    (φ_sup : (D.A i ⊔ D.A j : Subalgebra R F) →+* K_v)
    (hL : φ_sup.comp (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j)).toRingHom = φi)
    (hR : φ_sup.comp (Subalgebra.inclusion (le_sup_right : D.A j ≤ D.A i ⊔ D.A j)).toRingHom = φj) :
    Spec.map (CommRingCat.ofHom φi) ≫ D.ι i = Spec.map (CommRingCat.ofHom φj) ≫ D.ι j := by
  rw [← hL, ← hR]
  have h1 : Spec.map (CommRingCat.ofHom (φ_sup.comp
      (Subalgebra.inclusion (le_sup_left : D.A i ≤ D.A i ⊔ D.A j)).toRingHom)) ≫ D.ι i =
      Spec.map (CommRingCat.ofHom φ_sup) ≫ D.toSchemeGlueData.f i j ≫ D.ι i := by
    dsimp only [SubringGlueData.toSchemeGlueData]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h2 : Spec.map (CommRingCat.ofHom (φ_sup.comp
      (Subalgebra.inclusion (le_sup_right : D.A j ≤ D.A i ⊔ D.A j)).toRingHom)) ≫ D.ι j =
      Spec.map (CommRingCat.ofHom φ_sup) ≫
        D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i ≫ D.ι j := by
    dsimp only [SubringGlueData.toSchemeGlueData]
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (· ≫ D.ι j) (congrArg Spec.map (congrArg CommRingCat.ofHom (RingHom.ext fun _ => rfl)))
  exact h1.trans ((congrArg (Spec.map (CommRingCat.ofHom φ_sup) ≫ ·)
    (D.toSchemeGlueData.glue_condition i j).symm).trans h2.symm)

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma algebraMap_normRing_ratFunc_val (a : normRingOfIntegers L) :
    algebraMap (normRingOfIntegers L) (RatFunc L) a = ratC (a : L) := rfl

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma exists_valRing_inv_of_unit_val {V K_v : Type u} [CommRing V] [IsDomain V]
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
private lemma mem_of_mem_properChildRoots_val {s : ProperCluster L f} {r : L}
    (hr : r ∈ properChildRoots f s) : r ∈ s.1 := by
  obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hr
  exact (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2.2.1).1 hrw

private def rootOffsetInt_val (s : ProperCluster L f) {r : L} (hr : r ∈ s.1) : normRingOfIntegers L :=
  ⟨rootOffset ϖ hϖ f s r, mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s hr)⟩

private def smExtCoeffInt_val (s : ProperCluster L f) {r : L} (hr : r ∈ (polyRootSetIn L f) \ s.1) :
    normRingOfIntegers L :=
  ⟨(ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r),
    mem_normRingOfIntegers_iff.mpr
      (norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).le⟩

private def anMidOffsetInt_val (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∈ (parentProper f t).1 \ t.1.1) : normRingOfIntegers L :=
  ⟨(r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t),
    mem_normRingOfIntegers_iff.mpr (by
      have hts : t.1.1 ⊆ (parentProper f t).1 :=
        (Finset.ssubset_iff_subset_ne.mp (isChildCluster_clusterParent t.1.2.1 t.2).2.2.1).1
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
      exact (div_le_one (clusterDiam_pos f (parentProper f t))).mpr
        (norm_sub_le_clusterDiam f (parentProper f t) (Finset.mem_sdiff.mp hr).1
          (hts (finsetCenter_mem t.1.2.1.2.1))))⟩

private lemma isUnit_anMidOffsetInt_val (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    {r : L} (hr : r ∈ (parentProper f t).1 \ t.1.1) : IsUnit (anMidOffsetInt_val ϖ hϖ f t hr) := by
  let s' := parentProper f t
  have hch_t' := isChildCluster_clusterParent t.1.2.1 t.2
  obtain ⟨w_ch, hw_ch, hrw⟩ := exists_childCluster_mem s'.2.1 s'.2.2 (Finset.mem_sdiff.mp hr).1
  have hne_ch : w_ch ≠ t.1.1 := fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hrw)
  have hnorm1 : ‖(anMidOffsetInt_val ϖ hϖ f t hr : L)‖ = 1 := by
    change ‖(r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s'‖ = 1
    rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth,
      norm_sub_eq_clusterDiam_of_diff_child f s' hw_ch hch_t' hne_ch hrw (finsetCenter_mem t.1.2.1.2.1),
      div_self (ne_of_gt (clusterDiam_pos f s'))]
  by_contra hnot
  exact ne_of_lt (mem_maximalIdeal_normRingOfIntegers_iff.mp ((IsLocalRing.mem_maximalIdeal _).mpr hnot)) hnorm1

private def anExtCoeffInt_val (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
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

private lemma denomInf_mem_ringInf_val : denomInf ϖ hϖ f hR2 ∈ ringInf ϖ hϖ f hR2 := by
  dsimp only [denomInf]
  exact prod_mem fun _ hr => sub_mem (one_mem _) (mul_mem
    ((ringInf ϖ hϖ f hR2).algebraMap_mem (rootOffsetInt_val ϖ hϖ f (rootProper f hR2) hr))
    (Algebra.subset_adjoin (Set.mem_insert _ _)))

private lemma denomSm_mem_ringSm_val (s : ProperCluster L f) : denomSm ϖ hϖ f s ∈ ringSm ϖ hϖ f s := by
  dsimp only [denomSm]
  refine mul_mem (prod_mem fun _ hr => sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    ((ringSm ϖ hϖ f s).algebraMap_mem (rootOffsetInt_val ϖ hϖ f s (mem_of_mem_properChildRoots_val f hr))))
    (prod_mem fun _ hr => add_mem (one_mem _) (mul_mem
      ((ringSm ϖ hϖ f s).algebraMap_mem (smExtCoeffInt_val ϖ hϖ f s hr))
      (Algebra.subset_adjoin (Set.mem_insert _ _))))

private lemma denomAn_mem_ringAn_val (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    denomAn ϖ hϖ f t ∈ ringAn ϖ hϖ f t := by
  dsimp only [denomAn]
  refine mul_mem (mul_mem (prod_mem fun _ hr => sub_mem (one_mem _) (mul_mem
    ((ringAn ϖ hϖ f t).algebraMap_mem (rootOffsetInt_val ϖ hϖ f t.1 hr))
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    (prod_mem fun _ hr => sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      ((ringAn ϖ hϖ f t).algebraMap_mem (anMidOffsetInt_val ϖ hϖ f t hr))))
    (prod_mem fun _ hr => add_mem (one_mem _) (mul_mem
      ((ringAn ϖ hϖ f t).algebraMap_mem (anExtCoeffInt_val ϖ hϖ f t hr))
      (Algebra.subset_adjoin (Set.mem_insert _ _))))

/-! ### Direct Lifts on `ringInf`, `ringAn`, and `ringSm` -/

/-- Direct lift on `ringInf` whenever `zInf ↦ m ∈ 𝔪_V`. -/
private lemma valuative_lift_on_ringInf {V K_v : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2} {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v))) (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (i : ChartIdx L f) (φ : chartRing ϖ hϖ f hR2 i →+* K_v)
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι i)
    (φ_sup : (chartRing ϖ hϖ f hR2 i ⊔ ringInf ϖ hϖ f hR2 : Subalgebra (normRingOfIntegers L) (RatFunc L)) →+* K_v)
    (hleft : φ_sup.comp (Subalgebra.inclusion (le_sup_left : chartRing ϖ hϖ f hR2 i ≤ _)).toRingHom = φ)
    (hcompat : ∀ r : normRingOfIntegers L, φ_sup (algebraMap (normRingOfIntegers L) _ r) = algebraMap V K_v (ψ r))
    {mz : V} (hmz_max : mz ∈ IsLocalRing.maximalIdeal V)
    (hmz_eq : algebraMap V K_v mz =
      φ_sup ⟨zInfCoord ϖ hϖ f hR2, mem_sup_right_val (Algebra.subset_adjoin (Set.mem_insert _ _))⟩) :
    hsq.HasLift := by
  let φInf : ringInf ϖ hϖ f hR2 →+* K_v :=
    φ_sup.comp (Subalgebra.inclusion (le_sup_right : ringInf ϖ hϖ f hR2 ≤ _)).toRingHom
  have hφInf_compat := ringHom_inclusion_compat_val (le_sup_right : ringInf ϖ hϖ f hR2 ≤ _) ψ φ_sup hcompat
  let zInf : ringInf ϖ hϖ f hR2 := ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hmz_inf : algebraMap V K_v mz = φInf zInf := hmz_eq
  let wInf : V := ∏ r ∈ (polyRootSetIn L f).attach,
    (1 - ψ (rootOffsetInt_val ϖ hϖ f (rootProper f hR2) (show r.1 ∈ (rootProper f hR2).1 from r.2)) * mz)
  have hwInf_unit : IsUnit wInf :=
    IsUnit.prod_iff.mpr fun _ _ => isUnit_of_one_sub_maxIdeal (Ideal.mul_mem_left _ _ hmz_max)
  have hwInf_eq : algebraMap V K_v wInf = φInf ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInf_val ϖ hϖ f hR2⟩ := by
    dsimp only [wInf]
    rw [ringHom_map_prod_val (algebraMap V K_v),
      ringHom_subtype_prod_val φInf ⟨denomInf ϖ hϖ f hR2, denomInf_mem_ringInf_val ϖ hϖ f hR2⟩ (polyRootSetIn L f)
        (fun r => 1 - ratC (rootOffset ϖ hϖ f (rootProper f hR2) r) * zInfCoord ϖ hϖ f hR2) rfl
        (fun r => 1 - algebraMap (normRingOfIntegers L) (ringInf ϖ hϖ f hR2)
          (rootOffsetInt_val ϖ hϖ f (rootProper f hR2) (show r.1 ∈ (rootProper f hR2).1 from r.2)) * zInf)
        (fun _ => rfl)]
    exact Finset.prod_congr rfl fun _ _ => ringHom_one_sub_mul_val ψ φInf hφInf_compat _ hmz_inf
  obtain ⟨θ, hθ_eq, hθ_ψ⟩ := lift_subalgebra_to_valRing ψ φInf hφInf_compat rfl (by
    rintro y (rfl | rfl)
    · exact ⟨mz, hmz_inf⟩
    · exact exists_valRing_inv_of_unit_val φInf (denomInf_mem_ringInf_val ϖ hϖ f hR2) _
        (denomInf_ne_zero ϖ hϖ f hR2) hwInf_unit hwInf_eq)
  exact hasLift_of_sup_hom ϖ hϖ f hR2 hsq ψ hi₂ i (Sum.inl ⟨()⟩) φ hi₁ θ hθ_ψ φ_sup hleft
    (by ext x; exact (RingHom.congr_fun hθ_eq x).symm)

private lemma denomAn_part1_eq_val {V K_v : Type u} [CommRing V] [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φAn : ringAn ϖ hϖ f t →+* K_v) (hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mv : V} (hmv_eq : algebraMap V K_v mv =
      φAn ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩) :
    algebraMap V K_v (∏ r ∈ t.1.1.attach, (1 - ψ (rootOffsetInt_val ϖ hϖ f t.1 r.2) * mv)) =
      φAn ⟨∏ r ∈ t.1.1, (1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t),
        prod_mem fun _ hr => sub_mem (one_mem _) (mul_mem ((ringAn ϖ hϖ f t).algebraMap_mem (rootOffsetInt_val ϖ hϖ f t.1 hr))
          (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))⟩ := by
  let vt : ringAn ϖ hϖ f t := ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  rw [ringHom_map_prod_val (algebraMap V K_v), ringHom_subtype_prod_val φAn _ t.1.1
    (fun r => 1 - ratC (rootOffset ϖ hϖ f t.1 r) * vCoord ϖ hϖ f t) rfl
    (fun r => 1 - algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (rootOffsetInt_val ϖ hϖ f t.1 r.2) * vt) (fun _ => rfl)]
  exact Finset.prod_congr rfl fun _ _ => ringHom_one_sub_mul_val ψ φAn hφAn_compat _ hmv_eq

private lemma denomAn_part2_eq_val {V K_v : Type u} [CommRing V] [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φAn : ringAn ϖ hϖ f t →+* K_v) (hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mu : V} (hmu_eq : algebraMap V K_v mu = φAn ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) :
    algebraMap V K_v (∏ r ∈ ((parentProper f t).1 \ t.1.1).attach, (mu - ψ (anMidOffsetInt_val ϖ hϖ f t r.2))) =
      φAn ⟨∏ r ∈ (parentProper f t).1 \ t.1.1,
        (uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t))),
        prod_mem fun _ hr => sub_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
          ((ringAn ϖ hϖ f t).algebraMap_mem (anMidOffsetInt_val ϖ hϖ f t hr))⟩ := by
  let ut : ringAn ϖ hϖ f t := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  rw [ringHom_map_prod_val (algebraMap V K_v), ringHom_subtype_prod_val φAn _ ((parentProper f t).1 \ t.1.1)
    (fun r => uCoord ϖ hϖ f t - ratC ((r - finsetCenter t.1.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t))) rfl
    (fun r => ut - algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (anMidOffsetInt_val ϖ hϖ f t r.2)) (fun _ => rfl)]
  exact Finset.prod_congr rfl fun _ _ => ringHom_sub_map_val ψ φAn hφAn_compat _ hmu_eq

private lemma denomAn_part3_eq_val {V K_v : Type u} [CommRing V] [Field K_v] [Algebra V K_v]
    (ψ : normRingOfIntegers L →+* V) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φAn : ringAn ϖ hϖ f t →+* K_v) (hφAn_compat : ∀ r : normRingOfIntegers L, φAn (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    {mu : V} (hmu_eq : algebraMap V K_v mu = φAn ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) :
    algebraMap V K_v (∏ r ∈ ((polyRootSetIn L f) \ (parentProper f t).1).attach,
        (1 + ψ (anExtCoeffInt_val ϖ hϖ f t r.2) * mu)) =
      φAn ⟨∏ r ∈ (polyRootSetIn L f) \ (parentProper f t).1,
        (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t),
        prod_mem fun _ hr => add_mem (one_mem _) (mul_mem
          ((ringAn ϖ hϖ f t).algebraMap_mem (anExtCoeffInt_val ϖ hϖ f t hr)) (Algebra.subset_adjoin (Set.mem_insert _ _)))⟩ := by
  let ut : ringAn ϖ hϖ f t := ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  rw [ringHom_map_prod_val (algebraMap V K_v), ringHom_subtype_prod_val φAn _ ((polyRootSetIn L f) \ (parentProper f t).1)
    (fun r => 1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t) / (finsetCenter t.1.1 - r)) * uCoord ϖ hϖ f t) rfl
    (fun r => 1 + algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) (anExtCoeffInt_val ϖ hϖ f t r.2) * ut) (fun _ => rfl)]
  exact Finset.prod_congr rfl fun _ _ => ringHom_one_add_mul_val ψ φAn hφAn_compat _ hmu_eq

/-- Direct lift on `ringAn t` whenever `u_t ↦ mu ∈ 𝔪_V` and `v_t ↦ mv ∈ 𝔪_V`. -/
private lemma valuative_lift_on_ringAn {V K_v : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2} {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v))) (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (i : ChartIdx L f) (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (φ : chartRing ϖ hϖ f hR2 i →+* K_v) (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι i)
    (φ_sup : (chartRing ϖ hϖ f hR2 i ⊔ ringAn ϖ hϖ f t : Subalgebra (normRingOfIntegers L) (RatFunc L)) →+* K_v)
    (hleft : φ_sup.comp (Subalgebra.inclusion (le_sup_left : chartRing ϖ hϖ f hR2 i ≤ _)).toRingHom = φ)
    (hcompat : ∀ r : normRingOfIntegers L, φ_sup (algebraMap (normRingOfIntegers L) _ r) = algebraMap V K_v (ψ r))
    {mu mv : V} (hmu_max : mu ∈ IsLocalRing.maximalIdeal V) (hmv_max : mv ∈ IsLocalRing.maximalIdeal V)
    (hmu_eq : algebraMap V K_v mu = φ_sup ⟨uCoord ϖ hϖ f t, mem_sup_right_val (Algebra.subset_adjoin (Set.mem_insert _ _))⟩)
    (hmv_eq : algebraMap V K_v mv =
      φ_sup ⟨vCoord ϖ hϖ f t, mem_sup_right_val (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))⟩) :
    hsq.HasLift := by
  let φAn : ringAn ϖ hϖ f t →+* K_v :=
    φ_sup.comp (Subalgebra.inclusion (le_sup_right : ringAn ϖ hϖ f t ≤ _)).toRingHom
  have hφAn_compat := ringHom_inclusion_compat_val (le_sup_right : ringAn ϖ hϖ f t ≤ _) ψ φ_sup hcompat
  let w1 : V := ∏ r ∈ t.1.1.attach, (1 - ψ (rootOffsetInt_val ϖ hϖ f t.1 r.2) * mv)
  let w2 : V := ∏ r ∈ ((parentProper f t).1 \ t.1.1).attach, (mu - ψ (anMidOffsetInt_val ϖ hϖ f t r.2))
  let w3 : V := ∏ r ∈ ((polyRootSetIn L f) \ (parentProper f t).1).attach,
    (1 + ψ (anExtCoeffInt_val ϖ hϖ f t r.2) * mu)
  have hw_unit : IsUnit (w1 * w2 * w3) :=
    ((IsUnit.prod_iff.mpr fun _ _ => isUnit_of_one_sub_maxIdeal (Ideal.mul_mem_left _ _ hmv_max)).mul
      (IsUnit.prod_iff.mpr fun r _ => by
        rw [show mu - ψ (anMidOffsetInt_val ϖ hϖ f t r.2) = -(ψ (anMidOffsetInt_val ϖ hϖ f t r.2)) + mu by ring]
        exact isUnit_of_sub_mem_maxIdeal ((isUnit_anMidOffsetInt_val ϖ hϖ f t r.2).map ψ).neg hmu_max)).mul
      (IsUnit.prod_iff.mpr fun _ _ => isUnit_of_one_add_maxIdeal (Ideal.mul_mem_left _ _ hmu_max))
  have hw_eq : algebraMap V K_v (w1 * w2 * w3) = φAn ⟨denomAn ϖ hϖ f t, denomAn_mem_ringAn_val ϖ hϖ f t⟩ := by
    have hP1 := denomAn_part1_eq_val ϖ hϖ f ψ t φAn hφAn_compat hmv_eq
    have hP2 := denomAn_part2_eq_val ϖ hϖ f ψ t φAn hφAn_compat hmu_eq
    have hP3 := denomAn_part3_eq_val ϖ hϖ f ψ t φAn hφAn_compat hmu_eq
    dsimp only [w1, w2, w3]
    rw [map_mul, map_mul, hP1, hP2, hP3, ← φAn.map_mul, ← φAn.map_mul]
    exact congrArg φAn (Subtype.ext rfl)
  obtain ⟨θ, hθ_eq, hθ_ψ⟩ := lift_subalgebra_to_valRing ψ φAn hφAn_compat rfl (by
    rintro y (rfl | rfl | rfl)
    · exact ⟨mu, hmu_eq⟩
    · exact ⟨mv, hmv_eq⟩
    · exact exists_valRing_inv_of_unit_val φAn (denomAn_mem_ringAn_val ϖ hϖ f t) _
        (denomAn_ne_zero ϖ hϖ f t) hw_unit hw_eq)
  exact hasLift_of_sup_hom ϖ hϖ f hR2 hsq ψ hi₂ i (Sum.inr (Sum.inr t)) φ hi₁ θ hθ_ψ φ_sup hleft
    (by ext x; exact (RingHom.congr_fun hθ_eq x).symm)

/-- **Case 1 (complete)**: valuative lift from ANY chart `i` when `ψ ϖ = 0`. -/
private lemma valuative_lift_varpi_zero {V K_v : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2} {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v))) (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ)) (hψ0 : ψ ϖ = 0)
    (i : ChartIdx L f) (φ : chartRing ϖ hϖ f hR2 i →+* K_v)
    (hcompat : ∀ r : normRingOfIntegers L, φ (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι i) : hsq.HasLift := by
  let D := clusterModelGlueData ϖ hϖ f hR2
  rcases i with ⟨⟨⟩⟩ | s | t
  · by_cases hz : φ ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 0
    · exact valuative_lift_on_ringInf ϖ hϖ f hR2 hsq ψ hi₂ (Sum.inl ⟨()⟩) φ hi₁
        (φ.comp (Subalgebra.equivOfEq _ _ (sup_idem _)).toRingHom) (RingHom.ext fun _ => rfl)
        (fun r => hcompat r) (zero_mem _) (by rw [map_zero]; exact hz.symm)
    · let R0 := rootProper f hR2
      obtain ⟨φP, hφP_lift⟩ := exists_away_lift (ringInf_le_ringPunct ϖ hϖ f hR2)
        ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
        (ringPunct_isLoc_ringInf ϖ hϖ f hR2) φ (isUnit_iff_ne_zero.mpr hz)
      let φSm : ringSm ϖ hϖ f R0 →+* K_v := φP.comp (Subalgebra.inclusion (ringSm_le_ringPunct ϖ hϖ f R0)).toRingHom
      have hi₁' : i₁ = Spec.map (CommRingCat.ofHom φSm) ≫ D.ι (Sum.inr (Sum.inl R0)) :=
        hi₁.trans (spec_comp_ι_eq_of_sup D (i := Sum.inl ⟨()⟩) (j := Sum.inr (Sum.inl R0)) φ φSm
          (φP.comp (Subalgebra.inclusion (sup_le (ringInf_le_ringPunct ϖ hϖ f hR2)
            (ringSm_le_ringPunct ϖ hϖ f R0))).toRingHom)
          (RingHom.ext fun x => hφP_lift x) (RingHom.ext fun _ => rfl))
      have hφP_compat := ringHom_punct_compat_val (ringInf_le_ringPunct ϖ hϖ f hR2) ψ φ φP hcompat hφP_lift
      exact valuative_lift_from_sm_varpi_zero ϖ hϖ f hR2 hsq ψ hi₂ hψ0 R0 φSm
        (ringHom_inclusion_compat_val (ringSm_le_ringPunct ϖ hϖ f R0) ψ φP hφP_compat) hi₁'
  · exact valuative_lift_from_sm_varpi_zero ϖ hϖ f hR2 hsq ψ hi₂ hψ0 s φ hcompat hi₁
  · by_cases hu : φ ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 0
    · by_cases hv : φ ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ = 0
      · exact valuative_lift_on_ringAn ϖ hϖ f hR2 hsq ψ hi₂ (Sum.inr (Sum.inr t)) t φ hi₁
          (φ.comp (Subalgebra.equivOfEq _ _ (sup_idem _)).toRingHom) (RingHom.ext fun _ => rfl)
          (fun r => hcompat r) (zero_mem _) (zero_mem _)
          (by rw [map_zero]; exact hu.symm) (by rw [map_zero]; exact hv.symm)
      · obtain ⟨φP, hφP_lift⟩ := exists_away_lift (ringAn_le_ringPunct_self ϖ hϖ f t)
          ⟨vCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
          (ringPunct_self_isLoc_ringAn ϖ hϖ f t) φ (isUnit_iff_ne_zero.mpr hv)
        let φSm : ringSm ϖ hϖ f t.1 →+* K_v := φP.comp (Subalgebra.inclusion (ringSm_le_ringPunct ϖ hϖ f t.1)).toRingHom
        have hi₁' : i₁ = Spec.map (CommRingCat.ofHom φSm) ≫ D.ι (Sum.inr (Sum.inl t.1)) :=
          hi₁.trans (spec_comp_ι_eq_of_sup D (i := Sum.inr (Sum.inr t)) (j := Sum.inr (Sum.inl t.1)) φ φSm
            (φP.comp (Subalgebra.inclusion (sup_le (ringAn_le_ringPunct_self ϖ hϖ f t)
              (ringSm_le_ringPunct ϖ hϖ f t.1))).toRingHom)
            (RingHom.ext fun x => hφP_lift x) (RingHom.ext fun _ => rfl))
        have hφP_compat := ringHom_punct_compat_val (ringAn_le_ringPunct_self ϖ hϖ f t) ψ φ φP hcompat hφP_lift
        exact valuative_lift_from_sm_varpi_zero ϖ hϖ f hR2 hsq ψ hi₂ hψ0 t.1 φSm
          (ringHom_inclusion_compat_val (ringSm_le_ringPunct ϖ hϖ f t.1) ψ φP hφP_compat) hi₁'
    · let s := parentProper f t
      obtain ⟨φP, hφP_lift⟩ := exists_away_lift (ringAn_le_ringPunct_parent ϖ hϖ f t)
        ⟨uCoord ϖ hϖ f t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
        (ringPunct_parent_isLoc_ringAn ϖ hϖ f t) φ (isUnit_iff_ne_zero.mpr hu)
      let φSm : ringSm ϖ hϖ f s →+* K_v := φP.comp (Subalgebra.inclusion (ringSm_le_ringPunct ϖ hϖ f s)).toRingHom
      have hi₁' : i₁ = Spec.map (CommRingCat.ofHom φSm) ≫ D.ι (Sum.inr (Sum.inl s)) :=
        hi₁.trans (spec_comp_ι_eq_of_sup D (i := Sum.inr (Sum.inr t)) (j := Sum.inr (Sum.inl s)) φ φSm
          (φP.comp (Subalgebra.inclusion (sup_le (ringAn_le_ringPunct_parent ϖ hϖ f t)
            (ringSm_le_ringPunct ϖ hϖ f s))).toRingHom)
          (RingHom.ext fun x => hφP_lift x) (RingHom.ext fun _ => rfl))
      have hφP_compat := ringHom_punct_compat_val (ringAn_le_ringPunct_parent ϖ hϖ f t) ψ φ φP hcompat hφP_lift
      exact valuative_lift_from_sm_varpi_zero ϖ hϖ f hR2 hsq ψ hi₂ hψ0 s φSm
        (ringHom_inclusion_compat_val (ringSm_le_ringPunct ϖ hϖ f s) ψ φP hφP_compat) hi₁'

/-- **Case 2 helper**: direct lift on `ringSm s` from `φ_sup : chartRing i ⊔ ringSm s →+* K_v` when
`x_s ↦ v ∈ V` and every factor of `denomSm s` maps into `Vˣ`. -/
private lemma valuative_lift_on_ringSm {V K_v : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2} {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v))) (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (i : ChartIdx L f) (s : ProperCluster L f) (φ : chartRing ϖ hϖ f hR2 i →+* K_v)
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι i)
    (φ_sup : (chartRing ϖ hϖ f hR2 i ⊔ ringSm ϖ hϖ f s : Subalgebra (normRingOfIntegers L) (RatFunc L)) →+* K_v)
    (hleft : φ_sup.comp (Subalgebra.inclusion (le_sup_left : chartRing ϖ hϖ f hR2 i ≤ _)).toRingHom = φ)
    (hcompat : ∀ r : normRingOfIntegers L, φ_sup (algebraMap (normRingOfIntegers L) _ r) = algebraMap V K_v (ψ r))
    {v : V} (hv_eq : algebraMap V K_v v = φ_sup ⟨xCoord ϖ hϖ f s, mem_sup_right_val (Algebra.subset_adjoin (Set.mem_insert _ _))⟩)
    (h1u : ∀ (r : L) (hrp : r ∈ properChildRoots f s), IsUnit (v - ψ (rootOffsetInt_val ϖ hϖ f s (mem_of_mem_properChildRoots_val f hrp))))
    (h2u : ∀ (r : L) (hr : r ∈ (polyRootSetIn L f) \ s.1), IsUnit (1 + ψ (smExtCoeffInt_val ϖ hϖ f s hr) * v)) :
    hsq.HasLift := by
  let φSm : ringSm ϖ hϖ f s →+* K_v :=
    φ_sup.comp (Subalgebra.inclusion (le_sup_right : ringSm ϖ hϖ f s ≤ _)).toRingHom
  have hφSm_compat := ringHom_inclusion_compat_val (le_sup_right : ringSm ϖ hϖ f s ≤ _) ψ φ_sup hcompat
  let xs : ringSm ϖ hϖ f s := ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hv_sm : algebraMap V K_v v = φSm xs := hv_eq
  let u1 : V := ∏ r ∈ (properChildRoots f s).attach,
    (v - ψ (rootOffsetInt_val ϖ hϖ f s (mem_of_mem_properChildRoots_val f r.2)))
  let u2 : V := ∏ r ∈ ((polyRootSetIn L f) \ s.1).attach, (1 + ψ (smExtCoeffInt_val ϖ hϖ f s r.2) * v)
  have hu_unit : IsUnit (u1 * u2) :=
    (IsUnit.prod_iff.mpr fun r _ => h1u r.1 r.2).mul (IsUnit.prod_iff.mpr fun r _ => h2u r.1 r.2)
  have hu_eq : algebraMap V K_v (u1 * u2) = φSm ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSm_val ϖ hϖ f s⟩ := by
    let P1 : ringSm ϖ hϖ f s :=
      ⟨∏ r ∈ properChildRoots f s, (xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)),
        prod_mem fun _ hr => sub_mem xs.2 ((ringSm ϖ hϖ f s).algebraMap_mem
          (rootOffsetInt_val ϖ hϖ f s (mem_of_mem_properChildRoots_val f hr)))⟩
    let P2 : ringSm ϖ hϖ f s :=
      ⟨∏ r ∈ (polyRootSetIn L f) \ s.1,
        (1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s),
        prod_mem fun _ hr => add_mem (one_mem _) (mul_mem
          ((ringSm ϖ hϖ f s).algebraMap_mem (smExtCoeffInt_val ϖ hϖ f s hr)) xs.2)⟩
    have hmul : P1 * P2 = ⟨denomSm ϖ hϖ f s, denomSm_mem_ringSm_val ϖ hϖ f s⟩ := Subtype.ext rfl
    have hP1 : algebraMap V K_v u1 = φSm P1 := by
      dsimp only [u1]
      rw [ringHom_map_prod_val (algebraMap V K_v),
        ringHom_subtype_prod_val φSm P1 (properChildRoots f s)
          (fun r => xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)) rfl
          (fun r => xs - algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
            (rootOffsetInt_val ϖ hϖ f s (mem_of_mem_properChildRoots_val f r.2)))
          (fun _ => rfl)]
      exact Finset.prod_congr rfl fun _ _ => ringHom_sub_map_val ψ φSm hφSm_compat _ hv_sm
    have hP2 : algebraMap V K_v u2 = φSm P2 := by
      dsimp only [u2]
      rw [ringHom_map_prod_val (algebraMap V K_v),
        ringHom_subtype_prod_val φSm P2 ((polyRootSetIn L f) \ s.1)
          (fun r => 1 + ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * xCoord ϖ hϖ f s) rfl
          (fun r => 1 + algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s) (smExtCoeffInt_val ϖ hϖ f s r.2) * xs)
          (fun _ => rfl)]
      exact Finset.prod_congr rfl fun _ _ => ringHom_one_add_mul_val ψ φSm hφSm_compat _ hv_sm
    rw [map_mul, hP1, hP2, ← φSm.map_mul, hmul]
  obtain ⟨θ, hθ_eq, hθ_ψ⟩ := lift_subalgebra_to_valRing ψ φSm hφSm_compat rfl (by
    rintro y (rfl | rfl)
    · exact ⟨v, hv_sm⟩
    · exact exists_valRing_inv_of_unit_val φSm (denomSm_mem_ringSm_val ϖ hϖ f s) _
        (denomSm_ne_zero ϖ hϖ f s) hu_unit hu_eq)
  exact hasLift_of_sup_hom ϖ hϖ f hR2 hsq ψ hi₂ i (Sum.inr (Sum.inl s)) φ hi₁ θ hθ_ψ φ_sup hleft
    (by ext x; exact (RingHom.congr_fun hθ_eq x).symm)

/-! ### Case 2: Valuative Lift from `ringGen` (`ψ ϖ ≠ 0`) -/

private lemma ringGen_field_to_valRing {V K_v : Type u} [CommRing V] [IsDomain V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    (ψ : normRingOfIntegers L →+* V) (φG : ringGen ϖ f →+* K_v)
    (hφG_compat : ∀ r : normRingOfIntegers L, φG (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (hψ_unit : IsUnit (ψ ϖ)) (a : L) :
    ∃ v : V, algebraMap V K_v v = φG ⟨ratC a, ratC_mem_ringGen ϖ hϖ f a⟩ ∧ (a ≠ 0 → IsUnit v) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  obtain ⟨uϖ, huϖ⟩ := hψ_unit
  have hψ_inv : algebraMap V K_v (↑uϖ⁻¹ : V) =
      φG ⟨ratC ((ϖ : L)⁻¹), Algebra.subset_adjoin (Set.mem_insert _ _)⟩ := by
    let wϖ : ringGen ϖ f := algebraMap (normRingOfIntegers L) (ringGen ϖ f) ϖ
    let wϖ_inv : ringGen ϖ f := ⟨ratC ((ϖ : L)⁻¹), Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    have hmul_g : wϖ * wϖ_inv = 1 := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_one]
      dsimp only [wϖ, wϖ_inv]
      rw [Subalgebra.coe_algebraMap, algebraMap_normRing_ratFunc_val, ← map_mul, mul_inv_cancel₀ hϖ_ne, map_one]
    have h1 : φG wϖ * φG wϖ_inv = 1 := by rw [← φG.map_mul, hmul_g, φG.map_one]
    have h2 : algebraMap V K_v (ψ ϖ) * algebraMap V K_v (↑uϖ⁻¹ : V) = 1 := by
      rw [← map_mul, ← huϖ, uϖ.mul_inv, map_one]
    rw [← hφG_compat ϖ] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, ?_, fun h => absurd rfl h⟩
    have h0 : (⟨ratC (0 : L), ratC_mem_ringGen ϖ hϖ f 0⟩ : ringGen ϖ f) = 0 := Subtype.ext (map_zero ratC)
    rw [map_zero, h0, φG.map_zero]
  · have hex : ∀ x : L, x ≠ 0 → ∃ v : V, algebraMap V K_v v = φG ⟨ratC x, ratC_mem_ringGen ϖ hϖ f x⟩ := fun x hx => by
      by_cases hle : ‖x‖ ≤ 1
      · exact ⟨ψ ⟨x, mem_normRingOfIntegers_iff.mpr hle⟩, (hφG_compat _).symm⟩
      · let n := idealValDVR (normRingOfIntegers L)
          (Ideal.span {(⟨x⁻¹, mem_normRingOfIntegers_iff.mpr (by
            rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hle)))⟩ : normRingOfIntegers L)})
          (Ideal.span_singleton_eq_bot.not.mpr fun h0 => inv_ne_zero hx (congrArg Subtype.val h0))
        have hx_norm : ‖x * (ϖ : L) ^ n‖ = 1 := by
          have h1 := norm_eq_norm_varpi_zpow ϖ hϖ hx
          dsimp only [valOfNonzero] at h1; rw [dite_eq_right hle, zpow_neg, zpow_natCast] at h1
          rw [norm_mul, h1, norm_pow, inv_mul_cancel₀ (pow_ne_zero n (norm_ne_zero_iff.mpr hϖ_ne))]
        let xϖ : normRingOfIntegers L := ⟨x * (ϖ : L) ^ n, mem_normRingOfIntegers_iff.mpr hx_norm.le⟩
        let wϖ_inv : ringGen ϖ f := ⟨ratC ((ϖ : L)⁻¹), Algebra.subset_adjoin (Set.mem_insert _ _)⟩
        have hmul_x : algebraMap (normRingOfIntegers L) (ringGen ϖ f) xϖ * wϖ_inv ^ n =
            ⟨ratC x, ratC_mem_ringGen ϖ hϖ f x⟩ := by
          apply Subtype.ext
          rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_pow, algebraMap_normRing_ratFunc_val]
          dsimp only [xϖ, wϖ_inv]
          rw [← map_pow, ← map_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hϖ_ne, one_pow, mul_one]
        refine ⟨ψ xϖ * (↑uϖ⁻¹ : V) ^ n, ?_⟩
        rw [map_mul, map_pow, hψ_inv, ← hφG_compat xϖ, ← ringHom_map_pow_val φG, ← φG.map_mul, hmul_x]
    obtain ⟨v, hv⟩ := hex a ha0
    obtain ⟨v', hv'⟩ := hex a⁻¹ (inv_ne_zero ha0)
    refine ⟨v, hv, fun _ => isUnit_iff_exists_inv.mpr ⟨v', IsFractionRing.injective V K_v ?_⟩⟩
    have hmul_a : (⟨ratC a, ratC_mem_ringGen ϖ hϖ f a⟩ : ringGen ϖ f) *
        ⟨ratC a⁻¹, ratC_mem_ringGen ϖ hϖ f a⁻¹⟩ = 1 := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_one, ← map_mul, mul_inv_cancel₀ ha0, map_one]
    rw [map_mul, hv, hv', ← φG.map_mul, hmul_a, φG.map_one, map_one]

private lemma ringGen_zInf_eq_inv_xR {K_v : Type u} [Field K_v] (φG : ringGen ϖ f →+* K_v) :
    φG ⟨zInfCoord ϖ hϖ f hR2, chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inl ⟨()⟩)
      (Algebra.subset_adjoin (Set.mem_insert _ _))⟩ =
    (φG ⟨xCoord ϖ hϖ f (rootProper f hR2),
      chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl (rootProper f hR2)))
        (Algebra.subset_adjoin (Set.mem_insert _ _))⟩)⁻¹ := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  let z_g : ringGen ϖ f := ⟨zInfCoord ϖ hϖ f hR2,
    chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inl ⟨()⟩) (Algebra.subset_adjoin (Set.mem_insert _ _))⟩
  let x_g : ringGen ϖ f := ⟨xCoord ϖ hϖ f (rootProper f hR2),
    chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl (rootProper f hR2)))
      (Algebra.subset_adjoin (Set.mem_insert _ _))⟩
  have hmul_g : z_g * x_g = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_one]
    dsimp only [z_g, x_g, zInfCoord, xCoord]
    exact inv_mul_cancel₀ (div_ne_zero (ratX_sub_ratC_ne_zero _)
      ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)))
  have hmul : φG z_g * φG x_g = 1 := by rw [← φG.map_mul, hmul_g, φG.map_one]
  exact eq_inv_of_mul_eq_one_left hmul

private lemma field_rescale_rel {F : Type*} [Field F] {a b x y u v z : F}
    (ha : a ≠ 0) (hx : x - u = z / a) (hy : y - v = z / b) :
    (a / b) * x + v = y + (a / b) * u := by
  have h1 : (a / b) * (x - u) = y - v := by
    rw [hx, hy, div_mul_div_comm, mul_comm a z, mul_div_mul_right _ _ ha]
  rw [mul_sub] at h1
  rw [eq_add_of_sub_eq h1, add_right_comm, sub_add_cancel]

private def ringGenSupHom {K_v : Type u} [Field K_v] (φG : ringGen ϖ f →+* K_v) (i j : ChartIdx L f) :
    (chartRing ϖ hϖ f hR2 i ⊔ chartRing ϖ hϖ f hR2 j : Subalgebra (normRingOfIntegers L) (RatFunc L)) →+* K_v :=
  φG.comp (Subalgebra.inclusion (sup_le (chartRing_le_ringGen ϖ hϖ f hR2 i) (chartRing_le_ringGen ϖ hϖ f hR2 j))).toRingHom

private lemma ringGenSupHom_left {K_v : Type u} [Field K_v] {i : ChartIdx L f} {φ : chartRing ϖ hϖ f hR2 i →+* K_v}
    {φG : ringGen ϖ f →+* K_v} (hφG_i : φG.comp (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 i)).toRingHom = φ)
    (j : ChartIdx L f) :
    (ringGenSupHom ϖ hϖ f hR2 φG i j).comp (Subalgebra.inclusion (le_sup_left : chartRing ϖ hϖ f hR2 i ≤ _)).toRingHom = φ :=
  RingHom.ext fun x => RingHom.congr_fun hφG_i x

private lemma ringGenSupHom_compat {V K_v : Type u} [CommRing V] [Field K_v] [Algebra V K_v]
    {ψ : normRingOfIntegers L →+* V} {φG : ringGen ϖ f →+* K_v}
    (hφG_compat : ∀ r : normRingOfIntegers L, φG (algebraMap _ _ r) = algebraMap V K_v (ψ r)) (i j : ChartIdx L f) (r : normRingOfIntegers L) :
    ringGenSupHom ϖ hϖ f hR2 φG i j (algebraMap (normRingOfIntegers L) _ r) = algebraMap V K_v (ψ r) :=
  ringHom_inclusion_compat_val (sup_le (chartRing_le_ringGen ϖ hϖ f hR2 i) (chartRing_le_ringGen ϖ hϖ f hR2 j)) ψ φG hφG_compat r

private lemma ringGenSupHom_apply_right {K_v : Type u} [Field K_v] (φG : ringGen ϖ f →+* K_v)
    (i j : ChartIdx L f) {x : RatFunc L} (hx : x ∈ chartRing ϖ hϖ f hR2 j) :
    ringGenSupHom ϖ hϖ f hR2 φG i j ⟨x, mem_sup_right_val hx⟩ = φG ⟨x, chartRing_le_ringGen ϖ hϖ f hR2 j hx⟩ := rfl

private lemma ringHom_rescale_K {R V A K_v : Type*} [CommRing R] [CommRing V] [CommRing A]
    [Field K_v] [Algebra R A] [Algebra V K_v] (ψ : R →+* V) (φ : A →+* K_v)
    (hcompat : ∀ r : R, φ (algebraMap R A r) = algebraMap V K_v (ψ r))
    {a₁ a₂ : R} {c x₁ x₂ : A} {cV v₁ : V}
    (hrel : c * x₁ + algebraMap R A a₂ = x₂ + c * algebraMap R A a₁)
    (hc : algebraMap V K_v cV = φ c) (hx₁ : algebraMap V K_v v₁ = φ x₁) :
    algebraMap V K_v (cV * (v₁ - ψ a₁) + ψ a₂) = φ x₂ := by
  have hK : φ c * φ x₁ + φ (algebraMap R A a₂) = φ x₂ + φ c * φ (algebraMap R A a₁) := by
    rw [← φ.map_mul, ← φ.map_mul, ← φ.map_add, ← φ.map_add, hrel]
  rw [(algebraMap V K_v).map_add, (algebraMap V K_v).map_mul, map_sub (algebraMap V K_v),
    hc, hx₁, ← hcompat a₁, ← hcompat a₂, mul_sub, sub_add_eq_add_sub, hK, add_sub_cancel_right]

private lemma subalgebra_s0_xCoord_eq {V K_v : Type u} [CommRing V] [Field K_v] [Algebra V K_v]
    {A : Subalgebra (normRingOfIntegers L) (RatFunc L)}
    (ψ : normRingOfIntegers L →+* V) (φG : A →+* K_v)
    (hφG_compat : ∀ r : normRingOfIntegers L, φG (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (s₁ s₂ : ProperCluster L f) {r₀ : L} (hr₁ : r₀ ∈ s₁.1) (hr₂ : r₀ ∈ s₂.1)
    {hx₁ : xCoord ϖ hϖ f s₁ ∈ A} {hx₂ : xCoord ϖ hϖ f s₂ ∈ A}
    {hc₁ : ratC ((ϖ : L) ^ (clusterDepth ϖ hϖ f s₁ - clusterDepth ϖ hϖ f s₂)) ∈ A}
    {v₁ c₁ : V} (hv₁ : algebraMap V K_v v₁ = φG ⟨xCoord ϖ hϖ f s₁, hx₁⟩)
    (hc₁_eq : algebraMap V K_v c₁ = φG ⟨ratC ((ϖ : L) ^ (clusterDepth ϖ hϖ f s₁ - clusterDepth ϖ hϖ f s₂)), hc₁⟩) :
    algebraMap V K_v (c₁ * (v₁ - ψ (rootOffsetInt_val ϖ hϖ f s₁ hr₁)) + ψ (rootOffsetInt_val ϖ hϖ f s₂ hr₂)) =
      φG ⟨xCoord ϖ hϖ f s₂, hx₂⟩ := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  refine ringHom_rescale_K ψ φG hφG_compat ?_ hc₁_eq hv₁
  apply Subtype.ext
  rw [Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul,
    Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    algebraMap_normRing_ratFunc_val, algebraMap_normRing_ratFunc_val]
  dsimp only [rootOffsetInt_val]; rw [zpow_sub₀ hϖ_ne, map_div₀]
  exact field_rescale_rel ((map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne))
    (xCoord_sub_rootOffset ϖ hϖ f s₁ r₀) (xCoord_sub_rootOffset ϖ hϖ f s₂ r₀)

private lemma ringGen_s0_child_eq {V K_v : Type u} [CommRing V] [IsDomain V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    (ψ : normRingOfIntegers L →+* V) (φG : ringGen ϖ f →+* K_v)
    (hφG_compat : ∀ r : normRingOfIntegers L, φG (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (s₀ : ProperCluster L f) {r₀ r : L} (hr₀ : r₀ ∈ s₀.1) (hr : r ∈ s₀.1) {u : V}
    (hu_eq : algebraMap V K_v u = φG ⟨ratC (rootOffset ϖ hϖ f s₀ r₀ - rootOffset ϖ hϖ f s₀ r), ratC_mem_ringGen ϖ hϖ f _⟩) :
    u = ψ (rootOffsetInt_val ϖ hϖ f s₀ hr₀) - ψ (rootOffsetInt_val ϖ hϖ f s₀ hr) := by
  have hadd_g : (⟨ratC (rootOffset ϖ hϖ f s₀ r₀ - rootOffset ϖ hϖ f s₀ r), ratC_mem_ringGen ϖ hϖ f _⟩ : ringGen ϖ f) +
      algebraMap (normRingOfIntegers L) (ringGen ϖ f) (rootOffsetInt_val ϖ hϖ f s₀ hr) =
      algebraMap (normRingOfIntegers L) (ringGen ϖ f) (rootOffsetInt_val ϖ hϖ f s₀ hr₀) := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
      algebraMap_normRing_ratFunc_val, algebraMap_normRing_ratFunc_val, ← map_add]
    dsimp only [rootOffsetInt_val]; rw [sub_add_cancel]
  have hadd_K : algebraMap V K_v (u + ψ (rootOffsetInt_val ϖ hϖ f s₀ hr)) = algebraMap V K_v (ψ (rootOffsetInt_val ϖ hϖ f s₀ hr₀)) := by
    rw [(algebraMap V K_v).map_add, hu_eq, ← hφG_compat (rootOffsetInt_val ϖ hϖ f s₀ hr),
      ← φG.map_add, hadd_g, hφG_compat (rootOffsetInt_val ϖ hϖ f s₀ hr₀)]
  exact eq_sub_of_add_eq (IsFractionRing.injective V K_v hadd_K)

private lemma ringGen_s0_ext_eq {V K_v : Type u} [CommRing V] [IsDomain V] [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    (ψ : normRingOfIntegers L →+* V) (φG : ringGen ϖ f →+* K_v)
    (hφG_compat : ∀ r : normRingOfIntegers L, φG (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (s₀ : ProperCluster L f) {r₀ r : L} (hr₀ : r₀ ∈ s₀.1) (hr : r ∈ (polyRootSetIn L f) \ s₀.1) {u : V}
    (hu_eq : algebraMap V K_v u = φG ⟨ratC ((r₀ - r) / (finsetCenter s₀.1 - r)), ratC_mem_ringGen ϖ hϖ f _⟩) :
    u = 1 + ψ (smExtCoeffInt_val ϖ hϖ f s₀ hr) * ψ (rootOffsetInt_val ϖ hϖ f s₀ hr₀) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have h1 : (ϖ : L) ^ clusterDepth ϖ hϖ f s₀ ≠ 0 := zpow_ne_zero _ hϖ_ne
  have h2 : finsetCenter s₀.1 - r ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s₀.2.1.2.1)
  have hq_g : (⟨ratC ((r₀ - r) / (finsetCenter s₀.1 - r)), ratC_mem_ringGen ϖ hϖ f _⟩ : ringGen ϖ f) =
      1 + algebraMap (normRingOfIntegers L) (ringGen ϖ f) (smExtCoeffInt_val ϖ hϖ f s₀ hr) *
        algebraMap (normRingOfIntegers L) (ringGen ϖ f) (rootOffsetInt_val ϖ hϖ f s₀ hr₀) := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_one, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      Subalgebra.coe_algebraMap, algebraMap_normRing_ratFunc_val, algebraMap_normRing_ratFunc_val]
    dsimp only [smExtCoeffInt_val, rootOffsetInt_val]; rw [← map_mul, ← map_one ratC, ← map_add]; congr 1
    dsimp only [rootOffset]
    rw [div_mul_div_comm, mul_comm (finsetCenter s₀.1 - r), mul_div_mul_left _ _ h1, one_add_div h2, add_comm, sub_add_sub_cancel]
  apply IsFractionRing.injective V K_v
  rw [hu_eq, hq_g, φG.map_add, φG.map_one, φG.map_mul, hφG_compat (smExtCoeffInt_val ϖ hϖ f s₀ hr),
    hφG_compat (rootOffsetInt_val ϖ hϖ f s₀ hr₀), (algebraMap V K_v).map_add, (algebraMap V K_v).map_one, (algebraMap V K_v).map_mul]

private lemma valuative_lift_ringGen_unit {V K_v : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2} {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v))) (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (i : ChartIdx L f) (φ : chartRing ϖ hϖ f hR2 i →+* K_v)
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι i)
    (φG : ringGen ϖ f →+* K_v) (hφG_i : φG.comp (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 i)).toRingHom = φ)
    (hφG_compat : ∀ r : normRingOfIntegers L, φG (algebraMap _ _ r) = algebraMap V K_v (ψ r)) (hψ_unit : IsUnit (ψ ϖ)) :
    hsq.HasLift := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hL_to_V := ringGen_field_to_valRing ϖ hϖ f ψ φG hφG_compat hψ_unit
  let R0 := rootProper f hR2
  by_cases hxR : ∃ v : V, algebraMap V K_v v =
      φG ⟨xCoord ϖ hϖ f R0, chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl R0)) (Algebra.subset_adjoin (Set.mem_insert _ _))⟩
  · obtain ⟨vR, hvR⟩ := hxR
    by_cases hallR : ∀ (r : L) (hr : r ∈ polyRootSetIn L f),
        IsUnit (vR - ψ (rootOffsetInt_val ϖ hϖ f R0 (show r ∈ R0.1 from hr)))
    · exact valuative_lift_on_ringSm ϖ hϖ f hR2 hsq ψ hi₂ i R0 φ hi₁
        (ringGenSupHom ϖ hϖ f hR2 φG i (Sum.inr (Sum.inl R0)))
        (ringGenSupHom_left ϖ hϖ f hR2 hφG_i _) (ringGenSupHom_compat ϖ hϖ f hR2 hφG_compat i _)
        (hvR.trans (ringGenSupHom_apply_right ϖ hϖ f hR2 φG i (Sum.inr (Sum.inl R0)) (Algebra.subset_adjoin (Set.mem_insert _ _))).symm)
        (fun r hr => hallR r (mem_of_mem_properChildRoots_val f hr))
        (fun _ hr => by exfalso; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_sdiff.mp hr).1)
    · push Not at hallR
      obtain ⟨r₀, hr₀, hnu0⟩ := hallR
      obtain ⟨s₀, hs₀_ch, _⟩ := existsUnique_parent_singleton L f hR2 hr₀
      have hr₀_s0 : r₀ ∈ s₀.1 := (Finset.ssubset_iff_subset_ne.mp hs₀_ch.2.2.1).1 (Finset.mem_singleton_self r₀)
      obtain ⟨c1, hc1, _⟩ := hL_to_V ((ϖ : L) ^ (clusterDepth ϖ hϖ f R0 - clusterDepth ϖ hϖ f s₀))
      let a_s0_r0 : normRingOfIntegers L := rootOffsetInt_val ϖ hϖ f s₀ hr₀_s0
      let a_R_r0 : normRingOfIntegers L := rootOffsetInt_val ϖ hϖ f R0 (show r₀ ∈ R0.1 from hr₀)
      let vs0 : V := c1 * (vR - ψ a_R_r0) + ψ a_s0_r0
      have hvs0_eq := (subalgebra_s0_xCoord_eq ϖ hϖ f ψ φG hφG_compat R0 s₀ (show r₀ ∈ R0.1 from hr₀) hr₀_s0
        (hx₂ := chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl s₀)) (Algebra.subset_adjoin (Set.mem_insert _ _)))
        hvR hc1).trans
        (ringGenSupHom_apply_right ϖ hϖ f hR2 φG i (Sum.inr (Sum.inl s₀)) (Algebra.subset_adjoin (Set.mem_insert _ _))).symm
      have hm0 : vR - ψ a_R_r0 ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal _).mpr hnu0
      refine valuative_lift_on_ringSm ϖ hϖ f hR2 hsq ψ hi₂ i s₀ φ hi₁
        (ringGenSupHom ϖ hϖ f hR2 φG i (Sum.inr (Sum.inl s₀)))
        (ringGenSupHom_left ϖ hϖ f hR2 hφG_i _) (ringGenSupHom_compat ϖ hϖ f hR2 hφG_compat i _) hvs0_eq ?_ ?_
      · intro r hr
        have hrs0 : r ∈ s₀.1 := mem_of_mem_properChildRoots_val f hr
        have hr_ne : r ≠ r₀ := fun heq => by
          subst heq
          exact (Finset.mem_sdiff.mp ((mem_singChildRoots_iff f s₀).mpr hs₀_ch)).2 hr
        obtain ⟨u, hu_eq, hu_unit⟩ := hL_to_V (rootOffset ϖ hϖ f s₀ r₀ - rootOffset ϖ hϖ f s₀ r)
        have hne_off : rootOffset ϖ hϖ f s₀ r₀ - rootOffset ϖ hϖ f s₀ r ≠ 0 := by
          dsimp only [rootOffset]; rw [← sub_div, show r₀ - finsetCenter s₀.1 - (r - finsetCenter s₀.1) = r₀ - r by ring]
          exact div_ne_zero (sub_ne_zero.mpr hr_ne.symm) (zpow_ne_zero _ hϖ_ne)
        have hu_eq' := ringGen_s0_child_eq ϖ hϖ f ψ φG hφG_compat s₀ hr₀_s0 hrs0 hu_eq
        rw [show vs0 - ψ (rootOffsetInt_val ϖ hϖ f s₀ hrs0) = u + c1 * (vR - ψ a_R_r0) by rw [hu_eq']; dsimp only [vs0, a_s0_r0]; ring]
        exact isUnit_of_sub_mem_maxIdeal (hu_unit hne_off) (Ideal.mul_mem_left _ c1 hm0)
      · intro r hr
        have hr_ne : r ≠ r₀ := fun heq => (Finset.mem_sdiff.mp hr).2 (heq ▸ hr₀_s0)
        obtain ⟨u, hu_eq, hu_unit⟩ := hL_to_V ((r₀ - r) / (finsetCenter s₀.1 - r))
        have hne_q : (r₀ - r) / (finsetCenter s₀.1 - r) ≠ 0 :=
          div_ne_zero (sub_ne_zero.mpr hr_ne.symm) (sub_ne_zero.mpr fun h =>
            (Finset.mem_sdiff.mp hr).2 (h ▸ finsetCenter_mem s₀.2.1.2.1))
        have hu_eq' := ringGen_s0_ext_eq ϖ hϖ f ψ φG hφG_compat s₀ hr₀_s0 hr hu_eq
        rw [show 1 + ψ (smExtCoeffInt_val ϖ hϖ f s₀ hr) * vs0 = u + (ψ (smExtCoeffInt_val ϖ hϖ f s₀ hr) * c1) * (vR - ψ a_R_r0) by
          rw [hu_eq']; dsimp only [vs0, a_s0_r0]; ring]
        exact isUnit_of_sub_mem_maxIdeal (hu_unit hne_q) (Ideal.mul_mem_left _ _ hm0)
  · obtain ⟨mz, hmz_max, hmz_eq⟩ := inv_mem_maxIdeal_of_not_isInteger hxR
    exact valuative_lift_on_ringInf ϖ hϖ f hR2 hsq ψ hi₂ i φ hi₁
      (ringGenSupHom ϖ hϖ f hR2 φG i (Sum.inl ⟨()⟩))
      (ringGenSupHom_left ϖ hϖ f hR2 hφG_i _) (ringGenSupHom_compat ϖ hϖ f hR2 hφG_compat i _) hmz_max
      (hmz_eq.trans ((ringGen_zInf_eq_inv_xR ϖ hϖ f hR2 φG).symm.trans
        (ringGenSupHom_apply_right ϖ hϖ f hR2 φG i (Sum.inl ⟨()⟩) (Algebra.subset_adjoin (Set.mem_insert _ _))).symm))

private lemma valuative_lift_ringGen_maxIdeal {V K_v : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2} {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v))) (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (i : ChartIdx L f) (φ : chartRing ϖ hϖ f hR2 i →+* K_v)
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι i)
    (φG : ringGen ϖ f →+* K_v) (hφG_i : φG.comp (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 i)).toRingHom = φ)
    (hφG_compat : ∀ r : normRingOfIntegers L, φG (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (hψ_max : ψ ϖ ∈ IsLocalRing.maximalIdeal V) : hsq.HasLift := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  let goodS : Finset (ProperCluster L f) :=
    Finset.univ.filter fun s => ∃ v : V, algebraMap V K_v v =
      φG ⟨xCoord ϖ hϖ f s, chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) (Algebra.subset_adjoin (Set.mem_insert _ _))⟩
  by_cases hne_good : goodS.Nonempty
  · obtain ⟨s, hs_mem, hs_min⟩ := Finset.exists_min_image goodS (fun s => s.1.card) hne_good
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hs_mem).2
    by_cases hall : ∀ (r : L) (hrp : r ∈ properChildRoots f s),
        IsUnit (v - ψ (rootOffsetInt_val ϖ hϖ f s (mem_of_mem_properChildRoots_val f hrp)))
    · exact valuative_lift_on_ringSm ϖ hϖ f hR2 hsq ψ hi₂ i s φ hi₁
        (ringGenSupHom ϖ hϖ f hR2 φG i (Sum.inr (Sum.inl s)))
        (ringGenSupHom_left ϖ hϖ f hR2 hφG_i _) (ringGenSupHom_compat ϖ hϖ f hR2 hφG_compat i _)
        (hv.trans (ringGenSupHom_apply_right ϖ hϖ f hR2 φG i (Sum.inr (Sum.inl s)) (Algebra.subset_adjoin (Set.mem_insert _ _))).symm)
        hall (fun _ hr => isUnit_of_one_add_maxIdeal (Ideal.mul_mem_right v _
          (mem_maxIdeal_map_of_varpi_mem_maxIdeal ϖ hϖ ψ hψ_max
            (norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2))))
    · push Not at hall
      obtain ⟨r₀, hr₀, hnu⟩ := hall
      obtain ⟨t_set, ht_mem, hr₀t⟩ := Finset.mem_biUnion.mp hr₀
      have ht_ch : IsChildCluster (polyRootSetIn L f) s.1 t_set :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht_mem).1).2
      have ht2 : 2 ≤ t_set.card := (Finset.mem_filter.mp ht_mem).2
      have htne : t_set ≠ polyRootSetIn L f := fun heq => by
        have := Finset.card_lt_card ht_ch.2.2.1; have := Finset.card_le_card s.2.1.1; rw [heq] at *; omega
      let t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f } := ⟨⟨t_set, ht_ch.2.1, ht2⟩, htne⟩
      have hpar_eq : parentProper f t = s := Subtype.ext (clusterParent_eq_of_isChildCluster ht_ch)
      have ht_not_good : ¬ ∃ w : V, algebraMap V K_v w =
          φG ⟨xCoord ϖ hϖ f t.1, chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl t.1)) (Algebra.subset_adjoin (Set.mem_insert _ _))⟩ := by
        intro hgood
        exact not_lt_of_ge (hs_min t.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)) (Finset.card_lt_card ht_ch.2.2.1)
      obtain ⟨mv, hmv_max, hmv_eq⟩ := inv_mem_maxIdeal_of_not_isInteger ht_not_good
      let a_rt : normRingOfIntegers L := rootOffsetInt_val ϖ hϖ f s
        ((Finset.ssubset_iff_subset_ne.mp ht_ch.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1))
      let a_r0 : normRingOfIntegers L := rootOffsetInt_val ϖ hϖ f s (mem_of_mem_properChildRoots_val f hr₀)
      have hdiff_lt : ‖(a_r0 - a_rt : normRingOfIntegers L).1‖ < 1 := by
        change ‖rootOffset ϖ hϖ f s r₀ - rootOffset ϖ hϖ f s (finsetCenter t.1.1)‖ < 1
        dsimp only [rootOffset]
        rw [← sub_div, show r₀ - finsetCenter s.1 - (finsetCenter t.1.1 - finsetCenter s.1) =
          r₀ - finsetCenter t.1.1 by ring, norm_div, norm_zpow, norm_varpi_zpow_clusterDepth]
        exact (div_lt_one (clusterDiam_pos f s)).mpr
          (norm_sub_lt_clusterDiam_of_same_child f s ht_ch hr₀t (finsetCenter_mem t.1.2.1.2.1))
      have hmu_max : v - ψ a_rt ∈ IsLocalRing.maximalIdeal V := by
        rw [show v - ψ a_rt = (v - ψ a_r0) + ψ (a_r0 - a_rt) by rw [map_sub]; ring]
        exact add_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
          (mem_maxIdeal_map_of_varpi_mem_maxIdeal ϖ hϖ ψ hψ_max hdiff_lt)
      have hmu_eq : algebraMap V K_v (v - ψ a_rt) =
          ringGenSupHom ϖ hϖ f hR2 φG i (Sum.inr (Sum.inr t)) ⟨uCoord ϖ hϖ f t, mem_sup_right_val (Algebra.subset_adjoin (Set.mem_insert _ _))⟩ := by
        let u_g : ringGen ϖ f := ⟨uCoord ϖ hϖ f t, chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inr t))
          (Algebra.subset_adjoin (Set.mem_insert _ _))⟩
        have hsub_u : (⟨xCoord ϖ hϖ f s, chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl s))
              (Algebra.subset_adjoin (Set.mem_insert _ _))⟩ -
            algebraMap (normRingOfIntegers L) (ringGen ϖ f) a_rt : ringGen ϖ f) = u_g := by
          apply Subtype.ext
          rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, algebraMap_normRing_ratFunc_val]
          dsimp only [a_rt, rootOffsetInt_val, u_g]
          rw [xCoord_sub_rootOffset, ← hpar_eq]; rfl
        rw [ringGenSupHom_apply_right ϖ hϖ f hR2 φG i (Sum.inr (Sum.inr t)) (Algebra.subset_adjoin (Set.mem_insert _ _))]
        rw [map_sub, hv, ← hφG_compat a_rt, ← φG.map_sub, hsub_u]
      have hmv_eq' : algebraMap V K_v mv =
          ringGenSupHom ϖ hϖ f hR2 φG i (Sum.inr (Sum.inr t)) ⟨vCoord ϖ hϖ f t, mem_sup_right_val (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))⟩ := by
        rw [hmv_eq, ringGenSupHom_apply_right ϖ hϖ f hR2 φG i (Sum.inr (Sum.inr t))
          (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))]
        let v_g : ringGen ϖ f := ⟨vCoord ϖ hϖ f t, chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inr t))
          (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))⟩
        let x_g : ringGen ϖ f := ⟨xCoord ϖ hϖ f t.1, chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl t.1))
          (Algebra.subset_adjoin (Set.mem_insert _ _))⟩
        have hmul_g : v_g * x_g = 1 := by
          apply Subtype.ext
          rw [Subalgebra.coe_mul, Subalgebra.coe_one]
          dsimp only [v_g, x_g, vCoord, xCoord]
          have h1 : ratC ((ϖ : L) ^ clusterDepth ϖ hϖ f t.1) ≠ 0 := (map_ne_zero _).mpr (zpow_ne_zero _ hϖ_ne)
          field_simp [ratX_sub_ratC_ne_zero (finsetCenter t.1.1), h1]
        have hmul : φG v_g * φG x_g = 1 := by rw [← φG.map_mul, hmul_g, φG.map_one]
        exact (eq_inv_of_mul_eq_one_left hmul).symm
      exact valuative_lift_on_ringAn ϖ hϖ f hR2 hsq ψ hi₂ i t φ hi₁
        (ringGenSupHom ϖ hϖ f hR2 φG i (Sum.inr (Sum.inr t)))
        (ringGenSupHom_left ϖ hϖ f hR2 hφG_i _) (ringGenSupHom_compat ϖ hϖ f hR2 hφG_compat i _)
        hmu_max hmv_max hmu_eq hmv_eq'
  · let R0 := rootProper f hR2
    have hnotR : ¬ ∃ v : V, algebraMap V K_v v =
        φG ⟨xCoord ϖ hϖ f R0, chartRing_le_ringGen ϖ hϖ f hR2 (Sum.inr (Sum.inl R0)) (Algebra.subset_adjoin (Set.mem_insert _ _))⟩ :=
      fun h => hne_good ⟨R0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    obtain ⟨mz, hmz_max, hmz_eq⟩ := inv_mem_maxIdeal_of_not_isInteger hnotR
    exact valuative_lift_on_ringInf ϖ hϖ f hR2 hsq ψ hi₂ i φ hi₁
      (ringGenSupHom ϖ hϖ f hR2 φG i (Sum.inl ⟨()⟩))
      (ringGenSupHom_left ϖ hϖ f hR2 hφG_i _) (ringGenSupHom_compat ϖ hϖ f hR2 hφG_compat i _) hmz_max
      (hmz_eq.trans ((ringGen_zInf_eq_inv_xR ϖ hϖ f hR2 φG).symm.trans
        (ringGenSupHom_apply_right ϖ hϖ f hR2 φG i (Sum.inl ⟨()⟩) (Algebra.subset_adjoin (Set.mem_insert _ _))).symm))

/-- **Case 2 (main)**: valuative lift from `φG : ringGen →+* K_v` when `ψ ϖ ≠ 0`. -/
private lemma valuative_lift_from_ringGen {V K_v : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2} {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v))) (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ))
    (i : ChartIdx L f) (φ : chartRing ϖ hϖ f hR2 i →+* K_v)
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι i)
    (φG : ringGen ϖ f →+* K_v) (hφG_i : φG.comp (Subalgebra.inclusion (chartRing_le_ringGen ϖ hϖ f hR2 i)).toRingHom = φ)
    (hφG_compat : ∀ r : normRingOfIntegers L, φG (algebraMap _ _ r) = algebraMap V K_v (ψ r)) : hsq.HasLift := by
  by_cases hψ_unit : IsUnit (ψ ϖ)
  · exact valuative_lift_ringGen_unit ϖ hϖ f hR2 hsq ψ hi₂ i φ hi₁ φG hφG_i hφG_compat hψ_unit
  · exact valuative_lift_ringGen_maxIdeal ϖ hϖ f hR2 hsq ψ hi₂ i φ hi₁ φG hφG_i hφG_compat
      ((IsLocalRing.mem_maximalIdeal _).mpr hψ_unit)

/-! ### Properness Assembly -/

private lemma factor_valuative_sq_through_chart {R F : Type u} [CommRing R] [CommRing F] [Algebra R F]
    (D : SubringGlueData R F) (S : ValuativeCommSq D.str) :
    ∃ (ψ : R →+* S.R) (i : D.J) (φ : D.A i →+* S.K),
      S.i₂ = Spec.map (CommRingCat.ofHom ψ) ∧
      S.i₁ = Spec.map (CommRingCat.ofHom φ) ≫ D.ι i ∧
      (∀ r : R, φ (algebraMap R (D.A i) r) = algebraMap S.R S.K (ψ r)) := by
  let ψ : R →+* S.R := (Spec.preimage S.i₂).hom
  have hi₂ : S.i₂ = Spec.map (CommRingCat.ofHom ψ) := (Spec.map_preimage S.i₂).symm
  let x₀ : Spec (.of S.K) := IsLocalRing.closedPoint S.K
  obtain ⟨(i : D.J), y, hy⟩ := D.toSchemeGlueData.ι_jointly_surjective (S.i₁.base x₀)
  have hsub : Set.range S.i₁.base ⊆ Set.range (D.ι i).base := by
    rintro _ ⟨x, rfl⟩
    have hx : x = x₀ := Subsingleton.elim x x₀
    rw [hx, ← hy]; exact ⟨y, rfl⟩
  have _ : IsOpenImmersion (D.ι i) := D.toSchemeGlueData.ι_isOpenImmersion i
  let g : Spec (.of S.K) ⟶ Spec (.of (D.A i)) := IsOpenImmersion.lift (D.ι i) S.i₁ hsub
  have hg : g ≫ D.ι i = S.i₁ := IsOpenImmersion.lift_fac (D.ι i) S.i₁ hsub
  let φ : D.A i →+* S.K := (Spec.preimage g).hom
  have hi₁ : S.i₁ = Spec.map (CommRingCat.ofHom φ) ≫ D.ι i :=
    hg.symm.trans (congrArg (· ≫ D.ι i) (Spec.map_preimage g).symm)
  have hcompat : ∀ r : R, φ (algebraMap R (D.A i) r) = algebraMap S.R S.K (ψ r) := by
    have hcomm : Spec.map (CommRingCat.ofHom (φ.comp (algebraMap R (D.A i)))) =
        Spec.map (CommRingCat.ofHom ((algebraMap S.R S.K).comp ψ)) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        ← hi₂, ← S.commSq.w, hi₁, Category.assoc, D.ι_str i]
    have hring := congrArg CommRingCat.Hom.hom (Spec.map_injective hcomm)
    exact fun r => congrArg (fun h => h r) hring
  exact ⟨ψ, i, φ, hi₂, hi₁, hcompat⟩

private lemma valuative_lift_genLoc_zero {V K_v : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K_v] [Algebra V K_v] [IsFractionRing V K_v]
    {i₁ : Spec (.of K_v) ⟶ clusterModel ϖ hϖ f hR2} {i₂ : Spec (.of V) ⟶ Spec (.of (normRingOfIntegers L))}
    (hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap V K_v))) (clusterModelStr ϖ hϖ f hR2) i₂)
    (ψ : normRingOfIntegers L →+* V) (hi₂ : i₂ = Spec.map (CommRingCat.ofHom ψ)) (hψ0 : ψ ϖ ≠ 0)
    (i : ChartIdx L f) (φ : chartRing ϖ hϖ f hR2 i →+* K_v)
    (hcompat : ∀ r : normRingOfIntegers L, φ (algebraMap _ _ r) = algebraMap V K_v (ψ r))
    (hi₁ : i₁ = Spec.map (CommRingCat.ofHom φ) ≫ (clusterModelGlueData ϖ hϖ f hR2).ι i)
    (hgen : φ (genLocElem ϖ hϖ f hR2 i) = 0) : hsq.HasLift := by
  have hφϖ_ne : φ (algebraMap (normRingOfIntegers L) (chartRing ϖ hϖ f hR2 i) ϖ) ≠ 0 := by
    rw [hcompat ϖ]
    exact fun h0 => hψ0 (IsFractionRing.injective V K_v (h0.trans (map_zero _).symm))
  rcases i with ⟨u⟩ | s | t
  · cases u
    let φInf : ringInf ϖ hϖ f hR2 →+* K_v := φ
    have hz0 : φInf ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 0 := by
      have heq : algebraMap (normRingOfIntegers L) (ringInf ϖ hϖ f hR2) ϖ *
          ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ =
          genLocElem ϖ hϖ f hR2 (Sum.inl ⟨()⟩) :=
        Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMap_normRing_ratFunc_val]; rfl)
      have hmul : φInf (algebraMap (normRingOfIntegers L) (ringInf ϖ hϖ f hR2) ϖ) *
          φInf ⟨zInfCoord ϖ hϖ f hR2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 0 :=
        (φInf.map_mul _ _).symm.trans ((congrArg φInf heq).trans hgen)
      exact (mul_eq_zero.mp hmul).resolve_left hφϖ_ne
    exact valuative_lift_on_ringInf ϖ hϖ f hR2 hsq ψ hi₂ (Sum.inl ⟨()⟩) φ hi₁
      (φ.comp (Subalgebra.equivOfEq _ _ (sup_idem _)).toRingHom) (RingHom.ext fun _ => rfl)
      (fun r => hcompat r) (zero_mem _) (by rw [map_zero]; exact hz0.symm)
  · let φSm : ringSm ϖ hϖ f s →+* K_v := φ
    have hsing0 : φSm (singFactorSm ϖ hϖ f s) = 0 := by
      have heq : algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s) ϖ * singFactorSm ϖ hϖ f s =
          genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inl s)) :=
        Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMap_normRing_ratFunc_val]; rfl)
      have hmul : φSm (algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s) ϖ) *
          φSm (singFactorSm ϖ hϖ f s) = 0 :=
        (φSm.map_mul _ _).symm.trans ((congrArg φSm heq).trans hgen)
      exact (mul_eq_zero.mp hmul).resolve_left hφϖ_ne
    let xs : ringSm ϖ hϖ f s := ⟨xCoord ϖ hϖ f s, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    rw [ringHom_subtype_prod_val φSm (singFactorSm ϖ hϖ f s) (singChildRoots f s)
      (fun r => xCoord ϖ hϖ f s - ratC (rootOffset ϖ hϖ f s r)) rfl
      (fun r => xs - algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s)
        (rootOffsetInt_val ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1))
      (fun _ => rfl), Finset.prod_eq_zero_iff] at hsing0
    obtain ⟨⟨r₀, hr₀_sing⟩, _, hr₀_eq⟩ := hsing0
    have hr₀_s : r₀ ∈ s.1 := (Finset.mem_sdiff.mp hr₀_sing).1
    have hr₀_ch : IsChildCluster (polyRootSetIn L f) s.1 {r₀} := (mem_singChildRoots_iff f s).mp hr₀_sing
    let a₀ : normRingOfIntegers L := rootOffsetInt_val ϖ hϖ f s hr₀_s
    have hxs_eq : algebraMap V K_v (ψ a₀) = φSm xs := by
      have hsub0 : φSm xs - φSm (algebraMap (normRingOfIntegers L) (ringSm ϖ hϖ f s) a₀) = 0 :=
        (φSm.map_sub _ _).symm.trans hr₀_eq
      exact (hcompat a₀).symm.trans (sub_eq_zero.mp hsub0).symm
    refine valuative_lift_on_ringSm ϖ hϖ f hR2 hsq ψ hi₂ (Sum.inr (Sum.inl s)) s φ hi₁
      (φ.comp (Subalgebra.equivOfEq _ _ (sup_idem _)).toRingHom) (RingHom.ext fun _ => rfl)
      (fun r => hcompat r) hxs_eq ?_ ?_
    · intro r hr
      obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hr
      have hw_ch : IsChildCluster (polyRootSetIn L f) s.1 w := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      have hw2 : 2 ≤ w.card := (Finset.mem_filter.mp hw).2
      have hne_ch : ({r₀} : Finset L) ≠ w := fun h => by rw [← h, Finset.card_singleton] at hw2; omega
      have hnorm1 : ‖rootOffset ϖ hϖ f s r₀ - rootOffset ϖ hϖ f s r‖ = 1 := by
        dsimp only [rootOffset]
        rw [← sub_div, show r₀ - finsetCenter s.1 - (r - finsetCenter s.1) = r₀ - r by ring,
          norm_div, norm_zpow, norm_varpi_zpow_clusterDepth,
          norm_sub_eq_clusterDiam_of_diff_child f s hr₀_ch hw_ch hne_ch (Finset.mem_singleton_self r₀) hrw,
          div_self (ne_of_gt (clusterDiam_pos f s))]
      have hunit : IsUnit (a₀ - rootOffsetInt_val ϖ hϖ f s (mem_of_mem_properChildRoots_val f hr)) := by
        by_contra hnot
        exact ne_of_lt (mem_maximalIdeal_normRingOfIntegers_iff.mp ((IsLocalRing.mem_maximalIdeal _).mpr hnot)) hnorm1
      rw [← map_sub]; exact hunit.map ψ
    · intro r hr
      have hnorm1 : ‖1 + ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * rootOffset ϖ hϖ f s r₀‖ = 1 := by
        have hlt : ‖((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * rootOffset ϖ hϖ f s r₀‖ < 1 := by
          rw [norm_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (norm_rootOffset_le_one ϖ hϖ f s hr₀_s))
            (norm_extCoeff_lt_one ϖ hϖ f s (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2)
        have hsub : ‖(1 + ((ϖ : L) ^ clusterDepth ϖ hϖ f s / (finsetCenter s.1 - r)) * rootOffset ϖ hϖ f s r₀) - 1‖ < 1 := by
          simpa using hlt
        exact norm_eq_one_of_norm_sub_lt_one norm_one hsub
      have hunit : IsUnit (1 + smExtCoeffInt_val ϖ hϖ f s hr * a₀) := by
        by_contra hnot
        exact ne_of_lt (mem_maximalIdeal_normRingOfIntegers_iff.mp ((IsLocalRing.mem_maximalIdeal _).mpr hnot)) hnorm1
      rw [← map_mul, ← map_one ψ, ← map_add]; exact hunit.map ψ
  · let φAn : ringAn ϖ hϖ f t →+* K_v := φ
    have heq : algebraMap (normRingOfIntegers L) (ringAn ϖ hϖ f t) ϖ =
        genLocElem ϖ hϖ f hR2 (Sum.inr (Sum.inr t)) :=
      Subtype.ext (by rw [Subalgebra.coe_algebraMap, algebraMap_normRing_ratFunc_val]; rfl)
    exact absurd ((congrArg φAn heq).trans hgen) hφϖ_ne

/-- **Properness of the cluster-tree model `ℳ → Spec 𝒪_L`** via the valuative criterion. -/
theorem clusterModelStr_isProper : IsProper (clusterModelStr ϖ hϖ f hR2) := by
  refine IsProper.of_valuativeCriterion (clusterModelStr ϖ hϖ f hR2)
    (ValuativeCriterion.iff.mpr ⟨?_, IsSeparated.valuativeCriterion _⟩)
  intro S
  obtain ⟨ψ, i, φ, hi₂, hi₁, hcompat⟩ :=
    factor_valuative_sq_through_chart (clusterModelGlueData ϖ hϖ f hR2) S
  by_cases hψ0 : ψ ϖ = 0
  · exact valuative_lift_varpi_zero ϖ hϖ f hR2 S.commSq ψ hi₂ hψ0 i φ hcompat hi₁
  · by_cases hgen : φ (genLocElem ϖ hϖ f hR2 i) ≠ 0
    · obtain ⟨φG, hφG_lift⟩ := exists_away_lift (chartRing_le_ringGen ϖ hϖ f hR2 i)
        (genLocElem ϖ hϖ f hR2 i) (ringGen_isLoc_chartRing ϖ hϖ f hR2 i) φ (isUnit_iff_ne_zero.mpr hgen)
      exact valuative_lift_from_ringGen ϖ hϖ f hR2 S.commSq ψ hi₂ i φ hi₁ φG
        (RingHom.ext fun x => hφG_lift x)
        (ringHom_punct_compat_val (chartRing_le_ringGen ϖ hϖ f hR2 i) ψ φ φG hcompat hφG_lift)
    · push Not at hgen
      exact valuative_lift_genLoc_zero ϖ hϖ f hR2 S.commSq ψ hi₂ hψ0 i φ hcompat hi₁ hgen

end ClusterModelValuative

end SimplyBranched.Conductors.DDMM
