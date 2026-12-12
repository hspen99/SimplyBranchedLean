/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreAnBase

/-!
# Annulus Polynomial Factorizations, Scaling Ratio Matching, and Non-Monic DVR Lemma

Establishes:
1. `anParentUnitPoly`, `anChildUnitPoly`, and the 4 square-unit polynomial factorizations
   `anEvenParent_factorization`, `anOddParent_factorization`, `anEvenChild_factorization`,
   `anOddChild_factorization`.
2. `anScaleBar` with `anScaleBar_sq : (anScaleBar)^2 = anNodeConstBar` and über-even sign
   matching `anScaleBar_eq_parentUnit_of_isUberEven` from `S.β_uber`.
3. `isDVR_and_surj_residue_of_loc_hyper_nonmonic` for `hyperellipticInfPoly (compPoly s)`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreAnFactors

private lemma polyEquivP1InfRing_val_eq_aeval {F : Type u} [Field F] (q : F[X]) :
    ((polyEquivP1InfRing F q : p1InfRing F) : RatFunc F) =
      Polynomial.aeval ((ratX F)⁻¹) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Subalgebra.coe_add, map_add, ha, hb]
  | monomial n c =>
    have hC : ((polyEquivP1InfRing F (Polynomial.C c) : p1InfRing F) : RatFunc F) =
        algebraMap F (RatFunc F) c := by
      change ((polyEquivP1InfRing F (algebraMap F F[X] c) : p1InfRing F) : RatFunc F) = _
      rw [AlgEquiv.commutes]
      rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul,
      Subalgebra.coe_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      polyEquivP1InfRing_X, hC]

private lemma hyperellipticInfPoly_prod_linear {F : Type u} [Field F] {ι : Type*}
    (S : Finset ι) (α : ι → F) :
    hyperellipticInfPoly (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))) =
      (if Even S.card then 1 else Polynomial.X) *
        ∏ i ∈ S, (1 - Polynomial.C (α i) * Polynomial.X) := by
  let g : F[X] := ∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))
  have hdeg : g.natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (α i))]
    simp
  have h2m : 2 * halfDegCeil g = S.card + (if Even S.card then 0 else 1) := by
    dsimp only [halfDegCeil]; rw [hdeg]
    split_ifs with hev
    · obtain ⟨m, hm⟩ := hev; omega
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev; omega
  apply (polyEquivP1InfRing F).injective
  apply Subtype.ext
  rw [polyEquivP1InfRing_val_eq_aeval, polyEquivP1InfRing_val_eq_aeval,
    hyperellipticInfPoly_eval_inv, h2m, pow_add, map_mul, map_prod]
  dsimp only [fRat, g]
  rw [map_one, one_mul, map_prod]
  have hfac : ((ratX F)⁻¹) ^ S.card *
      ∏ i ∈ S, Polynomial.aeval (ratX F) (Polynomial.X - Polynomial.C (α i)) =
      ∏ i ∈ S, Polynomial.aeval ((ratX F)⁻¹) (1 - Polynomial.C (α i) * Polynomial.X) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_sub, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, inv_mul_cancel₀ (ratX_ne_zero F), mul_comm]
  split_ifs with hev
  · rw [pow_zero, mul_one, map_one, one_mul]; exact hfac
  · rw [pow_one, Polynomial.aeval_X, mul_comm (((ratX F)⁻¹) ^ S.card), mul_assoc, hfac]

private lemma zpow_pow_nat {G : Type*} [Field G] (a : G) (n : ℤ) (m : ℕ) :
    (a ^ n) ^ m = a ^ (n * (m : ℤ)) := by
  rw [← zpow_natCast, ← zpow_mul]

private lemma zpow_pow_two {G : Type*} [Field G] (a : G) (n : ℤ) :
    (a ^ n) ^ 2 = a ^ (n * 2) := by
  rw [zpow_pow_nat, Nat.cast_ofNat]

private lemma div_mul_eq_mul_div_mul_div {F : Type*} [Field F] {a P g D : F} (hD : D ≠ 0) :
    (a / g) * P = (a * P) / D * (D / g) := by
  rw [div_mul_div_cancel₀ hD, div_mul_eq_mul_div₀]

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)}
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-! ## Section 1: Annulus Square-Unit Polynomial Factorizations & `anScaleBar` -/

/-- Parent-side unit polynomial `uAnParent t = ∏_{w ∈ (properChildren s).erase t} (X - α_{s, w})^{|w|/2}`. -/
def anParentUnitPoly (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : (residueAlgCl L)[X] :=
  let s := parentProper f t
  ∏ w ∈ (properChildren f s).erase t.1.1,
    (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s w)) ^ (w.card / 2)

/-- Child-side unit polynomial `uAnChild t = ∏_{w ∈ properChildren t} (1 - α_{t, w} X)^{|w|/2}`. -/
def anChildUnitPoly (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : (residueAlgCl L)[X] :=
  ∏ w ∈ properChildren f t.1,
    (1 - Polynomial.C (childCenterBar ϖ hϖ f t.1 w) * Polynomial.X) ^ (w.card / 2)

lemma anParentUnitPoly_eval_center_ne_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (anParentUnitPoly ϖ hϖ f t).eval (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) ≠ 0 := by
  let s := parentProper f t
  have hch_t : IsChildCluster (polyRootSetIn L f) s.1 t.1.1 := isChildCluster_clusterParent t.1.2.1 t.2
  dsimp only [anParentUnitPoly]; rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine pow_ne_zero _ ?_
  have hne : t.1.1 ≠ w := (Finset.mem_erase.mp hw).1.symm
  have hwc := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).1).2
  exact sub_ne_zero.mpr fun heq => hne (childCenterBar_injOn_children ϖ hϖ f s
    (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch_t.2.1.1, hch_t⟩))
    (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hwc.2.1.1, hwc⟩)) heq)

lemma anChildUnitPoly_eval_zero (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (anChildUnitPoly ϖ hϖ f t).eval 0 = 1 := by
  dsimp only [anChildUnitPoly]; rw [Polynomial.eval_prod]
  exact Finset.prod_eq_one fun w _ => by simp

lemma denomAnUxBar_group_factor (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    let s := parentProper f t
    denomAnUxBar ϖ hϖ f t =
      (∏ w ∈ ((clusterChildren (polyRootSetIn L f) s.1).erase t.1.1).filter (fun w => Odd w.card),
        (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s w))) *
      (anParentUnitPoly ϖ hϖ f t) ^ 2 := by
  intro s
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2
  have hbiU : ((clusterChildren (polyRootSetIn L f) s.1).erase t.1.1).biUnion id = s.1 \ t.1.1 := by
    ext r; simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff, clusterChildren,
      Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨w, ⟨hne, _, hw⟩, hrw⟩
      refine ⟨(Finset.ssubset_iff_subset_ne.mp hw.2.2.1).1 hrw, fun hrt => ?_⟩
      have hdisj := clusterChildren_pairwiseDisjoint (polyRootSetIn L f) s.1
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hw.2.1.1, hw⟩))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch_t.2.1.1, hch_t⟩)) hne
      exact Finset.disjoint_left.mp hdisj hrw hrt
    · rintro ⟨hrs, hnt⟩
      obtain ⟨w, hw, hrw⟩ := exists_childCluster_mem s.2.1 s.2.2 hrs
      exact ⟨w, ⟨fun heq => hnt (heq ▸ hrw), hw.2.1.1, hw⟩, hrw⟩
  have hdisj_ch : (((clusterChildren (polyRootSetIn L f) s.1).erase t.1.1 : Finset (Finset L)) : Set (Finset L)).PairwiseDisjoint id :=
    (clusterChildren_pairwiseDisjoint _ _).subset (fun x hx => Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
  have hgroup : denomAnUxBar ϖ hϖ f t =
      ∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1.1,
        (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s w)) ^ w.card := by
    dsimp only [denomAnUxBar]
    have h1 : ∏ r ∈ (s.1 \ t.1.1).attach, (Polynomial.X - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f s r.1,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (Finset.mem_sdiff.mp r.2).1)⟩)) =
        ∏ r ∈ ((clusterChildren (polyRootSetIn L f) s.1).erase t.1.1).biUnion id,
          (if hr : r ∈ s.1 then
            Polynomial.X - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f s r,
              mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s hr)⟩)
          else 1) := by
      rw [hbiU]
      refine Finset.prod_bij (fun r _ => r.1) (fun r _ => r.2) (fun _ _ _ _ h => Subtype.ext h)
        (fun r hr => ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩)
        (fun r _ => by rw [dite_eq_left (Finset.mem_sdiff.mp r.2).1])
    rw [h1, Finset.prod_biUnion hdisj_ch]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hwc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
    have hsub : w ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hwc.2.2.1).1
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [dite_eq_left (hsub hr), childCenterBar_eq_rootOffsetBar ϖ hϖ f s hwc hr]
  rw [hgroup]; dsimp only [anParentUnitPoly]
  have hfilt : (properChildren f s).erase t.1.1 =
      ((clusterChildren (polyRootSetIn L f) s.1).erase t.1.1).filter (fun w => 2 ≤ w.card) := by
    ext w; simp [properChildren, and_comm, and_left_comm]
  rw [hfilt, ← Finset.prod_pow, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hpos := Finset.Nonempty.card_pos (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2.2.1.2.1
  by_cases h2 : 2 ≤ w.card
  · rw [ite_eq_left h2, ← pow_mul]
    by_cases ho : Odd w.card
    · rw [ite_eq_left ho, ← pow_succ']; obtain ⟨m, hm⟩ := ho; congr 1; omega
    · rw [ite_eq_right ho, one_mul]; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho; congr 1; omega
  · have h1 : w.card = 1 := by omega
    rw [ite_eq_right h2, mul_one, h1, ite_eq_left odd_one, pow_one]

lemma anEvenParent_factorization (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (hev : Even t.1.1.card) :
    denomAnUxBar ϖ hϖ f t = compPoly ϖ hϖ f (parentProper f t) * (anParentUnitPoly ϖ hϖ f t) ^ 2 := by
  rw [denomAnUxBar_group_factor ϖ hϖ f t]; congr 1; dsimp only [compPoly]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext w; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hw⟩, ho⟩ => ⟨hw, ho⟩, fun ⟨hw, ho⟩ => ⟨⟨fun h => (Nat.not_even_iff_odd.mpr ho) (h ▸ hev), hw⟩, ho⟩⟩

lemma anOddParent_factorization (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (hodd : Odd t.1.1.card) :
    (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) t.1.1)) * denomAnUxBar ϖ hϖ f t =
      compPoly ϖ hϖ f (parentProper f t) * (anParentUnitPoly ϖ hϖ f t) ^ 2 := by
  rw [denomAnUxBar_group_factor ϖ hϖ f t, ← mul_assoc]; congr 1; dsimp only [compPoly]
  let s := parentProper f t
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2
  have hmem : t.1.1 ∈ (clusterChildren (polyRootSetIn L f) s.1).filter (fun w => Odd w.card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch_t.2.1.1, hch_t⟩, hodd⟩
  have hfe : ((clusterChildren (polyRootSetIn L f) s.1).erase t.1.1).filter (fun w => Odd w.card) =
      ((clusterChildren (polyRootSetIn L f) s.1).filter (fun w => Odd w.card)).erase t.1.1 := by
    ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  dsimp only [s] at hmem hfe
  rw [hfe]
  exact Finset.mul_prod_erase
    ((clusterChildren (polyRootSetIn L f) (parentProper f t).1).filter (fun w => Odd w.card))
    (fun w => Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f (parentProper f t) w)) hmem

lemma anParentUnitPoly_isUnit (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    IsUnit (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t))
      (anParentUnitPoly ϖ hϖ f t)) := by
  have hdvd : (anParentUnitPoly ϖ hϖ f t) ^ 2 ∣ denomAnUxBar ϖ hϖ f t :=
    ⟨_, (denomAnUxBar_group_factor ϖ hϖ f t).trans (mul_comm _ _)⟩
  obtain ⟨q, hq⟩ := hdvd
  have hu : IsUnit (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnUxBar ϖ hϖ f t))
      ((anParentUnitPoly ϖ hϖ f t) ^ 2 * q)) := by
    rw [← hq]; exact IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, map_pow] at hu
  exact (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_left hu)

private lemma hyperellipticInfPoly_compPoly_eq (s : ProperCluster L f) :
    hyperellipticInfPoly (compPoly ϖ hϖ f s) =
      (if Even s.1.card then 1 else Polynomial.X) *
      ∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).filter (fun w => Odd w.card),
        (1 - Polynomial.C (childCenterBar ϖ hϖ f s w) * Polynomial.X) := by
  have hev_iff : Even ((clusterChildren (polyRootSetIn L f) s.1).filter (fun w => Odd w.card)).card ↔
      Even s.1.card := by
    have hdeg : (compPoly ϖ hϖ f s).natDegree =
        ((clusterChildren (polyRootSetIn L f) s.1).filter (fun w => Odd w.card)).card := by
      rw [compPoly_natDegree, oddFixedChildCount_one_eq_card_odd_children]
    have hmod := compPoly_natDegree_mod_two ϖ hϖ f s
    rw [hdeg] at hmod
    rw [Nat.even_iff, Nat.even_iff, hmod]
  dsimp only [compPoly]
  rw [hyperellipticInfPoly_prod_linear]
  congr 1
  by_cases h : Even s.1.card
  · rw [ite_eq_left (hev_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hev_iff.mp h), ite_eq_right h]

lemma denomAnVBar_group_factor (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    denomAnVBar ϖ hϖ f t =
      Polynomial.C (anNodeConstBar ϖ hϖ f t) *
      (∏ w ∈ (clusterChildren (polyRootSetIn L f) t.1.1).filter (fun w => Odd w.card),
        (1 - Polynomial.C (childCenterBar ϖ hϖ f t.1 w) * Polynomial.X)) *
      (anChildUnitPoly ϖ hϖ f t) ^ 2 := by
  dsimp only [denomAnVBar]; rw [mul_assoc]; congr 1
  have hbiU : (clusterChildren (polyRootSetIn L f) t.1.1).biUnion id = t.1.1 := by
    convert clusterChildren_biUnion_eq t.1.2.1 t.1.2.2
  have hgroup : ∏ r ∈ t.1.1.attach, (1 - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f t.1 r.1,
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f t.1 r.2)⟩) * Polynomial.X) =
      ∏ w ∈ clusterChildren (polyRootSetIn L f) t.1.1,
        (1 - Polynomial.C (childCenterBar ϖ hϖ f t.1 w) * Polynomial.X) ^ w.card := by
    have h1 : ∏ r ∈ t.1.1.attach, (1 - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f t.1 r.1,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f t.1 r.2)⟩) * Polynomial.X) =
        ∏ r ∈ (clusterChildren (polyRootSetIn L f) t.1.1).biUnion id,
          (if hr : r ∈ t.1.1 then
            1 - Polynomial.C (resBar L ⟨rootOffset ϖ hϖ f t.1 r,
              mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f t.1 hr)⟩) * Polynomial.X
          else 1) := by
      rw [hbiU]
      refine Finset.prod_bij (fun r _ => r.1) (fun r _ => r.2) (fun _ _ _ _ h => Subtype.ext h)
        (fun r hr => ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩) (fun r _ => by rw [dite_eq_left r.2])
    rw [h1, Finset.prod_biUnion (clusterChildren_pairwiseDisjoint _ _)]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hwc := (Finset.mem_filter.mp hw).2
    have hsub : w ⊆ t.1.1 := (Finset.ssubset_iff_subset_ne.mp hwc.2.2.1).1
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [dite_eq_left (hsub hr), childCenterBar_eq_rootOffsetBar ϖ hϖ f t.1 hwc hr]
  rw [hgroup]; dsimp only [anChildUnitPoly, properChildren]
  rw [← Finset.prod_pow, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hpos := Finset.Nonempty.card_pos (Finset.mem_filter.mp hw).2.2.1.2.1
  by_cases h2 : 2 ≤ w.card
  · rw [ite_eq_left h2, ← pow_mul]
    by_cases ho : Odd w.card
    · rw [ite_eq_left ho, ← pow_succ']; obtain ⟨m, hm⟩ := ho; congr 1; omega
    · rw [ite_eq_right ho, one_mul]; obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp ho; congr 1; omega
  · have h1 : w.card = 1 := by omega
    rw [ite_eq_right h2, mul_one, h1, ite_eq_left odd_one, pow_one]

lemma anEvenChild_factorization (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (hev : Even t.1.1.card) :
    denomAnVBar ϖ hϖ f t =
      Polynomial.C (anNodeConstBar ϖ hϖ f t) * hyperellipticInfPoly (compPoly ϖ hϖ f t.1) *
        (anChildUnitPoly ϖ hϖ f t) ^ 2 := by
  rw [denomAnVBar_group_factor ϖ hϖ f t, hyperellipticInfPoly_compPoly_eq ϖ hϖ f t.1,
    ite_eq_left hev, one_mul]

lemma anOddChild_factorization (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (hodd : Odd t.1.1.card) :
    Polynomial.X * denomAnVBar ϖ hϖ f t =
      Polynomial.C (anNodeConstBar ϖ hϖ f t) * hyperellipticInfPoly (compPoly ϖ hϖ f t.1) *
        (anChildUnitPoly ϖ hϖ f t) ^ 2 := by
  have hnot : ¬ Even t.1.1.card := Nat.not_even_iff_odd.mpr hodd
  rw [denomAnVBar_group_factor ϖ hϖ f t, hyperellipticInfPoly_compPoly_eq ϖ hϖ f t.1,
    ite_eq_right hnot]; ring

lemma anChildUnitPoly_isUnit (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    IsUnit (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t))
      (anChildUnitPoly ϖ hϖ f t)) := by
  have hdvd : (anChildUnitPoly ϖ hϖ f t) ^ 2 ∣ denomAnVBar ϖ hϖ f t :=
    ⟨_, (denomAnVBar_group_factor ϖ hϖ f t).trans (mul_comm _ _)⟩
  obtain ⟨q, hq⟩ := hdvd
  have hu : IsUnit (algebraMap (residueAlgCl L)[X] (Localization.Away (denomAnVBar ϖ hϖ f t))
      ((anChildUnitPoly ϖ hϖ f t) ^ 2 * q)) := by
    rw [← hq]; exact IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, map_pow] at hu
  exact (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_left hu)

variable [FiniteDimensional K L]

/-- Uniform annulus scale `a_t = resBar (S.β t * ϖ^{-((d_t - d_s)/2) * |t|} / γ_t) ∈ k̄ˣ`
satisfying `a_t² = anNodeConstBar t`, AND `a_t = (anParentUnitPoly t).eval α_{s, t}` whenever
`parent t` is über-even. -/
def anScaleRatio {c : K} (hp : 2 < p) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : L :=
  let s := parentProper f t
  let ds := clusterDepth ϖ hϖ f s
  let dt := clusterDepth ϖ hϖ f t.1
  let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
  S.β t.1 * (ϖ : L) ^ (-((dt - ds) / 2) * (t.1.1.card : ℤ)) / γ

lemma anScaleRatio_sq_eq {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (anScaleRatio (p := p) ϖ hϖ f hp S t) ^ 2 =
      ∏ r ∈ (parentProper f t).1 \ t.1.1,
        ((finsetCenter t.1.1 - r) / (ϖ : L) ^ clusterDepth ϖ hϖ f (parentProper f t)) := by
  let s := parentProper f t
  let ds := clusterDepth ϖ hϖ f s
  let dt := clusterDepth ϖ hϖ f t.1
  let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
  have hγ_ne := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.1
  have hγ_sq := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.2.1
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hcL_ne : algebraMap K L c ≠ 0 :=
    fun h0 => hc (FaithfulSMul.algebraMap_injective K L (h0.trans (map_zero _).symm))
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2
  have hts : t.1.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1
  have hsplit : (polyRootSetIn L f) \ t.1.1 = ((polyRootSetIn L f) \ s.1) ∪ (s.1 \ t.1.1) := by
    ext r; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hR, hnt⟩ => by by_cases hrs : r ∈ s.1; exact Or.inr ⟨hrs, hnt⟩; exact Or.inl ⟨hR, hrs⟩,
      fun h => h.elim (fun ⟨hR, hns⟩ => ⟨hR, fun ht' => hns (hts ht')⟩) (fun ⟨hrs, hnt⟩ => ⟨s.2.1.1 hrs, hnt⟩)⟩
  have hdisj : Disjoint ((polyRootSetIn L f) \ s.1) (s.1 \ t.1.1) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have h2h : 2 * ((dt - ds) / 2) = dt - ds := by
    obtain ⟨a, ha⟩ := heven_d t.1; obtain ⟨b, hb⟩ := heven_d s; dsimp [dt, ds]; omega
  dsimp only [anScaleRatio]
  rw [div_pow, mul_pow, S.β_sq t.1, hγ_sq, hsplit, Finset.prod_union hdisj,
    Finset.prod_div_distrib, Finset.prod_const, zpow_pow_two, zpow_pow_nat]
  have hexp : dt * (t.1.1.card : ℤ) + -((dt - ds) / 2) * (t.1.1.card : ℤ) * 2 =
      ds * (s.1.card : ℤ) - ds * ((s.1 \ t.1.1).card : ℤ) := by
    have hcard : (s.1 \ t.1.1).card + t.1.1.card = s.1.card := Finset.card_sdiff_add_card_eq_card hts
    have hcardZ : ((s.1 \ t.1.1).card : ℤ) + (t.1.1.card : ℤ) = (s.1.card : ℤ) := by exact_mod_cast hcard
    have hmul : -((dt - ds) / 2) * (t.1.1.card : ℤ) * 2 = -(dt - ds) * (t.1.1.card : ℤ) := by
      linear_combination -(t.1.1.card : ℤ) * h2h
    linear_combination hmul + ds * hcardZ
  have hne_ext : ∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter t.1.1 - r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr fun h =>
      (Finset.mem_sdiff.mp hr).2 (h ▸ hts (finsetCenter_mem t.1.2.1.2.1))
  have hpow : (ϖ : L) ^ (dt * (t.1.1.card : ℤ)) * (ϖ : L) ^ (-((dt - ds) / 2) * (t.1.1.card : ℤ) * 2) =
      (ϖ : L) ^ (ds * (s.1.card : ℤ)) / (ϖ : L) ^ (ds * ((s.1 \ t.1.1).card : ℤ)) := by
    rw [← zpow_add₀ hϖ_ne, hexp, zpow_sub₀ hϖ_ne]
  have hpw1 : (ϖ : L) ^ (ds * (s.1.card : ℤ)) ≠ 0 := zpow_ne_zero _ hϖ_ne
  have hpw2 : (ϖ : L) ^ (ds * ((s.1 \ t.1.1).card : ℤ)) ≠ 0 := zpow_ne_zero _ hϖ_ne
  calc algebraMap K L c * ((∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter t.1.1 - r)) *
          (∏ r ∈ s.1 \ t.1.1, (finsetCenter t.1.1 - r))) * (ϖ : L) ^ (dt * (t.1.1.card : ℤ)) *
          (ϖ : L) ^ (-((dt - ds) / 2) * (t.1.1.card : ℤ) * 2) /
        (algebraMap K L c * (∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter t.1.1 - r)) *
          (ϖ : L) ^ (ds * (s.1.card : ℤ)))
      = algebraMap K L c * (∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter t.1.1 - r)) *
          (∏ r ∈ s.1 \ t.1.1, (finsetCenter t.1.1 - r)) *
          ((ϖ : L) ^ (dt * (t.1.1.card : ℤ)) * (ϖ : L) ^ (-((dt - ds) / 2) * (t.1.1.card : ℤ) * 2)) /
        (algebraMap K L c * (∏ r ∈ (polyRootSetIn L f) \ s.1, (finsetCenter t.1.1 - r)) *
          (ϖ : L) ^ (ds * (s.1.card : ℤ))) := by ring
    _ = (∏ r ∈ s.1 \ t.1.1, (finsetCenter t.1.1 - r)) / (ϖ : L) ^ (ds * ((s.1 \ t.1.1).card : ℤ)) := by
          rw [hpow]; field_simp [hcL_ne, hne_ext, hpw1, hpw2]

lemma norm_anScaleRatio_eq_one {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    ‖anScaleRatio (p := p) ϖ hϖ f hp S t‖ = 1 := by
  let s := parentProper f t
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2
  have hsq : ‖anScaleRatio (p := p) ϖ hϖ f hp S t‖ ^ 2 = 1 := by
    rw [← norm_pow, anScaleRatio_sq_eq (p := p) ϖ hϖ f hp hc S heven_d t, norm_prod]
    refine Finset.prod_eq_one fun r hr => ?_
    rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth ϖ hϖ f s]
    obtain ⟨w, hw, hrw⟩ := exists_childCluster_mem s.2.1 s.2.2 (Finset.mem_sdiff.mp hr).1
    have hne : t.1.1 ≠ w := fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hrw)
    rw [norm_sub_eq_clusterDiam_of_diff_child f s hch_t hw hne (finsetCenter_mem t.1.2.1.2.1) hrw,
      div_self (ne_of_gt (clusterDiam_pos f s))]
  nlinarith [norm_nonneg (anScaleRatio (p := p) ϖ hϖ f hp S t)]

def anScaleBar {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) : residueAlgCl L :=
  resBar L ⟨anScaleRatio (p := p) ϖ hϖ f hp S t,
    mem_normRingOfIntegers_iff.mpr (norm_anScaleRatio_eq_one (p := p) ϖ hϖ f hp hc S heven_d t).le⟩

lemma anScaleBar_sq {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    (anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t) ^ 2 = anNodeConstBar ϖ hϖ f t := by
  let s := parentProper f t
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2
  dsimp only [anScaleBar, anNodeConstBar]
  rw [← (resBar L).map_pow]
  have hprod : (⟨anScaleRatio (p := p) ϖ hϖ f hp S t,
      mem_normRingOfIntegers_iff.mpr (norm_anScaleRatio_eq_one (p := p) ϖ hϖ f hp hc S heven_d t).le⟩ :
      normRingOfIntegers L) ^ 2 =
      ∏ r ∈ (s.1 \ t.1.1).attach,
        ⟨(finsetCenter t.1.1 - r.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s,
          mem_normRingOfIntegers_iff.mpr (by
            rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth ϖ hϖ f s]
            exact (div_le_one (clusterDiam_pos f s)).mpr (norm_sub_le_clusterDiam f s
              ((Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1))
              (Finset.mem_sdiff.mp r.2).1))⟩ := by
    apply Subtype.ext
    exact (((normRingOfIntegers L).subtype.map_pow _ 2).trans
      (anScaleRatio_sq_eq (p := p) ϖ hϖ f hp hc S heven_d t)).trans
      ((map_prod (normRingOfIntegers L).subtype _ (s.1 \ t.1.1).attach).trans
        (Finset.prod_attach (s.1 \ t.1.1)
          (fun r => (finsetCenter t.1.1 - r) / (ϖ : L) ^ clusterDepth ϖ hϖ f s))).symm
  rw [hprod, map_prod (resBar L)]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [childCenterBar_eq_rootOffsetBar ϖ hϖ f s hch_t (finsetCenter_mem t.1.2.1.2.1)]
  refine (congrArg (resBar L) (Subtype.ext ?_)).trans ((resBar L).map_sub _ _)
  change (finsetCenter t.1.1 - r.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s =
    rootOffset ϖ hϖ f s (finsetCenter t.1.1) - rootOffset ϖ hϖ f s r.1
  dsimp only [rootOffset]; rw [← sub_div]; congr 1; ring

lemma anScaleBar_ne_zero {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f }) :
    anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t ≠ 0 := by
  intro h0
  have h := anScaleBar_sq (p := p) ϖ hϖ f hp hc S heven_d t
  rw [h0, zero_pow (by norm_num)] at h
  exact anNodeConstBar_ne_zero ϖ hϖ f t h.symm

/-- Across an über-even parent `s`, `S.β_uber` ensures `(anParentUnitPoly t).eval α_{s, t} = anScaleBar t`,
so sheets `false` and `true` glue consistently. -/
lemma anScaleBar_eq_parentUnit_of_isUberEven {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (t : { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f })
    (hub : IsUberEven (polyRootSetIn L f) (parentProper f t).1) :
    (anParentUnitPoly ϖ hϖ f t).eval (childCenterBar ϖ hϖ f (parentProper f t) t.1.1) =
      anScaleBar (p := p) ϖ hϖ f hp hc S heven_d t := by
  let s := parentProper f t
  let γ := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose
  have hγ_lt := (exists_annulus_gamma (p := p) ϖ hϖ c f hp S t).choose_spec.2.2
  have hch_t := isChildCluster_clusterParent t.1.2.1 t.2
  have hub_lt : ‖uberChildRatio ϖ hϖ f (S.β s) (S.β t.1) s t.1 - 1‖ < 1 := S.β_uber t.1 t.2 hub
  have hprop_eq : (properChildren f s).erase t.1.1 = (clusterChildren (polyRootSetIn L f) s.1).erase t.1.1 := by
    ext w; simp only [Finset.mem_erase, properChildren, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hw, _⟩; exact ⟨hne, hw⟩
    · rintro ⟨hne, hw⟩
      have hwc := (Finset.mem_filter.mp hw).2
      obtain ⟨m, hm⟩ := hub.2 w hwc
      have hpos := Finset.Nonempty.card_pos hwc.2.1.2.1
      exact ⟨hne, hw, by omega⟩
  have hprod_mem : ∀ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1.1,
      ‖((finsetCenter t.1.1 - finsetCenter w) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (w.card / 2)‖ ≤ 1 := fun w hw => by
    have hwc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
    have hsub : w ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hwc.2.2.1).1
    have hts : t.1.1 ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1
    rw [norm_pow, norm_div, norm_zpow, norm_varpi_zpow_clusterDepth ϖ hϖ f s]
    exact pow_le_one₀ (div_nonneg (norm_nonneg _) (clusterDiam_pos f s).le)
      ((div_le_one (clusterDiam_pos f s)).mpr (norm_sub_le_clusterDiam f s
        (hts (finsetCenter_mem t.1.2.1.2.1)) (hsub (finsetCenter_mem hwc.2.1.2.1))))
  let P_int : normRingOfIntegers L :=
    ⟨∏ w ∈ (clusterChildren (polyRootSetIn L f) s.1).erase t.1.1,
      ((finsetCenter t.1.1 - finsetCenter w) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (w.card / 2),
      mem_normRingOfIntegers_iff.mpr (by rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hprod_mem)⟩
  have hP_res : resBar L P_int = (anParentUnitPoly ϖ hϖ f t).eval (childCenterBar ϖ hϖ f s t.1.1) := by
    dsimp only [anParentUnitPoly]; rw [hprop_eq, Polynomial.eval_prod]
    have hP_prod : P_int = ∏ w ∈ ((clusterChildren (polyRootSetIn L f) s.1).erase t.1.1).attach,
        ⟨((finsetCenter t.1.1 - finsetCenter w.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (w.1.card / 2),
          mem_normRingOfIntegers_iff.mpr (hprod_mem w.1 w.2)⟩ := by
      apply Subtype.ext
      exact ((map_prod (normRingOfIntegers L).subtype _
          ((clusterChildren (polyRootSetIn L f) s.1).erase t.1.1).attach).trans
        (Finset.prod_attach ((clusterChildren (polyRootSetIn L f) s.1).erase t.1.1)
          (fun w => ((finsetCenter t.1.1 - finsetCenter w) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (w.card / 2)))).symm
    rw [hP_prod]
    refine (map_prod (resBar L) _ _).trans
      ((Finset.prod_congr rfl fun w _ => ?_).trans (Finset.prod_attach _ _))
    have hwc := (Finset.mem_filter.mp (Finset.mem_of_mem_erase w.2)).2
    have hbase : ‖(finsetCenter t.1.1 - finsetCenter w.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s‖ ≤ 1 := by
      rw [norm_div, norm_zpow, norm_varpi_zpow_clusterDepth ϖ hϖ f s]
      exact (div_le_one (clusterDiam_pos f s)).mpr (norm_sub_le_clusterDiam f s
        ((Finset.ssubset_iff_subset_ne.mp hch_t.2.2.1).1 (finsetCenter_mem t.1.2.1.2.1))
        ((Finset.ssubset_iff_subset_ne.mp hwc.2.2.1).1 (finsetCenter_mem hwc.2.1.2.1)))
    have hpow_int : (⟨((finsetCenter t.1.1 - finsetCenter w.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s) ^ (w.1.card / 2),
        mem_normRingOfIntegers_iff.mpr (hprod_mem w.1 w.2)⟩ : normRingOfIntegers L) =
      (⟨(finsetCenter t.1.1 - finsetCenter w.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s,
        mem_normRingOfIntegers_iff.mpr hbase⟩ : normRingOfIntegers L) ^ (w.1.card / 2) :=
      Subtype.ext (((normRingOfIntegers L).subtype.map_pow
        ⟨(finsetCenter t.1.1 - finsetCenter w.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s,
          mem_normRingOfIntegers_iff.mpr hbase⟩ (w.1.card / 2)).symm)
    rw [hpow_int, (resBar L).map_pow,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    change resBar L _ = childCenterBar ϖ hϖ f s t.1.1 - childCenterBar ϖ hϖ f s w.1
    rw [childCenterBar_eq_rootOffsetBar ϖ hϖ f s hch_t (finsetCenter_mem t.1.2.1.2.1),
      childCenterBar_eq_rootOffsetBar ϖ hϖ f s hwc (finsetCenter_mem hwc.2.1.2.1)]
    refine (congrArg (resBar L) (Subtype.ext ?_)).trans ((resBar L).map_sub _ _)
    change (finsetCenter t.1.1 - finsetCenter w.1) / (ϖ : L) ^ clusterDepth ϖ hϖ f s =
      rootOffset ϖ hϖ f s (finsetCenter t.1.1) - rootOffset ϖ hϖ f s (finsetCenter w.1)
    dsimp only [rootOffset]; rw [← sub_div]; congr 1; ring
  have hγ_int : ‖S.β s / γ‖ = 1 := by
    have h1 := norm_inv_one_add_lt_one hγ_lt; rw [inv_div] at h1
    exact norm_eq_one_of_norm_sub_lt_one norm_one h1
  let r1 : normRingOfIntegers L := ⟨S.β s / γ, mem_normRingOfIntegers_iff.mpr hγ_int.le⟩
  let r2 : normRingOfIntegers L := ⟨uberChildRatio ϖ hϖ f (S.β s) (S.β t.1) s t.1,
    mem_normRingOfIntegers_iff.mpr (norm_eq_one_of_norm_sub_lt_one norm_one hub_lt).le⟩
  let rA : normRingOfIntegers L := ⟨anScaleRatio (p := p) ϖ hϖ f hp S t,
    mem_normRingOfIntegers_iff.mpr (norm_anScaleRatio_eq_one (p := p) ϖ hϖ f hp hc S heven_d t).le⟩
  have hmul : r1 * P_int = r2 * rA := by
    apply Subtype.ext
    change (S.β s / γ) * (P_int : L) =
      uberChildRatio ϖ hϖ f (S.β s) (S.β t.1) s t.1 * anScaleRatio (p := p) ϖ hϖ f hp S t
    dsimp only [uberChildRatio, anScaleRatio, P_int, γ, s]
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have hden_ne : S.β t.1 *
        (ϖ : L) ^ (-((clusterDepth ϖ hϖ f t.1 - clusterDepth ϖ hϖ f (parentProper f t)) / 2) *
          (t.1.1.card : ℤ)) ≠ 0 :=
      mul_ne_zero (S.β_ne t.1) (zpow_ne_zero _ hϖ_ne)
    exact div_mul_eq_mul_div_mul_div hden_ne
  have hr1 : resBar L r1 = 1 := by
    rw [← (resBar L).map_one, resBar_eq_iff]
    have h1 := norm_inv_one_add_lt_one hγ_lt; rwa [inv_div] at h1
  have hr2 : resBar L r2 = 1 := by
    rw [← (resBar L).map_one, resBar_eq_iff]; exact hub_lt
  have hres := congrArg (resBar L) hmul
  rw [(resBar L).map_mul, (resBar L).map_mul, hr1, hr2, one_mul, one_mul, hP_res] at hres
  exact hres

/-! ## Section 2: Non-Monic Hyperelliptic Local Ring DVR Lemma -/

private lemma hyperNonmonic_monic_sep_deg {k : Type u} [Field k]
    {h : k[X]} (hh_sep : h.Separable) (hh_deg : 1 ≤ h.natDegree) :
    let hMon : k[X] := Polynomial.C h.leadingCoeff⁻¹ * h
    hMon.Monic ∧ hMon.Separable ∧ 1 ≤ hMon.natDegree := by
  intro hMon
  have hh_ne : h ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hh_deg; omega
  have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  · obtain ⟨u, v, huv⟩ := hh_sep
    refine ⟨Polynomial.C h.leadingCoeff * u, Polynomial.C h.leadingCoeff * v, ?_⟩
    have hder : Polynomial.derivative hMon = Polynomial.C h.leadingCoeff⁻¹ * Polynomial.derivative h := by
      dsimp only [hMon]; rw [Polynomial.derivative_C_mul]
    rw [hder]; dsimp only [hMon]
    calc Polynomial.C h.leadingCoeff * u * (Polynomial.C h.leadingCoeff⁻¹ * h) +
          Polynomial.C h.leadingCoeff * v * (Polynomial.C h.leadingCoeff⁻¹ * Polynomial.derivative h)
        = (Polynomial.C h.leadingCoeff * Polynomial.C h.leadingCoeff⁻¹) *
            (u * h + v * Polynomial.derivative h) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul, huv]
  · rwa [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)]

private def hyperNonmonicEquivMonic {k : Type u} [Field k]
    {h : k[X]} (hlc_ne : h.leadingCoeff ≠ 0) {b : k} (hb : b ^ 2 = h.leadingCoeff) (hb_ne : b ≠ 0) :
    HyperellipticAffineRing 1 h ≃ₐ[k[X]]
      HyperellipticAffineRing 1 (Polynomial.C h.leadingCoeff⁻¹ * h) := by
  let hMon : k[X] := Polynomial.C h.leadingCoeff⁻¹ * h
  have h1 : h = Polynomial.C (b ^ 2) * hMon := by
    dsimp only [hMon]; rw [hb, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]
  let R := HyperellipticAffineRing 1 h
  let RMon := HyperellipticAffineRing 1 hMon
  let fR : R →ₐ[k[X]] RMon :=
    hyperellipticLift (1 : k) h (algebraMap k[X] RMon (Polynomial.C b) * hyperellipticY (1 : k) hMon) (by
      rw [mul_pow, hyperellipticY_sq, ← map_pow, ← map_mul, ← Polynomial.C_pow]
      congr 1; rw [h1]; ring)
  let gR : RMon →ₐ[k[X]] R :=
    hyperellipticLift (1 : k) hMon (algebraMap k[X] R (Polynomial.C b⁻¹) * hyperellipticY (1 : k) h) (by
      rw [mul_pow, hyperellipticY_sq, ← map_pow, ← map_mul, ← Polynomial.C_pow]
      congr 1
      rw [h1, map_one, one_mul, one_mul, ← mul_assoc, ← map_mul, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hb_ne), map_one, one_mul])
  have hfY : fR (hyperellipticY 1 h) = algebraMap k[X] RMon (Polynomial.C b) * hyperellipticY 1 hMon :=
    hyperellipticLift_Y _ _ _ _
  have hgY : gR (hyperellipticY 1 hMon) = algebraMap k[X] R (Polynomial.C b⁻¹) * hyperellipticY 1 h :=
    hyperellipticLift_Y _ _ _ _
  refine AlgEquiv.ofAlgHom fR gR ?_ ?_
  · apply AlgHom.toRingHom_injective
    refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext ?_ ?_)
    · intro p
      change fR (gR (algebraMap k[X] RMon p)) = algebraMap k[X] RMon p
      rw [AlgHom.commutes, AlgHom.commutes]
    · change fR (gR (hyperellipticY 1 hMon)) = hyperellipticY 1 hMon
      rw [hgY, map_mul, AlgHom.commutes, hfY,
        ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hb_ne, map_one, map_one, one_mul]
  · apply AlgHom.toRingHom_injective
    refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext ?_ ?_)
    · intro p
      change gR (fR (algebraMap k[X] R p)) = algebraMap k[X] R p
      rw [AlgHom.commutes, AlgHom.commutes]
    · change gR (fR (hyperellipticY 1 h)) = hyperellipticY 1 h
      rw [hfY, map_mul, AlgHom.commutes, hgY,
        ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hb_ne, map_one, map_one, one_mul]

/-- Every maximal localization of `Localization.Away d` of `HyperellipticAffineRing 1 h`
(for separable `h` of degree `≥ 1` over an algebraically closed field `k`, `2 ≠ 0`) is a domain. -/
lemma isDomain_locAtPrime_away_hyper_nonmonic {k : Type u} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) {h : k[X]} (hh_sep : h.Separable) (hh_deg : 1 ≤ h.natDegree)
    (d : k[X]) (hd : d ≠ 0)
    (𝔪 : Ideal (Localization.Away (algebraMap k[X] (HyperellipticAffineRing 1 h) d))) [𝔪.IsMaximal] :
    IsDomain (Localization.AtPrime 𝔪) := by
  have hh_ne : h ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hh_deg; omega
  have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq h.leadingCoeff (by norm_num : 0 < 2)
  have hb_ne : b ≠ 0 := fun h0 => hlc_ne (by rw [← hb, h0]; norm_num)
  obtain ⟨hhMon_mon, hhMon_sep, hhMon_deg⟩ := hyperNonmonic_monic_sep_deg hh_sep hh_deg
  let hMon : k[X] := Polynomial.C h.leadingCoeff⁻¹ * h
  let R := HyperellipticAffineRing 1 h
  let RMon := HyperellipticAffineRing 1 hMon
  let B := Localization.Away (algebraMap k[X] R d)
  let BMon := Localization.Away (algebraMap k[X] RMon d)
  let eR : R ≃ₐ[k[X]] RMon := hyperNonmonicEquivMonic hlc_ne hb hb_ne
  have hmap : Submonoid.map eR.toRingEquiv.toRingHom.toMonoidHom (Submonoid.powers (algebraMap k[X] R d)) =
      Submonoid.powers (algebraMap k[X] RMon d) := by
    rw [Submonoid.map_powers]; congr 1; exact eR.commutes d
  let eB : B ≃+* BMon := IsLocalization.ringEquivOfRingEquiv B BMon eR.toRingEquiv hmap
  let 𝔪Mon : Ideal BMon := Ideal.map eB.toRingHom 𝔪
  have _ : 𝔪Mon.IsMaximal := Ideal.map_isMaximal_of_equiv eB
  have hprime_map : Submonoid.map eB.toRingHom.toMonoidHom 𝔪.primeCompl = 𝔪Mon.primeCompl := by
    ext x; simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩ hmem; exact ha ((Ideal.mem_map_iff_of_surjective _ eB.surjective).mp hmem |>
        fun ⟨b', hb', hba⟩ => eB.injective hba ▸ hb')
    · intro hx; exact ⟨eB.symm x, fun hmem => hx (eB.apply_symm_apply x ▸ Ideal.mem_map_of_mem _ hmem), eB.apply_symm_apply x⟩
  let eLoc : Localization.AtPrime 𝔪 ≃+* Localization.AtPrime 𝔪Mon :=
    IsLocalization.ringEquivOfRingEquiv _ _ eB hprime_map
  have _ : IsDomain (Localization.AtPrime 𝔪Mon) :=
    isDomain_locAtPrime_away_hyper h2 hhMon_mon hhMon_sep hhMon_deg hd 𝔪Mon
  exact Function.Injective.isDomain eLoc.toRingHom eLoc.injective

/-- For any separable `h : k[X]` of degree `≥ 1` over an algebraically closed field `k` with `2 ≠ 0`
(not necessarily monic, e.g. `hyperellipticInfPoly (compPoly s)`), every maximal localization of
`Localization.Away d` of `HyperellipticAffineRing 1 h` is a DVR with surjective residue map `k →+* k(𝔪)`. -/
lemma isDVR_and_surj_residue_of_loc_hyper_nonmonic {k : Type u} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) {h : k[X]} (hh_sep : h.Separable) (hh_deg : 1 ≤ h.natDegree)
    (d : k[X]) (hd : d ≠ 0)
    (𝔪 : Ideal (Localization.Away (algebraMap k[X] (HyperellipticAffineRing 1 h) d))) [𝔪.IsMaximal] :
    let R := HyperellipticAffineRing 1 h
    let B := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.AtPrime 𝔪) :=
      ((algebraMap B (Localization.AtPrime 𝔪)).comp (algebraMap k B)).toAlgebra
    let _ : IsDomain (Localization.AtPrime 𝔪) :=
      isDomain_locAtPrime_away_hyper_nonmonic h2 hh_sep hh_deg d hd 𝔪
    IsDomain (Localization.AtPrime 𝔪) ∧ IsDiscreteValuationRing (Localization.AtPrime 𝔪) ∧
      Function.Surjective ((IsLocalRing.residue (Localization.AtPrime 𝔪)).comp (algebraMap k (Localization.AtPrime 𝔪))) := by
  intro R B _ _ _
  have hh_ne : h ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hh_deg; omega
  have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq h.leadingCoeff (by norm_num : 0 < 2)
  have hb_ne : b ≠ 0 := fun h0 => hlc_ne (by rw [← hb, h0]; norm_num)
  obtain ⟨hhMon_mon, hhMon_sep, hhMon_deg⟩ := hyperNonmonic_monic_sep_deg hh_sep hh_deg
  let hMon : k[X] := Polynomial.C h.leadingCoeff⁻¹ * h
  let RMon := HyperellipticAffineRing 1 hMon
  let eR : R ≃ₐ[k[X]] RMon := hyperNonmonicEquivMonic hlc_ne hb hb_ne
  let BMon := Localization.Away (algebraMap k[X] RMon d)
  let _ : Algebra k BMon := ((algebraMap RMon BMon).comp (algebraMap k RMon)).toAlgebra
  have hmap : Submonoid.map eR.toRingEquiv.toRingHom.toMonoidHom (Submonoid.powers (algebraMap k[X] R d)) =
      Submonoid.powers (algebraMap k[X] RMon d) := by
    rw [Submonoid.map_powers]; congr 1; exact eR.commutes d
  let eB : B ≃+* BMon := IsLocalization.ringEquivOfRingEquiv B BMon eR.toRingEquiv hmap
  have heB_k : ∀ c : k, eB (algebraMap k B c) = algebraMap k BMon c := fun c => by
    change eB (algebraMap R B (algebraMap k[X] R (Polynomial.C c))) = _
    rw [IsLocalization.ringEquivOfRingEquiv_eq hmap]
    change algebraMap RMon BMon (eR (algebraMap k[X] R (Polynomial.C c))) = _
    rw [eR.commutes]; rfl
  let 𝔪Mon : Ideal BMon := Ideal.map eB.toRingHom 𝔪
  have _ : 𝔪Mon.IsMaximal := Ideal.map_isMaximal_of_equiv eB
  have h1 := isDVR_and_surj_residue_of_loc_hyper h2 hhMon_mon hhMon_sep hhMon_deg hd 𝔪Mon
  have hprime_map : Submonoid.map eB.toRingHom.toMonoidHom 𝔪.primeCompl = 𝔪Mon.primeCompl := by
    ext x; simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩ hmem; exact ha ((Ideal.mem_map_iff_of_surjective _ eB.surjective).mp hmem |>
        fun ⟨b', hb', hba⟩ => eB.injective hba ▸ hb')
    · intro hx; exact ⟨eB.symm x, fun hmem => hx (eB.apply_symm_apply x ▸ Ideal.mem_map_of_mem _ hmem), eB.apply_symm_apply x⟩
  let eLoc : Localization.AtPrime 𝔪 ≃+* Localization.AtPrime 𝔪Mon :=
    IsLocalization.ringEquivOfRingEquiv _ _ eB hprime_map
  let _ : Algebra k (Localization.AtPrime 𝔪Mon) :=
    ((algebraMap BMon (Localization.AtPrime 𝔪Mon)).comp (algebraMap k BMon)).toAlgebra
  have heLoc_k : ∀ c : k, eLoc (algebraMap k (Localization.AtPrime 𝔪) c) =
      algebraMap k (Localization.AtPrime 𝔪Mon) c := fun c => by
    change eLoc (algebraMap B (Localization.AtPrime 𝔪) (algebraMap k B c)) = _
    rw [IsLocalization.ringEquivOfRingEquiv_eq hprime_map, heB_k]; rfl
  have _ : IsDomain (Localization.AtPrime 𝔪Mon) := h1.1
  have _ : IsDiscreteValuationRing (Localization.AtPrime 𝔪Mon) := h1.2.1
  have _ : IsPrincipalIdealRing (Localization.AtPrime 𝔪) :=
    IsPrincipalIdealRing.of_surjective eLoc.symm.toRingHom eLoc.symm.surjective
  have hnot_field : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) ≠ ⊥ := fun hbot => by
    have hmap_max : Ideal.map eLoc.toRingHom (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪Mon) :=
      (map_maximalIdeal_of_ringEquiv eLoc).symm
    rw [hbot, Ideal.map_bot] at hmap_max
    exact IsDiscreteValuationRing.not_a_field' hmap_max.symm
  refine ⟨inferInstance, ⟨hnot_field⟩, ?_⟩
  intro q
  let eRes : IsLocalRing.ResidueField (Localization.AtPrime 𝔪) ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime 𝔪Mon) :=
    IsLocalRing.ResidueField.mapEquiv eLoc
  obtain ⟨c, hc⟩ := h1.2.2 (eRes q)
  refine ⟨c, eRes.injective (hc.symm ▸ ?_)⟩
  have _ : IsLocalHom eLoc.toRingHom := IsLocalHom.of_surjective eLoc.toRingHom eLoc.surjective
  exact (IsLocalRing.ResidueField.map_residue eLoc.toRingHom (algebraMap k _ c)).trans
    (congrArg (IsLocalRing.residue _) (heLoc_k c))

end SpecialFibreAnFactors

end SimplyBranched.Conductors.DDMM