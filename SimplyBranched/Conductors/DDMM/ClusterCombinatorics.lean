/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.LocalMonogenicity

/-!
# Cluster Tree Combinatorics, Dual Graph Trace Identity, and Even-Depth Galois Extensions
1. Cluster definitions and ultrametric tree properties (dichotomy, unique parents, parity).
2. Isometry and Galois invariance of cluster data.
3. Explicit cluster dual graph (`ClusterVertex`, `ClusterEdge`, `ClusterGraph`), `G₁`-action,
   connectedness (`clusterGraph_connected`), and trace/rank/genus identities.
4. Tame 2-power even-depth Galois extension (`exists_tame_even_depth_galois_ext`).
-/
@[expose] public noncomputable section
namespace SimplyBranched.Conductors.DDMM
open SimplyBranched SimplyBranched.WildConductor Classical
open scoped Polynomial IntermediateField
universe u
/-! ## Section 1: Cluster Definitions and Ultrametric Tree Properties -/

/-- A subset `s ⊆ R` in `L` is a **cluster** if nonempty and internal distances `<` external distances. -/
def IsCluster {L : Type*} [NormedField L] (R s : Finset L) : Prop :=
  s ⊆ R ∧ s.Nonempty ∧ ∀ r₁ ∈ s, ∀ r₂ ∈ s, ∀ r₃ ∈ R, r₃ ∉ s → ‖r₁ - r₂‖ < ‖r₁ - r₃‖
/-- `t` is a **child cluster** (maximal proper subcluster) of `s`. -/
def IsChildCluster {L : Type*} [NormedField L] (R s t : Finset L) : Prop :=
  IsCluster R s ∧ IsCluster R t ∧ t ⊂ s ∧ ∀ u, IsCluster R u → t ⊆ u → u ⊂ s → u = t
/-- A cluster `s` is **über-even** if `s` and all its child clusters have even cardinality. -/
def IsUberEven {L : Type*} [NormedField L] (R s : Finset L) : Prop :=
  Even s.card ∧ ∀ t, IsChildCluster R s t → Even t.card

section ClusterTypes
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
abbrev ProperCluster (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) : Type _ :=
  { s : Finset L // IsCluster (polyRootSetIn L f) s ∧ 2 ≤ s.card }
abbrev NonUberEvenCluster (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) : Type _ :=
  { s : Finset L // IsCluster (polyRootSetIn L f) s ∧ 2 ≤ s.card ∧ ¬ IsUberEven (polyRootSetIn L f) s }
abbrev UberEvenCluster (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) : Type _ :=
  { s : Finset L // IsCluster (polyRootSetIn L f) s ∧ 2 ≤ s.card ∧ IsUberEven (polyRootSetIn L f) s }
@[instance_reducible] def fintypeOfPowerset {α : Type*} {R : Finset α} {P : Finset α → Prop}
    (hsub : ∀ s, P s → s ⊆ R) : Fintype { s : Finset α // P s } :=
  Fintype.ofInjective (fun s => (⟨s.1, Finset.mem_powerset.mpr (hsub s.1 s.2)⟩ : R.powerset))
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : R.powerset → Finset α) h)
instance instFintypeProperCluster (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) :
    Fintype (ProperCluster L f) := fintypeOfPowerset fun _ h => h.1.1
instance instFintypeNonUberEvenCluster (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) :
    Fintype (NonUberEvenCluster L f) := fintypeOfPowerset fun _ h => h.1.1
instance instFintypeUberEvenCluster (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) :
    Fintype (UberEvenCluster L f) := fintypeOfPowerset fun _ h => h.1.1
/-- Number of `σ`-fixed odd-cardinality child clusters of `s`. -/
def oddFixedChildCount (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (σ : L ≃ₐ[K] L) (s : Finset L) : ℕ :=
  ((polyRootSetIn L f).powerset.filter (fun t =>
    IsChildCluster (polyRootSetIn L f) s t ∧ Odd t.card ∧ t.image σ = t)).card
end ClusterTypes

section TreeAxioms
variable {L : Type*} [NormedField L]
lemma isCluster_self {R : Finset L} (hR : R.Nonempty) : IsCluster R R :=
  ⟨Finset.Subset.refl R, hR, fun _ _ _ _ _ hr₃ hnot => absurd hr₃ hnot⟩
lemma isCluster_singleton {R : Finset L} {r : L} (hr : r ∈ R) : IsCluster R {r} := by
  refine ⟨Finset.singleton_subset_iff.mpr hr, Finset.singleton_nonempty r, ?_⟩
  intro r₁ hr₁ r₂ hr₂ r₃ _ hnot
  rw [Finset.mem_singleton] at hr₁ hr₂ hnot; subst hr₁; subst hr₂
  rw [sub_self, norm_zero]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hnot))
/-- **Cluster nesting/disjointness dichotomy**: any two clusters are nested or disjoint. -/
theorem isCluster_dichotomy {R s₁ s₂ : Finset L} (h₁ : IsCluster R s₁) (h₂ : IsCluster R s₂) :
    s₁ ⊆ s₂ ∨ s₂ ⊆ s₁ ∨ Disjoint s₁ s₂ := by
  by_contra h; push Not at h; obtain ⟨hnot₁₂, hnot₂₁, hndisj⟩ := h
  obtain ⟨r, hr₁, hr₂⟩ := Finset.not_disjoint_iff.mp hndisj
  obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.mp hnot₁₂
  obtain ⟨b, hb₂, hb₁⟩ := Finset.not_subset.mp hnot₂₁
  exact lt_asymm (h₁.2.2 r hr₁ a ha₁ b (h₂.1 hb₂) hb₁) (h₂.2.2 r hr₂ b hb₂ a (h₁.1 ha₁) ha₂)
theorem isChildCluster_card_ge_two {R s t : Finset L} (h : IsChildCluster R s t) : 2 ≤ s.card := by
  have := Finset.Nonempty.card_pos h.2.1.2.1; have := Finset.card_lt_card h.2.2.1; omega

/-- Every non-root cluster `t ≠ R` has a unique parent cluster `s` (`IsChildCluster R s t`). -/
theorem existsUnique_parent_cluster {R t : Finset L} (ht : IsCluster R t) (hne : t ≠ R) :
    ∃! s, IsChildCluster R s t := by
  let 𝒞 := R.powerset.filter (fun u => IsCluster R u ∧ t ⊂ u)
  have hR_mem : R ∈ 𝒞 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset_self R, isCluster_self (ht.2.1.mono ht.1),
      Finset.ssubset_iff_subset_ne.mpr ⟨ht.1, hne⟩⟩
  obtain ⟨s, hs_mem, hs_min⟩ := Finset.exists_min_image 𝒞 Finset.card ⟨R, hR_mem⟩
  have hsp := (Finset.mem_filter.mp hs_mem).2
  have hchild : IsChildCluster R s t :=
    ⟨hsp.1, ht, hsp.2, fun u hu htu hus => by
      by_contra hne_ut
      exact not_lt_of_ge (hs_min u (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hu.1, hu, Finset.ssubset_iff_subset_ne.mpr ⟨htu, Ne.symm hne_ut⟩⟩))
        (Finset.card_lt_card hus)⟩
  refine ⟨s, hchild, fun s' hs' => ?_⟩
  obtain ⟨r, hr⟩ := ht.2.1
  have hts' := (Finset.ssubset_iff_subset_ne.mp hs'.2.2.1).1
  have hts := (Finset.ssubset_iff_subset_ne.mp hchild.2.2.1).1
  rcases isCluster_dichotomy hs'.1 hchild.1 with hsub | hsub | hdisj
  · by_contra hne_s
    exact (Finset.ssubset_iff_subset_ne.mp hs'.2.2.1).2
      (hchild.2.2.2 s' hs'.1 hts' (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_s⟩)).symm
  · by_contra hne_s
    exact (Finset.ssubset_iff_subset_ne.mp hchild.2.2.1).2
      (hs'.2.2.2 s hchild.1 hts (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne_s⟩)).symm
  · exact absurd hdisj (Finset.not_disjoint_iff.mpr ⟨r, hts' hr, hts hr⟩)

/-- The unique parent cluster of a non-root cluster `t ≠ R` (and `∅` otherwise). -/
def clusterParent (R t : Finset L) : Finset L :=
  if h : IsCluster R t ∧ t ≠ R then Classical.choose (existsUnique_parent_cluster h.1 h.2) else ∅
lemma isChildCluster_clusterParent {R t : Finset L} (ht : IsCluster R t) (hne : t ≠ R) :
    IsChildCluster R (clusterParent R t) t := by
  dsimp only [clusterParent]; rw [dite_eq_left ⟨ht, hne⟩]
  exact (Classical.choose_spec (existsUnique_parent_cluster ht hne)).1
lemma clusterParent_eq_of_isChildCluster {R s t : Finset L} (h : IsChildCluster R s t) :
    clusterParent R t = s := by
  have hne : t ≠ R := fun heq => by
    subst heq; have := Finset.card_lt_card h.2.2.1; have := Finset.card_le_card h.1.1; omega
  dsimp only [clusterParent]; rw [dite_eq_left ⟨h.2.1, hne⟩]
  exact ((Classical.choose_spec (existsUnique_parent_cluster h.2.1 hne)).2 s h).symm
lemma clusterParent_card_ge_two {R t : Finset L} (ht : IsCluster R t) (hne : t ≠ R) :
    2 ≤ (clusterParent R t).card := isChildCluster_card_ge_two (isChildCluster_clusterParent ht hne)
def clusterChildren (R s : Finset L) : Finset (Finset L) := R.powerset.filter (IsChildCluster R s)
theorem exists_childCluster_mem {R s : Finset L} (hs : IsCluster R s) (hs2 : 2 ≤ s.card)
    {r : L} (hr : r ∈ s) : ∃ t, IsChildCluster R s t ∧ r ∈ t := by
  let 𝒞 := R.powerset.filter (fun u => IsCluster R u ∧ {r} ⊆ u ∧ u ⊂ s)
  have hsing : {r} ∈ 𝒞 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (hs.1 hr)),
      isCluster_singleton (hs.1 hr), Finset.Subset.refl _,
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr hr, fun h => by rw [← h, Finset.card_singleton] at hs2; omega⟩⟩
  obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_max_image 𝒞 Finset.card ⟨{r}, hsing⟩
  have htp := (Finset.mem_filter.mp ht_mem).2
  exact ⟨t, ⟨hs, htp.1, htp.2.2, fun u hu htu hus => (Finset.eq_of_subset_of_card_le htu
    (ht_max u (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu.1, hu, htp.2.1.trans htu, hus⟩))).symm⟩,
    htp.2.1 (Finset.mem_singleton_self r)⟩
theorem clusterChildren_pairwiseDisjoint (R s : Finset L) :
    ((clusterChildren R s : Finset (Finset L)) : Set (Finset L)).PairwiseDisjoint id := by
  intro t₁ ht₁ t₂ ht₂ hne
  have h₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
  have h₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
  rcases isCluster_dichotomy h₁.2.1 h₂.2.1 with hsub | hsub | hdisj
  · exact absurd (h₁.2.2.2 t₂ h₂.2.1 hsub h₂.2.2.1).symm hne
  · exact absurd (h₂.2.2.2 t₁ h₁.2.1 hsub h₁.2.2.1) hne
  · exact hdisj
theorem clusterChildren_biUnion_eq {R s : Finset L} (hs : IsCluster R s) (hs2 : 2 ≤ s.card) :
    (clusterChildren R s).biUnion id = s := by
  ext r; simp only [Finset.mem_biUnion, id_eq, clusterChildren, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨_, ⟨_, ht⟩, hrt⟩ => (Finset.ssubset_iff_subset_ne.mp ht.2.2.1).1 hrt,
    fun hr => let ⟨t, ht, hrt⟩ := exists_childCluster_mem hs hs2 hr; ⟨t, ⟨ht.2.1.1, ht⟩, hrt⟩⟩
theorem card_eq_sum_clusterChildren_card {R s : Finset L} (hs : IsCluster R s) (hs2 : 2 ≤ s.card) :
    s.card = ∑ t ∈ clusterChildren R s, t.card :=
  calc s.card = ((clusterChildren R s).biUnion id).card := by rw [clusterChildren_biUnion_eq hs hs2]
    _ = ∑ t ∈ clusterChildren R s, t.card := Finset.card_biUnion (clusterChildren_pairwiseDisjoint R s)
/-- **Parity lemma**: `s.card % 2 = (#odd child clusters of s) % 2`. -/
theorem card_mod_two_eq_odd_children_card_mod_two {R s : Finset L}
    (hs : IsCluster R s) (hs2 : 2 ≤ s.card) :
    s.card % 2 = ((clusterChildren R s).filter (fun t => Odd t.card)).card % 2 := by
  rw [card_eq_sum_clusterChildren_card hs hs2, Finset.sum_nat_mod]; congr 1
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ho : Odd t.card
  · rw [ite_eq_left ho, Nat.odd_iff.mp ho]
  · rw [ite_eq_right ho, Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]
theorem odd_children_card_pos_of_not_isUberEven {R s : Finset L}
    (hs : IsCluster R s) (hs2 : 2 ≤ s.card) (hnu : ¬ IsUberEven R s) :
    1 ≤ ((clusterChildren R s).filter (fun t => Odd t.card)).card := by
  by_cases he : Even s.card
  · have ⟨t, ht, hne⟩ : ∃ t, IsChildCluster R s t ∧ ¬ Even t.card := by
      by_contra hall; push Not at hall; exact hnu ⟨he, hall⟩
    exact Finset.Nonempty.card_pos ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.2.1.1, ht⟩, Nat.not_even_iff_odd.mp hne⟩⟩
  · have hmod := card_mod_two_eq_odd_children_card_mod_two hs hs2
    rw [Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)] at hmod; omega
end TreeAxioms

section RootParents
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
theorem existsUnique_parent_proper (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (t : ProperCluster L f) (hne : t.1 ≠ polyRootSetIn L f) :
    ∃! s : ProperCluster L f, IsChildCluster (polyRootSetIn L f) s.1 t.1 := by
  obtain ⟨s, hs, hu⟩ := existsUnique_parent_cluster t.2.1 hne
  exact ⟨⟨s, hs.1, isChildCluster_card_ge_two hs⟩, hs, fun s' hs' => Subtype.ext (hu s'.1 hs')⟩
theorem existsUnique_parent_singleton (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (hR2 : 2 ≤ (polyRootSetIn L f).card) {r : L} (hr : r ∈ polyRootSetIn L f) :
    ∃! s : ProperCluster L f, IsChildCluster (polyRootSetIn L f) s.1 {r} := by
  have hne : ({r} : Finset L) ≠ polyRootSetIn L f := fun h => by
    rw [← h, Finset.card_singleton] at hR2; omega
  obtain ⟨s, hs, hu⟩ := existsUnique_parent_cluster (isCluster_singleton hr) hne
  exact ⟨⟨s, hs.1, isChildCluster_card_ge_two hs⟩, hs, fun s' hs' => Subtype.ext (hu s'.1 hs')⟩
lemma oddFixedChildCount_one_eq_card_odd_children (L : IntermediateField K (NormedAlgCl K))
    (f : K[X]) (s : Finset L) :
    oddFixedChildCount L f 1 s = ((clusterChildren (polyRootSetIn L f) s).filter (fun t => Odd t.card)).card := by
  dsimp only [oddFixedChildCount, clusterChildren]; congr 1; ext t; simp only [Finset.mem_filter]
  have : t.image (1 : L ≃ₐ[K] L) = t := by ext x; simp [AlgEquiv.one_apply]
  tauto
theorem oddFixedChildCount_one_mod_two (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (s : ProperCluster L f) : oddFixedChildCount L f 1 s.1 % 2 = s.1.card % 2 := by
  rw [oddFixedChildCount_one_eq_card_odd_children]
  exact (card_mod_two_eq_odd_children_card_mod_two s.2.1 s.2.2).symm
theorem oddFixedChildCount_one_pos (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (s : NonUberEvenCluster L f) : 1 ≤ oddFixedChildCount L f 1 s.1 := by
  rw [oddFixedChildCount_one_eq_card_odd_children]
  exact odd_children_card_pos_of_not_isUberEven s.2.1 s.2.2.1 s.2.2.2
end RootParents

/-! ## Section 2: Isometry and Galois Invariance of Cluster Data -/

section IsometryInvariance
variable {L : Type*} [NormedField L] [DecidableEq L] {R : Finset L} {φ : L ≃ L}
omit [DecidableEq L] in
private lemma isometry_symm (hiso : ∀ x y : L, ‖φ x - φ y‖ = ‖x - y‖) :
    ∀ x y : L, ‖φ.symm x - φ.symm y‖ = ‖x - y‖ := fun x y => by
  rw [← hiso, φ.apply_symm_apply, φ.apply_symm_apply]
omit [NormedField L] in
private lemma image_symm_image (φ : L ≃ L) (s : Finset L) : (s.image φ).image φ.symm = s := by
  rw [Finset.image_image, show (⇑φ.symm ∘ ⇑φ) = id from funext φ.symm_apply_apply, Finset.image_id]
omit [NormedField L] in
private lemma image_image_symm (φ : L ≃ L) (s : Finset L) : (s.image φ.symm).image φ = s := by
  rw [Finset.image_image, show (⇑φ ∘ ⇑φ.symm) = id from funext φ.apply_symm_apply, Finset.image_id]
private lemma isCluster_image_of_isometry (hiso : ∀ x y : L, ‖φ x - φ y‖ = ‖x - y‖)
    (hR : R.image φ = R) {s : Finset L} (hs : IsCluster R s) : IsCluster R (s.image φ) := by
  refine ⟨by rw [← hR]; exact Finset.image_subset_image hs.1, hs.2.1.image φ, ?_⟩
  intro r₁ hr₁ r₂ hr₂ r₃ hr₃ hnot
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hr₁; obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hr₂
  obtain ⟨a₃, ha₃, rfl⟩ := Finset.mem_image.mp (hR ▸ hr₃); rw [hiso, hiso]
  exact hs.2.2 a₁ ha₁ a₂ ha₂ a₃ ha₃ (fun hmem => hnot (Finset.mem_image_of_mem φ hmem))
theorem isCluster_image_iff (hiso : ∀ x y : L, ‖φ x - φ y‖ = ‖x - y‖) (hR : R.image φ = R)
    {s : Finset L} : IsCluster R (s.image φ) ↔ IsCluster R s :=
  ⟨fun h => image_symm_image φ s ▸
      isCluster_image_of_isometry (isometry_symm hiso) (by rw [← hR, image_symm_image]; exact hR.symm) h,
    isCluster_image_of_isometry hiso hR⟩
private lemma isChildCluster_image_of_isometry (hiso : ∀ x y : L, ‖φ x - φ y‖ = ‖x - y‖)
    (hR : R.image φ = R) {s t : Finset L} (h : IsChildCluster R s t) :
    IsChildCluster R (s.image φ) (t.image φ) := by
  refine ⟨isCluster_image_of_isometry hiso hR h.1, isCluster_image_of_isometry hiso hR h.2.1, ?_, ?_⟩
  · refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.image_subset_image (Finset.ssubset_iff_subset_ne.mp h.2.2.1).1, fun heq => ?_⟩
    have := Finset.card_lt_card h.2.2.1; have hc := congrArg Finset.card heq
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_image_of_injective _ φ.injective] at hc; omega
  · intro u hu htu hus
    let u' := u.image φ.symm
    have hu'_cl := isCluster_image_of_isometry (isometry_symm hiso) (by rw [← hR, image_symm_image]; exact hR.symm) hu
    have htu' : t ⊆ u' := fun x hx => by
      have := Finset.mem_image_of_mem φ.symm (htu (Finset.mem_image_of_mem φ hx)); rwa [φ.symm_apply_apply] at this
    have hu's : u' ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ((Finset.ssubset_iff_subset_ne.mp hus).1 hy); rwa [φ.symm_apply_apply],
      fun heq => by
        have := Finset.card_lt_card hus; have hc := congrArg Finset.card heq
        rw [Finset.card_image_of_injective _ φ.symm.injective] at hc
        rw [Finset.card_image_of_injective _ φ.injective] at this; omega⟩
    have heq := congrArg (fun v => v.image φ) (h.2.2.2 u' hu'_cl htu' hu's)
    rwa [image_image_symm φ u] at heq
theorem isChildCluster_image_iff (hiso : ∀ x y : L, ‖φ x - φ y‖ = ‖x - y‖) (hR : R.image φ = R)
    {s t : Finset L} : IsChildCluster R (s.image φ) (t.image φ) ↔ IsChildCluster R s t :=
  ⟨fun h => by
      have h' := isChildCluster_image_of_isometry (isometry_symm hiso) (by rw [← hR, image_symm_image]; exact hR.symm) h
      rwa [image_symm_image, image_symm_image] at h',
    isChildCluster_image_of_isometry hiso hR⟩
theorem isUberEven_image_iff (hiso : ∀ x y : L, ‖φ x - φ y‖ = ‖x - y‖) (hR : R.image φ = R)
    {s : Finset L} : IsUberEven R (s.image φ) ↔ IsUberEven R s := by
  constructor
  · rintro ⟨he, hch⟩; rw [Finset.card_image_of_injective _ φ.injective] at he
    refine ⟨he, fun t ht => ?_⟩
    have := hch (t.image φ) ((isChildCluster_image_iff hiso hR).mpr ht)
    rwa [Finset.card_image_of_injective _ φ.injective] at this
  · rintro ⟨he, hch⟩
    refine ⟨by rw [Finset.card_image_of_injective _ φ.injective]; exact he, fun t ht => ?_⟩
    rw [← image_image_symm φ t] at ht
    have := hch (t.image φ.symm) ((isChildCluster_image_iff hiso hR).mp ht)
    rwa [Finset.card_image_of_injective _ φ.symm.injective] at this
theorem clusterParent_image (hiso : ∀ x y : L, ‖φ x - φ y‖ = ‖x - y‖) (hR : R.image φ = R)
    {t : Finset L} (ht : IsCluster R t) (hne : t ≠ R) :
    clusterParent R (t.image φ) = (clusterParent R t).image φ :=
  clusterParent_eq_of_isChildCluster ((isChildCluster_image_iff hiso hR).mpr (isChildCluster_clusterParent ht hne))
end IsometryInvariance

section GaloisInvariance
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
theorem galois_norm_eq (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (σ : L ≃ₐ[K] L) (x : L) : ‖σ x‖ = ‖x‖ := by
  have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  rw [NormedAlgebra.norm_eq_spectralNorm K (σ x), NormedAlgebra.norm_eq_spectralNorm K x]
  exact (spectralNorm_eq_of_equiv σ x).symm
theorem galois_isometry (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (σ : L ≃ₐ[K] L) (x y : L) : ‖σ x - σ y‖ = ‖x - y‖ := by
  rw [← map_sub σ x y]; exact galois_norm_eq L σ (x - y)
theorem polyRootSetIn_image_galois (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (σ : L ≃ₐ[K] L) : (polyRootSetIn L f).image σ = polyRootSetIn L f :=
  Finset.eq_of_subset_of_card_le
    (fun _ hx => let ⟨r, hr, h⟩ := Finset.mem_image.mp hx; h ▸ (σ • (⟨r, hr⟩ : polyRootSetIn L f)).2)
    (Finset.card_image_of_injective _ σ.injective).ge
theorem polyRootSetIn_map_galois (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (σ : L ≃ₐ[K] L) : (polyRootSetIn L f).map σ.toEquiv.toEmbedding = polyRootSetIn L f := by
  rw [Finset.map_eq_image]; exact polyRootSetIn_image_galois L f σ
theorem polyRootSetIn_card (L : IntermediateField K (NormedAlgCl K)) {f : K[X]}
    (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits) :
    (polyRootSetIn L f).card = f.natDegree := by
  have hnodup : (f.aroots L).Nodup := by rw [Polynomial.aroots_def]; exact Polynomial.nodup_roots hf_sep.map
  rw [polyRootSetIn, Multiset.toFinset_card_of_nodup hnodup, Polynomial.aroots_def,
    Polynomial.splits_iff_card_roots.mp hf_splits,
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective K L)]
theorem isCluster_image_galois_iff (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (f : K[X]) (σ : L ≃ₐ[K] L) {s : Finset L} :
    IsCluster (polyRootSetIn L f) (s.image σ) ↔ IsCluster (polyRootSetIn L f) s :=
  isCluster_image_iff (φ := σ.toEquiv) (galois_isometry L σ) (polyRootSetIn_image_galois L f σ)
theorem isChildCluster_image_galois_iff (L : IntermediateField K (NormedAlgCl K))
    [FiniteDimensional K L] (f : K[X]) (σ : L ≃ₐ[K] L) {s t : Finset L} :
    IsChildCluster (polyRootSetIn L f) (s.image σ) (t.image σ) ↔ IsChildCluster (polyRootSetIn L f) s t :=
  isChildCluster_image_iff (φ := σ.toEquiv) (galois_isometry L σ) (polyRootSetIn_image_galois L f σ)
theorem isUberEven_image_galois_iff (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (f : K[X]) (σ : L ≃ₐ[K] L) {s : Finset L} :
    IsUberEven (polyRootSetIn L f) (s.image σ) ↔ IsUberEven (polyRootSetIn L f) s :=
  isUberEven_image_iff (φ := σ.toEquiv) (galois_isometry L σ) (polyRootSetIn_image_galois L f σ)
theorem clusterParent_image_galois (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (f : K[X]) (σ : L ≃ₐ[K] L) {t : Finset L} (ht : IsCluster (polyRootSetIn L f) t)
    (hne : t ≠ polyRootSetIn L f) :
    clusterParent (polyRootSetIn L f) (t.image σ) = (clusterParent (polyRootSetIn L f) t).image σ :=
  clusterParent_image (φ := σ.toEquiv) (galois_isometry L σ) (polyRootSetIn_image_galois L f σ) ht hne
end GaloisInvariance

/-! ## Section 3: Cluster Dual Graph, `G₁`-Action, Connectedness, and Trace Identity -/

section ClusterDualGraph
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
abbrev ClusterVertex (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) : Type _ :=
  NonUberEvenCluster L f ⊕ (UberEvenCluster L f × Bool)
abbrev ClusterEdge (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) : Type _ :=
  { t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Odd t.1.card } ⊕
    ({ t : ProperCluster L f // t.1 ≠ polyRootSetIn L f ∧ Even t.1.card } × Bool)
def properClusterAction {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    {f : K[X]} (σ : L ≃ₐ[K] L) (s : ProperCluster L f) : ProperCluster L f :=
  ⟨s.1.image σ, (isCluster_image_galois_iff L f σ).mpr s.2.1,
    by rw [Finset.card_image_of_injective _ σ.injective]; exact s.2.2⟩
lemma properCluster_ne_root_image {L : IntermediateField K (NormedAlgCl K)} {f : K[X]}
    (σ : L ≃ₐ[K] L) {t : Finset L} (hne : t ≠ polyRootSetIn L f) :
    t.image σ ≠ polyRootSetIn L f := fun heq => hne <| by
  have h1 := congrArg (fun u => u.image σ.symm) heq
  rw [polyRootSetIn_image_galois L f σ.symm, Finset.image_image,
    show (⇑σ.symm ∘ ⇑σ) = id from funext σ.symm_apply_apply, Finset.image_id] at h1
  exact h1
def clusterVertexOfProper (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (s : ProperCluster L f) (b : Bool) : ClusterVertex L f :=
  if h : IsUberEven (polyRootSetIn L f) s.1 then Sum.inr (⟨s.1, s.2.1, s.2.2, h⟩, b)
  else Sum.inl ⟨s.1, s.2.1, s.2.2, h⟩
def clusterEdgeSrc (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) :
    ClusterEdge L f → ClusterVertex L f
  | Sum.inl t => clusterVertexOfProper L f t.1 false
  | Sum.inr (t, b) => clusterVertexOfProper L f t.1 b
def clusterEdgeDst (L : IntermediateField K (NormedAlgCl K)) (f : K[X]) :
    ClusterEdge L f → ClusterVertex L f
  | Sum.inl t => clusterVertexOfProper L f ⟨clusterParent (polyRootSetIn L f) t.1.1,
      (isChildCluster_clusterParent t.1.2.1 t.2.1).1, clusterParent_card_ge_two t.1.2.1 t.2.1⟩ false
  | Sum.inr (t, b) => clusterVertexOfProper L f ⟨clusterParent (polyRootSetIn L f) t.1.1,
      (isChildCluster_clusterParent t.1.2.1 t.2.1).1, clusterParent_card_ge_two t.1.2.1 t.2.1⟩ b
/-- Symmetric adjacency relation of the cluster dual multigraph `ClusterGraph L f`. -/
def ClusterGraph (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (u v : ClusterVertex L f) : Prop :=
  ∃ e : ClusterEdge L f,
    (clusterEdgeSrc L f e = u ∧ clusterEdgeDst L f e = v) ∨
    (clusterEdgeSrc L f e = v ∧ clusterEdgeDst L f e = u)
lemma clusterGraph_symm {L : IntermediateField K (NormedAlgCl K)} {f : K[X]}
    {u v : ClusterVertex L f} (h : ClusterGraph L f u v) : ClusterGraph L f v u :=
  let ⟨e, h1⟩ := h; ⟨e, h1.symm⟩
private lemma clusterGraph_reflTransGen_symm {L : IntermediateField K (NormedAlgCl K)} {f : K[X]}
    {u v : ClusterVertex L f} (h : Relation.ReflTransGen (ClusterGraph L f) u v) :
    Relation.ReflTransGen (ClusterGraph L f) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (clusterGraph_symm hbc) ih
private lemma clusterGraph_step_parent (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (t : ProperCluster L f) (htne : t.1 ≠ polyRootSetIn L f) (b : Bool) :
    ClusterGraph L f (clusterVertexOfProper L f t b)
      (clusterVertexOfProper L f ⟨clusterParent (polyRootSetIn L f) t.1,
        (isChildCluster_clusterParent t.2.1 htne).1, clusterParent_card_ge_two t.2.1 htne⟩ b) := by
  rcases Nat.even_or_odd t.1.card with heven | hodd
  · exact ⟨Sum.inr (⟨t, htne, heven⟩, b), Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨Sum.inl ⟨t, htne, hodd⟩, Or.inl ⟨?_, ?_⟩⟩
    · have hnot : ¬ IsUberEven (polyRootSetIn L f) t.1 := fun h => (Nat.not_even_iff_odd.mpr hodd) h.1
      dsimp only [clusterEdgeSrc, clusterVertexOfProper]; simp only [dite_eq_right hnot]
    · have hnot : ¬ IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1) :=
        fun h => (Nat.not_even_iff_odd.mpr hodd) (h.2 t.1 (isChildCluster_clusterParent t.2.1 htne))
      dsimp only [clusterEdgeDst, clusterVertexOfProper]; simp only [dite_eq_right hnot]
private lemma clusterGraph_bool_connected (L : IntermediateField K (NormedAlgCl K)) (f : K[X])
    (s : ProperCluster L f) :
    Relation.ReflTransGen (ClusterGraph L f)
      (clusterVertexOfProper L f s false) (clusterVertexOfProper L f s true) := by
  suffices ∀ n (s : ProperCluster L f), s.1.card = n → Relation.ReflTransGen (ClusterGraph L f)
      (clusterVertexOfProper L f s false) (clusterVertexOfProper L f s true) from this s.1.card s rfl
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hsn; by_cases hub : IsUberEven (polyRootSetIn L f) s.1
    · obtain ⟨r, hr⟩ := s.2.1.2.1
      obtain ⟨t, ht_ch, hrt⟩ := exists_childCluster_mem s.2.1 s.2.2 hr
      have ht2 : 2 ≤ t.card := by obtain ⟨m, hm⟩ := hub.2 t ht_ch; have := Finset.Nonempty.card_pos ⟨r, hrt⟩; omega
      have ht_lt : t.card < s.1.card := Finset.card_lt_card ht_ch.2.2.1
      have ht_ne : t ≠ polyRootSetIn L f := fun heq => by rw [heq] at ht_lt; have := Finset.card_le_card s.2.1.1; omega
      let tp : ProperCluster L f := ⟨t, ht_ch.2.1, ht2⟩
      have hpar : (⟨clusterParent (polyRootSetIn L f) tp.1, (isChildCluster_clusterParent tp.2.1 ht_ne).1,
          clusterParent_card_ge_two tp.2.1 ht_ne⟩ : ProperCluster L f) = s :=
        Subtype.ext (clusterParent_eq_of_isChildCluster ht_ch)
      have hf := clusterGraph_step_parent L f tp ht_ne false
      have ht := clusterGraph_step_parent L f tp ht_ne true; rw [hpar] at hf ht
      exact (Relation.ReflTransGen.head (clusterGraph_symm hf) (ih tp.1.card (hsn ▸ ht_lt) tp rfl)).tail ht
    · dsimp only [clusterVertexOfProper]; simp only [dite_eq_right hub]; exact .refl
/-- **Connectedness of `ClusterGraph L f`** for separable `f` splitting over `L` (`2 ≤ f.natDegree`). -/
theorem clusterGraph_connected (L : IntermediateField K (NormedAlgCl K)) {f : K[X]}
    (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (hdeg : 2 ≤ f.natDegree) (u v : ClusterVertex L f) :
    Relation.ReflTransGen (ClusterGraph L f) u v := by
  let R := polyRootSetIn L f
  have hR2 : 2 ≤ R.card := (polyRootSetIn_card L hf_sep hf_splits).symm ▸ hdeg
  let Rprop : ProperCluster L f := ⟨R, isCluster_self (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) hR2)), hR2⟩
  have hreach : ∀ (s : ProperCluster L f) (b : Bool), Relation.ReflTransGen (ClusterGraph L f)
      (clusterVertexOfProper L f s b) (clusterVertexOfProper L f Rprop b) := fun s b => by
    suffices ∀ m (s : ProperCluster L f), R.card - s.1.card = m → Relation.ReflTransGen (ClusterGraph L f)
        (clusterVertexOfProper L f s b) (clusterVertexOfProper L f Rprop b) from this (R.card - s.1.card) s rfl
    intro m; induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hm; by_cases hsR : s.1 = R
      · rw [show s = Rprop from Subtype.ext hsR]
      · let p : ProperCluster L f := ⟨clusterParent R s.1, (isChildCluster_clusterParent s.2.1 hsR).1,
          clusterParent_card_ge_two s.2.1 hsR⟩
        have h1 : s.1.card < p.1.card := Finset.card_lt_card (isChildCluster_clusterParent s.2.1 hsR).2.2.1
        have h2 : p.1.card ≤ R.card := Finset.card_le_card p.2.1.1
        exact Relation.ReflTransGen.head (clusterGraph_step_parent L f s hsR b) (ih (R.card - p.1.card) (by omega) p rfl)
  have hof : ∀ w : ClusterVertex L f, ∃ (s : ProperCluster L f) (b : Bool), w = clusterVertexOfProper L f s b := by
    rintro (s | ⟨s, b⟩)
    · exact ⟨⟨s.1, s.2.1, s.2.2.1⟩, false, by dsimp [clusterVertexOfProper]; rw [dite_eq_right s.2.2.2]⟩
    · exact ⟨⟨s.1, s.2.1, s.2.2.1⟩, b, by dsimp [clusterVertexOfProper]; rw [dite_eq_left s.2.2.2]⟩
  obtain ⟨s₁, b₁, rfl⟩ := hof u; obtain ⟨s₂, b₂, rfl⟩ := hof v
  have hroot : Relation.ReflTransGen (ClusterGraph L f)
      (clusterVertexOfProper L f Rprop b₁) (clusterVertexOfProper L f Rprop b₂) := by
    cases b₁ <;> cases b₂
    · exact .refl
    · exact clusterGraph_bool_connected L f Rprop
    · exact clusterGraph_reflTransGen_symm (clusterGraph_bool_connected L f Rprop)
    · exact .refl
  exact ((hreach s₁ b₁).trans hroot).trans (clusterGraph_reflTransGen_symm (hreach s₂ b₂))
end ClusterDualGraph

lemma finset_image_one {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] [DecidableEq L]
    (s : Finset L) : s.image (1 : L ≃ₐ[K] L) = s := by
  ext x; simp [AlgEquiv.one_apply]
lemma finset_image_mul {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] [DecidableEq L]
    (σ τ : L ≃ₐ[K] L) (s : Finset L) : s.image (σ * τ) = (s.image τ).image σ := by
  rw [Finset.image_image]; exact Finset.image_congr fun _ _ => AlgEquiv.mul_apply σ τ _

section WildGraphAction
variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L] {f : K[X]}
/-- Action of `σ ∈ G₁(L/K)` on `ClusterVertex L f`, fixing the `Bool` component. -/
def clusterVertexAction (σ : wildInertiaSubgroup p K L) : ClusterVertex L f → ClusterVertex L f
  | Sum.inl s => Sum.inl ⟨s.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s.2.1,
      by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2.2.1,
      fun h => s.2.2.2 ((isUberEven_image_galois_iff L f σ.1).mp h)⟩
  | Sum.inr (s, b) => Sum.inr (⟨s.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s.2.1,
      by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2.2.1,
      (isUberEven_image_galois_iff L f σ.1).mpr s.2.2.2⟩, b)
/-- Action of `σ ∈ G₁(L/K)` on `ClusterEdge L f`, fixing the `Bool` component. -/
def clusterEdgeAction (σ : wildInertiaSubgroup p K L) : ClusterEdge L f → ClusterEdge L f
  | Sum.inl t => Sum.inl ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1,
      by change Odd (t.1.1.image σ.1).card; rw [Finset.card_image_of_injective _ σ.1.injective]; exact t.2.2⟩
  | Sum.inr (t, b) => Sum.inr (⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1,
      by change Even (t.1.1.image σ.1).card; rw [Finset.card_image_of_injective _ σ.1.injective]; exact t.2.2⟩, b)
instance instMulActionClusterVertex : MulAction (wildInertiaSubgroup p K L) (ClusterVertex L f) where
  smul := clusterVertexAction
  one_smul := fun | Sum.inl s => congrArg Sum.inl (Subtype.ext (finset_image_one (K := K) s.1))
                  | Sum.inr (s, _) => congrArg Sum.inr (Prod.ext (Subtype.ext (finset_image_one (K := K) s.1)) rfl)
  mul_smul := fun σ τ => fun
    | Sum.inl s => congrArg Sum.inl (Subtype.ext (finset_image_mul σ.1 τ.1 s.1))
    | Sum.inr (s, _) => congrArg Sum.inr (Prod.ext (Subtype.ext (finset_image_mul σ.1 τ.1 s.1)) rfl)
instance instMulActionClusterEdge : MulAction (wildInertiaSubgroup p K L) (ClusterEdge L f) where
  smul := clusterEdgeAction
  one_smul := fun | Sum.inl t => congrArg Sum.inl (Subtype.ext (Subtype.ext (finset_image_one (K := K) t.1.1)))
                  | Sum.inr (t, _) => congrArg Sum.inr (Prod.ext (Subtype.ext (Subtype.ext (finset_image_one (K := K) t.1.1))) rfl)
  mul_smul := fun σ τ => fun
    | Sum.inl t => congrArg Sum.inl (Subtype.ext (Subtype.ext (finset_image_mul σ.1 τ.1 t.1.1)))
    | Sum.inr (t, _) => congrArg Sum.inr (Prod.ext (Subtype.ext (Subtype.ext (finset_image_mul σ.1 τ.1 t.1.1))) rfl)
private lemma clusterVertexOfProper_action (σ : wildInertiaSubgroup p K L) (s : ProperCluster L f) (b : Bool) :
    clusterVertexAction σ (clusterVertexOfProper L f s b) = clusterVertexOfProper L f (properClusterAction σ.1 s) b := by
  dsimp only [clusterVertexOfProper, properClusterAction]; by_cases h : IsUberEven (polyRootSetIn L f) s.1
  · rw [dite_eq_left h, dite_eq_left ((isUberEven_image_galois_iff L f σ.1).mpr h)]; rfl
  · rw [dite_eq_right h, dite_eq_right (fun he => h ((isUberEven_image_galois_iff L f σ.1).mp he))]; rfl
theorem clusterEdgeSrc_action (σ : wildInertiaSubgroup p K L) (e : ClusterEdge L f) :
    clusterEdgeSrc L f (clusterEdgeAction σ e) = clusterVertexAction σ (clusterEdgeSrc L f e) := by
  rcases e with t | ⟨t, b⟩
  · exact (clusterVertexOfProper_action σ t.1 false).symm
  · exact (clusterVertexOfProper_action σ t.1 b).symm
theorem clusterEdgeDst_action (σ : wildInertiaSubgroup p K L) (e : ClusterEdge L f) :
    clusterEdgeDst L f (clusterEdgeAction σ e) = clusterVertexAction σ (clusterEdgeDst L f e) := by
  rcases e with t | ⟨t, b⟩
  · dsimp only [clusterEdgeDst, clusterEdgeAction]; rw [clusterVertexOfProper_action]
    exact congrArg (fun q => clusterVertexOfProper L f q false) (Subtype.ext (clusterParent_image_galois L f σ.1 t.1.2.1 t.2.1))
  · dsimp only [clusterEdgeDst, clusterEdgeAction]; rw [clusterVertexOfProper_action]
    exact congrArg (fun q => clusterVertexOfProper L f q b) (Subtype.ext (clusterParent_image_galois L f σ.1 t.1.2.1 t.2.1))
theorem clusterGraph_equivariant (σ : wildInertiaSubgroup p K L) {u v : ClusterVertex L f}
    (h : ClusterGraph L f u v) : ClusterGraph L f (clusterVertexAction σ u) (clusterVertexAction σ v) := by
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨clusterEdgeAction σ e, Or.inl ⟨clusterEdgeSrc_action σ e, clusterEdgeDst_action σ e⟩⟩
  · exact ⟨clusterEdgeAction σ e, Or.inr ⟨clusterEdgeSrc_action σ e, clusterEdgeDst_action σ e⟩⟩
end WildGraphAction

/-- **Pure combinatorial telescoping identity** for an even-cardinality finite root set `R`
(`2 ≤ R.card`) and any isometry `φ : L ≃ L` stabilizing `R`. -/
theorem cluster_telescoping_of_isometry {L : Type*} [NormedField L] [DecidableEq L]
    {R : Finset L} (hR2 : 2 ≤ R.card) (hReven : Even R.card)
    (φ : L ≃ L) (hiso : ∀ x y : L, ‖φ x - φ y‖ = ‖x - y‖) (hRstab : R.image φ = R) :
    2 * ((((R.powerset.filter (fun t => IsCluster R t ∧ 2 ≤ t.card ∧ t ≠ R ∧ Odd t.card ∧ t.image φ = t)).card : ℤ) +
          2 * ((R.powerset.filter (fun t => IsCluster R t ∧ 2 ≤ t.card ∧ t ≠ R ∧ Even t.card ∧ t.image φ = t)).card : ℤ)) -
         (((R.powerset.filter (fun s => IsCluster R s ∧ 2 ≤ s.card ∧ ¬ IsUberEven R s ∧ s.image φ = s)).card : ℤ) +
          2 * ((R.powerset.filter (fun s => IsCluster R s ∧ 2 ≤ s.card ∧ IsUberEven R s ∧ s.image φ = s)).card : ℤ)) + 1) +
      ∑ s ∈ R.powerset.filter (fun s => IsCluster R s ∧ 2 ≤ s.card ∧ ¬ IsUberEven R s ∧ s.image φ = s),
        (((R.powerset.filter (fun t => IsChildCluster R s t ∧ Odd t.card ∧ t.image φ = t)).card : ℤ) +
          (if Odd s.card then (1 : ℤ) else 0) - 2) =
      ((R.filter (fun r => φ r = r)).card : ℤ) - 2 := by
  let P := R.powerset
  let C₂ := P.filter (fun s => IsCluster R s ∧ 2 ≤ s.card ∧ s.image φ = s)
  let NU := P.filter (fun s => IsCluster R s ∧ 2 ≤ s.card ∧ ¬ IsUberEven R s ∧ s.image φ = s)
  let UE := P.filter (fun s => IsCluster R s ∧ 2 ≤ s.card ∧ IsUberEven R s ∧ s.image φ = s)
  let OC := P.filter (fun t => IsCluster R t ∧ 2 ≤ t.card ∧ t ≠ R ∧ Odd t.card ∧ t.image φ = t)
  let EC := P.filter (fun t => IsCluster R t ∧ 2 ≤ t.card ∧ t ≠ R ∧ Even t.card ∧ t.image φ = t)
  let c_odd : Finset L → ℕ := fun s => (P.filter (fun t => IsChildCluster R s t ∧ Odd t.card ∧ t.image φ = t)).card
  let oddInd : Finset L → ℤ := fun s => if Odd s.card then 1 else 0
  have hstep2 : -(2 * ((NU.card : ℤ) + 2 * (UE.card : ℤ))) + ∑ s ∈ NU, ((c_odd s : ℤ) + oddInd s - 2) =
      (∑ s ∈ C₂, ((-4 : ℤ) + oddInd s)) + (∑ s ∈ C₂, (c_odd s : ℤ)) := by
    have hU : NU ∪ UE = C₂ := by ext s; simp only [NU, UE, C₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hD : Disjoint NU UE := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h1).2.2.2.1 (Finset.mem_filter.mp h2).2.2.2.1
    rw [← Finset.sum_add_distrib, ← hU, Finset.sum_union hD]
    have hUE : ∑ s ∈ UE, ((-4 : ℤ) + oddInd s + (c_odd s : ℤ)) = -(4 * (UE.card : ℤ)) := by
      have hterm : ∀ s ∈ UE, (-4 : ℤ) + oddInd s + (c_odd s : ℤ) = -4 := fun s hs => by
        have hub := (Finset.mem_filter.mp hs).2.2.2.1
        have h0 : oddInd s = 0 := ite_eq_right (Nat.not_odd_iff_even.mpr hub.1)
        have hc0 : c_odd s = 0 := by
          dsimp only [c_odd]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro t ht; have htp := (Finset.mem_filter.mp ht).2; exact (Nat.not_odd_iff_even.mpr (hub.2 t htp.1)) htp.2.1
        rw [h0, hc0]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hNU : ∑ s ∈ NU, ((-4 : ℤ) + oddInd s + (c_odd s : ℤ)) =
        -(2 * (NU.card : ℤ)) + ∑ s ∈ NU, ((c_odd s : ℤ) + oddInd s - 2) := by
      have hrew : ∀ s ∈ NU, (-4 : ℤ) + oddInd s + (c_odd s : ℤ) = (-2 : ℤ) + ((c_odd s : ℤ) + oddInd s - 2) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hNU, hUE]; ring
  have hstep3 : ∑ s ∈ C₂, ((-4 : ℤ) + oddInd s) = -4 - 3 * (OC.card : ℤ) - 4 * (EC.card : ℤ) := by
    have hR_C₂ : R ∈ C₂ := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self R, isCluster_self (Finset.card_pos.mp (by omega)), hR2, hRstab⟩
    have hEU : OC ∪ EC = C₂.erase R := by
      ext t; simp only [OC, EC, C₂, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
      refine ⟨fun | Or.inl ⟨hP, hcl, h2, hne, _, hf⟩ => ⟨hne, hP, hcl, h2, hf⟩
                  | Or.inr ⟨hP, hcl, h2, hne, _, hf⟩ => ⟨hne, hP, hcl, h2, hf⟩,
        fun ⟨hne, hP, hcl, h2, hf⟩ => (Nat.even_or_odd t.card).elim
          (fun he => Or.inr ⟨hP, hcl, h2, hne, he, hf⟩) (fun ho => Or.inl ⟨hP, hcl, h2, hne, ho, hf⟩)⟩
    have hED : Disjoint OC EC := Finset.disjoint_left.mpr fun _ hO hE =>
      (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hE).2.2.2.2.1) (Finset.mem_filter.mp hO).2.2.2.2.1
    rw [← Finset.add_sum_erase C₂ (fun s => (-4 : ℤ) + oddInd s) hR_C₂, ← hEU, Finset.sum_union hED]
    have hR0 : oddInd R = 0 := ite_eq_right (Nat.not_odd_iff_even.mpr hReven)
    have hOC_t : ∀ t ∈ OC, (-4 : ℤ) + oddInd t = -3 := fun t ht => by
      dsimp only [oddInd]; rw [ite_eq_left (Finset.mem_filter.mp ht).2.2.2.2.1]; norm_num
    have hEC_t : ∀ t ∈ EC, (-4 : ℤ) + oddInd t = -4 := fun t ht => by
      dsimp only [oddInd]; rw [ite_eq_right (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp ht).2.2.2.2.1)]; norm_num
    have hOC : ∑ t ∈ OC, ((-4 : ℤ) + oddInd t) = -(3 * (OC.card : ℤ)) := by
      rw [Finset.sum_congr rfl hOC_t, Finset.sum_const, nsmul_eq_mul]; ring
    have hEC : ∑ t ∈ EC, ((-4 : ℤ) + oddInd t) = -(4 * (EC.card : ℤ)) := by
      rw [Finset.sum_congr rfl hEC_t, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hR0, hOC, hEC]; ring
  let ChildOdd := P.filter (fun t => IsCluster R t ∧ t ≠ R ∧ Odd t.card ∧ t.image φ = t)
  have hmaps : (ChildOdd : Set (Finset L)).MapsTo (clusterParent R) C₂ := fun t ht => by
    have htp := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    have hch := isChildCluster_clusterParent htp.1 htp.2.1
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch.1.1, hch.1, isChildCluster_card_ge_two hch, ?_⟩)
    rw [← clusterParent_image hiso hRstab htp.1 htp.2.1, htp.2.2.2]
  have hfiber : ∀ s ∈ C₂, c_odd s = (ChildOdd.filter (fun t => clusterParent R t = s)).card := fun s _ => by
    dsimp only [c_odd]; congr 1; ext t; simp only [ChildOdd, Finset.mem_filter]
    refine ⟨fun ⟨htP, hch, hodd, hfix⟩ => ?_, fun ⟨⟨htP, hcl, htne, hodd, hfix⟩, hpar⟩ =>
      ⟨htP, hpar ▸ isChildCluster_clusterParent hcl htne, hodd, hfix⟩⟩
    have htne : t ≠ R := fun heq => by subst heq; have := Finset.card_lt_card hch.2.2.1; have := Finset.card_le_card hch.1.1; omega
    exact ⟨⟨htP, hch.2.1, htne, hodd, hfix⟩, clusterParent_eq_of_isChildCluster hch⟩
  have hstep4 : ∑ s ∈ C₂, (c_odd s : ℤ) = (ChildOdd.card : ℤ) := by
    rw [← Nat.cast_sum]; congr 1; rw [Finset.sum_congr rfl hfiber, ← Finset.card_eq_sum_card_fiberwise hmaps]
  let SingOdd := ChildOdd.filter (fun t => ¬ 2 ≤ t.card)
  have hChild_split : ChildOdd.card = OC.card + SingOdd.card := by
    have hu : OC ∪ SingOdd = ChildOdd := by ext t; simp only [OC, SingOdd, ChildOdd, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint OC SingOdd := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.2.1
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hSing_card : (R.filter (fun r => φ r = r)).card = SingOdd.card := by
    refine Finset.card_bij (fun r _ => ({r} : Finset L)) ?_ (fun _ _ _ _ h => Finset.singleton_injective h) ?_
    · intro r hr; have hrp := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hrp.1), isCluster_singleton hrp.1,
          fun heq => by rw [← heq, Finset.card_singleton] at hR2; omega,
          by rw [Finset.card_singleton]; exact odd_one, by rw [Finset.image_singleton, hrp.2]⟩,
        by rw [Finset.card_singleton]; omega⟩
    · intro t ht; have htp := Finset.mem_filter.mp ht; have htc := Finset.mem_filter.mp htp.1
      have ht1 : t.card = 1 := by have := Finset.Nonempty.card_pos htc.2.1.2.1; have := htp.2; omega
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp ht1
      have himg := htc.2.2.2.2; rw [Finset.image_singleton] at himg
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.singleton_subset_iff.mp htc.2.1.1, Finset.singleton_injective himg⟩, rfl⟩
  have hstep5 : (ChildOdd.card : ℤ) = (OC.card : ℤ) + ((R.filter (fun r => φ r = r)).card : ℤ) := by
    rw [hChild_split, ← hSing_card, Nat.cast_add]
  change 2 * (((OC.card : ℤ) + 2 * (EC.card : ℤ)) - ((NU.card : ℤ) + 2 * (UE.card : ℤ)) + 1) +
    ∑ s ∈ NU, ((c_odd s : ℤ) + oddInd s - 2) = ((R.filter (fun r => φ r = r)).card : ℤ) - 2
  linarith

/-- **Cluster-tree telescoping trace identity** for every `σ ∈ wildInertiaSubgroup p K L`. -/
theorem cluster_tree_trace_identity (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (f : K[X]) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (heven : Even f.natDegree) (hdeg4 : 4 ≤ f.natDegree) (σ : wildInertiaSubgroup p K L) :
    2 * ((Nat.card { e : ClusterEdge L f // clusterEdgeAction σ e = e } : ℤ) -
         (Nat.card { v : ClusterVertex L f // clusterVertexAction σ v = v } : ℤ) + 1) +
      ∑ s : { s : NonUberEvenCluster L f // s.1.image σ.1 = s.1 },
        ((oddFixedChildCount L f σ.1 s.1.1 : ℤ) + (if Odd s.1.1.card then 1 else 0) - 2) =
      (Nat.card { r : polyRootSetIn L f // σ.1 r.1 = r.1 } : ℤ) - 2 := by
  let R := polyRootSetIn L f; let P := R.powerset; let φ : L ≃ L := σ.1.toEquiv
  let NU := P.filter (fun s => IsCluster R s ∧ 2 ≤ s.card ∧ ¬ IsUberEven R s ∧ s.image φ = s)
  let UE := P.filter (fun s => IsCluster R s ∧ 2 ≤ s.card ∧ IsUberEven R s ∧ s.image φ = s)
  let OC := P.filter (fun t => IsCluster R t ∧ 2 ≤ t.card ∧ t ≠ R ∧ Odd t.card ∧ t.image φ = t)
  let EC := P.filter (fun t => IsCluster R t ∧ 2 ≤ t.card ∧ t ≠ R ∧ Even t.card ∧ t.image φ = t)
  have hRcard : R.card = f.natDegree := polyRootSetIn_card L hf_sep hf_splits
  have hV_card : Nat.card { v : ClusterVertex L f // clusterVertexAction σ v = v } = NU.card + 2 * UE.card := by
    let pV : ClusterVertex L f → Finset L := fun | Sum.inl u => u.1 | Sum.inr (u, _) => u.1
    let eV : { v : ClusterVertex L f // clusterVertexAction σ v = v } ≃ (NU ⊕ (UE × Bool)) :=
      { toFun := fun
          | ⟨Sum.inl s, hv⟩ => Sum.inl ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr s.2.1.1, s.2.1, s.2.2.1, s.2.2.2, congrArg pV hv⟩⟩
          | ⟨Sum.inr (s, b), hv⟩ => Sum.inr (⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr s.2.1.1, s.2.1, s.2.2.1, s.2.2.2, congrArg pV hv⟩⟩, b)
        invFun := fun
          | Sum.inl s => let h := (Finset.mem_filter.mp s.2).2; ⟨Sum.inl ⟨s.1, h.1, h.2.1, h.2.2.1⟩, congrArg Sum.inl (Subtype.ext h.2.2.2)⟩
          | Sum.inr (s, b) => let h := (Finset.mem_filter.mp s.2).2; ⟨Sum.inr (⟨s.1, h.1, h.2.1, h.2.2.1⟩, b), congrArg Sum.inr (Prod.ext (Subtype.ext h.2.2.2) rfl)⟩
        left_inv := by rintro ⟨(_ | ⟨_, _⟩), _⟩ <;> rfl
        right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl }
    rw [Nat.card_congr eV, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_coe, Fintype.card_coe]; ring
  have hE_card : Nat.card { e : ClusterEdge L f // clusterEdgeAction σ e = e } = OC.card + 2 * EC.card := by
    let pE : ClusterEdge L f → Finset L := fun | Sum.inl u => u.1.1 | Sum.inr (u, _) => u.1.1
    let eE : { e : ClusterEdge L f // clusterEdgeAction σ e = e } ≃ (OC ⊕ (EC × Bool)) :=
      { toFun := fun
          | ⟨Sum.inl t, he⟩ => Sum.inl ⟨t.1.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t.1.2.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2, congrArg pE he⟩⟩
          | ⟨Sum.inr (t, b), he⟩ => Sum.inr (⟨t.1.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t.1.2.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2, congrArg pE he⟩⟩, b)
        invFun := fun
          | Sum.inl t => let h := (Finset.mem_filter.mp t.2).2; ⟨Sum.inl ⟨⟨t.1, h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1⟩, congrArg Sum.inl (Subtype.ext (Subtype.ext h.2.2.2.2))⟩
          | Sum.inr (t, b) => let h := (Finset.mem_filter.mp t.2).2; ⟨Sum.inr (⟨⟨t.1, h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1⟩, b), congrArg Sum.inr (Prod.ext (Subtype.ext (Subtype.ext h.2.2.2.2)) rfl)⟩
        left_inv := by rintro ⟨(_ | ⟨_, _⟩), _⟩ <;> rfl
        right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl }
    rw [Nat.card_congr eE, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_coe, Fintype.card_coe]; ring
  have hsum :
      ∑ s : { s : NonUberEvenCluster L f // s.1.image σ.1 = s.1 },
        ((oddFixedChildCount L f σ.1 s.1.1 : ℤ) + (if Odd s.1.1.card then 1 else 0) - 2) =
      ∑ s ∈ NU, (((P.filter (fun t => IsChildCluster R s t ∧ Odd t.card ∧ t.image φ = t)).card : ℤ) +
          (if Odd s.card then (1 : ℤ) else 0) - 2) :=
    Finset.sum_bij (fun s _ => s.1.1)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr s.1.2.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2, s.2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      (fun s hs => let h := (Finset.mem_filter.mp hs).2; ⟨⟨⟨s, h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hR_card : Nat.card { r : polyRootSetIn L f // σ.1 r.1 = r.1 } = (R.filter (fun r => φ r = r)).card := by
    let eR : { r : polyRootSetIn L f // σ.1 r.1 = r.1 } ≃ (R.filter (fun r => φ r = r)) :=
      ⟨fun r => ⟨r.1.1, Finset.mem_filter.mpr ⟨r.1.2, r.2⟩⟩,
       fun r => ⟨⟨r.1, (Finset.mem_filter.mp r.2).1⟩, (Finset.mem_filter.mp r.2).2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr eR, Nat.card_eq_fintype_card, Fintype.card_coe]
  have htel := cluster_telescoping_of_isometry (by omega : 2 ≤ R.card) (hRcard.symm ▸ heven) φ
    (galois_isometry L σ.1) (polyRootSetIn_image_galois L f σ.1)
  rw [hE_card, hV_card, hsum, hR_card]; push_cast; dsimp only [NU, UE, OC, EC, P]; exact htel

/-- **Cluster-tree rank identity** (`σ = 1` specialization):
`2 * (|E| - |V| + 1) + ∑_{s : NonUberEvenCluster} (deg_s + deg_s % 2 - 2) = f.natDegree - 2`. -/
theorem cluster_tree_rank_identity (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (f : K[X]) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (heven : Even f.natDegree) (hdeg4 : 4 ≤ f.natDegree) :
    2 * ((Nat.card (ClusterEdge L f) : ℤ) - (Nat.card (ClusterVertex L f) : ℤ) + 1) +
      ∑ s : NonUberEvenCluster L f, (((oddFixedChildCount L f 1 s.1 + oddFixedChildCount L f 1 s.1 % 2 - 2 : ℕ) : ℤ)) =
      ((f.natDegree - 2 : ℕ) : ℤ) := by
  have h1 := cluster_tree_trace_identity p L f hf_sep hf_splits heven hdeg4 1
  have hE1 : Nat.card { e : ClusterEdge L f // clusterEdgeAction (1 : wildInertiaSubgroup p K L) e = e } = Nat.card (ClusterEdge L f) :=
    Nat.card_congr ⟨Subtype.val, fun e => ⟨e, one_smul (wildInertiaSubgroup p K L) e⟩, fun _ => rfl, fun _ => rfl⟩
  have hV1 : Nat.card { v : ClusterVertex L f // clusterVertexAction (1 : wildInertiaSubgroup p K L) v = v } = Nat.card (ClusterVertex L f) :=
    Nat.card_congr ⟨Subtype.val, fun v => ⟨v, one_smul (wildInertiaSubgroup p K L) v⟩, fun _ => rfl, fun _ => rfl⟩
  have hR1 : Nat.card { r : polyRootSetIn L f // (1 : wildInertiaSubgroup p K L).1 r.1 = r.1 } = f.natDegree := by
    have he : { r : polyRootSetIn L f // (1 : wildInertiaSubgroup p K L).1 r.1 = r.1 } ≃ polyRootSetIn L f :=
      ⟨Subtype.val, fun r => ⟨r, AlgEquiv.one_apply r.1⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe, polyRootSetIn_card L hf_sep hf_splits]
  have hsum1 :
      ∑ s : { s : NonUberEvenCluster L f // s.1.image (1 : wildInertiaSubgroup p K L).1 = s.1 },
        ((oddFixedChildCount L f (1 : wildInertiaSubgroup p K L).1 s.1.1 : ℤ) + (if Odd s.1.1.card then 1 else 0) - 2) =
      ∑ s : NonUberEvenCluster L f, (((oddFixedChildCount L f 1 s.1 + oddFixedChildCount L f 1 s.1 % 2 - 2 : ℕ) : ℤ)) := by
    refine Finset.sum_bij (fun s _ => s.1) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext h)
      (fun s _ => ⟨⟨s, finset_image_one (K := K) s.1⟩, Finset.mem_univ _, rfl⟩) (fun s _ => ?_)
    change (oddFixedChildCount L f 1 s.1.1 : ℤ) + (if Odd s.1.1.card then 1 else 0) - 2 = _
    have hpos := oddFixedChildCount_one_pos L f s.1
    have hmod : oddFixedChildCount L f 1 s.1.1 % 2 = s.1.1.card % 2 :=
      oddFixedChildCount_one_mod_two L f ⟨s.1.1, s.1.2.1, s.1.2.2.1⟩
    have hind : (if Odd s.1.1.card then (1 : ℤ) else 0) = ((oddFixedChildCount L f 1 s.1.1 % 2 : ℕ) : ℤ) := by
      rw [hmod]; by_cases ho : Odd s.1.1.card
      · rw [ite_eq_left ho, Nat.odd_iff.mp ho]; rfl
      · rw [ite_eq_right ho, Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]; rfl
    have hge2 : 2 ≤ oddFixedChildCount L f 1 s.1.1 + oddFixedChildCount L f 1 s.1.1 % 2 := by omega
    rw [hind, Nat.cast_sub hge2, Nat.cast_add, Nat.cast_ofNat]
  rw [hE1, hV1, hsum1, hR1] at h1; rw [h1, Nat.cast_sub (by omega), Nat.cast_ofNat]

/-- Equivalent genus-sum form: `b₁(Γ) + ∑ g_s = (f.natDegree - 2) / 2`. -/
theorem cluster_tree_genus_identity (p : ℕ) [Fact p.Prime]
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (f : K[X]) (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap K L)).Splits)
    (heven : Even f.natDegree) (hdeg4 : 4 ≤ f.natDegree) :
    ((Nat.card (ClusterEdge L f) : ℤ) - (Nat.card (ClusterVertex L f) : ℤ) + 1) +
      ∑ s : NonUberEvenCluster L f, (((oddFixedChildCount L f 1 s.1 + oddFixedChildCount L f 1 s.1 % 2 - 2) / 2 : ℕ) : ℤ) =
      (((f.natDegree - 2) / 2 : ℕ) : ℤ) := by
  have hrank := cluster_tree_rank_identity p L f hf_sep hf_splits heven hdeg4
  have h2sum : 2 * ∑ s : NonUberEvenCluster L f,
        (((oddFixedChildCount L f 1 s.1 + oddFixedChildCount L f 1 s.1 % 2 - 2) / 2 : ℕ) : ℤ) =
      ∑ s : NonUberEvenCluster L f, (((oddFixedChildCount L f 1 s.1 + oddFixedChildCount L f 1 s.1 % 2 - 2 : ℕ) : ℤ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    have := oddFixedChildCount_one_pos L f s; let d := oddFixedChildCount L f 1 s.1
    exact_mod_cast (show 2 * ((d + d % 2 - 2) / 2) = d + d % 2 - 2 by omega)
  have h2deg : 2 * (((f.natDegree - 2) / 2 : ℕ) : ℤ) = ((f.natDegree - 2 : ℕ) : ℤ) := by
    obtain ⟨m, hm⟩ := heven; exact_mod_cast (show 2 * ((f.natDegree - 2) / 2) = f.natDegree - 2 by omega)
  linarith

/-! ## Section 4: Tame 2-Power Even-Depth Galois Extensions -/
/-- Splitting field of `f : K[X]` inside `NormedAlgCl K`. -/
abbrev rootSplittingField {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (f : K[X]) : IntermediateField K (NormedAlgCl K) :=
  IntermediateField.adjoin K (f.rootSet (NormedAlgCl K))

private lemma finrank_adjoin_sq_mem_eq_two_pow {F E : Type*} [Field F] [Field E] [Algebra F E]
    (S : Finset E) (hS : ∀ a ∈ S, ∃ b : F, a ^ 2 = algebraMap F E b) :
    ∃ k : ℕ, Module.finrank F (IntermediateField.adjoin F (S : Set E)) = 2 ^ k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot, pow_zero]⟩
  | @insert a S _ ih =>
    obtain ⟨k, hk⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    let M : IntermediateField F E := IntermediateField.adjoin F (S : Set E)
    let M' : IntermediateField F E := IntermediateField.adjoin F ((insert a S : Finset E) : Set E)
    let Ma : IntermediateField M E := M⟮a⟯
    have hMM' : M ≤ M' := IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    have hMeq : Ma.restrictScalars F = M' := le_antisymm
      (by rw [← IntermediateField.le_extendScalars_iff hMM' Ma, IntermediateField.adjoin_le_iff]
          intro x hx; rw [Set.mem_singleton_iff.mp hx]
          exact IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr (Finset.mem_insert_self a S)))
      (IntermediateField.adjoin_le_iff.mpr fun x hx => by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS
        · exact IntermediateField.mem_adjoin_simple_self M x
        · exact Ma.algebraMap_mem ⟨x, IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr hxS)⟩)
    obtain ⟨b, hb⟩ := hS a (Finset.mem_insert_self a S)
    let q : M[X] := Polynomial.X ^ 2 - Polynomial.C (algebraMap F M b)
    have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
    have hq_eval : Polynomial.aeval a q = 0 := by
      dsimp only [q]; rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply F M E, hb, sub_self]
    have hInt : IsIntegral M a := ⟨q, hq_monic, hq_eval⟩
    have hdeg_le : (minpoly M a).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd (minpoly.dvd M a hq_eval) hq_monic.ne_zero).trans Polynomial.natDegree_X_pow_sub_C.le
    have hdeg_pos : 0 < (minpoly M a).natDegree := minpoly.natDegree_pos hInt
    let e : M' ≃ₗ[F] Ma :=
      { toFun := fun x => ⟨x.1, (IntermediateField.mem_restrictScalars F).mp (hMeq.symm ▸ x.2)⟩,
        invFun := fun x => ⟨x.1, hMeq ▸ (IntermediateField.mem_restrictScalars F).mpr x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have _ : Module.Free F M := Module.Free.of_divisionRing F M
    have _ : Module.Free M Ma := Module.Free.of_divisionRing M Ma
    have hfin : Module.finrank F M' = 2 ^ k * (minpoly M a).natDegree := by
      rw [e.finrank_eq, ← Module.finrank_mul_finrank F M Ma, hk, IntermediateField.adjoin.finrank hInt]
    rcases (show (minpoly M a).natDegree = 1 ∨ (minpoly M a).natDegree = 2 by omega) with h1 | h2
    · exact ⟨k, by rw [hfin, h1, mul_one]⟩
    · exact ⟨k + 1, by rw [hfin, h2, pow_succ]⟩

/-- Any nonzero `x : normRingOfIntegers L` factoring in `L` as a unit times an even power of a
uniformizer `ϖL` has even `idealValDVR`. -/
theorem even_idealValDVR_of_unit_mul_even_pow {L : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] [IsDiscreteValuationRing (normRingOfIntegers L)]
    {ϖL : normRingOfIntegers L} (hϖL : Irreducible ϖL) {x : normRingOfIntegers L} (hx : x ≠ 0)
    (hfac : ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), (x : L) = (u.1 : L) * (ϖL : L) ^ (2 * n)) :
    Even (idealValDVR (normRingOfIntegers L) (Ideal.span {x}) (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  obtain ⟨u, n, hun⟩ := hfac
  have hu_norm : ‖(u.1 : L)‖ = 1 := by
    have hle1 : ‖(u.1 : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp u.1.2
    have hle2 : ‖((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp (u⁻¹ : (normRingOfIntegers L)ˣ).1.2
    have h1 : (u.1 : L) * ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) = 1 :=
      congrArg (fun x : normRingOfIntegers L => (x : L)) u.mul_inv
    have hmul : ‖(u.1 : L)‖ * ‖((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L)‖ = 1 := by rw [← norm_mul, h1, norm_one]
    nlinarith [norm_nonneg (u.1 : L), norm_nonneg ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L)]
  have hϖ_lt : ‖(ϖL : L)‖ < 1 := by
    rw [← mem_maximalIdeal_normRingOfIntegers_iff, hϖL.maximalIdeal_eq]; exact Ideal.subset_span (Set.mem_singleton ϖL)
  have hϖ0 : (ϖL : L) ≠ 0 := fun h0 => hϖL.ne_zero (Subtype.ext h0)
  have hn_nonneg : 0 ≤ n := by
    by_contra hneg; push Not at hneg; let k : ℕ := (-n).toNat
    rw [show (2 * n : ℤ) = -((2 * k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast] at hun
    have hmul_eq : (x : L) * (ϖL : L) ^ (2 * k) = (u.1 : L) := by
      rw [hun, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), mul_one]
    have hnorm_eq : ‖(x : L)‖ * ‖(ϖL : L)‖ ^ (2 * k) = 1 := by rw [← norm_pow, ← norm_mul, hmul_eq, hu_norm]
    have hx_le : ‖(x : L)‖ ≤ 1 := mem_normRingOfIntegers_iff.mp x.2
    have hpow_lt : ‖(ϖL : L)‖ ^ (2 * k) < 1 := pow_lt_one₀ (norm_nonneg _) hϖ_lt (by omega)
    nlinarith [norm_nonneg (x : L), pow_nonneg (norm_nonneg (ϖL : L)) (2 * k)]
  let m : ℕ := n.toNat
  rw [show (2 * n : ℤ) = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast] at hun
  have hx_eq : x = u.1 * ϖL ^ (2 * m) := Subtype.ext (by simpa using hun)
  have hspan : Ideal.span {x} = IsLocalRing.maximalIdeal (normRingOfIntegers L) ^ (2 * m) := by
    rw [hx_eq, mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit, hϖL.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hval := (idealValDVR_eq_of_eq (Ideal.span_singleton_eq_bot.not.mpr hx)
    (maximalIdeal_pow_ne_bot (2 * m)) hspan).trans (idealValDVR_maximalIdeal_pow (2 * m))
  exact ⟨m, by omega⟩

/-- **Tame 2-power even-depth Galois extension** for `p > 2`, `c ∈ K`, monic separable `f ∈ K[X]`. -/
theorem exists_tame_even_depth_galois_ext (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (c : K) (f : K[X]) (hf_monic : f.Monic) (_hf_sep : f.Separable) (_hdeg : 2 ≤ f.natDegree) :
    ∃ (L : IntermediateField K (NormedAlgCl K)) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      (f.map (algebraMap K L)).Splits ∧ (∃ w : L, w ^ 2 = algebraMap K L c) ∧
      (∃ (hL₀L : rootSplittingField f ≤ L),
        (∃ k : ℕ, Module.finrank (rootSplittingField f) (TowerTop (rootSplittingField f) L hL₀L) = 2 ^ k) ∧
        Even (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers (TowerTop (rootSplittingField f) L hL₀L)))
          (normRingOfIntegers (rootSplittingField f))) ∧
        Nat.Coprime p (Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers (TowerTop (rootSplittingField f) L hL₀L)))
          (normRingOfIntegers (rootSplittingField f))) ∧
        (∀ (ϖL : normRingOfIntegers L), Irreducible ϖL → ∀ x : rootSplittingField f, x ≠ 0 →
          ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), (IntermediateField.inclusion hL₀L x : L) = (u.1 : L) * (ϖL : L) ^ (2 * n))) ∧
      (∀ (ϖL : normRingOfIntegers L), Irreducible ϖL →
        ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
          ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖL : L) ^ (2 * n)) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hDVR_K : IsDiscreteValuationRing (normRingOfIntegers K) := (localFieldData_of_padicExt p K).1
  let L₀ := rootSplittingField f
  have _ : Polynomial.IsSplittingField K L₀ f := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have _ : FiniteDimensional K L₀ := Polynomial.IsSplittingField.finiteDimensional L₀ f
  have hNormL₀ : Normal K L₀ := Normal.of_isSplittingField f
  have _ : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap K L₀).injective
  have _ : IsDiscreteValuationRing (normRingOfIntegers L₀) := normRingOfIntegers_isDiscreteValuationRing hDVR_K
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible (normRingOfIntegers L₀)
  let P₀ : K[X] := minpoly K (ϖ₀.1 : L₀)
  have hP₀_monic : P₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  let Q : K[X] := f * (Polynomial.X ^ 2 - Polynomial.C c) * P₀.comp (Polynomial.X ^ 2)
  have hQ_monic : Q.Monic := (hf_monic.mul (Polynomial.monic_X_pow_sub_C c (by norm_num))).mul
    (hP₀_monic.comp (Polynomial.monic_X_pow 2) (by rw [Polynomial.natDegree_X_pow]; norm_num))
  let L : IntermediateField K (NormedAlgCl K) := IntermediateField.adjoin K (Q.rootSet (NormedAlgCl K))
  have hsf_L : Polynomial.IsSplittingField K L Q := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfin_L : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L Q
  have _ : Normal K L := Normal.of_isSplittingField Q
  have _ : Algebra.IsSeparable K L := inferInstance
  have hgal_L : IsGalois K L := ⟨⟩
  have hf_splits_L : (f.map (algebraMap K L)).Splits :=
    hsf_L.splits'.of_dvd (hQ_monic.map (algebraMap K L)).ne_zero
      (Polynomial.map_dvd (algebraMap K L) ⟨(Polynomial.X ^ 2 - Polynomial.C c) * P₀.comp (Polynomial.X ^ 2), by dsimp [Q]; ring⟩)
  have hL₀L : L₀ ≤ L := IntermediateField.adjoin_le_iff.mpr fun r hr =>
    IntermediateField.subset_adjoin K _ ((Polynomial.mem_rootSet_of_ne hQ_monic.ne_zero).mpr (by simp [Q, (Polynomial.mem_rootSet.mp hr).2]))
  have hw : ∃ w : L, w ^ 2 = algebraMap K L c := by
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (NormedAlgCl K) c) (by norm_num : 0 < 2)
    exact ⟨⟨w₀, IntermediateField.subset_adjoin K _ ((Polynomial.mem_rootSet_of_ne hQ_monic.ne_zero).mpr (by simp [Q, hw₀]))⟩,
      Subtype.ext (by simpa using hw₀)⟩
  have hγ : ∃ γ : L, γ ^ 2 = IntermediateField.inclusion hL₀L ϖ₀.1 := by
    obtain ⟨γ₀, hγ₀⟩ := IsAlgClosed.exists_pow_nat_eq ((ϖ₀.1 : L₀) : NormedAlgCl K) (by norm_num : 0 < 2)
    have hP₀_γ : Polynomial.aeval γ₀ (P₀.comp (Polynomial.X ^ 2)) = 0 := by
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hγ₀]
      change Polynomial.aeval (L₀.val ϖ₀.1) P₀ = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval K (ϖ₀.1 : L₀), map_zero]
    exact ⟨⟨γ₀, IntermediateField.subset_adjoin K _ ((Polynomial.mem_rootSet_of_ne hQ_monic.ne_zero).mpr (by simp [Q, hP₀_γ]))⟩,
      Subtype.ext (by simpa using hγ₀)⟩
  let LT := TowerTop L₀ L hL₀L
  have hfin_pow2 : ∃ k : ℕ, Module.finrank L₀ LT = 2 ^ k := by
    let S : Finset (NormedAlgCl K) := (Q.aroots (NormedAlgCl K)).toFinset
    have hS_set : (S : Set (NormedAlgCl K)) = Q.rootSet (NormedAlgCl K) := (Polynomial.rootSet_def Q (NormedAlgCl K)).symm
    have hP₀_img : L₀.val '' P₀.rootSet L₀ = P₀.rootSet (NormedAlgCl K) := (hNormL₀.splits ϖ₀.1).image_rootSet L₀.val
    have hS_sq : ∀ a ∈ S, ∃ b : L₀, a ^ 2 = algebraMap L₀ (NormedAlgCl K) b := fun a ha => by
      have ha0 := (Polynomial.mem_rootSet.mp (hS_set ▸ Finset.mem_coe.mpr ha)).2
      dsimp only [Q] at ha0
      rw [map_mul, map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, mul_eq_zero, mul_eq_zero] at ha0
      rcases ha0 with (haf | hac) | haP
      · have haL₀ : a ∈ L₀ := IntermediateField.subset_adjoin K _ ((Polynomial.mem_rootSet_of_ne hf_monic.ne_zero).mpr haf)
        exact ⟨⟨a ^ 2, pow_mem haL₀ 2⟩, rfl⟩
      · exact ⟨algebraMap K L₀ c, sub_eq_zero.mp hac⟩
      · have ha2 : a ^ 2 ∈ P₀.rootSet (NormedAlgCl K) := (Polynomial.mem_rootSet_of_ne hP₀_monic.ne_zero).mpr haP
        rw [← hP₀_img] at ha2; obtain ⟨b, _, hb⟩ := ha2; exact ⟨b, hb.symm⟩
    obtain ⟨k, hk⟩ := finrank_adjoin_sq_mem_eq_two_pow S hS_sq
    let E : IntermediateField L₀ (NormedAlgCl K) := IntermediateField.adjoin L₀ (S : Set (NormedAlgCl K))
    have hE_eq : E.restrictScalars K = L := le_antisymm
      (by rw [← IntermediateField.le_extendScalars_iff hL₀L E, IntermediateField.adjoin_le_iff, hS_set]; exact IntermediateField.subset_adjoin K _)
      (by rw [IntermediateField.adjoin_le_iff, ← hS_set]; exact IntermediateField.subset_adjoin L₀ _)
    let eFin : E ≃ₗ[L₀] LT :=
      { toFun := fun x => TowerTop.equiv L₀ L hL₀L ⟨x.1, hE_eq ▸ (IntermediateField.mem_restrictScalars K).mpr x.2⟩,
        invFun := fun x => ⟨((TowerTop.equiv L₀ L hL₀L).symm x).1, (IntermediateField.mem_restrictScalars K).mp (hE_eq.symm ▸ ((TowerTop.equiv L₀ L hL₀L).symm x).2)⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => by apply (TowerTop.equiv L₀ L hL₀L).symm.injective; apply Subtype.ext; rfl }
    exact ⟨k, by rw [← eFin.finrank_eq]; exact hk⟩
  have _ : CompleteSpace L₀ := FiniteDimensional.complete K L₀
  have _ : Algebra.IsSeparable L₀ LT := inferInstance
  have _ : IsDiscreteValuationRing (normRingOfIntegers LT) := normRingOfIntegers_isDiscreteValuationRing (M := L₀) (L := LT) inferInstance
  have _ : Module.Finite (normRingOfIntegers L₀) (normRingOfIntegers LT) :=
    normRingOfIntegers_module_finite (M := L₀) (L := LT) (isDedekindDomain_of_isDiscreteValuationRing_aux (normRingOfIntegers L₀))
  have _ : IsIntegralClosure (normRingOfIntegers LT) (normRingOfIntegers L₀) LT := normRingOfIntegers_isIntegralClosure
  let eIdx := Ideal.ramificationIdx (IsLocalRing.maximalIdeal (normRingOfIntegers LT)) (normRingOfIntegers L₀)
  have hm_map : Ideal.map (algebraMap (normRingOfIntegers L₀) (normRingOfIntegers LT))
      (IsLocalRing.maximalIdeal (normRingOfIntegers L₀)) = IsLocalRing.maximalIdeal (normRingOfIntegers LT) ^ eIdx :=
    ideal_map_maximalIdeal_eq_pow_ramificationIdx (normRingOfIntegers L₀) L₀ (normRingOfIntegers LT) LT
      (hTowerABL := instIsScalarTowerNormRingOfIntegers) (hTowerAML := instIsScalarTowerBaseNormRing)
      (hFracAM := instIsFractionRingNormRingOfIntegers) (hFracBL := instIsFractionRingNormRingOfIntegers)
  have heIdx_even : ∃ k_γ : ℕ, eIdx = 2 * k_γ := by
    obtain ⟨γ, hγ_sq⟩ := hγ; let γT : LT := TowerTop.equiv L₀ L hL₀L γ
    have hγT_sq : γT ^ 2 = algebraMap L₀ LT ϖ₀.1 := hγ_sq
    have hγT_le : ‖γT‖ ≤ 1 := by
      have : ‖γT‖ ^ 2 ≤ 1 := by rw [← norm_pow, hγT_sq, norm_algebraMap']; exact mem_normRingOfIntegers_iff.mp ϖ₀.2
      nlinarith [norm_nonneg γT]
    let γO : normRingOfIntegers LT := ⟨γT, mem_normRingOfIntegers_iff.mpr hγT_le⟩
    have hγO_sq : γO ^ 2 = algebraMap (normRingOfIntegers L₀) (normRingOfIntegers LT) ϖ₀ := Subtype.ext hγT_sq
    have hγO_ne : γO ≠ 0 := fun h0 => hϖ₀.ne_zero
      (algebraMap_normRingOfIntegers_injective (M := L₀) (L := LT) (by simp [← hγO_sq, h0]))
    let k_γ := idealValDVR (normRingOfIntegers LT) (Ideal.span {γO}) (Ideal.span_singleton_eq_bot.not.mpr hγO_ne)
    have hpow_eq : IsLocalRing.maximalIdeal (normRingOfIntegers LT) ^ eIdx = IsLocalRing.maximalIdeal (normRingOfIntegers LT) ^ (k_γ * 2) := by
      rw [← hm_map, hϖ₀.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, ← hγO_sq,
        ← Ideal.span_singleton_pow, ← maximalIdeal_pow_idealValDVR (Ideal.span {γO}) (Ideal.span_singleton_eq_bot.not.mpr hγO_ne), ← pow_mul]
    exact ⟨k_γ, by have := maximalIdeal_pow_injective hpow_eq; omega⟩
  obtain ⟨k_γ, hk_γ⟩ := heIdx_even
  have heIdx_coprime : Nat.Coprime p eIdx := by
    obtain ⟨k, hk⟩ := hfin_pow2
    have hmul := ramificationIdx_mul_inertiaDeg_eq_finrank (normRingOfIntegers L₀) L₀ (normRingOfIntegers LT) LT
      (hTowerABL := instIsScalarTowerNormRingOfIntegers) (hTowerAML := instIsScalarTowerBaseNormRing)
      (hFracAM := instIsFractionRingNormRingOfIntegers) (hFracBL := instIsFractionRingNormRingOfIntegers)
    have he_dvd : eIdx ∣ 2 ^ k := ⟨_, by rw [← hk]; exact hmul.symm⟩
    have hcop_pow : Nat.Coprime p (2 ^ k) :=
      ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) hp)).pow_right k
    exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr fun hdvd =>
      ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp hcop_pow) (hdvd.trans he_dvd)
  have hL₀_even_val : ∀ (ϖL : normRingOfIntegers L), Irreducible ϖL → ∀ x : L₀, x ≠ 0 →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), (IntermediateField.inclusion hL₀L x : L) = (u.1 : L) * (ϖL : L) ^ (2 * n) := by
    intro ϖL hϖL
    let eRing : normRingOfIntegers LT ≃+* normRingOfIntegers L :=
      { toFun := fun y => ⟨(TowerTop.equiv L₀ L hL₀L).symm y.1, y.2⟩,
        invFun := fun y => ⟨TowerTop.equiv L₀ L hL₀L y.1, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
    let ϖLT : normRingOfIntegers LT := eRing.symm ϖL
    have hϖLT : Irreducible ϖLT :=
      ⟨fun hu => hϖL.not_isUnit (by simpa [ϖLT] using hu.map eRing.toMonoidHom),
        fun a b hab => (hϖL.isUnit_or_isUnit (by simpa [ϖLT, map_mul] using congrArg eRing hab)).imp
          (fun ha => by simpa using ha.map eRing.symm.toMonoidHom) (fun hb => by simpa using hb.map eRing.symm.toMonoidHom)⟩
    have hint_case : ∀ y : normRingOfIntegers L₀, y ≠ 0 → ∃ (u : (normRingOfIntegers L)ˣ) (m : ℕ),
        (IntermediateField.inclusion hL₀L y.1 : L) = (u.1 : L) * (ϖL : L) ^ (2 * (m : ℤ)) := fun y hy => by
      obtain ⟨m, hm⟩ := exists_maximalIdeal_pow_eq (R := normRingOfIntegers L₀) (Ideal.span_singleton_eq_bot.not.mpr hy)
      have hspan : Ideal.span {ϖLT ^ (eIdx * m)} = Ideal.span {algebraMap (normRingOfIntegers L₀) (normRingOfIntegers LT) y} := by
        rw [← Ideal.span_singleton_pow, ← hϖLT.maximalIdeal_eq, pow_mul, ← hm_map, ← Ideal.map_pow, hm, Ideal.map_span, Set.image_singleton]
      obtain ⟨uT, huT⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
      let u : (normRingOfIntegers L)ˣ := Units.map eRing.toMonoidHom uT
      refine ⟨u, k_γ * m, ?_⟩
      have heq_ring : eRing (algebraMap (normRingOfIntegers L₀) (normRingOfIntegers LT) y) = u.1 * ϖL ^ (2 * (k_γ * m)) := by
        rw [← huT, map_mul, map_pow, mul_comm, show eIdx * m = 2 * (k_γ * m) by rw [hk_γ]; ring, eRing.apply_symm_apply]; rfl
      rw [show (2 * ((k_γ * m : ℕ) : ℤ)) = ((2 * (k_γ * m) : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact congrArg (Subtype.val : normRingOfIntegers L → L) heq_ring
    intro x hx; by_cases hle : ‖x‖ ≤ 1
    · obtain ⟨u, m, hm⟩ := hint_case ⟨x, mem_normRingOfIntegers_iff.mpr hle⟩ (fun h0 => hx (congrArg Subtype.val h0))
      exact ⟨u, (m : ℤ), hm⟩
    · have hinv_le : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hle))
      obtain ⟨u, m, hm⟩ := hint_case ⟨x⁻¹, mem_normRingOfIntegers_iff.mpr hinv_le⟩ (fun h0 => inv_ne_zero hx (congrArg Subtype.val h0))
      refine ⟨u⁻¹, -(m : ℤ), ?_⟩
      have h2 := congrArg Inv.inv (show (IntermediateField.inclusion hL₀L x : L)⁻¹ = (u.1 : L) * (ϖL : L) ^ (2 * (m : ℤ)) by simpa [map_inv₀] using hm)
      rw [inv_inv, mul_inv, ← zpow_neg] at h2
      have hu_mul : ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) * (u.1 : L) = 1 :=
        congrArg (fun x : normRingOfIntegers L => (x : L)) u.inv_mul
      have hu_inv : ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) = (u.1 : L)⁻¹ := by
        calc ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L)
            = ((u⁻¹ : (normRingOfIntegers L)ˣ).1 : L) * (u.1 : L) * (u.1 : L)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul_eq_one hu_mul), mul_one]
          _ = (u.1 : L)⁻¹ := by rw [hu_mul, one_mul]
      rw [h2, hu_inv, mul_neg]
  have hroots_even : ∀ (ϖL : normRingOfIntegers L), Irreducible ϖL →
      ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
        ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖL : L) ^ (2 * n) := fun ϖL hϖL r₁ hr₁ r₂ hr₂ hne => by
    have hmem_L₀ : ∀ r ∈ polyRootSetIn L f, (r : NormedAlgCl K) ∈ L₀ := fun r hr => by
      have ha := (Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp hr)).2
      have ha' : Polynomial.aeval (r : NormedAlgCl K) f = 0 := by
        change Polynomial.aeval (L.val r) f = 0; rw [Polynomial.aeval_algHom_apply, ha, map_zero]
      exact IntermediateField.subset_adjoin K _ ((Polynomial.mem_rootSet_of_ne hf_monic.ne_zero).mpr ha')
    let x : L₀ := ⟨(r₁ : NormedAlgCl K), hmem_L₀ r₁ hr₁⟩ - ⟨(r₂ : NormedAlgCl K), hmem_L₀ r₂ hr₂⟩
    have hx_eq : (IntermediateField.inclusion hL₀L x : L) = r₁ - r₂ := Subtype.ext rfl
    have hx_ne : x ≠ 0 := fun h0 => hne (sub_eq_zero.mp (by rw [← hx_eq, h0, map_zero]))
    simpa [hx_eq] using hL₀_even_val ϖL hϖL x hx_ne
  exact ⟨L, hfin_L, hgal_L, hf_splits_L, hw, ⟨hL₀L, hfin_pow2, ⟨k_γ, by rw [← two_mul]; exact hk_γ⟩, heIdx_coprime, hL₀_even_val⟩, hroots_even⟩

end SimplyBranched.Conductors.DDMM
