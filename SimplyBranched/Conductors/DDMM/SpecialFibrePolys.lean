/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticCurveAut
public import SimplyBranched.Conductors.DDMM.ClusterInertiaSign
public import SimplyBranched.Conductors.DDMM.ClusterChartRings

/-!
# Special Fibre Component Polynomials, Inertia Affine Actions, and `clusterDualGraph`

Defines and proves:
1. `resBar L : normRingOfIntegers L →+* residueAlgCl L`, `resBar_galRingEquiv_inertia`,
   `resBar_two_ne_zero`, `resBar_eq_iff`.
2. `childCenterBar` and `compPoly s : (residueAlgCl L)[X]` (`Monic`, `Separable`, `natDegree`,
   `natDegree % 2 = s.card % 2`, `1 ≤ natDegree` for non-über-even `s`, `= 1` for über-even `s`).
3. Inertia transformation parameters `inertiaUnitBar`, `inertiaScaleA`, `inertiaShiftGamma`,
   `inertiaScaleB`, proving `(compPoly (σ • s)).comp (a X + γ) = b² * compPoly s` and the exact
   fixed-root count `compPoly_fixed_roots_count` for `σ ∈ G₁(L/K)`.
4. Full `G₀(L/K)` actions `clusterInertiaActionV`, `clusterInertiaActionE`, smooth component curves
   `clusterCompCurve`, component isomorphisms `clusterCompIso` (with `one`, `mul`, `over`,
   and `p`-power order on `G₁`), and `clusterDualGraph : DualGraphData p L`!
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField

universe u

section SpecialFibrePolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)}

/-- Canonical reduction map `𝒪_L →+* k̄` to the algebraic closure of the residue field. -/
def resBar (L : IntermediateField K (NormedAlgCl K)) : normRingOfIntegers L →+* residueAlgCl L :=
  (algebraMap (IsLocalRing.ResidueField (normRingOfIntegers L)) (residueAlgCl L)).comp
    (IsLocalRing.residue (normRingOfIntegers L))

lemma resBar_eq_zero_iff (a : normRingOfIntegers L) :
    resBar L a = 0 ↔ ‖(a : L)‖ < 1 := by
  dsimp only [resBar]
  rw [RingHom.comp_apply, map_eq_zero, IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_normRingOfIntegers_iff]

lemma resBar_eq_iff (a b : normRingOfIntegers L) :
    resBar L a = resBar L b ↔ ‖(a : L) - (b : L)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, resBar_eq_zero_iff]; rfl

lemma resBar_galRingEquiv_inertia [FiniteDimensional K L] (σ : inertiaSubgroup p K L)
    (a : normRingOfIntegers L) :
    resBar L (galRingEquiv σ.1 a) = resBar L a := by
  dsimp only [resBar]; rw [RingHom.comp_apply, RingHom.comp_apply, inertia_residue_eq σ a]

lemma resBar_two_ne_zero [FiniteDimensional K L] (hp : 2 < p) : (2 : residueAlgCl L) ≠ 0 := by
  let _ : NormedAlgebra ℚ_[p] L := NormedAlgebra.restrictScalars ℚ_[p] K L
  have _ : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K L
  have _ : CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p :=
    (localFieldData_of_padicExt p L).2.2.2.2
  have _ : CharP (residueAlgCl L) p :=
    charP_of_injective_algebraMap
      (algebraMap (IsLocalRing.ResidueField (normRingOfIntegers L)) (residueAlgCl L)).injective p
  intro h0
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (residueAlgCl L) p 2).mp (by rw [Nat.cast_ofNat]; exact h0)
  exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (not_le_of_gt hp)

variable [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (f : K[X])

/-- Reduced center `α_{s, t} ∈ k̄` of a subcluster `t ⊆ s` in the coordinate `x_s`. -/
def childCenterBar (s : ProperCluster L f) (t : Finset L) : residueAlgCl L :=
  if h : t ⊆ s.1 ∧ t.Nonempty then
    resBar L ⟨rootOffset ϖ hϖ f s (finsetCenter t),
      mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s (h.1 (finsetCenter_mem h.2)))⟩
  else 0

lemma childCenterBar_eq_rootOffsetBar (s : ProperCluster L f) {t : Finset L}
    (ht : IsChildCluster (polyRootSetIn L f) s.1 t) {r : L} (hr : r ∈ t) :
    childCenterBar ϖ hϖ f s t =
      resBar L ⟨rootOffset ϖ hϖ f s r,
        mem_normRingOfIntegers_iff.mpr (norm_rootOffset_le_one ϖ hϖ f s
          ((Finset.ssubset_iff_subset_ne.mp ht.2.2.1).1 hr))⟩ := by
  have hsub : t ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp ht.2.2.1).1
  dsimp only [childCenterBar]
  rw [dite_eq_left ⟨hsub, ht.2.1.2.1⟩, resBar_eq_iff]
  change ‖rootOffset ϖ hϖ f s (finsetCenter t) - rootOffset ϖ hϖ f s r‖ < 1
  dsimp only [rootOffset]
  rw [← sub_div, show (finsetCenter t - finsetCenter s.1) - (r - finsetCenter s.1) = finsetCenter t - r by ring,
    norm_div, norm_zpow, norm_varpi_zpow_clusterDepth ϖ hϖ f s]
  exact (div_lt_one (clusterDiam_pos f s)).mpr
    (norm_sub_lt_clusterDiam_of_same_child f s ht (finsetCenter_mem ht.2.1.2.1) hr)

lemma childCenterBar_injOn_children (s : ProperCluster L f) :
    Set.InjOn (childCenterBar ϖ hϖ f s) (clusterChildren (polyRootSetIn L f) s.1 : Set (Finset L)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  by_contra hne
  have hc₁ : IsChildCluster (polyRootSetIn L f) s.1 t₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
  have hc₂ : IsChildCluster (polyRootSetIn L f) s.1 t₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
  have hsub₁ : t₁ ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hc₁.2.2.1).1
  have hsub₂ : t₂ ⊆ s.1 := (Finset.ssubset_iff_subset_ne.mp hc₂.2.2.1).1
  dsimp only [childCenterBar] at heq
  rw [dite_eq_left ⟨hsub₁, hc₁.2.1.2.1⟩, dite_eq_left ⟨hsub₂, hc₂.2.1.2.1⟩, resBar_eq_iff] at heq
  change ‖rootOffset ϖ hϖ f s (finsetCenter t₁) - rootOffset ϖ hϖ f s (finsetCenter t₂)‖ < 1 at heq
  dsimp only [rootOffset] at heq
  rw [← sub_div, show (finsetCenter t₁ - finsetCenter s.1) - (finsetCenter t₂ - finsetCenter s.1) =
      finsetCenter t₁ - finsetCenter t₂ by ring,
    norm_div, norm_zpow, norm_varpi_zpow_clusterDepth ϖ hϖ f s,
    norm_sub_eq_clusterDiam_of_diff_child f s hc₁ hc₂ hne (finsetCenter_mem hc₁.2.1.2.1)
      (finsetCenter_mem hc₂.2.1.2.1),
    div_self (ne_of_gt (clusterDiam_pos f s))] at heq
  exact lt_irrefl 1 heq

/-- The special-fibre branch polynomial `f_s ∈ k̄[X]` on proper cluster `s`:
product of `(X - α_{s, t})` over all odd-cardinality child clusters `t` of `s`. -/
def compPoly (s : ProperCluster L f) : (residueAlgCl L)[X] :=
  ∏ t ∈ (clusterChildren (polyRootSetIn L f) s.1).filter (fun t => Odd t.card),
    (Polynomial.X - Polynomial.C (childCenterBar ϖ hϖ f s t))

lemma compPoly_monic (s : ProperCluster L f) : (compPoly ϖ hϖ f s).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

lemma compPoly_separable (s : ProperCluster L f) : (compPoly ϖ hϖ f s).Separable := by
  dsimp only [compPoly]
  refine Polynomial.separable_prod_X_sub_C_iff'.mpr ?_
  exact (childCenterBar_injOn_children ϖ hϖ f s).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))

lemma compPoly_natDegree (s : ProperCluster L f) :
    (compPoly ϖ hϖ f s).natDegree = oddFixedChildCount L f 1 s.1 := by
  dsimp only [compPoly]
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  exact (oddFixedChildCount_one_eq_card_odd_children L f s.1).symm

lemma compPoly_natDegree_pos (s : NonUberEvenCluster L f) :
    1 ≤ (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩).natDegree := by
  rw [compPoly_natDegree]; exact oddFixedChildCount_one_pos L f s

lemma compPoly_natDegree_mod_two (s : ProperCluster L f) :
    (compPoly ϖ hϖ f s).natDegree % 2 = s.1.card % 2 := by
  rw [compPoly_natDegree]; exact oddFixedChildCount_one_mod_two L f s

lemma compPoly_eq_one_of_isUberEven (s : UberEvenCluster L f) :
    compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩ = 1 := by
  dsimp only [compPoly]
  have hempty : (clusterChildren (polyRootSetIn L f) s.1).filter (fun t => Odd t.card) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have h1 := Finset.mem_filter.mp ht
    have hch := (Finset.mem_filter.mp h1.1).2
    exact (Nat.not_odd_iff_even.mpr (s.2.2.2.2 t hch)) h1.2
  rw [hempty, Finset.prod_empty]

lemma mem_aroots_compPoly_iff (s : ProperCluster L f) (α : residueAlgCl L) :
    α ∈ (compPoly ϖ hϖ f s).aroots (residueAlgCl L) ↔
      ∃ t ∈ (clusterChildren (polyRootSetIn L f) s.1).filter (fun t => Odd t.card),
        childCenterBar ϖ hϖ f s t = α := by
  rw [Polynomial.mem_aroots]
  have hne : compPoly ϖ hϖ f s ≠ 0 := (compPoly_monic ϖ hϖ f s).ne_zero
  rw [and_iff_right hne]
  dsimp only [compPoly]
  rw [map_prod, Finset.prod_eq_zero_iff]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self_apply,
    sub_eq_zero, eq_comm]

/-! ## Section 2: Inertia Affine Parameters `(a_σ, γ_σ, b_σ)` and Root-Count Formula -/

variable [FiniteDimensional K L]

/-- The unit `resBar (ϖ / σ⁻¹(ϖ)) ∈ k̄ˣ` for `σ ∈ G₀(L/K)`. -/
def inertiaUnitBar (σ : inertiaSubgroup p K L) : (residueAlgCl L)ˣ :=
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hnorm1 : ‖(ϖ : L) / σ⁻¹.1 (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  have hnorm2 : ‖σ⁻¹.1 (ϖ : L) / (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  let u1 : normRingOfIntegers L := ⟨(ϖ : L) / σ⁻¹.1 (ϖ : L), mem_normRingOfIntegers_iff.mpr hnorm1.le⟩
  let u2 : normRingOfIntegers L := ⟨σ⁻¹.1 (ϖ : L) / (ϖ : L), mem_normRingOfIntegers_iff.mpr hnorm2.le⟩
  { val := resBar L u1
    inv := resBar L u2
    val_inv := by
      rw [← map_mul]; convert map_one (resBar L)
      apply Subtype.ext; change ((ϖ : L) / σ⁻¹.1 (ϖ : L)) * (σ⁻¹.1 (ϖ : L) / (ϖ : L)) = 1
      field_simp [hϖ_ne, (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne]
    inv_val := by
      rw [← map_mul]; convert map_one (resBar L)
      apply Subtype.ext; change (σ⁻¹.1 (ϖ : L) / (ϖ : L)) * ((ϖ : L) / σ⁻¹.1 (ϖ : L)) = 1
      field_simp [hϖ_ne, (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne] }

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma inertiaUnitBar_one : inertiaUnitBar ϖ hϖ (1 : inertiaSubgroup p K L) = 1 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  apply Units.ext
  change resBar L ⟨(ϖ : L) / (1⁻¹ : inertiaSubgroup p K L).1 (ϖ : L), _⟩ = 1
  rw [← map_one (resBar L)]; congr 1; apply Subtype.ext
  change (ϖ : L) / (ϖ : L) = 1; exact div_self hϖ_ne

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma inertiaUnitBar_wild (σ : wildInertiaSubgroup p K L) :
    inertiaUnitBar ϖ hϖ (wildToInertia σ) = 1 := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  apply Units.ext
  change resBar L ⟨(ϖ : L) / (wildToInertia σ)⁻¹.1 (ϖ : L), _⟩ = resBar L 1
  rw [resBar_eq_iff]
  have h := norm_inv_one_add_lt_one (wildInertia_div_sub_one_lt_one σ⁻¹ hϖ_ne)
  rwa [inv_div] at h

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma inertiaUnitBar_mul (σ τ : inertiaSubgroup p K L) :
    inertiaUnitBar ϖ hϖ (σ * τ) = inertiaUnitBar ϖ hϖ τ * inertiaUnitBar ϖ hϖ σ := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hmem_σ : (ϖ : L) / σ⁻¹.1 (ϖ : L) ∈ normRingOfIntegers L :=
    mem_normRingOfIntegers_iff.mpr (by rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)])
  let uσ : normRingOfIntegers L := ⟨(ϖ : L) / σ⁻¹.1 (ϖ : L), hmem_σ⟩
  apply Units.ext
  change resBar L ⟨(ϖ : L) / (σ * τ)⁻¹.1 (ϖ : L), _⟩ =
    resBar L ⟨(ϖ : L) / τ⁻¹.1 (ϖ : L), _⟩ * resBar L uσ
  have hinv_res : resBar L uσ = resBar L (galRingEquiv τ⁻¹.1 uσ) :=
    (resBar_galRingEquiv_inertia τ⁻¹ uσ).symm
  rw [hinv_res, ← map_mul]; congr 1; apply Subtype.ext
  change (ϖ : L) / τ⁻¹.1 (σ⁻¹.1 (ϖ : L)) = ((ϖ : L) / τ⁻¹.1 (ϖ : L)) * τ⁻¹.1 ((ϖ : L) / σ⁻¹.1 (ϖ : L))
  rw [map_div₀]
  field_simp [hϖ_ne, (map_ne_zero_iff _ τ⁻¹.1.injective).mpr hϖ_ne,
    (map_ne_zero_iff _ τ⁻¹.1.injective).mpr ((map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne)]

/-- Linear scale `a_σ(s) = u_σ^{d_s} ∈ k̄ˣ` of `σ⁻¹(x_{σ•s}) ≡ a_σ(s) x_s + γ_σ(s) (mod ϖ)`. -/
def inertiaScaleA (σ : inertiaSubgroup p K L) (s : ProperCluster L f) : (residueAlgCl L)ˣ :=
  (inertiaUnitBar ϖ hϖ σ) ^ clusterDepth ϖ hϖ f s

/-- Translation shift `γ_σ(s) = resBar ((r_s - σ⁻¹(r_{σ•s})) / σ⁻¹(ϖ)^{d_s}) ∈ k̄`. -/
def inertiaShiftGamma (σ : inertiaSubgroup p K L) (s : ProperCluster L f) : residueAlgCl L :=
  let s' := properClusterAction σ.1 s
  have hmem : σ⁻¹.1 (finsetCenter s'.1) ∈ s.1 := by
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (finsetCenter_mem s'.2.1.2.1)
    dsimp only [s', properClusterAction]
    rw [← heq]
    change σ.1.symm (σ.1 r) ∈ s.1
    rwa [AlgEquiv.symm_apply_apply]
  have hle : ‖(finsetCenter s.1 - σ⁻¹.1 (finsetCenter s'.1)) /
      σ⁻¹.1 (ϖ : L) ^ clusterDepth ϖ hϖ f s‖ ≤ 1 := by
    rw [norm_div, norm_zpow, galois_norm_eq, norm_varpi_zpow_clusterDepth ϖ hϖ f s]
    exact (div_le_one (clusterDiam_pos f s)).mpr
      (norm_sub_le_clusterDiam f s (finsetCenter_mem s.2.1.2.1) hmem)
  resBar L ⟨(finsetCenter s.1 - σ⁻¹.1 (finsetCenter s'.1)) /
    σ⁻¹.1 (ϖ : L) ^ clusterDepth ϖ hϖ f s, mem_normRingOfIntegers_iff.mpr hle⟩

/-- `y`-coordinate scale `b_σ(s) = (±1) * u_σ^{(d_s/2) * deg(f_s)} ∈ k̄ˣ`. -/
def inertiaScaleB {c : K} (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L)
    (s : ProperCluster L f) : (residueAlgCl L)ˣ :=
  (if inertiaSign S σ s then (-1 : (residueAlgCl L)ˣ) else 1) *
    (inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * ((compPoly ϖ hϖ f s).natDegree : ℤ))

lemma inertiaScaleA_one (s : ProperCluster L f) :
    inertiaScaleA ϖ hϖ f (1 : inertiaSubgroup p K L) s = 1 := by
  dsimp only [inertiaScaleA]; rw [inertiaUnitBar_one, one_zpow]

lemma inertiaScaleA_wild (σ : wildInertiaSubgroup p K L) (s : ProperCluster L f) :
    inertiaScaleA ϖ hϖ f (wildToInertia σ) s = 1 := by
  dsimp only [inertiaScaleA]; rw [inertiaUnitBar_wild, one_zpow]

lemma inertiaShiftGamma_one (s : ProperCluster L f) :
    inertiaShiftGamma ϖ hϖ f (1 : inertiaSubgroup p K L) s = 0 := by
  have h1 : properClusterAction (1 : L ≃ₐ[K] L) s = s :=
    Subtype.ext (finset_image_one (K := K) s.1)
  dsimp only [inertiaShiftGamma]
  rw [resBar_eq_zero_iff]; simp [h1]

lemma inertiaScaleB_one {c : K} (S : ClusterScaling (p := p) ϖ hϖ c f) (s : ProperCluster L f) :
    inertiaScaleB ϖ hϖ f S (1 : inertiaSubgroup p K L) s = 1 := by
  dsimp only [inertiaScaleB]; rw [inertiaSign_one, inertiaUnitBar_one, one_zpow]; simp

lemma inertiaScaleB_wild {c : K} (S : ClusterScaling (p := p) ϖ hϖ c f)
    (σ : wildInertiaSubgroup p K L) (s : ProperCluster L f) :
    inertiaScaleB ϖ hϖ f S (wildToInertia σ) s = 1 := by
  dsimp only [inertiaScaleB]; rw [inertiaSign_wild, inertiaUnitBar_wild, one_zpow]; simp

private lemma ringHom_units_map_zpow {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) (u : Rˣ) (z : ℤ) :
    ((Units.map φ.toMonoidHom u) ^ z : Sˣ).1 = φ ((u ^ z : Rˣ) : R) := by
  rw [← map_zpow, Units.coe_map]
  rfl

private lemma ringHom_field_units_zpow {R F : Type*} [Ring R] [Field F]
    (φ : R →+* F) (u : Rˣ) (z : ℤ) :
    φ ((u ^ z : Rˣ) : R) = (φ (u : R)) ^ z := by
  have h := congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) u z)
  simp only [Units.val_zpow_eq_zpow_val, Units.coe_map] at h
  exact h

private lemma field_offset_inertia_eq {F : Type*} [Field F]
    {a b r rs rs' : F} {d : ℤ} (ha : a ≠ 0) :
    (a / b) ^ d * ((r - rs) / a ^ d) + (rs - rs') / b ^ d = (r - rs') / b ^ d := by
  rw [div_zpow, div_mul_div_comm, mul_comm (a ^ d),
    mul_div_mul_right _ _ (zpow_ne_zero d ha), ← add_div]
  congr 1; ring

/-- Exact action of `a_σ(s) * X + γ_σ(s)` on reduced child centers: `a_σ * α_{s, t} + γ_σ = α_{σ•s, σ•t}`. -/
lemma childCenterBar_inertia_map (σ : inertiaSubgroup p K L) (s : ProperCluster L f)
    {t : Finset L} (ht : IsChildCluster (polyRootSetIn L f) s.1 t) :
    (inertiaScaleA ϖ hϖ f σ s).1 * childCenterBar ϖ hϖ f s t + inertiaShiftGamma ϖ hϖ f σ s =
      childCenterBar ϖ hϖ f (properClusterAction σ.1 s) (t.image σ.1) := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hσϖ_ne : σ⁻¹.1 (ϖ : L) ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne
  let s' := properClusterAction σ.1 s
  have ht' : IsChildCluster (polyRootSetIn L f) s'.1 (t.image σ.1) :=
    (isChildCluster_image_galois_iff L f σ.1).mpr ht
  let r : L := finsetCenter t
  have hr : r ∈ t := finsetCenter_mem ht.2.1.2.1
  have hr' : σ.1 r ∈ t.image σ.1 := Finset.mem_image_of_mem _ hr
  rw [childCenterBar_eq_rootOffsetBar ϖ hϖ f s ht hr,
    childCenterBar_eq_rootOffsetBar ϖ hϖ f s' ht' hr']
  have hnorm1 : ‖(ϖ : L) / σ⁻¹.1 (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  have hnorm2 : ‖σ⁻¹.1 (ϖ : L) / (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  let u_int : (normRingOfIntegers L)ˣ :=
    { val := ⟨(ϖ : L) / σ⁻¹.1 (ϖ : L), mem_normRingOfIntegers_iff.mpr hnorm1.le⟩
      inv := ⟨σ⁻¹.1 (ϖ : L) / (ϖ : L), mem_normRingOfIntegers_iff.mpr hnorm2.le⟩
      val_inv := by
        apply Subtype.ext
        change ((ϖ : L) / σ⁻¹.1 (ϖ : L)) * (σ⁻¹.1 (ϖ : L) / (ϖ : L)) = 1
        field_simp [hϖ_ne, hσϖ_ne]
      inv_val := by
        apply Subtype.ext
        change (σ⁻¹.1 (ϖ : L) / (ϖ : L)) * ((ϖ : L) / σ⁻¹.1 (ϖ : L)) = 1
        field_simp [hϖ_ne, hσϖ_ne] }
  let d : ℤ := clusterDepth ϖ hϖ f s
  have hu_eq : inertiaUnitBar ϖ hϖ σ = Units.map (resBar L).toMonoidHom u_int := by
    apply Units.ext; rfl
  have hu_pow : (inertiaScaleA ϖ hϖ f σ s).1 =
      resBar L ((u_int ^ d : (normRingOfIntegers L)ˣ) : normRingOfIntegers L) := by
    dsimp only [inertiaScaleA]
    rw [hu_eq]
    exact ringHom_units_map_zpow (resBar L) u_int d
  have hu_d_val : (((u_int ^ d : (normRingOfIntegers L)ˣ) : normRingOfIntegers L) : L) =
      ((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ d :=
    ringHom_field_units_zpow (normRingOfIntegers L).subtype u_int d
  dsimp only [inertiaShiftGamma]
  rw [hu_pow, ← map_mul, ← map_add]
  conv_rhs => rw [← resBar_galRingEquiv_inertia σ⁻¹]
  congr 1; apply Subtype.ext
  change (((u_int ^ d : (normRingOfIntegers L)ˣ) : normRingOfIntegers L) : L) * rootOffset ϖ hϖ f s r +
      (finsetCenter s.1 - σ⁻¹.1 (finsetCenter s'.1)) / σ⁻¹.1 (ϖ : L) ^ d =
    σ⁻¹.1 (rootOffset ϖ hϖ f s' (σ.1 r))
  rw [hu_d_val]
  dsimp only [rootOffset]
  have hinv_r : σ⁻¹.1 (σ.1 r) = r := σ.1.symm_apply_apply r
  have hdep : clusterDepth ϖ hϖ f s' = d := clusterDepth_galois ϖ hϖ f σ.1 s
  rw [map_div₀, map_sub, map_zpow₀, hinv_r, hdep]
  exact field_offset_inertia_eq hϖ_ne

/-- Exact polynomial identity `(compPoly (σ • s))(a_σ X + γ_σ) = b_σ² * compPoly s`. -/
lemma compPoly_comp_inertia {c : K} (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (σ : inertiaSubgroup p K L) (s : ProperCluster L f) :
    (compPoly ϖ hϖ f (properClusterAction σ.1 s)).comp
        (Polynomial.C (inertiaScaleA ϖ hϖ f σ s).1 * Polynomial.X +
          Polynomial.C (inertiaShiftGamma ϖ hϖ f σ s)) =
      Polynomial.C ((inertiaScaleB ϖ hϖ f S σ s).1 ^ 2) * compPoly ϖ hϖ f s := by
  let a := inertiaScaleA ϖ hϖ f σ s
  let γ := inertiaShiftGamma ϖ hϖ f σ s
  let b := inertiaScaleB ϖ hϖ f S σ s
  let s' := properClusterAction σ.1 s
  have hb_sq : b.1 ^ 2 = a.1 ^ (compPoly ϖ hϖ f s).natDegree := by
    dsimp only [b, a, inertiaScaleB, inertiaScaleA]
    have hsign : (if inertiaSign S σ s then (-1 : (residueAlgCl L)ˣ) else 1).1 ^ 2 = 1 := by
      cases inertiaSign S σ s <;> simp
    rw [Units.val_mul, mul_pow, hsign, one_mul]
    obtain ⟨m, hm⟩ := heven_d s
    have hdiv : clusterDepth ϖ hϖ f s / 2 = m := by omega
    rw [hdiv, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul]
    congr 1; rw [hm]; push_cast; ring
  have hdeg : (compPoly ϖ hϖ f s).natDegree =
      ((clusterChildren (polyRootSetIn L f) s.1).filter (fun t => Odd t.card)).card := by
    rw [compPoly_natDegree, oddFixedChildCount_one_eq_card_odd_children]
  rw [hb_sq, hdeg]
  dsimp only [compPoly]
  rw [Polynomial.prod_comp]
  have himg : ((clusterChildren (polyRootSetIn L f) s.1).filter (fun t => Odd t.card)).image (fun t => t.image σ.1) =
      (clusterChildren (polyRootSetIn L f) s'.1).filter (fun t => Odd t.card) := by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, clusterChildren, Finset.mem_powerset]
    constructor
    · rintro ⟨t, ⟨⟨_, ht⟩, hodd⟩, rfl⟩
      have ht' := (isChildCluster_image_galois_iff L f σ.1).mpr ht
      exact ⟨⟨ht'.2.1.1, ht'⟩, by rw [Finset.card_image_of_injective _ σ.1.injective]; exact hodd⟩
    · rintro ⟨⟨_, hu⟩, hodd⟩
      let t := u.image σ.1.symm
      have hteq : t.image σ.1 = u := by
        rw [Finset.image_image, show (⇑σ.1 ∘ ⇑σ.1.symm) = id from funext σ.1.apply_symm_apply, Finset.image_id]
      have ht := (isChildCluster_image_galois_iff L f σ.1).mp (hteq.symm ▸ hu)
      exact ⟨t, ⟨⟨ht.2.1.1, ht⟩, by rw [← hteq, Finset.card_image_of_injective _ σ.1.injective] at hodd; exact hodd⟩, hteq⟩
  rw [← himg, Finset.prod_image (fun t₁ _ t₂ _ h => by
    ext x
    have hx := Finset.ext_iff.mp h (σ.1 x)
    simp only [Finset.mem_image, σ.1.injective.eq_iff, exists_eq_right] at hx
    exact hx)]
  rw [map_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht => ?_
  have hch : IsChildCluster (polyRootSetIn L f) s.1 t := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ← childCenterBar_inertia_map ϖ hϖ f σ s hch,
    map_add, map_mul]
  ring

private lemma natCard_subtype_eq_finset_card {α β : Type*}
    (S : Finset α) (P : β → Prop) (g : α → β)
    (hmap : ∀ a ∈ S, P (g a))
    (hinj : Set.InjOn g (S : Set α))
    (hsurj : ∀ b, P b → ∃ a ∈ S, g a = b) :
    Nat.card { b : β // P b } = S.card := by
  have hbij : Function.Bijective (fun x : S => (⟨g x.1, hmap x.1 x.2⟩ : { b : β // P b })) := by
    refine ⟨fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨b, hb⟩
    obtain ⟨a, ha, rfl⟩ := hsurj b hb
    exact ⟨⟨a, ha⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma eval_polyTranslationEquiv_X {k : Type*} [Field k] (γ α : k) :
    Polynomial.eval α (polyTranslationEquiv γ Polynomial.X) = α + γ := by
  change Polynomial.eval α (Polynomial.aeval (Polynomial.X + Polynomial.C γ) Polynomial.X) = α + γ
  rw [Polynomial.aeval_X, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

/-- For `σ ∈ G₁(L/K)` fixing `s`, the number of roots of `compPoly s` fixed by `X ↦ X + γ_σ(s)`
equals `oddFixedChildCount L f σ.1 s.1`. -/
lemma compPoly_fixed_roots_count (σ : wildInertiaSubgroup p K L) (s : ProperCluster L f)
    (hs : s.1.image σ.1 = s.1) :
    Nat.card { α : residueAlgCl L //
        α ∈ (compPoly ϖ hϖ f s).aroots (residueAlgCl L) ∧
        Polynomial.eval α (polyTranslationEquiv (inertiaShiftGamma ϖ hϖ f (wildToInertia σ) s) Polynomial.X) = α } =
      oddFixedChildCount L f σ.1 s.1 := by
  have hs_eq : properClusterAction (wildToInertia σ).1 s = s := Subtype.ext hs
  have hshift : ∀ t, IsChildCluster (polyRootSetIn L f) s.1 t →
      childCenterBar ϖ hϖ f s t + inertiaShiftGamma ϖ hϖ f (wildToInertia σ) s =
        childCenterBar ϖ hϖ f s (t.image σ.1) := fun t hch => by
    have h1 := childCenterBar_inertia_map ϖ hϖ f (wildToInertia σ) s hch
    rw [inertiaScaleA_wild, Units.val_one, one_mul, hs_eq] at h1
    exact h1
  dsimp only [oddFixedChildCount]
  refine natCard_subtype_eq_finset_card _ _ (childCenterBar ϖ hϖ f s) ?_ ?_ ?_
  · intro t ht
    obtain ⟨_, hch, hodd, hfix⟩ := Finset.mem_filter.mp ht
    have ht_ch : t ∈ (clusterChildren (polyRootSetIn L f) s.1).filter (fun u => Odd u.card) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch.2.1.1, hch⟩, hodd⟩
    refine ⟨(mem_aroots_compPoly_iff ϖ hϖ f s _).mpr ⟨t, ht_ch, rfl⟩, ?_⟩
    rw [eval_polyTranslationEquiv_X, hshift t hch, hfix]
  · intro t₁ ht₁ t₂ ht₂ heq
    have hc₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2.1
    have hc₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2.1
    exact childCenterBar_injOn_children ϖ hϖ f s
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hc₁.2.1.1, hc₁⟩))
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hc₂.2.1.1, hc₂⟩)) heq
  · intro α ⟨hroot, hfix⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := (mem_aroots_compPoly_iff ϖ hϖ f s α).mp hroot
    have hch : IsChildCluster (polyRootSetIn L f) s.1 t :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp ht_mem).1).2
    have hodd : Odd t.card := (Finset.mem_filter.mp ht_mem).2
    have hch_img : IsChildCluster (polyRootSetIn L f) s.1 (t.image σ.1) := by
      have := (isChildCluster_image_galois_iff L f σ.1).mpr hch
      rwa [hs] at this
    have ht_fix : t.image σ.1 = t := by
      have h1 : childCenterBar ϖ hϖ f s (t.image σ.1) = childCenterBar ϖ hϖ f s t := by
        rw [← hshift t hch, ht_eq, ← eval_polyTranslationEquiv_X]
        exact hfix
      exact childCenterBar_injOn_children ϖ hϖ f s
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch_img.2.1.1, hch_img⟩))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch.2.1.1, hch⟩)) h1
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hch.2.1.1, hch, hodd, ht_fix⟩, ht_eq⟩

/-! ## Section 3: Full `G₀(L/K)` Graph Actions and `clusterDualGraph` -/

/-- Full inertia action `G₀(L/K)` on `ClusterVertex L f` using the `inertiaSign` 1-cocycle. -/
@[instance_reducible]
def clusterInertiaActionV {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) :
    MulAction (inertiaSubgroup p K L) (ClusterVertex L f) where
  smul σ
    | Sum.inl s => Sum.inl ⟨s.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s.2.1,
        by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2.2.1,
        fun h => s.2.2.2 ((isUberEven_image_galois_iff L f σ.1).mp h)⟩
    | Sum.inr (s, b) => Sum.inr (⟨s.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s.2.1,
        by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2.2.1,
        (isUberEven_image_galois_iff L f σ.1).mpr s.2.2.2⟩,
        xor (inertiaSign S σ ⟨s.1, s.2.1, s.2.2.1⟩) b)
  one_smul
    | Sum.inl s => congrArg Sum.inl (Subtype.ext (finset_image_one (K := K) s.1))
    | Sum.inr (s, b) => congrArg Sum.inr (Prod.ext (Subtype.ext (finset_image_one (K := K) s.1))
        (by
          change xor (inertiaSign S 1 ⟨s.1, s.2.1, s.2.2.1⟩) b = b
          rw [inertiaSign_one, Bool.false_xor]))
  mul_smul σ τ
    | Sum.inl s => congrArg Sum.inl (Subtype.ext (finset_image_mul σ.1 τ.1 s.1))
    | Sum.inr (s, b) => congrArg Sum.inr (Prod.ext (Subtype.ext (finset_image_mul σ.1 τ.1 s.1))
        (by
          change xor (inertiaSign S (σ * τ) ⟨s.1, s.2.1, s.2.2.1⟩) b =
            xor (inertiaSign S σ (properClusterAction τ.1 ⟨s.1, s.2.1, s.2.2.1⟩))
              (xor (inertiaSign S τ ⟨s.1, s.2.1, s.2.2.1⟩) b)
          rw [inertiaSign_mul hp hc heven S σ τ ⟨s.1, s.2.1, s.2.2.1⟩, Bool.xor_assoc]))

/-- Full inertia action `G₀(L/K)` on `ClusterEdge L f` using the `inertiaSign` 1-cocycle. -/
@[instance_reducible]
def clusterInertiaActionE {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) :
    MulAction (inertiaSubgroup p K L) (ClusterEdge L f) where
  smul σ
    | Sum.inl t => Sum.inl ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1,
        by change Odd (t.1.1.image σ.1).card; rw [Finset.card_image_of_injective _ σ.1.injective]; exact t.2.2⟩
    | Sum.inr (t, b) => Sum.inr (⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1,
        by change Even (t.1.1.image σ.1).card; rw [Finset.card_image_of_injective _ σ.1.injective]; exact t.2.2⟩,
        xor (inertiaSign S σ t.1) b)
  one_smul
    | Sum.inl t => congrArg Sum.inl (Subtype.ext (Subtype.ext (finset_image_one (K := K) t.1.1)))
    | Sum.inr (t, b) => congrArg Sum.inr (Prod.ext (Subtype.ext (Subtype.ext (finset_image_one (K := K) t.1.1)))
        (by
          change xor (inertiaSign S 1 t.1) b = b
          rw [inertiaSign_one, Bool.false_xor]))
  mul_smul σ τ
    | Sum.inl t => congrArg Sum.inl (Subtype.ext (Subtype.ext (finset_image_mul σ.1 τ.1 t.1.1)))
    | Sum.inr (t, b) => congrArg Sum.inr (Prod.ext (Subtype.ext (Subtype.ext (finset_image_mul σ.1 τ.1 t.1.1)))
        (by
          change xor (inertiaSign S (σ * τ) t.1) b =
            xor (inertiaSign S σ (properClusterAction τ.1 t.1)) (xor (inertiaSign S τ t.1) b)
          rw [inertiaSign_mul hp hc heven S σ τ t.1, Bool.xor_assoc]))

lemma clusterInertiaActionV_wild {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : wildInertiaSubgroup p K L) (v : ClusterVertex L f) :
    (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul (wildToInertia σ) v = clusterVertexAction σ v := by
  rcases v with s | ⟨s, b⟩
  · rfl
  · let s' : UberEvenCluster L f := ⟨s.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s.2.1,
        by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2.2.1,
        (isUberEven_image_galois_iff L f σ.1).mpr s.2.2.2⟩
    change Sum.inr (s', xor (inertiaSign S (wildToInertia σ) ⟨s.1, s.2.1, s.2.2.1⟩) b) = Sum.inr (s', b)
    rw [inertiaSign_wild, Bool.false_xor]

lemma clusterInertiaActionE_wild {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : wildInertiaSubgroup p K L) (e : ClusterEdge L f) :
    (clusterInertiaActionE ϖ hϖ f hp hc heven S).smul (wildToInertia σ) e = clusterEdgeAction σ e := by
  rcases e with t | ⟨t, b⟩
  · rfl
  · let t' : { u : ProperCluster L f // u.1 ≠ polyRootSetIn L f ∧ Even u.1.card } :=
        ⟨properClusterAction σ.1 t.1, properCluster_ne_root_image σ.1 t.2.1,
          by change Even (t.1.1.image σ.1).card; rw [Finset.card_image_of_injective _ σ.1.injective]; exact t.2.2⟩
    change Sum.inr (t', xor (inertiaSign S (wildToInertia σ) t.1) b) = Sum.inr (t', b)
    rw [inertiaSign_wild, Bool.false_xor]

lemma clusterEdgeSrc_inertia_smul {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L) (e : ClusterEdge L f) :
    clusterEdgeSrc L f ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e) =
      (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ (clusterEdgeSrc L f e) := by
  rcases e with t | ⟨t, b⟩
  · have hnot : ¬ IsUberEven (polyRootSetIn L f) t.1.1 := fun h => (Nat.not_even_iff_odd.mpr t.2.2) h.1
    have hnot' : ¬ IsUberEven (polyRootSetIn L f) (t.1.1.image σ.1) :=
      fun h => hnot ((isUberEven_image_galois_iff L f σ.1).mp h)
    change clusterVertexOfProper L f (properClusterAction σ.1 t.1) false =
      (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ (clusterVertexOfProper L f t.1 false)
    dsimp only [clusterVertexOfProper, properClusterAction]
    rw [dite_eq_right hnot, dite_eq_right hnot']; rfl
  · change clusterVertexOfProper L f (properClusterAction σ.1 t.1) (xor (inertiaSign S σ t.1) b) =
      (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ (clusterVertexOfProper L f t.1 b)
    dsimp only [clusterVertexOfProper, properClusterAction]
    by_cases h : IsUberEven (polyRootSetIn L f) t.1.1
    · rw [dite_eq_left h, dite_eq_left ((isUberEven_image_galois_iff L f σ.1).mpr h)]; rfl
    · rw [dite_eq_right h, dite_eq_right (fun h' => h ((isUberEven_image_galois_iff L f σ.1).mp h'))]; rfl

lemma clusterEdgeDst_inertia_smul {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L) (e : ClusterEdge L f) :
    clusterEdgeDst L f ((clusterInertiaActionE ϖ hϖ f hp hc heven S).smul σ e) =
      (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ (clusterEdgeDst L f e) := by
  rcases e with t | ⟨t, b⟩
  · let t' := properClusterAction σ.1 t.1
    have ht'ne : t'.1 ≠ polyRootSetIn L f := properCluster_ne_root_image σ.1 t.2.1
    let p₀ : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1.1,
      (isChildCluster_clusterParent t.1.2.1 t.2.1).1, clusterParent_card_ge_two t.1.2.1 t.2.1⟩
    let p₁ : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t'.1,
      (isChildCluster_clusterParent t'.2.1 ht'ne).1, clusterParent_card_ge_two t'.2.1 ht'ne⟩
    have hch := isChildCluster_clusterParent t.1.2.1 t.2.1
    have hnot : ¬ IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1.1) :=
      fun h => (Nat.not_even_iff_odd.mpr t.2.2) (h.2 t.1.1 hch)
    have hpar := clusterParent_image_galois L f σ.1 t.1.2.1 t.2.1
    have hnot' : ¬ IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) (t.1.1.image σ.1)) := by
      rw [hpar]; exact fun h => hnot ((isUberEven_image_galois_iff L f σ.1).mp h)
    change clusterVertexOfProper L f p₁ false =
      (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ (clusterVertexOfProper L f p₀ false)
    dsimp only [clusterVertexOfProper, p₀, p₁, t', properClusterAction]
    rw [dite_eq_right hnot, dite_eq_right hnot']
    exact congrArg Sum.inl (Subtype.ext hpar)
  · let t' := properClusterAction σ.1 t.1
    have ht'ne : t'.1 ≠ polyRootSetIn L f := properCluster_ne_root_image σ.1 t.2.1
    let p₀ : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t.1.1,
      (isChildCluster_clusterParent t.1.2.1 t.2.1).1, clusterParent_card_ge_two t.1.2.1 t.2.1⟩
    let p₁ : ProperCluster L f := ⟨clusterParent (polyRootSetIn L f) t'.1,
      (isChildCluster_clusterParent t'.2.1 ht'ne).1, clusterParent_card_ge_two t'.2.1 ht'ne⟩
    have hpar := clusterParent_image_galois L f σ.1 t.1.2.1 t.2.1
    change clusterVertexOfProper L f p₁ (xor (inertiaSign S σ t.1) b) =
      (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ (clusterVertexOfProper L f p₀ b)
    dsimp only [clusterVertexOfProper, p₀, p₁, t', properClusterAction]
    by_cases h : IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) t.1.1)
    · have h' : IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) (t.1.1.image σ.1)) := by
        rw [hpar]; exact (isUberEven_image_galois_iff L f σ.1).mpr h
      rw [dite_eq_left h, dite_eq_left h']
      refine congrArg Sum.inr (Prod.ext (Subtype.ext hpar) ?_)
      change xor (inertiaSign S σ t.1) b = xor (inertiaSign S σ p₀) b
      exact congrArg (fun x => xor x b) (inertiaSign_eq_parent_of_isUberEven hp hc heven S σ t.1 t.2.1 h)
    · have h' : ¬ IsUberEven (polyRootSetIn L f) (clusterParent (polyRootSetIn L f) (t.1.1.image σ.1)) := by
        rw [hpar]; exact fun he => h ((isUberEven_image_galois_iff L f σ.1).mp he)
      rw [dite_eq_right h, dite_eq_right h']
      exact congrArg Sum.inl (Subtype.ext hpar)

/-- Smooth component curve `C_v` over `k̄` for each vertex `v : ClusterVertex L f`. -/
def clusterCompCurve (hp : 2 < p) : ClusterVertex L f → SmoothCurve (residueAlgCl L)
  | Sum.inl s =>
      smoothHyperellipticCurve (resBar_two_ne_zero (L := L) hp)
        (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
        (compPoly_monic ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
        (compPoly_separable ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
        (compPoly_natDegree_pos ϖ hϖ f s)
  | Sum.inr _ => projectiveLine (residueAlgCl L)

/-- Component isomorphism `C_v ≅ C_{σ • v}` over `Spec k̄` for every `σ ∈ G₀(L/K)`. -/
def clusterCompIso {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L) (v : ClusterVertex L f) :
    (clusterCompCurve ϖ hϖ f hp v).toScheme ≅
      (clusterCompCurve ϖ hϖ f hp ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)).toScheme :=
  match v with
  | Sum.inl s =>
      let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
      smoothHyperellipticCurveIsoOfAffine (resBar_two_ne_zero (L := L) hp)
        (compPoly_monic ϖ hϖ f (properClusterAction σ.1 sp))
        (compPoly_separable ϖ hϖ f (properClusterAction σ.1 sp))
        (compPoly_natDegree_pos ϖ hϖ f ⟨s.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s.2.1,
          by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s.2.2.1,
          fun h => s.2.2.2 ((isUberEven_image_galois_iff L f σ.1).mp h)⟩)
        (compPoly_monic ϖ hϖ f sp)
        (compPoly_separable ϖ hϖ f sp)
        (compPoly_natDegree_pos ϖ hϖ f s)
        (inertiaScaleA ϖ hϖ f σ sp)
        (inertiaShiftGamma ϖ hϖ f σ sp)
        (inertiaScaleB ϖ hϖ f S σ sp)
        (compPoly_comp_inertia ϖ hϖ f S heven_d σ sp)
  | Sum.inr (s, _) =>
      p1AffineIso (residueAlgCl L)
        (inertiaScaleA ϖ hϖ f σ ⟨s.1, s.2.1, s.2.2.1⟩)
        (inertiaShiftGamma ϖ hϖ f σ ⟨s.1, s.2.1, s.2.2.1⟩)

lemma clusterCompIso_over {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L) (v : ClusterVertex L f) :
    (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ v).hom ≫
        (clusterCompCurve ϖ hϖ f hp ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)).str =
      (clusterCompCurve ϖ hϖ f hp v).str := by
  cases v with
  | inl s => exact smoothHyperellipticCurveIsoOfAffine_over _ _ _ _ _ _ _ _ _ _ _
  | inr sb => exact p1AffineIso_over _ _ _

/-- Complete `DualGraphData p L` for the cluster-tree semistable model. -/
def clusterDualGraph {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) : DualGraphData p L where
  V := ClusterVertex L f
  fintypeV := inferInstance
  decEqV := inferInstance
  E := ClusterEdge L f
  fintypeE := inferInstance
  decEqE := inferInstance
  src := clusterEdgeSrc L f
  dst := clusterEdgeDst L f
  C := clusterCompCurve ϖ hϖ f hp
  actionV := clusterInertiaActionV ϖ hϖ f hp hc heven S
  actionE := clusterInertiaActionE ϖ hϖ f hp hc heven S
  src_smul := clusterEdgeSrc_inertia_smul ϖ hϖ f hp hc heven S
  dst_smul := clusterEdgeDst_inertia_smul ϖ hϖ f hp hc heven S
  compAut σ v hv := clusterCompIso ϖ hϖ f hp hc heven heven_d S σ v ≪≫ eqToIso (by rw [hv])
  compAut_over σ v hv := by
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    have h1 : eqToHom (by rw [hv]) ≫ (clusterCompCurve ϖ hϖ f hp v).str =
        (clusterCompCurve ϖ hϖ f hp ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)).str := by
      generalize (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v = v' at hv ⊢
      subst hv; simp
    rw [h1]; exact clusterCompIso_over ϖ hϖ f hp hc heven heven_d S σ v

private lemma ratAffineEquiv_one_zero {k : Type u} [Field k] :
    ratAffineEquiv k 1 0 = RingEquiv.refl (RatFunc k) := by
  have hpoly : polyAffineEquiv (1 : kˣ) (0 : k) = AlgEquiv.refl := by
    apply AlgEquiv.coe_toAlgHom_injective; apply Polynomial.algHom_ext
    change polyAffineEquiv (1 : kˣ) (0 : k) Polynomial.X = Polynomial.X
    rw [polyAffineEquiv_X]; simp
  dsimp only [ratAffineEquiv]
  rw [congrArg AlgEquiv.toRingEquiv hpoly]
  exact IsFractionRing.ringEquivOfRingEquiv_refl

private lemma ratAffineEquiv_one_add {k : Type u} [Field k] (c₁ c₂ : k) :
    ratAffineEquiv k 1 (c₁ + c₂) = (ratAffineEquiv k 1 c₁).trans (ratAffineEquiv k 1 c₂) := by
  dsimp only [ratAffineEquiv]
  rw [← IsFractionRing.ringEquivOfRingEquiv_comp (RatFunc k) (RatFunc k) (RatFunc k)]
  congr 1
  have hpoly : polyAffineEquiv (1 : kˣ) (c₁ + c₂) =
      (polyAffineEquiv (1 : kˣ) c₁).trans (polyAffineEquiv (1 : kˣ) c₂) := by
    apply AlgEquiv.coe_toAlgHom_injective; apply Polynomial.algHom_ext
    change polyAffineEquiv (1 : kˣ) (c₁ + c₂) Polynomial.X =
      polyAffineEquiv (1 : kˣ) c₂ (polyAffineEquiv (1 : kˣ) c₁ Polynomial.X)
    have hC : polyAffineEquiv (1 : kˣ) c₂ (Polynomial.C c₁) = Polynomial.C c₁ :=
      (polyAffineEquiv (1 : kˣ) c₂).commutes c₁
    rw [polyAffineEquiv_X, polyAffineEquiv_X, Units.val_one, map_one, one_mul, map_add, map_add,
      polyAffineEquiv_X, Units.val_one, map_one, one_mul, hC]
    ring
  exact congrArg AlgEquiv.toRingEquiv hpoly

private lemma smoothHyperelliptic_translation_p_pow_eq_one {k : Type u} [Field k]
    (q : ℕ) [CharP k q] (h2 : (2 : k) ≠ 0) {g : k[X]}
    (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) (γ : k)
    (hrel : g.comp (Polynomial.C (1 : kˣ).1 * Polynomial.X + Polynomial.C γ) =
      Polynomial.C ((1 : kˣ).1 ^ 2) * g) :
    ((CategoryTheory.End.of
      (smoothHyperellipticCurveIsoOfAffine h2 hg_mon hg_sep hg_deg hg_mon hg_sep hg_deg 1 γ 1 hrel).hom) ^
      (q ^ 1)).asHom = 𝟙 _ := by
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
  let φ : CategoryTheory.End DC.glued :=
    CategoryTheory.End.of
      (smoothHyperellipticCurveIsoOfAffine h2 hg_mon hg_sep hg_deg hg_mon hg_sep hg_deg 1 γ 1 hrel).hom
  have hφ_over : ∀ n : ℕ, (φ ^ n).asHom ≫ DC.str = DC.str := fun n => by
    induction n with
    | zero => rw [pow_zero, CategoryTheory.End.one_asHom, Category.id_comp]
    | succ m ih =>
      rw [pow_succ, CategoryTheory.End.mul_asHom, Category.assoc, ih]
      exact smoothHyperellipticCurveIsoOfAffine_over h2 hg_mon hg_sep hg_deg hg_mon hg_sep hg_deg 1 γ 1 hrel
  have hstep_fRat : ratAffineEquiv k 1 γ (fRat 1 g) = fRat 1 g := by
    rw [fRat_eq_algebraMap, map_one, one_mul, ratAffineEquiv_algebraMap]
    have hc : polyAffineEquiv 1 γ g = g.comp (Polynomial.C (1 : kˣ).1 * Polynomial.X + Polynomial.C γ) := by
      change Polynomial.aeval _ g = _; rw [Polynomial.aeval_def]; rfl
    rw [hc, hrel]; simp
  have hrel_n : ∀ m : ℕ, ratAffineEquiv k 1 ((m : k) * γ) (fRat 1 g) = fRat 1 g := fun m => by
    induction m with
    | zero => simp only [Nat.cast_zero, zero_mul, ratAffineEquiv_one_zero]; rfl
    | succ m ihm =>
      have hcomp : ratAffineEquiv k 1 (((m + 1 : ℕ) : k) * γ) =
          (ratAffineEquiv k 1 γ).trans (ratAffineEquiv k 1 ((m : k) * γ)) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, ratAffineEquiv_one_add]
      rw [hcomp, RingEquiv.trans_apply, hstep_fRat, ihm]
  let shiftEnd : ℕ → (DC.A ⟨false⟩ →+* DC.A ⟨false⟩) := fun n =>
    { toFun := fun z => ⟨⟨ratAffineEquiv k 1 ((n : k) * γ) z.1.fst,
          ratAffineEquiv k 1 ((n : k) * γ) z.1.snd⟩,
        ratAffineEquiv_mem_p1A1Ring 1 _ z.2.1, ratAffineEquiv_mem_p1A1Ring 1 _ z.2.2⟩
      map_one' := Subtype.ext (by ext <;> simp)
      map_mul' := fun x y => Subtype.ext (by
        apply QuadExt.ext
        · simp only [Subalgebra.coe_mul, quadExt_mul_fst, map_add, map_mul, hrel_n n]
        · simp only [Subalgebra.coe_mul, quadExt_mul_snd, map_add, map_mul])
      map_zero' := Subtype.ext (by ext <;> simp)
      map_add' := fun x y => Subtype.ext (by ext <;> simp) }
  have hshift0 : ∀ n : ℕ, (n : k) * γ = 0 → shiftEnd n = RingHom.id _ := fun n hn => by
    refine RingHom.ext fun z => Subtype.ext ?_
    apply QuadExt.ext
    · change ratAffineEquiv k 1 ((n : k) * γ) z.1.fst = z.1.fst
      rw [hn, ratAffineEquiv_one_zero]; rfl
    · change ratAffineEquiv k 1 ((n : k) * γ) z.1.snd = z.1.snd
      rw [hn, ratAffineEquiv_one_zero]; rfl
  have hstep1 : DC.ι ⟨false⟩ ≫ φ.asHom = Spec.map (CommRingCat.ofHom (shiftEnd 1)) ≫ DC.ι ⟨false⟩ := by
    dsimp only [φ, smoothHyperellipticCurveIsoOfAffine]
    rw [ι_false_smoothHyperellipticGlueHomOfAffine]
    refine congrArg (· ≫ DC.ι ⟨false⟩) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => Subtype.ext ?_)))
    apply QuadExt.ext
    · change ratAffineEquiv k 1 γ z.1.fst = ratAffineEquiv k 1 (((1 : ℕ) : k) * γ) z.1.fst
      rw [Nat.cast_one, one_mul]
    · change ratC (1 : kˣ).1 * ratAffineEquiv k 1 γ z.1.snd =
        ratAffineEquiv k 1 (((1 : ℕ) : k) * γ) z.1.snd
      rw [Units.val_one, map_one, one_mul, Nat.cast_one, one_mul]
  have hpow_n : ∀ n : ℕ, DC.ι ⟨false⟩ ≫ (φ ^ n).asHom = Spec.map (CommRingCat.ofHom (shiftEnd n)) ≫ DC.ι ⟨false⟩ := fun n => by
    induction n with
    | zero =>
      rw [pow_zero, CategoryTheory.End.one_asHom, Category.comp_id,
        hshift0 0 (by rw [Nat.cast_zero, zero_mul]), CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    | succ m ih =>
      rw [pow_succ, CategoryTheory.End.mul_asHom, ← Category.assoc, hstep1, Category.assoc, ih,
        ← Category.assoc, ← Spec.map_comp]
      refine congrArg (· ≫ DC.ι ⟨false⟩) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => Subtype.ext ?_)))
      have hcomp : ratAffineEquiv k 1 (((m + 1 : ℕ) : k) * γ) =
          (ratAffineEquiv k 1 ((m : k) * γ)).trans (ratAffineEquiv k 1 (((1 : ℕ) : k) * γ)) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, ratAffineEquiv_one_add]
      apply QuadExt.ext
      · change ratAffineEquiv k 1 (((1 : ℕ) : k) * γ) (ratAffineEquiv k 1 ((m : k) * γ) z.1.fst) =
          ratAffineEquiv k 1 (((m + 1 : ℕ) : k) * γ) z.1.fst
        rw [hcomp]; rfl
      · change ratAffineEquiv k 1 (((1 : ℕ) : k) * γ) (ratAffineEquiv k 1 ((m : k) * γ) z.1.snd) =
          ratAffineEquiv k 1 (((m + 1 : ℕ) : k) * γ) z.1.snd
        rw [hcomp]; rfl
  have _ : IsReduced DC.glued := subringGlue_isReduced DC
  have _ : IsIntegral DC.glued := smoothCurve_isIntegral (smoothHyperellipticCurve h2 g hg_mon hg_sep hg_deg)
  have _ : IsDominant (DC.ι ⟨false⟩) := subringGlue_ι_isDominant DC ⟨false⟩
  change (φ ^ (q ^ 1)).asHom = 𝟙 DC.glued
  refine ext_of_isDominant_of_isSeparated DC.str (by rw [hφ_over, Category.id_comp]) (DC.ι ⟨false⟩) ?_
  rw [pow_one, hpow_n q, Category.comp_id,
    hshift0 q (by rw [CharP.cast_eq_zero k q, zero_mul]),
    CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- On any `G₁`-fixed non-über-even vertex `Sum.inl s`, `compAut (wildToInertia σ)` has order
dividing `p` (so `m = 1` witnesses `φ ^ (p ^ 1) = 𝟙`!) because `a_σ = 1`, `b_σ = 1`, and
`CharP (residueAlgCl L) p` gives `p • γ_σ = 0`. -/
lemma clusterCompAut_wild_p_pow_eq_one {c : K} (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (σ : wildInertiaSubgroup p K L) (s : NonUberEvenCluster L f)
    (hv : (clusterDualGraph ϖ hϖ f hp hc heven heven_d S).actionV.smul (wildToInertia σ) (Sum.inl s) =
      Sum.inl s) :
    ((CategoryTheory.End.of
      ((clusterDualGraph ϖ hϖ f hp hc heven heven_d S).compAut (wildToInertia σ) (Sum.inl s) hv).hom) ^
      (p ^ 1)).asHom = 𝟙 _ := by
  let sp : ProperCluster L f := ⟨s.1, s.2.1, s.2.2.1⟩
  let γ := inertiaShiftGamma ϖ hϖ f (wildToInertia σ) sp
  have _ : CharP (residueAlgCl L) p :=
    charP_of_injective_algebraMap
      (algebraMap (IsLocalRing.ResidueField (normRingOfIntegers L)) (residueAlgCl L)).injective p
  let s_img : NonUberEvenCluster L f :=
    ⟨s.1.image (wildToInertia σ).1, (isCluster_image_galois_iff L f (wildToInertia σ).1).mpr s.2.1,
      by rw [Finset.card_image_of_injective _ (wildToInertia σ).1.injective]; exact s.2.2.1,
      fun h => s.2.2.2 ((isUberEven_image_galois_iff L f (wildToInertia σ).1).mp h)⟩
  have hhs_s : s_img = s :=
    Subtype.ext (congrArg (fun v : ClusterVertex L f => match v with | Sum.inl u => u.1 | Sum.inr (u, _) => u.1) hv)
  have hgen : ∀ (s' : NonUberEvenCluster L f) (_hs' : s' = s)
      (a₁ b₁ : (residueAlgCl L)ˣ) (_ha₁ : a₁ = 1) (_hb₁ : b₁ = 1)
      (hrel₁ : (compPoly ϖ hϖ f ⟨s'.1, s'.2.1, s'.2.2.1⟩).comp
        (Polynomial.C a₁.1 * Polynomial.X + Polynomial.C γ) =
        Polynomial.C (b₁.1 ^ 2) * compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
      (heq_v : (smoothHyperellipticCurve (resBar_two_ne_zero (L := L) hp)
          (compPoly ϖ hϖ f ⟨s'.1, s'.2.1, s'.2.2.1⟩)
          (compPoly_monic ϖ hϖ f ⟨s'.1, s'.2.1, s'.2.2.1⟩)
          (compPoly_separable ϖ hϖ f ⟨s'.1, s'.2.1, s'.2.2.1⟩)
          (compPoly_natDegree_pos ϖ hϖ f s')).toScheme =
        (smoothHyperellipticCurve (resBar_two_ne_zero (L := L) hp)
          (compPoly ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
          (compPoly_monic ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
          (compPoly_separable ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
          (compPoly_natDegree_pos ϖ hϖ f s)).toScheme),
      ((CategoryTheory.End.of
        ((smoothHyperellipticCurveIsoOfAffine (resBar_two_ne_zero (L := L) hp)
          (compPoly_monic ϖ hϖ f ⟨s'.1, s'.2.1, s'.2.2.1⟩)
          (compPoly_separable ϖ hϖ f ⟨s'.1, s'.2.1, s'.2.2.1⟩)
          (compPoly_natDegree_pos ϖ hϖ f s')
          (compPoly_monic ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
          (compPoly_separable ϖ hϖ f ⟨s.1, s.2.1, s.2.2.1⟩)
          (compPoly_natDegree_pos ϖ hϖ f s)
          a₁ γ b₁ hrel₁).hom ≫ eqToHom heq_v)) ^ (p ^ 1)).asHom = 𝟙 _ := by
    rintro s' rfl a₁ b₁ rfl rfl hrel₁ heq_v
    rw [eqToHom_refl, Category.comp_id]
    exact smoothHyperelliptic_translation_p_pow_eq_one p (resBar_two_ne_zero (L := L) hp)
      (compPoly_monic ϖ hϖ f ⟨s'.1, s'.2.1, s'.2.2.1⟩)
      (compPoly_separable ϖ hϖ f ⟨s'.1, s'.2.1, s'.2.2.1⟩)
      (compPoly_natDegree_pos ϖ hϖ f s') γ hrel₁
  dsimp only [clusterDualGraph, clusterCompIso]
  exact hgen s_img hhs_s
    (inertiaScaleA ϖ hϖ f (wildToInertia σ) sp) (inertiaScaleB ϖ hϖ f S (wildToInertia σ) sp)
    (inertiaScaleA_wild ϖ hϖ f σ sp) (inertiaScaleB_wild ϖ hϖ f S σ sp)
    (compPoly_comp_inertia ϖ hϖ f S heven_d (wildToInertia σ) sp)
    (congrArg (fun u : NonUberEvenCluster L f =>
      (smoothHyperellipticCurve (resBar_two_ne_zero (L := L) hp)
        (compPoly ϖ hϖ f ⟨u.1, u.2.1, u.2.2.1⟩)
        (compPoly_monic ϖ hϖ f ⟨u.1, u.2.1, u.2.2.1⟩)
        (compPoly_separable ϖ hϖ f ⟨u.1, u.2.1, u.2.2.1⟩)
        (compPoly_natDegree_pos ϖ hϖ f u)).toScheme) hhs_s)

end SpecialFibrePolynomials

end SimplyBranched.Conductors.DDMM
