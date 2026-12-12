/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.Deformation.Definitions
public import SimplyBranched.Deformation.SimplyBranchedHelpers
public import SimplyBranched.Deformation.SimplyBranchedOpen
public import SimplyBranched.Deformation.ExtLocal
public import SimplyBranched.Deformation.GoodLocusConormal
public import SimplyBranched.FixedSource.CurveFoundations
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.PowerSeries.Inverse
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
public import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Reduction
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.FittingIdeals
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentLocalization
public import StacksFrontier.Topology.Sheaves.RingedSpace.ModulePullbackStalkAdjunction

/-!
# Generic-fibre simple-branching descent and total ramification degree bound

1. Field-extension descent for `CurveCover.IsSimplyBranched` and Laurent series embeddings.
2. Ramification-degree counting criterion `isSimplyBranched_of_ramification_lower_bound`.
3. Global differential formula `finrank_cotangentSheaf_eq_totalRamificationDeg` and cartesian
   base change `pullbackCotangentIso_of_isPullback`.
4. Special-to-generic bound `totalRamificationDeg_genericGeomFibre_le`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

section FieldDescentAndGenericFibre

theorem powerSeries_map_injective {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (hφ : Function.Injective φ) : Function.Injective (PowerSeries.map φ) := fun a b h => by
  ext n; exact hφ (by rw [← PowerSeries.coeff_map (f := φ) n, ← PowerSeries.coeff_map (f := φ) n, h])

/-- Lift an injective field embedding `φ : K →+* L` to `LaurentSeries K →+* LaurentSeries L`. -/
def laurentSeriesMap {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (hφ : Function.Injective φ) : LaurentSeries K →+* LaurentSeries L :=
  IsFractionRing.lift (A := PowerSeries K) (K := LaurentSeries K)
    (g := (algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ))
    (show Function.Injective ((algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ)) from
      (IsFractionRing.injective (PowerSeries L) (LaurentSeries L)).comp (powerSeries_map_injective φ hφ))

theorem laurentSeriesMap_injective {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (hφ : Function.Injective φ) : Function.Injective (laurentSeriesMap φ hφ) :=
  RingHom.injective _

theorem laurentSeriesMap_comp_algebraMap {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (hφ : Function.Injective φ) :
    (laurentSeriesMap φ hφ).comp (algebraMap (PowerSeries K) (LaurentSeries K)) =
      (algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ) :=
  RingHom.ext fun f => IsFractionRing.lift_algebraMap (A := PowerSeries K) (K := LaurentSeries K)
    (g := (algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ))
    (show Function.Injective ((algebraMap (PowerSeries L) (LaurentSeries L)).comp (PowerSeries.map φ)) from
      (IsFractionRing.injective (PowerSeries L) (LaurentSeries L)).comp (powerSeries_map_injective φ hφ)) f

/-- Canonical embedding `LaurentSeries K →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K))`. -/
def laurentSeriesToAlgClosure (K : Type u) [Field K] :
    LaurentSeries K →+* AlgebraicClosure (LaurentSeries (AlgebraicClosure K)) :=
  (algebraMap (LaurentSeries (AlgebraicClosure K))
    (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))).comp
    (laurentSeriesMap (algebraMap K (AlgebraicClosure K)) (RingHom.injective _))

theorem laurentSeriesToAlgClosure_injective (K : Type u) [Field K] :
    Function.Injective (laurentSeriesToAlgClosure K) := RingHom.injective _

theorem charZero_of_ringHom_injective {R S : Type*} [Ring R] [Ring S] [CharZero R]
    (f : R →+* S) (hf : Function.Injective f) : CharZero S :=
  ⟨fun _ _ h => Nat.cast_injective <| hf <| by simpa using h⟩

theorem charZero_laurentSeries (K : Type u) [Field K] [CharZero K] : CharZero (LaurentSeries K) :=
  charZero_of_ringHom_injective ((algebraMap (PowerSeries K) (LaurentSeries K)).comp (PowerSeries.C (R := K)))
    ((IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp PowerSeries.C_injective)

theorem charZero_laurentSeriesAlgClosure (K : Type u) [Field K] [CharZero K] :
    CharZero (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) :=
  have _ : CharZero (AlgebraicClosure K) := charZero_of_ringHom_injective (algebraMap K (AlgebraicClosure K)) (RingHom.injective _)
  have _ : CharZero (LaurentSeries (AlgebraicClosure K)) := charZero_laurentSeries (AlgebraicClosure K)
  charZero_of_ringHom_injective (algebraMap (LaurentSeries (AlgebraicClosure K)) _) (RingHom.injective _)

theorem laurentSeries_baseSpec_comp (K : Type u) [Field K] :
    Spec.map (CommRingCat.ofHom (laurentSeriesToAlgClosure K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K))) =
      Spec.map (CommRingCat.ofHom ((laurentSeriesToAlgClosure K).comp (algebraMap (PowerSeries K) (LaurentSeries K)))) := by
  rw [← Spec.map_comp]; rfl

theorem fibre_comp_isSimplyBranched_iff {S : Scheme.{u}} {X D : RelativeSmoothCurve S}
    (cov : RelativeCurveCover S X D) {κ L : Type u} [Field κ] [Field L] [Algebra κ L] (q : Spec (.of κ) ⟶ S) :
    (cov.fibre q).IsSimplyBranched ↔ (cov.fibre (Spec.map (CommRingCat.ofHom (algebraMap κ L)) ≫ q)).IsSimplyBranched :=
  fibre_baseChange_isSimplyBranched_iff cov q

/-- Field-extension descent for the generic fibre of a formal deformation over `K[[t]]`. -/
theorem isSimplyBranched_laurentFibre_of_geom {K : Type u} [Field K] {C D : SmoothCurve K}
    {π : CurveCover K C D} (𝒟inf : DeformationOver π (powerSeriesAug K))
    (hgeom : (𝒟inf.cover.fibre (Spec.map (CommRingCat.ofHom
      ((laurentSeriesToAlgClosure K).comp (algebraMap (PowerSeries K) (LaurentSeries K)))))).IsSimplyBranched) :
    (𝒟inf.cover.fibre (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K))))).IsSimplyBranched := by
  let _ : Algebra (LaurentSeries K) (AlgebraicClosure (LaurentSeries (AlgebraicClosure K))) := (laurentSeriesToAlgClosure K).toAlgebra
  have hiff := fibre_comp_isSimplyBranched_iff 𝒟inf.cover (L := AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))
    (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K))))
  rw [show CommRingCat.ofHom (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries (AlgebraicClosure K)))) =
    CommRingCat.ofHom (laurentSeriesToAlgClosure K) from rfl, laurentSeries_baseSpec_comp K] at hiff
  exact hiff.mpr hgeom

end FieldDescentAndGenericFibre

section RamificationCountingCriterion

/-- Total ramification degree `∑_z (e_z - 1)` of a curve cover over an algebraically closed field of char 0. -/
def totalRamificationDeg {L : Type u} [Field L] [CharZero L] [IsAlgClosed L]
    {C' D' : SmoothCurve L} (π' : CurveCover L C' D') : ℕ :=
  ∑ z ∈ (ramificationSupportFinset π').attach,
    (ramificationIdxAt π' z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π' z.2) - 1)

/-- Over an algebraically closed field of characteristic `0`, the geometric-fibre ramification
multiplicity at the canonical closed geometric point agrees with `ramificationIdxAt`. -/
theorem ramificationIdx_canonical_eq_ramificationIdxAt {L : Type u} [Field L] [CharZero L]
    [IsAlgClosed L] {C' D' : SmoothCurve L} (π' : CurveCover L C' D')
    {a : C'.toScheme} (ha : a ≠ genericPoint C'.toScheme) :
    let hb := curveCover_map_ne_genericPoint π' ha
    ∀ a_pt : π'.fibrePts (canonicalClosedGeomPoint D' hb),
      (pullback.fst π'.toHom (canonicalClosedGeomPoint D' hb).toHom).base a_pt = a →
      π'.ramificationIdx (canonicalClosedGeomPoint D' hb) a_pt = ramificationIdxAt π' a ha :=
  (ramificationLocalData π' a ha).ramificationIdx_eq

/-- Unique preimage in `π'.fibrePts (canonicalClosedGeomPoint D' hb)` over `a` with `π' a = b`. -/
theorem unique_fibrePt_over_canonicalClosedGeomPoint {L : Type u} [Field L] [IsAlgClosed L]
    {C' D' : SmoothCurve L} (π' : CurveCover L C' D') {b : D'.toScheme} (hb : b ≠ genericPoint D'.toScheme)
    {a : C'.toScheme} (hab : π'.toHom.base a = b) :
    ∃! a_pt : π'.fibrePts (canonicalClosedGeomPoint D' hb),
      (pullback.fst π'.toHom (canonicalClosedGeomPoint D' hb).toHom).base a_pt = a := by
  let y₀ := canonicalClosedGeomPoint D' hb; obtain ⟨⟨e₀, hy₀_fac⟩, -⟩ := (canonicalClosedGeomPointHom D' hb).2
  let iso_spec : Spec (.of L) ≅ Spec (D'.toScheme.residueField b) :=
    { hom := Spec.map e₀.inv, inv := Spec.map e₀.hom
      hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id], inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id] }
  let q := D'.toScheme.fromSpecResidueField b
  have hpb_fib : IsPullback (pullback.snd π'.toHom y₀.toHom ≫ iso_spec.hom) (pullback.fst π'.toHom y₀.toHom) q π'.toHom :=
    (IsPullback.of_hasPullback π'.toHom y₀.toHom).flip.of_iso (Iso.refl _) iso_spec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by rw [Iso.refl_hom, Category.comp_id]; exact hy₀_fac) (by simp)
  let iso_fib := hpb_fib.isoPullback
  have hiso_fst : ∀ p : π'.fibrePts y₀, (pullback.snd q π'.toHom).base (iso_fib.hom.base p) = (pullback.fst π'.toHom y₀.toHom).base p := fun p => by
    change (iso_fib.hom ≫ pullback.snd q π'.toHom).base p = _; rw [hpb_fib.isoPullback_hom_snd]
  obtain ⟨z₀, hz₀, hz₀_uniq⟩ := (stalk_fibre_equiv_quot_maximalIdeal π'.toHom hab).1
  refine ⟨iso_fib.inv.base z₀, ?_, fun p hp => ?_⟩
  · have h1 := hiso_fst (iso_fib.inv.base z₀)
    have hinv : iso_fib.hom.base (iso_fib.inv.base z₀) = z₀ :=
      congrArg (fun g : Limits.pullback q π'.toHom ⟶ Limits.pullback q π'.toHom => g.base z₀) iso_fib.inv_hom_id
    rw [hinv, hz₀] at h1; exact h1.symm
  · have hhom : iso_fib.inv.base (iso_fib.hom.base p) = p :=
      congrArg (fun g : Limits.pullback π'.toHom y₀.toHom ⟶ Limits.pullback π'.toHom y₀.toHom => g.base p) iso_fib.hom_inv_id
    exact hhom.symm.trans (congrArg iso_fib.inv.base (hz₀_uniq _ ((hiso_fst p).trans hp)))

private theorem canonicalClosedGeomPoint_base {L : Type u} [Field L] [IsAlgClosed L]
    (D' : SmoothCurve L) {b : D'.toScheme} (hb : b ≠ genericPoint D'.toScheme)
    (u : Spec (.of (canonicalClosedGeomPoint D' hb).field)) : (canonicalClosedGeomPoint D' hb).toHom.base u = b := by
  obtain ⟨⟨e₀, he₀⟩, -⟩ := (canonicalClosedGeomPointHom D' hb).2
  let u' : Spec (.of L) := u; change (canonicalClosedGeomPointHom D' hb).1.base u' = b
  exact (congrArg (fun f : Spec (.of L) ⟶ D'.toScheme => f.base u') he₀).trans (by rw [Scheme.Hom.comp_base, TopCat.comp_app, Scheme.fromSpecResidueField_apply])

private theorem ramificationIdx_canonical_eq_of_base_eq {L : Type u} [Field L] [CharZero L]
    [IsAlgClosed L] {C' D' : SmoothCurve L} (π' : CurveCover L C' D')
    {b : D'.toScheme} (hb : b ≠ genericPoint D'.toScheme)
    (x : π'.fibrePts (canonicalClosedGeomPoint D' hb))
    {a : C'.toScheme} (ha : (pullback.fst π'.toHom (canonicalClosedGeomPoint D' hb).toHom).base x = a)
    (hab : π'.toHom.base a = b) (ha_ne : a ≠ genericPoint C'.toScheme) :
    π'.ramificationIdx (canonicalClosedGeomPoint D' hb) x = ramificationIdxAt π' a ha_ne := by
  subst hab; exact ramificationIdx_canonical_eq_ramificationIdxAt π' ha_ne x ha

private lemma ramificationIdxAt_congr {L : Type u} [Field L] [CharZero L] [IsAlgClosed L]
    {C' D' : SmoothCurve L} (π' : CurveCover L C' D') {x₁ x₂ : C'.toScheme}
    (h : x₁ = x₂) (h₁ : x₁ ≠ genericPoint C'.toScheme) (h₂ : x₂ ≠ genericPoint C'.toScheme) :
    ramificationIdxAt π' x₁ h₁ = ramificationIdxAt π' x₂ h₂ := by
  subst h; rfl

/-- **Ramification-degree counting criterion**: over an algebraically closed field `L` of char 0,
`Fintype.card ι` distinct ramified closed points with distinct branch images and `totalRamificationDeg π' ≤ Fintype.card ι`
imply `π'.IsSimplyBranched`. -/
theorem isSimplyBranched_of_ramification_lower_bound {L : Type u} [Field L] [CharZero L]
    [IsAlgClosed L] {C' D' : SmoothCurve L} (π' : CurveCover L C' D')
    {ι : Type*} [Fintype ι] (p : ι → C'.toScheme) (hp_inj : Function.Injective p)
    (hp_ne : ∀ i, p i ≠ genericPoint C'.toScheme) (hp_ram : ∀ i, 2 ≤ ramificationIdxAt π' (p i) (hp_ne i))
    (hp_branch_inj : Function.Injective fun i => π'.toHom.base (p i))
    (hle : totalRamificationDeg π' ≤ Fintype.card ι) : π'.IsSimplyBranched := by
  classical
  let S := ramificationSupportFinset π'
  let P : Finset {z : C'.toScheme // z ∈ S} := Finset.univ.image fun i => ⟨p i, (ramificationIdxAt_ge_two_iff π' (p i) (hp_ne i)).mpr (hp_ram i)⟩
  have hP_card : P.card = Fintype.card ι := by rw [Finset.card_image_of_injective _ fun _ _ h => hp_inj (congrArg Subtype.val h), Finset.card_univ]
  let f : {z : C'.toScheme // z ∈ S} → ℕ := fun z => ramificationIdxAt π' z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π' z.2) - 1
  have hf_ge1 : ∀ z, 1 ≤ f z := fun z => by dsimp only [f]; have := ramificationIdxAt_ge_two_of_mem π' z; omega
  have hP_le_sum : P.card ≤ ∑ z ∈ P, f z := by rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun z _ => hf_ge1 z
  have hsum_split : ∑ z ∈ S.attach, f z = (∑ z ∈ P, f z) + ∑ z ∈ S.attach \ P, f z := by rw [add_comm, Finset.sum_sdiff (fun z _ => Finset.mem_attach S z)]
  have hdiff_zero : ∑ z ∈ S.attach \ P, f z = 0 := by have : ∑ z ∈ S.attach, f z ≤ Fintype.card ι := hle; omega
  have hS_exhaust : ∀ x (hx : x ∈ S), ∃ i : ι, p i = x := fun x hx => by
    have hmem : (⟨x, hx⟩ : {z : C'.toScheme // z ∈ S}) ∈ P := by
      by_contra hnot; have := hf_ge1 ⟨x, hx⟩
      have := (Finset.sum_eq_zero_iff.mp hdiff_zero) ⟨x, hx⟩ (Finset.mem_sdiff.mpr ⟨Finset.mem_attach S _, hnot⟩); omega
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem; exact ⟨i, congrArg Subtype.val hi⟩
  have hram_eq2 : ∀ i : ι, ramificationIdxAt π' (p i) (hp_ne i) = 2 := fun i => by
    let zi : {z : C'.toScheme // z ∈ S} := ⟨p i, (ramificationIdxAt_ge_two_iff π' (p i) (hp_ne i)).mpr (hp_ram i)⟩
    have hzi_eq1 : f zi = 1 := by
      by_contra hne1
      have : P.card < ∑ z ∈ P, f z := by
        rw [Finset.card_eq_sum_ones]; exact Finset.sum_lt_sum (fun z _ => hf_ge1 z)
          ⟨zi, Finset.mem_image_of_mem _ (Finset.mem_univ i), Nat.lt_of_le_of_ne (hf_ge1 zi) (Ne.symm hne1)⟩
      have : ∑ z ∈ S.attach, f z ≤ Fintype.card ι := hle; omega
    have := hp_ram i; change ramificationIdxAt π' (p i) _ - 1 = 1 at hzi_eq1; omega
  refine ⟨curveCover_generic_etale π', fun y => ?_⟩
  let b := y.toHom.base (IsLocalRing.closedPoint y.field)
  by_cases hb_gen : b = genericPoint D'.toScheme
  · have hy_gen : IsGenericPoint (y.toHom (default : Spec (.of y.field))) Set.univ := by
      rw [show (default : Spec (.of y.field)) = IsLocalRing.closedPoint y.field from Subsingleton.elim _ _]
      change IsGenericPoint b Set.univ; rw [hb_gen]; exact genericPoint_spec D'.toScheme
    exact Or.inl (curveCover_generic_etale π' y hy_gen)
  · have hcanon := geomPoint_properties_eq_canonical π' hb_gen y rfl
    have h_map_b : ∀ x : π'.fibrePts (canonicalClosedGeomPoint D' hb_gen),
        π'.toHom.base ((pullback.fst π'.toHom (canonicalClosedGeomPoint D' hb_gen).toHom).base x) = b := fun x => by
      change (pullback.fst π'.toHom (canonicalClosedGeomPoint D' hb_gen).toHom ≫ π'.toHom).base x = b; rw [pullback.condition]
      exact canonicalClosedGeomPoint_base D' hb_gen ((pullback.snd π'.toHom (canonicalClosedGeomPoint D' hb_gen).toHom).base x)
    have h0 : π'.isEtaleAtGeomPoint (canonicalClosedGeomPoint D' hb_gen) ∨ π'.isSimplyBranchedAt (canonicalClosedGeomPoint D' hb_gen) := by
      by_cases hbr : ∃ i₀ : ι, π'.toHom.base (p i₀) = b
      · obtain ⟨i₀, hi₀⟩ := hbr; obtain ⟨x₀, hx₀, hx₀_uniq⟩ := unique_fibrePt_over_canonicalClosedGeomPoint π' hb_gen hi₀
        refine Or.inr ⟨⟨x₀, (ramificationIdx_canonical_eq_of_base_eq π' hb_gen x₀ hx₀ hi₀ (hp_ne i₀)).trans (hram_eq2 i₀), fun x hx => ?_⟩, fun x => ?_⟩
        · have ha_ne := curveCover_preimage_ne_genericPoint π' (by rw [h_map_b x]; exact hb_gen)
          have hram := ramificationIdx_canonical_eq_of_base_eq π' hb_gen x rfl (h_map_b x) ha_ne
          obtain ⟨i, hi⟩ := hS_exhaust _ ((ramificationIdxAt_ge_two_iff π' _ ha_ne).mpr (by omega))
          have hi_eq : i = i₀ := hp_branch_inj ((congrArg π'.toHom.base hi).trans ((h_map_b x).trans hi₀.symm))
          exact hx₀_uniq x (hi.symm.trans (congrArg p hi_eq))
        · have ha_ne := curveCover_preimage_ne_genericPoint π' (by rw [h_map_b x]; exact hb_gen)
          have hram := ramificationIdx_canonical_eq_of_base_eq π' hb_gen x rfl (h_map_b x) ha_ne
          by_cases ha_mem : (pullback.fst π'.toHom (canonicalClosedGeomPoint D' hb_gen).toHom).base x ∈ S
          · obtain ⟨i, hi⟩ := hS_exhaust _ ha_mem
            have := (ramificationIdxAt_congr π' hi (hp_ne i) ha_ne).symm.trans (hram_eq2 i); omega
          · have := lt_of_not_ge fun hge => ha_mem ((ramificationIdxAt_ge_two_iff π' _ ha_ne).mpr hge); have := ramificationIdxAt_ge_one π' _ ha_ne; omega
      · refine Or.inl fun x => ?_
        have ha_ne := curveCover_preimage_ne_genericPoint π' (by rw [h_map_b x]; exact hb_gen)
        have ha_nmem : (pullback.fst π'.toHom (canonicalClosedGeomPoint D' hb_gen).toHom).base x ∉ S := fun hm => by
          obtain ⟨i, hi⟩ := hS_exhaust _ hm; exact hbr ⟨i, by rw [hi, h_map_b x]⟩
        have := lt_of_not_ge fun hge => ha_nmem ((ramificationIdxAt_ge_two_iff π' _ ha_ne).mpr hge); have := ramificationIdxAt_ge_one π' _ ha_ne
        exact (ramificationIdx_canonical_eq_of_base_eq π' hb_gen x rfl (h_map_b x) ha_ne).trans (by omega)
    exact h0.elim (Or.inl ∘ hcanon.1.mpr) (Or.inr ∘ hcanon.2.mpr)

end RamificationCountingCriterion

section GlobalCotangentFinrankAndBaseChange

@[instance_reducible] def curveSectionOmegaAlgebra {k : Type u} [Field k] (C : SmoothCurve k) (U : C.toScheme.Opens) :
    Algebra k Γ(C.toScheme, U) := (schemeSectionScalarHom C.str (op U)).toAlgebra

@[instance_reducible] def curveSectionModule {k : Type u} [Field k] (C : SmoothCurve k) (U : C.toScheme.Opens)
    (M : C.toScheme.Modules) : Module k (M.val.obj (op U)) := Module.compHom _ (schemeSectionScalarHom C.str (op U))

theorem curveSection_isScalarTower {k : Type u} [Field k] (C : SmoothCurve k) (U : C.toScheme.Opens)
    (M : C.toScheme.Modules) :
    @IsScalarTower k Γ(C.toScheme, U) Γ(M, U)
      (curveSectionOmegaAlgebra C U).toSMul inferInstance (curveSectionModule C U M).toSMul := by
  let _ : Algebra k Γ(C.toScheme, U) := curveSectionOmegaAlgebra C U; let _ : Module k Γ(M, U) := curveSectionModule C U M
  exact ⟨fun c r m' => @mul_smul Γ(C.toScheme, U) Γ(M, U) _ _ (schemeSectionScalarHom C.str (op U) c) r m'⟩

theorem subsingleton_cotangentSections_of_disjoint {L : Type u} [Field L] [CharZero L] {C' D' : SmoothCurve L}
    (π' : CurveCover L C' D') (W : C'.toScheme.Opens) (hdisj : ∀ x ∈ W, x ∉ ramificationSupportFinset π') :
    Subsingleton ((curveCoverCotangentSheaf π').val.obj (op W)) :=
  ⟨fun s₁ s₂ => TopCat.Presheaf.section_ext ⟨(curveCoverCotangentSheaf π').val.presheaf, (curveCoverCotangentSheaf π').isSheaf⟩
    W s₁ s₂ fun x hx => @Subsingleton.elim _ (moduleOfDifferentials_stalk_subsingleton_of_notMem_ramification π' (hdisj x hx)) _ _⟩

private theorem isolatingChart_finrank {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {C' D' : SmoothCurve Ω} (π' : CurveCover Ω C' D') (z : {z : C'.toScheme // z ∈ ramificationSupportFinset π'}) :
    let F : C'.toScheme.Modules := curveCoverCotangentSheaf π'; let S := ramificationSupportFinset π'
    ∃ W : C'.toScheme.Opens, z.1 ∈ W ∧ (∀ w ∈ W, w ∈ S → w = z.1) ∧
      ∃ (_fin : @Module.Finite Ω (F.val.obj (op W)) _ _ (curveSectionModule C' W F)),
        @Module.finrank Ω (F.val.obj (op W)) _ _ (curveSectionModule C' W F) =
          ramificationIdxAt π' z.1 (ne_genericPoint_of_mem_ramificationSupportFinset π' z.2) - 1 := by
  classical
  let F : C'.toScheme.Modules := curveCoverCotangentSheaf π'; let S := ramificationSupportFinset π'
  let hz_ne := ne_genericPoint_of_mem_ramificationSupportFinset π' z.2
  let cov_rel : RelativeCurveCover (Spec (.of Ω)) C'.toRelativeSmoothCurve D'.toRelativeSmoothCurve :=
    { toHom := π'.toHom, «over» := π'.over, finite := π'.finite, flat := π'.flat, lfp := π'.lfp, deg := π'.deg, deg_pos := π'.deg_pos, finrank_eq := π'.finrank_eq }
  obtain ⟨U_S, V, W₀, hzW₀, hVU, hWV₀, _, hstdD₀, hstdW₀, -, -⟩ := exists_chart_ramificationIdeal_eq_span cov_rel z.1
  dsimp only [SmoothCurve.toRelativeSmoothCurve] at V W₀ hVU hWV₀ hstdD₀ hstdW₀
  have hUS_top : U_S.1 = ⊤ := Opens.ext (Set.eq_univ_of_forall fun u => (Subsingleton.elim u (D'.str.base (π'.toHom.base z.1))) ▸ hVU (hWV₀ hzW₀))
  have hS_erase_closed : IsClosed ((S.erase z.1 : Finset C'.toScheme) : Set C'.toScheme) := by
    have _ : Finite {w : C'.toScheme // w ∈ S ∧ w ≠ z.1} := Set.Finite.to_subtype (S.finite_toSet.subset fun _ h => h.1)
    rw [Finset.coe_erase, show (S : Set C'.toScheme) \ {z.1} = ⋃ w : {w : C'.toScheme // w ∈ S ∧ w ≠ z.1}, ({w.1} : Set C'.toScheme) by
      ext y; exact ⟨fun ⟨h1, h2⟩ => Set.mem_iUnion.mpr ⟨⟨y, h1, h2⟩, rfl⟩,
        fun hy => by obtain ⟨⟨w, hw1, hw2⟩, rfl⟩ := Set.mem_iUnion.mp hy; exact ⟨hw1, hw2⟩⟩]
    exact isClosed_iUnion_of_finite fun w => isClosed_singleton_of_ne_genericPoint C' (ne_genericPoint_of_mem_ramificationSupportFinset π' w.2.1)
  let U_avoid : C'.toScheme.Opens := ⟨((S.erase z.1 : Finset C'.toScheme) : Set C'.toScheme)ᶜ, hS_erase_closed.isOpen_compl⟩
  obtain ⟨t, ht_le, hzW⟩ := W₀.2.exists_basicOpen_le (V := U_avoid) ⟨z.1, by simp [U_avoid]⟩ hzW₀
  let W := C'.toScheme.basicOpen t; have hW_aff : IsAffineOpen W := W₀.2.basicOpen t; have hW_le_V : W ≤ π'.toHom ⁻¹ᵁ V.1 := (C'.toScheme.basicOpen_le t).trans hWV₀
  have hW_isol : ∀ w ∈ W, w ∈ S → w = z.1 := fun w hw hwS => by by_contra hne; exact ht_le hw (Finset.mem_erase.mpr ⟨hne, hwS⟩)
  let iso_US : Γ(Spec (.of Ω), ⊤) ≅ Γ(Spec (.of Ω), U_S.1) := (Spec (.of Ω)).presheaf.mapIso (eqToIso (congrArg op hUS_top.symm))
  have hiso : RingHom.IsStandardSmoothOfRelativeDimension 0 ((Scheme.ΓSpecIso (.of Ω)).inv ≫ iso_US.hom).hom :=
    RingHom.IsStandardSmoothOfRelativeDimension.equiv ((Scheme.ΓSpecIso (.of Ω)).symm ≪≫ iso_US).commRingCatIsoToRingEquiv
  have hstdV : RingHom.IsStandardSmoothOfRelativeDimension 1 ((Scheme.ΓSpecIso (.of Ω)).inv ≫ D'.str.appLE ⊤ V.1 le_top).hom := by
    rw [← Scheme.Hom.map_appLE D'.str hVU (eqToHom (congrArg op hUS_top.symm)), ← Category.assoc]
    exact (show (1 : ℕ) = 1 + 0 by rfl) ▸ hstdD₀.comp hiso
  have hW_top : W ≤ C'.str ⁻¹ᵁ ⊤ := by simp
  have hstdW : RingHom.IsStandardSmoothOfRelativeDimension 1 ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C'.str.appLE ⊤ W hW_top).hom := by
    let _ := Scheme.algebra_section_section_basicOpen t; have _ : IsLocalization.Away t Γ(C'.toScheme, W) := W₀.2.isLocalization_basicOpen t
    have hW₀U : W₀.1 ≤ C'.str ⁻¹ᵁ U_S.1 := fun x hx => by change C'.str.base x ∈ U_S.1; rw [← π'.over]; exact hVU (hWV₀ hx)
    have hW_eq : (Scheme.ΓSpecIso (.of Ω)).inv ≫ C'.str.appLE ⊤ W hW_top = ((Scheme.ΓSpecIso (.of Ω)).inv ≫ iso_US.hom) ≫
        C'.str.appLE U_S.1 W₀.1 hW₀U ≫ C'.toScheme.presheaf.map (homOfLE (C'.toScheme.basicOpen_le t)).op := by
      dsimp only [iso_US, Functor.mapIso_hom, eqToIso.hom]
      rw [Category.assoc, ← Category.assoc ((Spec (.of Ω)).presheaf.map _), Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    rw [hW_eq, CommRingCat.hom_comp, CommRingCat.hom_comp]
    exact (show (1 : ℕ) = 0 + (1 + 0) by rfl) ▸ (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway t).comp (hstdW₀.comp hiso)
  obtain ⟨m_z, _, _, _, _, _, _, ⟨eQuot⟩, hm_ideal⟩ := chart_shortExact_jShriek π' V.2 hW_aff hW_le_V ⟨z.1, hzW⟩ hstdV hstdW
  let B_C := Γ(C'.toScheme, W); let B_D := Γ(D'.toScheme, V.1); let R_C := C'.toScheme.presheaf.stalk z.1; let R_D := D'.toScheme.presheaf.stalk (π'.toHom.base z.1)
  let _ : Algebra Ω B_C := curveSectionOmegaAlgebra C' W; let _ : Algebra B_D B_C := Stacks.Smooth.algebraAppLE π'.toHom hW_le_V
  let _ : Module Ω Γ(F, W) := curveSectionModule C' W F
  let _ : Module Ω Γ(Stacks.Smooth.cotangentSheaf π'.toHom, W) := curveSectionModule C' W (Stacks.Smooth.cotangentSheaf π'.toHom)
  have _ : @IsScalarTower Ω B_C Γ(F, W) (curveSectionOmegaAlgebra C' W).toSMul inferInstance (curveSectionModule C' W F).toSMul :=
    curveSection_isScalarTower C' W F
  have _ := curveSection_isScalarTower C' W (Stacks.Smooth.cotangentSheaf π'.toHom)
  let eSecΓ : Γ(F, W) ≃ₗ[Ω] (B_C ⧸ Ideal.span {m_z}) := (((cotangentSheafSectionsEquiv π'.toHom V.2 hW_aff hW_le_V).trans eQuot).restrictScalars Ω)
  let _ : Module Ω (F.val.obj (op W)) := curveSectionModule C' W F; let eSec : F.val.obj (op W) ≃ₗ[Ω] (B_C ⧸ Ideal.span {m_z}) := eSecΓ
  let p_z := hW_aff.primeIdealOf ⟨z.1, hzW⟩
  have hpz_max : p_z.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal, show ({p_z} : Set (PrimeSpectrum B_C)) = hW_aff.fromSpec ⁻¹' ({z.1} : Set C'.toScheme) by
      ext q; simp only [Set.mem_singleton_iff]
      exact ⟨fun hq => hq ▸ hW_aff.fromSpec_primeIdealOf ⟨z.1, hzW⟩, fun hq => hW_aff.fromSpec.isOpenEmbedding.injective (hq.trans (hW_aff.fromSpec_primeIdealOf ⟨z.1, hzW⟩).symm)⟩]
    exact (isClosed_singleton_of_ne_genericPoint C' hz_ne).preimage hW_aff.fromSpec.continuous
  have hm_unique : ∀ q : Ideal B_C, q.IsPrime → m_z ∈ q → q = p_z.asIdeal := fun q hq hmq => by
    let pq : PrimeSpectrum B_C := ⟨q, hq⟩; let w := hW_aff.fromSpec pq
    have hwW : w ∈ W := by have hm : w ∈ hW_aff.fromSpec.opensRange := ⟨pq, rfl⟩; rwa [hW_aff.opensRange_fromSpec] at hm
    have hw_sup : w ∈ (ramificationIdealOfHom π'.toHom).supportSet := by
      rw [(ramificationIdealOfHom π'.toHom).mem_supportSet_iff_of_mem (U := ⟨W, hW_aff⟩) hwW, hm_ideal, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
      intro a ha hmem; rw [Set.mem_singleton_iff.mp ha] at hmem; change pq ∈ hW_aff.fromSpec ⁻¹ᵁ C'.toScheme.basicOpen m_z at hmem; rw [hW_aff.fromSpec_preimage_basicOpen] at hmem; exact hmem hmq
    exact congrArg PrimeSpectrum.asIdeal (hW_aff.fromSpec.isOpenEmbedding.injective ((hW_isol w hwW ((mem_ramificationSupportFinset_iff π').mpr hw_sup)).trans (hW_aff.fromSpec_primeIdealOf ⟨z.1, hzW⟩).symm))
  let _ : Algebra Ω R_C := smoothCurveStalkAlgebra C' z.1; let _ : Algebra Ω R_D := smoothCurveStalkAlgebra D' (π'.toHom.base z.1)
  let _ : Algebra B_C R_C := C'.toScheme.presheaf.algebra_section_stalk ⟨z.1, hzW⟩; let _ : Algebra B_D R_D := D'.toScheme.presheaf.algebra_section_stalk ⟨π'.toHom.base z.1, hW_le_V hzW⟩
  let _ : Algebra R_D R_C := schemeStalkAlgebra π'.toHom z.1; let _ : Algebra B_D R_C := (algebraMap R_D R_C |>.comp (algebraMap B_D R_D)).toAlgebra
  have _ : IsScalarTower Ω B_C R_C := IsScalarTower.of_algebraMap_eq fun c => by
    change ((Scheme.ΓSpecIso (.of Ω)).inv ≫ C'.str.appLE ⊤ ⊤ le_top ≫ C'.toScheme.presheaf.Γgerm z.1).hom c =
      (C'.toScheme.presheaf.germ W z.1 hzW).hom ((schemeSectionScalarHom C'.str (op W)) c); exact smoothCurve_appLE_top_germ C' hzW c
  have _ : IsScalarTower Ω R_D R_C := smoothCurve_stalk_isScalarTower π' z.1; have _ : IsScalarTower B_D R_D R_C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower B_D B_C R_C := IsScalarTower.of_algebraMap_eq fun b => (appLE_germ_apply π'.toHom V.1 W hW_le_V z.1 hzW b).symm
  have _ : IsDiscreteValuationRing R_D := isDiscreteValuationRing_stalk_of_ne_genericPoint D' (curveCover_map_ne_genericPoint π' hz_ne)
  have _ : IsDiscreteValuationRing R_C := isDiscreteValuationRing_stalk_of_ne_genericPoint C' hz_ne
  have _ : IsLocalization.AtPrime R_C p_z.asIdeal := hW_aff.isLocalization_stalk ⟨z.1, hzW⟩
  let pD := (V.2.primeIdealOf ⟨π'.toHom.base z.1, hW_le_V hzW⟩).asIdeal.primeCompl; have _ : IsLocalization pD R_D := V.2.isLocalization_stalk ⟨π'.toHom.base z.1, hW_le_V hzW⟩
  obtain ⟨u_y, hu_y⟩ := IsDiscreteValuationRing.exists_irreducible R_D; obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R_C
  obtain ⟨_, hute⟩ := associated_pow_ramificationIdxAt π' hz_ne hu_y hϖ
  obtain ⟨e_KC⟩ := smoothCurve_stalk_kaehlerEquivSelf C' z.1; obtain ⟨e_KD⟩ := smoothCurve_stalk_kaehlerEquivSelf D' (π'.toHom.base z.1)
  obtain ⟨-, ⟨ePS⟩⟩ := lemma_2_5_local_span pD p_z.asIdeal.primeCompl (smoothCurve_residueFieldBijective_of_stalkAlgebra C' hz_ne)
    (smoothCurve_residueFieldBijective_of_stalkAlgebra D' (curveCover_map_ne_genericPoint π' hz_ne)) e_KC e_KD hϖ hu_y (ramificationIdxAt_ge_one π' z.1 hz_ne) hute m_z eQuot
  let eTotal := (eSec.trans (quotAlgEquivOfUniquePrime p_z.asIdeal m_z hm_unique).toLinearEquiv).trans ePS.toLinearEquiv
  have hresPS : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap Ω (PowerSeries Ω))) := fun x => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x; refine ⟨IsLocalRing.residue Ω (PowerSeries.constantCoeff r), ?_⟩
    rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker, map_sub]; simp
  have hfin_PS := finrank_quot_pow_uniformizer_eq (Ω := Ω) (R := PowerSeries Ω) PowerSeries.X_prime.irreducible hresPS (ramificationIdxAt π' z.1 hz_ne - 1)
  have hge2 := ramificationIdxAt_ge_two_of_mem π' z; have hpos : 0 < ramificationIdxAt π' z.1 hz_ne - 1 := by omega
  have _ : Module.Finite Ω (PowerSeries Ω ⧸ Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ (ramificationIdxAt π' z.1 hz_ne - 1)}) := Module.finite_of_finrank_pos (hfin_PS.symm ▸ hpos)
  exact ⟨W, hzW, hW_isol, Module.Finite.equiv eTotal.symm, eTotal.finrank_eq.trans hfin_PS⟩

/-- Over an algebraically closed field `Ω` of char `0`, `Module.finrank Ω Γ(curveCoverCotangentSheaf π', ⊤)` equals `totalRamificationDeg π'`. -/
theorem finrank_cotangentSheaf_eq_totalRamificationDeg {Ω : Type u} [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] {C' D' : SmoothCurve Ω} (π' : CurveCover Ω C' D') :
    let F : C'.toScheme.Modules := curveCoverCotangentSheaf π'
    @Module.finrank Ω (F.val.obj (op ⊤)) _ _ (curveSectionModule C' ⊤ F) = totalRamificationDeg π' := by
  intro F; let S := ramificationSupportFinset π'
  let F_ab : TopCat.Sheaf Ab.{u} C'.toScheme := ⟨F.val.presheaf, F.isSheaf⟩
  let ch := fun z : {z : C'.toScheme // z ∈ S} => Classical.choose (isolatingChart_finrank π' z)
  have hch_spec := fun z => Classical.choose_spec (isolatingChart_finrank π' z)
  have hS_closed : IsClosed (S : Set C'.toScheme) := by
    rw [show (S : Set C'.toScheme) = ⋃ z : {z : C'.toScheme // z ∈ S}, ({z.1} : Set C'.toScheme) by ext y; simp]
    exact isClosed_iUnion_of_finite fun z => isClosed_singleton_of_ne_genericPoint C' (ne_genericPoint_of_mem_ramificationSupportFinset π' z.2)
  let U₀ : C'.toScheme.Opens := ⟨(S : Set C'.toScheme)ᶜ, hS_closed.isOpen_compl⟩
  let Ucov : Option {z : C'.toScheme // z ∈ S} → C'.toScheme.Opens := fun o => Option.elim o U₀ ch
  have hcov : (⊤ : C'.toScheme.Opens) ≤ iSup Ucov := fun x _ => by
    rw [Opens.mem_iSup]; by_cases hx : x ∈ S; exact ⟨some ⟨x, hx⟩, (hch_spec ⟨x, hx⟩).1⟩; exact ⟨none, hx⟩
  have hdisj : ∀ i j, i ≠ j → Subsingleton (F.val.obj (op (Ucov i ⊓ Ucov j))) := fun i j hij =>
    subsingleton_cotangentSections_of_disjoint π' _ fun x hx hxS => by
      rcases i with _ | zi <;> rcases j with _ | zj
      · exact hij rfl
      · exact hx.1 hxS
      · exact hx.2 hxS
      · exact hij (congrArg some (Subtype.ext ((hch_spec zi).2.1 x hx.1 hxS |>.symm.trans ((hch_spec zj).2.1 x hx.2 hxS))))
  let _ : Module Ω (F.val.obj (op ⊤)) := curveSectionModule C' ⊤ F; let _ : ∀ z, Module Ω (F.val.obj (op (ch z))) := fun z => curveSectionModule C' (ch z) F
  let res : F.val.obj (op ⊤) →ₗ[Ω] ∀ z, F.val.obj (op (ch z)) :=
    { toFun := fun s z => F.val.presheaf.map (homOfLE le_top).op s, map_add' := fun _ _ => by ext z; exact map_add _ _ _
      map_smul' := fun c s => by
        ext z; change (F.val.map (homOfLE le_top).op) (schemeSectionScalarHom C'.str (op ⊤) c • s) = _
        rw [F.val.map_smul]; exact congrArg (· • _) (schemeSectionScalarHom_res C'.str (homOfLE le_top).op c) }
  have hres_bij : Function.Bijective res := by
    refine ⟨fun s₁ s₂ h => TopCat.Sheaf.eq_of_locally_eq' F_ab Ucov ⊤ (fun _ => homOfLE le_top) hcov s₁ s₂ ?_, fun f => ?_⟩
    · rintro (_ | z)
      · exact @Subsingleton.elim _ (subsingleton_cotangentSections_of_disjoint π' U₀ fun _ hx => hx) _ _
      · exact congrFun h z
    · obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' F_ab Ucov ⊤ (fun _ => homOfLE le_top) hcov (Option.rec 0 f) fun i j => by
        by_cases hij : i = j
        · subst hij; rw [show (Opens.infLELeft (Ucov i) (Ucov i)).op = (Opens.infLERight (Ucov i) (Ucov i)).op from Subsingleton.elim _ _]
        · exact @Subsingleton.elim _ (hdisj i j hij) _ _
      exact ⟨s, funext fun z => hs (some z)⟩
  rw [(LinearEquiv.ofBijective res hres_bij).finrank_eq, @Module.finrank_pi_fintype Ω _ _ _ _ _ _ _ (fun _ => Module.Free.of_divisionRing _ _) (fun z => (hch_spec z).2.2.choose)]
  exact Finset.sum_congr rfl fun z _ => (hch_spec z).2.2.choose_spec

private def kaehlerLocalizationEquiv {A C A_p C_p : Type u} [CommRing A] [CommRing C]
    [CommRing A_p] [CommRing C_p] [Algebra A C] [Algebra A A_p] [Algebra C C_p]
    [Algebra A C_p] [Algebra A_p C_p] [IsScalarTower A C C_p] [IsScalarTower A A_p C_p]
    (p_A : Submonoid A) [IsLocalization p_A A_p] (p_C : Submonoid C) [IsLocalization p_C C_p] :
    (C_p ⊗[C] Ω[C ⁄ A]) ≃ₗ[C_p] Ω[C_p ⁄ A_p] := by
  let N := C_p ⊗[C] Ω[C ⁄ A]
  have _ : IsScalarTower A_p C_p N := inferInstance
  have _ : IsScalarTower C C_p N := inferInstance; have _ : IsScalarTower A C_p N := inferInstance
  have _ : IsScalarTower A C N := IsScalarTower.of_algebraMap_smul fun a x => by
    rw [← algebraMap_smul C_p (algebraMap A C a) x, ← IsScalarTower.algebraMap_apply A C C_p, algebraMap_smul C_p a x]
  let δ₀ : Derivation A C N :=
    { toFun := fun c => (1 : C_p) ⊗ₜ[C] KaehlerDifferential.D A C c
      map_add' := fun _ _ => by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun a x => by
        rw [Algebra.smul_def, Derivation.leibniz, (KaehlerDifferential.D A C).map_algebraMap, smul_zero, add_zero, TensorProduct.tmul_smul, algebraMap_smul C a]; rfl
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by change (1 : C_p) ⊗ₜ[C] KaehlerDifferential.D A C (x * y) = x • ((1 : C_p) ⊗ₜ[C] KaehlerDifferential.D A C y) + y • ((1 : C_p) ⊗ₜ[C] KaehlerDifferential.D A C x); rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul] }
  let δ_ext := Stacks.Smooth.derivationLocalizationLift C_p p_C δ₀
  have hδ_vanish : ∀ r : A_p, δ_ext (algebraMap A_p C_p r) = 0 := fun r => by
    obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj p_A r
    have hmul : algebraMap A C_p (t : A) • δ_ext (algebraMap A_p C_p r) + algebraMap A_p C_p r • δ_ext (algebraMap A C_p (t : A)) = δ_ext (algebraMap A C_p a) := by
      have hm := δ_ext.leibniz (algebraMap A_p C_p r) (algebraMap A_p C_p (algebraMap A A_p (t : A)))
      rw [← map_mul, ht, ← IsScalarTower.algebraMap_apply A A_p C_p, ← IsScalarTower.algebraMap_apply A A_p C_p] at hm; rw [add_comm, ← hm]
    rw [δ_ext.map_algebraMap, δ_ext.map_algebraMap, smul_zero, add_zero] at hmul
    have ht_unit : IsUnit (algebraMap A C_p (t : A)) := by rw [IsScalarTower.algebraMap_apply A A_p C_p]; exact (IsLocalization.map_units A_p t).map (algebraMap A_p C_p)
    have hl := congrArg (fun z : N => ((ht_unit.unit⁻¹ : C_pˣ) : C_p) • z) hmul; rwa [smul_smul, ht_unit.val_inv_mul, one_smul, smul_zero] at hl
  let δ_Ap : Derivation A_p C_p N :=
    { toFun := δ_ext, map_add' := δ_ext.map_add, map_one_eq_zero' := δ_ext.map_one_eq_zero
      map_smul' := fun r x => by rw [Algebra.smul_def, δ_ext.leibniz, hδ_vanish r, smul_zero, add_zero, algebraMap_smul C_p r]; rfl, leibniz' := δ_ext.leibniz }
  let toFun : N →ₗ[C_p] Ω[C_p ⁄ A_p] := (KaehlerDifferential.map A A_p C C_p).liftBaseChange C_p; let invFun : Ω[C_p ⁄ A_p] →ₗ[C_p] N := δ_Ap.liftKaehlerDifferential
  have hinv_alg : ∀ c : C, invFun (KaehlerDifferential.D A_p C_p (algebraMap C C_p c)) = (1 : C_p) ⊗ₜ[C] KaehlerDifferential.D A C c := fun c =>
    (Derivation.liftKaehlerDifferential_comp_D δ_Ap (algebraMap C C_p c)).trans (Stacks.Smooth.derivationLocalizationLift_apply C_p p_C δ₀ c)
  refine LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext fun ω => ?_) (TensorProduct.AlgebraTensorModule.ext fun c' ω => ?_)
  · change toFun (invFun ω) = ω
    refine Submodule.span_induction (p := fun ω _ => toFun (invFun ω) = ω) ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
      (fun _ _ _ h₁ => by rw [map_smul, map_smul, h₁]) (by rw [KaehlerDifferential.span_range_derivation A_p C_p]; exact Submodule.mem_top)
    rintro _ ⟨y, rfl⟩; exact sub_eq_zero.mp <| Stacks.Smooth.eq_zero_of_leibniz_of_apply_algebraMap_eq_zero C_p p_C
      (fun z => toFun (invFun (KaehlerDifferential.D A_p C_p z)) - KaehlerDifferential.D A_p C_p z)
      (fun _ _ => by rw [Derivation.leibniz, map_add, map_smul, map_smul, map_add, map_smul, map_smul]; module)
      (fun c => by rw [hinv_alg c, sub_eq_zero, LinearMap.liftBaseChange_tmul, one_smul]; exact KaehlerDifferential.map_D A A_p C C_p c) y
  · change invFun (toFun (c' ⊗ₜ[C] ω)) = c' ⊗ₜ[C] ω
    have hω : ω ∈ Submodule.span C (Set.range (KaehlerDifferential.D A C)) := by rw [KaehlerDifferential.span_range_derivation A C]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun ω _ => invFun (toFun (c' ⊗ₜ[C] ω)) = c' ⊗ₜ[C] ω) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂])
      (fun r _ _ h₁ => by rw [TensorProduct.tmul_smul, ← algebraMap_smul C_p r, map_smul, map_smul, h₁]) hω
    rintro _ ⟨c, rfl⟩; rw [← mul_one c', ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1; rw [LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]; exact hinv_alg c

private theorem kaehlerLocalizationEquiv_tmul_D {A C A_p C_p : Type u} [CommRing A] [CommRing C] [CommRing A_p] [CommRing C_p]
    [Algebra A C] [Algebra A A_p] [Algebra C C_p] [Algebra A C_p] [Algebra A_p C_p] [IsScalarTower A C C_p] [IsScalarTower A A_p C_p]
    (p_A : Submonoid A) [IsLocalization p_A A_p] (p_C : Submonoid C) [IsLocalization p_C C_p] (c : C) :
    kaehlerLocalizationEquiv p_A p_C ((1 : C_p) ⊗ₜ[C] KaehlerDifferential.D A C c) = KaehlerDifferential.D A_p C_p (algebraMap C C_p c) := by
  dsimp only [kaehlerLocalizationEquiv]; rw [LinearEquiv.coe_ofLinearMap, LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

@[instance_reducible] private def presheafStalkModule (X : Scheme.{u}) (x : X) (M : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) :
    Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) := inferInstance

private def stalkPresheafToSchemeEquiv (X : Scheme.{u}) (x : X)
    (G : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :
    @LinearEquiv (X.presheaf.stalk x) (X.presheaf.stalk x) _ _ (RingHom.id _) (RingHom.id _) _ _
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.val.presheaf x) (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.val.presheaf x)
      _ _ (presheafStalkModule X x G.val) (stalkObjSchemeModule X x G) :=
  @LinearEquiv.mk (X.presheaf.stalk x) (X.presheaf.stalk x) _ _ (RingHom.id _) (RingHom.id _) _ _
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.val.presheaf x) (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.val.presheaf x)
    _ _ (presheafStalkModule X x G.val) (stalkObjSchemeModule X x G)
    (@LinearMap.mk _ _ _ _ (RingHom.id _) _ _ _ _ (presheafStalkModule X x G.val) (stalkObjSchemeModule X x G) ⟨id, fun _ _ => rfl⟩ fun r m => by
      let mod_pb := presheafStalkModule X x G.val; let _ : Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.val.presheaf x) := mod_pb
      obtain ⟨U₁, hU₁, r₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r; obtain ⟨U₂, hU₂, m₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf m
      rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE inf_le_left) x ⟨hU₁, hU₂⟩ r₀,
        ← TopCat.Presheaf.germ_res_apply G.val.presheaf (homOfLE inf_le_right) x ⟨hU₁, hU₂⟩ m₀]
      change @HSMul.hSMul _ _ _ (@instHSMul _ _ mod_pb.toSMul)
          ((X.presheaf.germ (U₁ ⊓ U₂) x ⟨hU₁, hU₂⟩).hom _) ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) G.val.presheaf (U₁ ⊓ U₂) x ⟨hU₁, hU₂⟩).hom _) =
        @HSMul.hSMul _ _ _ (@instHSMul _ _ (stalkObjSchemeModule X x G).toSMul)
          ((X.presheaf.germ (U₁ ⊓ U₂) x ⟨hU₁, hU₂⟩).hom _) ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) G.val.presheaf (U₁ ⊓ U₂) x ⟨hU₁, hU₂⟩).hom _)
      exact (PresheafOfModules.germ_smul (R := X.presheaf) (G.val : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat))
          x (U₁ ⊓ U₂) ⟨hU₁, hU₂⟩ _ _).symm.trans (stalkObjSchemeModule_smul X x G (U₁ ⊓ U₂) ⟨hU₁, hU₂⟩ _ _).symm) id (fun _ => rfl) (fun _ => rfl)

private theorem appLE_eq_of_hom_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by subst h; rfl

private theorem kaehlerStalkPullbackBijective
    {A B C D_r R_D R_D' R_X R_X' : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D_r]
    [CommRing R_D] [CommRing R_D'] [CommRing R_X] [CommRing R_X']
    [Algebra A B] [Algebra A C] [Algebra C D_r] [Algebra B D_r] [Algebra A D_r]
    [IsScalarTower A B D_r] [IsScalarTower A C D_r] (hpo : Algebra.IsPushout A B C D_r)
    [Algebra A R_D] [Algebra B R_D'] [Algebra C R_X] [Algebra D_r R_X']
    [Algebra R_D R_X] [Algebra R_D' R_X'] [Algebra R_X R_X'] [Algebra R_D R_D']
    [Algebra R_D R_X'] [IsScalarTower R_D R_X R_X'] [IsScalarTower R_D R_D' R_X']
    [Algebra A R_X] [Algebra B R_X'] [Algebra C R_X']
    [IsScalarTower A R_D R_X] [IsScalarTower B R_D' R_X'] [IsScalarTower C R_X R_X']
    [IsScalarTower A C R_X] [IsScalarTower B D_r R_X'] [IsScalarTower C D_r R_X']
    (p_D : Submonoid A) [IsLocalization p_D R_D]
    (p_D' : Submonoid B) [IsLocalization p_D' R_D']
    (p_X : Submonoid C) [IsLocalization p_X R_X]
    (p_X' : Submonoid D_r) [IsLocalization p_X' R_X']
    (φ : (R_X' ⊗[R_X] Ω[R_X ⁄ R_D]) →ₗ[R_X'] Ω[R_X' ⁄ R_D'])
    (hφ : ∀ c : C, φ ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X (algebraMap C R_X c)) =
      KaehlerDifferential.D R_D' R_X' (algebraMap R_X R_X' (algebraMap C R_X c))) :
    Function.Bijective φ := by
  have _ := hpo
  let eCX := kaehlerLocalizationEquiv p_D p_X (A := A) (C := C) (A_p := R_D) (C_p := R_X)
  let eDX' := kaehlerLocalizationEquiv p_D' p_X' (A := B) (C := D_r) (A_p := R_D') (C_p := R_X')
  let ψ : (R_X' ⊗[R_X] Ω[R_X ⁄ R_D]) ≃ₗ[R_X'] Ω[R_X' ⁄ R_D'] :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_X' R_X') eCX.symm).trans <|
    (TensorProduct.AlgebraTensorModule.cancelBaseChange C R_X R_X' R_X' Ω[C ⁄ A]).trans <|
    (TensorProduct.AlgebraTensorModule.cancelBaseChange C D_r R_X' R_X' Ω[C ⁄ A]).symm.trans <|
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_X' R_X') (KaehlerDifferential.tensorKaehlerEquiv A B C D_r)).trans eDX'
  have hψ_eq : φ = ψ.toLinearMap := TensorProduct.AlgebraTensorModule.ext fun r' ω => by
    have hω : ω ∈ Submodule.span R_X (Set.range (KaehlerDifferential.D R_D R_X)) := by rw [KaehlerDifferential.span_range_derivation R_D R_X]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun ω _ => φ (r' ⊗ₜ[R_X] ω) = ψ (r' ⊗ₜ[R_X] ω))
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂])
      (fun r _ _ h₁ => by rw [TensorProduct.tmul_smul, ← algebraMap_smul R_X' r, map_smul, map_smul, h₁])
      hω
    rintro _ ⟨a, rfl⟩; rw [← mul_one r', ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]; congr 1
    have ha_diff : ∀ b : C, φ ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X (algebraMap C R_X b)) =
        ψ ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X (algebraMap C R_X b)) := fun b => by
      have hc1 : eCX.symm (KaehlerDifferential.D R_D R_X (algebraMap C R_X b)) = (1 : R_X) ⊗ₜ[C] KaehlerDifferential.D A C b :=
        eCX.symm_apply_eq.mpr (kaehlerLocalizationEquiv_tmul_D p_D p_X b).symm
      have h1 : ψ ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X (algebraMap C R_X b)) =
          KaehlerDifferential.D R_D' R_X' (algebraMap R_X R_X' (algebraMap C R_X b)) := by
        dsimp only [ψ]
        rw [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, hc1,
          LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
        simp [eDX', kaehlerLocalizationEquiv_tmul_D, KaehlerDifferential.tensorKaehlerEquiv_tmul_D,
          ← IsScalarTower.algebraMap_apply C D_r R_X', ← IsScalarTower.algebraMap_apply C R_X R_X']
      exact (hφ b).trans h1.symm
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj p_X a
    have hs_unit : IsUnit (algebraMap R_X R_X' (algebraMap C R_X (s : C))) := (IsLocalization.map_units R_X s).map (algebraMap R_X R_X')
    have hmul : algebraMap R_X R_X' (algebraMap C R_X (s : C)) • φ ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X a) +
        algebraMap R_X R_X' a • φ ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X (algebraMap C R_X (s : C))) =
      algebraMap R_X R_X' (algebraMap C R_X (s : C)) • ψ ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X a) +
        algebraMap R_X R_X' a • ψ ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X (algebraMap C R_X (s : C))) := by
      have hleib := (KaehlerDifferential.D R_D R_X).leibniz a (algebraMap C R_X (s : C)); rw [hs] at hleib
      have hl := congrArg (fun ω => φ ((1 : R_X') ⊗ₜ[R_X] ω)) hleib; have hr := congrArg (fun ω => ψ ((1 : R_X') ⊗ₜ[R_X] ω)) hleib
      rw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← algebraMap_smul R_X' a, ← algebraMap_smul R_X' (algebraMap C R_X (s : C)), map_smul, map_smul] at hl hr
      rw [add_comm, ← hl, add_comm, ← hr, ha_diff b]
    rw [ha_diff (s : C)] at hmul
    have hl := congrArg (fun z : Ω[R_X' ⁄ R_D'] => ((hs_unit.unit⁻¹ : R_X'ˣ) : R_X') • z) (add_right_cancel hmul)
    rwa [smul_smul, smul_smul, hs_unit.val_inv_mul, one_smul, one_smul] at hl
  have hfn : (φ : _ → _) = ψ := congrArg DFunLike.coe hψ_eq; exact hfn.symm ▸ ψ.bijective

/-- For any cartesian square `H : IsPullback pX f' f pD`, pulling back `cotangentSheaf f` along `pX` yields `cotangentSheaf f'`. -/
theorem pullbackCotangentIso_of_isPullback {X X' D D' : Scheme.{u}} {pX : X' ⟶ X} {f' : X' ⟶ D'} {f : X ⟶ D} {pD : D' ⟶ D}
    (H : IsPullback pX f' f pD) :
    Nonempty ((Scheme.Modules.pullback pX).obj (Stacks.Smooth.cotangentSheaf f) ≅ Stacks.Smooth.cotangentSheaf f') := by
  let c : (Scheme.Modules.pullback pX).obj (Stacks.Smooth.cotangentSheaf f) ⟶ Stacks.Smooth.cotangentSheaf f' :=
    Stacks.Sheaves.RingedSpaceDifferentials.differentialMap pX.toLRSHom.toShHom f.toLRSHom.toShHom
      f'.toLRSHom.toShHom pD.toLRSHom.toShHom (congrArg (fun φ => φ.toLRSHom.toShHom) H.w)
  have hc_iso : IsIso c := by
    refine (AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap c).mpr fun x' => ?_
    let x := pX.base x'; let d' := f'.base x'; let d := f.base x; have hd : pD.base d' = d := congrArg (·.base x') H.w.symm
    let R_D := D.presheaf.stalk d; let R_D' := D'.presheaf.stalk d'; let R_X := X.presheaf.stalk x; let R_X' := X'.presheaf.stalk x'
    let _ : Algebra R_D R_X := schemeStalkAlgebra f x; let _ : Algebra R_D' R_X' := schemeStalkAlgebra f' x'
    let _ : Algebra R_X R_X' := schemeStalkAlgebra pX x'; let _ : Algebra R_D R_D' := ((D.presheaf.stalkCongr (.of_eq hd)).inv ≫ pD.stalkMap d').hom.toAlgebra
    let _ : Algebra R_D R_X' := (algebraMap R_X R_X' |>.comp (algebraMap R_D R_X)).toAlgebra
    have _ : IsScalarTower R_D R_X R_X' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : IsScalarTower R_D R_D' R_X' := IsScalarTower.of_algebraMap_eq fun r => by
      have h1 : f.stalkMap x ≫ pX.stalkMap x' = ((D.presheaf.stalkCongr (.of_eq hd)).inv ≫ pD.stalkMap d') ≫ f'.stalkMap x' :=
        (Scheme.Hom.stalkMap_comp pX f x').symm.trans <|
          (Scheme.Hom.stalkMap_congr_hom _ _ H.w x').trans <|
            (congrArg ((D.presheaf.stalkCongr (.of_eq hd.symm)).hom ≫ ·) (Scheme.Hom.stalkMap_comp f' pD x')).trans
              (Category.assoc _ _ _).symm
      exact congrArg (·.hom r) h1
    obtain ⟨V, hV, hdV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := d) trivial
    obtain ⟨V', hV', hd'V', hV'V⟩ := exists_isAffineOpen_mem_and_subset (U := pD ⁻¹ᵁ V) (x := d') (show pD.base d' ∈ V from hd.symm ▸ hdV)
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) (x := x) hdV
    let W' := pX ⁻¹ᵁ W ⊓ f' ⁻¹ᵁ V'; have hx'W' : x' ∈ W' := ⟨hxW, hd'V'⟩
    have hW' : IsAffineOpen W' :=
      have _ : IsAffine V := hV; have _ : IsAffine V' := hV'; have _ : IsAffine W := hW
      IsAffine.of_isPullback (Scheme.Hom.isPullback_resLE H hV'V hWV (UY := W') rfl)
    let A := Γ(D, V); let B := Γ(D', V'); let C := Γ(X, W); let D_r := Γ(X', W')
    let _ : Algebra A B := (pD.appLE V V' hV'V).hom.toAlgebra; let _ : Algebra A C := (f.appLE V W hWV).hom.toAlgebra
    let _ : Algebra C D_r := (pX.appLE W W' inf_le_left).hom.toAlgebra; let _ : Algebra B D_r := (f'.appLE V' W' inf_le_right).hom.toAlgebra
    let _ : Algebra A D_r := ((pX ≫ f).appLE V W' (inf_le_left.trans (pX.preimage_mono hWV))).hom.toAlgebra
    have _ : IsScalarTower A B D_r := IsScalarTower.of_algebraMap_eq fun r =>
      (congrArg (·.hom r) (appLE_eq_of_hom_eq H.w V W' _ _)).trans
        (congrArg (·.hom r) (Scheme.Hom.appLE_comp_appLE f' pD V V' W' hV'V inf_le_right).symm)
    have _ : IsScalarTower A C D_r := IsScalarTower.of_algebraMap_eq fun r => congrArg (·.hom r) (Scheme.Hom.appLE_comp_appLE pX f V W W' hWV inf_le_left).symm
    have hpo : Algebra.IsPushout A B C D_r := by
      rw [← CommRingCat.isPushout_iff_isPushout,
        show CommRingCat.ofHom (algebraMap A B) = pD.appLE V V' hV'V from CommRingCat.hom_ext rfl,
        show CommRingCat.ofHom (algebraMap A C) = f.appLE V W hWV from CommRingCat.hom_ext rfl,
        show CommRingCat.ofHom (algebraMap B D_r) = f'.appLE V' W' inf_le_right from CommRingCat.hom_ext rfl,
        show CommRingCat.ofHom (algebraMap C D_r) = pX.appLE W W' inf_le_left from CommRingCat.hom_ext rfl]
      exact ((isIso_pushoutSection_iff H hV'V hWV rfl).mp (isIso_pushoutSection_of_isAffineOpen H hV'V hWV rfl hV hV' hW)).flip
    let _ : Algebra A R_D := D.presheaf.algebra_section_stalk ⟨d, hdV⟩; let _ : Algebra B R_D' := D'.presheaf.algebra_section_stalk ⟨d', hd'V'⟩
    let _ : Algebra C R_X := X.presheaf.algebra_section_stalk ⟨x, hxW⟩; let _ : Algebra D_r R_X' := X'.presheaf.algebra_section_stalk ⟨x', hx'W'⟩
    let _ : Algebra A R_X := (algebraMap R_D R_X |>.comp (algebraMap A R_D)).toAlgebra
    let _ : Algebra B R_X' := (algebraMap R_D' R_X' |>.comp (algebraMap B R_D')).toAlgebra; let _ : Algebra C R_X' := (algebraMap R_X R_X' |>.comp (algebraMap C R_X)).toAlgebra
    have _ : IsScalarTower A R_D R_X := IsScalarTower.of_algebraMap_eq fun _ => rfl; have _ : IsScalarTower B R_D' R_X' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : IsScalarTower C R_X R_X' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : IsScalarTower A C R_X := IsScalarTower.of_algebraMap_eq fun a => (appLE_germ_apply f V W hWV x hxW a).symm
    have _ : IsScalarTower B D_r R_X' := IsScalarTower.of_algebraMap_eq fun b => (appLE_germ_apply f' V' W' inf_le_right x' hx'W' b).symm
    have _ : IsScalarTower C D_r R_X' := IsScalarTower.of_algebraMap_eq fun c => (appLE_germ_apply pX W W' inf_le_left x' hx'W' c).symm
    have _ : IsLocalization (hV.primeIdealOf ⟨d, hdV⟩).asIdeal.primeCompl R_D := hV.isLocalization_stalk ⟨d, hdV⟩
    have _ : IsLocalization (hV'.primeIdealOf ⟨d', hd'V'⟩).asIdeal.primeCompl R_D' := hV'.isLocalization_stalk ⟨d', hd'V'⟩
    have _ : IsLocalization (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl R_X := hW.isLocalization_stalk ⟨x, hxW⟩
    have _ : IsLocalization (hW'.primeIdealOf ⟨x', hx'W'⟩).asIdeal.primeCompl R_X' := hW'.isLocalization_stalk ⟨x', hx'W'⟩
    let M_f := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f.toLRSHom.toShHom
    let M_f' := Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials f'.toLRSHom.toShHom
    let M_pb := (RingedSpaceModuleAdjunction.modulePullback pX.toLRSHom.toShHom).obj M_f
    let _ : Module R_X (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M_f.val.presheaf x) := presheafStalkModule X x M_f.val
    let _ : Module R_X (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M_f.val.presheaf ((pX.toLRSHom.toShHom).hom.base x')) := presheafStalkModule X _ M_f.val
    let _ : Module R_X' (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M_pb.val.presheaf x') := presheafStalkModule X' x' M_pb.val
    obtain ⟨e_pb, he_pb⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv pX.toLRSHom.toShHom M_f x'
    let e_K1 := moduleOfDifferentials_stalkLinearEquiv_kaehler f x; let e_K2 := moduleOfDifferentials_stalkLinearEquiv_kaehler f' x'
    let e_smul_id := stalkPresheafToSchemeEquiv X x M_f; let e_smul_id' := stalkPresheafToSchemeEquiv X' x' M_pb
    let e_src : (R_X' ⊗[R_X] Ω[R_X ⁄ R_D]) ≃ₗ[R_X'] (R_X' ⊗[R_X] TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M_f.val.presheaf x) :=
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R_X' R_X') (e_K1.symm.trans e_smul_id.symm)
    let st := (AlgebraicGeometry.SheafOfModules.stalkMap (structureSheafRing X'.toRingedSpace) x' c).hom
    let _ : Module R_X' (SheafOfModules.stalkObj (structureSheafRing X'.toRingedSpace) x' M_f') := stalkObjSchemeModule X' x' M_f'
    let st_lin : (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M_pb.val.presheaf x') →ₗ[R_X']
        SheafOfModules.stalkObj (structureSheafRing X'.toRingedSpace) x' M_f' :=
      { toFun := st, map_add' := st.map_add, map_smul' := fun r' m => by
          have hsm : @HSMul.hSMul _ _ _ (@instHSMul _ _ (presheafStalkModule X' x' M_pb.val).toSMul) r' m =
              @HSMul.hSMul _ _ _ (@instHSMul _ _ (stalkObjSchemeModule X' x' M_pb).toSMul) r' m := e_smul_id'.map_smul r' m
          exact (congrArg st hsm).trans (st.map_smul ((ringStalkRingEquiv X' x').symm r') m) }
    let φ : (R_X' ⊗[R_X] Ω[R_X ⁄ R_D]) →ₗ[R_X'] Ω[R_X' ⁄ R_D'] := e_K2.toLinearMap.comp (st_lin.comp (e_pb.symm.toLinearMap.comp e_src.toLinearMap))
    have hφ_eq : ∀ b : C, φ ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X (algebraMap C R_X b)) =
        KaehlerDifferential.D R_D' R_X' (algebraMap R_X R_X' (algebraMap C R_X b)) := fun b => by
      let db := (Stacks.Sheaves.RingedSpaceDifferentials.universalDerivation f.toLRSHom.toShHom).d b
      have hb1 : e_K1.symm (KaehlerDifferential.D R_D R_X (algebraMap C R_X b)) =
          (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M_f.val.presheaf W x hxW).hom db :=
        e_K1.symm_apply_eq.mpr (moduleOfDifferentials_stalkLinearEquiv_kaehler_germ f x W hxW b).symm
      let toStalk : SheafOfModules.stalkObj (structureSheafRing X.toRingedSpace) x M_f → TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M_f.val.presheaf x := id
      have he_src : e_src ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X (algebraMap C R_X b)) =
          (1 : R_X') ⊗ₜ[R_X] toStalk (e_K1.symm (KaehlerDifferential.D R_D R_X (algebraMap C R_X b))) := by
        dsimp only [e_src]; rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]; rfl
      have hsrc : e_pb.symm (e_src ((1 : R_X') ⊗ₜ[R_X] KaehlerDifferential.D R_D R_X (algebraMap C R_X b))) =
          (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M_pb.val.presheaf (pX ⁻¹ᵁ W) x' hxW).hom
            (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction pX.toLRSHom.toShHom).unit.app M_f).val.app (op W) db) :=
        (congrArg e_pb.symm he_src).trans <|
          (congrArg (fun z => e_pb.symm ((1 : R_X') ⊗ₜ[R_X] toStalk z)) hb1).trans ((congrArg e_pb.symm (he_pb W hxW db).symm).trans (e_pb.symm_apply_apply _))
      have hgerm := AlgebraicGeometry.SheafOfModules.stalkMap_germ (structureSheafRing X'.toRingedSpace) x' c (pX ⁻¹ᵁ W) hxW
        (((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction pX.toLRSHom.toShHom).unit.app M_f).val.app (op W) db)
      have hc_ger := congrArg (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M_f'.val.presheaf (pX ⁻¹ᵁ W) x' hxW).hom
        (Stacks.Sheaves.RingedSpaceDifferentials.differentialMap_isDifferentialMap
          pX.toLRSHom.toShHom f.toLRSHom.toShHom f'.toLRSHom.toShHom pD.toLRSHom.toShHom (congrArg (fun m => m.toLRSHom.toShHom) H.w) W b)
      exact (congrArg (fun z => e_K2 (st z)) hsrc).trans <| (congrArg e_K2 (hgerm.trans hc_ger)).trans <|
        (moduleOfDifferentials_stalkLinearEquiv_kaehler_germ f' x' (pX ⁻¹ᵁ W) hxW ((pX.app W).hom b)).trans
          (congrArg (KaehlerDifferential.D R_D' R_X') (Scheme.Hom.germ_stalkMap_apply pX W x' hxW b).symm)
    have hφ_bij := kaehlerStalkPullbackBijective hpo
      (hV.primeIdealOf ⟨d, hdV⟩).asIdeal.primeCompl (hV'.primeIdealOf ⟨d', hd'V'⟩).asIdeal.primeCompl
      (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl (hW'.primeIdealOf ⟨x', hx'W'⟩).asIdeal.primeCompl φ hφ_eq
    exact (e_pb.symm.bijective.of_comp_iff st_lin).mp <| (e_K2.bijective.of_comp_iff' _).mp <| (e_src.bijective.of_comp_iff _).mp hφ_bij
  exact ⟨@asIso _ _ _ _ c hc_iso⟩

end GlobalCotangentFinrankAndBaseChange

section GenericTotalRamificationBound

private def sheafSectionsAddEquiv {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    M.val.obj (op U) ≃+ N.val.obj (op U) :=
  { toFun := (e.hom.val.app (op U)).hom, invFun := (e.inv.val.app (op U)).hom
    left_inv := fun x => congrArg (fun φ : M ⟶ M => (φ.val.app (op U)).hom x) e.hom_inv_id
    right_inv := fun y => congrArg (fun φ : N ⟶ N => (φ.val.app (op U)).hom y) e.inv_hom_id
    map_add' := map_add _ }

private def tensorEquivOfRingEquiv {R₁ R₂ S₁ S₂ M₁ M₂ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing S₁] [Field S₂] [Algebra R₁ S₁] [Algebra R₂ S₂] [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (eR : R₁ ≃+* R₂) (eS : S₁ ≃+* S₂) (hRS : ∀ r : R₁, eS (algebraMap R₁ S₁ r) = algebraMap R₂ S₂ (eR r))
    (eM : M₁ ≃+ M₂) (heM : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m) :
    LinearEquivOn S₂ (Module.compHom (S₁ ⊗[R₁] M₁) eS.symm.toRingHom) (inferInstance : Module S₂ (S₂ ⊗[R₂] M₂)) := by
  let _ : Module R₁ (S₂ ⊗[R₂] M₂) := Module.compHom _ eR.toRingHom
  let f_lin : S₁ →ₗ[R₁] M₁ →ₗ[R₁] (S₂ ⊗[R₂] M₂) :=
    { toFun := fun s₁ =>
        { toFun := fun m₁ => eS s₁ ⊗ₜ[R₂] eM m₁
          map_add' := fun _ _ => (by rw [map_add, TensorProduct.tmul_add])
          map_smul' := fun r m₁ => by rw [heM r m₁, TensorProduct.tmul_smul]; rfl }
      map_add' := fun _ _ => by ext m₁; simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun r s₁ => by
        ext m₁; change eS (r • s₁) ⊗ₜ[R₂] eM m₁ = r • (eS s₁ ⊗ₜ[R₂] eM m₁)
        rw [Algebra.smul_def, map_mul, hRS r, ← Algebra.smul_def, ← TensorProduct.smul_tmul']; rfl }
  let _ : Module R₂ (S₁ ⊗[R₁] M₁) := Module.compHom _ eR.symm.toRingHom
  let g_lin : S₂ →ₗ[R₂] M₂ →ₗ[R₂] (S₁ ⊗[R₁] M₁) :=
    have hRS' : ∀ r₂, eS.symm (algebraMap R₂ S₂ r₂) = algebraMap R₁ S₁ (eR.symm r₂) := fun r₂ => eS.injective <| by rw [eS.apply_symm_apply, hRS, eR.apply_symm_apply]
    { toFun := fun s₂ =>
        { toFun := fun m₂ => eS.symm s₂ ⊗ₜ[R₁] eM.symm m₂
          map_add' := fun _ _ => (by rw [map_add, TensorProduct.tmul_add])
          map_smul' := fun r₂ m₂ => by
            have heM' : eM.symm (r₂ • m₂) = eR.symm r₂ • eM.symm m₂ := eM.injective <| by rw [eM.apply_symm_apply, heM, eR.apply_symm_apply, eM.apply_symm_apply]
            rw [heM', TensorProduct.tmul_smul]; rfl }
      map_add' := fun _ _ => by ext m₂; simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun r₂ s₂ => by
        ext m₂; change eS.symm (r₂ • s₂) ⊗ₜ[R₁] eM.symm m₂ = eR.symm r₂ • (eS.symm s₂ ⊗ₜ[R₁] eM.symm m₂)
        rw [Algebra.smul_def, map_mul, hRS', ← Algebra.smul_def, ← TensorProduct.smul_tmul'] }
  let toAdd := TensorProduct.lift f_lin; let invAdd := TensorProduct.lift g_lin; let _ : Module S₂ (S₁ ⊗[R₁] M₁) := Module.compHom _ eS.symm.toRingHom
  exact
    { toFun := toAdd, invFun := invAdd, map_add' := toAdd.map_add,
      map_smul' := fun s₂ x => by
        rw [RingHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | tmul s₁ m₁ =>
          change toAdd (eS.symm s₂ • (s₁ ⊗ₜ[R₁] m₁)) = s₂ • toAdd (s₁ ⊗ₜ[R₁] m₁); rw [TensorProduct.smul_tmul', smul_eq_mul]
          change eS (eS.symm s₂ * s₁) ⊗ₜ[R₂] eM m₁ = s₂ • (eS s₁ ⊗ₜ[R₂] eM m₁); rw [map_mul, eS.apply_symm_apply, TensorProduct.smul_tmul', smul_eq_mul]
        | add _ _ hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
      left_inv := fun x => by induction x using TensorProduct.inductionOn with | tmul _ _ => simp [toAdd, invAdd, f_lin, g_lin] | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      right_inv := fun y => by induction y using TensorProduct.inductionOn with | tmul _ _ => simp [toAdd, invAdd, f_lin, g_lin] | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂] }

private theorem cotangentSections_baseChange_nonempty {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {C : SmoothCurve k} {C' : SmoothCurve Ω} {p : C'.toScheme ⟶ C.toScheme} (H : IsPullback p C'.str C.str (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    {F : C.toScheme.Modules} {F' : C'.toScheme.Modules} (e_cot : (Scheme.Modules.pullback p).obj F ≅ F') [F.IsQuasicoherent] :
    let _ : Module k (F.val.obj (op ⊤)) := curveSectionModule C ⊤ F
    Nonempty (LinearEquivOn Ω (curveSectionModule C' ⊤ F') (inferInstance : Module Ω (Ω ⊗[k] F.val.obj (op ⊤)))) := by
  intro _; let q := Spec.map (CommRingCat.ofHom (algebraMap k Ω)); have _ : CompactSpace C.toScheme := QuasiCompact.compactSpace_of_compactSpace C.str
  have _ : QuasiSeparated C.str := inferInstance; have _ : QuasiSeparatedSpace C.toScheme := quasiSeparatedSpace_of_quasiSeparated C.str
  let _ := Stacks.AlgebraicGeometry.SectionsBaseChange.baseAlgebra q; let _ := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule C.str F ⊤
  let _ := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule C'.str ((Scheme.Modules.pullback p).obj F) ⊤
  obtain ⟨e_qcqs, -⟩ := Stacks.AlgebraicGeometry.SectionsBaseChange.exists_linearEquiv_sections_baseChange (H := H) (F := F)
  let e_glob : F'.val.obj (op ⊤) ≃+ Γ((Scheme.Modules.pullback p).obj F, ⊤) := sheafSectionsAddEquiv e_cot.symm ⊤
  let e_k : Γ(Spec (.of k), ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let e_Ω : Γ(Spec (.of Ω), ⊤) ≃+* Ω := (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv
  have hk_alg : ∀ r, e_Ω (algebraMap Γ(Spec (.of k), ⊤) Γ(Spec (.of Ω), ⊤) r) = algebraMap k Ω (e_k r) := fun r => by change (q.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom r = _; rw [Scheme.ΓSpecIso_naturality]; rfl
  let _ : Module k Γ(F, ⊤) := curveSectionModule C ⊤ F
  let e_tens := tensorEquivOfRingEquiv e_k e_Ω hk_alg (AddEquiv.refl Γ(F, ⊤)) fun r (m : Γ(F, ⊤)) => by
    change ((C.str.appLE ⊤ ⊤ _).hom r) • m = (((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k)).hom.hom r)) • m
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id_assoc]
  let _ : Module Ω (F'.val.obj (op ⊤)) := curveSectionModule C' ⊤ F'; let _ : Module Ω (Γ(Spec (.of Ω), ⊤) ⊗[Γ(Spec (.of k), ⊤)] Γ(F, ⊤)) := Module.compHom _ e_Ω.symm.toRingHom
  let e_bc : F'.val.obj (op ⊤) ≃ₗ[Ω] (Γ(Spec (.of Ω), ⊤) ⊗[Γ(Spec (.of k), ⊤)] Γ(F, ⊤)) :=
    { toFun := fun s => e_qcqs.symm (e_glob s), invFun := fun t => e_glob.symm (e_qcqs t), map_add' := fun _ _ => by rw [e_glob.map_add, e_qcqs.symm.map_add],
      map_smul' := fun c s => by rw [RingHom.id_apply]; have hsm : e_glob (schemeSectionScalarHom C'.str (op ⊤) c • s) = (e_Ω.symm c) • e_glob s := (e_cot.inv.val.app (op ⊤)).hom.map_smul _ s; change e_qcqs.symm (e_glob (schemeSectionScalarHom C'.str (op ⊤) c • s)) = _; rw [hsm, LinearEquiv.map_smul]; rfl
      left_inv := fun s => (congrArg e_glob.symm (e_qcqs.apply_symm_apply (e_glob s))).trans (e_glob.symm_apply_apply s), right_inv := fun t => (congrArg e_qcqs.symm (e_glob.apply_symm_apply (e_qcqs t))).trans (e_qcqs.symm_apply_apply t) }
  exact ⟨e_bc.trans e_tens⟩

/-- `Module.finrank` of global sections of `curveCoverCotangentSheaf` is invariant under field extension `k ↪ Ω`. -/
theorem finrank_cotangentSheaf_baseChange_eq {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {C D : SmoothCurve k} (π : CurveCover k C D) :
    @Module.finrank Ω ((curveCoverCotangentSheaf (π.baseChange Ω)).val.obj (op ⊤)) _ _
        (curveSectionModule (C.baseChange Ω) ⊤ (curveCoverCotangentSheaf (π.baseChange Ω))) =
      @Module.finrank k ((curveCoverCotangentSheaf π).val.obj (op ⊤)) _ _
        (curveSectionModule C ⊤ (curveCoverCotangentSheaf π)) := by
  let F := curveCoverCotangentSheaf π; let F' := curveCoverCotangentSheaf (π.baseChange Ω)
  have _ : F.IsQuasicoherent := isQuasicoherent_cotangentSheaf π.toHom
  obtain ⟨e_cot⟩ := pullbackCotangentIso_of_isPullback (CurveCover.isPullback_baseChangeCover Ω π)
  let q := Spec.map (CommRingCat.ofHom (algebraMap k Ω)); let H_base := (IsPullback.of_hasPullback q C.str).flip
  obtain ⟨e_fin⟩ := cotangentSections_baseChange_nonempty (H := H_base) (F := F) (F' := F') (e_cot := e_cot)
  let _ : Module k (F.val.obj (op ⊤)) := curveSectionModule C ⊤ F; let _ : Module Ω (F'.val.obj (op ⊤)) := curveSectionModule (C.baseChange Ω) ⊤ F'
  exact e_fin.finrank_eq.trans (Module.finrank_baseChange (R := Ω) (S := k))

/-- **Nakayama inequality over a local ring `(A, aug)`**. -/
theorem finrank_tensor_field_le_residue_of_isLocalRing
    {A K E N : Type u} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
    (aug : A →+* K) (haug : ∀ a, algebraMap A K a = aug a)
    (hsurj : Function.Surjective aug) (hker : RingHom.ker aug = IsLocalRing.maximalIdeal A)
    [Field E] [Algebra A E] [AddCommGroup N] [Module A N] [Module.Finite A N] :
    Module.finrank E (E ⊗[A] N) ≤ Module.finrank K (K ⊗[A] N) := by
  let _ : Module.Finite K (K ⊗[A] N) := inferInstance; let r := Module.finrank K (K ⊗[A] N); let b := Module.finBasis K (K ⊗[A] N)
  have hmk_surj : ∀ z : K ⊗[A] N, ∃ n : N, (1 : K) ⊗ₜ[A] n = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul c n => obtain ⟨a, rfl⟩ := hsurj c; exact ⟨a • n, by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, haug a]⟩
    | add _ _ hx hy => obtain ⟨nx, rfl⟩ := hx; obtain ⟨ny, rfl⟩ := hy; exact ⟨nx + ny, TensorProduct.tmul_add _ _ _⟩
  let n : Fin r → N := fun i => Classical.choose (hmk_surj (b i)); have hn : ∀ i, (1 : K) ⊗ₜ[A] n i = b i := fun i => Classical.choose_spec (hmk_surj (b i))
  let eQuotK : K ≃ₐ[A] (A ⧸ IsLocalRing.maximalIdeal A) := AlgEquiv.ofRingEquiv (f := (RingHom.quotientKerEquivOfSurjective hsurj).symm.trans (Ideal.quotEquivOfEq hker)) fun a => by
    change Ideal.quotEquivOfEq hker ((RingHom.quotientKerEquivOfSurjective hsurj).symm (algebraMap A K a)) = _
    rw [haug a, ← RingHom.quotientKerEquivOfSurjective_apply_mk hsurj a, RingEquiv.symm_apply_apply, Ideal.quotEquivOfEq_mk]; rfl
  let eQ_N := (TensorProduct.AlgebraTensorModule.congr eQuotK.toLinearEquiv (LinearEquiv.refl A N)).trans (TensorProduct.quotTensorEquivQuotSMul N (IsLocalRing.maximalIdeal A))
  have hle_sup : (⊤ : Submodule A N) ≤ Submodule.span A (Set.range n) ⊔ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N) := fun x _ => by
    let c : Fin r → K := fun i => b.repr ((1 : K) ⊗ₜ[A] x) i; choose a ha using fun i => hsurj (c i); let y : N := x - ∑ i, a i • n i
    have hy0 : (1 : K) ⊗ₜ[A] y = 0 := by
      dsimp only [y]; rw [TensorProduct.tmul_sub, sub_eq_zero, TensorProduct.tmul_sum]; conv_lhs => rw [← b.sum_repr ((1 : K) ⊗ₜ[A] x)]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← hn i, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; change c i ⊗ₜ[A] n i = _
        rw [← ha i, ← haug (a i), TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    have hy_mem : y ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N) := by rw [← Submodule.Quotient.mk_eq_zero, show (Submodule.Quotient.mk y : N ⧸ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N)) = eQ_N ((1 : K) ⊗ₜ[A] y) by change _ = TensorProduct.quotTensorEquivQuotSMul N _ (eQuotK 1 ⊗ₜ[A] y); rw [map_one, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul], hy0, map_zero]
    rw [show x = (∑ i, a i • n i) + y by simp [y]]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) hy_mem
  let g : (Fin r → A) →ₗ[A] N := { toFun := fun v => ∑ i, v i • n i, map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib], map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  have hg_surj : Function.Surjective g := fun x => (Submodule.mem_span_range_iff_exists_fun A).mp
    ((Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson ⊥) hle_sup) Submodule.mem_top)
  have _ : Module.Finite E (E ⊗[A] (Fin r → A)) := Module.Finite.equiv (TensorProduct.piScalarRight A E E (Fin r)).symm
  exact (LinearMap.finrank_le_finrank_of_surjective (LinearMap.baseChange_surjective E hg_surj)).trans_eq (by rw [(TensorProduct.piScalarRight A E E (Fin r)).finrank_eq, Module.finrank_fin_fun])

theorem ramificationSubscheme_pushforwardIso_cotangentSheaf {S : Scheme.{u}} {X D : RelativeSmoothCurve S} (cov : RelativeCurveCover S X D) :
    let F := Stacks.Smooth.cotangentSheaf cov.toHom; let i := (ramificationIdeal cov).subschemeι
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F) := by
  intro F i; refine Stacks.ClosedImmersion.isIso_unit_app_of_smul_eq_zero i F fun U a ha m => ?_
  let F_ab : TopCat.Sheaf Ab.{u} X.toScheme := ⟨F.val.presheaf, F.isSheaf⟩
  refine TopCat.Presheaf.section_ext F_ab U (a • m) 0 fun x hx => ?_
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (U := U) (x := x) hx
  have hWU' : W ≤ U := hWU; let ires : W ⟶ U := homOfLE hWU'; let W_aff : X.toScheme.affineOpens := ⟨W, hW⟩
  let aW : Γ(X.toScheme, W) := (X.toScheme.presheaf.map ires.op).hom a; let mW : Γ(F, W) := (F.val.map ires.op).hom m
  have haW_mem : aW ∈ (ramificationIdeal cov).ideal W_aff := by
    rw [← (ramificationIdeal cov).ker_subschemeι_app W_aff, RingHom.mem_ker]
    have hnat := congrArg (fun f : Γ(X.toScheme, U) ⟶ Γ((ramificationIdeal cov).subscheme, (ramificationIdeal cov).subschemeι ⁻¹ᵁ W) => f.hom a)
      ((ramificationIdeal cov).subschemeι.naturality ires.op)
    dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
    change ((ramificationIdeal cov).subschemeι.app W).hom ((X.toScheme.presheaf.map ires.op).hom a) = 0
    rw [hnat, ha, map_zero]
  have _ : F.IsQuasicoherent := isQuasicoherent_cotangentSheaf cov.toHom; have _ : F.IsFiniteType := isFiniteType_cotangentSheaf cov.toHom
  have _ : Module.Finite Γ(X.toScheme, W) Γ(F, W) := AlgebraicGeometry.moduleFinite_sections_on_affine F W hW
  have hann : aW ∈ Module.annihilator Γ(X.toScheme, W) Γ(F, W) :=
    (fittingIdeal_basic_properties.{u, u, u, u} (R := Γ(X.toScheme, W)) (M := Γ(F, W))).2.2.2.2.2.1 ((AlgebraicGeometry.fittingIdeal_ideal F 0 W_aff) ▸ haW_mem)
  rw [map_zero]; have hsm : F.val.map ires.op (a • m) = aW • mW := PresheafOfModules.map_smul F.val ires.op a m
  exact (TopCat.Presheaf.germ_res_apply F_ab.obj ires x hxW (a • m)).symm.trans ((congrArg (TopCat.Presheaf.germ F.val.presheaf W x hxW).hom (hsm.trans ((Module.mem_annihilator.mp hann) mW))).trans (map_zero _))

private theorem finite_ramificationCotangent_sections {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K} {π : CurveCover K C D}
    (𝒟inf : DeformationOver π (powerSeriesAug K)) :
    @Module.Finite (PowerSeries K) Γ((Scheme.Modules.pullback (ramificationIdeal 𝒟inf.cover).subschemeι).obj (Stacks.Smooth.cotangentSheaf 𝒟inf.cover.toHom), ⊤) _ _
      (Module.compHom _ ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ ((ramificationIdeal 𝒟inf.cover).subschemeι ≫ 𝒟inf.C_A.str).appTop).hom) := by
  let A := PowerSeries K; let i := (ramificationIdeal 𝒟inf.cover).subschemeι
  let F := Stacks.Smooth.cotangentSheaf 𝒟inf.cover.toHom; let G := (Scheme.Modules.pullback i).obj F; let N := Γ(G, ⊤)
  let Z := (ramificationIdeal 𝒟inf.cover).subscheme; let p_Z : Z ⟶ Spec (.of A) := i ≫ 𝒟inf.C_A.str
  have _ : IsFinite p_Z := isFinite_ramificationSubscheme (baseSpecMap K A) 𝒟inf.cover; have _ : IsAffine Z := isAffine_of_isAffineHom p_Z
  have _ : F.IsQuasicoherent := isQuasicoherent_cotangentSheaf 𝒟inf.cover.toHom; have _ : F.IsFiniteType := isFiniteType_cotangentSheaf 𝒟inf.cover.toHom
  have _ : G.IsQuasicoherent := Stacks.Modules.isQuasicoherent_pullback i F inferInstance; have _ : G.IsFiniteType := SheafOfModules.pullback_isFiniteType i.toLRSHom.toShHom F
  have _ : Module.Finite Γ(Z, ⊤) N := AlgebraicGeometry.moduleFinite_sections_on_affine G ⊤ (isAffineOpen_top Z); let _ : Algebra A Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ p_Z.appTop).hom.toAlgebra
  have hfin_app : RingHom.Finite p_Z.appTop.hom := p_Z.finite_appTop
  have _ : Module.Finite A Γ(Z, ⊤) := RingHom.finite_algebraMap.mp (by rw [show algebraMap A Γ(Z, ⊤) = ((Scheme.ΓSpecIso (.of A)).inv ≫ p_Z.appTop).hom from rfl, CommRingCat.hom_comp]; exact RingHom.Finite.comp hfin_app (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv.surjective))
  let _ : Module A N := Module.compHom N ((Scheme.ΓSpecIso (.of A)).inv ≫ p_Z.appTop).hom; have _ : IsScalarTower A Γ(Z, ⊤) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl; exact Module.Finite.trans Γ(Z, ⊤) N

private theorem ramificationBaseChange_res_smul {L : Type u} [Field L] {Z_L X_L : Scheme.{u}}
    (p_L : X_L ⟶ Spec (.of L)) (i_L : Z_L ⟶ X_L) (G' : Z_L.Modules) {F_L : X_L.Modules}
    (e_sheaf : F_L ≅ (Scheme.Modules.pushforward i_L).obj G') (i_eq : (⊤ : Z_L.Opens) ≅ i_L ⁻¹ᵁ ⊤)
    (c : L) (s : F_L.val.obj (op ⊤)) :
    let _ : Module L (F_L.val.obj (op ⊤)) := Module.compHom _ (schemeSectionScalarHom p_L (op ⊤))
    let res : G'.val.obj (op (i_L ⁻¹ᵁ ⊤)) → Γ(G', ⊤) := (G'.val.presheaf.map i_eq.hom.op).hom
    let modG' : Module Γ(Spec (.of L), ⊤) Γ(G', ⊤) := Module.compHom _ ((i_L ≫ p_L).appLE ⊤ ⊤ le_top).hom
    res ((e_sheaf.hom.val.app (op ⊤)).hom (c • s)) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ modG'.toSMul) ((Scheme.ΓSpecIso (.of L)).inv.hom c) (res ((e_sheaf.hom.val.app (op ⊤)).hom s)) := by
  intro _ res modG'; have hs1 : (e_sheaf.hom.val.app (op ⊤)).hom (c • s) = (schemeSectionScalarHom p_L (op ⊤) c) • (e_sheaf.hom.val.app (op ⊤)).hom s := (e_sheaf.hom.val.app (op ⊤)).hom.map_smul _ s
  have hs2 := PresheafOfModules.map_smul G'.val i_eq.hom.op ((i_L.app ⊤).hom (schemeSectionScalarHom p_L (op ⊤) c)) ((e_sheaf.hom.val.app (op ⊤)).hom s)
  have happ : i_L.app ⊤ ≫ Z_L.presheaf.map i_eq.hom.op = i_L.appLE ⊤ ⊤ le_top := by dsimp only [Scheme.Hom.appLE]; congr 1
  have hcomp : p_L.appLE ⊤ ⊤ le_top ≫ (i_L.app ⊤ ≫ Z_L.presheaf.map i_eq.hom.op) = (i_L ≫ p_L).appLE ⊤ ⊤ le_top :=
    (congrArg (p_L.appLE ⊤ ⊤ le_top ≫ ·) happ).trans (Scheme.Hom.appLE_comp_appLE i_L p_L ⊤ ⊤ ⊤ le_top le_top)
  exact (congrArg res hs1).trans (hs2.trans (congrArg (· • _) (congrArg (·.hom ((Scheme.ΓSpecIso (.of L)).inv.hom c)) hcomp)))

private def ramificationBaseChange_affineEquiv {S T Z Z_L : Scheme.{u}} (p_Z : Z ⟶ S) (p_T : Z_L ⟶ T)
    (q : T ⟶ S) (q_Z : Z_L ⟶ Z) [IsAffine S] [IsAffine T] [IsAffine Z] [IsAffine Z_L]
    (H_ZS : IsPullback q_Z p_T p_Z q) (G : Z.Modules) (G' : Z_L.Modules) :
    let _ := Stacks.AlgebraicGeometry.SectionsBaseChange.baseAlgebra q
    let _ : Algebra Γ(Z, ⊤) Γ(Z_L, ⊤) := (q_Z.appLE ⊤ ⊤ le_top).hom.toAlgebra
    let _ : Module Γ(T, ⊤) Γ(G', ⊤) := Module.compHom _ (p_T.appLE ⊤ ⊤ le_top).hom
    let _ : Module Γ(S, ⊤) Γ(G, ⊤) := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule p_Z G ⊤
    ((Γ(Z_L, ⊤) ⊗[Γ(Z, ⊤)] Γ(G, ⊤)) ≃ₗ[Γ(Z_L, ⊤)] Γ(G', ⊤)) →
      Γ(G', ⊤) ≃ₗ[Γ(T, ⊤)] (Γ(T, ⊤) ⊗[Γ(S, ⊤)] Γ(G, ⊤)) := by
  intro _ _ _ _ e_aff
  let _ : Algebra Γ(S, ⊤) Γ(Z, ⊤) := (p_Z.appLE ⊤ ⊤ le_top).hom.toAlgebra; let _ : Algebra Γ(T, ⊤) Γ(Z_L, ⊤) := (p_T.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let _ : Algebra Γ(S, ⊤) Γ(Z_L, ⊤) := ((q_Z ≫ p_Z).appLE ⊤ ⊤ le_top).hom.toAlgebra
  have _ : IsScalarTower Γ(S, ⊤) Γ(Z, ⊤) Γ(Z_L, ⊤) := IsScalarTower.of_algebraMap_eq fun r => congrArg (·.hom r) (Scheme.Hom.appLE_comp_appLE q_Z p_Z ⊤ ⊤ ⊤ le_top le_top).symm
  have _ : IsScalarTower Γ(S, ⊤) Γ(T, ⊤) Γ(Z_L, ⊤) := Stacks.FlatSectionsDescent.isScalarTower_of_smul_eq _ (fun _ _ => rfl) _ (fun _ _ => rfl) (Stacks.AlgebraicGeometry.SectionsBaseChange.sectionsSquare_comm H_ZS ⊤ ·)
  have hpo : Algebra.IsPushout Γ(S, ⊤) Γ(T, ⊤) Γ(Z, ⊤) Γ(Z_L, ⊤) := Stacks.AlgebraicGeometry.SectionsBaseChange.algebraIsPushout_sections H_ZS ⊤ ⊤ le_top le_top (by simp) (isIso_pushoutSection_of_isAffineOpen H_ZS le_top le_top (by simp) (isAffineOpen_top S) (isAffineOpen_top T) (isAffineOpen_top Z)) le_top le_top (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have _ : IsScalarTower Γ(S, ⊤) Γ(Z, ⊤) Γ(G, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl; let _ : Module Γ(Z, ⊤) Γ(G', ⊤) := Module.compHom _ (q_Z.appLE ⊤ ⊤ le_top).hom
  have _ : IsScalarTower Γ(Z, ⊤) Γ(Z_L, ⊤) Γ(G', ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl; have _ : IsScalarTower Γ(T, ⊤) Γ(Z_L, ⊤) Γ(G', ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let can := Algebra.IsPushout.cancelBaseChange Γ(S, ⊤) Γ(T, ⊤) Γ(Z, ⊤) Γ(Z_L, ⊤) Γ(G, ⊤)
  exact
    { toFun := fun m => can (e_aff.symm m), invFun := fun t => e_aff (can.symm t), map_add' := fun x y => (congrArg can (e_aff.symm.map_add x y)).trans (can.map_add _ _),
      map_smul' := fun r m => (congrArg (fun x => can (e_aff.symm x)) (algebraMap_smul Γ(Z_L, ⊤) r m).symm).trans ((congrArg can ((e_aff.symm.map_smul (algebraMap Γ(T, ⊤) Γ(Z_L, ⊤) r) m).trans (algebraMap_smul Γ(Z_L, ⊤) r (e_aff.symm m)))).trans (can.map_smul r (e_aff.symm m))),
      left_inv := fun m => (congrArg e_aff (can.symm_apply_apply (e_aff.symm m))).trans (e_aff.apply_symm_apply m), right_inv := fun t => (congrArg can (e_aff.symm_apply_apply (can.symm t))).trans (can.apply_symm_apply t) }

private def presheafMapIsoEquiv {X : TopCat.{u}} (P : X.Presheaf AddCommGrpCat.{u}) {U V : Opens X} (e : U ≅ V) : P.obj (op V) ≃+ P.obj (op U) :=
  { toFun := (P.map e.hom.op).hom, invFun := (P.map e.inv.op).hom, map_add' := map_add _,
    left_inv := fun s => by change (P.map e.hom.op ≫ P.map e.inv.op).hom s = s; rw [← Functor.map_comp, ← op_comp, e.inv_hom_id, op_id, CategoryTheory.Functor.map_id]; rfl,
    right_inv := fun s => by change (P.map e.inv.op ≫ P.map e.hom.op).hom s = s; rw [← Functor.map_comp, ← op_comp, e.hom_inv_id, op_id, CategoryTheory.Functor.map_id]; rfl }

private def extendScalarsTensorEquiv {R S M : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] (f : R →+* S) :
    let _ : Algebra R S := f.toAlgebra; (S ⊗[R] M) ≃ₗ[S] (ModuleCat.extendScalars f).obj (ModuleCat.of R M) := by
  intro _; let eS : S ≃ₗ[R] (ModuleCat.restrictScalars f).obj (ModuleCat.of S S) := { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }; let e0 := TensorProduct.congr eS (LinearEquiv.refl R M)
  exact
    { toFun := e0, invFun := e0.symm, map_add' := e0.map_add, left_inv := e0.symm_apply_apply, right_inv := e0.apply_symm_apply,
      map_smul' := fun s t => by
        induction t using TensorProduct.inductionOn with
        | tmul s' m => rw [RingHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.congr_tmul, TensorProduct.congr_tmul]; exact (ModuleCat.ExtendScalars.smul_tmul f (M := ModuleCat.of R M) s s' m).symm
        | add x y hx hy => exact ((congrArg e0 (smul_add s x y)).trans (e0.map_add _ _)).trans <| (congrArg₂ (· + ·) hx hy).trans <|
          (smul_add (M := S) (A := (ModuleCat.extendScalars f).obj (ModuleCat.of R M)) s (e0 x) (e0 y)).symm.trans (congrArg (s • ·) (e0.map_add x y).symm) }

private def linearEquivCompAddEquiv {R S M₁ M₂ M₃ : Type u} [Semiring R] [Semiring S] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
    [Module R M₁] [Module S M₂] [Module S M₃] [Module R M₃] (e₁ : M₁ ≃+ M₂) (e₂ : M₂ ≃ₗ[S] M₃) (σ : R → S) (h₁ : ∀ (r : R) (m : M₁), e₁ (r • m) = σ r • e₁ m) (h₂ : ∀ (r : R) (m : M₃), r • m = σ r • m) : M₁ ≃ₗ[R] M₃ :=
  { toFun := fun m => e₂ (e₁ m), invFun := fun m => e₁.symm (e₂.symm m), map_add' := fun x y => by rw [map_add, map_add],
    map_smul' := fun r m => by change e₂ (e₁ (r • m)) = r • e₂ (e₁ m); rw [h₁, map_smul, h₂], left_inv := fun m => by simp, right_inv := fun m => by simp }

private theorem ramificationBaseChange_sections_equiv {A L : Type u} [CommRing A] [Field L] [Algebra A L]
    {Z Z_L X_L : Scheme.{u}} (p_Z : Z ⟶ Spec (.of A)) (p_L : X_L ⟶ Spec (.of L))
    (i_L : Z_L ⟶ X_L) (q_Z : Z_L ⟶ Z) [IsFinite p_Z] [IsAffine Z]
    (H_ZS : IsPullback q_Z (i_L ≫ p_L) p_Z (Spec.map (CommRingCat.ofHom (algebraMap A L))))
    (G : Z.Modules) [G.IsQuasicoherent] {F_L : X_L.Modules}
    (e_sheaf : F_L ≅ (Scheme.Modules.pushforward i_L).obj ((Scheme.Modules.pullback q_Z).obj G)) :
    let _ : Module A Γ(G, ⊤) := Module.compHom Γ(G, ⊤) ((Scheme.ΓSpecIso (.of A)).inv ≫ p_Z.appTop).hom
    Nonempty (@LinearEquiv L L _ _ (RingHom.id L) (RingHom.id L) _ _ (F_L.val.obj (op ⊤)) (L ⊗[A] Γ(G, ⊤))
      _ _ (Module.compHom _ (schemeSectionScalarHom p_L (op ⊤))) inferInstance) := by
  intro _; let S := Spec (.of A); let q : Spec (.of L) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A L)); let G' := (Scheme.Modules.pullback q_Z).obj G
  have _ : IsAffineHom (i_L ≫ p_L) := MorphismProperty.IsStableUnderBaseChange.of_isPullback H_ZS inferInstance; have _ : IsAffine Z_L := isAffine_of_isAffineHom (i_L ≫ p_L)
  let _ := Stacks.AlgebraicGeometry.SectionsBaseChange.baseAlgebra q; let _ : Algebra Γ(Z, ⊤) Γ(Z_L, ⊤) := (q_Z.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let _ : Module Γ(Spec (.of L), ⊤) Γ(G', ⊤) := Module.compHom _ ((i_L ≫ p_L).appLE ⊤ ⊤ le_top).hom; let _ : Module Γ(S, ⊤) Γ(G, ⊤) := Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule p_Z G ⊤
  let e_aff_raw := (AlgebraicGeometry.affinePullbackSectionsBaseChangeIso q_Z G (isAffineOpen_top Z) (isAffineOpen_top Z_L) le_top).toLinearEquiv
  let e_aff : (Γ(Z_L, ⊤) ⊗[Γ(Z, ⊤)] Γ(G, ⊤)) ≃ₗ[Γ(Z_L, ⊤)] Γ(G', ⊤) := (extendScalarsTensorEquiv (q_Z.appLE ⊤ ⊤ le_top).hom).trans e_aff_raw
  let e_aff_can : Γ(G', ⊤) ≃ₗ[Γ(Spec (.of L), ⊤)] (Γ(Spec (.of L), ⊤) ⊗[Γ(S, ⊤)] Γ(G, ⊤)) := ramificationBaseChange_affineEquiv p_Z (i_L ≫ p_L) q q_Z H_ZS G G' e_aff
  let i_eq := eqToIso (show (⊤ : Z_L.Opens) = i_L ⁻¹ᵁ ⊤ by simp)
  let e_res : F_L.val.obj (op ⊤) ≃+ Γ(G', ⊤) := (sheafSectionsAddEquiv e_sheaf ⊤).trans (presheafMapIsoEquiv G'.val.presheaf i_eq)
  let e_A := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv; let e_L := (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv
  have hAL : ∀ r, e_L (algebraMap Γ(S, ⊤) Γ(Spec (.of L), ⊤) r) = algebraMap A L (e_A r) := fun r => by change (q.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom r = _; rw [Scheme.ΓSpecIso_naturality]; rfl
  let _ : Module L (Γ(Spec (.of L), ⊤) ⊗[Γ(S, ⊤)] Γ(G, ⊤)) := Module.compHom _ e_L.symm.toRingHom
  let e_tens := tensorEquivOfRingEquiv e_A e_L hAL (AddEquiv.refl Γ(G, ⊤)) fun r m => by
    have h1 : p_Z.appLE ⊤ ⊤ le_top = p_Z.appTop := by dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]; change p_Z.app ⊤ ≫ Z.presheaf.map (𝟙 _) = p_Z.app ⊤; rw [CategoryTheory.Functor.map_id, Category.comp_id]
    change ((p_Z.appLE ⊤ ⊤ le_top).hom r) • m = (((Scheme.ΓSpecIso (.of A)).inv ≫ p_Z.appTop).hom ((Scheme.ΓSpecIso (.of A)).hom.hom r)) • m; rw [← CommRingCat.comp_apply, Iso.hom_inv_id_assoc, h1]
  let _ : Module L (F_L.val.obj (op ⊤)) := Module.compHom _ (schemeSectionScalarHom p_L (op ⊤))
  let e_tot_L : F_L.val.obj (op ⊤) ≃ₗ[L] (Γ(Spec (.of L), ⊤) ⊗[Γ(S, ⊤)] Γ(G, ⊤)) :=
    linearEquivCompAddEquiv e_res e_aff_can e_L.symm (ramificationBaseChange_res_smul p_L i_L G' e_sheaf i_eq) fun _ _ => rfl
  exact ⟨e_tot_L.trans e_tens⟩

private theorem cotangentSections_fibre_equiv_tensor_aux {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    {π : CurveCover K C D} (𝒟inf : DeformationOver π (powerSeriesAug K)) (L : Type u) [Field L] [Algebra (PowerSeries K) L] :
    let _ : Module (PowerSeries K) Γ((Scheme.Modules.pullback (ramificationIdeal 𝒟inf.cover).subschemeι).obj (Stacks.Smooth.cotangentSheaf 𝒟inf.cover.toHom), ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso (.of (PowerSeries K))).inv ≫ ((ramificationIdeal 𝒟inf.cover).subschemeι ≫ 𝒟inf.C_A.str).appTop).hom
    Nonempty (LinearEquivOn L (curveSectionModule (𝒟inf.C_A.fibre (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L)))) ⊤
      (curveCoverCotangentSheaf (𝒟inf.cover.fibre (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))))
      (inferInstance : Module L (L ⊗[PowerSeries K] Γ((Scheme.Modules.pullback (ramificationIdeal 𝒟inf.cover).subschemeι).obj (Stacks.Smooth.cotangentSheaf 𝒟inf.cover.toHom), ⊤)))) := by
  intro _; let A := PowerSeries K; let cov := 𝒟inf.cover; let F := Stacks.Smooth.cotangentSheaf cov.toHom
  let i := (ramificationIdeal cov).subschemeι; let G := (Scheme.Modules.pullback i).obj F; let S := Spec (.of A)
  let Z := (ramificationIdeal cov).subscheme; let p_Z : Z ⟶ S := i ≫ 𝒟inf.C_A.str; have _ : IsFinite p_Z := isFinite_ramificationSubscheme (baseSpecMap K A) cov; have _ : IsAffine Z := isAffine_of_isAffineHom p_Z
  have _ : F.IsQuasicoherent := isQuasicoherent_cotangentSheaf cov.toHom; have _ : F.IsFiniteType := isFiniteType_cotangentSheaf cov.toHom
  have _ : G.IsQuasicoherent := Stacks.Modules.isQuasicoherent_pullback i F inferInstance
  let q : Spec (.of L) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A L)); let F_L := curveCoverCotangentSheaf (cov.fibre q); let qX := pullback.snd q 𝒟inf.C_A.str
  obtain ⟨e_cot⟩ := pullbackCotangentIso_of_isPullback (RelativeCurveCover.isPullback_baseChangeRelCover q cov)
  let R_L := (ramificationIdeal cov).comap qX; let Z_L := R_L.subscheme; let i_L := R_L.subschemeι
  let q_Z : Z_L ⟶ Z := Scheme.IdealSheafData.subschemeMap R_L (ramificationIdeal cov) qX ((ramificationIdeal cov).le_map_comap qX)
  have H_Z : IsPullback q_Z i_L i qX := (AlgebraicGeometry.isPullback_of_isClosedImmersion _ _ _ _ (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm (by rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι])).flip
  have H_ZS : IsPullback q_Z (i_L ≫ (𝒟inf.C_A.fibre q).str) p_Z q := H_Z.paste_vert (IsPullback.of_hasPullback q 𝒟inf.C_A.str).flip
  have _ : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F) := ramificationSubscheme_pushforwardIso_cotangentSheaf cov; have hIsoBC : IsIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans H_Z.w).app G) := Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom H_Z G
  let e_sheaf : F_L ≅ (Scheme.Modules.pushforward i_L).obj ((Scheme.Modules.pullback q_Z).obj G) := e_cot.symm ≪≫ (Scheme.Modules.pullback qX).mapIso (asIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F)) ≪≫ @asIso _ _ _ _ ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans H_Z.w).app G) hIsoBC
  exact ramificationBaseChange_sections_equiv p_Z (𝒟inf.C_A.fibre q).str i_L q_Z H_ZS G e_sheaf

/-- Global differentials on any field fibre `𝒟inf.cover.fibre q` identify `L`-linearly with `L ⊗_A N` for a finite `A`-module `N`. -/
theorem cotangentSections_fibre_equiv_tensor {K : Type u} [Field K] [CharZero K] {C D : SmoothCurve K}
    {π : CurveCover K C D} (𝒟inf : DeformationOver π (powerSeriesAug K)) :
    let A := PowerSeries K
    let N := Γ((Scheme.Modules.pullback (ramificationIdeal 𝒟inf.cover).subschemeι).obj
      (Stacks.Smooth.cotangentSheaf 𝒟inf.cover.toHom), ⊤)
    let _ : Module A N :=
      Module.compHom N ((Scheme.ΓSpecIso (.of A)).inv ≫ ((ramificationIdeal 𝒟inf.cover).subschemeι ≫ 𝒟inf.C_A.str).appTop).hom
    Module.Finite A N ∧ ∀ (L : Type u) [Field L] [Algebra A L],
      Nonempty (LinearEquivOn L
        (curveSectionModule (𝒟inf.C_A.fibre (Spec.map (CommRingCat.ofHom (algebraMap A L)))) ⊤
          (curveCoverCotangentSheaf (𝒟inf.cover.fibre (Spec.map (CommRingCat.ofHom (algebraMap A L))))))
        (inferInstance : Module L (L ⊗[A] N))) := by
  intro A N _; exact ⟨finite_ramificationCotangent_sections 𝒟inf, fun L _ _ => cotangentSections_fibre_equiv_tensor_aux 𝒟inf L⟩

/-- Global differentials on the special fibre `𝒟inf.cover.fibre (reductionPoint (powerSeriesAug K))` identify `K`-linearly with those on `π`. -/
theorem cotangentSections_specialFibre_iso {K : Type u} [Field K] {C D : SmoothCurve K}
    {π : CurveCover K C D} (𝒟inf : DeformationOver π (powerSeriesAug K)) :
    let q₀ := reductionPoint (powerSeriesAug K); let F₀ := curveCoverCotangentSheaf (𝒟inf.cover.fibre q₀); let Fπ := curveCoverCotangentSheaf π
    Nonempty (LinearEquivOn K (curveSectionModule (𝒟inf.C_A.fibre q₀) ⊤ F₀) (curveSectionModule C ⊤ Fπ)) := by
  intro q₀ F₀ Fπ
  have h_id : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by rw [show CommRingCat.ofHom (algebraMap K K) = 𝟙 _ from CommRingCat.hom_ext rfl, Spec.map_id]
  have H_red : IsPullback 𝒟inf.redIso.hom (𝒟inf.C_A.fibre q₀).str C.str (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
    rw [h_id]; exact (IsPullback.of_id_fst (f := C.str)).of_iso 𝒟inf.redIso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by rw [Iso.refl_hom, Category.comp_id, ← 𝒟inf.redIso_str, Iso.symm_hom, Iso.inv_hom_id_assoc]) (by simp) (by simp)
  have H_cov : IsPullback 𝒟inf.redIso.hom (𝒟inf.cover.fibre q₀).toHom π.toHom (constCurveFibreIso D (powerSeriesAug K)).hom :=
    (IsPullback.of_id_fst (f := π.toHom)).of_iso 𝒟inf.redIso.symm (Iso.refl _) (constCurveFibreIso D (powerSeriesAug K)).symm (Iso.refl _)
      (by simp) (by simp only [Iso.symm_hom]; rw [Iso.comp_inv_eq, Category.assoc, 𝒟inf.redIso_cover, Iso.inv_hom_id_assoc]) (by simp) (by simp)
  have _ : (Stacks.Smooth.cotangentSheaf π.toHom).IsQuasicoherent := isQuasicoherent_cotangentSheaf π.toHom
  obtain ⟨e_cot⟩ := pullbackCotangentIso_of_isPullback H_cov; obtain ⟨e_bc⟩ := cotangentSections_baseChange_nonempty H_red e_cot
  let _ := curveSectionModule C ⊤ Fπ; exact ⟨e_bc.trans (TensorProduct.lid K (Fπ.val.obj (op ⊤)))⟩

/-- **Special-to-generic total ramification degree bound**. -/
theorem totalRamificationDeg_genericGeomFibre_le {K : Type u} [Field K] [CharZero K]
    {C D : SmoothCurve K} (π : CurveCover K C D) (𝒟inf : DeformationOver π (powerSeriesAug K)) :
    let Ω_η := AlgebraicClosure (LaurentSeries (AlgebraicClosure K))
    let q_η_geom : Spec (.of Ω_η) ⟶ Spec (.of (PowerSeries K)) :=
      Spec.map (CommRingCat.ofHom ((laurentSeriesToAlgClosure K).comp (algebraMap (PowerSeries K) (LaurentSeries K))))
    have _ : CharZero Ω_η := charZero_laurentSeriesAlgClosure K
    totalRamificationDeg (𝒟inf.cover.fibre q_η_geom) ≤ totalRamificationDeg (π.baseChange (AlgebraicClosure K)) := by
  intro Ω_η q_η_geom _; let A := PowerSeries K; let i := (ramificationIdeal 𝒟inf.cover).subschemeι
  let _ : Algebra A Ω_η := ((laurentSeriesToAlgClosure K).comp (algebraMap A (LaurentSeries K))).toAlgebra; let _ : Algebra A K := (powerSeriesAug K).toRingHom.toAlgebra
  have h_q0 : Spec.map (CommRingCat.ofHom (algebraMap A K)) = reductionPoint (powerSeriesAug K) := rfl
  let G := (Scheme.Modules.pullback i).obj (Stacks.Smooth.cotangentSheaf 𝒟inf.cover.toHom); let N := Γ(G, ⊤)
  let _ : Module A N := Module.compHom N ((Scheme.ΓSpecIso (.of A)).inv ≫ (i ≫ 𝒟inf.C_A.str).appTop).hom
  let _ := curveSectionModule (𝒟inf.C_A.fibre q_η_geom) ⊤ (curveCoverCotangentSheaf (𝒟inf.cover.fibre q_η_geom)); let _ := curveSectionModule C ⊤ (curveCoverCotangentSheaf π)
  obtain ⟨_finN, h_fib⟩ := cotangentSections_fibre_equiv_tensor 𝒟inf; have _ : Module.Finite A N := _finN
  obtain ⟨e_gen⟩ := h_fib Ω_η; obtain ⟨e_spe⟩ := h_fib K; rw [h_q0] at e_spe; obtain ⟨e_red⟩ := cotangentSections_specialFibre_iso 𝒟inf
  have _ : CharZero (AlgebraicClosure K) := charZero_of_ringHom_injective (algebraMap K (AlgebraicClosure K)) (RingHom.injective _)
  calc totalRamificationDeg (𝒟inf.cover.fibre q_η_geom)
      = Module.finrank Ω_η (Ω_η ⊗[A] N) := (finrank_cotangentSheaf_eq_totalRamificationDeg (𝒟inf.cover.fibre q_η_geom)).symm.trans e_gen.finrank_eq
    _ ≤ Module.finrank K (K ⊗[A] N) := finrank_tensor_field_le_residue_of_isLocalRing (powerSeriesAug K).toRingHom (fun _ => rfl)
        (fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩) PowerSeries.ker_coeff_eq_max_ideal
    _ = Module.finrank K ((curveCoverCotangentSheaf π).val.obj (op ⊤)) := (e_spe.symm.trans e_red).finrank_eq
    _ = totalRamificationDeg (π.baseChange (AlgebraicClosure K)) := by rw [← finrank_cotangentSheaf_baseChange_eq (Ω := AlgebraicClosure K) π]; exact finrank_cotangentSheaf_eq_totalRamificationDeg (π.baseChange (AlgebraicClosure K))

end GenericTotalRamificationBound

end SimplyBranched.Deformation

end
