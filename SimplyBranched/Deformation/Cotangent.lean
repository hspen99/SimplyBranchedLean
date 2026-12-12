/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.Definitions
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.Topology.Sheaves.Points
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleStalkFunctor
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.AffineVanishing
public import StacksFrontier.AlgebraicGeometry.Conormal.SquareFlatIso
public import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.AffineIdentification
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FirstOrderThickeningConormalConverse
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FirstOrderThickeningConormalMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Degree
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.AtPoint
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Properties
public import StacksFrontier.AlgebraicGeometry.RegularImmersion.SpreadingOut
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentBijective
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentExistence
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange
public import StacksFrontier.AlgebraicGeometry.Thickenings.FirstOrderConormalInclusion
public import StacksFrontier.AlgebraicGeometry.Thickenings.SquareZeroExtension.OfFirstOrderThickening
public import StacksFrontier.AlgebraicGeometry.Thickenings.SquareZeroExtension.Realization
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
public import StacksFrontier.CategoryTheory.Sites.Point.Defs
public import StacksFrontier.CategoryTheory.Sites.Point.DirectedNeighbourhoods
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkSheafExact
public import StacksFrontier.Cotangent.BaseChangeQuasiIsoUnconditional
public import StacksFrontier.Cotangent.CotangentComplexHomologyNegOne
public import StacksFrontier.Cotangent.EtaleVanishing
public import StacksFrontier.Cotangent.HomologyZero
public import StacksFrontier.Cotangent.LocalCompleteIntersectionPerfectUnconditional
public import StacksFrontier.Cotangent.LocalizationUnconditional
public import StacksFrontier.Cotangent.PerfectVanishing
public import StacksFrontier.Cotangent.SheavesOfRings.BaseChangedCotangentDerived
public import StacksFrontier.Cotangent.SheavesOfRings.PointStalkCotangentComplex
public import StacksFrontier.Cotangent.SheavesOfRings.RingedSpaceExt
public import StacksFrontier.Cotangent.SheavesOfRings.RingedSpaceExtTruncation
public import StacksFrontier.Cotangent.SheavesOfRings.RingedSpaceHomologyZeroUnique
public import StacksFrontier.Cotangent.SheavesOfRings.RingedSpaceTransitivityTriangle
public import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctoriality
public import StacksFrontier.Cotangent.Triangle.ProductDescent
public import StacksFrontier.Deformation.RingedSpaceThickening.CotangentDeformationClassesTorsor
public import StacksFrontier.Deformation.RingedSpaceThickening.CotangentObstruction
public import StacksFrontier.Deformation.RingedSpaceThickening.CotangentObstructionCriterion
public import StacksFrontier.Deformation.RingedSpaceThickening.DeformationDiagram
public import StacksFrontier.Deformation.RingedSpaceThickening.FirstOrderIdealMapIso
public import StacksFrontier.Topology.Sheaves.Functors.Pullback.UnitOnSections
public import StacksFrontier.Deformation.RingedSpaceThickening.SolutionAlgebraExtensionBridge
public import StacksFrontier.Deformation.RingedSpaceThickening.SolutionClasses
public import StacksFrontier.RingTheory.CompleteIntersection.RingMap.Criteria
public import StacksFrontier.RingTheory.CompleteIntersection.Smooth
public import StacksFrontier.RingTheory.CompleteLocalRing.CohenStructureTheorem
public import StacksFrontier.RingTheory.FormallySmooth.LocalRings.LiftingCriterion
public import StacksFrontier.RingTheory.FormallySmooth.SpecialFibre
public import StacksFrontier.RingTheory.Kaehler.SmoothRingMapsInTheNoetherianCase
public import StacksFrontier.RingTheory.RegularLocalRing.Basic
public import StacksFrontier.RingTheory.Smooth.RegularRing
public import StacksFrontier.RingTheory.Smooth.SmoothAt
public import StacksFrontier.RingTheory.Smooth.Syntomic
public import StacksFrontier.Topology.Sheaves.Modules.Differentials
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
public import StacksFrontier.Topology.Sheaves.Modules.Exactness
public import StacksFrontier.Topology.Sheaves.Modules.Skyscraper
public import StacksFrontier.Topology.Sheaves.Modules.StalkSkyscraperAdjunction
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZero
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleExtensionByZeroExact
public import StacksFrontier.Topology.Sheaves.Stalk.Restrict

/-!
# Smoothness, LCI vanishing, and local stalk cotangent complex (§2.3–2.6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

/-! ### Section 4: Smoothness, LCI vanishing (`Ext² = 0`), and lifting over small extensions (Proposition 2.3) -/

section Prop23

attribute [local instance] HasDerivedCategory.standard

section CurveIntegrality

/-- Canonical `k`-algebra structure on the sections `Γ(C, U)` of a `k`-scheme over an open `U`. -/
@[instance_reducible]
def smoothCurveSectionAlgebra {k : Type u} [Field k] (C : SmoothCurve k)
    (U : C.toScheme.Opens) : Algebra k Γ(C.toScheme, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ U le_top).hom.toAlgebra

/-- Every affine open of a smooth curve `C` over `k` has smooth `k`-algebra of sections. -/
theorem smoothCurve_section_smooth {k : Type u} [Field k] (C : SmoothCurve k)
    (U : C.toScheme.Opens) (hU : IsAffineOpen U) :
    @Algebra.Smooth k _ ↥Γ(C.toScheme, U) _ (smoothCurveSectionAlgebra C U) := by
  have hsm : (C.str.appLE ⊤ U le_top).hom.Smooth :=
    @AlgebraicGeometry.Smooth.smooth_appLE C.toScheme (Spec (.of k)) C.str
      C.smoothRelDim.smooth ⊤ (isAffineOpen_top (Spec (.of k))) U hU le_top
  have hcomp : (((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ U le_top).hom).Smooth :=
    (RingHom.Smooth.propertyIsLocal.respectsIso.cancel_left_isIso
      (Scheme.ΓSpecIso (.of k)).inv (C.str.appLE ⊤ U le_top)).mpr hsm
  exact (@RingHom.smooth_algebraMap k ↥Γ(C.toScheme, U) _ _ (smoothCurveSectionAlgebra C U)).mp
    hcomp

/-- A localization of a regular ring at a prime is a domain. -/
theorem isDomain_stalk_of_smooth_ring {k R S : Type u} [Field k] [CommRing R] [Algebra k R]
    (hsm : Algebra.Smooth k R) (p : Ideal R) [p.IsPrime]
    [CommRing S] [Algebra R S] [IsLocalization.AtPrime S p] :
    IsDomain S := by
  have hreg : IsRegularRing R := Algebra.isRegularRing_of_smooth k R
  have hregloc : IsRegularLocalRing (Localization.AtPrime p) :=
    @IsRegularRing.isRegularLocalRing_localization R _ hreg p _
  have hdom : IsDomain (Localization.AtPrime p) :=
    @IsRegularLocalRing.isDomain (Localization.AtPrime p) _ hregloc
  exact (IsLocalization.algEquiv p.primeCompl S (Localization.AtPrime p)).toMulEquiv.isDomain _

/-- Every stalk `𝒪_{C, x}` of a smooth curve `C` over a field `k` is a domain. -/
theorem smoothCurve_stalk_isDomain {k : Type u} [Field k] (C : SmoothCurve k) (x : C.toScheme) :
    IsDomain (C.toScheme.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    C.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact @isDomain_stalk_of_smooth_ring k Γ(C.toScheme, U) (C.toScheme.presheaf.stalk x) _ _
    (smoothCurveSectionAlgebra C U) (smoothCurve_section_smooth C U hU)
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal (hU.primeIdealOf ⟨x, hxU⟩).isPrime _
    (TopCat.Presheaf.algebra_section_stalk C.toScheme.presheaf ⟨x, hxU⟩)
    (hU.isLocalization_stalk ⟨x, hxU⟩)

/-- Every smooth curve over a field is a reduced scheme. -/
instance smoothCurve_isReduced {k : Type u} [Field k] (C : SmoothCurve k) :
    IsReduced C.toScheme := by
  have hst : ∀ x : C.toScheme, _root_.IsReduced (C.toScheme.presheaf.stalk x) := fun x =>
    let hdom := smoothCurve_stalk_isDomain C x
    ⟨fun a ⟨n, hn⟩ => by
      induction n with
      | zero =>
        rw [pow_zero] at hn
        rcases hdom.exists_pair_ne with ⟨u, v, huv⟩
        exact False.elim (huv (by rw [← mul_one u, hn, mul_zero, ← mul_one v, hn, mul_zero]))
      | succ n ih =>
        rw [pow_succ] at hn
        exact (@mul_eq_zero _ _ hdom.to_noZeroDivisors _ _ |>.mp hn).elim ih id⟩
  exact @isReduced_of_isReduced_stalk C.toScheme hst

/-- Every affine open of a smooth curve has reduced sections ring. -/
theorem smoothCurve_section_isReduced {k : Type u} [Field k] (C : SmoothCurve k)
    (U : C.toScheme.Opens) : _root_.IsReduced Γ(C.toScheme, U) :=
  (smoothCurve_isReduced C).component_reduced U

/-- Every affine open of a smooth curve has Noetherian sections ring. -/
theorem smoothCurve_section_isNoetherian {k : Type u} [Field k] (C : SmoothCurve k)
    (U : C.toScheme.Opens) (hU : IsAffineOpen U) : IsNoetherianRing Γ(C.toScheme, U) :=
  @Algebra.FiniteType.isNoetherianRing k Γ(C.toScheme, U) _ _ (smoothCurveSectionAlgebra C U)
    (@Algebra.FiniteType.of_finitePresentation k Γ(C.toScheme, U) _ _ (smoothCurveSectionAlgebra C U)
      (@Algebra.Smooth.finitePresentation k _ Γ(C.toScheme, U) _ (smoothCurveSectionAlgebra C U)
        (smoothCurve_section_smooth C U hU))) inferInstance

/-- Any closed immersion is an affine morphism. -/
theorem isAffineHom_of_isClosedImmersion {X Y : Scheme} (f : X ⟶ Y) [IsClosedImmersion f] :
    IsAffineHom f := inferInstance

/-- Moving scalar multiplication across `⊗ₜ[R]` with explicit module instances. -/
theorem tensorProduct_smul_tmul {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (r : R) (x : M) (y : N) :
    (r • x) ⊗ₜ[R] y = x ⊗ₜ[R] (r • y) :=
  TensorProduct.smul_tmul r x y

/-- On a Noetherian reduced ring whose localization at a prime `p` is a domain, there exists
`f ∉ p` such that `Localization.Away f` is a domain. -/
theorem exists_notMem_isDomain_localizationAway {R : Type u} [CommRing R]
    [IsNoetherianRing R] [_root_.IsReduced R] (p : Ideal R) [p.IsPrime]
    (hpdom : IsDomain (Localization.AtPrime p)) :
    ∃ f : R, f ∉ p ∧ IsDomain (Localization.Away f) := by
  let q0 : Ideal R := Ideal.comap (algebraMap R (Localization.AtPrime p)) ⊥
  have hq0_prime : q0.IsPrime := Ideal.IsPrime.comap (algebraMap R (Localization.AtPrime p))
  have hq0_le : q0 ≤ p := fun x hx => by
    by_contra hxp
    have hunit : IsUnit (algebraMap R (Localization.AtPrime p) x) :=
      IsLocalization.map_units (Localization.AtPrime p) (⟨x, hxp⟩ : p.primeCompl)
    have hzero : algebraMap R (Localization.AtPrime p) x = 0 := Ideal.mem_bot.mp hx
    rw [hzero] at hunit
    exact zero_ne_one (isUnit_zero_iff.mp hunit)
  have hq0_uniq : ∀ q ∈ minimalPrimes R, q ≤ p → q = q0 := by
    intro q hq hqp
    have hQ : q0 ≤ q := by
      let e := IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime p) p
      let Pbot : { P : Ideal (Localization.AtPrime p) // P.IsPrime } := ⟨⊥, Ideal.isPrime_bot⟩
      let Pq : { P : Ideal (Localization.AtPrime p) // P.IsPrime } :=
        e.symm ⟨q, hq.1.1, hqp⟩
      have hleP : Pbot ≤ Pq := show (⊥ : Ideal (Localization.AtPrime p)) ≤ Pq.1 from bot_le
      have hleR : (e Pbot).1 ≤ (e Pq).1 := e.monotone hleP
      have hleft : (e Pbot).1 = q0 := rfl
      have hright : (e Pq).1 = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq.1.1, hqp⟩)
      rwa [hleft, hright] at hleR
    have hq' : Minimal (fun J : Ideal R => J.IsPrime ∧ ⊥ ≤ J) q := hq
    exact (hq'.eq_of_le ⟨hq0_prime, bot_le⟩ hQ).symm
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  let bad : Finset (Ideal R) := hfin.toFinset.filter fun q => q ≠ q0
  have hbad_not_le : ∀ q ∈ bad, ¬ q ≤ p := by
    intro q hq hqp
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hq
    exact hq.2 (hq0_uniq q hq.1 hqp)
  choose g hg_q hg_np using fun q : { q : Ideal R // q ∈ bad } =>
    IsConcreteLE.not_le_iff_exists.mp (hbad_not_le q.1 q.2)
  let f : R := ∏ q ∈ bad.attach, g q
  have hf_np : f ∉ p := by
    intro hfp
    have hp_prod : ∃ q ∈ bad.attach, g q ∈ p :=
      (Ideal.IsPrime.prod_mem_iff (p := p)).mp hfp
    obtain ⟨q, _, hgq⟩ := hp_prod
    exact hg_np q hgq
  have hf_mem : ∀ q ∈ minimalPrimes R, q ≠ q0 → f ∈ q := by
    intro q hq hne
    have hq_bad : q ∈ bad := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hq, hne⟩
    dsimp only [f]
    rw [← Finset.mul_prod_erase bad.attach (fun i => g i) (Finset.mem_attach bad ⟨q, hq_bad⟩)]
    exact Ideal.mul_mem_right _ _ (hg_q ⟨q, hq_bad⟩)
  have hf_mul_eq_zero : ∀ x ∈ q0, f * x = 0 := by
    intro x hx
    rw [← Ideal.mem_bot, show (⊥ : Ideal R) = 0 from rfl, ← nilradical_eq_zero R, nilradical_eq_sInf, Ideal.mem_sInf]
    intro q hq
    obtain ⟨m, hm_min, hm_le⟩ := @Ideal.exists_minimalPrimes_le R _ ⊥ q hq bot_le
    apply hm_le
    by_cases hmq : m = q0
    · rw [hmq]
      exact Ideal.mul_mem_left q0 f hx
    · exact Ideal.mul_mem_right x m (hf_mem m hm_min hmq)
  have hker_eq : ∀ x : R, algebraMap R (Localization.Away f) x = 0 ↔ x ∈ q0 := by
    intro x
    constructor
    · intro hx
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f)] at hx
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := hx
      have hmem : f ^ n * x ∈ q0 := by rw [hn]; exact q0.zero_mem
      rcases hq0_prime.mem_or_mem hmem with hfn | hx0
      · exact absurd (hq0_le (hq0_prime.mem_of_pow_mem n hfn)) hf_np
      · exact hx0
    · intro hx
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f)]
      exact ⟨⟨f, 1, pow_one f⟩, hf_mul_eq_zero x hx⟩
  refine ⟨f, hf_np, ?_⟩
  have hnt : Nontrivial (Localization.Away f) :=
    ⟨⟨0, 1, fun h01 => hq0_prime.ne_top ((Ideal.eq_top_iff_one q0).mpr
      ((hker_eq 1).mp (by simpa using h01.symm)))⟩⟩
  refine @NoZeroDivisors.to_isDomain _ _ hnt ⟨fun {a b} hab => ?_⟩
  obtain ⟨⟨ra, s1⟩, ha⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) a
  obtain ⟨⟨rb, s2⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) b
  dsimp only at ha hb
  have hmul0 : algebraMap R (Localization.Away f) (ra * rb) = 0 := by
    have h1 : IsLocalization.mk' (Localization.Away f) (ra * rb) (s1 * s2) = 0 := by
      rw [IsLocalization.mk'_mul, ha, hb]
      exact hab
    calc
      algebraMap R (Localization.Away f) (ra * rb) =
          IsLocalization.mk' (Localization.Away f) (ra * rb) (s1 * s2) *
            algebraMap R (Localization.Away f) ((s1 * s2 : Submonoid.powers f) : R) := by
        rw [mul_comm (IsLocalization.mk' (Localization.Away f) (ra * rb) (s1 * s2)),
          IsLocalization.mk'_spec']
      _ = 0 * algebraMap R (Localization.Away f) ((s1 * s2 : Submonoid.powers f) : R) :=
        congrArg (· * _) h1
      _ = 0 := zero_mul _
  have hmem : ra * rb ∈ q0 := (hker_eq _).mp hmul0
  rcases hq0_prime.mem_or_mem hmem with ha0 | hb0
  · left
    have h0 := (hker_eq ra).mpr ha0
    rw [← ha, IsLocalization.mk'_eq_mul_mk'_one, h0, zero_mul]
  · right
    have h0 := (hker_eq rb).mpr hb0
    rw [← hb, IsLocalization.mk'_eq_mul_mk'_one, h0, zero_mul]

/-- Every point `x` of a smooth curve `C` over a field has a nonempty irreducible open
neighborhood whose closure is irreducible. -/
theorem smoothCurve_exists_irreducible_nhd {k : Type u} [Field k] (C : SmoothCurve k)
    (x : C.toScheme) :
    ∃ (W : C.toScheme.Opens) (η : C.toScheme),
      x ∈ W ∧ η ∈ W ∧ (W : Set C.toScheme) ⊆ closure ({η} : Set C.toScheme) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    C.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hUa : IsAffineOpen U := hU
  let p := hUa.primeIdealOf ⟨x, hxU⟩
  have hnoeth : IsNoetherianRing Γ(C.toScheme, U) := smoothCurve_section_isNoetherian C U hUa
  have hred : _root_.IsReduced Γ(C.toScheme, U) := smoothCurve_section_isReduced C U
  let aUS : Algebra Γ(C.toScheme, U) (C.toScheme.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk C.toScheme.presheaf ⟨x, hxU⟩
  have hlocU : @IsLocalization.AtPrime Γ(C.toScheme, U) _ (C.toScheme.presheaf.stalk x) _
      aUS p.asIdeal p.isPrime :=
    hUa.isLocalization_stalk ⟨x, hxU⟩
  have hpdom : IsDomain (Localization.AtPrime p.asIdeal) :=
    @MulEquiv.isDomain (Localization.AtPrime p.asIdeal) (C.toScheme.presheaf.stalk x) _ _
      (smoothCurve_stalk_isDomain C x)
      (@IsLocalization.algEquiv Γ(C.toScheme, U) _ p.asIdeal.primeCompl
        (Localization.AtPrime p.asIdeal) _ _ _ (C.toScheme.presheaf.stalk x) _
        aUS hlocU).toMulEquiv
  obtain ⟨f, hf_np, hdom⟩ := exists_notMem_isDomain_localizationAway p.asIdeal hpdom
  let W : C.toScheme.Opens := C.toScheme.basicOpen f
  have hW_aff : IsAffineOpen W := hUa.basicOpen f
  have hW_le : W ≤ U := C.toScheme.basicOpen_le f
  have hx_mem : hUa.fromSpec p ∈ C.toScheme.basicOpen f := by
    change p ∈ hUa.fromSpec ⁻¹ᵁ C.toScheme.basicOpen f
    rwa [hUa.fromSpec_preimage_basicOpen]
  have hxW : x ∈ W := by
    have heq : hUa.fromSpec p = x := hUa.fromSpec_primeIdealOf ⟨x, hxU⟩
    change hUa.fromSpec p ∈ W at hx_mem
    rwa [heq] at hx_mem
  have hdomW : IsDomain Γ(C.toScheme, W) :=
    @MulEquiv.isDomain Γ(C.toScheme, W) (Localization.Away f) _ _ hdom
      (@IsLocalization.algEquiv Γ(C.toScheme, U) _ (Submonoid.powers f)
        (Localization.Away f) _ _ _ Γ(C.toScheme, W) _ _
        (hUa.isLocalization_basicOpen f)).symm.toMulEquiv
  let qbot : PrimeSpectrum Γ(C.toScheme, W) :=
    ⟨⊥, @Ideal.isPrime_bot _ _ hdomW.toNontrivial hdomW.to_noZeroDivisors⟩
  let η : C.toScheme := hW_aff.fromSpec qbot
  have hηW : η ∈ W := by
    rw [← SetLike.mem_coe, ← hW_aff.range_fromSpec]
    exact Set.mem_range_self qbot
  refine ⟨W, η, hxW, hηW, fun y hy => ?_⟩
  let py : PrimeSpectrum Γ(C.toScheme, W) := hW_aff.primeIdealOf ⟨y, hy⟩
  have hspec_all : qbot ⤳ py := (PrimeSpectrum.le_iff_specializes qbot py).mp bot_le
  have hy_eq : hW_aff.fromSpec py = y := hW_aff.fromSpec_primeIdealOf ⟨y, hy⟩
  have hmapW : η ⤳ y := hy_eq ▸ hspec_all.map hW_aff.fromSpec.continuous
  exact specializes_iff_mem_closure.mp hmapW

/-- Helper: in any irreducible open neighborhood `W` of a smooth curve containing `η₀`, the
closure of `{η₀}` contains `W`'s generic point and hence `W`. -/
theorem smoothCurve_irreducibleSpace {k : Type u} [Field k] (C : SmoothCurve k) :
    IrreducibleSpace C.toScheme := by
  obtain ⟨x0⟩ := (inferInstance : ConnectedSpace C.toScheme).toNonempty
  obtain ⟨W0, η0, -, hη0W0, hW0_sub⟩ := smoothCurve_exists_irreducible_nhd C x0
  let S : Set C.toScheme := closure ({η0} : Set C.toScheme)
  have hS_closed : IsClosed S := isClosed_closure
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨Wx, ηx, hxWx, _, hWx_sub⟩ := smoothCurve_exists_irreducible_nhd C x
    have hη0_in_Wx : η0 ∈ Wx := by
      by_contra hnot
      have hcl : S ⊆ (Wx : Set C.toScheme)ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hnot) Wx.2.isClosed_compl
      exact hcl hx hxWx
    have hηx_in_W0 : ηx ∈ W0 := by
      by_contra hnot
      have hcl : closure ({ηx} : Set C.toScheme) ⊆ (W0 : Set C.toScheme)ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hnot) W0.2.isClosed_compl
      exact hcl (hWx_sub hη0_in_Wx) hη0W0
    have hcl_sub : closure ({ηx} : Set C.toScheme) ⊆ S :=
      closure_minimal (Set.singleton_subset_iff.mpr (hW0_sub hηx_in_W0)) hS_closed
    exact ⟨Wx, hWx_sub.trans hcl_sub, Wx.2, hxWx⟩
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨η0, subset_closure rfl⟩
  exact (irreducibleSpace_def C.toScheme).mpr
    (Set.top_eq_univ.symm ▸ hS_univ ▸ isIrreducible_singleton.closure)

/-- Every smooth curve over a field is an integral scheme. -/
instance smoothCurve_isIntegral {k : Type u} [Field k] (C : SmoothCurve k) :
    IsIntegral C.toScheme :=
  @isIntegral_of_irreducibleSpace_of_isReduced C.toScheme
    (smoothCurve_isReduced C) (smoothCurve_irreducibleSpace C)

/-- Any free rank-`1` module over a nontrivial commutative ring is linearly equivalent to the
base ring. -/
def linearEquiv_self_of_rank_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Nontrivial R] [Module.Free R M] (hrank : Module.rank R M = 1) :
    M ≃ₗ[R] R := by
  let b := Module.Free.chooseBasis R M
  have hmk : Cardinal.mk (Module.Free.ChooseBasisIndex R M) = 1 := by
    rw [b.mk_eq_rank'', hrank]
  obtain ⟨hsub, hne⟩ := Cardinal.eq_one_iff_unique.mp hmk
  let u : Unique (Module.Free.ChooseBasisIndex R M) := ⟨⟨hne.some⟩, fun a => hsub.elim a hne.some⟩
  exact b.equivFun.trans (@LinearEquiv.funUnique (Module.Free.ChooseBasisIndex R M) R R u _ _ _)

/-- Helper: transporting `Ω[S/k] ≃ₗ[S] S` from a formally étale `IsStandardSmoothOfRelativeDimension 1`
ring `V → S`. -/
def stalkKaehlerEquivSelf {k V S : Type u} [Field k] [CommRing V] [CommRing S]
    [Algebra k V] [Algebra k S] [Algebra V S] [IsScalarTower k V S] [Nontrivial V]
    (hforV : Algebra.FormallyEtale V S)
    (hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 k V) :
    Ω[S⁄k] ≃ₗ[S] S :=
  let hfreeV : Module.Free V Ω[V⁄k] :=
    @Algebra.IsStandardSmooth.free_kaehlerDifferential k V _ _ _
      (@Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 k V _ _ _ hstd)
  let hrankV : Module.rank V Ω[V⁄k] = 1 :=
    @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential k V _ _ _ _ 1 hstd
  let eV : Ω[V⁄k] ≃ₗ[V] V := @linearEquiv_self_of_rank_one V Ω[V⁄k] _ _ _ _ hfreeV hrankV
  (@KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k V S _ _ _ _ _ _ _ hforV).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) eV).trans
      (TensorProduct.AlgebraTensorModule.rid V S S))

/-- Helper: `Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField S ⊗[R] Ω[R/k]) = 1`
when `R → S` and `V → S` are formally étale with `V` standard smooth of relative dimension `1`. -/
theorem finrank_residueField_kaehler_eq_one_of_stalk_aux {k R V S : Type u}
    [Field k] [CommRing R] [CommRing V] [CommRing S]
    [Algebra k R] [Algebra k V] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S]
    [Algebra V S] [IsScalarTower k V S]
    [Nontrivial V] [IsLocalRing S]
    (hforR : Algebra.FormallyEtale R S) (hforV : Algebra.FormallyEtale V S)
    (hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 k V) :
    Module.finrank (IsLocalRing.ResidueField S)
      (IsLocalRing.ResidueField S ⊗[R] Ω[R⁄k]) = 1 := by
  let eS : Ω[S⁄k] ≃ₗ[S] S := stalkKaehlerEquivSelf hforV hstd
  let eSR : (S ⊗[R] Ω[R⁄k]) ≃ₗ[S] S :=
    (@KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R S _ _ _ _ _ _ _ hforR).trans eS
  let κ := IsLocalRing.ResidueField S
  let eκ1 : (κ ⊗[S] (S ⊗[R] Ω[R⁄k])) ≃ₗ[κ] κ :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl κ κ) eSR).trans
      (TensorProduct.AlgebraTensorModule.rid S κ κ)
  let eκ2 : (κ ⊗[R] Ω[R⁄k]) ≃ₗ[κ] (κ ⊗[S] (S ⊗[R] Ω[R⁄k])) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S κ κ Ω[R⁄k]).symm
  rw [(eκ2.trans eκ1).finrank_eq]
  exact Module.finrank_self κ

/-- Helper: transferring `Module.finrank = 1` across an `R`-algebra equivalence between
residue fields. -/
theorem finrank_baseChange_of_algEquiv {R K₁ K₂ M : Type*} [CommRing R] [Field K₁] [Field K₂]
    [Algebra R K₁] [Algebra R K₂] [AddCommGroup M] [Module R M]
    (e : K₁ ≃ₐ[R] K₂) (h : Module.finrank K₂ (K₂ ⊗[R] M) = 1) :
    Module.finrank K₁ (K₁ ⊗[R] M) = 1 := by
  let aK : Algebra K₁ K₂ := e.toRingHom.toAlgebra
  have hst : @IsScalarTower R K₁ K₂ _ aK.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq R K₁ K₂ _ _ _ _ aK _ fun r => (e.commutes r).symm
  have hsmulComm : @SMulCommClass K₁ K₂ K₂ aK.toSMul inferInstance :=
    ⟨fun a b c => by
      change @algebraMap K₁ K₂ _ _ aK a * (b * c) = b * (@algebraMap K₁ K₂ _ _ aK a * c)
      rw [mul_left_comm]⟩
  have hstKK : @IsScalarTower K₁ K₂ K₂ aK.toSMul inferInstance aK.toSMul :=
    @IsScalarTower.of_algebraMap_eq' K₁ K₂ K₂ _ _ _ aK _ inferInstance rfl
  let eqv :=
    @TensorProduct.AlgebraTensorModule.cancelBaseChange R K₁ K₂ K₂ M
      _ _ _ _ _ _ _ aK.toModule _ hst _ hsmulComm _ _ aK hstKK
  have hrank : @Module.finrank K₂ (@TensorProduct K₁ _ K₂ (K₁ ⊗[R] M) _ _ aK.toModule _) _ _ _ =
      Module.finrank K₁ (K₁ ⊗[R] M) :=
    @Module.finrank_baseChange K₂ K₁ (K₁ ⊗[R] M) _ _ _ _ _ _ _ aK
  rw [← hrank]
  rw [eqv.finrank_eq, h]

/-- Helper: canonical `Γ(X, U)`-algebra structure on `X.presheaf.stalk x` via `U ∋ x`. -/
@[instance_reducible]
def stalkAlgebraOfMem {X : Scheme.{u}} {U : X.Opens} {x : X} (hx : x ∈ U) :
    Algebra Γ(X, U) (X.presheaf.stalk x) :=
  TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩

/-- Helper: `k`-algebra structure on `C.toScheme.presheaf.stalk x` from `C.str`. -/
@[instance_reducible]
def smoothCurveStalkAlgebra {k : Type u} [Field k] (C : SmoothCurve k) (x : C.toScheme) :
    Algebra k (C.toScheme.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
    C.toScheme.presheaf.Γgerm x).hom.toAlgebra

/-- Compatibility between `smoothCurveSectionAlgebra` + `stalkAlgebraOfMem` and
`smoothCurveStalkAlgebra`. -/
theorem smoothCurveStalkAlgebra_isScalarTower {k : Type u} [Field k] (C : SmoothCurve k)
    {U : C.toScheme.Opens} {x : C.toScheme} (hx : x ∈ U) :
    @IsScalarTower k Γ(C.toScheme, U) (C.toScheme.presheaf.stalk x)
      (smoothCurveSectionAlgebra C U).toSMul
      (stalkAlgebraOfMem hx).toSMul (smoothCurveStalkAlgebra C x).toSMul := by
  refine @IsScalarTower.mk k Γ(C.toScheme, U) (C.toScheme.presheaf.stalk x)
    (smoothCurveSectionAlgebra C U).toSMul
    (stalkAlgebraOfMem hx).toSMul (smoothCurveStalkAlgebra C x).toSMul fun c r m => ?_
  change (((stalkAlgebraOfMem hx).algebraMap)
    (((smoothCurveSectionAlgebra C U).algebraMap c) * r)) * m =
    ((smoothCurveStalkAlgebra C x).algebraMap c) * (((stalkAlgebraOfMem hx).algebraMap r) * m)
  rw [map_mul, mul_assoc]
  congr 1
  have hcomm : C.str.appLE ⊤ U le_top ≫ C.toScheme.presheaf.germ U x hx =
      C.str.appLE ⊤ ⊤ le_top ≫ C.toScheme.presheaf.Γgerm x := by
    dsimp only [Scheme.Hom.appLE, TopCat.Presheaf.Γgerm]
    rw [Category.assoc, Category.assoc]
    erw [C.toScheme.presheaf.germ_res, C.toScheme.presheaf.germ_res]
  exact RingHom.congr_fun
    (congrArg (fun φ : CommRingCat.of k ⟶ C.toScheme.presheaf.stalk x => φ.hom)
      (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) hcomm)) c

/-- Helper: local standard-smooth algebra of sections over `Spec k` (`S0 = ⊤`) for a point of a
smooth curve. -/
theorem smoothCurve_exists_isStandardSmooth_top {k : Type u} [Field k] (C : SmoothCurve k)
    (x : C.toScheme) :
    ∃ (V0 : C.toScheme.Opens) (_ : IsAffineOpen V0) (_ : x ∈ V0),
      @Algebra.IsStandardSmoothOfRelativeDimension 1 k ↥Γ(C.toScheme, V0) _ _
        (smoothCurveSectionAlgebra C V0) := by
  obtain ⟨S0, hS0, V0, hV0, hxV0, hVS0, hstd⟩ :=
    C.smoothRelDim.exists_isStandardSmoothOfRelativeDimension x
  have hS0_top : S0 = ⊤ := Opens.ext (Set.eq_univ_of_forall fun z => by
    have hz : C.str x ∈ S0 := hVS0 hxV0
    rw [Subsingleton.elim z (C.str x)]
    exact hz)
  subst hS0_top
  refine ⟨V0, hV0, hxV0, ?_⟩
  have hcomp : (((Scheme.ΓSpecIso (.of k)).inv ≫
      C.str.appLE ⊤ V0 le_top).hom).IsStandardSmoothOfRelativeDimension 1 := by
    have heq : C.str.appLE ⊤ V0 hVS0 = C.str.appLE ⊤ V0 le_top := rfl
    rw [← heq]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_left_isIso
      (Scheme.ΓSpecIso (.of k)).inv (C.str.appLE ⊤ V0 hVS0)).mpr hstd
  exact (@RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1 k ↥Γ(C.toScheme, V0) _ _
    (smoothCurveSectionAlgebra C V0)).mp hcomp

/-- Every prime of every affine open of a smooth curve over a field has height `≤ 1`. -/
theorem smoothCurve_affine_prime_height_le_one {k : Type u} [Field k] (C : SmoothCurve k)
    (U : C.toScheme.Opens) (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(C.toScheme, U)) :
    p.asIdeal.height ≤ 1 := by
  let aU := smoothCurveSectionAlgebra C U
  have hsm : @Algebra.Smooth k _ ↥Γ(C.toScheme, U) _ aU := smoothCurve_section_smooth C U hU
  have hft : @Algebra.FiniteType k ↥Γ(C.toScheme, U) _ _ aU :=
    @Algebra.FiniteType.of_finitePresentation k ↥Γ(C.toScheme, U) _ _ aU
      (@Algebra.Smooth.finitePresentation k _ ↥Γ(C.toScheme, U) _ aU hsm)
  let xU : ↥U := hU.isoSpec.inv p
  let x : C.toScheme := U.ι xU
  have hxU : x ∈ U := xU.2
  have hp_eq : hU.primeIdealOf ⟨x, hxU⟩ = p := by
    change hU.isoSpec.hom xU = p
    rw [← Scheme.Hom.comp_apply hU.isoSpec.inv hU.isoSpec.hom p, Iso.inv_hom_id]
    rfl
  let S := C.toScheme.presheaf.stalk x
  let aS := smoothCurveStalkAlgebra C x
  let aUS := stalkAlgebraOfMem hxU
  have hstU : @IsScalarTower k Γ(C.toScheme, U) S aU.toSMul aUS.toSMul aS.toSMul :=
    smoothCurveStalkAlgebra_isScalarTower C hxU
  have hlocU : @IsLocalization.AtPrime Γ(C.toScheme, U) _ S _ aUS p.asIdeal _ := by
    rw [← hp_eq]
    exact hU.isLocalization_stalk ⟨x, hxU⟩
  have hforU : @Algebra.FormallyEtale Γ(C.toScheme, U) S _ _ aUS :=
    @Algebra.FormallyEtale.of_isLocalization Γ(C.toScheme, U) S _ _ p.asIdeal.primeCompl aUS hlocU
  obtain ⟨V0, hV0, hxV0, hstd⟩ := smoothCurve_exists_isStandardSmooth_top C x
  let aV0 := smoothCurveSectionAlgebra C V0
  let aVS := stalkAlgebraOfMem hxV0
  have hstV : @IsScalarTower k Γ(C.toScheme, V0) S aV0.toSMul aVS.toSMul aS.toSMul :=
    smoothCurveStalkAlgebra_isScalarTower C hxV0
  let pV0 := hV0.primeIdealOf ⟨x, hxV0⟩
  have hlocV : @IsLocalization.AtPrime Γ(C.toScheme, V0) _ S _ aVS pV0.asIdeal _ :=
    hV0.isLocalization_stalk ⟨x, hxV0⟩
  have hforV : @Algebra.FormallyEtale Γ(C.toScheme, V0) S _ _ aVS :=
    @Algebra.FormallyEtale.of_isLocalization Γ(C.toScheme, V0) S _ _ pV0.asIdeal.primeCompl aVS hlocV
  have hnontrivV : Nontrivial Γ(C.toScheme, V0) :=
    @LocallyRingedSpace.component_nontrivial C.toScheme.toLocallyRingedSpace V0 ⟨x, hxV0⟩
  have hfin_stalk : Module.finrank (IsLocalRing.ResidueField S)
      (IsLocalRing.ResidueField S ⊗[Γ(C.toScheme, U)]
        @KaehlerDifferential k Γ(C.toScheme, U) _ _ aU) = 1 :=
    @finrank_residueField_kaehler_eq_one_of_stalk_aux k Γ(C.toScheme, U) Γ(C.toScheme, V0) S
      _ _ _ _ aU aV0 aS aUS hstU aVS hstV hnontrivV _ hforU hforV hstd
  let eqvLoc : @AlgEquiv Γ(C.toScheme, U) (Localization.AtPrime p.asIdeal) S _ _ _ _ aUS :=
    @IsLocalization.algEquiv Γ(C.toScheme, U) _ p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal) _ _ _ S _ aUS hlocU
  let aResS : Algebra Γ(C.toScheme, U) (IsLocalRing.ResidueField S) :=
    @IsLocalRing.ResidueField.algebra S _ _ Γ(C.toScheme, U) _ aUS
  let eqvRes : @AlgEquiv Γ(C.toScheme, U) p.asIdeal.ResidueField (IsLocalRing.ResidueField S)
      _ _ _ _ aResS :=
    { __ := IsLocalRing.ResidueField.mapEquiv eqvLoc.toRingEquiv
      commutes' := fun r => by
        change IsLocalRing.ResidueField.map (eqvLoc : Localization.AtPrime p.asIdeal →+* S)
            (IsLocalRing.residue (Localization.AtPrime p.asIdeal)
              (algebraMap Γ(C.toScheme, U) (Localization.AtPrime p.asIdeal) r)) =
          IsLocalRing.residue S (@algebraMap Γ(C.toScheme, U) S _ _ aUS r)
        rw [IsLocalRing.ResidueField.map_residue]
        exact congrArg (IsLocalRing.residue S) (eqvLoc.commutes r) }
  have hfin_p : @Module.finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[Γ(C.toScheme, U)]
        @KaehlerDifferential k Γ(C.toScheme, U) _ _ aU) _ _ _ = 1 :=
    @finrank_baseChange_of_algEquiv Γ(C.toScheme, U) p.asIdeal.ResidueField
      (IsLocalRing.ResidueField S) (@KaehlerDifferential k Γ(C.toScheme, U) _ _ aU)
      _ _ _ _ aResS _ _ eqvRes hfin_stalk
  have hsm_at : @Algebra.IsSmoothAt k Γ(C.toScheme, U) _ _ aU p.asIdeal _ :=
    @Algebra.FormallySmooth.comp k _ Γ(C.toScheme, U) _ aU (Localization.AtPrime p.asIdeal)
      _ _ _ _ (@Algebra.Smooth.formallySmooth k _ ↥Γ(C.toScheme, U) _ aU hsm)
      (@Algebra.FormallySmooth.of_isLocalization Γ(C.toScheme, U) (Localization.AtPrime p.asIdeal)
        _ _ p.asIdeal.primeCompl _ _)
  have hdim_eq : ((@Module.finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[Γ(C.toScheme, U)]
        @KaehlerDifferential k Γ(C.toScheme, U) _ _ aU) _ _ _ : ℕ∞) : WithBot ℕ∞) =
      TopologicalSpace.localKrullDim (PrimeSpectrum Γ(C.toScheme, U)) p :=
    ((@Algebra.isSmoothAt_tfae_localKrullDim_and_isRegularLocalRing k ↥Γ(C.toScheme, U) _ _ aU hft
      p (Localization.AtPrime p.asIdeal) _ _ inferInstance).1.out 1 3).mp hsm_at
  have hformula := @PrimeSpectrum.localKrullDim_eq_height_add_trdeg_residueField
    k _ Γ(C.toScheme, U) _ aU hft p
  rw [hfin_p] at hdim_eq
  rw [← hdim_eq] at hformula
  have hsum : p.asIdeal.height + Cardinal.toENat (Algebra.trdeg k p.asIdeal.ResidueField) = 1 :=
    WithBot.coe_inj.mp hformula.symm
  exact le_trans le_self_add hsum.le

/-- Helper: maximal ideals have finite residue field over the ring. -/
theorem ideal_residueField_finite_of_isMaximal {R : Type*} [CommRing R]
    (I : Ideal R) [I.IsMaximal] : Module.Finite R I.ResidueField :=
  inferInstance

/-- Helper: transitivity of `Algebra.FiniteType` with explicit algebra instances. -/
theorem algebra_finiteType_trans {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.FiniteType R S] [Algebra.FiniteType S T] : Algebra.FiniteType R T :=
  Algebra.FiniteType.trans (S := S) inferInstance inferInstance

/-- For an affine open `U ⊆ X` and a morphism `str : X ⟶ Spec (.of B)`, `hU.fromSpec ≫ str`
equals `Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ str.appLE ⊤ U le_top)`. -/
theorem isAffineOpen_fromSpec_comp {B : Type u} [CommRing B] {X : Scheme.{u}}
    (U : X.Opens) (hU : IsAffineOpen U) (str : X ⟶ Spec (.of B)) :
    hU.fromSpec ≫ str = Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ str.appLE ⊤ U le_top) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec str (isAffineOpen_top (Spec (.of B))) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

/-- In an affine open `U` of a smooth curve `C` over `k` and a nonzero `g : Γ(C, U)`, every
point of `U \ C.basicOpen g` corresponds to a minimal prime over `(g)` and is closed; hence
`U \ C.basicOpen g` is finite and consists of closed points. -/
theorem smoothCurve_finite_notMem_basicOpen {k : Type u} [Field k] (C : SmoothCurve k)
    {U : C.toScheme.Opens} (hU : IsAffineOpen U) (hneU : (U : Set C.toScheme).Nonempty)
    (g : Γ(C.toScheme, U)) (hg : g ≠ 0) :
    ∃ R : Finset C.toScheme, (∀ x ∈ R, IsClosed ({x} : Set C.toScheme)) ∧
      (∀ x : C.toScheme, x ∈ U → x ∉ C.toScheme.basicOpen g → x ∈ R) := by
  classical
  have hneU' : Nonempty U := ⟨⟨hneU.some, hneU.some_mem⟩⟩
  have hdom : IsDomain Γ(C.toScheme, U) :=
    @IsIntegral.component_integral C.toScheme (smoothCurve_isIntegral C) U hneU'
  have hnoeth : IsNoetherianRing Γ(C.toScheme, U) := smoothCurve_section_isNoetherian C U hU
  have hmin_fin : (Ideal.span ({g} : Set Γ(C.toScheme, U))).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing Γ(C.toScheme, U) (Ideal.span {g})
  let primes : Finset (PrimeSpectrum Γ(C.toScheme, U)) :=
    hmin_fin.toFinset.attach.image fun q => ⟨q.1, (hmin_fin.mem_toFinset.mp q.2).1.1⟩
  let R : Finset C.toScheme := primes.image fun p => U.ι (hU.isoSpec.inv p)
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (by simpa only [R] using hx)
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    have hqmin := hmin_fin.mem_toFinset.mp q.2
    have hq_ne_bot : q.1 ≠ ⊥ := fun hbot => by
      have hmem : g ∈ (⊥ : Ideal Γ(C.toScheme, U)) := by
        rw [← hbot]
        exact hqmin.1.2 (Ideal.subset_span (Set.mem_singleton g))
      exact hg (Ideal.mem_bot.mp hmem)
    have hq_max : q.1.IsMaximal := by
      refine Ideal.isMaximal_def.mpr ⟨hqmin.1.1.ne_top, fun J hqJ => ?_⟩
      by_contra hJn
      obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJn
      have hbot_lt : (⟨⊥, @Ideal.isPrime_bot _ _ hdom.toNontrivial hdom.to_noZeroDivisors⟩ :
            PrimeSpectrum Γ(C.toScheme, U)) <
          ⟨q.1, hqmin.1.1⟩ :=
        lt_of_le_of_ne bot_le (fun h => hq_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm)
      have hq_lt : (⟨q.1, hqmin.1.1⟩ : PrimeSpectrum Γ(C.toScheme, U)) <
          ⟨M, hMmax.isPrime⟩ := by
        change q.1 < M
        exact lt_of_lt_of_le hqJ hJM
      have hheight_ge : 2 ≤
          (⟨M, hMmax.isPrime⟩ : PrimeSpectrum Γ(C.toScheme, U)).asIdeal.height := by
        have h1 : 1 ≤ Order.height (⟨q.1, hqmin.1.1⟩ : PrimeSpectrum Γ(C.toScheme, U)) := by
          have := Order.height_add_one_le hbot_lt
          exact le_trans (by simp) this
        have h2 : Order.height (⟨q.1, hqmin.1.1⟩ : PrimeSpectrum Γ(C.toScheme, U)) + 1 ≤
            Order.height (⟨M, hMmax.isPrime⟩ : PrimeSpectrum Γ(C.toScheme, U)) :=
          Order.height_add_one_le hq_lt
        have h11 : (2 : ℕ∞) ≤
            Order.height (⟨q.1, hqmin.1.1⟩ : PrimeSpectrum Γ(C.toScheme, U)) + 1 :=
          le_trans (by norm_num) (add_le_add h1 (le_refl 1))
        rw [PrimeSpectrum.height_eq_orderHeight]
        exact le_trans h11 h2
      have hheight_le := smoothCurve_affine_prime_height_le_one C U hU ⟨M, hMmax.isPrime⟩
      exact absurd (le_trans hheight_ge hheight_le) (by decide)
    let aU := smoothCurveSectionAlgebra C U
    let φ : Γ(C.toScheme, U) →+* q.1.ResidueField := algebraMap Γ(C.toScheme, U) q.1.ResidueField
    let aKq : Algebra k q.1.ResidueField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ U le_top ≫ CommRingCat.ofHom φ).hom.toAlgebra
    have hst_q : @IsScalarTower k Γ(C.toScheme, U) q.1.ResidueField
        aU.toSMul (inferInstance : Algebra Γ(C.toScheme, U) q.1.ResidueField).toSMul aKq.toSMul :=
      @IsScalarTower.of_algebraMap_eq' k Γ(C.toScheme, U) q.1.ResidueField _ _ _ aU
        (inferInstance : Algebra Γ(C.toScheme, U) q.1.ResidueField) aKq rfl
    have hmod_fin_R : Module.Finite Γ(C.toScheme, U) q.1.ResidueField :=
      @ideal_residueField_finite_of_isMaximal Γ(C.toScheme, U) _ q.1 hq_max
    have hft_U : @Algebra.FiniteType k ↥Γ(C.toScheme, U) _ _ aU :=
      @Algebra.FiniteType.of_finitePresentation k ↥Γ(C.toScheme, U) _ _ aU
        (@Algebra.Smooth.finitePresentation k _ ↥Γ(C.toScheme, U) _ aU
          (smoothCurve_section_smooth C U hU))
    have hft_q : @Algebra.FiniteType k q.1.ResidueField _ _ aKq :=
      @algebra_finiteType_trans k Γ(C.toScheme, U) q.1.ResidueField _ _ _ aU
        (inferInstance : Algebra Γ(C.toScheme, U) q.1.ResidueField) aKq hst_q hft_U
        (@Module.Finite.finiteType Γ(C.toScheme, U) q.1.ResidueField _ _ _ hmod_fin_R)
    have hfin_q : @Module.Finite k q.1.ResidueField _ _ aKq.toModule :=
      @finite_of_finite_type_of_isJacobsonRing k q.1.ResidueField _ _ aKq _ hft_q
    let fx : Spec (CommRingCat.of q.1.ResidueField) ⟶ C.toScheme :=
      Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
    have hfin_alg : ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ U le_top ≫
        CommRingCat.ofHom φ).hom.Finite := by
      change (φ.comp ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ U le_top).hom).Finite
      exact (@RingHom.finite_algebraMap k q.1.ResidueField _ _ aKq).mpr hfin_q
    have hfx_str_eq : fx ≫ C.str =
        Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ U le_top ≫
          CommRingCat.ofHom φ) := by
      dsimp [fx]
      rw [Category.assoc, isAffineOpen_fromSpec_comp U hU C.str, ← Spec.map_comp, Category.assoc]
    have hcomp_fin : IsFinite (fx ≫ C.str) := by
      rw [hfx_str_eq, IsFinite.SpecMap_iff]
      exact hfin_alg
    have hfx_fin : IsFinite fx := IsFinite.of_comp fx C.str
    have hfx_closed : IsClosed (Set.range fx) :=
      (@Scheme.Hom.isClosedMap _ _ fx inferInstance).isClosed_range
    have hrange : Set.range fx = {U.ι (hU.isoSpec.inv ⟨q.1, hqmin.1.1⟩)} := by
      ext z
      rw [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, rfl⟩
        have hw : w = ⟨⊥, Ideal.isPrime_bot⟩ :=
          Subsingleton.elim w ⟨⊥, Ideal.isPrime_bot⟩
        subst hw
        have hker : (Spec.map (CommRingCat.ofHom φ)) ⟨⊥, Ideal.isPrime_bot⟩ =
            ⟨q.1, hqmin.1.1⟩ :=
          PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField q.1)
        change hU.fromSpec ((Spec.map (CommRingCat.ofHom φ)) ⟨⊥, Ideal.isPrime_bot⟩) = _
        rw [hker]
        rfl
      · rintro rfl
        refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
        have hker : (Spec.map (CommRingCat.ofHom φ)) ⟨⊥, Ideal.isPrime_bot⟩ =
            ⟨q.1, hqmin.1.1⟩ :=
          PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField q.1)
        change hU.fromSpec ((Spec.map (CommRingCat.ofHom φ)) ⟨⊥, Ideal.isPrime_bot⟩) = _
        rw [hker]
        rfl
    rwa [← hrange]
  · intro x hxU hxn
    let p0 := hU.primeIdealOf ⟨x, hxU⟩
    have hgp : g ∈ p0.asIdeal := by
      by_contra hgn
      have hp_basic : p0 ∈ PrimeSpectrum.basicOpen g := hgn
      rw [← hU.fromSpec_preimage_basicOpen] at hp_basic
      have hfp : hU.fromSpec p0 = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
      change hU.fromSpec p0 ∈ C.toScheme.basicOpen g at hp_basic
      rw [hfp] at hp_basic
      exact hxn hp_basic
    obtain ⟨q, hqmin, hqp⟩ := Ideal.exists_minimalPrimes_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgp))
    have hq_ne_bot : q ≠ ⊥ := fun hbot => by
      have hmem : g ∈ (⊥ : Ideal Γ(C.toScheme, U)) := by
        rw [← hbot]
        exact hqmin.1.2 (Ideal.subset_span (Set.mem_singleton g))
      exact hg (Ideal.mem_bot.mp hmem)
    have hq_eq : q = p0.asIdeal := by
      by_contra hne
      have hlt1 : (⟨⊥, @Ideal.isPrime_bot _ _ hdom.toNontrivial hdom.to_noZeroDivisors⟩ : PrimeSpectrum Γ(C.toScheme, U)) <
          ⟨q, hqmin.1.1⟩ := lt_of_le_of_ne bot_le (fun h => hq_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm)
      have hlt2 : (⟨q, hqmin.1.1⟩ : PrimeSpectrum Γ(C.toScheme, U)) < p0 :=
        lt_of_le_of_ne hqp (fun h => hne (congrArg PrimeSpectrum.asIdeal h))
      have hheight_ge : 2 ≤ p0.asIdeal.height := by
        have h1 : 1 ≤ Order.height (⟨q, hqmin.1.1⟩ : PrimeSpectrum Γ(C.toScheme, U)) :=
          le_trans (by simp) (Order.height_add_one_le hlt1)
        have h2 : Order.height (⟨q, hqmin.1.1⟩ : PrimeSpectrum Γ(C.toScheme, U)) + 1 ≤
            Order.height p0 := Order.height_add_one_le hlt2
        rw [PrimeSpectrum.height_eq_orderHeight]
        calc
          (2 : ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
          _ ≤ Order.height (⟨q, hqmin.1.1⟩ : PrimeSpectrum Γ(C.toScheme, U)) + 1 :=
              add_le_add h1 le_rfl
          _ ≤ Order.height p0 := h2
      exact absurd (le_trans hheight_ge (smoothCurve_affine_prime_height_le_one C U hU p0)) (by decide)
    refine Finset.mem_image.mpr ⟨p0, Finset.mem_image.mpr ⟨⟨q, hmin_fin.mem_toFinset.mpr hqmin⟩, Finset.mem_attach _ _, ?_⟩, ?_⟩
    · exact PrimeSpectrum.ext hq_eq
    · change hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x
      exact hU.fromSpec_primeIdealOf ⟨x, hxU⟩

end CurveIntegrality

section GenericEtale

/-- Helper: `Module.Finite P S` induces `Module.Finite S Ω[S/P]`. -/
theorem kaehler_finite_of_finite {P S : Type u} [CommRing P] [CommRing S] [Algebra P S]
    (hfin : Module.Finite P S) : Module.Finite S Ω[S⁄P] :=
  @KaehlerDifferential.finite P S _ _ _
    (@Algebra.EssFiniteType.of_finiteType P S _ _ _ (@Module.Finite.finiteType P S _ _ _ hfin))

/-- Helper: a flat algebra over a domain into a nontrivial ring is injective. -/
theorem algebraMap_injective_of_flat_of_isDomain {P S : Type u} [CommRing P] [CommRing S]
    [Algebra P S] [IsDomain P] [Nontrivial S] [Module.Flat P S] :
    Function.Injective (algebraMap P S) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hmul : Function.Injective (LinearMap.mulLeft P p) :=
    fun a b hab => mul_left_cancel₀ hp0 hab
  have hinj : Function.Injective (LinearMap.lTensor S (LinearMap.mulLeft P p)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.mulLeft P p) hmul
  have hzero : LinearMap.lTensor S (LinearMap.mulLeft P p) (1 ⊗ₜ[P] 1) =
      LinearMap.lTensor S (LinearMap.mulLeft P p) 0 := by
    rw [map_zero, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mul_one,
      ← mul_one p, ← smul_eq_mul, ← TensorProduct.smul_tmul, Algebra.smul_def,
      hp, zero_mul, TensorProduct.zero_tmul]
  have h10 : (1 ⊗ₜ[P] (1 : P) : S ⊗[P] P) = 0 := hinj hzero
  have h11 : (TensorProduct.rid P S) (1 ⊗ₜ[P] (1 : P)) = (TensorProduct.rid P S) 0 :=
    congrArg (TensorProduct.rid P S) h10
  simp at h11

/-- Helper: canonical `FractionRing P`-algebra structure on `FractionRing S` for an injective map
of domains `P → S`. -/
theorem nonZeroDivisors_le_comap_of_injective {P S : Type u} [CommRing P] [CommRing S]
    [Algebra P S] [IsDomain P] [IsDomain S] (hinj : Function.Injective (algebraMap P S)) :
    nonZeroDivisors P ≤ Submonoid.comap (algebraMap P S) (nonZeroDivisors S) := by
  intro s hs
  simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hs ⊢
  intro h0
  exact hs (hinj (h0.trans (map_zero (algebraMap P S)).symm))

/-- Helper: canonical `FractionRing P`-algebra structure on `FractionRing S` for an injective map
of domains `P → S`. -/
@[instance_reducible]
def fractionRingAlgebraOfInjective {P S : Type u} [CommRing P] [CommRing S] [Algebra P S]
    [IsDomain P] [IsDomain S] (hinj : Function.Injective (algebraMap P S)) :
    Algebra (FractionRing P) (FractionRing S) :=
  (IsLocalization.map (S := FractionRing P) (M := nonZeroDivisors P)
    (T := nonZeroDivisors S) (FractionRing S) (algebraMap P S)
    (nonZeroDivisors_le_comap_of_injective hinj)).toAlgebra

/-- Compatibility of `FractionRing P → FractionRing S` as an `IsScalarTower P (FractionRing P) (FractionRing S)`. -/
theorem fractionRingAlgebraOfInjective_isScalarTower {P S : Type u} [CommRing P] [CommRing S]
    [Algebra P S] [IsDomain P] [IsDomain S] (hinj : Function.Injective (algebraMap P S)) :
    @IsScalarTower P (FractionRing P) (FractionRing S) _
      (fractionRingAlgebraOfInjective hinj).toSMul _ := by
  refine @IsScalarTower.of_algebraMap_eq' P (FractionRing P) (FractionRing S) _ _ _ _
    (fractionRingAlgebraOfInjective hinj) _ ?_
  refine RingHom.ext fun p => ?_
  change algebraMap P (FractionRing S) p =
    (IsLocalization.map (S := FractionRing P) (M := nonZeroDivisors P)
      (T := nonZeroDivisors S) (FractionRing S) (algebraMap P S)
      (nonZeroDivisors_le_comap_of_injective hinj))
      (algebraMap P (FractionRing P) p)
  rw [IsLocalization.map_eq, ← IsScalarTower.algebraMap_apply P S (FractionRing S)]

/-- Helper: `FractionRing S` is algebraic over `FractionRing P` given the tower. -/
theorem isIntegral_fractionRing_of_finite_aux {P S : Type u} [CommRing P] [CommRing S]
    [Algebra P S] [IsDomain P] [IsDomain S] [Module.Finite P S]
    [Algebra (FractionRing P) (FractionRing S)]
    [IsScalarTower P (FractionRing P) (FractionRing S)] :
    Algebra.IsIntegral (FractionRing P) (FractionRing S) := by
  refine Algebra.isAlgebraic_iff_isIntegral.mp ⟨fun x => ?_⟩
  obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hrK_int : IsIntegral (FractionRing P) (algebraMap S (FractionRing S) r) :=
    (Algebra.IsIntegral.isIntegral (R := P) r).algebraMap.tower_top
  have hsK_int : IsIntegral (FractionRing P) (algebraMap S (FractionRing S) s) :=
    (Algebra.IsIntegral.isIntegral (R := P) s).algebraMap.tower_top
  have hrK : IsAlgebraic (FractionRing P) (algebraMap S (FractionRing S) r) :=
    hrK_int.isAlgebraic
  have hsK : IsAlgebraic (FractionRing P) (algebraMap S (FractionRing S) s) :=
    hsK_int.isAlgebraic
  rw [div_eq_mul_inv]
  exact hrK.mul hsK.inv

/-- Helper: `FractionRing S` is algebraic (hence integral) over `FractionRing P` whenever `S` is
finite over `P`. -/
theorem isIntegral_fractionRing_of_finite {P S : Type u} [CommRing P] [CommRing S]
    [Algebra P S] [IsDomain P] [IsDomain S] [Module.Finite P S]
    (hinj : Function.Injective (algebraMap P S)) :
    @Algebra.IsIntegral (FractionRing P) (FractionRing S) _ _
      (fractionRingAlgebraOfInjective hinj) :=
  @isIntegral_fractionRing_of_finite_aux P S _ _ _ _ _ _
    (fractionRingAlgebraOfInjective hinj) (fractionRingAlgebraOfInjective_isScalarTower hinj)

/-- Helper: `Subsingleton Ω[T/S]` follows from `Subsingleton Ω[T/R]` for a tower `R → S → T`. -/
theorem subsingleton_kaehler_of_subsingleton_base {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (h : Subsingleton Ω[T⁄R]) : Subsingleton Ω[T⁄S] :=
  (KaehlerDifferential.map_surjective (R := R) (S := S) (B := T)).subsingleton

/-- Helper: if `Ω[K₁/R] = 0` and `Ω[K₂/K₁] = 0` in a tower `R → K₁ → K₂`, then `Ω[K₂/R] = 0`. -/
theorem subsingleton_kaehler_of_subsingleton_tower {R K₁ K₂ : Type*} [CommRing R]
    [CommRing K₁] [CommRing K₂] [Algebra R K₁] [Algebra K₁ K₂] [Algebra R K₂]
    [IsScalarTower R K₁ K₂] (h1 : Subsingleton Ω[K₁⁄R]) (h2 : Subsingleton Ω[K₂⁄K₁]) :
    Subsingleton Ω[K₂⁄R] := by
  refine ⟨fun x y => ?_⟩
  have hex := KaehlerDifferential.exact_mapBaseChange_map R K₁ K₂
  have hw0 : ∀ w : K₂ ⊗[K₁] Ω[K₁⁄R], w = 0 := fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul a b => rw [h1.elim b 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  have hzero : ∀ z : Ω[K₂⁄R], z = 0 := fun z => by
    have hmapz : KaehlerDifferential.map R K₁ K₂ K₂ z = 0 := h2.elim _ _
    obtain ⟨w, hw⟩ := (hex z).mp hmapz
    rw [hw0 w, map_zero] at hw
    exact hw.symm
  rw [hzero x, hzero y]

/-- Helper: if `S` is a finite flat `P`-algebra of domains over a characteristic-`0` field `k`,
then `Ω[FractionRing S / FractionRing P] = 0`. -/
theorem subsingleton_kaehler_fractionRing_of_finite_domains {k P S : Type u} [Field k] [CharZero k]
    [CommRing P] [CommRing S] [Algebra k P] [Algebra k S] [Algebra P S]
    [IsScalarTower k P S] [IsDomain P] [IsDomain S] [Module.Finite P S]
    (hinj : Function.Injective (algebraMap P S)) :
    @Subsingleton (@KaehlerDifferential (FractionRing P) (FractionRing S) _ _
      (fractionRingAlgebraOfInjective hinj)) := by
  have hchar0_P : CharZero P :=
    (RingHom.charZero_iff (RingHom.injective (algebraMap k P))).mp inferInstance
  have hchar0_KP : CharZero (FractionRing P) :=
    (RingHom.charZero_iff (IsFractionRing.injective P (FractionRing P))).mp hchar0_P
  have hint := isIntegral_fractionRing_of_finite hinj
  have hsep : @Algebra.IsSeparable (FractionRing P) (FractionRing S) _ _
      (fractionRingAlgebraOfInjective hinj) :=
    @Algebra.IsSeparable.of_integral (FractionRing P) _ (FractionRing S) _
      (fractionRingAlgebraOfInjective hinj) _ hint hchar0_KP
  have hfor : @Algebra.FormallyEtale (FractionRing P) (FractionRing S) _ _
      (fractionRingAlgebraOfInjective hinj) :=
    @Algebra.FormallyEtale.of_isSeparable (FractionRing P) (FractionRing S) _ _
      (fractionRingAlgebraOfInjective hinj) hsep
  exact @Algebra.FormallyEtale.subsingleton_kaehlerDifferential (FractionRing P) (FractionRing S)
    _ _ (fractionRingAlgebraOfInjective hinj) hfor

/-- Helper: for a finite flat morphism `P → S` of domains over a characteristic-`0` field `k`,
there exists a nonzero element `g : S` annihilating `Ω[S/P]`. -/
theorem exists_ne_zero_annihilate_kaehler_of_finite_domains {k P S : Type u} [Field k] [CharZero k]
    [CommRing P] [CommRing S] [Algebra k P] [Algebra k S] [Algebra P S]
    [IsScalarTower k P S] [IsDomain P] [IsDomain S] [Module.Finite P S] [Module.Flat P S] :
    ∃ g : S, g ≠ 0 ∧ ∀ ω : Ω[S⁄P], g • ω = 0 := by
  have hinj : Function.Injective (algebraMap P S) := algebraMap_injective_of_flat_of_isDomain
  have hst := fractionRingAlgebraOfInjective_isScalarTower hinj
  have hsubKP : @Subsingleton (@KaehlerDifferential (FractionRing P) (FractionRing S) _ _
      (fractionRingAlgebraOfInjective hinj)) :=
    @subsingleton_kaehler_fractionRing_of_finite_domains k P S _ _ _ _ _ _ _ _ _ _ _ hinj
  have hforP : Algebra.FormallyEtale P (FractionRing P) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have hsubKPP : Subsingleton Ω[(FractionRing P)⁄P] :=
    Algebra.FormallyEtale.subsingleton_kaehlerDifferential
  have hsubKSP : Subsingleton Ω[(FractionRing S)⁄P] :=
    @subsingleton_kaehler_of_subsingleton_tower P (FractionRing P) (FractionRing S)
      _ _ _ _ (fractionRingAlgebraOfInjective hinj) _ hst hsubKPP hsubKP
  have hforS : Algebra.FormallyEtale S (FractionRing S) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  have hsub_ten : Subsingleton ((FractionRing S) ⊗[S] Ω[S⁄P]) :=
    (@KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale P S (FractionRing S)
      _ _ _ _ _ _ _ hforS).toEquiv.subsingleton
  have hfinΩ : Module.Finite S Ω[S⁄P] := kaehler_finite_of_finite inferInstance
  obtain ⟨T, hT⟩ := hfinΩ.fg_top
  have hann : ∀ ω ∈ T, ∃ s : nonZeroDivisors S, (s : S) • ω = 0 := by
    intro ω _
    have h0 : (1 : FractionRing S) ⊗ₜ[S] ω = 0 := hsub_ten.elim _ _
    exact (IsLocalizedModule.eq_zero_iff (nonZeroDivisors S)
      (TensorProduct.mk S (FractionRing S) Ω[S⁄P] 1)).mp h0
  choose s hs using fun ω : { ω : Ω[S⁄P] // ω ∈ T } => hann ω.1 ω.2
  let g : S := ∏ ω ∈ T.attach, (s ω : S)
  have hg_nz : g ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ω _ => ?_
    exact nonZeroDivisors.ne_zero (s ω).2
  refine ⟨g, hg_nz, fun ω => ?_⟩
  have hmem : ω ∈ (⊤ : Submodule S Ω[S⁄P]) := Submodule.mem_top
  rw [← hT] at hmem
  refine Submodule.span_induction (p := fun z _ => g • z = 0) ?_ ?_ ?_ ?_ hmem
  · intro x hx
    have hdvd : (s ⟨x, hx⟩ : S) ∣ g :=
      Finset.dvd_prod_of_mem (fun i => (s i : S)) (Finset.mem_attach T ⟨x, hx⟩)
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, mul_comm, mul_smul, hs ⟨x, hx⟩, smul_zero]
  · simp
  · intro a b _ _ ha hb
    rw [smul_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [smul_comm, ha, smul_zero]

/-- The canonical `𝒪_{Y, f x}`-algebra structure on `𝒪_{X, x}` induced by a scheme morphism
`f : X ⟶ Y`. -/
@[instance_reducible]
def schemeStalkAlgebra {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
  (f.stalkMap x).hom.toAlgebra

/-- The `Γ(Y, V)`-algebra structure on `Γ(X, W)` for `W ≤ f ⁻¹ᵁ V`. -/
@[instance_reducible]
def sectionAppAlgebra {X Y : Scheme.{u}} (f : X ⟶ Y) {V : Y.Opens} {W : X.Opens}
    (hWV : W ≤ f ⁻¹ᵁ V) : Algebra Γ(Y, V) Γ(X, W) :=
  (f.appLE V W hWV).hom.toAlgebra

/-- Helper: every cover of smooth curves over a field `k` of characteristic `0` admits a finite
set `R` of closed points outside which the stalk differentials vanish (`Ω[𝒪_{C,x}/𝒪_{D,π x}] = 0`). -/
theorem curveCover_exists_finite_closed_support_etale {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} (π : CurveCover k C D) :
    ∃ R : Finset C.toScheme, (∀ a ∈ R, IsClosed ({a} : Set C.toScheme)) ∧
      ∀ x : C.toScheme, x ∉ R →
        @Subsingleton (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom x))
          (C.toScheme.presheaf.stalk x) _ _ (schemeStalkAlgebra π.toHom x)) := by
  classical
  have hcompD : CompactSpace D.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace D.str
  have hcov_y : ∀ y : D.toScheme, ∃ V : D.toScheme.Opens, IsAffineOpen V ∧ y ∈ V := by
    intro y
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      D.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact ⟨V, hV, hyV⟩
  choose Vy hVy_aff hyVy using hcov_y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (Vy y : Set D.toScheme))
    (fun y => (Vy y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hyVy y⟩)
  have hfinite_open : ∀ y : D.toScheme, ∃ Ry : Finset C.toScheme,
      (∀ a ∈ Ry, IsClosed ({a} : Set C.toScheme)) ∧
      ∀ x : C.toScheme, π.toHom x ∈ Vy y → x ∉ Ry →
        @Subsingleton (@KaehlerDifferential (D.toScheme.presheaf.stalk (π.toHom x))
          (C.toScheme.presheaf.stalk x) _ _ (schemeStalkAlgebra π.toHom x)) := by
    intro y
    let V := Vy y
    have hV : IsAffineOpen V := hVy_aff y
    let W := π.toHom ⁻¹ᵁ V
    have hW : IsAffineOpen W :=
      @IsAffineOpen.preimage _ _ V hV π.toHom π.finite.toIsAffineHom
    by_cases hneW : (W : Set C.toScheme).Nonempty
    · have hneV : (V : Set D.toScheme).Nonempty := ⟨π.toHom hneW.some, hneW.some_mem⟩
      have hneW' : Nonempty W := ⟨⟨hneW.some, hneW.some_mem⟩⟩
      have hneV' : Nonempty V := ⟨⟨hneV.some, hneV.some_mem⟩⟩
      have hdomP : IsDomain Γ(D.toScheme, V) :=
        @IsIntegral.component_integral D.toScheme (smoothCurve_isIntegral D) V hneV'
      have hdomS : IsDomain Γ(C.toScheme, W) :=
        @IsIntegral.component_integral C.toScheme (smoothCurve_isIntegral C) W hneW'
      let aP := smoothCurveSectionAlgebra D V
      let aS := smoothCurveSectionAlgebra C W
      let aPS := sectionAppAlgebra π.toHom (le_rfl : W ≤ π.toHom ⁻¹ᵁ V)
      have hst : @IsScalarTower k Γ(D.toScheme, V) Γ(C.toScheme, W)
          aP.toSMul aPS.toSMul aS.toSMul := by
        refine @IsScalarTower.of_algebraMap_eq' k Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ _
          aP aPS aS ?_
        ext c
        have happ : C.str.appLE ⊤ W le_top = D.str.appLE ⊤ V le_top ≫ π.toHom.appLE V W le_rfl := by
          have hcomp : ∀ (φ : C.toScheme ⟶ Spec (.of k)) (hφ : φ = π.toHom ≫ D.str)
              (hle : W ≤ φ ⁻¹ᵁ ⊤),
              φ.appLE ⊤ W hle = (π.toHom ≫ D.str).appLE ⊤ W (by simp [← hφ]) := by
            intro φ hφ hle
            subst hφ
            rfl
          rw [Scheme.Hom.appLE_comp_appLE π.toHom D.str ⊤ V W le_top le_rfl]
          exact hcomp C.str π.over.symm le_top
        exact RingHom.congr_fun
          (congrArg (fun ψ : CommRingCat.of k ⟶ Γ(C.toScheme, W) => ψ.hom)
            (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) happ)) c
      have hfinPS : @Module.Finite Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS.toModule := by
        rw [← @RingHom.finite_algebraMap _ _ _ _ aPS]
        change (π.toHom.appLE V W le_rfl).hom.Finite
        rw [← Scheme.Hom.app_eq_appLE]
        exact @Scheme.Hom.finite_app _ _ π.toHom π.finite V hV
      have hflatPS : @Module.Flat Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS.toModule := by
        rw [← @RingHom.flat_algebraMap_iff _ _ _ _ aPS]
        exact @Flat.flat_appLE _ _ π.toHom π.flat V hV W hW le_rfl
      obtain ⟨g, hg0, hg_ann⟩ := @exists_ne_zero_annihilate_kaehler_of_finite_domains
        k Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ _ _ aP aS aPS hst hdomP hdomS hfinPS hflatPS
      obtain ⟨Rg, hRg_closed, hRg_cov⟩ :=
        smoothCurve_finite_notMem_basicOpen C hW hneW g hg0
      refine ⟨Rg, hRg_closed, fun x hxV hx_nR => ?_⟩
      have hxW : x ∈ W := hxV
      have hx_basic : x ∈ C.toScheme.basicOpen g := by
        by_contra hnb
        exact hx_nR (hRg_cov x hxW hnb)
      have hg_unit : IsUnit ((C.toScheme.presheaf.germ W x hxW).hom g) :=
        (C.toScheme.mem_basicOpen g x hxW).mp hx_basic
      let Sx := C.toScheme.presheaf.stalk x
      let Py := D.toScheme.presheaf.stalk (π.toHom x)
      let aSx := stalkAlgebraOfMem hxW
      let aPyx := schemeStalkAlgebra π.toHom x
      let aPy : Algebra Γ(D.toScheme, V) Py := stalkAlgebraOfMem hxV
      let aPSx : Algebra Γ(D.toScheme, V) Sx :=
        ((C.toScheme.presheaf.germ W x hxW).hom.comp (π.toHom.appLE V W le_rfl).hom).toAlgebra
      have hst_PSx : @IsScalarTower Γ(D.toScheme, V) Γ(C.toScheme, W) Sx
          aPS.toSMul aSx.toSMul aPSx.toSMul :=
        @IsScalarTower.of_algebraMap_eq' Γ(D.toScheme, V) Γ(C.toScheme, W) Sx _ _ _
          aPS aSx aPSx rfl
      have hst_PySx : @IsScalarTower Γ(D.toScheme, V) Py Sx
          aPy.toSMul aPyx.toSMul aPSx.toSMul := by
        refine @IsScalarTower.of_algebraMap_eq' Γ(D.toScheme, V) Py Sx _ _ _
          aPy aPyx aPSx ?_
        ext p
        change (C.toScheme.presheaf.germ W x hxW).hom ((π.toHom.appLE V W le_rfl).hom p) =
          (π.toHom.stalkMap x).hom ((D.toScheme.presheaf.germ V (π.toHom x) hxV).hom p)
        exact RingHom.congr_fun
          (congrArg CommRingCat.Hom.hom
            (by simpa only [Scheme.Hom.app_eq_appLE] using (π.toHom.germ_stalkMap V x hxV).symm)) p
      have hlocW : @IsLocalization.AtPrime Γ(C.toScheme, W) _ Sx _ aSx
          (hW.primeIdealOf ⟨x, hxW⟩).asIdeal _ :=
        hW.isLocalization_stalk ⟨x, hxW⟩
      have hforW : @Algebra.FormallyEtale Γ(C.toScheme, W) Sx _ _ aSx :=
        @Algebra.FormallyEtale.of_isLocalization Γ(C.toScheme, W) Sx _ _
          (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl aSx hlocW
      have hten_sub : @Subsingleton (@TensorProduct Γ(C.toScheme, W) _ Sx
          (@KaehlerDifferential Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS)
          _ _ aSx.toModule _) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨u, hu⟩ := hg_unit
        have hzero : ∀ z : @TensorProduct Γ(C.toScheme, W) _ Sx
            (@KaehlerDifferential Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS)
            _ _ aSx.toModule _, z = 0 := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul r ω =>
            have hg_eq : (r : Sx) = (r * (u.inv : Sx)) * (C.toScheme.presheaf.germ W x hxW).hom g := by
              rw [mul_assoc, ← hu]
              simp
            calc @TensorProduct.tmul Γ(C.toScheme, W) _ Sx
                    (@KaehlerDifferential Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS)
                    _ _ aSx.toModule _ r ω
                = @TensorProduct.tmul Γ(C.toScheme, W) _ Sx
                    (@KaehlerDifferential Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS)
                    _ _ aSx.toModule _
                    ((r * (u.inv : Sx)) * (C.toScheme.presheaf.germ W x hxW).hom g) ω := by
                    rw [← hg_eq]
              _ = @TensorProduct.tmul Γ(C.toScheme, W) _ Sx
                    (@KaehlerDifferential Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS)
                    _ _ aSx.toModule _ (r * (u.inv : Sx)) (g • ω) := by
                  have hsmul : (r * (u.inv : Sx)) * (C.toScheme.presheaf.germ W x hxW).hom g =
                      @HSMul.hSMul Γ(C.toScheme, W) Sx Sx (@instHSMul _ _ aSx.toSMul) g
                        (r * (u.inv : Sx)) := by
                    rw [mul_comm]
                    exact (@Algebra.smul_def Γ(C.toScheme, W) Sx _ _ aSx g (r * (u.inv : Sx))).symm
                  rw [hsmul]
                  exact @tensorProduct_smul_tmul Γ(C.toScheme, W) Sx
                    (@KaehlerDifferential Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS)
                    _ _ _ aSx.toModule _ g (r * (u.inv : Sx)) ω
              _ = 0 := by rw [hg_ann ω, TensorProduct.tmul_zero]
          | add x1 x2 h1 h2 => rw [h1, h2, add_zero]
        rw [hzero a, hzero b]
      have hsub_KPSx : @Subsingleton (@KaehlerDifferential Γ(D.toScheme, V) Sx _ _ aPSx) :=
        @Equiv.subsingleton _ _
          (@KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale Γ(D.toScheme, V)
            Γ(C.toScheme, W) Sx _ _ _ aPS aPSx aSx hst_PSx hforW).toEquiv.symm
          hten_sub
      exact @subsingleton_kaehler_of_subsingleton_base Γ(D.toScheme, V) Py Sx _ _ _
        aPy aPSx aPyx hst_PySx hsub_KPSx
    · refine ⟨∅, by simp, fun x hxV _ => False.elim (hneW ⟨x, hxV⟩)⟩
  choose Ry hRy_closed hRy_cov using hfinite_open
  let R : Finset C.toScheme := t.biUnion Ry
  refine ⟨R, ?_, ?_⟩
  · intro a ha
    dsimp only [R] at ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨y, _, hy⟩ := ha
    exact hRy_closed y a hy
  · intro x hxR
    have hx_cov : π.toHom x ∈ ⋃ y ∈ t, (Vy y : Set D.toScheme) := by
      have := ht (Set.mem_univ (π.toHom x))
      simpa using this
    rw [Set.mem_iUnion₂] at hx_cov
    obtain ⟨y, hy_t, hy_mem⟩ := hx_cov
    refine hRy_cov y x hy_mem ?_
    intro hmem
    dsimp only [R] at hxR
    exact hxR (Finset.mem_biUnion.mpr ⟨y, hy_t, hmem⟩)

end GenericEtale

section LocalVanishingAndStalk

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

/-- In an Artinian local ring `A`, every prime ideal equals `IsLocalRing.maximalIdeal A`. -/
theorem primeIdeal_eq_maximalIdeal_of_isLocal_isArtinian {A : Type u} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A] (p : PrimeSpectrum A) :
    p.asIdeal = IsLocalRing.maximalIdeal A := by
  refine le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top) ?_
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal A) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact @IsArtinianRing.isNilpotent_jacobson_bot A _ _
  obtain ⟨N, hN⟩ := hnil
  exact Ideal.IsPrime.le_of_pow_le (n := N) (hN.symm ▸ bot_le)

/-- Any open subset of `Spec (.of A)` containing a point equals `⊤` when `A` is Artinian local. -/
theorem opens_eq_top_of_mem_of_isLocal_isArtinian {A : Type u} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A] (U : (Spec (.of A)).Opens) {y : Spec (.of A)}
    (hy : y ∈ U) : U = ⊤ := by
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hyB, hBU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hy U.isOpen
  have hmem : r ∉ IsLocalRing.maximalIdeal A := by
    rw [← primeIdeal_eq_maximalIdeal_of_isLocal_isArtinian y]
    exact hyB
  have hu : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp hmem
  have htop : PrimeSpectrum.basicOpen r = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun q hq =>
      q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq hu))
  exact le_antisymm le_top (htop.symm.le.trans hBU)

/-- The closed immersion `C ⟶ C_A` attached to a deformation `𝒟 : DeformationOver π aug`. -/
noncomputable def deformationReductionMap {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} {A : Type u} [CommRing A] [Algebra k A] {aug : A →ₐ[k] k}
    (𝒟 : DeformationOver π aug) : C.toScheme ⟶ 𝒟.C_A.toScheme :=
  𝒟.redIso.inv ≫ pullback.snd (reductionPoint aug) 𝒟.C_A.str

/-- The closed immersion `D ⟶ D_A` attached to `(constCurve D A, aug)`. -/
noncomputable def constCurveReductionMap {k : Type u} [Field k] (D : SmoothCurve k)
    {A : Type u} [CommRing A] [Algebra k A] (aug : A →ₐ[k] k) :
    D.toScheme ⟶ (constCurve D A).toScheme :=
  (constCurveFibreIso D aug).inv ≫ pullback.snd (reductionPoint aug) (constCurve D A).str

theorem deformationReductionMap_comp_cover {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} {A : Type u} [CommRing A] [Algebra k A] {aug : A →ₐ[k] k}
    (𝒟 : DeformationOver π aug) :
    deformationReductionMap 𝒟 ≫ 𝒟.cover.toHom =
      π.toHom ≫ constCurveReductionMap D aug := by
  dsimp only [deformationReductionMap, constCurveReductionMap, RelativeSmoothCurve.fibre]
  rw [Category.assoc,
    (RelativeCurveCover.isPullback_baseChangeRelCover (reductionPoint aug) 𝒟.cover).w]
  have hcov : (𝒟.cover.fibre (reductionPoint aug)).toHom =
      (𝒟.redIso.hom ≫ π.toHom) ≫ (constCurveFibreIso D aug).inv := by
    rw [← 𝒟.redIso_cover, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change 𝒟.redIso.inv ≫ (𝒟.cover.fibre (reductionPoint aug)).toHom ≫
      pullback.snd (reductionPoint aug) (constCurve D A).str =
    π.toHom ≫ (constCurveFibreIso D aug).inv ≫
      pullback.snd (reductionPoint aug) (constCurve D A).str
  rw [hcov]
  have h1 : 𝒟.redIso.inv ≫ ((𝒟.redIso.hom ≫ π.toHom) ≫ (constCurveFibreIso D aug).inv) ≫
        pullback.snd (reductionPoint aug) (constCurve D A).str =
      (𝒟.redIso.inv ≫ 𝒟.redIso.hom) ≫ π.toHom ≫ (constCurveFibreIso D aug).inv ≫
        pullback.snd (reductionPoint aug) (constCurve D A).str := by
    dsimp only [RelativeSmoothCurve.fibre]
    simp only [Category.assoc]
  rw [h1, Iso.inv_hom_id, Category.id_comp]

theorem isClosedImmersion_reductionPoint {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) : IsClosedImmersion (reductionPoint aug) := by
  have hsurj : Function.Surjective aug.toRingHom := fun c => ⟨algebraMap k A c, aug.commutes c⟩
  exact IsClosedImmersion.spec_of_surjective _ hsurj

theorem isClosedImmersion_deformationReductionMap {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} {A : Type u} [CommRing A] [Algebra k A] {aug : A →ₐ[k] k}
    (𝒟 : DeformationOver π aug) : IsClosedImmersion (deformationReductionMap 𝒟) := by
  have h1 : IsClosedImmersion (reductionPoint aug) := isClosedImmersion_reductionPoint aug
  have h2 : IsClosedImmersion (pullback.snd (reductionPoint aug) 𝒟.C_A.str) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (reductionPoint aug) 𝒟.C_A.str) h1
  exact @IsClosedImmersion.comp _ _ _ _ _ inferInstance h2

theorem bijective_deformationReductionMap_base {k : Type u} [Field k] {C D : SmoothCurve k}
    {π : CurveCover k C D} {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A]
    [IsArtinianRing A] {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug) :
    Function.Bijective (deformationReductionMap 𝒟).base := by
  have hci : IsClosedImmersion (deformationReductionMap 𝒟) :=
    isClosedImmersion_deformationReductionMap 𝒟
  refine ⟨hci.isClosedEmbedding.injective, fun x => ?_⟩
  have hpt : (𝒟.C_A.str.base x).asIdeal = IsLocalRing.maximalIdeal A :=
    primeIdeal_eq_maximalIdeal_of_isLocal_isArtinian (𝒟.C_A.str.base x)
  have hsurj : Function.Surjective aug.toRingHom := fun c => ⟨algebraMap k A c, aug.commutes c⟩
  have hmax : (RingHom.ker aug.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  have hker : RingHom.ker aug.toRingHom = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal hmax
  have hrange : 𝒟.C_A.str.base x ∈ Set.range (reductionPoint aug).base := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap aug.toRingHom ⊥ = (𝒟.C_A.str.base x).asIdeal
    rw [hpt, ← hker]
    rfl
  have hx_pb : x ∈ Set.range (pullback.snd (reductionPoint aug) 𝒟.C_A.str).base := by
    rw [Scheme.Pullback.range_snd]
    exact hrange
  obtain ⟨y₀, hy₀⟩ := hx_pb
  refine ⟨𝒟.redIso.hom.base y₀, ?_⟩
  change (pullback.snd (reductionPoint aug) 𝒟.C_A.str).base
    (𝒟.redIso.inv.base (𝒟.redIso.hom.base y₀)) = x
  have hinvhom : 𝒟.redIso.inv.base (𝒟.redIso.hom.base y₀) = y₀ := by
    change (𝒟.redIso.hom ≫ 𝒟.redIso.inv).base y₀ = y₀
    rw [𝒟.redIso.hom_inv_id]
    rfl
  rw [hinvhom, hy₀]

/-- `I^m / I^(m+1)` as an abelian group (carrying both `A`-module and `k`-module structures). -/
abbrev idealPowerQuot (A : Type u) [CommRing A] (I : Ideal A) (m : ℕ) : Type u :=
  (I ^ m : Submodule A A) ⧸ Submodule.comap (I ^ m : Submodule A A).subtype (I ^ (m + 1) : Submodule A A)

/-- The `k`-module structure on `I^m / I^(m+1)` via `algebraMap k A`. -/
@[instance_reducible]
def idealPowerQuotKModule {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (I : Ideal A) (m : ℕ) : Module k (idealPowerQuot A I m) :=
  inferInstance

/-- For `I = ker aug`, every element of `I` annihilates `I^m / I^(m+1)`. -/
theorem smul_idealPowerQuot_eq_zero {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) (m : ℕ) {a : A} (ha : a ∈ RingHom.ker aug.toRingHom)
    (q : idealPowerQuot A (RingHom.ker aug.toRingHom) m) : a • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    change (Submodule.Quotient.mk (a • x) : idealPowerQuot A (RingHom.ker aug.toRingHom) m) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, pow_succ']
    exact Ideal.mul_mem_mul ha x.2

/-- A `k`-linear equivalence between `S ⊗[A] (I^m / I^(m+1))` and `ι →₀ (S / I S)` given a
`k`-basis `{e_i}` of `I^m / I^(m+1)`. -/
noncomputable def tensorIdealPowerQuotEquivFinsupp {k A S ι : Type u} [Field k] [CommRing A]
    [Algebra k A] (aug : A →ₐ[k] k) [CommRing S] [Algebra A S] (m : ℕ)
    (b : Module.Basis ι k (idealPowerQuot A (RingHom.ker aug.toRingHom) m)) :
    (S ⊗[A] idealPowerQuot A (RingHom.ker aug.toRingHom) m) ≃+
      (ι →₀ (S ⧸ (RingHom.ker aug.toRingHom).map (algebraMap A S))) := by
  classical
  let J : Ideal S := (RingHom.ker aug.toRingHom).map (algebraMap A S)
  let _ : Algebra k S := Algebra.compHom S (algebraMap k A)
  let _ : IsScalarTower k A S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : Algebra k (S ⧸ J) := Ideal.Quotient.algebra k
  have hact : ∀ (a : A) (v : ι →₀ (S ⧸ J)), (RingHom.id A) a • v = aug a • v := by
    intro a v
    have hdiff : a - algebraMap k A (aug a) ∈ RingHom.ker aug.toRingHom := by
      simp [RingHom.mem_ker]
    have hmk : Ideal.Quotient.mk J (algebraMap A S a) =
        Ideal.Quotient.mk J (algebraMap A S (algebraMap k A (aug a))) := by
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.mem_map_of_mem _ hdiff
    ext i
    simp only [Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply, Algebra.smul_def]
    change Ideal.Quotient.mk J (algebraMap A S a) * v i =
      Ideal.Quotient.mk J (algebraMap A S (algebraMap k A (aug a))) * v i
    rw [hmk]
  let toFinsuppAux : S →ₗ[k] idealPowerQuot A (RingHom.ker aug.toRingHom) m →ₗ[k] (ι →₀ (S ⧸ J)) :=
    { toFun := fun s =>
        b.constr k (fun i => Finsupp.single i (Ideal.Quotient.mk J s))
      map_add' := fun s₁ s₂ => by
        refine b.ext fun i => ?_
        simp only [LinearMap.add_apply, Module.Basis.constr_basis, map_add, Finsupp.single_add]
      map_smul' := fun c s => by
        refine b.ext fun i => ?_
        simp only [LinearMap.smul_apply, Module.Basis.constr_basis, RingHom.id_apply,
          Finsupp.smul_single]
        congr 1 }
  let toFinsuppBil :
      (S ⊗[A] idealPowerQuot A (RingHom.ker aug.toRingHom) m) →ₗ[A] (ι →₀ (S ⧸ J)) :=
    TensorProduct.lift (R := A)
      ({ toFun := fun s =>
          ({ toFun := fun q => toFinsuppAux s q
             map_add' := fun q₁ q₂ => map_add (toFinsuppAux s) q₁ q₂
             map_smul' := fun a q => by
               have hdiff : a - algebraMap k A (aug a) ∈ RingHom.ker aug.toRingHom := by
                 simp [RingHom.mem_ker]
               have hq : a • q = aug a • q := by
                 have hq0 : a • q = algebraMap k A (aug a) • q := by
                   rw [← sub_eq_zero, ← sub_smul]
                   exact smul_idealPowerQuot_eq_zero aug m hdiff q
                 exact hq0.trans (algebraMap_smul A (aug a) q)
               have hsmul : (toFinsuppAux s) (aug a • q) = aug a • (toFinsuppAux s q) :=
                 (toFinsuppAux s).map_smul (aug a) q
               rw [hq, hsmul, hact] } :
            idealPowerQuot A (RingHom.ker aug.toRingHom) m →ₗ[A] (ι →₀ (S ⧸ J)))
         map_add' := fun s₁ s₂ => by
           refine LinearMap.ext fun q => ?_
           simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
         map_smul' := fun a s => by
           refine LinearMap.ext fun q => ?_
           have hdiff : a - algebraMap k A (aug a) ∈ RingHom.ker aug.toRingHom := by
             simp [RingHom.mem_ker]
           have hmem : algebraMap A S (a - algebraMap k A (aug a)) * s ∈ J :=
             Ideal.mul_mem_right s J (Ideal.mem_map_of_mem _ hdiff)
           have heq : Ideal.Quotient.mk J (algebraMap A S a * s -
               algebraMap A S (algebraMap k A (aug a)) * s) = 0 :=
             Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [map_sub, sub_mul] using hmem)
           have hs : Ideal.Quotient.mk J (algebraMap A S a * s) =
               aug a • Ideal.Quotient.mk J s := by
             rw [map_sub, sub_eq_zero] at heq
             rw [heq, map_mul, Algebra.smul_def]
             rfl
           have hlin : toFinsuppAux (algebraMap A S a * s) = aug a • toFinsuppAux s := by
             refine b.ext fun i => ?_
             simp only [toFinsuppAux, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
               Module.Basis.constr_basis, Finsupp.smul_single, hs]
           simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
           rw [Algebra.smul_def, LinearMap.congr_fun hlin q, LinearMap.smul_apply, hact] } :
        S →ₗ[A] idealPowerQuot A (RingHom.ker aug.toRingHom) m →ₗ[A] (ι →₀ (S ⧸ J)))
  let fromQuot : (S ⧸ J) →+ idealPowerQuot A (RingHom.ker aug.toRingHom) m →+
      (S ⊗[A] idealPowerQuot A (RingHom.ker aug.toRingHom) m) :=
    AddMonoidHom.mk' (fun sbar =>
      AddMonoidHom.mk' (fun q => by
        refine Quotient.liftOn' sbar (fun s => s ⊗ₜ[A] q) (fun s₁ s₂ hrel => ?_)
        rw [Submodule.quotientRel_def] at hrel
        rw [← sub_eq_zero, ← TensorProduct.sub_tmul]
        have hzero : ∀ d ∈ J, d ⊗ₜ[A] q = 0 := fun d hd => by
          induction hd using Submodule.span_induction with
          | mem _ hx =>
            obtain ⟨a, ha, rfl⟩ := hx
            have ha_smul : algebraMap A S a = a • (1 : S) := by
              rw [Algebra.smul_def, mul_one]
            rw [ha_smul, TensorProduct.smul_tmul,
              smul_idealPowerQuot_eq_zero aug m ha q, TensorProduct.tmul_zero]
          | zero => exact TensorProduct.zero_tmul S q
          | add x y _ _ hx hy => rw [TensorProduct.add_tmul, hx, hy, add_zero]
          | smul c x _ hx =>
            change (c * x) ⊗ₜ[A] q = 0
            have h1 := congrArg (c • ·) hx
            rw [TensorProduct.smul_tmul', smul_eq_mul, smul_zero] at h1
            exact h1
        exact hzero (s₁ - s₂) hrel)
      (fun q₁ q₂ => by
        induction sbar using Submodule.Quotient.induction_on with
        | _ s => exact TensorProduct.tmul_add s q₁ q₂))
      (fun s₁ s₂ => by
        ext q
        induction s₁ using Submodule.Quotient.induction_on with
        | _ s₁ =>
          induction s₂ using Submodule.Quotient.induction_on with
          | _ s₂ => exact TensorProduct.add_tmul s₁ s₂ q)
  let invFun : (ι →₀ (S ⧸ J)) →+ (S ⊗[A] idealPowerQuot A (RingHom.ker aug.toRingHom) m) :=
    Finsupp.liftAddHom (fun i => (fromQuot.flip (b i)))
  refine
    { toFun := toFinsuppBil
      invFun := invFun
      map_add' := map_add toFinsuppBil
      left_inv := fun z => ?_
      right_inv := fun f => ?_ }
  · induction z using TensorProduct.inductionOn with
    | tmul s q =>
      have hq_mem : q ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
      revert s
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq_mem
      · rintro _ ⟨i, rfl⟩ s
        change invFun (toFinsuppBil (s ⊗ₜ[A] b i)) = s ⊗ₜ[A] b i
        have h1 : toFinsuppBil (s ⊗ₜ[A] b i) = Finsupp.single i (Ideal.Quotient.mk J s) :=
          b.constr_basis k (fun j => Finsupp.single j (Ideal.Quotient.mk J s)) i
        rw [h1]
        change invFun (Finsupp.single i (Ideal.Quotient.mk J s)) = s ⊗ₜ[A] b i
        dsimp only [invFun]
        rw [Finsupp.liftAddHom_apply_single]
        rfl
      · intro s
        simp only [TensorProduct.tmul_zero, map_zero]
      · intro q₁ q₂ _ _ h₁ h₂ s
        simp only [TensorProduct.tmul_add, map_add, h₁ s, h₂ s]
      · intro c q' _ hq' s
        have hsq : s ⊗ₜ[A] (c • q') = (algebraMap A S (algebraMap k A c) * s) ⊗ₜ[A] q' := by
          have hqc : c • q' = algebraMap k A c • q' := (algebraMap_smul A c q').symm
          rw [hqc, ← TensorProduct.smul_tmul, Algebra.smul_def]
        rw [hsq, hq' (algebraMap A S (algebraMap k A c) * s)]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single i sbar =>
      induction sbar using Submodule.Quotient.induction_on with
      | _ s =>
        change toFinsuppBil (invFun (Finsupp.single i (Ideal.Quotient.mk J s))) =
          Finsupp.single i (Ideal.Quotient.mk J s)
        have h1 : invFun (Finsupp.single i (Ideal.Quotient.mk J s)) = s ⊗ₜ[A] b i := by
          dsimp only [invFun]
          rw [Finsupp.liftAddHom_apply_single]
          rfl
        rw [h1]
        exact b.constr_basis k (fun j => Finsupp.single j (Ideal.Quotient.mk J s)) i

theorem tensorIdealPowerQuotEquivFinsupp_smul {k A S ι : Type u} [Field k] [CommRing A]
    [Algebra k A] (aug : A →ₐ[k] k) [CommRing S] [Algebra A S] (m : ℕ)
    (b : Module.Basis ι k (idealPowerQuot A (RingHom.ker aug.toRingHom) m))
    (h : S) (z : S ⊗[A] idealPowerQuot A (RingHom.ker aug.toRingHom) m) :
    tensorIdealPowerQuotEquivFinsupp aug m b (h • z) =
      fun i => Ideal.Quotient.mk ((RingHom.ker aug.toRingHom).map (algebraMap A S)) h *
        tensorIdealPowerQuotEquivFinsupp aug m b z i := by
  classical
  have htmul : ∀ (q : idealPowerQuot A (RingHom.ker aug.toRingHom) m) (s : S),
      (tensorIdealPowerQuotEquivFinsupp aug m b (h • (s ⊗ₜ[A] q)) : ι → _) =
        fun i => Ideal.Quotient.mk ((RingHom.ker aug.toRingHom).map (algebraMap A S)) h *
          tensorIdealPowerQuotEquivFinsupp aug m b (s ⊗ₜ[A] q) i := by
    let J : Ideal S := (RingHom.ker aug.toRingHom).map (algebraMap A S)
    have hbasis : ∀ (s : S) (j : ι),
        tensorIdealPowerQuotEquivFinsupp aug m b (s ⊗ₜ[A] b j) =
          Finsupp.single j (Ideal.Quotient.mk J s) := fun s j =>
      ((tensorIdealPowerQuotEquivFinsupp aug m b).symm_apply_eq.mp (by
        change Finsupp.liftAddHom _ (Finsupp.single j (Ideal.Quotient.mk J s)) = s ⊗ₜ[A] b j
        rw [Finsupp.liftAddHom_apply_single]
        rfl)).symm
    intro q
    have hq_mem : q ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq_mem
    · rintro _ ⟨j, rfl⟩ s
      ext i
      rw [TensorProduct.smul_tmul', smul_eq_mul, hbasis (h * s) j, hbasis s j,
        Finsupp.single_apply, Finsupp.single_apply]
      split_ifs
      · simp only [map_mul]; rfl
      · simp only [mul_zero]
    · intro s
      simp only [TensorProduct.tmul_zero, smul_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        mul_zero]
      rfl
    · intro q₁ q₂ _ _ h₁ h₂ s
      ext i
      simp only [TensorProduct.tmul_add, smul_add, map_add, Finsupp.coe_add, Pi.add_apply, mul_add]
      rw [congrFun (h₁ s) i, congrFun (h₂ s) i]
    · intro c q' _ hq' s
      have hsq : s ⊗ₜ[A] (c • q') = (algebraMap A S (algebraMap k A c) * s) ⊗ₜ[A] q' := by
        have hqc : c • q' = algebraMap k A c • q' := (algebraMap_smul A c q').symm
        rw [hqc, ← TensorProduct.smul_tmul, Algebra.smul_def]
      rw [hsq, hq' (algebraMap A S (algebraMap k A c) * s)]
  ext i
  induction z using TensorProduct.inductionOn with
  | tmul s q => exact congrFun (htmul q s) i
  | add x y hx hy => simp only [smul_add, map_add, Finsupp.coe_add, Pi.add_apply, mul_add, hx, hy]

/-- Regularity lifts across a nilpotent kernel `(ker aug)` of a flat `A`-algebra `S`. -/
theorem isSMulRegular_of_mod_ker_aug_flat {k A S : Type u} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [IsArtinianRing A] (aug : A →ₐ[k] k)
    [CommRing S] [Algebra A S] [Module.Flat A S] (h : S)
    (hreg : IsSMulRegular (S ⧸ (RingHom.ker aug.toRingHom).map (algebraMap A S))
      (Ideal.Quotient.mk ((RingHom.ker aug.toRingHom).map (algebraMap A S)) h)) :
    IsSMulRegular S h := by
  let I : Ideal A := RingHom.ker aug.toRingHom
  have hsurj : Function.Surjective aug.toRingHom := fun c => ⟨algebraMap k A c, aug.commutes c⟩
  have hker : I = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj)
  have hnil : IsNilpotent I := by
    rw [hker, ← IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact @IsArtinianRing.isNilpotent_jacobson_bot A _ _
  obtain ⟨N, hN⟩ := hnil
  intro s₁ s₂ hs
  rw [← sub_eq_zero] at hs ⊢
  dsimp only at hs
  rw [smul_eq_mul, smul_eq_mul, ← mul_sub] at hs
  have hind : ∀ m : ℕ, s₁ - s₂ ∈ (I ^ m).map (algebraMap A S) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
      trivial
    | succ m ih =>
      have hinj : Function.Injective
          ((TensorProduct.AlgebraTensorModule.rid A S S).toLinearMap ∘ₗ
            (I ^ m : Submodule A A).subtype.baseChange S) := by
        refine (TensorProduct.AlgebraTensorModule.rid A S S).injective.comp ?_
        rw [LinearMap.baseChange_eq_lTensor]
        exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
      have hmem_range : ∀ (J : Ideal A) (u : S),
          u ∈ J.map (algebraMap A S) ↔ ∃ z : S ⊗[A] J,
            (TensorProduct.AlgebraTensorModule.rid A S S) ((J.subtype.baseChange S) z) = u := by
        intro J u
        constructor
        · intro hu
          induction hu using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨a, ha, rfl⟩ := hx
            refine ⟨(1 : S) ⊗ₜ[A] ⟨a, ha⟩, ?_⟩
            simp [Algebra.algebraMap_eq_smul_one]
          | zero => exact ⟨0, by simp⟩
          | add x y _ _ hx hy =>
            obtain ⟨zx, hzx⟩ := hx
            obtain ⟨zy, hzy⟩ := hy
            exact ⟨zx + zy, by simp [map_add, hzx, hzy]⟩
          | smul c x _ hx =>
            obtain ⟨zx, hzx⟩ := hx
            refine ⟨c • zx, ?_⟩
            rw [map_smul, map_smul, hzx, smul_eq_mul]
        · rintro ⟨z, rfl⟩
          induction z with
          | add x y hx hy => simpa [map_add] using Ideal.add_mem _ hx hy
          | tmul s a =>
            simpa [Algebra.smul_def, mul_comm s] using
              Ideal.mul_mem_right s _ (Ideal.mem_map_of_mem _ a.2)
      obtain ⟨z, hz⟩ := (hmem_range (I ^ m) (s₁ - s₂)).mp ih
      have hhz : (TensorProduct.AlgebraTensorModule.rid A S S)
          ((I ^ m : Submodule A A).subtype.baseChange S (h • z)) = 0 := by
        rw [map_smul, map_smul, smul_eq_mul, hz, hs]
      have hz0 : h • z = 0 := hinj (hhz.trans (map_zero _).symm)
      let inc : (I ^ (m + 1) : Ideal A) →ₗ[A] (I ^ m : Ideal A) :=
        Submodule.inclusion (Ideal.pow_le_pow_right (Nat.le_succ m))
      let qmap : (I ^ m : Ideal A) →ₗ[A] idealPowerQuot A I m := Submodule.mkQ _
      have hex_base : Function.Exact inc qmap := by
        rw [LinearMap.exact_iff]
        ext ⟨a, ha⟩
        simp only [LinearMap.mem_ker, qmap, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range, inc,
          Submodule.inclusion_apply]
        constructor
        · intro hmem
          exact ⟨⟨a, hmem⟩, rfl⟩
        · rintro ⟨⟨b, hb⟩, hba⟩
          cases hba
          exact hb
      have hex := Module.Flat.lTensor_exact S hex_base
      have hqz : h • ((qmap.lTensor S) z) = 0 := by
        change h • ((qmap.baseChange S) z) = 0
        rw [← LinearMap.map_smul, hz0, map_zero]
      obtain ⟨ι, b⟩ := @Module.Free.exists_basis k (idealPowerQuot A I m) _ _
        (idealPowerQuotKModule I m) (@Module.Free.of_divisionRing k (idealPowerQuot A I m) _ _
          (idealPowerQuotKModule I m))
      have hfz : tensorIdealPowerQuotEquivFinsupp aug m b (h • ((qmap.lTensor S) z)) = 0 := by
        rw [hqz, map_zero]
      have hqmap_zero : (qmap.lTensor S) z = 0 := by
        apply (tensorIdealPowerQuotEquivFinsupp aug m b).injective
        rw [map_zero]
        ext i
        have hi := DFunLike.congr_fun hfz i
        rw [tensorIdealPowerQuotEquivFinsupp_smul] at hi
        apply hreg
        simpa only [smul_eq_mul, mul_zero, Finsupp.coe_zero, Pi.zero_apply] using hi
      have hz_mem_ker : z ∈ LinearMap.ker (qmap.lTensor S) := hqmap_zero
      rw [LinearMap.exact_iff.mp hex] at hz_mem_ker
      obtain ⟨z', rfl⟩ := hz_mem_ker
      have hcompat_all : ∀ u : S ⊗[A] (I ^ (m + 1) : Ideal A),
          (I ^ m : Submodule A A).subtype.baseChange S ((inc.lTensor S) u) =
            (I ^ (m + 1) : Submodule A A).subtype.baseChange S u := fun u => by
        induction u using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
        | tmul s a => rfl
      have hcompat := congrArg (TensorProduct.AlgebraTensorModule.rid A S S) (hcompat_all z')
      refine (hmem_range (I ^ (m + 1)) (s₁ - s₂)).mpr ⟨z', ?_⟩
      rw [← hcompat, hz]
  have hmemN := hind N
  rw [hN, Ideal.zero_eq_bot, Ideal.map_bot] at hmemN
  exact Ideal.mem_bot.mp hmemN

/-- Canonical `B`-algebra structure on the sections `Γ(X, U)` of a relative curve over `Spec (.of B)`. -/
@[instance_reducible]
def relSmoothCurveSectionAlgebra {B : Type u} [CommRing B]
    (X : RelativeSmoothCurve (Spec (.of B))) (U : X.toScheme.Opens) :
    Algebra B Γ(X.toScheme, U) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ X.str.appLE ⊤ U le_top).hom.toAlgebra

/-- Canonical `B`-algebra structure on the stalk `𝒪_{X, x}` of a relative curve over `Spec (.of B)`. -/
@[instance_reducible]
def relSmoothCurveStalkAlgebra {B : Type u} [CommRing B]
    (X : RelativeSmoothCurve (Spec (.of B))) (x : X.toScheme) :
    Algebra B (X.toScheme.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ X.str.appTop ≫
    X.toScheme.presheaf.germ ⊤ x trivial).hom.toAlgebra

/-- Helper: transferring `FormallyEtale` to `FormallySmooth` explicitly. -/
theorem formallySmooth_of_formallyEtale {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (h : Algebra.FormallyEtale R S) : Algebra.FormallySmooth R S := inferInstance

/-- Helper: transporting `(S ⊗[R] M) ≃ₗ[S] S` from `M ≃ₗ[R] R`. -/
def tensorBaseEquivSelf {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) : (S ⊗[R] M) ≃ₗ[S] S :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) e).trans
    (TensorProduct.AlgebraTensorModule.rid R S S)

@[simp]
theorem tensorBaseEquivSelf_tmul {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) (s : S) (m : M) :
    tensorBaseEquivSelf e (s ⊗ₜ[R] m) = s * algebraMap R S (e m) := by
  simp only [tensorBaseEquivSelf, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul]
  rw [Algebra.smul_def, mul_comm]

/-- A relative smooth curve `X` over an Artinian local `k`-algebra `A` admits around any point `x`
an affine open neighborhood `W ≤ W₀` on which `Γ(X, W)` is standard smooth of relative dimension `1`
over `A`. -/
theorem smoothOfRelDimOne_exists_affine_standard {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [IsArtinianRing A] (X : RelativeSmoothCurve (Spec (.of A)))
    (x : X.toScheme) (W₀ : X.toScheme.Opens) (hx₀ : x ∈ W₀) :
    ∃ (W : X.toScheme.Opens) (_ : IsAffineOpen W) (_ : x ∈ W) (_ : W ≤ W₀),
      @RingHom.IsStandardSmoothOfRelativeDimension 1 A Γ(X.toScheme, W) _ _
        (@algebraMap A Γ(X.toScheme, W) _ _ (relSmoothCurveSectionAlgebra X W)) := by
  obtain ⟨U, hU, V, hV, hxV, hVU, hstd⟩ :=
    (inferInstance : SmoothOfRelativeDimension 1 X.str).exists_isStandardSmoothOfRelativeDimension x
  have hU_top : U = ⊤ := opens_eq_top_of_mem_of_isLocal_isArtinian U (hVU hxV)
  subst hU_top
  obtain ⟨r, hVr_le, hxVr⟩ :=
    @IsAffineOpen.exists_basicOpen_le X.toScheme V hV W₀ ⟨x, hx₀⟩ hxV
  let W : X.toScheme.Opens := X.toScheme.basicOpen r
  have hW : IsAffineOpen W := hV.basicOpen r
  refine ⟨W, hW, hxVr, hVr_le, ?_⟩
  have hstd_V : RingHom.IsStandardSmoothOfRelativeDimension 1
      ((Scheme.ΓSpecIso (.of A)).inv ≫ X.str.appLE ⊤ V hVU).hom := by
    rw [CommRingCat.hom_comp, ← zero_add 1]
    exact hstd.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv)
  have hloc : @IsLocalization.Away Γ(X.toScheme, V) _ r Γ(X.toScheme, W) _
      (X.toScheme.presheaf.map (homOfLE (X.toScheme.basicOpen_le r)).op).hom.toAlgebra :=
    hV.isLocalization_basicOpen r
  let algVW : Algebra Γ(X.toScheme, V) Γ(X.toScheme, W) :=
    (X.toScheme.presheaf.map (homOfLE (X.toScheme.basicOpen_le r)).op).hom.toAlgebra
  have hstd_loc : RingHom.IsStandardSmoothOfRelativeDimension 0
      (X.toScheme.presheaf.map (homOfLE (X.toScheme.basicOpen_le r)).op).hom :=
    @RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
      Γ(X.toScheme, V) _ Γ(X.toScheme, W) _ algVW r hloc
  have hcomp_app : ((Scheme.ΓSpecIso (.of A)).inv ≫ X.str.appLE ⊤ W le_top).hom =
      (X.toScheme.presheaf.map (homOfLE (X.toScheme.basicOpen_le r)).op).hom.comp
        ((Scheme.ΓSpecIso (.of A)).inv ≫ X.str.appLE ⊤ V hVU).hom := by
    rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.appLE_map]
  change RingHom.IsStandardSmoothOfRelativeDimension 1
    ((Scheme.ΓSpecIso (.of A)).inv ≫ X.str.appLE ⊤ W le_top).hom
  rw [hcomp_app, ← add_zero 1]
  exact hstd_loc.comp hstd_V

/-- Helper: syntomic property from `IsStandardSmooth` via typeclass synthesis. -/
theorem syntomic_of_isStandardSmooth {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
    [Algebra.IsStandardSmooth A S] : Algebra.Syntomic A S :=
  Algebra.Smooth.syntomic A S

/-- From `IsStandardSmoothOfRelativeDimension 1 A S` with `Nontrivial S`, deduce `Smooth`,
`FormallySmooth`, `Flat`, `IsLocalCompleteIntersection`, and `Ω[S⁄A] ≃ₗ[S] S`. -/
theorem smooth_flat_lci_of_standardSmoothOne {A S : Type u} [CommRing A] [CommRing S]
    [Algebra A S] [Nontrivial S] (hstd : RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap A S)) :
    Algebra.Smooth A S ∧ Algebra.FormallySmooth A S ∧ Module.Flat A S ∧
      RingHom.IsLocalCompleteIntersection (algebraMap A S) ∧
      Nonempty (Ω[S⁄A] ≃ₗ[S] S) := by
  have hstdA : Algebra.IsStandardSmoothOfRelativeDimension 1 A S :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mp hstd
  have hss : Algebra.IsStandardSmooth A S := hstdA.isStandardSmooth
  have hsm : Algebra.Smooth A S := inferInstance
  have hfs : Algebra.FormallySmooth A S := inferInstance
  obtain ⟨hflat_hom, hlci⟩ : RingHom.Flat (algebraMap A S) ∧
      RingHom.IsLocalCompleteIntersection (algebraMap A S) := by
    let alg' : Algebra A S := (algebraMap A S).toAlgebra
    have hstd' : @Algebra.IsStandardSmoothOfRelativeDimension 1 A S _ _ alg' :=
      (@RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1 A S _ _ alg').mp hstd
    have hss' : @Algebra.IsStandardSmooth A S _ _ alg' :=
      @Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 A S _ _ alg' hstd'
    have hsyn := @syntomic_of_isStandardSmooth A S _ _ alg' hss'
    exact (RingHom.syntomic_iff_flat_and_isLocalCompleteIntersection (algebraMap A S)).mp hsyn
  have hflat : Module.Flat A S := (RingHom.flat_algebraMap_iff).mp hflat_hom
  have hfree : Module.Free S Ω[S⁄A] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  have hrank : Module.rank S Ω[S⁄A] = 1 :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (n := 1)
  let e : Ω[S⁄A] ≃ₗ[S] S := @linearEquiv_self_of_rank_one S Ω[S⁄A] _ _ _ _ hfree hrank
  exact ⟨hsm, hfs, hflat, hlci, ⟨e⟩⟩

/-- Helper for `relSmoothCurve_stalk_properties`: derived extension of scalars on a projective
concentrated complex `MW[0]` is concentrated in degree `0`. -/
theorem derivedExtensionScalars_single_projective_isZero_neg {R S : Type u} [CommRing R]
    [CommRing S] (φ : R →+* S) (MW : ModuleCat.{u} R) (hproj : Projective MW)
    (P : DerivedCategory (ModuleCat.{u} R))
    (eP : P ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj MW) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars φ).functor.obj P)) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars φ
  let C0 : CochainComplex (ModuleCat.{u} R) ℤ :=
    (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj MW
  have hsingleProj : ∀ j : ℤ, Projective (C0.X j) := fun j => by
    by_cases hj : j = 0
    · subst hj
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 MW).symm hproj
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 MW j hj).projective
  have hLE_single : C0.IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ 0).2 fun j hj =>
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 MW j hj.ne'
  have heComp := @asIso _ _ _ _ _ (D.comparison_isIso_of_projective C0 0)
  have heSingle :
      (((@ModuleCat.extendScalars R S _ _ φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C0) ≅
        (HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.up ℤ) 0).obj
          ((ModuleCat.extendScalars φ).obj MW) :=
    (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars φ)
      (ComplexShape.up ℤ) 0).app MW
  have he : D.functor.obj P ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj ((ModuleCat.extendScalars φ).obj MW) :=
    D.functor.mapIso eP ≪≫ heComp ≪≫ DerivedCategory.Q.mapIso heSingle
  exact (DerivedCategory.isZero_of_isGE _ 0 i hi).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso he)

/-- Every stalk of a `RelativeSmoothCurve (Spec (.of A))` (`A` Artinian local) is flat and formally
smooth over `A` with `Ω[𝒪_{X,x}⁄A] ≃ₗ 𝒪_{X,x}`, and has vanishing cotangent homology in negative
degrees. -/
theorem relSmoothCurve_stalk_properties {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [IsArtinianRing A] (X : RelativeSmoothCurve (Spec (.of A)))
    (x : X.toScheme) :
    @Module.Flat A (X.toScheme.presheaf.stalk x) _ _
        (relSmoothCurveStalkAlgebra X x).toModule ∧
      @Algebra.FormallySmooth A (X.toScheme.presheaf.stalk x) _ _
        (relSmoothCurveStalkAlgebra X x) ∧
      Nonempty (@KaehlerDifferential A (X.toScheme.presheaf.stalk x) _ _
        (relSmoothCurveStalkAlgebra X x) ≃ₗ[X.toScheme.presheaf.stalk x]
        X.toScheme.presheaf.stalk x) ∧
      ∀ (i : ℤ), i < 0 →
        IsZero ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} (X.toScheme.presheaf.stalk x)) i).obj
          (CommAlgCat.cotangentComplexDerived.{u, u} A
            (@CommAlgCat.of A _ (X.toScheme.presheaf.stalk x) _
              (relSmoothCurveStalkAlgebra X x)))) := by
  obtain ⟨W, hW, hxW, -, hstd⟩ :=
    @smoothOfRelDimOne_exists_affine_standard k A _ _ _ _ _ X x (⊤ : X.toScheme.Opens) trivial
  let algW : Algebra A Γ(X.toScheme, W) := relSmoothCurveSectionAlgebra X W
  let algWS : Algebra Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.toScheme.presheaf ⟨x, hxW⟩
  let algAS : Algebra A (X.toScheme.presheaf.stalk x) := relSmoothCurveStalkAlgebra X x
  have hst : @IsScalarTower A Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x)
      algW.toSMul algWS.toSMul algAS.toSMul := by
    refine @IsScalarTower.of_algebraMap_eq' A Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x)
      _ _ _ algW algWS algAS ?_
    ext a
    have hcomm : X.str.appTop ≫ X.toScheme.presheaf.germ ⊤ x trivial =
        X.str.appLE ⊤ W le_top ≫ X.toScheme.presheaf.germ W x hxW := by
      dsimp only [Scheme.Hom.appLE]
      rw [Category.assoc, X.toScheme.presheaf.germ_res]
      rfl
    exact RingHom.congr_fun
      (congrArg (fun φ : CommRingCat.of A ⟶ X.toScheme.presheaf.stalk x => φ.hom)
        (congrArg ((Scheme.ΓSpecIso (.of A)).inv ≫ ·) hcomm)) a
  have hnt : Nontrivial Γ(X.toScheme, W) :=
    @LocallyRingedSpace.component_nontrivial X.toScheme.toLocallyRingedSpace W ⟨x, hxW⟩
  obtain ⟨hsm, hfs, hflatW, hlciW, ⟨eW⟩⟩ :=
    @smooth_flat_lci_of_standardSmoothOne A Γ(X.toScheme, W) _ _ algW hnt hstd
  have hloc : @IsLocalization.AtPrime Γ(X.toScheme, W) _ (X.toScheme.presheaf.stalk x) _ algWS
      (hW.primeIdealOf ⟨x, hxW⟩).asIdeal (hW.primeIdealOf ⟨x, hxW⟩).isPrime :=
    hW.isLocalization_stalk ⟨x, hxW⟩
  have hfe : @Algebra.FormallyEtale Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x) _ _ algWS :=
    @Algebra.FormallyEtale.of_isLocalization Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x) _ _
      (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl algWS hloc
  have hflatWS : @Module.Flat Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x) _ _ algWS.toModule :=
    @IsLocalization.flat Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x) _ _ algWS
      (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl hloc
  have hflatS : @Module.Flat A (X.toScheme.presheaf.stalk x) _ _ algAS.toModule :=
    @Module.Flat.trans A Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x) _ _ algW _
      algAS.toModule algWS.toModule hst hflatW hflatWS
  have hfsS : @Algebra.FormallySmooth A (X.toScheme.presheaf.stalk x) _ _ algAS :=
    @Algebra.FormallySmooth.comp A _ Γ(X.toScheme, W) _ algW (X.toScheme.presheaf.stalk x)
      _ algAS algWS hst hfs (formallySmooth_of_formallyEtale hfe)
  have eK : @KaehlerDifferential A (X.toScheme.presheaf.stalk x) _ _ algAS ≃ₗ[X.toScheme.presheaf.stalk x]
      X.toScheme.presheaf.stalk x := by
    let e1 := (@KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A Γ(X.toScheme, W)
      (X.toScheme.presheaf.stalk x) _ _ _ algW algAS algWS hst hfe).symm
    let e2 := @tensorBaseEquivSelf Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x)
      (@KaehlerDifferential A Γ(X.toScheme, W) _ _ algW) _ _ algWS _ _ eW
    exact e1.trans e2
  refine ⟨hflatS, hfsS, ⟨eK⟩, fun i hi => ?_⟩
  have hneg_W : ∀ j : ℤ, j < 0 →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X.toScheme, W)) j).obj
        (CommAlgCat.cotangentComplexDerived.{u, u} A
          (@CommAlgCat.of A _ Γ(X.toScheme, W) _ algW))) := by
    intro j hj
    by_cases hj2 : j ≤ -2
    · exact @CommAlgCat.isZero_homology_cotangentComplexDerived_of_isLocalCompleteIntersection
        A _ Γ(X.toScheme, W) _ algW hlciW j hj2
    · have hj1 : j = -1 := by omega
      subst hj1
      have hss1 : Subsingleton (@Algebra.H1Cotangent A Γ(X.toScheme, W) _ _ algW) :=
        hfs.subsingleton_h1Cotangent
      have hH : IsZero ((CommAlgCat.cotangentComplex.{u, u} A
          (@CommAlgCat.of A _ Γ(X.toScheme, W) _ algW)).homology (-1)) :=
        @IsZero.of_iso _ _ _ _
          (ModuleCat.isZero_of_subsingleton _)
          (@Stacks.Cotangent.cotangentComplexHomologyNegOneIsoH1Cotangent A _
            (@CommAlgCat.of A _ Γ(X.toScheme, W) _ algW))
      exact hH.of_iso ((DerivedCategory.homologyFunctorFactors _ (-1)).app _)
  have hGE_W : DerivedCategory.TStructure.t.IsGE
      (CommAlgCat.cotangentComplexDerived.{u, u} A (@CommAlgCat.of A _ Γ(X.toScheme, W) _ algW)) 0 :=
    (DerivedCategory.isGE_iff _ 0).mpr hneg_W
  have hLE_W : DerivedCategory.TStructure.t.IsLE
      (CommAlgCat.cotangentComplexDerived.{u, u} A (@CommAlgCat.of A _ Γ(X.toScheme, W) _ algW)) 0 :=
    (DerivedCategory.isLE_iff _ 0).mpr (fun j hj =>
      ((HomologicalComplex.exactAt_iff_isZero_homology _ j).mp
        (HomologicalComplex.ExactAt.of_isZero
          (CommAlgCat.cotangentComplex_isZero_pos.{u, u} A _ j hj))).of_iso
        ((DerivedCategory.homologyFunctorFactors _ j).app _))
  obtain ⟨MW, ⟨eSingleW⟩⟩ := @DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (ModuleCat.{u} Γ(X.toScheme, W)) _ _ _ _ 0 hGE_W hLE_W
  have hproj_MW : Projective MW := by
    have hisoMW : MW ≅ (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X.toScheme, W)) 0).obj
        (CommAlgCat.cotangentComplexDerived.{u, u} A (@CommAlgCat.of A _ Γ(X.toScheme, W) _ algW)) :=
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app MW).symm ≪≫
        (DerivedCategory.homologyFunctor _ 0).mapIso eSingleW.symm
    have hH0 : (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X.toScheme, W)) 0).obj
        (CommAlgCat.cotangentComplexDerived.{u, u} A (@CommAlgCat.of A _ Γ(X.toScheme, W) _ algW)) ≅
        ModuleCat.of Γ(X.toScheme, W) Γ(X.toScheme, W) :=
      (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
        CommAlgCat.cotangentComplex_homologyZeroIso.{u, u} A
          (@CommAlgCat.of A _ Γ(X.toScheme, W) _ algW) ≪≫ eW.toModuleIso
    exact Projective.of_iso (hisoMW ≪≫ hH0).symm inferInstance
  have hlocBot : @IsLocalization A _ (⊥ : Submonoid A) A _ (Algebra.id A) :=
    (_root_.isLocalization_iff (⊥ : Submonoid A) A).mpr
      ⟨fun y => by rw [Submonoid.mem_bot.mp y.2]; exact isUnit_one,
       fun z => ⟨⟨z, 1⟩, by simp⟩,
       fun {a b} h => ⟨1, by simpa using h⟩⟩
  obtain ⟨e08SF⟩ := @CommAlgCat.nonempty_cotangentComplexDerivedBaseChange_iso_localization_unconditional.{u}
    A _ Γ(X.toScheme, W) _ algW (⊥ : Submonoid A) (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl
    A _ (Algebra.id A) hlocBot (X.toScheme.presheaf.stalk x) _ algWS hloc algAS hst algAS
    (@IsScalarTower.of_algebraMap_eq' A A (X.toScheme.presheaf.stalk x) _ _ _ (Algebra.id A)
      algAS algAS rfl)
    (fun s hs => by rw [Submonoid.mem_bot.mp hs, map_one]; exact (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl.one_mem)
  exact (derivedExtensionScalars_single_projective_isZero_neg
    (@algebraMap Γ(X.toScheme, W) (X.toScheme.presheaf.stalk x) _ _ algWS)
    MW hproj_MW _ eSingleW i hi).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso e08SF.symm)

/-- The `A`-algebra structure on `k` induced by `aug : A →ₐ[k] k`. -/
@[instance_reducible]
def augAlgebra {k A : Type u} [Field k] [CommRing A] [Algebra k A] (aug : A →ₐ[k] k) :
    Algebra A k :=
  aug.toRingHom.toAlgebra

/-- The `A`-algebra structure on `S ⧸ (ker aug).map (algebraMap A S)`. -/
@[instance_reducible]
def quotKerAugAlgebraA {k A S : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) [CommRing S] [Algebra A S] :
    Algebra A (S ⧸ (RingHom.ker aug.toRingHom).map (algebraMap A S)) :=
  Ideal.Quotient.algebra A

/-- The `k`-algebra structure on `S ⧸ (ker aug).map (algebraMap A S)` induced by `A →ₐ[k] k`
via `k → A → S → S ⧸ (ker aug)S`. -/
@[instance_reducible]
def quotKerAugAlgebraK {k A S : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) [CommRing S] [Algebra A S] :
    Algebra k (S ⧸ (RingHom.ker aug.toRingHom).map (algebraMap A S)) :=
  ((Ideal.Quotient.mk ((RingHom.ker aug.toRingHom).map (algebraMap A S))).comp
    ((algebraMap A S).comp (algebraMap k A))).toAlgebra

/-- Helper: `k ⊗[A] S ≃+* S ⧸ (ker aug) S` using typeclass `[Algebra A k]` compatible with `aug`. -/
noncomputable def tensorResidueEquivQuotOfEq {k A S : Type u} [Field k] [CommRing A] [Algebra k A]
    [Algebra A k] (aug : A →ₐ[k] k) (haug : ∀ a : A, algebraMap A k a = aug a)
    [CommRing S] [Algebra A S] :
    (k ⊗[A] S) ≃+* (S ⧸ (RingHom.ker aug.toRingHom).map (algebraMap A S)) := by
  classical
  let J : Ideal S := (RingHom.ker aug.toRingHom).map (algebraMap A S)
  let toAlg1 : k →ₐ[A] (S ⧸ J) :=
    { toRingHom := (Ideal.Quotient.mk J).comp ((algebraMap A S).comp (algebraMap k A))
      commutes' := fun a => by
        change Ideal.Quotient.mk J (algebraMap A S (algebraMap k A (algebraMap A k a))) =
          Ideal.Quotient.mk J (algebraMap A S a)
        rw [haug a, eq_comm, Ideal.Quotient.eq, ← map_sub]
        refine Ideal.subset_span ⟨a - algebraMap k A (aug a), ?_, rfl⟩
        simp [RingHom.mem_ker] }
  let toAlg2 : S →ₐ[A] (S ⧸ J) := Ideal.Quotient.mkₐ A J
  let fwd : (k ⊗[A] S) →+* (S ⧸ J) :=
    (Algebra.TensorProduct.lift toAlg1 toAlg2 (fun _ _ => Commute.all _ _)).toRingHom
  have hfwd_one : ∀ s : S, fwd ((1 : k) ⊗ₜ[A] s) = Ideal.Quotient.mk J s := fun s => by
    change (Algebra.TensorProduct.lift toAlg1 toAlg2 _).toRingHom ((1 : k) ⊗ₜ[A] s) =
      Ideal.Quotient.mk J s
    erw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  let bwd : (S ⧸ J) →+* (k ⊗[A] S) :=
    Ideal.Quotient.lift J (Algebra.TensorProduct.includeRight.toRingHom : S →+* (k ⊗[A] S))
      (fun s hs => by
        induction hs using Submodule.span_induction with
        | mem _ hx =>
          obtain ⟨a, ha, rfl⟩ := hx
          change Algebra.TensorProduct.includeRight (algebraMap A S a) = 0
          rw [Algebra.TensorProduct.includeRight_apply, ← mul_one (algebraMap A S a),
            ← Algebra.smul_def, ← TensorProduct.smul_tmul]
          have ha0 : a • (1 : k) = 0 := by
            rw [Algebra.smul_def, mul_one, haug a]
            exact RingHom.mem_ker.mp ha
          rw [ha0, TensorProduct.zero_tmul]
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add, hx, hy, add_zero]
        | smul c x _ hx =>
          change Algebra.TensorProduct.includeRight (c * x) = 0
          rw [map_mul]
          erw [hx]
          simp)
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.ringHom_ext
    ext s
    change fwd (bwd (Ideal.Quotient.mk J s)) = Ideal.Quotient.mk J s
    have hbwd : bwd (Ideal.Quotient.mk J s) = (1 : k) ⊗ₜ[A] s := by
      dsimp only [bwd]
      rw [Ideal.Quotient.lift_mk]
      rfl
    rw [hbwd, hfwd_one]
  · apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c s =>
      have hc : c ⊗ₜ[A] s = (1 : k) ⊗ₜ[A] (algebraMap A S (algebraMap k A c) * s) := by
        have hc' : c = (algebraMap k A c) • (1 : k) := by
          rw [Algebra.smul_def, mul_one, haug (algebraMap k A c), aug.commutes,
            Algebra.algebraMap_self, RingHom.id_apply]
        conv_lhs => rw [hc']
        rw [TensorProduct.smul_tmul, Algebra.smul_def]
      change bwd (fwd (c ⊗ₜ[A] s)) = c ⊗ₜ[A] s
      rw [hc, hfwd_one]
      dsimp only [bwd]
      rw [Ideal.Quotient.lift_mk]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem tensorResidueEquivQuotOfEq_one_tmul {k A S : Type u} [Field k] [CommRing A] [Algebra k A]
    [Algebra A k] (aug : A →ₐ[k] k) (haug : ∀ a : A, algebraMap A k a = aug a)
    [CommRing S] [Algebra A S] (s : S) :
    tensorResidueEquivQuotOfEq aug haug ((1 : k) ⊗ₜ[A] s) =
      Ideal.Quotient.mk ((RingHom.ker aug.toRingHom).map (algebraMap A S)) s := by
  dsimp only [tensorResidueEquivQuotOfEq]
  rw [RingEquiv.ofRingHom_apply]
  change (Algebra.TensorProduct.lift _ _ _).toRingHom ((1 : k) ⊗ₜ[A] s) = _
  erw [Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) 1 s]
  rw [map_one, one_mul]
  rfl

/-- The canonical isomorphism `k ⊗[A] S ≃+* S ⧸ (ker aug)S`. -/
noncomputable def tensorResidueEquivQuot {k A S : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) [CommRing S] [Algebra A S] :
    @TensorProduct A _ k S _ _ (augAlgebra aug).toModule _ ≃+*
      (S ⧸ (RingHom.ker aug.toRingHom).map (algebraMap A S)) :=
  @tensorResidueEquivQuotOfEq k A S _ _ _ (augAlgebra aug) aug (fun _ => rfl) _ _

theorem tensorResidueEquivQuot_one_tmul {k A S : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) [CommRing S] [Algebra A S] (s : S) :
    tensorResidueEquivQuot aug (@TensorProduct.tmul A _ k S _ _ (augAlgebra aug).toModule _ 1 s) =
      Ideal.Quotient.mk ((RingHom.ker aug.toRingHom).map (algebraMap A S)) s :=
  @tensorResidueEquivQuotOfEq_one_tmul k A S _ _ _ (augAlgebra aug) aug (fun _ => rfl) _ _ s

/-- Every element of `k ⊗[A] S` (with `aug : A →ₐ[k] k`) has the form `1 ⊗ₜ s`. -/
theorem tensorResidue_exists_one_tmul {k A S : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) [CommRing S] [Algebra A S]
    (z : @TensorProduct A _ k S _ _ (augAlgebra aug).toModule _) :
    ∃ s : S, z = @TensorProduct.tmul A _ k S _ _ (augAlgebra aug).toModule _ 1 s := by
  have h1 : ∀ (c : k) (s : S),
      @TensorProduct.tmul A _ k S _ _ (augAlgebra aug).toModule _ c s =
        @TensorProduct.tmul A _ k S _ _ (augAlgebra aug).toModule _ 1
          (algebraMap A S (algebraMap k A c) * s) := by
    intro c s
    have hc : c = @HSMul.hSMul A k k (@instHSMul A k (augAlgebra aug).toSMul)
        (algebraMap k A c) (1 : k) := by
      change c = aug (algebraMap k A c) * 1
      rw [aug.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_one]
    have hsm := @tensorProduct_smul_tmul A k S _ _ _ (augAlgebra aug).toModule _
      (algebraMap k A c) (1 : k) s
    rw [← hc] at hsm
    rw [hsm, Algebra.smul_def]
  induction z using TensorProduct.inductionOn with
  | tmul c s => exact ⟨algebraMap A S (algebraMap k A c) * s, h1 c s⟩
  | add x y hx hy =>
    obtain ⟨sx, rfl⟩ := hx
    obtain ⟨sy, rfl⟩ := hy
    exact ⟨sx + sy, (@TensorProduct.tmul_add A _ k S _ _ (augAlgebra aug).toModule _ 1 sx sy).symm⟩

/-- `B`-algebra structure on `Γ(X, W)` given `str : X ⟶ Spec (.of B)`. -/
@[instance_reducible]
def schemeSectionAlgebraOverSpec {B : Type u} [CommRing B] {X : Scheme.{u}}
    (str : X ⟶ Spec (.of B)) (W : X.Opens) : Algebra B Γ(X, W) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ str.appLE ⊤ W le_top).hom.toAlgebra

/-- `B`-algebra structure on `X.presheaf.stalk x` given `str : X ⟶ Spec (.of B)`. -/
@[instance_reducible]
def schemeStalkAlgebraOverSpec {B : Type u} [CommRing B] {X : Scheme.{u}}
    (str : X ⟶ Spec (.of B)) (x : X) : Algebra B (X.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ str.appTop ≫
    X.presheaf.germ ⊤ x trivial).hom.toAlgebra

/-- Helper: tensor lift of two `A`-algebra maps into a commutative ring `T`. -/
def tensorLiftAlg {A k S T : Type u} [CommRing A] [CommRing k] [CommRing S] [CommRing T]
    [Algebra A k] [Algebra A S] [Algebra A T] (f : k →ₐ[A] T) (g : S →ₐ[A] T) :
    (k ⊗[A] S) →ₐ[A] T :=
  Algebra.TensorProduct.lift f g (fun x y => Commute.all (f x) (g y))

/-- Helper: evaluation of `tensorLiftAlg` on pure tensors. -/
theorem tensorLiftAlg_tmul {A k S T : Type u} [CommRing A] [CommRing k] [CommRing S] [CommRing T]
    [Algebra A k] [Algebra A S] [Algebra A T] (f : k →ₐ[A] T) (g : S →ₐ[A] T) (c : k) (s : S) :
    tensorLiftAlg f g (c ⊗ₜ[A] s) = f c * g s :=
  Algebra.TensorProduct.lift_tmul f g (fun x y => Commute.all (f x) (g y)) c s

/-- Helper: right canonical `A`-algebra inclusion `S →ₐ[A] (k ⊗[A] S)`. -/
def tensorIncludeRightAlg {A k S : Type u} [CommRing A] [CommRing k] [CommRing S]
    [Algebra A k] [Algebra A S] : S →ₐ[A] (k ⊗[A] S) :=
  Algebra.TensorProduct.includeRight

/-- Helper: functorial tensor map `(k ⊗[A] S₁) →ₐ[A] (k ⊗[A] S₂)` induced by `g : S₁ →ₐ[A] S₂`. -/
def tensorMapAlg {A k S₁ S₂ : Type u} [CommRing A] [CommRing k] [CommRing S₁] [CommRing S₂]
    [Algebra A k] [Algebra A S₁] [Algebra A S₂] (g : S₁ →ₐ[A] S₂) :
    (k ⊗[A] S₁) →ₐ[A] (k ⊗[A] S₂) :=
  Algebra.TensorProduct.map (AlgHom.id A k) g

/-- Helper: functorial tensor equivalence `(k ⊗[A] S₁) ≃ₐ[A] (k ⊗[A] S₂)` induced by `e : S₁ ≃ₐ[A] S₂`. -/
def tensorCongrAlg {A k S₁ S₂ : Type u} [CommRing A] [CommRing k] [CommRing S₁] [CommRing S₂]
    [Algebra A k] [Algebra A S₁] [Algebra A S₂] (e : S₁ ≃ₐ[A] S₂) :
    (k ⊗[A] S₁) ≃ₐ[A] (k ⊗[A] S₂) :=
  Algebra.TensorProduct.congr AlgEquiv.refl e

/-- Helper: evaluation of `tensorCongrAlg` on pure tensors. -/
theorem tensorCongrAlg_tmul {A k S₁ S₂ : Type u} [CommRing A] [CommRing k] [CommRing S₁]
    [CommRing S₂] [Algebra A k] [Algebra A S₁] [Algebra A S₂] (e : S₁ ≃ₐ[A] S₂)
    (c : k) (s : S₁) :
    tensorCongrAlg e (c ⊗ₜ[A] s) = c ⊗ₜ[A] e s := by
  rw [tensorCongrAlg, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl

/-- Helper: unit check on `algebraMap` of localization. -/
theorem localizationMapUnits {R : Type u} [CommRing R] {M : Submonoid R} {S : Type u} [CommRing S]
    [Algebra R S] [IsLocalization M S] (y : M) : IsUnit (algebraMap R S y) :=
  IsLocalization.map_units S y

/-- Helper: localization universal lift from `R →+* P` sending `M` to units. -/
def localizationLift {R : Type u} [CommRing R] (M : Submonoid R) {S : Type u} [CommRing S]
    [Algebra R S] [IsLocalization M S] {P : Type u} [CommRing P]
    (g : R →+* P) (hg : ∀ y : M, IsUnit (g y)) : S →+* P :=
  IsLocalization.lift hg

/-- Helper: evaluation of `localizationLift` on `algebraMap r`. -/
theorem localizationLiftEq {R : Type u} [CommRing R] (M : Submonoid R) {S : Type u} [CommRing S]
    [Algebra R S] [IsLocalization M S] {P : Type u} [CommRing P]
    (g : R →+* P) (hg : ∀ y : M, IsUnit (g y)) (r : R) :
    localizationLift M g hg (algebraMap R S r) = g r :=
  IsLocalization.lift_eq hg r

/-- Helper: extensionality of ring homs out of a localization. -/
theorem localizationRingHomExt {R : Type u} [CommRing R] (M : Submonoid R) {S : Type u} [CommRing S]
    [Algebra R S] [IsLocalization M S] {P : Type u} [CommRing P] {j k : S →+* P}
    (h : j.comp (algebraMap R S) = k.comp (algebraMap R S)) : j = k :=
  IsLocalization.ringHom_ext M h

/-- Helper: base-change linear map `(B ⊗[A] Ω[A⁄R]) →ₗ[B] Ω[B⁄R]`. -/
noncomputable def kaehlerMapBaseChange (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    (B ⊗[A] Ω[A⁄R]) →ₗ[B] Ω[B⁄R] :=
  KaehlerDifferential.mapBaseChange R A B

theorem kaehlerMapBaseChange_tmul (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] (b : B) (ω : Ω[A⁄R]) :
    kaehlerMapBaseChange R A B (b ⊗ₜ[A] ω) = b • KaehlerDifferential.map R R A B ω :=
  KaehlerDifferential.mapBaseChange_tmul R A B b ω

/-- Helper: right-factor congruence `(B ⊗[A] M) ≃ₗ[B] (B ⊗[A] N)` from `e : M ≃ₗ[A] N`. -/
def algebraTensorCongrRight (A B M N : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
    (e : M ≃ₗ[A] N) : (B ⊗[A] M) ≃ₗ[B] (B ⊗[A] N) :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) e

/-- Helper: `(B ⊗[A] A) ≃ₗ[B] B` via `AlgebraTensorModule.rid`. -/
def algebraTensorRid (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    (B ⊗[A] A) ≃ₗ[B] B :=
  TensorProduct.AlgebraTensorModule.rid A B B

/-- Auxiliary `RingEquiv` induced by an isomorphism of `Spec`s, factored out to keep kernel `whnf` fast. -/
noncomputable def specIsoRingEquiv {S T : Type u} [CommRing S] [CommRing T]
    (e : Spec (.of T) ≅ Spec (.of S)) : S ≃+* T :=
  ({ hom := Spec.preimage e.hom
     inv := Spec.preimage e.inv
     hom_inv_id := by rw [← Spec.preimage_comp, Iso.inv_hom_id, Spec.preimage_id]
     inv_hom_id := by rw [← Spec.preimage_comp, Iso.hom_inv_id, Spec.preimage_id] } :
    CommRingCat.of S ≅ CommRingCat.of T).commRingCatIsoToRingEquiv

/-- Compatibility of `specIsoRingEquiv` with morphisms on `Spec`. -/
theorem specIsoRingEquiv_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (e : Spec (.of T) ≅ Spec (.of S)) (f : R →+* S) (g : R →+* T)
    (h : e.hom ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g))
    (x : R) :
    specIsoRingEquiv e (f x) = g x := by
  have hpre := congrArg (fun φ => Spec.preimage φ) h
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at hpre
  change (Spec.preimage e.hom).hom (f x) = g x
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hpre) x

/-- From an `IsPullback` square of `Spec` morphisms, construct `k ⊗[A] R ≃+* T` sending
`1 ⊗ₜ r` to `pb r`. -/
theorem isPushoutRing_of_spec_isPullback {A k R T : Type u}
    [CommRing A] [CommRing k] [CommRing R] [CommRing T] [Algebra A k] [Algebra A R]
    (pb : R →+* T) (fst : k →+* T)
    (H : IsPullback (Spec.map (CommRingCat.ofHom pb)) (Spec.map (CommRingCat.ofHom fst))
      (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A k)))) :
    ∃ e : (k ⊗[A] R) ≃+* T, ∀ r : R, e (1 ⊗ₜ[A] r) = pb r := by
  refine ⟨specIsoRingEquiv (H.flip.isoPullback ≪≫ pullbackSpecIso A k R), fun r => ?_⟩
  exact specIsoRingEquiv_comp (H.flip.isoPullback ≪≫ pullbackSpecIso A k R)
    (Algebra.TensorProduct.includeRight (R := A) (A := k) (B := R) : R →+* k ⊗[A] R) pb (by
      rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_snd A k R, H.flip.isoPullback_hom_snd]) r

/-- Generic `Spec` pullback square for a pullback square of schemes over `Spec` bases restricted
along an affine open `W ⊆ X`. -/
theorem isPullback_morphismRestrict_spec_of_isPullback
    {R_S R_T : Type u} [CommRing R_S] [CommRing R_T]
    {X Y : Scheme.{u}} {f : Spec (.of R_T) ⟶ Spec (.of R_S)} {g : Y ⟶ X}
    {iX : X ⟶ Spec (.of R_S)} {iY : Y ⟶ Spec (.of R_T)}
    (H : IsPullback g iY iX f) (W : X.Opens) (hW : IsAffineOpen W)
    (hW₀ : IsAffineOpen (g ⁻¹ᵁ W))
    (f_ring : R_S →+* R_T) (hf_ring : f = Spec.map (CommRingCat.ofHom f_ring))
    (iX_ring : R_S →+* Γ(X, W))
    (hiX_ring : (Scheme.ΓSpecIso (.of R_S)).inv ≫ iX.appLE ⊤ W le_top =
      CommRingCat.ofHom iX_ring) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (g.appLE W (g ⁻¹ᵁ W) le_rfl).hom))
      (Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso (.of R_T)).inv ≫
        iY.appLE ⊤ (g ⁻¹ᵁ W) le_top).hom))
      (Spec.map (CommRingCat.ofHom iX_ring))
      (Spec.map (CommRingCat.ofHom f_ring)) := by
  have H₁ : IsPullback (g ∣_ W) ((g ⁻¹ᵁ W).ι ≫ iY) (W.ι ≫ iX) f :=
    (isPullback_morphismRestrict g W).paste_vert H
  have htop : g ∣_ W ≫ hW.isoSpec.hom =
      hW₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (g.appLE W (g ⁻¹ᵁ W) le_rfl).hom) := by
    rw [← g.resLE_eq_morphismRestrict (U := W), IsAffineOpen.isoSpec_hom, IsAffineOpen.isoSpec_hom,
      CommRingCat.ofHom_hom, ← Scheme.Opens.toSpecΓ_SpecMap_appLE]
  have hleft : ((g ⁻¹ᵁ W).ι ≫ iY) ≫ (Iso.refl (Spec (.of R_T))).hom =
      hW₀.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso (.of R_T)).inv ≫
        iY.appLE ⊤ (g ⁻¹ᵁ W) le_top).hom) := by
    rw [Iso.refl_hom, Category.comp_id, CommRingCat.ofHom_hom]
    exact (congrArg (· ≫ iY) hW₀.isoSpec_hom_fromSpec.symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg (hW₀.isoSpec.hom ≫ ·) (isAffineOpen_fromSpec_comp (g ⁻¹ᵁ W) hW₀ iY)))
  have hright : (W.ι ≫ iX) ≫ (Iso.refl (Spec (.of R_S))).hom =
      hW.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom iX_ring) := by
    rw [Iso.refl_hom, Category.comp_id]
    exact (congrArg (· ≫ iX) hW.isoSpec_hom_fromSpec.symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg (hW.isoSpec.hom ≫ ·)
          ((isAffineOpen_fromSpec_comp W hW iX).trans (congrArg Spec.map hiX_ring))))
  have hbot : f ≫ (Iso.refl (Spec (.of R_S))).hom =
      (Iso.refl (Spec (.of R_T))).hom ≫ Spec.map (CommRingCat.ofHom f_ring) := by
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, hf_ring]
  exact H₁.of_iso hW₀.isoSpec hW.isoSpec (Iso.refl _) (Iso.refl _) htop hleft hright hbot

/-- Auxiliary `Spec` pullback square for an affine open `W ⊆ X` pulled back along `reductionPoint`. -/
theorem pullback_resLE_spec_isPullback {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) {X : Scheme.{u}} (str : X ⟶ Spec (.of A))
    (W : X.Opens) (hW : IsAffineOpen W) :
    let pb := pullback.snd (reductionPoint aug) str
    let W₀ := pb ⁻¹ᵁ W
    IsPullback
      (Spec.map (CommRingCat.ofHom (pb.appLE W W₀ le_rfl).hom))
      (Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso (.of k)).inv ≫
        (pullback.fst (reductionPoint aug) str).appLE ⊤ W₀ le_top).hom))
      (Spec.map (CommRingCat.ofHom (@algebraMap A Γ(X, W) _ _ (schemeSectionAlgebraOverSpec str W))))
      (Spec.map (CommRingCat.ofHom (@algebraMap A k _ _ (augAlgebra aug)))) := by
  intro pb W₀
  have hci : IsClosedImmersion pb :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (reductionPoint aug) str) (isClosedImmersion_reductionPoint aug)
  have hW₀ : IsAffineOpen W₀ :=
    @IsAffineOpen.preimage _ _ W hW pb (@isAffineHom_of_isClosedImmersion _ _ pb hci)
  exact isPullback_morphismRestrict_spec_of_isPullback
    (IsPullback.of_hasPullback (reductionPoint aug) str).flip W hW hW₀
    (@algebraMap A k _ _ (augAlgebra aug))
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))
    (@algebraMap A Γ(X, W) _ _ (schemeSectionAlgebraOverSpec str W))
    (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

/-- For an affine open `W ⊆ X` over `Spec (.of A)`, pulling back along `reductionPoint aug` gives
`k ⊗[A] Γ(X, W) ≃+* Γ(X₀, pb ⁻¹ᵁ W)` compatible with `pb.appLE`. -/
theorem pullback_appLE_isPushout_equiv {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) {X : Scheme.{u}} (str : X ⟶ Spec (.of A))
    (W : X.Opens) (hW : IsAffineOpen W) :
    let pb := pullback.snd (reductionPoint aug) str
    let W₀ := pb ⁻¹ᵁ W
    ∃ e : (@TensorProduct A _ k Γ(X, W) _ _ (augAlgebra aug).toModule
          (schemeSectionAlgebraOverSpec str W).toModule) ≃+*
        Γ((pullback (reductionPoint aug) str), W₀),
      ∀ s : Γ(X, W),
        e (@TensorProduct.tmul A _ k Γ(X, W) _ _ (augAlgebra aug).toModule
          (schemeSectionAlgebraOverSpec str W).toModule 1 s) =
          (pb.appLE W W₀ le_rfl).hom s := by
  intro pb W₀
  exact @isPushoutRing_of_spec_isPullback A k Γ(X, W)
    Γ((pullback (reductionPoint aug) str), W₀) _ _ _ _ (augAlgebra aug)
    (schemeSectionAlgebraOverSpec str W)
    (pb.appLE W W₀ le_rfl).hom
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (pullback.fst (reductionPoint aug) str).appLE ⊤ W₀ le_top).hom
    (pullback_resLE_spec_isPullback aug str W hW)

/-- For `pb = pullback.snd (reductionPoint aug) str` and `x₀` in the special fibre mapping to
`x = pb.base x₀`, `pb.stalkMap x₀` induces `k ⊗[A] 𝒪_{X, x} ≃+* 𝒪_{X₀, x₀}`. -/
theorem pullback_stalk_tensor_equiv {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) {X : Scheme.{u}} (str : X ⟶ Spec (.of A))
    (x₀ : ↥(pullback (reductionPoint aug) str)) :
    let pb := pullback.snd (reductionPoint aug) str
    let x := pb.base x₀
    ∃ e : (@TensorProduct A _ k (X.presheaf.stalk x) _ _ (augAlgebra aug).toModule
          (schemeStalkAlgebraOverSpec str x).toModule) ≃+*
        (pullback (reductionPoint aug) str).presheaf.stalk x₀,
      (∀ g : X.presheaf.stalk x,
        e (@TensorProduct.tmul A _ k (X.presheaf.stalk x) _ _ (augAlgebra aug).toModule
          (schemeStalkAlgebraOverSpec str x).toModule 1 g) =
          (pb.stalkMap x₀).hom g) ∧
      (∀ c : k,
        e (@TensorProduct.tmul A _ k (X.presheaf.stalk x) _ _ (augAlgebra aug).toModule
          (schemeStalkAlgebraOverSpec str x).toModule c 1) =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ (pullback.fst (reductionPoint aug) str).appTop ≫
            (pullback (reductionPoint aug) str).presheaf.germ ⊤ x₀ trivial).hom c) := by
  intro pb x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hci : IsClosedImmersion pb :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (reductionPoint aug) str) (isClosedImmersion_reductionPoint aug)
  let W₀ := pb ⁻¹ᵁ W
  have hxW₀ : x₀ ∈ W₀ := hxW
  have hW₀ : IsAffineOpen W₀ := @IsAffineOpen.preimage _ _ W hW pb (@isAffineHom_of_isClosedImmersion _ _ pb hci)
  obtain ⟨eW, heW_one⟩ := pullback_appLE_isPushout_equiv aug str W hW
  let algAK : Algebra A k := augAlgebra aug
  let algAW : Algebra A Γ(X, W) := schemeSectionAlgebraOverSpec str W
  let algAS : Algebra A (X.presheaf.stalk x) := schemeStalkAlgebraOverSpec str x
  let algWS : Algebra Γ(X, W) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxW⟩
  let algAS₀ : Algebra A ((pullback (reductionPoint aug) str).presheaf.stalk x₀) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ str.appTop ≫ X.presheaf.germ ⊤ x trivial ≫
      (pb.stalkMap x₀)).hom.toAlgebra
  have hstAW : @IsScalarTower A Γ(X, W) (X.presheaf.stalk x)
      algAW.toSMul algWS.toSMul algAS.toSMul := by
    refine @IsScalarTower.of_algebraMap_eq' A Γ(X, W) (X.presheaf.stalk x) _ _ _ algAW algWS algAS ?_
    ext a
    have hcomm : str.appTop ≫ X.presheaf.germ ⊤ x trivial =
        str.appLE ⊤ W le_top ≫ X.presheaf.germ W x hxW := by
      dsimp only [Scheme.Hom.appLE]
      rw [Category.assoc, X.presheaf.germ_res]
      rfl
    exact RingHom.congr_fun
      (congrArg (fun φ : CommRingCat.of A ⟶ X.presheaf.stalk x => φ.hom)
        (congrArg ((Scheme.ΓSpecIso (.of A)).inv ≫ ·) hcomm)) a
  let fwd_k : @AlgHom A k ((pullback (reductionPoint aug) str).presheaf.stalk x₀)
      _ _ _ algAK algAS₀ :=
    { toRingHom := ((Scheme.ΓSpecIso (.of k)).inv ≫
        (pullback.fst (reductionPoint aug) str).appTop ≫
        (pullback (reductionPoint aug) str).presheaf.germ ⊤ x₀ trivial).hom
      commutes' := fun a => by
        change ((Scheme.ΓSpecIso (.of k)).inv ≫
            (pullback.fst (reductionPoint aug) str).appTop ≫
            (pullback (reductionPoint aug) str).presheaf.germ ⊤ x₀ trivial).hom (aug a) =
          (pb.stalkMap x₀).hom (((Scheme.ΓSpecIso (.of A)).inv ≫ str.appTop ≫
            X.presheaf.germ ⊤ x trivial).hom a)
        have haug : (Scheme.ΓSpecIso (.of k)).inv.hom (aug a) =
            (reductionPoint aug).appTop.hom ((Scheme.ΓSpecIso (.of A)).inv.hom a) :=
          congrArg (fun f => f.hom a)
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom aug.toRingHom))
        change ((pullback.fst (reductionPoint aug) str).appTop ≫
            (pullback (reductionPoint aug) str).presheaf.germ ⊤ x₀ trivial).hom
            ((Scheme.ΓSpecIso (.of k)).inv.hom (aug a)) = _
        rw [haug]
        have hsq : (reductionPoint aug).appTop ≫ (pullback.fst (reductionPoint aug) str).appTop =
            str.appTop ≫ pb.appTop := by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, pullback.condition]
        have hg : pb.appTop ≫ (pullback (reductionPoint aug) str).presheaf.germ ⊤ x₀ trivial =
            X.presheaf.germ ⊤ x trivial ≫ pb.stalkMap x₀ :=
          (PresheafedSpace.stalkMap_germ pb.toPshHom ⊤ x₀ trivial).symm
        have hassoc : ((Scheme.ΓSpecIso (.of A)).inv ≫ (reductionPoint aug).appTop) ≫
            (pullback.fst (reductionPoint aug) str).appTop ≫
            (pullback (reductionPoint aug) str).presheaf.germ ⊤ x₀ trivial =
            ((Scheme.ΓSpecIso (.of A)).inv ≫ str.appTop) ≫ pb.appTop ≫
            (pullback (reductionPoint aug) str).presheaf.germ ⊤ x₀ trivial := by
          simp only [Category.assoc]
          rw [← Category.assoc _ (pullback.fst (reductionPoint aug) str).appTop _, hsq, Category.assoc]
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
        change (((Scheme.ΓSpecIso (.of A)).inv ≫ (reductionPoint aug).appTop) ≫
            (pullback.fst (reductionPoint aug) str).appTop ≫
            (pullback (reductionPoint aug) str).presheaf.germ ⊤ x₀ trivial).hom a =
          (((Scheme.ΓSpecIso (.of A)).inv ≫ str.appTop) ≫ X.presheaf.germ ⊤ x trivial ≫
            pb.stalkMap x₀).hom a
        rw [hassoc, hg] }
  let fwd_S : @AlgHom A (X.presheaf.stalk x)
      ((pullback (reductionPoint aug) str).presheaf.stalk x₀) _ _ _ algAS algAS₀ :=
    { toRingHom := (pb.stalkMap x₀).hom
      commutes' := fun _ => rfl }
  let fwd : (@TensorProduct A _ k (X.presheaf.stalk x) _ _ algAK.toModule algAS.toModule) →+*
      (pullback (reductionPoint aug) str).presheaf.stalk x₀ :=
    (@tensorLiftAlg A k (X.presheaf.stalk x) ((pullback (reductionPoint aug) str).presheaf.stalk x₀)
      _ _ _ _ algAK algAS algAS₀ fwd_k fwd_S).toRingHom
  let q := hW.primeIdealOf ⟨x, hxW⟩
  let q₀ := hW₀.primeIdealOf ⟨x₀, hxW₀⟩
  have hlocW : @IsLocalization.AtPrime Γ(X, W) _ (X.presheaf.stalk x) _ algWS q.asIdeal q.isPrime :=
    hW.isLocalization_stalk ⟨x, hxW⟩
  let algW₀S₀ : Algebra Γ((pullback (reductionPoint aug) str), W₀)
      ((pullback (reductionPoint aug) str).presheaf.stalk x₀) :=
    TopCat.Presheaf.algebra_section_stalk _ ⟨x₀, hxW₀⟩
  have hlocW₀ : @IsLocalization.AtPrime Γ((pullback (reductionPoint aug) str), W₀) _
      ((pullback (reductionPoint aug) str).presheaf.stalk x₀) _ algW₀S₀ q₀.asIdeal q₀.isPrime :=
    hW₀.isLocalization_stalk ⟨x₀, hxW₀⟩
  let toTenMap : (@TensorProduct A _ k Γ(X, W) _ _ algAK.toModule algAW.toModule) →+*
      (@TensorProduct A _ k (X.presheaf.stalk x) _ _ algAK.toModule algAS.toModule) :=
    (@tensorMapAlg A k Γ(X, W) (X.presheaf.stalk x) _ _ _ _ algAK algAW algAS
      (@IsScalarTower.toAlgHom A Γ(X, W) (X.presheaf.stalk x) _ _ _ algAW algWS algAS hstAW)).toRingHom
  let toTen : Γ((pullback (reductionPoint aug) str), W₀) →+*
      (@TensorProduct A _ k (X.presheaf.stalk x) _ _ algAK.toModule algAS.toModule) :=
    toTenMap.comp eW.symm.toRingHom
  have hcomap : q₀.asIdeal.comap (pb.appLE W W₀ le_rfl).hom = q.asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (@IsAffineOpen.comap_primeIdealOf_appLE _ _ pb x₀ W hW W₀ hW₀ le_rfl hxW₀)
  have hunit : ∀ u : q₀.asIdeal.primeCompl, IsUnit (toTen u.1) := by
    intro ⟨u, hu⟩
    obtain ⟨s, hs⟩ := @tensorResidue_exists_one_tmul k A Γ(X, W) _ _ _ aug _ algAW (eW.symm u)
    have hu_eq : u = (pb.appLE W W₀ le_rfl).hom s := by
      have := congrArg eW hs
      rw [RingEquiv.apply_symm_apply, heW_one] at this
      exact this
    have hs_not : s ∉ q.asIdeal := by
      intro hsq
      apply hu
      rw [hu_eq]
      change s ∈ q₀.asIdeal.comap (pb.appLE W W₀ le_rfl).hom
      rw [hcomap]
      exact hsq
    have hu_germ : IsUnit ((X.presheaf.germ W x hxW).hom s) :=
      @localizationMapUnits Γ(X, W) _ q.asIdeal.primeCompl (X.presheaf.stalk x) _ algWS hlocW ⟨s, hs_not⟩
    have hto : toTen u = @TensorProduct.tmul A _ k (X.presheaf.stalk x) _ _ algAK.toModule
        algAS.toModule 1 ((X.presheaf.germ W x hxW).hom s) := by
      change toTenMap (eW.symm u) = _
      rw [hs]
      rfl
    rw [hto]
    exact hu_germ.map (@tensorIncludeRightAlg A k (X.presheaf.stalk x) _ _ _ algAK algAS).toRingHom
  let bwd : ((pullback (reductionPoint aug) str).presheaf.stalk x₀) →+*
      (@TensorProduct A _ k (X.presheaf.stalk x) _ _ algAK.toModule algAS.toModule) :=
    @localizationLift Γ((pullback (reductionPoint aug) str), W₀) _ q₀.asIdeal.primeCompl
      _ _ algW₀S₀ hlocW₀ _ _ toTen hunit
  have hfwd_one : ∀ g : X.presheaf.stalk x,
      fwd (@TensorProduct.tmul A _ k (X.presheaf.stalk x) _ _ algAK.toModule algAS.toModule 1 g) =
        (pb.stalkMap x₀).hom g := fun g => by
    dsimp only [fwd]
    change tensorLiftAlg fwd_k fwd_S (1 ⊗ₜ[A] g) = (pb.stalkMap x₀).hom g
    rw [@tensorLiftAlg_tmul A k (X.presheaf.stalk x)
      ((pullback (reductionPoint aug) str).presheaf.stalk x₀) _ _ _ _ algAK algAS algAS₀
      fwd_k fwd_S 1 g, map_one, one_mul]
    rfl
  have hgerm_appLE : pb.appLE W W₀ le_rfl ≫
      (pullback (reductionPoint aug) str).presheaf.germ W₀ x₀ hxW₀ =
      X.presheaf.germ W x hxW ≫ pb.stalkMap x₀ := by
    dsimp only [Scheme.Hom.appLE]
    rw [Category.assoc, TopCat.Presheaf.germ_res]
    exact (PresheafedSpace.stalkMap_germ pb.toPshHom W x₀ hxW₀).symm
  refine ⟨RingEquiv.ofRingHom fwd bwd ?_ ?_, fun g => ?_, fun c => ?_⟩
  · apply @localizationRingHomExt Γ((pullback (reductionPoint aug) str), W₀) _
      q₀.asIdeal.primeCompl _ _ algW₀S₀ hlocW₀
    ext u
    obtain ⟨s, hs⟩ := @tensorResidue_exists_one_tmul k A Γ(X, W) _ _ _ aug _ algAW (eW.symm u)
    have hu_eq : u = (pb.appLE W W₀ le_rfl).hom s := by
      have := congrArg eW hs
      rw [RingEquiv.apply_symm_apply, heW_one] at this
      exact this
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    change fwd (bwd ((algebraMap Γ((pullback (reductionPoint aug) str), W₀) _) u)) =
      (algebraMap Γ((pullback (reductionPoint aug) str), W₀) _) u
    rw [@localizationLiftEq Γ((pullback (reductionPoint aug) str), W₀) _ q₀.asIdeal.primeCompl
      _ _ algW₀S₀ hlocW₀ _ _ toTen hunit u]
    change fwd (toTenMap (eW.symm u)) = _
    rw [hs]
    change fwd (@TensorProduct.tmul A _ k (X.presheaf.stalk x) _ _ algAK.toModule
      algAS.toModule 1 ((X.presheaf.germ W x hxW).hom s)) = _
    rw [hfwd_one, hu_eq]
    exact (congrArg (fun φ : Γ(X, W) ⟶ _ => φ.hom s) hgerm_appLE).symm
  · apply RingHom.ext
    intro z
    obtain ⟨g, rfl⟩ := @tensorResidue_exists_one_tmul k A (X.presheaf.stalk x) _ _ _ aug _ algAS z
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    rw [hfwd_one]
    have hring : bwd.comp (pb.stalkMap x₀).hom =
        (@tensorIncludeRightAlg A k (X.presheaf.stalk x) _ _ _ algAK algAS).toRingHom := by
      apply @localizationRingHomExt Γ(X, W) _ q.asIdeal.primeCompl (X.presheaf.stalk x) _ algWS
        hlocW
      ext s
      simp only [RingHom.coe_comp, Function.comp_apply]
      have hgerm : (pb.stalkMap x₀).hom ((X.presheaf.germ W x hxW).hom s) =
          ((pullback (reductionPoint aug) str).presheaf.germ W₀ x₀ hxW₀).hom
            ((pb.appLE W W₀ le_rfl).hom s) :=
        (congrArg (fun φ : Γ(X, W) ⟶ _ => φ.hom s) hgerm_appLE).symm
      change bwd ((pb.stalkMap x₀).hom ((X.presheaf.germ W x hxW).hom s)) =
        @TensorProduct.tmul A _ k (X.presheaf.stalk x) _ _ algAK.toModule algAS.toModule 1
          ((X.presheaf.germ W x hxW).hom s)
      rw [hgerm]
      have hlift := @localizationLiftEq Γ((pullback (reductionPoint aug) str), W₀) _
        q₀.asIdeal.primeCompl ((pullback (reductionPoint aug) str).presheaf.stalk x₀) _ algW₀S₀
        hlocW₀ _ _ toTen hunit ((pb.appLE W W₀ le_rfl).hom s)
      change bwd (((pullback (reductionPoint aug) str).presheaf.germ W₀ x₀ hxW₀).hom
        ((pb.appLE W W₀ le_rfl).hom s)) = _ at hlift
      rw [hlift]
      change toTenMap (eW.symm ((pb.appLE W W₀ le_rfl).hom s)) = _
      rw [← heW_one s, RingEquiv.symm_apply_apply]
      rfl
    exact DFunLike.congr_fun hring g
  · exact hfwd_one g
  · change tensorLiftAlg fwd_k fwd_S (c ⊗ₜ[A] 1) = _
    rw [@tensorLiftAlg_tmul A k (X.presheaf.stalk x)
      ((pullback (reductionPoint aug) str).presheaf.stalk x₀) _ _ _ _ algAK algAS algAS₀
      fwd_k fwd_S c 1, map_one, mul_one]
    rfl

/-- Helper: triple composition of scheme stalk maps. -/
theorem scheme_stalkMap_comp3 {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (x : X) :
    ((f ≫ g) ≫ h).stalkMap x =
      h.stalkMap (g.base (f.base x)) ≫ g.stalkMap (f.base x) ≫ f.stalkMap x :=
  (Scheme.Hom.stalkMap_comp (f ≫ g) h x).trans
    (congrArg (h.stalkMap (g.base (f.base x)) ≫ ·) (Scheme.Hom.stalkMap_comp f g x))

/-- Stalk map compatibility for right-associated triple composition `f ≫ (g ≫ h)`. -/
theorem scheme_stalkMap_comp_assoc3 {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (x : X) :
    (f ≫ (g ≫ h)).stalkMap x =
      h.stalkMap (g.base (f.base x)) ≫ g.stalkMap (f.base x) ≫ f.stalkMap x :=
  ((Scheme.Hom.stalkMap_comp f (g ≫ h) x).trans
    (congrArg (· ≫ f.stalkMap x) (Scheme.Hom.stalkMap_comp g h (f.base x)))).trans
    (Category.assoc _ _ _)

/-- Compatibility between `appLE ⊤ ⊤ le_top ≫ Γgerm x` and `app ⊤ ≫ germ (f ⁻¹ᵁ ⊤) x`. -/
theorem scheme_appLE_top_top_Γgerm {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    f.appLE ⊤ ⊤ le_top ≫ X.presheaf.Γgerm x =
      f.app ⊤ ≫ X.presheaf.germ (f ⁻¹ᵁ ⊤) x trivial :=
  (Category.assoc _ _ _).trans
    (congrArg (f.app ⊤ ≫ ·)
      (X.presheaf.germ_res (homOfLE (le_top : ⊤ ≤ f ⁻¹ᵁ ⊤)) x trivial))

/-- Elements of `nonZeroDivisors R` in an integral domain are nonzero. -/
theorem isDomain_ne_zero_of_mem_nonZeroDivisors {R : Type u} [CommRing R] [IsDomain R]
    {s : R} (hs : s ∈ nonZeroDivisors R) : s ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero.mp hs

/-- The product of two nonzero elements in an integral domain is nonzero. -/
theorem isDomain_mul_ne_zero {R : Type u} [CommRing R] [IsDomain R] {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  mul_ne_zero ha hb

/-- Every nonzero element of a field is a unit. -/
theorem field_isUnit_of_ne_zero {K : Type u} [Field K] {x : K} (hx : x ≠ 0) : IsUnit x :=
  Ne.isUnit hx

/-- Multiplying a nonzero element of a field by its inverse gives `1`. -/
theorem field_mul_inv_cancel₀ {K : Type u} [Field K] {x : K} (hx : x ≠ 0) : x * x⁻¹ = 1 :=
  mul_inv_cancel₀ hx

/-- In a module over a field `K`, `a • m = 0` with `a ≠ 0` implies `m = 0`. -/
theorem field_inv_smul_eq_zero {K : Type u} {M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {a : K} {m : M} (ha : a ≠ 0) (hm : a • m = 0) : m = 0 :=
  (smul_eq_zero.mp hm).resolve_left ha

/-- A nonzero natural number has nonzero cast in a field of characteristic zero. -/
theorem field_natCast_ne_zero {K : Type u} [Field K] [CharZero K] {n : ℕ} (hn : n ≠ 0) :
    (n : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr hn

/-- In an algebra over a field, an algebraic element is integral. -/
theorem field_isIntegral_of_isAlgebraic {F L : Type u} [Field F] [Ring L] [Algebra F L]
    {z : L} (hz : IsAlgebraic F z) : IsIntegral F z :=
  hz.isIntegral

/-- The inverse of an algebraic element in a field extension is algebraic. -/
theorem field_isAlgebraic_inv {F L : Type u} [CommRing F] [Field L] [Algebra F L]
    {z : L} (hz : IsAlgebraic F z) : IsAlgebraic F z⁻¹ :=
  IsAlgebraic.inv_iff.mpr hz

/-- Evaluating the derivative of a minimal polynomial at its root is nonzero. -/
theorem field_minpoly_deriv_ne_zero {F L : Type u} [Field F] [Ring L] [Algebra F L]
    {z : L} (hz : IsIntegral F z) (hd : (minpoly F z).derivative ≠ 0)
    {p : Polynomial F} (hp : p = minpoly F z) :
    Polynomial.aeval z p.derivative ≠ 0 := by
  intro h0
  subst hp
  exact not_lt_of_ge (minpoly.degree_le_of_ne_zero F z hd h0)
    (Polynomial.degree_derivative_lt (minpoly.ne_zero hz))

/-- Any ring homomorphism from a field into a nontrivial ring is injective. -/
theorem field_ringHom_injective {K L : Type u} [Field K] [Ring L] [Nontrivial L] (f : K →+* L) :
    Function.Injective f :=
  f.injective

/-- Localization of an integral domain at a submonoid not containing `0` is injective. -/
theorem localization_injective_of_isDomain {R S : Type u} [CommRing R] [IsDomain R]
    (M : Submonoid R) [CommRing S] [Algebra R S] [IsLocalization M S] (h0 : (0 : R) ∉ M) :
    Function.Injective (algebraMap R S) :=
  IsLocalization.injective S fun _ hx =>
    mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0x => h0 (h0x ▸ hx))

/-- Every ring homomorphism from a characteristic zero field into a nontrivial ring induces
`CharZero`. -/
theorem field_charZero_of_ringHom {k L : Type u} [Field k] [CharZero k] [Ring L] [Nontrivial L]
    (f : k →+* L) : CharZero L :=
  charZero_of_injective_ringHom f.injective

/-- `1 ≠ 0` in a field. -/
theorem field_one_ne_zero {K : Type u} [Field K] : (1 : K) ≠ 0 :=
  one_ne_zero

/-- Helper: zero-product property from explicit `IsDomain`. -/
theorem mul_eq_zero_of_isDomain {R : Type*} [Ring R] (hdom : IsDomain R)
    {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  (@isDomain_iff_noZeroDivisors_and_nontrivial R _ |>.mp hdom).1.eq_zero_or_eq_zero_of_mul_eq_zero h

/-- Helper: left cancellation from explicit `IsDomain`. -/
theorem mul_left_cancel_of_isDomain {R : Type*} [Ring R] (hdom : IsDomain R)
    {a b c : R} (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  sub_eq_zero.mp ((mul_eq_zero_of_isDomain hdom (by rw [mul_sub, sub_eq_zero, h])).resolve_left ha)

/-- Helper: right cancellation from explicit `IsDomain`. -/
theorem mul_right_cancel_of_isDomain {R : Type*} [Ring R] (hdom : IsDomain R)
    {a b c : R} (hb : b ≠ 0) (h : a * b = c * b) : a = c :=
  sub_eq_zero.mp ((mul_eq_zero_of_isDomain hdom (by rw [sub_mul, sub_eq_zero, h])).resolve_right hb)

/-- Base change of `𝒟.cover.toHom.stalkMap x` along `A → k` matches `π.toHom.stalkMap x₀`
for `x = (deformationReductionMap 𝒟).base x₀`. -/
theorem deformation_stalk_compat {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [IsArtinianRing A] {C D : SmoothCurve k} {π : CurveCover k C D}
    {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug) (x₀ : C.toScheme) :
    let x := (deformationReductionMap 𝒟).base x₀
    let y₀ := π.toHom.base x₀
    let y := 𝒟.cover.toHom.base x
    ∃ (eC : (@TensorProduct A _ k (𝒟.C_A.toScheme.presheaf.stalk x) _ _
        (augAlgebra aug).toModule (relSmoothCurveStalkAlgebra 𝒟.C_A x).toModule) ≃+*
          (C.toScheme.presheaf.stalk x₀))
      (eD : (@TensorProduct A _ k ((constCurve D A).toScheme.presheaf.stalk y) _ _
        (augAlgebra aug).toModule (relSmoothCurveStalkAlgebra (constCurve D A) y).toModule) ≃+*
          (D.toScheme.presheaf.stalk y₀)),
      (∀ g : (constCurve D A).toScheme.presheaf.stalk y,
        eC (@TensorProduct.tmul A _ k (𝒟.C_A.toScheme.presheaf.stalk x) _ _
          (augAlgebra aug).toModule (relSmoothCurveStalkAlgebra 𝒟.C_A x).toModule
          1 ((𝒟.cover.toHom.stalkMap x).hom g)) =
        (π.toHom.stalkMap x₀).hom (eD (@TensorProduct.tmul A _ k
          ((constCurve D A).toScheme.presheaf.stalk y) _ _
          (augAlgebra aug).toModule (relSmoothCurveStalkAlgebra (constCurve D A) y).toModule 1 g))) ∧
      (∀ c : k, eC (@TensorProduct.tmul A _ k (𝒟.C_A.toScheme.presheaf.stalk x) _ _
          (augAlgebra aug).toModule (relSmoothCurveStalkAlgebra 𝒟.C_A x).toModule c 1) =
        (@algebraMap k (C.toScheme.presheaf.stalk x₀) _ _ (smoothCurveStalkAlgebra C x₀)) c) ∧
      (∀ c : k, eD (@TensorProduct.tmul A _ k ((constCurve D A).toScheme.presheaf.stalk y) _ _
          (augAlgebra aug).toModule (relSmoothCurveStalkAlgebra (constCurve D A) y).toModule c 1) =
        (@algebraMap k (D.toScheme.presheaf.stalk y₀) _ _ (smoothCurveStalkAlgebra D y₀)) c) := by
  intro x y₀ y
  let x₀_pb : ↥(pullback (reductionPoint aug) 𝒟.C_A.str) := 𝒟.redIso.inv.base x₀
  let pbC := pullback.snd (reductionPoint aug) 𝒟.C_A.str
  obtain ⟨eC_pb, heC_pb_one, heC_pb_k⟩ := pullback_stalk_tensor_equiv aug 𝒟.C_A.str x₀_pb
  let y₀_pb : ↥(pullback (reductionPoint aug) (constCurve D A).str) :=
    (constCurveFibreIso D aug).inv.base y₀
  let pbD := pullback.snd (reductionPoint aug) (constCurve D A).str
  have hy_eq : pbD.base y₀_pb = y := by
    change (constCurveReductionMap D aug).base (π.toHom.base x₀) = 𝒟.cover.toHom.base x
    change (π.toHom ≫ constCurveReductionMap D aug).base x₀ =
      (deformationReductionMap 𝒟 ≫ 𝒟.cover.toHom).base x₀
    rw [deformationReductionMap_comp_cover]
  obtain ⟨eD_pb, heD_pb_one, heD_pb_k⟩ := pullback_stalk_tensor_equiv aug (constCurve D A).str y₀_pb
  have hisoC : IsIso (𝒟.redIso.inv.stalkMap x₀) := by infer_instance
  have hisoD : IsIso ((constCurveFibreIso D aug).inv.stalkMap y₀) := by infer_instance
  let isoC_stalk : (𝒟.C_A.fibre (reductionPoint aug)).toScheme.presheaf.stalk x₀_pb ≅
      C.toScheme.presheaf.stalk x₀ :=
    @asIso _ _ _ _ _ hisoC
  let isoD_stalk : ((constCurve D A).fibre (reductionPoint aug)).toScheme.presheaf.stalk y₀_pb ≅
      D.toScheme.presheaf.stalk y₀ :=
    @asIso _ _ _ _ _ hisoD
  let algAK : Algebra A k := augAlgebra aug
  let eC : (@TensorProduct A _ k (𝒟.C_A.toScheme.presheaf.stalk x) _ _ algAK.toModule
        (relSmoothCurveStalkAlgebra 𝒟.C_A x).toModule) ≃+*
      C.toScheme.presheaf.stalk x₀ :=
    eC_pb.trans isoC_stalk.commRingCatIsoToRingEquiv
  let eSt := ((constCurve D A).toScheme.presheaf.stalkCongr
    (Inseparable.of_eq hy_eq.symm)).commRingCatIsoToRingEquiv
  let algAy : Algebra A ((constCurve D A).toScheme.presheaf.stalk y) :=
    relSmoothCurveStalkAlgebra (constCurve D A) y
  let algAy' : Algebra A ((constCurve D A).toScheme.presheaf.stalk (pbD.base y₀_pb)) :=
    schemeStalkAlgebraOverSpec (constCurve D A).str (pbD.base y₀_pb)
  let eAlg : @AlgEquiv A ((constCurve D A).toScheme.presheaf.stalk y)
      ((constCurve D A).toScheme.presheaf.stalk (pbD.base y₀_pb)) _ _ _ algAy algAy' :=
    { toRingEquiv := eSt
      commutes' := fun a => by
        have hgerm : (constCurve D A).toScheme.presheaf.germ ⊤ y trivial ≫
            ((constCurve D A).toScheme.presheaf.stalkCongr (Inseparable.of_eq hy_eq.symm)).hom =
            (constCurve D A).toScheme.presheaf.germ ⊤ (pbD.base y₀_pb) trivial :=
          (constCurve D A).toScheme.presheaf.germ_stalkSpecializes (U := ⊤) trivial
            (Inseparable.of_eq hy_eq.symm).ge
        exact RingHom.congr_fun
          (congrArg (fun ψ : Γ((constCurve D A).toScheme, ⊤) ⟶
              (constCurve D A).toScheme.presheaf.stalk (pbD.base y₀_pb) =>
              ((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appTop ≫ ψ).hom) hgerm) a }
  let eD_cong : (@TensorProduct A _ k ((constCurve D A).toScheme.presheaf.stalk y) _ _
        algAK.toModule (relSmoothCurveStalkAlgebra (constCurve D A) y).toModule) ≃+*
      (@TensorProduct A _ k ((constCurve D A).toScheme.presheaf.stalk (pbD.base y₀_pb)) _ _
        algAK.toModule (schemeStalkAlgebraOverSpec (constCurve D A).str (pbD.base y₀_pb)).toModule) :=
    (@tensorCongrAlg A k
        ((constCurve D A).toScheme.presheaf.stalk y)
        ((constCurve D A).toScheme.presheaf.stalk (pbD.base y₀_pb))
        _ _ _ _ algAK algAy algAy' eAlg).toRingEquiv
  let eD := (eD_cong.trans eD_pb).trans isoD_stalk.commRingCatIsoToRingEquiv
  refine ⟨eC, eD, ?_, ?_, ?_⟩
  · intro g
    dsimp [eC, eD]
    erw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply, heC_pb_one]
    have heDc : eD_cong (@TensorProduct.tmul A _ k
        ((constCurve D A).toScheme.presheaf.stalk y) _ _ algAK.toModule
          (relSmoothCurveStalkAlgebra (constCurve D A) y).toModule 1 g) =
        @TensorProduct.tmul A _ k ((constCurve D A).toScheme.presheaf.stalk (pbD.base y₀_pb))
          _ _ algAK.toModule (schemeStalkAlgebraOverSpec (constCurve D A).str (pbD.base y₀_pb)).toModule 1
          (((constCurve D A).toScheme.presheaf.stalkCongr
            (Inseparable.of_eq hy_eq.symm)).hom.hom g) := rfl
    rw [heDc, heD_pb_one]
    change isoC_stalk.hom.hom ((pbC.stalkMap x₀_pb).hom ((𝒟.cover.toHom.stalkMap x).hom g)) =
      (π.toHom.stalkMap x₀).hom (isoD_stalk.hom.hom ((pbD.stalkMap y₀_pb).hom
        (((constCurve D A).toScheme.presheaf.stalkCongr
          (Inseparable.of_eq hy_eq.symm)).hom.hom g)))
    have hLHS : isoC_stalk.hom.hom ((pbC.stalkMap x₀_pb).hom ((𝒟.cover.toHom.stalkMap x).hom g)) =
        ((deformationReductionMap 𝒟 ≫ 𝒟.cover.toHom).stalkMap x₀).hom g := by
      have hmor : (𝒟.cover.toHom.stalkMap x ≫ pbC.stalkMap x₀_pb) ≫ isoC_stalk.hom =
          (deformationReductionMap 𝒟 ≫ 𝒟.cover.toHom).stalkMap x₀ := by
        refine Eq.trans ?_ (scheme_stalkMap_comp3 𝒟.redIso.inv pbC 𝒟.cover.toHom x₀).symm
        rfl
      exact congrArg (fun φ : _ ⟶ C.toScheme.presheaf.stalk x₀ => φ.hom g) hmor
    have hRHS : (π.toHom.stalkMap x₀).hom (isoD_stalk.hom.hom ((pbD.stalkMap y₀_pb).hom
          (((constCurve D A).toScheme.presheaf.stalkCongr
            (Inseparable.of_eq hy_eq.symm)).hom.hom g))) =
        (((constCurve D A).toScheme.presheaf.stalkCongr (Inseparable.of_eq hy_eq.symm)).hom ≫
          (π.toHom ≫ constCurveReductionMap D aug).stalkMap x₀).hom g := by
      have hmor : pbD.stalkMap y₀_pb ≫ isoD_stalk.hom ≫ π.toHom.stalkMap x₀ =
          (π.toHom ≫ constCurveReductionMap D aug).stalkMap x₀ :=
        (scheme_stalkMap_comp_assoc3 π.toHom (constCurveFibreIso D aug).inv pbD x₀).symm
      exact congrArg (fun φ : _ ⟶ C.toScheme.presheaf.stalk x₀ =>
        (((constCurve D A).toScheme.presheaf.stalkCongr
          (Inseparable.of_eq hy_eq.symm)).hom ≫ φ).hom g) hmor
    rw [hLHS, hRHS]
    exact congrArg (fun φ : ((constCurve D A).toScheme.presheaf.stalk y ⟶
        C.toScheme.presheaf.stalk x₀) => φ.hom g)
      (Scheme.Hom.stalkMap_congr_hom _ _ (deformationReductionMap_comp_cover 𝒟) x₀)
  · intro c
    dsimp [eC]
    erw [RingEquiv.trans_apply, heC_pb_k]
    have hgerm : (𝒟.C_A.fibre (reductionPoint aug)).toScheme.presheaf.germ ⊤
          (𝒟.redIso.inv.base x₀) trivial ≫ 𝒟.redIso.inv.stalkMap x₀ =
        𝒟.redIso.inv.appTop ≫ C.toScheme.presheaf.germ ⊤ x₀ trivial :=
      PresheafedSpace.stalkMap_germ 𝒟.redIso.inv.toPshHom ⊤ x₀ trivial
    change (((Scheme.ΓSpecIso (.of k)).inv ≫ (𝒟.C_A.fibre (reductionPoint aug)).str.appTop ≫
        (𝒟.C_A.fibre (reductionPoint aug)).toScheme.presheaf.germ ⊤ (𝒟.redIso.inv.base x₀)
          trivial) ≫ 𝒟.redIso.inv.stalkMap x₀).hom c = _
    rw [Category.assoc, Category.assoc, hgerm, ← Category.assoc _ 𝒟.redIso.inv.appTop _,
      ← Scheme.Hom.comp_appTop,
      show 𝒟.redIso.inv ≫ (𝒟.C_A.fibre (reductionPoint aug)).str = C.str from by
        rw [← 𝒟.redIso_str, Iso.inv_hom_id_assoc]]
    exact RingHom.congr_fun
      (congrArg CommRingCat.Hom.hom
        (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
          (scheme_appLE_top_top_Γgerm C.str x₀).symm)) c
  · intro c
    dsimp [eD]
    erw [RingEquiv.trans_apply, RingEquiv.trans_apply]
    have heDc_k : eD_cong (@TensorProduct.tmul A _ k
        ((constCurve D A).toScheme.presheaf.stalk y) _ _ algAK.toModule
        (relSmoothCurveStalkAlgebra (constCurve D A) y).toModule c 1) =
        @TensorProduct.tmul A _ k ((constCurve D A).toScheme.presheaf.stalk (pbD.base y₀_pb))
          _ _ algAK.toModule (schemeStalkAlgebraOverSpec (constCurve D A).str (pbD.base y₀_pb)).toModule
          c 1 :=
      (@tensorCongrAlg_tmul A k _ _ _ _ _ _ algAK algAy algAy' eAlg c 1).trans (by
        rw [show (eAlg 1) = 1 from map_one _])
    rw [heDc_k]
    change isoD_stalk.hom.hom (eD_pb (@TensorProduct.tmul A _ k
        ((constCurve D A).toScheme.presheaf.stalk (pbD.base y₀_pb)) _ _
        algAK.toModule (schemeStalkAlgebraOverSpec (constCurve D A).str (pbD.base y₀_pb)).toModule c 1)) = _
    rw [heD_pb_k]
    have hgerm : ((constCurve D A).fibre (reductionPoint aug)).toScheme.presheaf.germ ⊤
          ((constCurveFibreIso D aug).inv.base y₀) trivial ≫
          (constCurveFibreIso D aug).inv.stalkMap y₀ =
        (constCurveFibreIso D aug).inv.appTop ≫ D.toScheme.presheaf.germ ⊤ y₀ trivial :=
      PresheafedSpace.stalkMap_germ (constCurveFibreIso D aug).inv.toPshHom ⊤ y₀ trivial
    change (((Scheme.ΓSpecIso (.of k)).inv ≫ ((constCurve D A).fibre (reductionPoint aug)).str.appTop ≫
        ((constCurve D A).fibre (reductionPoint aug)).toScheme.presheaf.germ ⊤
          ((constCurveFibreIso D aug).inv.base y₀) trivial) ≫
        (constCurveFibreIso D aug).inv.stalkMap y₀).hom c = _
    rw [Category.assoc, Category.assoc, hgerm, ← Category.assoc _ (constCurveFibreIso D aug).inv.appTop _,
      ← Scheme.Hom.comp_appTop]
    have hDstr : (constCurveFibreIso D aug).inv ≫
        ((constCurve D A).fibre (reductionPoint aug)).str = D.str := by
      dsimp only [constCurveFibreIso, RelativeSmoothCurve.fibre, RelativeSmoothCurve.baseChange,
        constCurve]
      exact pullback.lift_fst _ _ _
    rw [hDstr]
    exact RingHom.congr_fun
      (congrArg CommRingCat.Hom.hom
        (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
          (scheme_appLE_top_top_Γgerm D.str _).symm)) c

/-- `IsScalarTower k 𝒪_{D, π x₀} 𝒪_{C, x₀}` on smooth curve stalks. -/
theorem smoothCurve_stalk_isScalarTower {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) (x₀ : C.toScheme) :
    @IsScalarTower k (D.toScheme.presheaf.stalk (π.toHom x₀)) (C.toScheme.presheaf.stalk x₀)
      (smoothCurveStalkAlgebra D (π.toHom x₀)).toSMul
      (schemeStalkAlgebra π.toHom x₀).toSMul
      (smoothCurveStalkAlgebra C x₀).toSMul := by
  refine @IsScalarTower.of_algebraMap_eq' k (D.toScheme.presheaf.stalk (π.toHom x₀))
    (C.toScheme.presheaf.stalk x₀) _ _ _
    (smoothCurveStalkAlgebra D (π.toHom x₀))
    (schemeStalkAlgebra π.toHom x₀)
    (smoothCurveStalkAlgebra C x₀) ?_
  ext c
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ C.str.appLE ⊤ ⊤ le_top ≫
      C.toScheme.presheaf.Γgerm x₀).hom c =
    (π.toHom.stalkMap x₀).hom (((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appLE ⊤ ⊤ le_top ≫
      D.toScheme.presheaf.Γgerm (π.toHom x₀)).hom c)
  rw [← CommRingCat.comp_apply]
  have hcomm : C.str.appLE ⊤ ⊤ le_top ≫ C.toScheme.presheaf.Γgerm x₀ =
      (D.str.appLE ⊤ ⊤ le_top ≫ D.toScheme.presheaf.Γgerm (π.toHom x₀)) ≫
        π.toHom.stalkMap x₀ := by
    have hC : C.str.appLE ⊤ ⊤ le_top ≫ C.toScheme.presheaf.Γgerm x₀ =
        C.str.app ⊤ ≫ C.toScheme.presheaf.germ (C.str ⁻¹ᵁ ⊤) x₀ trivial :=
      scheme_appLE_top_top_Γgerm C.str x₀
    have hD : (D.str.appLE ⊤ ⊤ le_top ≫ D.toScheme.presheaf.Γgerm (π.toHom x₀)) ≫
          π.toHom.stalkMap x₀ =
        D.str.app ⊤ ≫ π.toHom.app (D.str ⁻¹ᵁ ⊤) ≫
          C.toScheme.presheaf.germ (π.toHom ⁻¹ᵁ (D.str ⁻¹ᵁ ⊤)) x₀ trivial :=
      (congrArg (· ≫ π.toHom.stalkMap x₀) (scheme_appLE_top_top_Γgerm D.str (π.toHom x₀))).trans
        ((Category.assoc (D.str.app ⊤) _ _).trans
          (congrArg (D.str.app ⊤ ≫ ·)
            (PresheafedSpace.stalkMap_germ π.toHom.toPshHom (D.str ⁻¹ᵁ ⊤) x₀ trivial)))
    rw [hC, hD]
    have hover : ∀ {f g : C.toScheme ⟶ Spec (.of k)}, f = g →
        f.app ⊤ ≫ C.toScheme.presheaf.germ (f ⁻¹ᵁ ⊤) x₀ trivial =
          g.app ⊤ ≫ C.toScheme.presheaf.germ (g ⁻¹ᵁ ⊤) x₀ trivial := by
      intro f g h; subst h; rfl
    exact hover π.over.symm
  exact RingHom.congr_fun
    (congrArg (fun φ : CommRingCat.of k ⟶ C.toScheme.presheaf.stalk x₀ => φ.hom)
      (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) hcomm)) c

/-- Internal `KaehlerDifferential.D` vanishing pushforward under typeclass instances. -/
theorem kaehler_D_comp_zero_aux {k S T : Type u} [CommRing k] [CommRing S] [CommRing T]
    [Algebra k S] [Algebra S T] [Algebra k T] [IsScalarTower k S T] [SMulCommClass k S T]
    {x : S} (hx : KaehlerDifferential.D k S x = 0) :
    KaehlerDifferential.D k T (algebraMap S T x) = 0 := by
  rw [← KaehlerDifferential.map_D k k S T x, hx, map_zero]

/-- Pushforward of `KaehlerDifferential.D k S x = 0` to `KaehlerDifferential.D k T (algebraMap S T x) = 0`
without `OreLocalization` typeclass synthesis at call sites. -/
theorem kaehler_D_comp_zero {k S T : Type u} [CommRing k] [CommRing S] [CommRing T]
    (algS : Algebra k S) (algST : Algebra S T) (algT : Algebra k T)
    (hst : ∀ c : k, (@algebraMap S T _ _ algST) ((@algebraMap k S _ _ algS) c) =
      (@algebraMap k T _ _ algT) c)
    {x : S} (hx : @KaehlerDifferential.D k S _ _ algS x = 0) :
    @KaehlerDifferential.D k T _ _ algT (@algebraMap S T _ _ algST x) = 0 :=
  @kaehler_D_comp_zero_aux k S T _ _ _ algS algST algT
    (@IsScalarTower.of_algebraMap_eq' k S T _ _ _ algS algST algT
      (RingHom.ext fun c => (hst c).symm))
    ⟨fun _ _ _ => by
      rw [@Algebra.smul_def k T _ _ algT, @Algebra.smul_def k T _ _ algT,
        @Algebra.smul_def S T _ _ algST, @Algebra.smul_def S T _ _ algST]
      exact mul_left_comm _ _ _⟩
    x hx

/-- Every point `x₀ : C.toScheme` has `Ω[𝒪_{C, x₀} ⁄ k] ≃ₗ[𝒪_{C, x₀}] 𝒪_{C, x₀}`. -/
theorem smoothCurve_stalk_kaehlerEquivSelf {k : Type u} [Field k] (C : SmoothCurve k)
    (x₀ : C.toScheme) :
    Nonempty (@KaehlerDifferential k (C.toScheme.presheaf.stalk x₀) _ _
      (smoothCurveStalkAlgebra C x₀) ≃ₗ[C.toScheme.presheaf.stalk x₀]
      C.toScheme.presheaf.stalk x₀) := by
  obtain ⟨V0, hV0, hxV0, hstd⟩ := smoothCurve_exists_isStandardSmooth_top C x₀
  let algV0 : Algebra k Γ(C.toScheme, V0) := smoothCurveSectionAlgebra C V0
  let algV0S : Algebra Γ(C.toScheme, V0) (C.toScheme.presheaf.stalk x₀) :=
    stalkAlgebraOfMem hxV0
  let algkS : Algebra k (C.toScheme.presheaf.stalk x₀) := smoothCurveStalkAlgebra C x₀
  have hst := smoothCurveStalkAlgebra_isScalarTower C hxV0
  have hloc : @IsLocalization.AtPrime Γ(C.toScheme, V0) _ (C.toScheme.presheaf.stalk x₀) _ algV0S
      (hV0.primeIdealOf ⟨x₀, hxV0⟩).asIdeal (hV0.primeIdealOf ⟨x₀, hxV0⟩).isPrime :=
    hV0.isLocalization_stalk ⟨x₀, hxV0⟩
  have hfe : @Algebra.FormallyEtale Γ(C.toScheme, V0) (C.toScheme.presheaf.stalk x₀) _ _ algV0S :=
    @Algebra.FormallyEtale.of_isLocalization Γ(C.toScheme, V0) (C.toScheme.presheaf.stalk x₀)
      _ _ (hV0.primeIdealOf ⟨x₀, hxV0⟩).asIdeal.primeCompl algV0S hloc
  have hnt : Nontrivial Γ(C.toScheme, V0) :=
    @Scheme.component_nontrivial C.toScheme V0 ⟨⟨x₀, hxV0⟩⟩
  exact ⟨@stalkKaehlerEquivSelf k Γ(C.toScheme, V0) (C.toScheme.presheaf.stalk x₀) _ _ _
    algV0 algkS algV0S hst hnt hfe hstd⟩

/-- Scalar tower on affine open sections `Γ(D, V) → Γ(C, π ⁻¹ᵁ V)` over `k`. -/
theorem curveCover_section_isScalarTower {k : Type u} [Field k] {C D : SmoothCurve k}
    (π : CurveCover k C D) (V : D.toScheme.Opens) :
    @IsScalarTower k Γ(D.toScheme, V) Γ(C.toScheme, π.toHom ⁻¹ᵁ V)
      (smoothCurveSectionAlgebra D V).toSMul
      (sectionAppAlgebra π.toHom (le_rfl : π.toHom ⁻¹ᵁ V ≤ π.toHom ⁻¹ᵁ V)).toSMul
      (smoothCurveSectionAlgebra C (π.toHom ⁻¹ᵁ V)).toSMul := by
  let aP := smoothCurveSectionAlgebra D V
  let aS := smoothCurveSectionAlgebra C (π.toHom ⁻¹ᵁ V)
  let aPS := sectionAppAlgebra π.toHom (le_rfl : π.toHom ⁻¹ᵁ V ≤ π.toHom ⁻¹ᵁ V)
  refine @IsScalarTower.of_algebraMap_eq' k Γ(D.toScheme, V) Γ(C.toScheme, π.toHom ⁻¹ᵁ V) _ _ _ aP aPS aS ?_
  ext c
  change C.str.appLE ⊤ (π.toHom ⁻¹ᵁ V) le_top ((Scheme.ΓSpecIso (.of k)).inv c) =
    π.toHom.appLE V (π.toHom ⁻¹ᵁ V) le_rfl (D.str.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of k)).inv c))
  have hcomp : D.str.appLE ⊤ V le_top ≫ π.toHom.appLE V (π.toHom ⁻¹ᵁ V) le_rfl =
      C.str.appLE ⊤ (π.toHom ⁻¹ᵁ V) le_top := by
    have hover : ∀ {f g : C.toScheme ⟶ Spec (.of k)}, f = g → ∀ e₁ e₂,
        f.appLE ⊤ (π.toHom ⁻¹ᵁ V) e₁ = g.appLE ⊤ (π.toHom ⁻¹ᵁ V) e₂ := by
      intro f g h; subst h; intro e₁ e₂; rfl
    exact (Scheme.Hom.appLE_comp_appLE π.toHom D.str ⊤ V (π.toHom ⁻¹ᵁ V) le_top le_rfl).trans
      (hover π.over _ _)
  rw [← CommRingCat.comp_apply]
  exact RingHom.congr_fun
    (congrArg (fun φ : CommRingCat.of k ⟶ Γ(C.toScheme, π.toHom ⁻¹ᵁ V) => φ.hom)
      (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) hcomp.symm)) c

/-- Over a field `k` of characteristic `0`, `mapBaseChange` on the stalks of `π : C ⟶ D` is
injective at every point `x₀ : C.toScheme`. -/
theorem curveCover_stalk_mapBaseChange_injective_field {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} (π : CurveCover k C D) (x₀ : C.toScheme) :
    Function.Injective (@kaehlerMapBaseChange k
      (D.toScheme.presheaf.stalk (π.toHom x₀)) (C.toScheme.presheaf.stalk x₀) _ _ _
      (smoothCurveStalkAlgebra D (π.toHom x₀))
      (smoothCurveStalkAlgebra C x₀)
      (schemeStalkAlgebra π.toHom x₀)
      (smoothCurve_stalk_isScalarTower π x₀)) := by
  let Sx := C.toScheme.presheaf.stalk x₀
  let Py := D.toScheme.presheaf.stalk (π.toHom x₀)
  let algPy : Algebra k Py := smoothCurveStalkAlgebra D (π.toHom x₀)
  let algSx : Algebra k Sx := smoothCurveStalkAlgebra C x₀
  let algPS : Algebra Py Sx := schemeStalkAlgebra π.toHom x₀
  have hst := smoothCurve_stalk_isScalarTower π x₀
  have hdomS : IsDomain Sx := smoothCurve_stalk_isDomain C x₀
  have hdomP : IsDomain Py := smoothCurve_stalk_isDomain D (π.toHom x₀)
  obtain ⟨eD⟩ := smoothCurve_stalk_kaehlerEquivSelf D (π.toHom x₀)
  obtain ⟨eC⟩ := smoothCurve_stalk_kaehlerEquivSelf C x₀
  let mb : (Sx ⊗[Py] (@KaehlerDifferential k Py _ _ algPy)) →ₗ[Sx]
      (@KaehlerDifferential k Sx _ _ algSx) :=
    @kaehlerMapBaseChange k Py Sx _ _ _ algPy algSx algPS hst
  let G : Sx ≃ₗ[Sx] (Sx ⊗[Py] (@KaehlerDifferential k Py _ _ algPy)) :=
    (@algebraTensorRid Py Sx _ _ algPS).symm.trans
      (@algebraTensorCongrRight Py Sx Py (@KaehlerDifferential k Py _ _ algPy) _ _ algPS
        _ _ _ _ eD.symm)
  let ψ : Sx →ₗ[Sx] Sx := eC.toLinearMap ∘ₗ mb ∘ₗ G.toLinearMap
  let h0 : Sx := ψ 1
  have hψ_eq : ∀ s : Sx, ψ s = s * h0 := fun s => by
    have hsm : s = s • (1 : Sx) := (smul_eq_mul s 1).trans (mul_one s) |>.symm
    conv_lhs => rw [hsm, ψ.map_smul, smul_eq_mul]
  by_cases hh0 : h0 = 0
  · exfalso
    have hmb0 : ∀ ω, mb ω = 0 := fun ω => by
      have hz := hψ_eq (G.symm ω)
      rw [hh0, mul_zero] at hz
      have := congrArg eC.symm hz
      simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, G.apply_symm_apply,
        LinearEquiv.symm_apply_apply, map_zero] at this
      exact this
    have hD_vanish : ∀ r : Py,
        @KaehlerDifferential.D k Sx _ _ algSx (@algebraMap Py Sx _ _ algPS r) = 0 := fun r => by
      have := hmb0 (1 ⊗ₜ (@KaehlerDifferential.D k Py _ _ algPy r))
      rwa [@kaehlerMapBaseChange_tmul k Py Sx _ _ _ algPy algSx algPS hst,
        one_smul, KaehlerDifferential.map_D] at this
    -- Map into `K_S = FractionRing Sx`, contradicting `Ω[K_S/k] ≃ K_S ≠ 0` and `Ω[Frac(W)/Frac(V)] = 0`.
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      D.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π.toHom x₀)) isOpen_univ
    let W := π.toHom ⁻¹ᵁ V
    have hW : IsAffineOpen W := @IsAffineOpen.preimage _ _ V hV π.toHom π.finite.toIsAffineHom
    have hxW : x₀ ∈ W := hyV
    have hneV' : Nonempty V := ⟨⟨π.toHom x₀, hyV⟩⟩
    have hneW' : Nonempty W := ⟨⟨x₀, hxW⟩⟩
    have hdomPV : IsDomain Γ(D.toScheme, V) :=
      @IsIntegral.component_integral D.toScheme (smoothCurve_isIntegral D) V hneV'
    have hdomSW : IsDomain Γ(C.toScheme, W) :=
      @IsIntegral.component_integral C.toScheme (smoothCurve_isIntegral C) W hneW'
    let aP := smoothCurveSectionAlgebra D V
    let aS := smoothCurveSectionAlgebra C W
    let aPS := sectionAppAlgebra π.toHom (le_rfl : W ≤ π.toHom ⁻¹ᵁ V)
    have hstPS : @IsScalarTower k Γ(D.toScheme, V) Γ(C.toScheme, W)
        aP.toSMul aPS.toSMul aS.toSMul :=
      curveCover_section_isScalarTower π V
    have hfinPS : @Module.Finite Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS.toModule := by
      rw [← @RingHom.finite_algebraMap _ _ _ _ aPS]
      change (π.toHom.appLE V W le_rfl).hom.Finite
      rw [Scheme.Hom.appLE, show (homOfLE (le_rfl : W ≤ π.toHom ⁻¹ᵁ V)).op = 𝟙 _ from rfl,
        CategoryTheory.Functor.map_id, Category.comp_id]
      exact (@Scheme.Hom.finite_app _ _ π.toHom π.finite V hV)
    have hflatPS : @Module.Flat Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS.toModule := by
      rw [← @RingHom.flat_algebraMap_iff _ _ _ _ aPS]
      exact (@Scheme.Hom.flat_appLE _ _ π.toHom π.flat V hV W hW le_rfl)
    have hinjPS : Function.Injective (@algebraMap Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS) :=
      @algebraMap_injective_of_flat_of_isDomain _ _ _ _ aPS hdomPV (@IsDomain.toNontrivial _ _ hdomSW) hflatPS
    have hsubFrac := @subsingleton_kaehler_fractionRing_of_finite_domains k Γ(D.toScheme, V)
      Γ(C.toScheme, W) _ _ _ _ aP aS aPS hstPS hdomPV hdomSW hfinPS hinjPS
    -- `FractionRing Sx` is an `Sx`-algebra and a `Γ(C, W)`-algebra, and `FractionRing Γ(C, W) ≃+* FractionRing Sx`.
    let aSW_Sx : Algebra Γ(C.toScheme, W) Sx := stalkAlgebraOfMem hxW
    have hlocW : @IsLocalization.AtPrime Γ(C.toScheme, W) _ Sx _ aSW_Sx
        (hW.primeIdealOf ⟨x₀, hxW⟩).asIdeal (hW.primeIdealOf ⟨x₀, hxW⟩).isPrime :=
      hW.isLocalization_stalk ⟨x₀, hxW⟩
    have hinj_WS : Function.Injective (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx) :=
      @IsLocalization.injective Γ(C.toScheme, W) _ (hW.primeIdealOf ⟨x₀, hxW⟩).asIdeal.primeCompl
        Sx _ aSW_Sx hlocW (fun s hs => mem_nonZeroDivisors_iff.mpr
          ⟨fun y hy => (mul_eq_zero_of_isDomain hdomSW hy).resolve_left
            (fun h0 => hs (h0 ▸ (hW.primeIdealOf ⟨x₀, hxW⟩).asIdeal.zero_mem)),
           fun y hy => (mul_eq_zero_of_isDomain hdomSW hy).resolve_right
            (fun h0 => hs (h0 ▸ (hW.primeIdealOf ⟨x₀, hxW⟩).asIdeal.zero_mem))⟩)
    let KSx := FractionRing Sx
    let aSx_KSx : Algebra Sx KSx := inferInstance
    let alg_k_KSx : Algebra k KSx :=
      RingHom.toAlgebra ((algebraMap Sx KSx).comp (@algebraMap k Sx _ _ algSx))
    let aSW_KSx : Algebra Γ(C.toScheme, W) KSx := RingHom.toAlgebra
      ((algebraMap Sx KSx).comp (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx))
    let aPV_Py : Algebra Γ(D.toScheme, V) Py := stalkAlgebraOfMem hyV
    have hlocV : @IsLocalization.AtPrime Γ(D.toScheme, V) _ Py _ aPV_Py
        (hV.primeIdealOf ⟨π.toHom x₀, hyV⟩).asIdeal (hV.primeIdealOf ⟨π.toHom x₀, hyV⟩).isPrime :=
      hV.isLocalization_stalk ⟨π.toHom x₀, hyV⟩
    -- Every `b : Γ(D, V)` has `D k KSx (algebraMap Γ(D, V) KSx b) = 0`.
    have hDK_PV : ∀ b : Γ(D.toScheme, V),
        @KaehlerDifferential.D k KSx _ _ alg_k_KSx
          (algebraMap Sx KSx (algebraMap Py Sx ((D.toScheme.presheaf.germ V (π.toHom x₀) hyV).hom b))) = 0 := by
      intro b
      exact kaehler_D_comp_zero algSx aSx_KSx alg_k_KSx (fun _ => rfl) (hD_vanish _)
    -- Let `FV = FractionRing Γ(D, V)` act on `KSx = FractionRing Sx`.
    let fldKSx : Field KSx := @FractionRing.field Sx _ hdomS
    let g_PV : Γ(D.toScheme, V) →+* KSx :=
      (algebraMap Sx KSx).comp ((@algebraMap Py Sx _ _ algPS).comp
        (D.toScheme.presheaf.germ V (π.toHom x₀) hyV).hom)
    have hmor_PV : D.toScheme.presheaf.germ V (π.toHom x₀) hyV ≫ π.toHom.stalkMap x₀ =
        π.toHom.appLE V W le_rfl ≫ C.toScheme.presheaf.germ W x₀ hxW := by
      refine (PresheafedSpace.stalkMap_germ π.toHom.toPshHom V x₀ hxW).trans ?_
      dsimp only [Scheme.Hom.appLE]
      rw [Category.assoc, C.toScheme.presheaf.germ_res]
    have hg_PV_eq : ∀ b : Γ(D.toScheme, V),
        g_PV b = algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx
          (@algebraMap Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS b)) := fun b =>
      congrArg (fun φ : Γ(D.toScheme, V) ⟶ Sx => algebraMap Sx KSx (φ.hom b)) hmor_PV
    have hinj_Sx_KSx : Function.Injective (algebraMap Sx KSx) :=
      IsFractionRing.injective Sx KSx
    have hg_PV_inj : Function.Injective g_PV := by
      intro b₁ b₂ hb
      rw [hg_PV_eq b₁, hg_PV_eq b₂] at hb
      exact hinjPS (hinj_WS (hinj_Sx_KSx hb))
    let FV := FractionRing Γ(D.toScheme, V)
    let fldFV : Field FV := @FractionRing.field Γ(D.toScheme, V) _ hdomPV
    have hntPV : Nontrivial Γ(D.toScheme, V) := @IsDomain.toNontrivial _ _ hdomPV
    have hntFV : Nontrivial FV := @IsDomain.toNontrivial _ _ (@Field.isDomain FV fldFV)
    let φ_FV : FV →+* KSx :=
      @localizationLift Γ(D.toScheme, V) _ (nonZeroDivisors Γ(D.toScheme, V)) FV _ _ _ KSx
        fldKSx.toCommRing g_PV (fun ⟨s, hs⟩ => by
          have hs_ne0 : s ≠ 0 := @isDomain_ne_zero_of_mem_nonZeroDivisors Γ(D.toScheme, V) _ hdomPV s hs
          have hgs_ne0 : g_PV s ≠ 0 := fun h0 => hs_ne0 (hg_PV_inj (h0.trans (map_zero g_PV).symm))
          exact @field_isUnit_of_ne_zero KSx fldKSx (g_PV s) hgs_ne0)
    let alg_FV_KSx : Algebra FV KSx := RingHom.toAlgebra φ_FV
    let d := @KaehlerDifferential.D k KSx _ _ alg_k_KSx
    have hcharFV : @CharZero FV fldFV.toAddMonoidWithOne := by
      let fkFV : k →+* FV := (@algebraMap Γ(D.toScheme, V) FV _ _ inferInstance).comp
        (@algebraMap k Γ(D.toScheme, V) _ _ aP)
      exact @field_charZero_of_ringHom k FV _ _ fldFV.toRing hntFV fkFV
    have hDK_FV : ∀ u : FV, d (φ_FV u) = 0 := by
      intro u
      obtain ⟨⟨b, ⟨s, hs⟩⟩, hus⟩ := IsLocalization.surj (nonZeroDivisors Γ(D.toScheme, V)) u
      have hs_ne0 : s ≠ 0 := @isDomain_ne_zero_of_mem_nonZeroDivisors Γ(D.toScheme, V) _ hdomPV s hs
      have hgs_ne0 : g_PV s ≠ 0 := fun h0 => hs_ne0 (hg_PV_inj (h0.trans (map_zero g_PV).symm))
      have hmul : φ_FV u * g_PV s = g_PV b := by
        have := congrArg φ_FV hus
        simpa [φ_FV, localizationLiftEq] using this
      have hleib : φ_FV u • d (g_PV s) + g_PV s • d (φ_FV u) = 0 := by
        have hb0 : d (g_PV b) = 0 := hDK_PV b
        rw [← hmul, d.leibniz] at hb0
        exact hb0
      have hs0 : d (g_PV s) = 0 := hDK_PV s
      rw [hs0, smul_zero, zero_add] at hleib
      exact @field_inv_smul_eq_zero KSx _ fldKSx _ _ _ _ hgs_ne0 hleib
    have hd_aeval : ∀ (p : Polynomial FV) (z : KSx),
        d (@Polynomial.aeval FV KSx fldFV.toCommSemiring fldKSx.toSemiring alg_FV_KSx z p) =
          (@Polynomial.aeval FV KSx fldFV.toCommSemiring fldKSx.toSemiring alg_FV_KSx z
            p.derivative) • d z := by
      intro p z
      refine Polynomial.induction_on p ?_ ?_ ?_
      · intro a
        rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_smul]
        exact hDK_FV a
      · intro p₁ p₂ hp₁ hp₂
        rw [map_add, map_add, Polynomial.derivative_add, map_add, add_smul, hp₁, hp₂]
      · intro p n hp
        have hrhs : (@Polynomial.aeval FV KSx fldFV.toCommSemiring fldKSx.toSemiring alg_FV_KSx z
              (Polynomial.C n * Polynomial.X ^ (p + 1)).derivative) • d z =
            ((@Polynomial.aeval FV KSx fldFV.toCommSemiring fldKSx.toSemiring alg_FV_KSx z
              (Polynomial.C n * Polynomial.X ^ p).derivative) * z) • d z +
            (@Polynomial.aeval FV KSx fldFV.toCommSemiring fldKSx.toSemiring alg_FV_KSx z
              (Polynomial.C n * Polynomial.X ^ p)) • d z := by
          rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_X,
            mul_one, map_add, map_mul, Polynomial.aeval_X, add_smul]
        rw [hrhs, pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, d.leibniz, hp,
          smul_smul, mul_comm z, add_comm]
    -- Every `w : Γ(C, W)` is algebraic over `FV`, hence every `z : KSx` is integral over `FV`.
    have hg_alg_CW : ∀ w : Γ(C.toScheme, W),
        @IsAlgebraic FV KSx fldFV.toCommRing fldKSx.toRing alg_FV_KSx
          (algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx w)) := by
      intro w
      obtain ⟨p, hp_monic, hp_eval⟩ := @IsIntegral.of_finite Γ(D.toScheme, V) Γ(C.toScheme, W)
        _ _ aPS hfinPS w
      let q : Polynomial FV := p.map (algebraMap Γ(D.toScheme, V) FV)
      have hq_monic : q.Monic := hp_monic.map _
      have hq_ne : q ≠ 0 := @Polynomial.Monic.ne_zero FV _ hntFV q hq_monic
      refine ⟨q, hq_ne, ?_⟩
      change Polynomial.eval₂ φ_FV (algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx w))
        (p.map (algebraMap Γ(D.toScheme, V) FV)) = 0
      have hcomp : φ_FV.comp (algebraMap Γ(D.toScheme, V) FV) =
          ((algebraMap Sx KSx).comp (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx)).comp
            (@algebraMap Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS) := by
        ext b
        exact (@localizationLiftEq Γ(D.toScheme, V) _ (nonZeroDivisors Γ(D.toScheme, V)) FV
          _ _ _ KSx fldKSx.toCommRing g_PV _ b).trans (hg_PV_eq b)
      have h2 : ((algebraMap Sx KSx).comp (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx))
          (Polynomial.eval₂ (@algebraMap Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS) w p) = 0 := by
        rw [hp_eval, map_zero]
      rw [Polynomial.eval₂_map, hcomp]
      exact (Polynomial.hom_eval₂ p (@algebraMap Γ(D.toScheme, V) Γ(C.toScheme, W) _ _ aPS)
        ((algebraMap Sx KSx).comp (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx)) w).symm.trans h2
    have hz_int : ∀ z : KSx, @IsIntegral FV KSx fldFV.toCommRing fldKSx.toRing alg_FV_KSx z := by
      intro z
      obtain ⟨⟨s₁, ⟨s₂, hs₂⟩⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors Sx) z
      have hs₂_ne0 : s₂ ≠ 0 := @isDomain_ne_zero_of_mem_nonZeroDivisors Sx _ hdomS s₂ hs₂
      let pW := (hW.primeIdealOf ⟨x₀, hxW⟩).asIdeal
      obtain ⟨⟨w₁, ⟨u₁, hu₁⟩⟩, hsu₁⟩ := @IsLocalization.surj Γ(C.toScheme, W) _ pW.primeCompl
        Sx _ aSW_Sx hlocW s₁
      obtain ⟨⟨w₂, ⟨u₂, hu₂⟩⟩, hsu₂⟩ := @IsLocalization.surj Γ(C.toScheme, W) _ pW.primeCompl
        Sx _ aSW_Sx hlocW s₂
      let z₁ : KSx := algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx (w₁ * u₂))
      let z₂ : KSx := algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx (w₂ * u₁))
      have hz_mul : z * z₂ = z₁ := by
        have h1 : @algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx (w₂ * u₁) =
            s₂ * (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₂) *
              (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₁) := by
          rw [map_mul, ← hsu₂]
        have h2 : @algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx (w₁ * u₂) =
            s₁ * (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₁) *
              (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₂) := by
          rw [map_mul, ← hsu₁]
        change z * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx (w₂ * u₁)) =
          algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx (w₁ * u₂))
        rw [h1, h2, map_mul, map_mul, map_mul, map_mul]
        calc
          z * (algebraMap Sx KSx s₂ * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₂) *
                algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₁)) =
              (z * algebraMap Sx KSx s₂) * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₂) *
                algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₁) := by ring
          _ = algebraMap Sx KSx s₁ * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₂) *
                algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₁) := by
              rw [hzs]
          _ = algebraMap Sx KSx s₁ * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₁) *
                algebraMap Sx KSx (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₂) := by ring
      have hz₂_ne0 : z₂ ≠ 0 := by
        have hwu_ne0 : @algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx (w₂ * u₁) ≠ 0 := by
          rw [map_mul, ← hsu₂]
          have hunit₁ : IsUnit (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₁) :=
            @IsLocalization.map_units Γ(C.toScheme, W) _ pW.primeCompl Sx _ aSW_Sx hlocW ⟨u₁, hu₁⟩
          have hunit₂ : IsUnit (@algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₂) :=
            @IsLocalization.map_units Γ(C.toScheme, W) _ pW.primeCompl Sx _ aSW_Sx hlocW ⟨u₂, hu₂⟩
          have hu₁_ne : @algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₁ ≠ 0 :=
            @IsUnit.ne_zero Sx _ (@IsDomain.toNontrivial Sx _ hdomS) _ hunit₁
          have hu₂_ne : @algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₂ ≠ 0 :=
            @IsUnit.ne_zero Sx _ (@IsDomain.toNontrivial Sx _ hdomS) _ hunit₂
          have hprod : s₂ * @algebraMap Γ(C.toScheme, W) Sx _ _ aSW_Sx u₂ ≠ 0 :=
            @isDomain_mul_ne_zero Sx _ hdomS _ _ hs₂_ne0 hu₂_ne
          exact @isDomain_mul_ne_zero Sx _ hdomS _ _ hprod hu₁_ne
        intro h0
        exact hwu_ne0 (hinj_Sx_KSx (h0.trans (map_zero (algebraMap Sx KSx)).symm))
      have hz₁_int : @IsIntegral FV KSx fldFV.toCommRing fldKSx.toRing alg_FV_KSx z₁ :=
        @field_isIntegral_of_isAlgebraic FV KSx fldFV fldKSx.toRing alg_FV_KSx _ (hg_alg_CW (w₁ * u₂))
      have hz₂_alg : @IsAlgebraic FV KSx fldFV.toCommRing fldKSx.toRing alg_FV_KSx z₂ :=
        hg_alg_CW (w₂ * u₁)
      have hz₂_inv_alg : @IsAlgebraic FV KSx fldFV.toCommRing fldKSx.toRing alg_FV_KSx
          (@Inv.inv KSx fldKSx.toInv z₂) :=
        @field_isAlgebraic_inv FV KSx fldFV.toCommRing fldKSx alg_FV_KSx z₂ hz₂_alg
      have hz₂_inv_int : @IsIntegral FV KSx fldFV.toCommRing fldKSx.toRing alg_FV_KSx
          (@Inv.inv KSx fldKSx.toInv z₂) :=
        @field_isIntegral_of_isAlgebraic FV KSx fldFV fldKSx.toRing alg_FV_KSx _ hz₂_inv_alg
      have hz_eq : z = z₁ * @Inv.inv KSx fldKSx.toInv z₂ := by
        rw [← hz_mul, mul_assoc, @field_mul_inv_cancel₀ KSx fldKSx z₂ hz₂_ne0, mul_one]
      rw [hz_eq]
      exact @IsIntegral.mul FV KSx fldFV.toCommRing fldKSx.toCommRing alg_FV_KSx z₁ _
        hz₁_int hz₂_inv_int
    have hD_KS_zero : ∀ z : KSx, d z = 0 := by
      intro z
      have hz := hz_int z
      let p := @minpoly FV KSx fldFV.toCommRing fldKSx.toRing alg_FV_KSx z
      have hp_monic : p.Monic := @minpoly.monic FV KSx fldFV.toCommRing fldKSx.toRing alg_FV_KSx z hz
      have hp_aeval : @Polynomial.aeval FV KSx fldFV.toCommSemiring fldKSx.toSemiring alg_FV_KSx z p = 0 :=
        @minpoly.aeval FV KSx fldFV.toCommRing fldKSx.toRing alg_FV_KSx z
      have hp_deg_ne0 : p.natDegree ≠ 0 := by
        intro h0
        have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hlc : p.coeff 0 = 1 := by
          have := hp_monic.leadingCoeff
          rwa [Polynomial.leadingCoeff, h0] at this
        rw [hpC, hlc, map_one] at hp_aeval
        exact @field_one_ne_zero KSx fldKSx ((map_one _).symm.trans hp_aeval)
      have hp_deriv_ne0 : p.derivative ≠ 0 := by
        intro h0
        have hcoef : p.derivative.coeff (p.natDegree - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_derivative,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hp_deg_ne0)] at hcoef
        have hnat : ((p.natDegree : ℕ) : FV) ≠ 0 :=
          @field_natCast_ne_zero FV fldFV hcharFV _ hp_deg_ne0
        have hlc : p.coeff p.natDegree = 1 := hp_monic.leadingCoeff
        rw [hlc, one_mul, ← Nat.cast_add_one,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hp_deg_ne0)] at hcoef
        exact hnat hcoef
      have hder_aeval_ne0 :
          @Polynomial.aeval FV KSx fldFV.toCommSemiring fldKSx.toSemiring alg_FV_KSx z p.derivative ≠ 0 :=
        @field_minpoly_deriv_ne_zero FV KSx fldFV fldKSx.toRing alg_FV_KSx z hz hp_deriv_ne0 p rfl
      have h0 : (@Polynomial.aeval FV KSx fldFV.toCommSemiring fldKSx.toSemiring alg_FV_KSx z
          p.derivative) • d z = 0 := by
        rw [← hd_aeval p z, hp_aeval, map_zero]
      exact @field_inv_smul_eq_zero KSx _ fldKSx _ _ _ _ hder_aeval_ne0 h0
    -- Contradict `Ω[KSx/k] ≃ₗ[KSx] KSx` obtained from `stalkKaehlerEquivSelf`.
    obtain ⟨V0, hV0, hxV0, hstd⟩ := smoothCurve_exists_isStandardSmooth_top C x₀
    let algV0 : Algebra k Γ(C.toScheme, V0) := smoothCurveSectionAlgebra C V0
    let algV0S : Algebra Γ(C.toScheme, V0) Sx := stalkAlgebraOfMem hxV0
    let algV0_KSx : Algebra Γ(C.toScheme, V0) KSx :=
      RingHom.toAlgebra ((algebraMap Sx KSx).comp (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S))
    have hst0 : @IsScalarTower k Γ(C.toScheme, V0) KSx algV0.toSMul algV0_KSx.toSMul alg_k_KSx.toSMul := by
      refine @IsScalarTower.of_algebraMap_eq' k Γ(C.toScheme, V0) KSx _ _ _ algV0 algV0_KSx alg_k_KSx ?_
      ext c
      change (algebraMap Sx KSx) (@algebraMap k Sx _ _ algSx c) =
        (algebraMap Sx KSx) (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S
          (@algebraMap k Γ(C.toScheme, V0) _ _ algV0 c))
      rw [RingHom.congr_fun (@IsScalarTower.algebraMap_eq k Γ(C.toScheme, V0) Sx _ _ _ algV0 algV0S algSx
        (smoothCurveStalkAlgebra_isScalarTower C hxV0)) c, RingHom.comp_apply]
    have hdomV0 : IsDomain Γ(C.toScheme, V0) :=
      @IsIntegral.component_integral C.toScheme (smoothCurve_isIntegral C) V0 ⟨⟨x₀, hxV0⟩⟩
    have hnt0 : Nontrivial Γ(C.toScheme, V0) := @IsDomain.toNontrivial _ _ hdomV0
    have hlocV0_S : @IsLocalization.AtPrime Γ(C.toScheme, V0) _ Sx _ algV0S
        (hV0.primeIdealOf ⟨x₀, hxV0⟩).asIdeal (hV0.primeIdealOf ⟨x₀, hxV0⟩).isPrime :=
      hV0.isLocalization_stalk ⟨x₀, hxV0⟩
    have hinj_V0S : Function.Injective (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S) :=
      @localization_injective_of_isDomain Γ(C.toScheme, V0) Sx _ hdomV0
        (hV0.primeIdealOf ⟨x₀, hxV0⟩).asIdeal.primeCompl _ algV0S hlocV0_S
        (fun h0s => h0s (Ideal.zero_mem _))
    have hinj_V0_KSx : Function.Injective (@algebraMap Γ(C.toScheme, V0) KSx _ _ algV0_KSx) :=
      hinj_Sx_KSx.comp hinj_V0S
    have hloc_V0_KSx : @IsLocalization Γ(C.toScheme, V0) _ (nonZeroDivisors Γ(C.toScheme, V0))
        KSx _ algV0_KSx :=
      (@isLocalization_iff_isLocalizationMap Γ(C.toScheme, V0) _
        (nonZeroDivisors Γ(C.toScheme, V0)) KSx _ algV0_KSx).mpr
        { map_units := fun ⟨s, hs⟩ => by
            have hs_ne0 : s ≠ 0 :=
              @isDomain_ne_zero_of_mem_nonZeroDivisors Γ(C.toScheme, V0) _ hdomV0 s hs
            have hne0 : @algebraMap Γ(C.toScheme, V0) KSx _ _ algV0_KSx s ≠ 0 :=
              fun h0 => hs_ne0 (hinj_V0_KSx (h0.trans (map_zero _).symm))
            exact @field_isUnit_of_ne_zero KSx fldKSx _ hne0
          surj := fun z => by
            obtain ⟨⟨s₁, ⟨s₂, hs₂⟩⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors Sx) z
            have hs₂_ne0 : s₂ ≠ 0 := @isDomain_ne_zero_of_mem_nonZeroDivisors Sx _ hdomS s₂ hs₂
            let pV0 := (hV0.primeIdealOf ⟨x₀, hxV0⟩).asIdeal
            obtain ⟨⟨r₁, ⟨u₁, hu₁⟩⟩, hsu₁⟩ := @IsLocalization.surj Γ(C.toScheme, V0) _ pV0.primeCompl
              Sx _ algV0S hlocV0_S s₁
            obtain ⟨⟨r₂, ⟨u₂, hu₂⟩⟩, hsu₂⟩ := @IsLocalization.surj Γ(C.toScheme, V0) _ pV0.primeCompl
              Sx _ algV0S hlocV0_S s₂
            have hru_ne0 : r₂ * u₁ ≠ 0 := by
              intro h0
              have : @algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S (r₂ * u₁) = 0 := by rw [h0, map_zero]
              rw [map_mul, ← hsu₂] at this
              have hunit₁ : IsUnit (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₁) :=
                @IsLocalization.map_units Γ(C.toScheme, V0) _ pV0.primeCompl Sx _ algV0S
                  hlocV0_S ⟨u₁, hu₁⟩
              have hunit₂ : IsUnit (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₂) :=
                @IsLocalization.map_units Γ(C.toScheme, V0) _ pV0.primeCompl Sx _ algV0S
                  hlocV0_S ⟨u₂, hu₂⟩
              have hu₁_ne : @algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₁ ≠ 0 :=
                @IsUnit.ne_zero Sx _ (@IsDomain.toNontrivial Sx _ hdomS) _ hunit₁
              have hu₂_ne : @algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₂ ≠ 0 :=
                @IsUnit.ne_zero Sx _ (@IsDomain.toNontrivial Sx _ hdomS) _ hunit₂
              have hprod : s₂ * @algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₂ ≠ 0 :=
                @isDomain_mul_ne_zero Sx _ hdomS _ _ hs₂_ne0 hu₂_ne
              exact @isDomain_mul_ne_zero Sx _ hdomS _ _ hprod hu₁_ne this
            have hmem : r₂ * u₁ ∈ nonZeroDivisors Γ(C.toScheme, V0) := by
              rw [mem_nonZeroDivisors_iff]
              refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
                · rcases mul_eq_zero_of_isDomain hdomV0 hx with h | h <;>
                    first | exact h | exact absurd h hru_ne0
            refine ⟨(r₁ * u₂, ⟨r₂ * u₁, hmem⟩), ?_⟩
            change z * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S (r₂ * u₁)) =
              algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S (r₁ * u₂))
            rw [map_mul, map_mul, map_mul, map_mul, ← hsu₂, ← hsu₁, map_mul, map_mul]
            dsimp only
            calc
              z * (algebraMap Sx KSx s₂ * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₂) *
                    algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₁)) =
                  (z * algebraMap Sx KSx s₂) * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₂) *
                    algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₁) := by ring
              _ = algebraMap Sx KSx s₁ * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₂) *
                    algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₁) := by
                  rw [hzs]
              _ = algebraMap Sx KSx s₁ * algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₁) *
                    algebraMap Sx KSx (@algebraMap Γ(C.toScheme, V0) Sx _ _ algV0S u₂) := by ring
          exists_of_eq := fun h => ⟨1, by simpa using hinj_V0_KSx h⟩ }
    have hfe_KSx : @Algebra.FormallyEtale Γ(C.toScheme, V0) KSx _ _ algV0_KSx :=
      @Algebra.FormallyEtale.of_isLocalization Γ(C.toScheme, V0) KSx _ _
        (nonZeroDivisors Γ(C.toScheme, V0)) algV0_KSx hloc_V0_KSx
    let eKS : @KaehlerDifferential k KSx _ _ alg_k_KSx ≃ₗ[KSx] KSx :=
      @stalkKaehlerEquivSelf k Γ(C.toScheme, V0) KSx _ _ _ algV0 alg_k_KSx algV0_KSx hst0
        hnt0 hfe_KSx hstd
    have hid : (LinearMap.id : (@KaehlerDifferential k KSx _ _ alg_k_KSx) →ₗ[KSx]
        (@KaehlerDifferential k KSx _ _ alg_k_KSx)) = 0 :=
      @Derivation.liftKaehlerDifferential_unique k KSx _ _ alg_k_KSx
        (@KaehlerDifferential k KSx _ _ alg_k_KSx) _ _ _ _ LinearMap.id 0
        (by ext z; change (@KaehlerDifferential.D k KSx _ _ alg_k_KSx) z = 0; exact hD_KS_zero z)
    have h0 : eKS.symm 1 = 0 := LinearMap.congr_fun hid (eKS.symm 1)
    have he1 : (1 : KSx) = 0 := by rw [← eKS.apply_symm_apply 1, h0, map_zero]
    exact @field_one_ne_zero KSx fldKSx he1
  · intro x₁ x₂ hx
    have hψ_comp : ∀ s : Sx, ψ s = eC (mb (G s)) := fun _ => rfl
    have hinj_ψ : Function.Injective ψ := fun s₁ s₂ hs => by
      rw [hψ_eq s₁, hψ_eq s₂] at hs
      exact mul_right_cancel_of_isDomain hdomS hh0 hs
    have hy : G (G.symm x₁) = G (G.symm x₂) := by
      congr 1
      apply hinj_ψ
      rw [hψ_comp, hψ_comp, G.apply_symm_apply, G.apply_symm_apply, hx]
    rw [G.apply_symm_apply, G.apply_symm_apply] at hy
    exact hy

/-- Module structure on `Ω[S₀⁄k]` over `R` via `q : R →+* S₀`. -/
@[instance_reducible]
def augKaehlerModuleR {k R S₀ : Type u} [Field k] [CommRing R] [CommRing S₀] [Algebra k S₀]
    (q : R →+* S₀) : Module R Ω[S₀⁄k] :=
  Module.compHom Ω[S₀⁄k] q

/-- Module structure on `Ω[S₀⁄k]` over `A` via `aug : A →ₐ[k] k`. -/
@[instance_reducible]
def augKaehlerModuleA {k A S₀ : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) [CommRing S₀] [Algebra k S₀] : Module A Ω[S₀⁄k] :=
  Module.compHom Ω[S₀⁄k] ((algebraMap k S₀).comp aug.toRingHom)

/-- Scalar tower `A → R → Ω[S₀⁄k]` for an augmentation quotient `q : R →+* S₀`. -/
theorem augKaehlerIsScalarTower {k A R S₀ : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) [CommRing R] [Algebra A R] [CommRing S₀] [Algebra k S₀]
    (q : R →+* S₀) (hq : ∀ a : A, q (algebraMap A R a) = algebraMap k S₀ (aug a)) :
    @IsScalarTower A R Ω[S₀⁄k] Algebra.toSMul (augKaehlerModuleR q).toSMul
      (augKaehlerModuleA aug).toSMul :=
  @IsScalarTower.mk A R Ω[S₀⁄k] Algebra.toSMul (augKaehlerModuleR q).toSMul
    (augKaehlerModuleA aug).toSMul fun a r m => by
    have hsm : @SMul.smul R Ω[S₀⁄k] (augKaehlerModuleR q).toSMul (a • r) m =
        q (algebraMap A R a * r) • m := by
      rw [Algebra.smul_def]; rfl
    have hsm1 : @SMul.smul A Ω[S₀⁄k] (augKaehlerModuleA aug).toSMul a
        (@SMul.smul R Ω[S₀⁄k] (augKaehlerModuleR q).toSMul r m) =
        algebraMap k S₀ (aug a) • (q r • m) := rfl
    change @SMul.smul R Ω[S₀⁄k] (augKaehlerModuleR q).toSMul (a • r) m =
      @SMul.smul A Ω[S₀⁄k] (augKaehlerModuleA aug).toSMul a
        (@SMul.smul R Ω[S₀⁄k] (augKaehlerModuleR q).toSMul r m)
    rw [hsm, hsm1, map_mul, hq a, mul_smul]

/-- Helper: construct `Derivation A R M` from explicit `[Module R M]`, `[Module A M]`,
`[IsScalarTower A R M]`. -/
noncomputable def derivationOfModules {A R M : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower A R M]
    (f : R → M) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (a : A) (x : R), f (a • x) = a • f x)
    (hone : f 1 = 0) (hleib : ∀ x y, f (x * y) = x • f y + y • f x) :
    Derivation A R M :=
  { toFun := f
    map_add' := hadd
    map_smul' := hsmul
    map_one_eq_zero' := hone
    leibniz' := hleib }

/-- Helper: universal `R`-linear lift of a derivation `Derivation A R M`. -/
noncomputable def liftKaehlerOfModules {A R M : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    (der : Derivation A R M) : Ω[R⁄A] →ₗ[R] M :=
  der.liftKaehlerDifferential

/-- Helper: value of `liftKaehlerOfModules der` on `KaehlerDifferential.D A R r`. -/
theorem liftKaehlerOfModules_comp_D {A R M : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    (der : Derivation A R M) (r : R) :
    liftKaehlerOfModules der (KaehlerDifferential.D A R r) = der r :=
  der.liftKaehlerDifferential_comp_D r

/-- Helper: `R`-linearity of `liftKaehlerOfModules der`. -/
theorem liftKaehlerOfModules_smul {A R M : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    (der : Derivation A R M) (r : R) (ω : Ω[R⁄A]) :
    liftKaehlerOfModules der (r • ω) = r • liftKaehlerOfModules der ω :=
  (liftKaehlerOfModules der).map_smul r ω

/-- Helper: derivation `R → Ω[S₀⁄k]` over `A` induced by `q : R →+* S₀`. -/
noncomputable def augKaehlerDerivation {k A R S₀ : Type u} [Field k] [CommRing A] [Algebra k A]
    (aug : A →ₐ[k] k) [CommRing R] [Algebra A R] [CommRing S₀] [Algebra k S₀]
    (q : R →+* S₀) (hq : ∀ a : A, q (algebraMap A R a) = algebraMap k S₀ (aug a)) :
    @Derivation A R Ω[S₀⁄k] _ _ _ _ (augKaehlerModuleR q) (augKaehlerModuleA aug) :=
  @derivationOfModules A R Ω[S₀⁄k] _ _ _ _ (augKaehlerModuleR q) (augKaehlerModuleA aug)
    (augKaehlerIsScalarTower aug q hq)
    (fun r => KaehlerDifferential.D k S₀ (q r))
    (fun r₁ r₂ => by simp only [map_add])
    (fun a r => by
      have hl : KaehlerDifferential.D k S₀ (q (a • r)) =
          KaehlerDifferential.D k S₀ (q (algebraMap A R a * r)) := by
        rw [Algebra.smul_def]
      rw [hl]
      change KaehlerDifferential.D k S₀ (q (algebraMap A R a * r)) =
        algebraMap k S₀ (aug a) • KaehlerDifferential.D k S₀ (q r)
      rw [map_mul, hq a, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero])
    (by simp only [map_one]; exact (KaehlerDifferential.D k S₀).map_one_eq_zero)
    (fun r₁ r₂ => by
      change KaehlerDifferential.D k S₀ (q (r₁ * r₂)) =
        q r₁ • KaehlerDifferential.D k S₀ (q r₂) + q r₂ • KaehlerDifferential.D k S₀ (q r₁)
      simp only [map_mul, Derivation.leibniz])

/-- Specialization of Kähler differentials along an augmentation quotient `q : R →+* S₀` satisfying
`q (algebraMap A R a) = algebraMap k S₀ (aug a)`. -/
noncomputable def kaehlerLiftOfAugRingHom {k A R S₀ : Type u} [Field k] [CommRing A]
    [Algebra k A] (aug : A →ₐ[k] k) [CommRing R] [Algebra A R]
    [CommRing S₀] [Algebra k S₀] (q : R →+* S₀)
    (hq : ∀ a : A, q (algebraMap A R a) = algebraMap k S₀ (aug a)) :
    Ω[R⁄A] →+ Ω[S₀⁄k] :=
  (@liftKaehlerOfModules A R Ω[S₀⁄k] _ _ _ _ (augKaehlerModuleR q) (augKaehlerModuleA aug)
    (augKaehlerIsScalarTower aug q hq) (augKaehlerDerivation aug q hq)).toAddMonoidHom

theorem kaehlerLiftOfAugRingHom_D {k A R S₀ : Type u} [Field k] [CommRing A]
    [Algebra k A] (aug : A →ₐ[k] k) [CommRing R] [Algebra A R]
    [CommRing S₀] [Algebra k S₀] (q : R →+* S₀)
    (hq : ∀ a : A, q (algebraMap A R a) = algebraMap k S₀ (aug a)) (r : R) :
    kaehlerLiftOfAugRingHom aug q hq (KaehlerDifferential.D A R r) =
      KaehlerDifferential.D k S₀ (q r) :=
  @liftKaehlerOfModules_comp_D A R Ω[S₀⁄k] _ _ _ _ (augKaehlerModuleR q) (augKaehlerModuleA aug)
    (augKaehlerIsScalarTower aug q hq) (augKaehlerDerivation aug q hq) r

theorem kaehlerLiftOfAugRingHom_smul {k A R S₀ : Type u} [Field k] [CommRing A]
    [Algebra k A] (aug : A →ₐ[k] k) [CommRing R] [Algebra A R]
    [CommRing S₀] [Algebra k S₀] (q : R →+* S₀)
    (hq : ∀ a : A, q (algebraMap A R a) = algebraMap k S₀ (aug a)) (r : R) (ω : Ω[R⁄A]) :
    kaehlerLiftOfAugRingHom aug q hq (r • ω) = q r • kaehlerLiftOfAugRingHom aug q hq ω :=
  @liftKaehlerOfModules_smul A R Ω[S₀⁄k] _ _ _ _ (augKaehlerModuleR q) (augKaehlerModuleA aug)
    (augKaehlerIsScalarTower aug q hq) (augKaehlerDerivation aug q hq) r ω

theorem kaehlerLiftOfAugRingHom_surjective {k A R S₀ : Type u} [Field k] [CommRing A]
    [Algebra k A] (aug : A →ₐ[k] k) [CommRing R] [Algebra A R]
    [CommRing S₀] [Algebra k S₀] (q : R →+* S₀)
    (hq : ∀ a : A, q (algebraMap A R a) = algebraMap k S₀ (aug a))
    (hq_surj : Function.Surjective q) :
    Function.Surjective (kaehlerLiftOfAugRingHom aug q hq) := by
  intro η
  have hmem : η ∈ Submodule.span S₀ (Set.range (KaehlerDifferential.D k S₀)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨s, rfl⟩
    obtain ⟨r, rfl⟩ := hq_surj s
    exact ⟨KaehlerDifferential.D A R r, kaehlerLiftOfAugRingHom_D aug q hq r⟩
  · exact ⟨0, map_zero _⟩
  · rintro _ _ _ _ ⟨ω₁, rfl⟩ ⟨ω₂, rfl⟩
    exact ⟨ω₁ + ω₂, map_add _ _ _⟩
  · rintro s _ _ ⟨ω, rfl⟩
    obtain ⟨r, rfl⟩ := hq_surj s
    exact ⟨r • ω, kaehlerLiftOfAugRingHom_smul aug q hq r ω⟩

theorem kaehlerLiftOfAugRingHom_mapBaseChange {k A R_D R_C P₀ S₀ : Type u} [Field k] [CommRing A]
    [Algebra k A] (aug : A →ₐ[k] k) [CommRing R_D] [Algebra A R_D] [CommRing R_C]
    [Algebra A R_C] [Algebra R_D R_C] [IsScalarTower A R_D R_C]
    [CommRing P₀] [Algebra k P₀] [CommRing S₀] [Algebra k S₀] [Algebra P₀ S₀]
    [IsScalarTower k P₀ S₀]
    (q_D : R_D →+* P₀) (hq_D : ∀ a : A, q_D (algebraMap A R_D a) = algebraMap k P₀ (aug a))
    (q_C : R_C →+* S₀) (hq_C : ∀ a : A, q_C (algebraMap A R_C a) = algebraMap k S₀ (aug a))
    (hcov : ∀ r : R_D, q_C (algebraMap R_D R_C r) = algebraMap P₀ S₀ (q_D r))
    (ω : Ω[R_D⁄A]) :
    kaehlerLiftOfAugRingHom aug q_C hq_C
        (KaehlerDifferential.mapBaseChange A R_D R_C (1 ⊗ₜ[R_D] ω)) =
      KaehlerDifferential.mapBaseChange k P₀ S₀
        (1 ⊗ₜ[P₀] kaehlerLiftOfAugRingHom aug q_D hq_D ω) := by
  have hmem : ω ∈ Submodule.span R_D (Set.range (KaehlerDifferential.D A R_D)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨b, rfl⟩
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
      kaehlerLiftOfAugRingHom_D, kaehlerLiftOfAugRingHom_D,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hcov b]
  · simp only [TensorProduct.tmul_zero, map_zero]
  · intro ω₁ ω₂ _ _ h₁ h₂
    simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  · intro r ω' _ hω'
    have hsm : (1 : R_C) ⊗ₜ[R_D] (r • ω') =
        (algebraMap R_D R_C r) ⊗ₜ[R_D] ω' := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have hsm2 : (algebraMap R_D R_C r) ⊗ₜ[R_D] ω' =
        (algebraMap R_D R_C r) • ((1 : R_C) ⊗ₜ[R_D] ω') := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hsm3 : (1 : S₀) ⊗ₜ[P₀] (q_D r • kaehlerLiftOfAugRingHom aug q_D hq_D ω') =
        (algebraMap P₀ S₀ (q_D r)) • ((1 : S₀) ⊗ₜ[P₀] kaehlerLiftOfAugRingHom aug q_D hq_D ω') := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul, mul_one]
    rw [hsm, hsm2, LinearMap.map_smul, kaehlerLiftOfAugRingHom_smul, hcov r, hω',
      kaehlerLiftOfAugRingHom_smul, hsm3, LinearMap.map_smul]

/-- Scalar tower compatibility for the stalks of a relative curve cover `𝒟.cover` over `Spec A`. -/
theorem relSmoothCurve_stalk_isScalarTower {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [IsArtinianRing A] {C D : SmoothCurve k} {π : CurveCover k C D}
    {aug : A →ₐ[k] k} (𝒟 : DeformationOver π aug) (x : 𝒟.C_A.toScheme) :
    @IsScalarTower A ((constCurve D A).toScheme.presheaf.stalk (𝒟.cover.toHom.base x))
      (𝒟.C_A.toScheme.presheaf.stalk x)
      (relSmoothCurveStalkAlgebra (constCurve D A) (𝒟.cover.toHom.base x)).toSMul
      (schemeStalkAlgebra 𝒟.cover.toHom x).toSMul
      (relSmoothCurveStalkAlgebra 𝒟.C_A x).toSMul := by
  refine @IsScalarTower.of_algebraMap_eq' A
    ((constCurve D A).toScheme.presheaf.stalk (𝒟.cover.toHom.base x))
    (𝒟.C_A.toScheme.presheaf.stalk x) _ _ _
    (relSmoothCurveStalkAlgebra (constCurve D A) (𝒟.cover.toHom.base x))
    (schemeStalkAlgebra 𝒟.cover.toHom x) (relSmoothCurveStalkAlgebra 𝒟.C_A x) ?_
  ext a
  change ((Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appTop ≫
      𝒟.C_A.toScheme.presheaf.germ ⊤ x trivial).hom a =
    (𝒟.cover.toHom.stalkMap x).hom (((Scheme.ΓSpecIso (.of A)).inv ≫
      (constCurve D A).str.appTop ≫
      (constCurve D A).toScheme.presheaf.germ ⊤ (𝒟.cover.toHom.base x) trivial).hom a)
  rw [← CommRingCat.comp_apply]
  have hcomm : 𝒟.C_A.str.appTop ≫ 𝒟.C_A.toScheme.presheaf.germ ⊤ x trivial =
      (constCurve D A).str.appTop ≫
        (constCurve D A).toScheme.presheaf.germ ⊤ (𝒟.cover.toHom.base x) trivial ≫
        𝒟.cover.toHom.stalkMap x := by
    erw [PresheafedSpace.stalkMap_germ 𝒟.cover.toHom.toPshHom ⊤ x trivial,
      ← Category.assoc, ← Scheme.Hom.comp_appTop, 𝒟.cover.over]
    rfl
  have hmor : (Scheme.ΓSpecIso (.of A)).inv ≫ 𝒟.C_A.str.appTop ≫
        𝒟.C_A.toScheme.presheaf.germ ⊤ x trivial =
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (constCurve D A).str.appTop ≫
        (constCurve D A).toScheme.presheaf.germ ⊤ (𝒟.cover.toHom.base x) trivial) ≫
        𝒟.cover.toHom.stalkMap x := by
    rw [Category.assoc, Category.assoc, hcomm]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hmor) a

/-- Over a characteristic `0` field `k`, for any Artinian local deformation `𝒟` of `π`, the
canonical base-change map `𝒪_{C_A, x} ⊗_{𝒪_{D_A, y}} Ω[𝒪_{D_A, y}/A] → Ω[𝒪_{C_A, x}/A]` is
injective at every point `x : C_A`. -/
theorem curveCover_stalk_mapBaseChange_injective {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} (π : CurveCover k C D) {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] (aug : A →ₐ[k] k) (𝒟 : DeformationOver π aug)
    (x : 𝒟.C_A.toScheme) :
    Function.Injective (@kaehlerMapBaseChange A
      ((constCurve D A).toScheme.presheaf.stalk (𝒟.cover.toHom.base x))
      (𝒟.C_A.toScheme.presheaf.stalk x) _ _ _
      (relSmoothCurveStalkAlgebra (constCurve D A) (𝒟.cover.toHom.base x))
      (relSmoothCurveStalkAlgebra 𝒟.C_A x)
      (schemeStalkAlgebra 𝒟.cover.toHom x)
      (relSmoothCurve_stalk_isScalarTower 𝒟 x)) := by
  suffices h0 : ∀ x₀ : C.toScheme, Function.Injective (@kaehlerMapBaseChange A
      ((constCurve D A).toScheme.presheaf.stalk (𝒟.cover.toHom.base ((deformationReductionMap 𝒟).base x₀)))
      (𝒟.C_A.toScheme.presheaf.stalk ((deformationReductionMap 𝒟).base x₀)) _ _ _
      (relSmoothCurveStalkAlgebra (constCurve D A) (𝒟.cover.toHom.base ((deformationReductionMap 𝒟).base x₀)))
      (relSmoothCurveStalkAlgebra 𝒟.C_A ((deformationReductionMap 𝒟).base x₀))
      (schemeStalkAlgebra 𝒟.cover.toHom ((deformationReductionMap 𝒟).base x₀))
      (relSmoothCurve_stalk_isScalarTower 𝒟 ((deformationReductionMap 𝒟).base x₀))) by
    obtain ⟨x₀, hx₀⟩ := (bijective_deformationReductionMap_base 𝒟).2 x
    exact hx₀ ▸ h0 x₀
  intro x₀
  let x := (deformationReductionMap 𝒟).base x₀
  let y := 𝒟.cover.toHom.base x
  let y₀ := π.toHom.base x₀
  let R_C := 𝒟.C_A.toScheme.presheaf.stalk x
  let R_D := (constCurve D A).toScheme.presheaf.stalk y
  let S₀ := C.toScheme.presheaf.stalk x₀
  let P₀ := D.toScheme.presheaf.stalk y₀
  let algC : Algebra A R_C := relSmoothCurveStalkAlgebra 𝒟.C_A x
  let algD : Algebra A R_D := relSmoothCurveStalkAlgebra (constCurve D A) y
  let algDC : Algebra R_D R_C := schemeStalkAlgebra 𝒟.cover.toHom x
  have hstA := relSmoothCurve_stalk_isScalarTower 𝒟 x
  let algC₀ : Algebra k S₀ := smoothCurveStalkAlgebra C x₀
  let algD₀ : Algebra k P₀ := smoothCurveStalkAlgebra D y₀
  let algDC₀ : Algebra P₀ S₀ := schemeStalkAlgebra π.toHom x₀
  have hstk := smoothCurve_stalk_isScalarTower π x₀
  obtain ⟨hflatC, _, ⟨eC_A⟩, _⟩ := relSmoothCurve_stalk_properties (k := k) 𝒟.C_A x
  obtain ⟨_, _, ⟨eD_A⟩, _⟩ := relSmoothCurve_stalk_properties (k := k) (constCurve D A) y
  obtain ⟨eC₀⟩ := smoothCurve_stalk_kaehlerEquivSelf C x₀
  obtain ⟨eD₀⟩ := smoothCurve_stalk_kaehlerEquivSelf D y₀
  have hdomS₀ : IsDomain S₀ := smoothCurve_stalk_isDomain C x₀
  have hntS₀ : Nontrivial S₀ := @IsDomain.toNontrivial S₀ _ hdomS₀
  have hmb₀ := curveCover_stalk_mapBaseChange_injective_field π x₀
  obtain ⟨eC, eD, he_cov, heC_k, heD_k⟩ := deformation_stalk_compat 𝒟 x₀
  let alg_kA := augAlgebra aug
  let mb_A : (R_C ⊗[R_D] (@KaehlerDifferential A R_D _ _ algD)) →ₗ[R_C]
      (@KaehlerDifferential A R_C _ _ algC) :=
    @kaehlerMapBaseChange A R_D R_C _ _ _ algD algC algDC hstA
  let mb₀ : (S₀ ⊗[P₀] (@KaehlerDifferential k P₀ _ _ algD₀)) →ₗ[S₀]
      (@KaehlerDifferential k S₀ _ _ algC₀) :=
    @kaehlerMapBaseChange k P₀ S₀ _ _ _ algD₀ algC₀ algDC₀ hstk
  let ω_D : @KaehlerDifferential A R_D _ _ algD := eD_A.symm 1
  let ω_C : @KaehlerDifferential A R_C _ _ algC := eC_A.symm 1
  let G_A : R_C ≃ₗ[R_C] (R_C ⊗[R_D] (@KaehlerDifferential A R_D _ _ algD)) :=
    (@algebraTensorRid R_D R_C _ _ algDC).symm.trans
      (@algebraTensorCongrRight R_D R_C R_D (@KaehlerDifferential A R_D _ _ algD) _ _ algDC
        _ _ _ _ eD_A.symm)
  let ψ_A : R_C →ₗ[R_C] R_C := eC_A.toLinearMap ∘ₗ mb_A ∘ₗ G_A.toLinearMap
  let h_A : R_C := ψ_A 1
  have hψ_A_eq : ∀ s : R_C, ψ_A s = s * h_A := fun s => by
    have hsm : s = s • (1 : R_C) := (smul_eq_mul s 1).trans (mul_one s) |>.symm
    conv_lhs => rw [hsm, ψ_A.map_smul, smul_eq_mul]
  -- Quotients `q_C : R_C →+* S₀` and `q_D : R_D →+* P₀`.
  let q_C : R_C →+* S₀ :=
    { toFun := fun r => eC (@TensorProduct.tmul A _ k R_C _ _ alg_kA.toModule _ 1 r)
      map_one' := (heC_k 1).trans (map_one _)
      map_mul' := fun r₁ r₂ => by
        rw [← RingEquiv.map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun r₁ r₂ => by rw [TensorProduct.tmul_add, map_add] }
  let q_D : R_D →+* P₀ :=
    { toFun := fun r => eD (@TensorProduct.tmul A _ k R_D _ _ alg_kA.toModule _ 1 r)
      map_one' := (heD_k 1).trans (map_one _)
      map_mul' := fun r₁ r₂ => by
        rw [← RingEquiv.map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun r₁ r₂ => by rw [TensorProduct.tmul_add, map_add] }
  have hq_C_alg : ∀ a : A, q_C (@algebraMap A R_C _ _ algC a) =
      @algebraMap k S₀ _ _ algC₀ (aug a) := fun a => by
    change eC (@TensorProduct.tmul A _ k R_C _ _ alg_kA.toModule _ 1
        (@algebraMap A R_C _ _ algC a)) = _
    have hsm : @TensorProduct.tmul A _ k R_C _ _ alg_kA.toModule _ (1 : k)
        (@algebraMap A R_C _ _ algC a) =
        @TensorProduct.tmul A _ k R_C _ _ alg_kA.toModule _ (aug a) (1 : R_C) := by
      have ha : @algebraMap A R_C _ _ algC a = @SMul.smul A R_C algC.toSMul a (1 : R_C) := by
        change @algebraMap A R_C _ _ algC a = @algebraMap A R_C _ _ algC a * 1
        rw [mul_one]
      have haug : @SMul.smul A k alg_kA.toSMul a (1 : k) = aug a := by
        change aug a * 1 = aug a
        rw [mul_one]
      rw [ha, ← haug]
      exact (@tensorProduct_smul_tmul A k R_C _ _ _ alg_kA.toModule algC.toModule
        a (1 : k) (1 : R_C)).symm
    rw [hsm]
    exact heC_k (aug a)
  have hq_D_alg : ∀ a : A, q_D (@algebraMap A R_D _ _ algD a) =
      @algebraMap k P₀ _ _ algD₀ (aug a) := fun a => by
    change eD (@TensorProduct.tmul A _ k R_D _ _ alg_kA.toModule _ 1
        (@algebraMap A R_D _ _ algD a)) = _
    have hsm : @TensorProduct.tmul A _ k R_D _ _ alg_kA.toModule _ (1 : k)
        (@algebraMap A R_D _ _ algD a) =
        @TensorProduct.tmul A _ k R_D _ _ alg_kA.toModule _ (aug a) (1 : R_D) := by
      have ha : @algebraMap A R_D _ _ algD a = @SMul.smul A R_D algD.toSMul a (1 : R_D) := by
        change @algebraMap A R_D _ _ algD a = @algebraMap A R_D _ _ algD a * 1
        rw [mul_one]
      have haug : @SMul.smul A k alg_kA.toSMul a (1 : k) = aug a := by
        change aug a * 1 = aug a
        rw [mul_one]
      rw [ha, ← haug]
      exact (@tensorProduct_smul_tmul A k R_D _ _ _ alg_kA.toModule algD.toModule
        a (1 : k) (1 : R_D)).symm
    rw [hsm]
    exact heD_k (aug a)
  have hq_C_surj : Function.Surjective q_C := fun s => by
    obtain ⟨z, rfl⟩ := eC.surjective s
    obtain ⟨r, rfl⟩ := tensorResidue_exists_one_tmul aug z
    exact ⟨r, rfl⟩
  have hq_D_surj : Function.Surjective q_D := fun p => by
    obtain ⟨z, rfl⟩ := eD.surjective p
    obtain ⟨r, rfl⟩ := tensorResidue_exists_one_tmul aug z
    exact ⟨r, rfl⟩
  have hq_cov : ∀ r : R_D, q_C (@algebraMap R_D R_C _ _ algDC r) =
      @algebraMap P₀ S₀ _ _ algDC₀ (q_D r) := fun r => he_cov r
  let Ψ_C := @kaehlerLiftOfAugRingHom k A R_C S₀ _ _ _ aug _ algC _ algC₀ q_C hq_C_alg
  let Ψ_D := @kaehlerLiftOfAugRingHom k A R_D P₀ _ _ _ aug _ algD _ algD₀ q_D hq_D_alg
  have hΨ_D_surj : Function.Surjective Ψ_D :=
    @kaehlerLiftOfAugRingHom_surjective k A R_D P₀ _ _ _ aug _ algD _ algD₀ q_D hq_D_alg hq_D_surj
  -- Show `eD₀ (Ψ_D ω_D)` is a unit in `P₀`, hence `1 ⊗ₜ Ψ_D ω_D ≠ 0` and `mb₀ (1 ⊗ₜ Ψ_D ω_D) ≠ 0`.
  obtain ⟨ω_pre, hω_pre⟩ := hΨ_D_surj (eD₀.symm 1)
  let r_pre : R_D := eD_A ω_pre
  have hω_pre_eq : ω_pre = r_pre • ω_D := by
    rw [← eD_A.symm_apply_apply ω_pre]
    change eD_A.symm r_pre = r_pre • eD_A.symm (1 : R_D)
    rw [← eD_A.symm.map_smul, smul_eq_mul, mul_one]
  have hunit_D : q_D r_pre * eD₀ (Ψ_D ω_D) = 1 := by
    have h1 := congrArg eD₀ hω_pre
    rw [hω_pre_eq, @kaehlerLiftOfAugRingHom_smul k A R_D P₀ _ _ _ aug _ algD _ algD₀ q_D hq_D_alg,
      eD₀.map_smul, eD₀.apply_symm_apply, smul_eq_mul] at h1
    exact h1
  have hu_ne0 : @algebraMap P₀ S₀ _ _ algDC₀ (eD₀ (Ψ_D ω_D)) ≠ 0 := by
    intro h0
    have h1 := congrArg (@algebraMap P₀ S₀ _ _ algDC₀) hunit_D
    rw [map_mul, h0, mul_zero, map_one] at h1
    obtain ⟨a, b, hab⟩ := hntS₀.exists_pair_ne
    exact hab (by rw [← one_mul a, ← one_mul b, ← h1, zero_mul, zero_mul])
  have htmul_ne0 : (1 : S₀) ⊗ₜ[P₀] (Ψ_D ω_D) ≠ 0 := by
    intro h0
    let E0 : (S₀ ⊗[P₀] (@KaehlerDifferential k P₀ _ _ algD₀)) ≃ₗ[S₀] S₀ :=
      (@algebraTensorCongrRight P₀ S₀ (@KaehlerDifferential k P₀ _ _ algD₀) P₀ _ _ algDC₀
        _ _ _ _ eD₀).trans
        (@algebraTensorRid P₀ S₀ _ _ algDC₀)
    have h1 := congrArg E0 h0
    simp only [E0, algebraTensorCongrRight, algebraTensorRid, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.AlgebraTensorModule.rid_tmul, map_zero] at h1
    rw [Algebra.smul_def, mul_one] at h1
    exact hu_ne0 h1
  have hmb_ne0 : mb₀ ((1 : S₀) ⊗ₜ[P₀] (Ψ_D ω_D)) ≠ 0 :=
    fun h0 => htmul_ne0 (hmb₀ (h0.trans (map_zero mb₀).symm))
  -- Now compare `q_C h_A • Ψ_C ω_C = Ψ_C (h_A • ω_C) = Ψ_C (mb_A (1 ⊗ₜ ω_D)) = mb₀ (1 ⊗ₜ Ψ_D ω_D) ≠ 0`.
  have h_eq : h_A • ω_C = mb_A ((1 : R_C) ⊗ₜ[R_D] ω_D) := by
    have h1 : eC_A.symm h_A = eC_A.symm (eC_A (mb_A ((1 : R_C) ⊗ₜ[R_D] ω_D))) := rfl
    rw [eC_A.symm_apply_apply] at h1
    change h_A • eC_A.symm (1 : R_C) = _
    rw [← eC_A.symm.map_smul, smul_eq_mul, mul_one, h1]
  have hq_ne0 : q_C h_A ≠ 0 := by
    intro h0
    have h1 : Ψ_C (h_A • ω_C) = mb₀ ((1 : S₀) ⊗ₜ[P₀] (Ψ_D ω_D)) := by
      rw [h_eq]
      exact @kaehlerLiftOfAugRingHom_mapBaseChange k A R_D R_C P₀ S₀ _ _ _ aug _ algD _ algC algDC
        hstA _ algD₀ _ algC₀ algDC₀ hstk q_D hq_D_alg q_C hq_C_alg hq_cov ω_D
    rw [@kaehlerLiftOfAugRingHom_smul k A R_C S₀ _ _ _ aug _ algC _ algC₀ q_C hq_C_alg,
      h0, zero_smul] at h1
    exact hmb_ne0 h1.symm
  -- Hence `Ideal.Quotient.mk _ h_A` is `IsSMulRegular` on `R_C ⧸ (ker aug) R_C`, so `h_A` is `IsSMulRegular` on `R_C`.
  let e_quot : (R_C ⧸ (RingHom.ker aug.toRingHom).map (@algebraMap A R_C _ _ algC)) ≃+* S₀ :=
    (@tensorResidueEquivQuot k A R_C _ _ _ aug _ algC).symm.trans eC
  have he_quot_apply : ∀ r : R_C,
      e_quot (Ideal.Quotient.mk ((RingHom.ker aug.toRingHom).map (@algebraMap A R_C _ _ algC)) r) =
        q_C r := fun r => by
    dsimp only [e_quot]
    rw [RingEquiv.trans_apply]
    exact congrArg eC ((RingEquiv.symm_apply_eq _).mpr (tensorResidueEquivQuot_one_tmul aug r).symm)
  have hreg_S₀ : IsSMulRegular S₀ (q_C h_A) := fun s₁ s₂ hs =>
    mul_left_cancel_of_isDomain hdomS₀ hq_ne0 (by change q_C h_A * s₁ = q_C h_A * s₂; exact hs)
  have hreg_quot : IsSMulRegular
      (R_C ⧸ (RingHom.ker aug.toRingHom).map (@algebraMap A R_C _ _ algC))
      (Ideal.Quotient.mk ((RingHom.ker aug.toRingHom).map (@algebraMap A R_C _ _ algC)) h_A) := by
    intro q₁ q₂ hq
    apply e_quot.injective
    apply hreg_S₀
    rw [← he_quot_apply h_A]
    change e_quot (Ideal.Quotient.mk _ h_A) * e_quot q₁ =
      e_quot (Ideal.Quotient.mk _ h_A) * e_quot q₂
    rw [← e_quot.map_mul, ← e_quot.map_mul]
    exact congrArg e_quot hq
  have hreg_R_C : IsSMulRegular R_C h_A :=
    @isSMulRegular_of_mod_ker_aug_flat k A R_C _ _ _ _ _ aug _ algC hflatC h_A hreg_quot
  have hinj_ψA : Function.Injective ψ_A := fun s₁ s₂ hs => by
    rw [hψ_A_eq s₁, hψ_A_eq s₂] at hs
    exact hreg_R_C (by change h_A * s₁ = h_A * s₂; rw [mul_comm h_A s₁, mul_comm h_A s₂, hs])
  intro x₁ x₂ hx
  have hy : G_A.symm x₁ = G_A.symm x₂ := by
    apply hinj_ψA
    change eC_A (mb_A (G_A (G_A.symm x₁))) = eC_A (mb_A (G_A (G_A.symm x₂)))
    rw [G_A.apply_symm_apply, G_A.apply_symm_apply, hx]
  exact G_A.symm.injective hy

/-- At every point `x : 𝒟.C_A`, the relative cotangent complex `L_{𝒪_{C_A,x} / 𝒪_{D_A,y}}` has
vanishing homology in all negative degrees `i < 0`. -/
theorem stalk_cotangentComplex_isZero_of_neg {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} (π : CurveCover k C D) {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] (aug : A →ₐ[k] k) (𝒟 : DeformationOver π aug)
    (x : 𝒟.C_A.toScheme) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (𝒟.C_A.toScheme.presheaf.stalk x)) i).obj
      (CommAlgCat.cotangentComplexDerived.{u, u, u + 1}
        ((constCurve D A).toScheme.presheaf.stalk (𝒟.cover.toHom.base x))
        (@CommAlgCat.of ((constCurve D A).toScheme.presheaf.stalk (𝒟.cover.toHom.base x)) _
          (𝒟.C_A.toScheme.presheaf.stalk x) _ (schemeStalkAlgebra 𝒟.cover.toHom x)))) := by
  let y := 𝒟.cover.toHom.base x
  let R_D := (constCurve D A).toScheme.presheaf.stalk y
  let R_C := 𝒟.C_A.toScheme.presheaf.stalk x
  let algD : Algebra A R_D := relSmoothCurveStalkAlgebra (constCurve D A) y
  let algC : Algebra A R_C := relSmoothCurveStalkAlgebra 𝒟.C_A x
  let algDC : Algebra R_D R_C := schemeStalkAlgebra 𝒟.cover.toHom x
  have hstA := relSmoothCurve_stalk_isScalarTower 𝒟 x
  have hmb := curveCover_stalk_mapBaseChange_injective π aug 𝒟 x
  obtain ⟨_, hsmC, _, hzeroC⟩ := relSmoothCurve_stalk_properties (k := k) 𝒟.C_A x
  obtain ⟨_, _, ⟨eD_A⟩, hzeroD⟩ := relSmoothCurve_stalk_properties (k := k) (constCurve D A) y
  rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hi) with rfl | hi2
  · -- Degree `i = -1`: Jacobi–Zariski sequence for `A → R_D → R_C`.
    have hfac := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R_C) (-1)).app
      (CommAlgCat.cotangentComplex.{u, u} R_D (@CommAlgCat.of R_D _ R_C _ algDC))
    have hneg1 := @Stacks.Cotangent.cotangentComplexHomologyNegOneIsoH1Cotangent.{u, u} R_D _
      (@CommAlgCat.of R_D _ R_C _ algDC)
    have hsubC : Subsingleton (@Algebra.H1Cotangent A R_C _ _ algC) :=
      @Algebra.FormallySmooth.subsingleton_h1Cotangent A R_C _ _ algC hsmC
    have hsubDC : Subsingleton (@Algebra.H1Cotangent R_D R_C _ _ algDC) := ⟨fun z₁ z₂ => by
      suffices ∀ z : @Algebra.H1Cotangent R_D R_C _ _ algDC, z = 0 by
        rw [this z₁, this z₂]
      intro z
      have hδ0 : @Algebra.H1Cotangent.δ A R_D _ _ algD R_C _ algC algDC hstA z = 0 := by
        apply hmb
        rw [map_zero]
        exact (@Algebra.H1Cotangent.exact_δ_mapBaseChange A R_D _ _ algD R_C _ algC algDC hstA
          (@Algebra.H1Cotangent.δ A R_D _ _ algD R_C _ algC algDC hstA z)).mpr ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := (@Algebra.H1Cotangent.exact_map_δ A R_D _ _ algD R_C _ algC algDC hstA z).mp
        hδ0
      rw [@Subsingleton.elim _ hsubC w 0, map_zero]⟩
    have hzeroMod : IsZero (@ModuleCat.of R_C _ (@Algebra.H1Cotangent R_D R_C _ _ algDC) _ _) :=
      (Limits.IsZero.iff_id_eq_zero _).mpr
        (ModuleCat.hom_ext (LinearMap.ext fun z => @Subsingleton.elim _ hsubDC _ _))
    exact hzeroMod.of_iso (hfac ≪≫ hneg1)
  · -- Degree `i ≤ -2`: `08QX` distinguished triangle `L_{R_D/A} ⊗^𝐋_{R_D} R_C ⟶ L_{R_C/A} ⟶ L_{R_C/R_D}`.
    have hi1 : i + 1 < 0 := by omega
    have hT := @CommAlgCat.productFundamentalTriangle_distinguished A _ R_D _
      algD R_C _ algC algDC hstA
    have hex := DerivedCategory.HomologySequence.exact₃ _ hT i (i + 1) (by omega)
    have hleft : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R_C) i).obj
        (@CommAlgCat.fundamentalVertex₂.{u, u, u + 1} A _ R_C _ algC _)) :=
      hzeroC i hi
    -- Show `L_{R_D/A} ≅ (singleFunctor 0).obj R_D` so `H^{i+1}(L_{R_D/A} ⊗^𝐋_{R_D} R_C) = 0`.
    let P_D : DerivedCategory (ModuleCat.{u} R_D) :=
      CommAlgCat.cotangentComplexDerived.{u, u, u + 1} A (@CommAlgCat.of A _ R_D _ algD)
    have hstrictLE : (CommAlgCat.cotangentComplex.{u, u} A (@CommAlgCat.of A _ R_D _ algD)).IsStrictlyLE 0 :=
      (CochainComplex.isStrictlyLE_iff _ 0).2 fun m hm =>
        CommAlgCat.cotangentComplex_isZero_pos.{u, u} A (@CommAlgCat.of A _ R_D _ algD) m hm
    have hLE_D : P_D.IsLE 0 := ⟨_, Iso.refl _, hstrictLE⟩
    have hGE_D : P_D.IsGE 0 := (DerivedCategory.isGE_iff P_D 0).2 fun m hm => hzeroD m hm
    obtain ⟨Y, ⟨eY⟩⟩ := @DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
      (ModuleCat.{u} R_D) _ _ _ P_D 0 hGE_D hLE_D
    have eY_iso : Y ≅ ModuleCat.of R_D R_D :=
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R_D) 0).app Y).symm ≪≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R_D) 0).mapIso eY.symm ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R_D) 0).app _ ≪≫
        CommAlgCat.cotangentComplex_homologyZeroIso.{u, u} A (@CommAlgCat.of A _ R_D _ algD) ≪≫
        eD_A.toModuleIso
    have eP_D : P_D ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R_D) 0).obj (ModuleCat.of R_D R_D) :=
      eY ≪≫ (DerivedCategory.singleFunctor (ModuleCat.{u} R_D) 0).mapIso eY_iso
    have hproj_D : Projective (ModuleCat.of R_D R_D) :=
      ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{u + 1} R_D)
    have hright0 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R_C) (i + 1)).obj
        (@CommAlgCat.fundamentalVertex₁.{u, u, u + 1, u + 1} A _ R_D _ algD R_C _ algDC _ _)) :=
      derivedExtensionScalars_single_projective_isZero_neg (@algebraMap R_D R_C _ _ algDC)
        (ModuleCat.of R_D R_D) hproj_D P_D eP_D (i + 1) hi1
    exact hex.isZero_X₂ (hleft.eq_of_src _ _) (hright0.eq_of_tgt _ _)

/-- Membership witness for the open set underlying an element of `OpenNhds x`. -/
theorem openNhds_mem {X : TopCat.{u}} (x : X) (W : OpenNhds x) :
    x ∈ (OpenNhds.inclusion x).obj W := W.2

/-- Membership witness extracted from an element of the point fiber at `x`. -/
theorem pointFiber_mem {X : TopCat.{u}} {x : X} {U : Opens X}
    (hx : (Opens.pointGrothendieckTopology x).fiber.obj U) : x ∈ U := hx.down.down

/-- Construct an element of the point fiber at `x` from a membership proof. -/
def pointFiberMk {X : TopCat.{u}} {x : X} (U : Opens X) (hx : x ∈ U) :
    (Opens.pointGrothendieckTopology x).fiber.obj U :=
  ULift.up (PLift.up hx)

/-- Equivalence between open neighbourhoods of `x : X` and elements of the fiber of
`Opens.pointGrothendieckTopology x`. -/
def openNhdsEquivPointElements {X : TopCat.{u}} (x : X) :
    OpenNhds x ≌ (Opens.pointGrothendieckTopology x).fiber.Elements where
  functor :=
    { obj := fun U => .mk (obj := U.1) (pointFiberMk U.1 U.2)
      map := fun f => Functor.Elements.homMk (homOfLE (leOfHom f)) rfl }
  inverse :=
    { obj := fun U => ⟨U.obj, pointFiber_mem U.val⟩
      map := fun f => homOfLE (leOfHom f.hom) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- Forward map from `F.stalk x` to `(Opens.pointGrothendieckTopology x).presheafFiber.obj F`. -/
noncomputable def stalkToPointFiberHom {C : Type*} [Category.{u} C]
    {X : TopCat.{u}} (x : X) (F : TopCat.Presheaf C X)
    [HasColimits.{u} C] :
    F.stalk x ⟶ (Opens.pointGrothendieckTopology x).presheafFiber.obj F :=
  colimit.desc _
    { pt := (Opens.pointGrothendieckTopology x).presheafFiber.obj F
      ι :=
        { app := fun U =>
            (Opens.pointGrothendieckTopology x).toPresheafFiber ((OpenNhds.inclusion x).obj U.unop)
              (pointFiberMk ((OpenNhds.inclusion x).obj U.unop) (openNhds_mem x U.unop)) F
          naturality := fun U V i => by
            dsimp only [Functor.comp_obj, Functor.comp_map,
              Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id]
            exact (Opens.pointGrothendieckTopology x).toPresheafFiber_w
              ((OpenNhds.inclusion x).map i.unop)
              (pointFiberMk ((OpenNhds.inclusion x).obj V.unop) (openNhds_mem x V.unop)) F } }

/-- Compatibility of `F.germ` with `stalkToPointFiberHom`. -/
theorem germ_stalkToPointFiberHom {C : Type*} [Category.{u} C]
    {X : TopCat.{u}} (x : X) (F : TopCat.Presheaf C X) [HasColimits.{u} C]
    (U : Opens X) (hxU : x ∈ U) :
    F.germ U x hxU ≫ stalkToPointFiberHom x F =
      (Opens.pointGrothendieckTopology x).toPresheafFiber U (pointFiberMk U hxU) F := by
  dsimp only [TopCat.Presheaf.germ, stalkToPointFiberHom]
  exact @colimit.ι_desc _ _ _ _ ((OpenNhds.inclusion x).op ⋙ F)
    ((HasColimitsOfSize.has_colimits_of_shape (C := C) (OpenNhds x)ᵒᵖ).has_colimit
      ((OpenNhds.inclusion x).op ⋙ F))
    _ (op (⟨U, hxU⟩ : OpenNhds x))

/-- Backward map from `(Opens.pointGrothendieckTopology x).presheafFiber.obj F` to `F.stalk x`. -/
noncomputable def pointFiberToStalkInv {C : Type*} [Category.{u} C]
    {X : TopCat.{u}} (x : X) (F : TopCat.Presheaf C X)
    [HasColimits.{u} C] :
    (Opens.pointGrothendieckTopology x).presheafFiber.obj F ⟶ F.stalk x :=
  (Opens.pointGrothendieckTopology x).presheafFiberDesc
    (fun U hxU => F.germ U x (pointFiber_mem hxU))
    (fun _ _ f hxU => F.germ_res f x (pointFiber_mem hxU))

/-- Compatibility of `toPresheafFiber` with `pointFiberToStalkInv`. -/
theorem toPresheafFiber_pointFiberToStalkInv {C : Type*} [Category.{u} C]
    {X : TopCat.{u}} (x : X) (F : TopCat.Presheaf C X) [HasColimits.{u} C]
    (U : Opens X) (hxU : (Opens.pointGrothendieckTopology x).fiber.obj U) :
    (Opens.pointGrothendieckTopology x).toPresheafFiber U hxU F ≫ pointFiberToStalkInv x F =
      F.germ U x (pointFiber_mem hxU) :=
  (Opens.pointGrothendieckTopology x).toPresheafFiber_presheafFiberDesc
    (fun U hxU => F.germ U x (pointFiber_mem hxU))
    (fun _ _ f hxU => F.germ_res f x (pointFiber_mem hxU)) U hxU

/-- Comparison isomorphism between the stalk functor at `x` and the point fiber functor of
`Opens.pointGrothendieckTopology x`. -/
noncomputable def stalkIsoPointFiber {C : Type*} [Category.{u} C]
    {X : TopCat.{u}} (x : X) (F : TopCat.Presheaf C X)
    [HasColimits.{u} C] :
    F.stalk x ≅ (Opens.pointGrothendieckTopology x).presheafFiber.obj F where
  hom := stalkToPointFiberHom x F
  inv := pointFiberToStalkInv x F
  hom_inv_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hxU
    rw [Category.comp_id, ← Category.assoc, germ_stalkToPointFiberHom]
    exact toPresheafFiber_pointFiberToStalkInv x F U (pointFiberMk U hxU)
  inv_hom_id := by
    apply (Opens.pointGrothendieckTopology x).presheafFiber_hom_ext
    intro U hxU
    rw [Category.comp_id, ← Category.assoc, toPresheafFiber_pointFiberToStalkInv]
    exact germ_stalkToPointFiberHom x F U (pointFiber_mem hxU)

@[reassoc (attr := simp)]
theorem stalkIsoPointFiber_naturality {C : Type*} [Category.{u} C]
    {X : TopCat.{u}} (x : X) {F G : TopCat.Presheaf C X} (φ : F ⟶ G)
    [HasColimits.{u} C] :
    (TopCat.Presheaf.stalkFunctor C x).map φ ≫ (stalkIsoPointFiber x G).hom =
      (stalkIsoPointFiber x F).hom ≫ (Opens.pointGrothendieckTopology x).presheafFiber.map φ := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  dsimp only [stalkIsoPointFiber]
  erw [germ_stalkToPointFiberHom, ← Category.assoc, germ_stalkToPointFiberHom]
  exact ((Opens.pointGrothendieckTopology x).toPresheafFiber_naturality φ U
    (pointFiberMk U hxU)).symm

/-- For a morphism `h : X ⟶ S` of `RingedSpace`s and `x : X`, the stalk of `h⁻¹𝒪_S ⟶ 𝒪_X` at
`Opens.pointGrothendieckTopology x` is isomorphic as a ring map to `h.hom.stalkMap x`. -/
theorem isIso_stalkComparison_inverseImage {X S : RingedSpace.{u, u}} (h : X ⟶ S) (x : X.carrier) :
    let J := Opens.grothendieckTopology X.carrier
    let Φ := Opens.pointGrothendieckTopology x
    let g := Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h
    ∃ sq : CommAlgCat.AlgebraSquare.{u, u, u}
        (S.presheaf.stalk (h.hom.base x))
        ((Φ.presheafFiber (A := CommRingCat)).obj
          (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageSheaf h).obj)
        (@CommAlgCat.of (S.presheaf.stalk (h.hom.base x)) _ (X.presheaf.stalk x) _
          (h.hom.stalkMap x).hom.toAlgebra)
        (CategoryTheory.Sheaf.pointStalkAlgebra J Φ g),
      Function.Bijective sq.base ∧ Function.Bijective sq.map := by
  intro J Φ g
  let f : X.carrier ⟶ S.carrier := h.hom.base
  let ambStalk : S.presheaf.stalk (f x) ⟶
      ((TopCat.Sheaf.pullback CommRingCat.{u} f).obj S.sheaf).presheaf.stalk x :=
    Stacks.Topology.ambientStalkHom f S.sheaf x
  have hiso_amb : IsIso ambStalk := Stacks.Topology.isIso_ambientStalkHom f S.sheaf x
  let e_base : S.presheaf.stalk (h.hom.base x) ⟶
      (Φ.presheafFiber (A := CommRingCat)).obj
        (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageSheaf h).obj :=
    ambStalk ≫ (stalkIsoPointFiber x
      (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageSheaf h).obj).hom
  let e_map : X.presheaf.stalk x ⟶ (Φ.presheafFiber (A := CommRingCat)).obj X.sheaf.obj :=
    (stalkIsoPointFiber x X.sheaf.obj).hom
  have hiso_base : IsIso e_base :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_amb (stalkIsoPointFiber x _).isIso_hom
  have hiso_map : IsIso e_map := (stalkIsoPointFiber x _).isIso_hom
  have hcomm_stalk : ambStalk ≫ (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map g.hom =
      h.hom.stalkMap x := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hxU
    ext s
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    change (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x |>.map g.hom).hom
        (Stacks.Topology.ambientStalkHom f S.sheaf x (S.presheaf.germ U (f x) hxU s)) =
      (h.hom.stalkMap x).hom (S.presheaf.germ U (f x) hxU s)
    erw [← Stacks.Topology.germ_unit_app f S.sheaf U x hxU s]
    have h1 := ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f).obj U) x hxU g.hom)
      (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f).unit.app S.sheaf).hom.app
        (op U) s)
    have hadj := (Adjunction.homEquiv_unit
      (Stacks.Sheaves.RingedSpaceDifferentials.sheafAdjunction h) S.sheaf X.sheaf g).symm.trans
      (Stacks.Sheaves.RingedSpaceDifferentials.homEquiv_inverseImageStructureMap h)
    have h_adj : ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f).unit.app
        S.sheaf).hom.app (op U) ≫ g.hom.app (op ((Opens.map f).obj U)) = h.hom.c.app (op U) :=
      NatTrans.congr_app (congrArg (·.hom) hadj) (op U)
    have h2 := ConcreteCategory.congr_hom h_adj s
    have h3 := ConcreteCategory.congr_hom (PresheafedSpace.stalkMap_germ h.hom U x hxU) s
    exact (h1.trans (congrArg (X.presheaf.germ ((Opens.map f).obj U) x hxU).hom h2)).trans h3.symm
  have hcomm : h.hom.stalkMap x ≫ e_map = e_base ≫ Φ.presheafFiber.map g.hom := by
    dsimp only [e_base, e_map]
    rw [← hcomm_stalk, Category.assoc]
    exact congrArg (ambStalk ≫ ·) (stalkIsoPointFiber_naturality x g.hom)
  refine ⟨{ base := e_base.hom, map := e_map.hom, map_algebraMap := fun r => ?_ },
    (ConcreteCategory.bijective_of_isIso e_base), (ConcreteCategory.bijective_of_isIso e_map)⟩
  change e_map.hom ((h.hom.stalkMap x).hom r) = (Φ.presheafFiber.map g.hom).hom (e_base.hom r)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, hcomm]

/-- Helper: an additive exact functor commutes with `HomologicalComplex.homology`. -/
noncomputable def homologicalComplex_map_homologyIso {C₁ : Type*} [Category* C₁] [Abelian C₁]
    {C₂ : Type*} [Category* C₂] [Abelian C₂] (F : C₁ ⥤ C₂) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex C₁ ℤ) (i : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).homology i ≅ F.obj (K.homology i) :=
  (ShortComplex.homologyFunctor C₂).mapIso
    ((Functor.mapHomologicalComplexShortComplexIso F (.up ℤ) i).app K) ≪≫
    (K.sc i).mapHomologyIso F

/-- Transport vanishing homology of the module-valued cotangent complex along a bijective square
of commutative algebras. -/
theorem isZero_cotangentComplex_homology_of_bijective {A A' : Type u} [CommRing A] [CommRing A']
    {B : CommAlgCat.{u} A} {B' : CommAlgCat.{u} A'}
    (sq : CommAlgCat.AlgebraSquare.{u, u, u} A A' B B')
    (hbase : Function.Bijective sq.base) (hmap : Function.Bijective sq.map) (i : ℤ)
    (hz : IsZero ((CommAlgCat.cotangentComplex.{u, u} A B).homology i)) :
    IsZero ((CommAlgCat.cotangentComplex.{u, u} A' B').homology i) := by
  have hzero_ab : IsZero ((CommAlgCat.cotangentComplexAb.{u, u} A B).homology i) :=
    (Functor.map_isZero (forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u}) hz).of_iso
      (homologicalComplex_map_homologyIso (forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u})
        (CommAlgCat.cotangentComplex.{u, u} A B) i)
  have hiso_sq : IsIso (CommAlgCat.cotangentComplexAbMap.{u, u, u} sq) :=
    CommAlgCat.isIso_cotangentComplexAbMap_of_bijective sq hbase hmap
  have hzero_pt_ab : IsZero ((CommAlgCat.cotangentComplexAb.{u, u} A' B').homology i) :=
    hzero_ab.of_iso ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (.up ℤ) i).mapIso
      (asIso (CommAlgCat.cotangentComplexAbMap.{u, u, u} sq))).symm
  let N := (CommAlgCat.cotangentComplex.{u, u} A' B').homology i
  have hzero_N_ab : IsZero ((forget₂ (ModuleCat.{u} B') AddCommGrpCat.{u}).obj N) :=
    hzero_pt_ab.of_iso (homologicalComplex_map_homologyIso
      (forget₂ (ModuleCat.{u} B') AddCommGrpCat.{u})
      (CommAlgCat.cotangentComplex.{u, u} A' B') i).symm
  have hiso_map : IsIso ((forget₂ (ModuleCat.{u} B') AddCommGrpCat.{u}).map (0 : N ⟶ N)) := by
    rw [Functor.map_zero, hzero_N_ab.eq_of_src 0 (𝟙 _)]
    infer_instance
  have hiso0 : IsIso (0 : N ⟶ N) :=
    isIso_of_reflects_iso (0 : N ⟶ N) (forget₂ (ModuleCat.{u} B') AddCommGrpCat.{u})
  exact (Limits.IsZero.iff_id_eq_zero N).mpr (by rw [← IsIso.inv_hom_id (0 : N ⟶ N), Limits.comp_zero])

/-- If the stalk cotangent complex of `g : A ⟶ B` at `x` has vanishing `i`-th homology, then
`Stacks.sheafModuleFiberOfCommRing` of `(Sheaf.cotangentComplex J g).homology i` is zero. -/
theorem isZero_sheafModuleFiberOfCommRing_cotangentComplex_homology
    {T : TopCat.{u}} {A B : Sheaf (Opens.grothendieckTopology T) CommRingCat.{u}}
    (g : A ⟶ B) (x : T) (i : ℤ)
    (hpt : IsZero ((CommAlgCat.cotangentComplex.{u, u} _
      (CategoryTheory.Sheaf.pointStalkAlgebra (Opens.grothendieckTopology T)
        (Opens.pointGrothendieckTopology x) g)).homology i)) :
    IsZero ((Stacks.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology x) B).obj
      ((CategoryTheory.Sheaf.cotangentComplex (Opens.grothendieckTopology T) g).homology i)) := by
  let J := Opens.grothendieckTopology T
  let Φx := Opens.pointGrothendieckTopology x
  have hiso_hom :
      (Stacks.sheafModuleFiberOfCommRing Φx B).obj
          ((CategoryTheory.Sheaf.cotangentComplex J g).homology i) ≅
        (((Stacks.sheafModuleFiberOfCommRing Φx B).mapHomologicalComplex (.up ℤ)).obj
          (CategoryTheory.Sheaf.cotangentComplex J g)).homology i :=
    (homologicalComplex_map_homologyIso (Stacks.sheafModuleFiberOfCommRing Φx B)
      (CategoryTheory.Sheaf.cotangentComplex J g) i).symm
  have hiso_cx :
      (((Stacks.sheafModuleFiberOfCommRing Φx B).mapHomologicalComplex (.up ℤ)).obj
          (CategoryTheory.Sheaf.cotangentComplex J g)).homology i ≅
        (CommAlgCat.cotangentComplex.{u, u} _
          (CategoryTheory.Sheaf.pointStalkAlgebra J Φx g)).homology i :=
    (HomologicalComplex.homologyFunctor _ (.up ℤ) i).mapIso
      (CategoryTheory.Sheaf.pointStalkCotangentComplexIso J Φx g)
  exact hpt.of_iso (hiso_hom ≪≫ hiso_cx)

/-- For any morphism `h : X ⟶ S` of `RingedSpace`s, if `L_{𝒪_{X,x}/𝒪_{S,h(x)}}` has zero `i`-th
homology, then the `CommRingCat`-valued sheaf-of-modules stalk of `L_{X/S}` at
`Opens.pointGrothendieckTopology x` vanishes in degree `i`. -/
theorem isZero_sheafModuleFiber_cotangentComplex_homology_of_stalk
    {X S : RingedSpace.{u, u}} (h : X ⟶ S) (x : X.carrier) (i : ℤ)
    (hz : IsZero ((CommAlgCat.cotangentComplex.{u, u} (S.presheaf.stalk (h.hom.base x))
      (@CommAlgCat.of (S.presheaf.stalk (h.hom.base x)) _ (X.presheaf.stalk x) _
        (h.hom.stalkMap x).hom.toAlgebra)).homology i)) :
    IsZero ((Stacks.sheafModuleFiberOfCommRing (Opens.pointGrothendieckTopology x) X.sheaf).obj
      ((Stacks.Sheaves.RingedSpaceCotangent.cotangentComplex h).homology i)) := by
  obtain ⟨sq, hbase, hmap⟩ := isIso_stalkComparison_inverseImage h x
  exact isZero_sheafModuleFiberOfCommRing_cotangentComplex_homology
    (Stacks.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap h) x i
    (isZero_cotangentComplex_homology_of_bijective sq hbase hmap i hz)

/-- For any Artinian local deformation `𝒟` of `π`, the sheaf cotangent complex `L_{C_A / D_A}`
has vanishing homology in every negative degree `i < 0`. -/
theorem curveCover_cotangentComplex_isZero_homology_of_neg {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} (π : CurveCover k C D) {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] (aug : A →ₐ[k] k) (𝒟 : DeformationOver π aug)
    (i : ℤ) (hi : i < 0) :
    IsZero ((Stacks.Sheaves.RingedSpaceCotangent.cotangentComplex
      𝒟.cover.toHom.toLRSHom.toShHom).homology i) := by
  let X : RingedSpace.{u, u} := 𝒟.C_A.toScheme.toLocallyRingedSpace.toRingedSpace
  let S : RingedSpace.{u, u} := (constCurve D A).toScheme.toLocallyRingedSpace.toRingedSpace
  let h : X ⟶ S := 𝒟.cover.toHom.toLRSHom.toShHom
  let M := (Stacks.Sheaves.RingedSpaceCotangent.cotangentComplex h).homology i
  have hiso : IsIso (0 : M ⟶ M) := by
    refine Stacks.isIso_of_isIso_sheafModuleFiber (structureSheafRing X)
      (Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology X.carrier) 0 ?_
    rintro ⟨Φ, hΦ⟩
    obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff Opens.pointGrothendieckTopology Φ).mp hΦ
    have hz0 := stalk_cotangentComplex_isZero_of_neg π aug 𝒟 x i hi
    have hz : IsZero ((CommAlgCat.cotangentComplex.{u, u} (S.presheaf.stalk (h.hom.base x))
        (@CommAlgCat.of (S.presheaf.stalk (h.hom.base x)) _ (X.presheaf.stalk x) _
          (h.hom.stalkMap x).hom.toAlgebra)).homology i) :=
      hz0.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} _) i).app _).symm
    have hcommRing : IsZero ((Stacks.sheafModuleFiberOfCommRing
        (Opens.pointGrothendieckTopology x) X.sheaf).obj M) :=
      isZero_sheafModuleFiber_cotangentComplex_homology_of_stalk h x i hz
    have hsub0 : Subsingleton ((Stacks.sheafModuleFiberOfCommRing
        (Opens.pointGrothendieckTopology x) X.sheaf).obj M) :=
      ModuleCat.isZero_iff_subsingleton.mp hcommRing
    have hsub : Subsingleton ((Stacks.sheafModuleFiber (Opens.pointGrothendieckTopology x)
        (structureSheafRing X)).obj M) :=
      hsub0
    have hring : IsZero ((Stacks.sheafModuleFiber (Opens.pointGrothendieckTopology x)
        (structureSheafRing X)).obj M) :=
      ModuleCat.isZero_iff_subsingleton.mpr hsub
    rw [(Stacks.sheafModuleFiber (Opens.pointGrothendieckTopology x) (structureSheafRing X)).map_zero,
      hring.eq_of_src 0 (𝟙 _)]
    infer_instance
  exact (Limits.IsZero.iff_id_eq_zero M).mpr (by rw [← IsIso.inv_hom_id (0 : M ⟶ M), Limits.comp_zero])

/-- For any Artinian local deformation `𝒟` of `π`, the derived cotangent complex
`L_{C_A / D_A}` is isomorphic in `D(𝒪_{C_A})` to `Ω¹_{C_A / D_A}[0]`. -/
theorem curveCover_cotangentComplexDerived_iso_single {k : Type u} [Field k] [CharZero k]
    {C D : SmoothCurve k} (π : CurveCover k C D) {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [Algebra k A] (aug : A →ₐ[k] k) (𝒟 : DeformationOver π aug) :
    Nonempty (Stacks.Sheaves.RingedSpaceCotangent.cotangentComplexDerived.{u, u + 1}
        𝒟.cover.toHom.toLRSHom.toShHom ≅
      (DerivedCategory.singleFunctor
        (SheafOfModules.{u} (structureSheafRing 𝒟.C_A.toScheme.toSheafedSpace)) 0).obj
        (Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials
          𝒟.cover.toHom.toLRSHom.toShHom)) := by
  let h := 𝒟.cover.toHom.toLRSHom.toShHom
  let L := Stacks.Sheaves.RingedSpaceCotangent.cotangentComplexDerived.{u, u + 1} h
  have hLE : L.IsLE 0 := Stacks.Sheaves.RingedSpaceCotangent.cotangentComplexDerived_isLE_zero h
  have hGE : L.IsGE 0 := by
    rw [DerivedCategory.isGE_Q_obj_iff, CochainComplex.isGE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact curveCover_cotangentComplex_isZero_homology_of_neg π aug 𝒟 i hi
  obtain ⟨Y, ⟨eY⟩⟩ := @DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE _ _ _ _ L 0 hGE hLE
  have eY_Ω : Y ≅ Stacks.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials h :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app Y).symm ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso eY.symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
      Stacks.Sheaves.RingedSpaceCotangent.cotangentComplex_homologyZeroIso h
  exact ⟨eY ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso eY_Ω⟩

end LocalVanishingAndStalk

end Prop23

end SimplyBranched.Deformation
