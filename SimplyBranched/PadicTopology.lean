/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import StacksFrontier.RingTheory.Etale.StandardEtale

/-!
# p-adic topology on `K`-points and Henselian / Newton lifting for étale morphisms

This file equips the set of `K`-points of any `K`-scheme `str : S ⟶ Spec K` with its
canonical `p`-adic topology (`padicTopology`) for a normed field `K`, and proves:

* `continuous_padicMap`: functoriality of `padicTopology` under `K`-morphisms.
* `isOpenEmbedding_of_isOpenImmersion`: Zariski open immersions induce `p`-adic open embeddings.
* `homeomorph_affineSpace`: identification of `𝔸ⁿ_K(K)` with `Fin n → K`.
* `dense_zariskiOpen_affineSpace`: nonempty Zariski opens in `𝔸ⁿ_K` have `p`-adically dense
  `K`-points when `K` is a `NontriviallyNormedField`.
* `newton_contraction_poly`, `exists_section_in_padic_nhds_of_etale`, and
  `exists_point_in_padic_nhds_of_etale_curve`: every étale `K`-morphism admits a continuous
  local section on a `p`-adic neighborhood of the image of any `K`-point (via
  `[Stacks, Tag 00UE]` standard étale reduction and Banach/Newton contraction on closed
  balls in `K`).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Filter Topology Function
open scoped Topology

namespace SimplyBranched

namespace Padic

/-! ### `K`-points of `K`-schemes -/

/-- A `K`-rational point `Spec K ⟶ X` of a scheme `X`. -/
abbrev KPoint (K : Type u) [Field K] (X : Scheme.{u}) : Type u :=
  Spec (.of K) ⟶ X

/-- The `K`-rational points of a `K`-scheme `str : S ⟶ Spec K`, namely sections `x : Spec K ⟶ S`
satisfying `x ≫ str = 𝟙 (Spec K)`. -/
abbrev KPointOver {K : Type u} [Field K] {S : Scheme.{u}} (str : S ⟶ Spec (.of K)) : Type u :=
  { x : KPoint K S // x ≫ str = 𝟙 (Spec (.of K)) }

/-- The unique point of `Spec (.of K)`. -/
def specFieldPoint (K : Type u) [Field K] : Spec (.of K) :=
  default

/-- Pushforward of `K`-points along a `K`-morphism `g : T ⟶ S`. -/
def KPointOver.map {K : Type u} [Field K] {T S : Scheme.{u}}
    {tStr : T ⟶ Spec (.of K)} {sStr : S ⟶ Spec (.of K)}
    (g : T ⟶ S) (hg : g ≫ sStr = tStr) (x : KPointOver tStr) : KPointOver sStr :=
  ⟨x.1 ≫ g, by rw [Category.assoc, hg, x.2]⟩

@[simp]
lemma KPointOver.map_val {K : Type u} [Field K] {T S : Scheme.{u}}
    {tStr : T ⟶ Spec (.of K)} {sStr : S ⟶ Spec (.of K)}
    (g : T ⟶ S) (hg : g ≫ sStr = tStr) (x : KPointOver tStr) :
    (KPointOver.map g hg x).1 = x.1 ≫ g := rfl

lemma range_kPoint_subset_iff {K : Type u} [Field K] {S : Scheme.{u}}
    (x : KPoint K S) (U : S.Opens) :
    Set.range x ⊆ U ↔ x (specFieldPoint K) ∈ U := by
  constructor
  · intro h
    exact h ⟨specFieldPoint K, rfl⟩
  · rintro hx _ ⟨z, rfl⟩
    simpa [Subsingleton.elim z (specFieldPoint K)] using hx

/-! ### Topology on `K`-algebra homomorphisms `R →ₐ[K] K` -/

section AlgHomTopology

/-- Pointwise topology on `R →ₐ[K] K` induced by coercion to functions `R → K`. -/
@[instance_reducible]
def algHomPadicTopology (K R : Type u) [Field K] [TopologicalSpace K] [CommRing R] [Algebra K R] :
    TopologicalSpace (R →ₐ[K] K) :=
  TopologicalSpace.induced (fun φ : R →ₐ[K] K => (φ : R → K)) Pi.topologicalSpace

lemma algHomPadic_isInducing (K R : Type u) [Field K] [TopologicalSpace K] [CommRing R] [Algebra K R] :
    @IsInducing (R →ₐ[K] K) (R → K) (algHomPadicTopology K R) Pi.topologicalSpace
      (fun φ => (φ : R → K)) :=
  @IsInducing.mk _ _ (algHomPadicTopology K R) Pi.topologicalSpace _ rfl

lemma algHomPadic_continuous_eval {K R : Type u} [Field K] [TopologicalSpace K] [CommRing R]
    [Algebra K R] (r : R) :
    @Continuous (R →ₐ[K] K) K (algHomPadicTopology K R) _ (fun φ => φ r) := by
  let _ := algHomPadicTopology K R
  exact (continuous_apply r).comp continuous_induced_dom

lemma algHomPadic_continuous_iff {K : Type u} [Field K] [TopologicalSpace K]
    {Z : Type*} [TopologicalSpace Z]
    {R : Type u} [CommRing R] [Algebra K R] (f : Z → (R →ₐ[K] K)) :
    @Continuous Z (R →ₐ[K] K) _ (algHomPadicTopology K R) f ↔
      ∀ r : R, Continuous (fun z => f z r) := by
  let _ := algHomPadicTopology K R
  rw [(algHomPadic_isInducing K R).continuous_iff, continuous_pi_iff]
  rfl

lemma algHomPadic_continuous_comp {K : Type u} [Field K] [TopologicalSpace K]
    {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [Algebra K R₁] [Algebra K R₂] (h : R₁ →ₐ[K] R₂) :
    @Continuous (R₂ →ₐ[K] K) (R₁ →ₐ[K] K)
      (algHomPadicTopology K R₂) (algHomPadicTopology K R₁) (fun φ => φ.comp h) := by
  let _ := algHomPadicTopology K R₂
  rw [algHomPadic_continuous_iff]
  intro r
  exact algHomPadic_continuous_eval (h r)

lemma algHomPadic_continuous_localizationAway_lift {K : Type u} [Field K] [TopologicalSpace K]
    {R R_g : Type u} [CommRing R] [CommRing R_g]
    [Algebra K R] [Algebra K R_g] [Algebra R R_g] [IsScalarTower K R R_g]
    (g : R) [IsLocalization.Away g R_g] [IsTopologicalDivisionRing K] :
    let _ := algHomPadicTopology K R
    let _ := algHomPadicTopology K R_g
    Continuous (fun (φ : { ψ : R →ₐ[K] K // ψ g ≠ 0 }) =>
      { toRingHom := IsLocalization.Away.lift (S := R_g) g
          (isUnit_iff_ne_zero.mpr φ.2)
        commutes' := fun c => by
          rw [IsScalarTower.algebraMap_eq K R R_g]
          change (IsLocalization.Away.lift (S := R_g) g (isUnit_iff_ne_zero.mpr φ.2))
            (algebraMap R R_g (algebraMap K R c)) = c
          rw [IsLocalization.Away.lift_eq]
          exact φ.1.commutes c } :
      { ψ : R →ₐ[K] K // ψ g ≠ 0 } → (R_g →ₐ[K] K)) := by
  let _ := algHomPadicTopology K R
  let _ := algHomPadicTopology K R_g
  rw [algHomPadic_continuous_iff]
  intro z
  obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) z
  obtain ⟨m, hm⟩ := s.2
  have hz' : z = algebraMap R R_g r *
      (IsLocalization.Away.invSelf (S := R_g) g) ^ m := by
    rw [← hz]
    apply (IsLocalization.map_units R_g s).mul_right_cancel
    dsimp only
    rw [IsLocalization.mk'_spec]
    symm
    change algebraMap R R_g r * (IsLocalization.Away.invSelf (S := R_g) g) ^ m *
        algebraMap R R_g s.1 = algebraMap R R_g r
    have hmul : IsLocalization.Away.invSelf (S := R_g) g * algebraMap R R_g g = 1 := by
      rw [mul_comm, IsLocalization.Away.mul_invSelf]
    rw [← hm, map_pow, mul_assoc, ← mul_pow, hmul, one_pow, mul_one]
  have hval : ∀ (φ : { ψ : R →ₐ[K] K // ψ g ≠ 0 }),
      (IsLocalization.Away.lift (S := R_g) g (isUnit_iff_ne_zero.mpr φ.2)) z =
        φ.1 r * ((φ.1 g)⁻¹) ^ m := by
    intro φ
    rw [hz', map_mul, map_pow, IsLocalization.Away.lift_eq]
    congr 2
    apply mul_right_cancel₀ φ.2
    have hinv : IsLocalization.Away.invSelf (S := R_g) g * algebraMap R R_g g = 1 := by
      rw [mul_comm, IsLocalization.Away.mul_invSelf]
    have hmap := congrArg (IsLocalization.Away.lift (S := R_g) g (isUnit_iff_ne_zero.mpr φ.2)) hinv
    rw [map_mul, map_one, IsLocalization.Away.lift_eq] at hmap
    rw [inv_mul_cancel₀ φ.2]
    exact hmap
  have hfn :
      (fun φ : { ψ : R →ₐ[K] K // ψ g ≠ 0 } =>
        IsLocalization.Away.lift (S := R_g) g (isUnit_iff_ne_zero.mpr φ.2) z) =
      (fun φ : { ψ : R →ₐ[K] K // ψ g ≠ 0 } => φ.1 r * ((φ.1 g)⁻¹) ^ m) := by
    funext φ
    exact hval φ
  change Continuous fun φ : { ψ : R →ₐ[K] K // ψ g ≠ 0 } =>
    (IsLocalization.Away.lift (S := R_g) g (isUnit_iff_ne_zero.mpr φ.2)) z
  rw [hfn]
  refine Continuous.mul ((algHomPadic_continuous_eval r).comp continuous_subtype_val) ?_
  refine Continuous.pow (Continuous.inv₀
    ((algHomPadic_continuous_eval g).comp continuous_subtype_val) fun φ => φ.2) m

lemma algHomPadic_isEmbedding_of_adjoin_eq_top {K : Type u} [Field K] [TopologicalSpace K]
    {ι : Type*} {R : Type u}
    [CommRing R] [Algebra K R] [IsTopologicalRing K]
    (gen : ι → R) (hgen : Algebra.adjoin K (Set.range gen) = ⊤) :
    let _ := algHomPadicTopology K R
    IsEmbedding (fun φ : R →ₐ[K] K => fun i => φ (gen i)) := by
  let _ := algHomPadicTopology K R
  have hind : IsInducing (fun φ : R →ₐ[K] K => fun i => φ (gen i)) := by
    refine ⟨le_antisymm ?_ ?_⟩
    · rw [← continuous_iff_le_induced, continuous_pi_iff]
      intro i
      exact algHomPadic_continuous_eval (gen i)
    · change TopologicalSpace.induced (fun φ : R →ₐ[K] K => fun i => φ (gen i)) Pi.topologicalSpace ≤
        TopologicalSpace.induced (fun φ : R →ₐ[K] K => (φ : R → K)) Pi.topologicalSpace
      let _ : TopologicalSpace (R →ₐ[K] K) :=
        TopologicalSpace.induced (fun φ : R →ₐ[K] K => fun i => φ (gen i)) Pi.topologicalSpace
      rw [← continuous_iff_le_induced, continuous_pi_iff]
      intro r
      have hr : r ∈ Algebra.adjoin K (Set.range gen) := hgen ▸ Algebra.mem_top
      rw [Algebra.adjoin_range_eq_range_aeval] at hr
      obtain ⟨P, rfl⟩ := hr
      have heval : ∀ φ : R →ₐ[K] K,
          φ ((MvPolynomial.aeval gen).toRingHom P) = MvPolynomial.eval (fun i => φ (gen i)) P := by
        intro φ
        change φ.toRingHom (MvPolynomial.eval₂Hom (algebraMap K R) gen P) = _
        rw [MvPolynomial.map_eval₂Hom]
        have hcomp : φ.toRingHom.comp (algebraMap K R) = RingHom.id K :=
          RingHom.ext fun c => φ.commutes c
        rw [hcomp]
        rfl
      have heq : (fun φ : R →ₐ[K] K => φ ((MvPolynomial.aeval gen).toRingHom P)) =
          (fun v : ι → K => MvPolynomial.eval v P) ∘
            (fun φ : R →ₐ[K] K => fun i => φ (gen i)) :=
        funext heval
      change Continuous (fun φ : R →ₐ[K] K => φ ((MvPolynomial.aeval gen).toRingHom P))
      rw [heq]
      have heval_cont : Continuous (fun v : ι → K => MvPolynomial.eval v P) := by
        apply MvPolynomial.induction_on P
        · intro c
          simp only [MvPolynomial.eval_C]
          exact continuous_const
        · intro p q hp hq
          simp only [map_add]
          exact hp.add hq
        · intro p i hp
          simp only [map_mul, MvPolynomial.eval_X]
          exact hp.mul (continuous_apply i)
      exact heval_cont.comp continuous_induced_dom
  refine ⟨hind, fun φ₁ φ₂ h => ?_⟩
  ext r
  have hr : r ∈ Algebra.adjoin K (Set.range gen) := hgen ▸ Algebra.mem_top
  rw [Algebra.adjoin_range_eq_range_aeval] at hr
  obtain ⟨P, rfl⟩ := hr
  have heval : ∀ φ : R →ₐ[K] K,
      φ ((MvPolynomial.aeval gen).toRingHom P) = MvPolynomial.eval (fun i => φ (gen i)) P := by
    intro φ
    change φ.toRingHom (MvPolynomial.eval₂Hom (algebraMap K R) gen P) = _
    rw [MvPolynomial.map_eval₂Hom]
    have hcomp : φ.toRingHom.comp (algebraMap K R) = RingHom.id K :=
      RingHom.ext fun c => φ.commutes c
    rw [hcomp]
    rfl
  rw [heval φ₁, heval φ₂]
  have hval : (fun i => φ₁ (gen i)) = (fun i => φ₂ (gen i)) := h
  rw [hval]

end AlgHomTopology

/-! ### Global `p`-adic topology on `KPointOver str` -/

section GlobalTopology

variable {K : Type u} [Field K]

/-- Every open subset `U` of `X` is contained in `f ⁻¹ᵁ ⊤`. -/
lemma le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ :=
  f.preimage_top ▸ le_top

/-- Congruence of `Scheme.Hom.appLE` along equality of scheme morphisms. -/
lemma appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    {U : Y.Opens} {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst h
  rfl

/-- `f.appLE ⊤ ⊤ e` equals `f.appTop`. -/
lemma appLE_top_top_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop :=
  (f.app_eq_appLE (U := ⊤)).symm

/-- The canonical `K`-algebra structure on `Γ(S, U)` induced by `str : S ⟶ Spec K`. -/
@[instance_reducible]
def chartAlg {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K)) (U : S.Opens) :
    Algebra K Γ(S, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ str.appLE ⊤ U (le_preimage_top str U)).hom.toAlgebra

lemma chartAlg_algebraMap {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K)) (U : S.Opens) :
    @algebraMap K Γ(S, U) _ _ (chartAlg str U) =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ str.appLE ⊤ U (le_preimage_top str U)).hom := rfl

lemma fromSpec_comp_appLE {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)
    {Z : Scheme.{u}} (g : Z ⟶ Spec Γ(S, U)) (hg : ⊤ ≤ (g ≫ hU.fromSpec) ⁻¹ᵁ U) :
    (g ≫ hU.fromSpec).appLE U ⊤ hg = (Scheme.ΓSpecIso Γ(S, U)).inv ≫ g.appTop := by
  rw [Scheme.Hom.comp_appLE, hU.fromSpec_app_self, Category.assoc]
  congr 1
  exact (Scheme.Hom.map_appLE' g (le_preimage_top g ⊤) hU.fromSpec_preimage_self).trans
    (appLE_top_top_eq g _)

lemma fromSpec_comp_str_appTop {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K))
    {U : S.Opens} (hU : IsAffineOpen U) :
    (hU.fromSpec ≫ str).appTop =
      str.appLE ⊤ U (le_preimage_top str U) ≫ (Scheme.ΓSpecIso Γ(S, U)).inv := by
  have h1 : (hU.fromSpec ≫ str).appTop =
      str.appLE ⊤ U (le_preimage_top str U) ≫
        hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge :=
    (appLE_top_top_eq (hU.fromSpec ≫ str) _).symm.trans
      (Scheme.Hom.appLE_comp_appLE hU.fromSpec str ⊤ U ⊤
        (le_preimage_top str U) hU.fromSpec_preimage_self.ge).symm
  have h2 : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(S, U)).inv := by
    have hid_pre : ⊤ ≤ (𝟙 (Spec Γ(S, U)) ≫ hU.fromSpec) ⁻¹ᵁ U := by
      rw [Category.id_comp]; exact hU.fromSpec_preimage_self.ge
    exact (appLE_congr_hom (Category.id_comp hU.fromSpec).symm
      hU.fromSpec_preimage_self.ge hid_pre).trans
      ((fromSpec_comp_appLE hU (𝟙 _) hid_pre).trans
        (by rw [Scheme.Hom.id_appTop, Category.comp_id]))
  rw [h1, h2]

lemma kPoint_top_le_preimage {S : Scheme.{u}} {x : KPoint K S} {U : S.Opens}
    (hx : x (specFieldPoint K) ∈ U) : ⊤ ≤ x ⁻¹ᵁ U :=
  fun z _ => by simpa [Subsingleton.elim z (specFieldPoint K)] using hx

/-- The bijection between `K`-points of `str : S ⟶ Spec K` landing in an affine open `U`
and `K`-algebra homomorphisms `Γ(S, U) →ₐ[K] K`. -/
def chartEquiv {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K)) {U : S.Opens} (hU : IsAffineOpen U) :
    let _ := chartAlg str U
    { x : KPointOver str // x.1 (specFieldPoint K) ∈ U } ≃ (Γ(S, U) →ₐ[K] K) := by
  let _ := chartAlg str U
  refine
    { toFun := fun x =>
        { toRingHom := (x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) ≫
            (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom
          commutes' := fun c => by
            change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
                str.appLE ⊤ U (le_preimage_top str U) ≫
                x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) ≫
                (Scheme.ΓSpecIso (CommRingCat.of K)).hom) c = c
            have hcomp :
                str.appLE ⊤ U (le_preimage_top str U) ≫
                  x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) =
                  (x.1.1 ≫ str).appTop := by
              rw [Scheme.Hom.appLE_comp_appLE, appLE_top_top_eq]
            have hxstr : (x.1.1 ≫ str).appTop =
                Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of K))) := by
              rw [x.1.2]
            have htot :
                (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
                  str.appLE ⊤ U (le_preimage_top str U) ≫
                  x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) ≫
                  (Scheme.ΓSpecIso (CommRingCat.of K)).hom = 𝟙 (CommRingCat.of K) := by
              rw [← Category.assoc _ (x.1.1.appLE U ⊤ _), hcomp, hxstr,
                Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
            exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f c) htot }
      invFun := fun φ =>
        let x₀ : Spec (CommRingCat.of K) ⟶ S :=
          Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec
        have hstr : x₀ ≫ str = 𝟙 (Spec (CommRingCat.of K)) := by
          apply ext_of_isAffine
          rw [Scheme.Hom.id_appTop, ← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of K)).inv,
            ← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of K)).hom, Category.comp_id, Iso.inv_hom_id]
          change (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (hU.fromSpec ≫ str)).appTop ≫
              (Scheme.ΓSpecIso (CommRingCat.of K)).hom = 𝟙 (CommRingCat.of K)
          rw [Scheme.Hom.comp_appTop, fromSpec_comp_str_appTop str hU]
          have hspec : CommRingCat.ofHom φ.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv =
              (Scheme.ΓSpecIso Γ(S, U)).inv ≫
                (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop :=
            Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)
          ext c
          have hcomp_φ : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
              str.appLE ⊤ U (le_preimage_top str U) ≫
              CommRingCat.ofHom φ.toRingHom) c = c := by
            have hcomm : φ (algebraMap K Γ(S, U) c) = c := φ.commutes c
            simpa [chartAlg_algebraMap] using hcomm
          have hassoc :
              ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
                (str.appLE ⊤ U (le_preimage_top str U) ≫ (Scheme.ΓSpecIso Γ(S, U)).inv) ≫
                (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop ≫
                (Scheme.ΓSpecIso (CommRingCat.of K)).hom) =
              ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
                str.appLE ⊤ U (le_preimage_top str U) ≫
                CommRingCat.ofHom φ.toRingHom) := by
            rw [Category.assoc (str.appLE ⊤ U (le_preimage_top str U)),
              ← Category.assoc (Scheme.ΓSpecIso Γ(S, U)).inv,
              ← hspec, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact (congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f c) hassoc).trans hcomp_φ
        ⟨⟨x₀, hstr⟩, by
          show (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec) (specFieldPoint K) ∈
            (U : Set S)
          rw [← hU.range_fromSpec]
          exact ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) (specFieldPoint K), rfl⟩⟩
      left_inv := fun x => by
        ext1
        apply Subtype.ext
        let f : Spec (CommRingCat.of K) ⟶ ↑U :=
          IsOpenImmersion.lift U.ι x.1.1 (by
            rw [U.range_ι]
            exact (range_kPoint_subset_iff x.1.1 U).mpr x.2)
        have hf : f ≫ U.ι = x.1.1 := IsOpenImmersion.lift_fac _ _ _
        let g : Spec (CommRingCat.of K) ⟶ Spec Γ(S, U) := f ≫ hU.isoSpec.hom
        have hg : g ≫ hU.fromSpec = x.1.1 := by
          dsimp [g]
          rw [Category.assoc, hU.isoSpec_hom_fromSpec, hf]
        change Spec.map (CommRingCat.ofHom _) ≫ hU.fromSpec = x.1.1
        rw [← hg]
        congr 1
        apply ext_of_isAffine
        have hx_pre : ⊤ ≤ (g ≫ hU.fromSpec) ⁻¹ᵁ U := by
          intro z _
          show (g ≫ hU.fromSpec) z ∈ U
          rw [hg]
          exact kPoint_top_le_preimage x.2 trivial
        have happ : x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) =
            (Scheme.ΓSpecIso Γ(S, U)).inv ≫ g.appTop :=
          (appLE_congr_hom hg.symm (kPoint_top_le_preimage x.2) hx_pre).trans
            (fromSpec_comp_appLE hU g hx_pre)
        have happ' : g.appTop =
            (Scheme.ΓSpecIso Γ(S, U)).hom ≫
              x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) := by
          rw [happ, Iso.hom_inv_id_assoc]
        rw [← cancel_epi (Scheme.ΓSpecIso Γ(S, U)).inv]
        have hnat :
            CommRingCat.ofHom
                ((x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) ≫
                  (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom) ≫
              (Scheme.ΓSpecIso (CommRingCat.of K)).inv =
            (Scheme.ΓSpecIso Γ(S, U)).inv ≫
              (Spec.map (CommRingCat.ofHom
                ((x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) ≫
                  (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom))).appTop :=
          Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
            ((x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) ≫
              (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom))
        calc
          (Scheme.ΓSpecIso Γ(S, U)).inv ≫
              (Spec.map (CommRingCat.ofHom
                ((x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) ≫
                  (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom))).appTop
              = CommRingCat.ofHom
                  ((x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) ≫
                    (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom) ≫
                  (Scheme.ΓSpecIso (CommRingCat.of K)).inv := hnat.symm
          _ = x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) ≫
                (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫
                (Scheme.ΓSpecIso (CommRingCat.of K)).inv := rfl
          _ = x.1.1.appLE U ⊤ (kPoint_top_le_preimage x.2) := by simp
          _ = (Scheme.ΓSpecIso Γ(S, U)).inv ≫ g.appTop := by rw [happ', Iso.inv_hom_id_assoc]
      right_inv := fun φ => by
        ext r
        dsimp
        have hrange : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec) ⁻¹ᵁ U := by
          intro z _
          show (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec) z ∈ (U : Set S)
          rw [← hU.range_fromSpec]
          exact ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) z, rfl⟩
        have happ := fromSpec_comp_appLE hU (Spec.map (CommRingCat.ofHom φ.toRingHom)) hrange
        have hnat : CommRingCat.ofHom φ.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv =
            (Scheme.ΓSpecIso Γ(S, U)).inv ≫
              (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop :=
          Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)
        have hcomp :
            ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec).appLE U ⊤ hrange ≫
              (Scheme.ΓSpecIso (CommRingCat.of K)).hom) =
              CommRingCat.ofHom φ.toRingHom := by
          rw [happ, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso Γ(S, U)).inv,
            ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact congrArg (fun f : Γ(S, U) ⟶ CommRingCat.of K => f r) hcomp }

section WithTopology

variable [TopologicalSpace K]

/-- Image in `KPointOver str` of a subset `W ⊆ (Γ(S, U) →ₐ[K] K)` on an affine chart `U`. -/
def chartImage {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K)) {U : S.Opens}
    (hU : IsAffineOpen U) (W : Set (let _ := chartAlg str U; Γ(S, U) →ₐ[K] K)) :
    Set (KPointOver str) :=
  { x | ∃ hx : x.1 (specFieldPoint K) ∈ U, chartEquiv str hU ⟨x, hx⟩ ∈ W }

/-- The canonical `p`-adic topology on `KPointOver str` generated by affine chart open sets. -/
@[instance_reducible]
def padicTopology {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K)) :
    TopologicalSpace (KPointOver str) :=
  TopologicalSpace.generateFrom
    { B : Set (KPointOver str) | ∃ (U : S.Opens) (hU : IsAffineOpen U)
      (W : Set (let _ := chartAlg str U; Γ(S, U) →ₐ[K] K)),
      (@IsOpen _ (let _ := chartAlg str U; algHomPadicTopology K Γ(S, U)) W) ∧
        B = chartImage str hU W }

lemma isOpen_chartImage {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K)) {U : S.Opens}
    (hU : IsAffineOpen U) (W : Set (let _ := chartAlg str U; Γ(S, U) →ₐ[K] K))
    (hW : @IsOpen _ (let _ := chartAlg str U; algHomPadicTopology K Γ(S, U)) W) :
    @IsOpen _ (padicTopology str) (chartImage str hU W) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, hU, W, hW, rfl⟩

lemma isOpen_chartDomain {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K)) {U : S.Opens}
    (hU : IsAffineOpen U) :
    @IsOpen _ (padicTopology str) { x : KPointOver str | x.1 (specFieldPoint K) ∈ U } := by
  let _ := chartAlg str U
  let _ := algHomPadicTopology K Γ(S, U)
  convert isOpen_chartImage str hU Set.univ isOpen_univ
  ext x
  simp [chartImage]

/-- Helper `K`-algebra map `Γ(S, U) →ₐ[K] Γ(S, V)` induced by open inclusion `V ≤ U`. -/
def restrictAlgHom {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K)) {U V : S.Opens}
    (hUV : V ≤ U) :
    let _ := chartAlg str U
    let _ := chartAlg str V
    Γ(S, U) →ₐ[K] Γ(S, V) :=
  let _ := chartAlg str U
  let _ := chartAlg str V
  { toRingHom := (S.presheaf.map (homOfLE hUV).op).hom
    commutes' := fun c => by
      have h : str.appLE ⊤ V (le_preimage_top str V) =
          str.appLE ⊤ U (le_preimage_top str U) ≫ S.presheaf.map (homOfLE hUV).op := by
        rw [Scheme.Hom.appLE_map]
      have h' : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            str.appLE ⊤ U (le_preimage_top str U)) ≫ S.presheaf.map (homOfLE hUV).op =
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
            str.appLE ⊤ V (le_preimage_top str V) := by
        rw [Category.assoc, ← h]
      exact (congrArg (fun f : CommRingCat.of K ⟶ Γ(S, V) => f c) h') }

omit [TopologicalSpace K] in
lemma chartEquiv_restrict_eq {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K))
    {U V : S.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : V ≤ U)
    (x : KPointOver str) (hxV : x.1 (specFieldPoint K) ∈ V) :
    let _ := chartAlg str U
    let _ := chartAlg str V
    chartEquiv str hU ⟨x, hUV hxV⟩ =
      (chartEquiv str hV ⟨x, hxV⟩).comp (restrictAlgHom str hUV) := by
  let _ := chartAlg str U
  let _ := chartAlg str V
  ext r
  dsimp [chartEquiv, restrictAlgHom]
  have h : S.presheaf.map (homOfLE hUV).op ≫
        x.1.appLE V ⊤ (kPoint_top_le_preimage hxV) =
      x.1.appLE U ⊤ (kPoint_top_le_preimage (hUV hxV)) := by
    rw [Scheme.Hom.map_appLE]
  have h' : S.presheaf.map (homOfLE hUV).op ≫
        (x.1.appLE V ⊤ (kPoint_top_le_preimage hxV) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) =
      x.1.appLE U ⊤ (kPoint_top_le_preimage (hUV hxV)) ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
    rw [← Category.assoc, h]
  exact (congrArg (fun f : Γ(S, U) ⟶ CommRingCat.of K => f r) h').symm

omit [TopologicalSpace K] in
lemma chartEquiv_symm_mem_basicOpen {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K))
    {U : S.Opens} (hU : IsAffineOpen U)
    (φ : let _ := chartAlg str U; Γ(S, U) →ₐ[K] K) (f : Γ(S, U)) :
    ((chartEquiv str hU).symm φ).1.1 (specFieldPoint K) ∈ S.basicOpen f ↔ φ f ≠ 0 := by
  let _ := chartAlg str U
  let x := (chartEquiv str hU).symm φ
  have hmem : x.1.1 (specFieldPoint K) ∈ S.basicOpen f ↔
      specFieldPoint K ∈
        (Spec.map (CommRingCat.ofHom φ.toRingHom)) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ S.basicOpen f) := by
    rfl
  rw [hmem, hU.fromSpec_preimage_basicOpen]
  change PrimeSpectrum.comap φ.toRingHom (specFieldPoint K) ∈
      PrimeSpectrum.basicOpen (R := Γ(S, U)) f ↔ φ f ≠ 0
  rw [PrimeSpectrum.mem_basicOpen]
  have hbot : (specFieldPoint K).asIdeal = ⊥ :=
    ((specFieldPoint K).asIdeal.eq_bot_or_top).resolve_right (specFieldPoint K).isPrime.ne_top
  change φ f ∉ (specFieldPoint K).asIdeal ↔ φ f ≠ 0
  rw [hbot, Ideal.mem_bot]

lemma continuous_chartSymm [IsTopologicalDivisionRing K] [T1Space K] {S : Scheme.{u}}
    (str : S ⟶ Spec (CommRingCat.of K)) {U : S.Opens} (hU : IsAffineOpen U) :
    let _ := chartAlg str U
    @Continuous (Γ(S, U) →ₐ[K] K) (KPointOver str)
      (algHomPadicTopology K Γ(S, U)) (padicTopology str)
      (fun φ => ((chartEquiv str hU).symm φ).1) := by
  let _ := chartAlg str U
  let _ := algHomPadicTopology K Γ(S, U)
  let _ := padicTopology str
  rw [continuous_generateFrom_iff]
  rintro _ ⟨V, hV, W, hW, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro φ₀ hφ₀
  rcases hφ₀ with ⟨hxV, hxW⟩
  let x₀ := ((chartEquiv str hU).symm φ₀).1
  have hxUV : x₀.1 (specFieldPoint K) ∈ U ⊓ V := ⟨((chartEquiv str hU).symm φ₀).2, hxV⟩
  obtain ⟨f, g, hfg, hxD⟩ := exists_basicOpen_le_affine_inter hU hV (x₀.1 (specFieldPoint K)) hxUV
  let D := S.basicOpen f
  have hD : IsAffineOpen D := hU.basicOpen f
  let _ := chartAlg str D
  let _ := chartAlg str V
  let _ : Algebra Γ(S, U) Γ(S, D) := (restrictAlgHom str (S.basicOpen_le f)).toRingHom.toAlgebra
  have _ : IsScalarTower K Γ(S, U) Γ(S, D) :=
    IsScalarTower.of_algebraMap_eq' (restrictAlgHom str (S.basicOpen_le f)).comp_algebraMap.symm
  have hlocD : IsLocalization.Away f Γ(S, D) := hU.isLocalization_of_eq_basicOpen f _ rfl
  let _ := algHomPadicTopology K Γ(S, D)
  let _ := algHomPadicTopology K Γ(S, V)
  let Uf : Set (Γ(S, U) →ₐ[K] K) := { φ | φ f ≠ 0 }
  have hUf_open : IsOpen Uf :=
    (isClosed_singleton.preimage (algHomPadic_continuous_eval f)).isOpen_compl
  let lift : { φ : Γ(S, U) →ₐ[K] K // φ f ≠ 0 } → (Γ(S, D) →ₐ[K] K) := fun φ =>
    { toRingHom := IsLocalization.Away.lift (S := Γ(S, D)) f (isUnit_iff_ne_zero.mpr φ.2)
      commutes' := fun c => by
        rw [IsScalarTower.algebraMap_eq K Γ(S, U) Γ(S, D)]
        change (IsLocalization.Away.lift (S := Γ(S, D)) f (isUnit_iff_ne_zero.mpr φ.2))
          (algebraMap Γ(S, U) Γ(S, D) (algebraMap K Γ(S, U) c)) = c
        rw [IsLocalization.Away.lift_eq]
        exact φ.1.commutes c }
  have hcont_lift : Continuous lift := algHomPadic_continuous_localizationAway_lift f
  let resV : Γ(S, V) →ₐ[K] Γ(S, D) :=
    restrictAlgHom str (le_trans (le_of_eq hfg) (S.basicOpen_le g))
  let Ψ : { φ : Γ(S, U) →ₐ[K] K // φ f ≠ 0 } → (Γ(S, V) →ₐ[K] K) := fun φ =>
    (lift φ).comp resV
  have hcont_Ψ : Continuous Ψ := (algHomPadic_continuous_comp resV).comp hcont_lift
  have hΨ_eq : ∀ φ : { ψ : Γ(S, U) →ₐ[K] K // ψ f ≠ 0 },
      ∃ hmem : ((chartEquiv str hU).symm φ.1).1.1 (specFieldPoint K) ∈ V,
        chartEquiv str hV ⟨((chartEquiv str hU).symm φ.1).1, hmem⟩ = Ψ φ := by
    intro φ
    have hxD' : ((chartEquiv str hU).symm φ.1).1.1 (specFieldPoint K) ∈ D :=
      (chartEquiv_symm_mem_basicOpen str hU φ.1 f).mpr φ.2
    have hxV' : ((chartEquiv str hU).symm φ.1).1.1 (specFieldPoint K) ∈ V :=
      (S.basicOpen_le g) (hfg ▸ hxD')
    refine ⟨hxV', ?_⟩
    have hD_eq : chartEquiv str hD ⟨((chartEquiv str hU).symm φ.1).1, hxD'⟩ = lift φ := by
      have hres := chartEquiv_restrict_eq str hU hD (S.basicOpen_le f)
        ((chartEquiv str hU).symm φ.1).1 hxD'
      have hU_eq : chartEquiv str hU
          ⟨((chartEquiv str hU).symm φ.1).1, (S.basicOpen_le f) hxD'⟩ = φ.1 := by
        simp
      rw [hU_eq] at hres
      ext z
      refine congrArg (fun g : Γ(S, D) →+* K => g z)
        (IsLocalization.ringHom_ext (Submonoid.powers f) ?_)
      ext r
      have hr := congrArg (fun ψ : Γ(S, U) →ₐ[K] K => ψ r) hres
      dsimp [restrictAlgHom, lift] at hr ⊢
      exact hr.symm.trans (IsLocalization.Away.lift_eq (S := Γ(S, D)) f
        (isUnit_iff_ne_zero.mpr φ.2) r).symm
    have hV_eq := chartEquiv_restrict_eq str hV hD
      (le_trans (le_of_eq hfg) (S.basicOpen_le g)) ((chartEquiv str hU).symm φ.1).1 hxD'
    dsimp [Ψ]
    rw [← hD_eq]
    exact hV_eq
  have hφ₀_f : φ₀ ∈ Uf := (chartEquiv_symm_mem_basicOpen str hU φ₀ f).mp hxD
  have hopen_pre : IsOpen ((Subtype.val '' (Ψ ⁻¹' W)) : Set (Γ(S, U) →ₐ[K] K)) :=
    hUf_open.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp (hW.preimage hcont_Ψ)
  refine Filter.mem_of_superset (hopen_pre.mem_nhds ?_) ?_
  · obtain ⟨hxV₀, heq₀⟩ := hΨ_eq ⟨φ₀, hφ₀_f⟩
    exact ⟨⟨φ₀, hφ₀_f⟩, by show Ψ ⟨φ₀, hφ₀_f⟩ ∈ W; rw [← heq₀]; exact hxW, rfl⟩
  · rintro φ ⟨⟨φ', hφ'⟩, hW', rfl⟩
    obtain ⟨hxV', heq'⟩ := hΨ_eq ⟨φ', hφ'⟩
    exact ⟨hxV', heq' ▸ hW'⟩

lemma isOpenEmbedding_chartSymm [IsTopologicalDivisionRing K] [T1Space K] {S : Scheme.{u}}
    (str : S ⟶ Spec (CommRingCat.of K)) {U : S.Opens} (hU : IsAffineOpen U) :
    let _ := chartAlg str U
    @IsOpenEmbedding (Γ(S, U) →ₐ[K] K) (KPointOver str)
      (algHomPadicTopology K Γ(S, U)) (padicTopology str)
      (fun φ => ((chartEquiv str hU).symm φ).1) := by
  let _ := chartAlg str U
  let _ := algHomPadicTopology K Γ(S, U)
  let _ := padicTopology str
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_chartSymm str hU) ?_ ?_
  · intro φ₁ φ₂ h
    apply (chartEquiv str hU).symm.injective
    exact Subtype.ext h
  · intro W hW
    convert isOpen_chartImage str hU W hW
    ext x
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨((chartEquiv str hU).symm φ).2, by simpa using hφ⟩
    · rintro ⟨hx, hW'⟩
      refine ⟨chartEquiv str hU ⟨x, hx⟩, hW', ?_⟩
      simp

lemma continuous_of_chart {Z : Type*} [TopologicalSpace Z] [IsTopologicalDivisionRing K] [T1Space K]
    {S : Scheme.{u}} (str : S ⟶ Spec (CommRingCat.of K)) {U : S.Opens} (hU : IsAffineOpen U)
    {f : Z → KPointOver str} (hfU : ∀ z, (f z).1 (specFieldPoint K) ∈ U)
    (hf : @Continuous Z (let _ := chartAlg str U; Γ(S, U) →ₐ[K] K)
      _ (let _ := chartAlg str U; algHomPadicTopology K Γ(S, U))
      (fun z => chartEquiv str hU ⟨f z, hfU z⟩)) :
    @Continuous Z (KPointOver str) _ (padicTopology str) f := by
  let _ := chartAlg str U
  let _ := algHomPadicTopology K Γ(S, U)
  let _ := padicTopology str
  have heq : f = (fun φ => ((chartEquiv str hU).symm φ).1) ∘
      (fun z => chartEquiv str hU ⟨f z, hfU z⟩) := by
    funext z
    exact congrArg (fun p : { x : KPointOver str // x.1 (specFieldPoint K) ∈ U } => p.1)
      ((chartEquiv str hU).left_inv ⟨f z, hfU z⟩).symm
  rw [heq]
  exact (continuous_chartSymm str hU).comp hf

lemma continuous_chartEval [IsTopologicalDivisionRing K] [T1Space K] {S : Scheme.{u}}
    (str : S ⟶ Spec (CommRingCat.of K)) {U : S.Opens} (hU : IsAffineOpen U) :
    let _ := padicTopology str
    let _ := chartAlg str U
    let _ := algHomPadicTopology K Γ(S, U)
    Continuous (fun x : { x : KPointOver str // x.1 (specFieldPoint K) ∈ U } =>
      chartEquiv str hU x) := by
  let _ := padicTopology str
  let _ := chartAlg str U
  let _ := algHomPadicTopology K Γ(S, U)
  let emb := isOpenEmbedding_chartSymm str hU
  rw [emb.isInducing.continuous_iff]
  change Continuous (fun x : { x : KPointOver str // x.1 (specFieldPoint K) ∈ U } =>
    ((chartEquiv str hU).symm (chartEquiv str hU x)).1)
  have heq : (fun x : { x : KPointOver str // x.1 (specFieldPoint K) ∈ U } =>
      ((chartEquiv str hU).symm (chartEquiv str hU x)).1) = Subtype.val := by
    funext x
    exact congrArg (fun p : { x : KPointOver str // x.1 (specFieldPoint K) ∈ U } => p.1)
      ((chartEquiv str hU).left_inv x)
  rw [heq]
  exact continuous_subtype_val

/-- **Functoriality of the `p`-adic topology on `K`-points** under `K`-morphisms `g : T ⟶ S`. -/
lemma continuous_padicMap [IsTopologicalDivisionRing K] [T1Space K] {T S : Scheme.{u}}
    {tStr : T ⟶ Spec (CommRingCat.of K)} {sStr : S ⟶ Spec (CommRingCat.of K)}
    (g : T ⟶ S) (hg : g ≫ sStr = tStr) :
    @Continuous (KPointOver tStr) (KPointOver sStr)
      (padicTopology tStr) (padicTopology sStr) (KPointOver.map g hg) := by
  let _ := padicTopology tStr
  let _ := padicTopology sStr
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hU, W, hW, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  rcases ht₀ with ⟨ht₀U, ht₀W⟩
  have ht₀_pre : t₀.1 (specFieldPoint K) ∈ g ⁻¹ᵁ U := ht₀U
  obtain ⟨_, ⟨V, hV, rfl⟩, ht₀V, hVU'⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open ht₀_pre (g ⁻¹ᵁ U).isOpen
  have hVU : V ≤ g ⁻¹ᵁ U := hVU'
  let _ := chartAlg sStr U
  let _ := chartAlg tStr V
  let hAlg : Γ(S, U) →ₐ[K] Γ(T, V) :=
    { toRingHom := (g.appLE U V hVU).hom
      commutes' := fun c => by
        have hcomp : sStr.appLE ⊤ U (le_preimage_top sStr U) ≫ g.appLE U V hVU =
            tStr.appLE ⊤ V (le_preimage_top tStr V) := by
          rw [Scheme.Hom.appLE_comp_appLE]
          exact appLE_congr_hom hg _ _
        have hcomp' : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
              sStr.appLE ⊤ U (le_preimage_top sStr U)) ≫ g.appLE U V hVU =
            (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
              tStr.appLE ⊤ V (le_preimage_top tStr V) := by
          rw [Category.assoc, hcomp]
        exact congrArg (fun f : CommRingCat.of K ⟶ Γ(T, V) => f c) hcomp' }
  let _ := algHomPadicTopology K Γ(S, U)
  let _ := algHomPadicTopology K Γ(T, V)
  let W_V : Set (Γ(T, V) →ₐ[K] K) := (fun ψ : Γ(T, V) →ₐ[K] K => ψ.comp hAlg) ⁻¹' W
  have hW_V : IsOpen W_V := hW.preimage (algHomPadic_continuous_comp hAlg)
  have hcompat : ∀ (t : KPointOver tStr) (htV : t.1 (specFieldPoint K) ∈ V),
      ∃ htU : (KPointOver.map g hg t).1 (specFieldPoint K) ∈ U,
        chartEquiv sStr hU ⟨KPointOver.map g hg t, htU⟩ =
          (chartEquiv tStr hV ⟨t, htV⟩).comp hAlg := by
    intro t htV
    have htU : (KPointOver.map g hg t).1 (specFieldPoint K) ∈ U := hVU htV
    refine ⟨htU, ?_⟩
    ext r
    dsimp [chartEquiv, hAlg]
    have hcomp :
        g.appLE U V hVU ≫ t.1.appLE V ⊤ (kPoint_top_le_preimage htV) =
        (t.1 ≫ g).appLE U ⊤ (kPoint_top_le_preimage htU) := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have hcomp' :
        g.appLE U V hVU ≫
          (t.1.appLE V ⊤ (kPoint_top_le_preimage htV) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) =
        (t.1 ≫ g).appLE U ⊤ (kPoint_top_le_preimage htU) ≫
          (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
      rw [← Category.assoc, hcomp]
    exact (congrArg (fun f : Γ(S, U) ⟶ CommRingCat.of K => f r) hcomp').symm
  refine Filter.mem_of_superset ((isOpen_chartImage tStr hV W_V hW_V).mem_nhds ⟨ht₀V, ?_⟩) ?_
  · obtain ⟨ht₀U', heq₀⟩ := hcompat t₀ ht₀V
    change (chartEquiv tStr hV ⟨t₀, ht₀V⟩).comp hAlg ∈ W
    rw [← heq₀]
    exact ht₀W
  · rintro t ⟨htV, hWt⟩
    obtain ⟨htU, heq⟩ := hcompat t htV
    exact ⟨htU, heq ▸ hWt⟩

/-- **Zariski open immersions induce `p`-adic open embeddings on `K`-points.** -/
lemma isOpenEmbedding_of_isOpenImmersion [IsTopologicalDivisionRing K] [T1Space K]
    {U S : Scheme.{u}} {uStr : U ⟶ Spec (CommRingCat.of K)} {sStr : S ⟶ Spec (CommRingCat.of K)}
    (j : U ⟶ S) [IsOpenImmersion j] (hj : j ≫ sStr = uStr) :
    @IsOpenEmbedding (KPointOver uStr) (KPointOver sStr)
      (padicTopology uStr) (padicTopology sStr) (KPointOver.map j hj) := by
  let _ := padicTopology uStr
  let _ := padicTopology sStr
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_padicMap j hj) ?_ ?_
  · intro x₁ x₂ h
    apply Subtype.ext
    rw [← cancel_mono j]
    exact congrArg Subtype.val h
  · intro M hM
    rw [isOpen_iff_mem_nhds]
    rintro s₀ ⟨u₀, hu₀M, rfl⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hu₀V, -⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (u₀.1 (specFieldPoint K)))
        isOpen_univ
    let V' := j ''ᵁ V
    have hV' : IsAffineOpen V' := hV.image_of_isOpenImmersion j
    let _ := chartAlg uStr V
    let _ := chartAlg sStr V'
    let _ := algHomPadicTopology K Γ(U, V)
    let _ := algHomPadicTopology K Γ(S, V')
    let hAlgEquiv : Γ(S, V') ≃ₐ[K] Γ(U, V) :=
      { toRingEquiv := (j.appIso V).commRingCatIsoToRingEquiv
        commutes' := fun c => by
          have hhom : (j.appIso V).hom = j.appLE V' V (j.preimage_image_eq V).ge :=
            j.appIso_hom' V
          have hcomp : sStr.appLE ⊤ V' (le_preimage_top sStr V') ≫ (j.appIso V).hom =
              uStr.appLE ⊤ V (le_preimage_top uStr V) := by
            rw [hhom, Scheme.Hom.appLE_comp_appLE]
            exact appLE_congr_hom hj _ _
          have hcomp' : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
                sStr.appLE ⊤ V' (le_preimage_top sStr V')) ≫ (j.appIso V).hom =
              (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
                uStr.appLE ⊤ V (le_preimage_top uStr V) := by
            rw [Category.assoc, hcomp]
          exact congrArg (fun f : CommRingCat.of K ⟶ Γ(U, V) => f c) hcomp' }
    let φMap : (Γ(U, V) →ₐ[K] K) ≃ₜ (Γ(S, V') →ₐ[K] K) :=
      { toFun := fun ψ => ψ.comp hAlgEquiv.toAlgHom
        invFun := fun φ => φ.comp hAlgEquiv.symm.toAlgHom
        left_inv := fun ψ => by ext r; simp
        right_inv := fun φ => by ext r; simp
        continuous_toFun := algHomPadic_continuous_comp hAlgEquiv.toAlgHom
        continuous_invFun := algHomPadic_continuous_comp hAlgEquiv.symm.toAlgHom }
    let embU := isOpenEmbedding_chartSymm uStr hV
    let M_chart : Set (Γ(U, V) →ₐ[K] K) :=
      (fun φ => ((chartEquiv uStr hV).symm φ).1) ⁻¹' M
    have hM_chart : IsOpen M_chart := hM.preimage embU.continuous
    let N_chart : Set (Γ(S, V') →ₐ[K] K) := φMap.symm ⁻¹' M_chart
    have hN_chart : IsOpen N_chart := hM_chart.preimage φMap.symm.continuous
    have hs₀V' : (KPointOver.map j hj u₀).1 (specFieldPoint K) ∈ V' :=
      ⟨u₀.1 (specFieldPoint K), hu₀V, rfl⟩
    refine Filter.mem_of_superset
      ((isOpen_chartImage sStr hV' N_chart hN_chart).mem_nhds ⟨hs₀V', ?_⟩) ?_
    · have heq : chartEquiv sStr hV' ⟨KPointOver.map j hj u₀, hs₀V'⟩ =
          φMap (chartEquiv uStr hV ⟨u₀, hu₀V⟩) := by
        ext r
        have hhom : ((j.appIso V).commRingCatIsoToRingEquiv : Γ(S, V') →+* Γ(U, V)) =
            (j.appLE V' V (j.preimage_image_eq V).ge).hom := by
          ext s
          exact congrArg (fun f : Γ(S, V') ⟶ Γ(U, V) => f s) (j.appIso_hom' V)
        have hcomp : j.appLE V' V (j.preimage_image_eq V).ge ≫
              u₀.1.appLE V ⊤ (kPoint_top_le_preimage hu₀V) =
            (u₀.1 ≫ j).appLE V' ⊤ (kPoint_top_le_preimage hs₀V') := by
          rw [Scheme.Hom.appLE_comp_appLE]
        have hcomp' : j.appLE V' V (j.preimage_image_eq V).ge ≫
              (u₀.1.appLE V ⊤ (kPoint_top_le_preimage hu₀V) ≫
                (Scheme.ΓSpecIso (CommRingCat.of K)).hom) =
            (u₀.1 ≫ j).appLE V' ⊤ (kPoint_top_le_preimage hs₀V') ≫
              (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
          rw [← Category.assoc, hcomp]
        have h1 : chartEquiv sStr hV' ⟨KPointOver.map j hj u₀, hs₀V'⟩ r =
            ((u₀.1 ≫ j).appLE V' ⊤ (kPoint_top_le_preimage hs₀V') ≫
              (Scheme.ΓSpecIso (CommRingCat.of K)).hom) r := rfl
        have h2 : φMap (chartEquiv uStr hV ⟨u₀, hu₀V⟩) r =
            (j.appLE V' V (j.preimage_image_eq V).ge ≫
              (u₀.1.appLE V ⊤ (kPoint_top_le_preimage hu₀V) ≫
                (Scheme.ΓSpecIso (CommRingCat.of K)).hom)) r := by
          dsimp [φMap, chartEquiv, hAlgEquiv]
          exact congrArg (chartEquiv uStr hV ⟨u₀, hu₀V⟩) (RingHom.congr_fun hhom r)
        rw [h1, h2]
        exact congrArg (fun f : Γ(S, V') ⟶ CommRingCat.of K => f r) hcomp'.symm
      change φMap.symm (chartEquiv sStr hV' ⟨KPointOver.map j hj u₀, hs₀V'⟩) ∈ M_chart
      rw [heq, φMap.symm_apply_apply]
      change ((chartEquiv uStr hV).symm (chartEquiv uStr hV ⟨u₀, hu₀V⟩)).1 ∈ M
      rw [Equiv.symm_apply_apply]
      exact hu₀M
    · rintro s ⟨hsV', hsN⟩
      let u := ((chartEquiv uStr hV).symm (φMap.symm (chartEquiv sStr hV' ⟨s, hsV'⟩))).1
      have huM : u ∈ M := hsN
      refine ⟨u, huM, ?_⟩
      ext1
      have huV : u.1 (specFieldPoint K) ∈ V := ((chartEquiv uStr hV).symm _).2
      have hjuV' : (KPointOver.map j hj u).1 (specFieldPoint K) ∈ V' := ⟨u.1 _, huV, rfl⟩
      have heq_chart : chartEquiv sStr hV' ⟨KPointOver.map j hj u, hjuV'⟩ =
          chartEquiv sStr hV' ⟨s, hsV'⟩ := by
        have hcomp_s : chartEquiv sStr hV' ⟨KPointOver.map j hj u, hjuV'⟩ =
            φMap (chartEquiv uStr hV ⟨u, huV⟩) := by
          ext r
          have hhom : ((j.appIso V).commRingCatIsoToRingEquiv : Γ(S, V') →+* Γ(U, V)) =
              (j.appLE V' V (j.preimage_image_eq V).ge).hom := by
            ext s'
            exact congrArg (fun f : Γ(S, V') ⟶ Γ(U, V) => f s') (j.appIso_hom' V)
          have hcomp : j.appLE V' V (j.preimage_image_eq V).ge ≫
                u.1.appLE V ⊤ (kPoint_top_le_preimage huV) =
              (u.1 ≫ j).appLE V' ⊤ (kPoint_top_le_preimage hjuV') := by
            rw [Scheme.Hom.appLE_comp_appLE]
          have hcomp' : j.appLE V' V (j.preimage_image_eq V).ge ≫
                (u.1.appLE V ⊤ (kPoint_top_le_preimage huV) ≫
                  (Scheme.ΓSpecIso (CommRingCat.of K)).hom) =
              (u.1 ≫ j).appLE V' ⊤ (kPoint_top_le_preimage hjuV') ≫
                (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
            rw [← Category.assoc, hcomp]
          have h1 : chartEquiv sStr hV' ⟨KPointOver.map j hj u, hjuV'⟩ r =
              ((u.1 ≫ j).appLE V' ⊤ (kPoint_top_le_preimage hjuV') ≫
                (Scheme.ΓSpecIso (CommRingCat.of K)).hom) r := rfl
          have h2 : φMap (chartEquiv uStr hV ⟨u, huV⟩) r =
              (j.appLE V' V (j.preimage_image_eq V).ge ≫
                (u.1.appLE V ⊤ (kPoint_top_le_preimage huV) ≫
                  (Scheme.ΓSpecIso (CommRingCat.of K)).hom)) r := by
            dsimp [φMap, chartEquiv, hAlgEquiv]
            exact congrArg (chartEquiv uStr hV ⟨u, huV⟩) (RingHom.congr_fun hhom r)
          rw [h1, h2]
          exact congrArg (fun f : Γ(S, V') ⟶ CommRingCat.of K => f r) hcomp'.symm
        rw [hcomp_s]
        have hu_eq : chartEquiv uStr hV ⟨u, huV⟩ =
            φMap.symm (chartEquiv sStr hV' ⟨s, hsV'⟩) := by
          simp [u]
        rw [hu_eq, φMap.apply_symm_apply]
      exact congrArg (fun y => y.1.1) ((chartEquiv sStr hV').injective heq_chart)

end WithTopology

end GlobalTopology

/-! ### Affine space `𝔸ⁿ_K(K) ≃ₜ Kⁿ` and Zariski-open density -/

section AffineSpaceTopology

variable (K : Type u) [Field K]

/-- Global sections of `𝔸(ULift.{u} (Fin n); Spec K)` are generated over `K` by the standard
coordinates. -/
lemma adjoin_affineSpace_coord_eq_top (n : ℕ) :
    let str := (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))
    let _ := chartAlg str ⊤
    Algebra.adjoin K (Set.range (fun i : Fin n =>
      AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i))) = ⊤ := by
  let str := (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))
  let _ := chartAlg str ⊤
  let eIso := AffineSpace.isoOfIsAffine (ULift.{u} (Fin n)) (Spec (CommRingCat.of K))
  let φ : CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) Γ(Spec (CommRingCat.of K), ⊤)) ⟶
      Γ(𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)), ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (str.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of K))))
  have heq_φ : φ = (Scheme.ΓSpecIso _).inv ≫ eIso.hom.appTop := by
    rw [AffineSpace.isoOfIsAffine_hom_appTop, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hiso_app : IsIso eIso.hom.appTop :=
    ⟨⟨eIso.inv.appTop,
      by rw [← Scheme.Hom.comp_appTop, eIso.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, eIso.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩
  have hiso_φ : IsIso φ := by
    rw [heq_φ]
    infer_instance
  have hsurj : Function.Surjective φ.hom := (ConcreteCategory.bijective_of_isIso φ).2
  rw [_root_.eq_top_iff]
  intro r _
  obtain ⟨P, rfl⟩ := hsurj r
  change MvPolynomial.eval₂ (str.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of K))) P ∈
    Algebra.adjoin K (Set.range (fun i : Fin n =>
      AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i)))
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    have ha : (str.appTop).hom a = algebraMap K Γ(𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)), ⊤)
        ((Scheme.ΓSpecIso (CommRingCat.of K)).hom a) := by
      have htop : str.appLE ⊤ ⊤ (le_preimage_top str ⊤) = str.appTop :=
        appLE_top_top_eq str (le_preimage_top str ⊤)
      have hid : ((Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ str.appTop)) a =
          str.appTop a := by
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [← hid]
      simp [chartAlg_algebraMap, htop]
    rw [ha]
    exact algebraMap_mem _ _
  | add p q hp hq =>
    simpa [map_add] using Subalgebra.add_mem _ (hp trivial) (hq trivial)
  | mul_X p i hp =>
    simpa [map_mul] using Subalgebra.mul_mem _ (hp trivial)
      (Algebra.subset_adjoin ⟨i.down, rfl⟩)

/-- Homeomorphism identifying `𝔸ⁿ_K(K)` with `Fin n → K`. -/
def homeomorph_affineSpace [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [T1Space K] (n : ℕ) :
    let str := (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))
    let _ := padicTopology str
    KPointOver str ≃ₜ (Fin n → K) := by
  let str := (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))
  let _ := padicTopology str
  let htop : IsAffineOpen (⊤ : (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K))).Opens) :=
    isAffineOpen_top _
  let _ := chartAlg str ⊤
  let _ := algHomPadicTopology K Γ(𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)), ⊤)
  let toFun : KPointOver str → (Fin n → K) := fun x i =>
    chartEquiv str htop ⟨x, trivial⟩ (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i))
  let invFun : (Fin n → K) → KPointOver str := fun v =>
    ⟨AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of K)))
        (fun i => (Scheme.ΓSpecIso (CommRingCat.of K)).inv (v i.down)),
      AffineSpace.homOfVector_over _ _⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    apply AffineSpace.hom_ext
    · rw [AffineSpace.homOfVector_over]
      exact x.2.symm
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
      have hchart : toFun x i.down = (x.1.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) ≫
          (Scheme.ΓSpecIso (CommRingCat.of K)).hom)
          (AffineSpace.coord (Spec (CommRingCat.of K)) i) := rfl
      rw [hchart, appLE_top_top_eq x.1 (kPoint_top_le_preimage trivial), CommRingCat.comp_apply]
      change ((Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫
          (Scheme.ΓSpecIso (CommRingCat.of K)).inv)
          (x.1.appTop (AffineSpace.coord (Spec (CommRingCat.of K)) i)) =
        x.1.appTop (AffineSpace.coord (Spec (CommRingCat.of K)) i)
      rw [(Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id, CommRingCat.id_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro v
    ext i
    dsimp [toFun, invFun, chartEquiv]
    let g := AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of K)))
      (fun j : ULift.{u} (Fin n) => (Scheme.ΓSpecIso (CommRingCat.of K)).inv (v j.down))
    have happ : g.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) = g.appTop :=
      appLE_top_top_eq g _
    change (g.appLE ⊤ ⊤ (kPoint_top_le_preimage trivial) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom)
        (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i)) = v i
    rw [happ, CommRingCat.comp_apply]
    have hcoord : g.appTop (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i)) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv (v i) :=
      AffineSpace.homOfVector_appTop_coord _ _ (ULift.up i)
    rw [hcoord]
    exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f (v i))
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
  have hcont_to : Continuous toFun := by
    have heq : toFun = (fun φ : Γ(𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)), ⊤) →ₐ[K] K =>
        fun i => φ (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i))) ∘
        (fun x => chartEquiv str htop ⟨x, trivial⟩) := rfl
    rw [heq]
    refine Continuous.comp ?_ ?_
    · exact (algHomPadic_isEmbedding_of_adjoin_eq_top _
        (adjoin_affineSpace_coord_eq_top K n)).continuous
    · exact (continuous_chartEval str htop).comp (Continuous.subtype_mk continuous_id _)
  have hcont_inv : Continuous invFun := by
    refine continuous_of_chart str htop (fun _ => trivial) ?_
    let emb := algHomPadic_isEmbedding_of_adjoin_eq_top _
      (adjoin_affineSpace_coord_eq_top K n)
    rw [emb.continuous_iff]
    change Continuous (toFun ∘ invFun)
    rw [Function.RightInverse.id hright]
    exact continuous_id
  exact ⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩

/-- **Density of Zariski opens in `𝔸ⁿ_K(K)`**: for any nonzero polynomial
`P : MvPolynomial (Fin n) K`, its nonvanishing locus `{ v : Fin n → K | MvPolynomial.eval v P ≠ 0 }`
is dense in `Fin n → K` whenever `K` is a `NontriviallyNormedField`. -/
theorem dense_nonvanishing_mvPolynomial {K : Type*} [NontriviallyNormedField K] :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) K), P ≠ 0 →
      Dense { v : Fin n → K | MvPolynomial.eval v P ≠ 0 }
  | 0, P, hP => by
    have hC : P = MvPolynomial.C (MvPolynomial.eval (fun _ : Fin 0 => (0 : K)) P) := by
      have hsymm := ((MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm_apply_apply P).symm
      rw [MvPolynomial.isEmptyAlgEquiv_symm_apply] at hsymm
      have heq : MvPolynomial.isEmptyAlgEquiv K (Fin 0) P =
          MvPolynomial.eval (fun _ : Fin 0 => (0 : K)) P := by
        have hcomp : (MvPolynomial.eval (fun _ : Fin 0 => (0 : K)) : MvPolynomial (Fin 0) K →+* K) =
            (MvPolynomial.isEmptyRingEquiv K (Fin 0)).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp
          · intro i; exact i.elim0
        change (MvPolynomial.isEmptyRingEquiv K (Fin 0)) P = _
        exact (RingHom.congr_fun hcomp P).symm
      rw [← heq]
      exact hsymm
    have hconst : MvPolynomial.eval (fun _ : Fin 0 => (0 : K)) P ≠ 0 := by
      intro h0
      apply hP
      rw [hC, h0, map_zero]
    have huniv : { v : Fin 0 → K | MvPolynomial.eval v P ≠ 0 } = Set.univ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [Subsingleton.elim v 0]
      exact hconst
    rw [huniv]
    exact dense_univ
  | n + 1, P, hP => by
    classical
    rw [Metric.dense_iff]
    intro v₀ r hr
    let eqv := MvPolynomial.finSuccEquiv K n
    let Q := eqv P
    have hQ : Q ≠ 0 := fun h0 => hP (eqv.injective (by simpa [Q] using h0))
    let c := Q.leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have ih := dense_nonvanishing_mvPolynomial n c hc
    rw [Metric.dense_iff] at ih
    obtain ⟨w, hw_ball, hw_ne⟩ := ih (Fin.tail v₀) r hr
    let Q₀ : Polynomial K := Q.map (MvPolynomial.eval w)
    have hQ₀ : Q₀ ≠ 0 := by
      intro h0
      apply hw_ne
      have hcoeff := congrArg (fun f : Polynomial K => f.coeff Q.natDegree) h0
      simpa [Q₀, Polynomial.coeff_map, Polynomial.coeff_natDegree, c] using hcoeff
    obtain ⟨z, hz⟩ := NormedField.exists_one_lt_norm K
    have hz0 : z ≠ 0 := by
      intro h0; subst h0; norm_num at hz
    have hzinv_pos : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hz0)
    have hzinv_lt : ‖z⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hz
    have htend : Tendsto (fun m : ℕ => ‖z⁻¹ ^ m‖) atTop (𝓝 0) := by
      simp_rw [norm_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hzinv_pos.le hzinv_lt
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend) r hr
    have hm_le : ∀ k ≥ m, ‖z⁻¹ ^ k‖ < r := fun k hk => by
      have := hm k hk
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
    have hinj : Function.Injective (fun k : ℕ => v₀ 0 + z⁻¹ ^ (m + k)) := by
      intro k₁ k₂ h
      have hpow : ‖z⁻¹‖ ^ (m + k₁) = ‖z⁻¹‖ ^ (m + k₂) := by
        rw [← norm_pow, ← norm_pow]
        congr 1
        exact add_left_cancel h
      have hstrict : StrictAnti (fun i : ℕ => ‖z⁻¹‖ ^ i) :=
        fun a b hab => pow_lt_pow_right_of_lt_one₀ hzinv_pos hzinv_lt hab
      have heq_m := hstrict.injective hpow
      omega
    have hinf : (Set.range (fun k : ℕ => v₀ 0 + z⁻¹ ^ (m + k))).Infinite :=
      Set.infinite_range_of_injective hinj
    obtain ⟨y, ⟨k, rfl⟩, hy_nmem⟩ :=
      (hinf.sdiff (Q₀.roots.toFinset.finite_toSet)).nonempty
    have hy_ne : Q₀.eval (v₀ 0 + z⁻¹ ^ (m + k)) ≠ 0 := by
      intro h0
      exact hy_nmem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₀).mpr h0))
    refine ⟨Fin.cons (v₀ 0 + z⁻¹ ^ (m + k)) w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, dist_eq_norm, add_sub_cancel_left]
        exact hm_le (m + k) (Nat.le_add_right m k)
      · exact (dist_pi_lt_iff hr).mp hw_ball j
    · show MvPolynomial.eval (Fin.cons (v₀ 0 + z⁻¹ ^ (m + k)) w) P ≠ 0
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      simpa [Q, Q₀] using hy_ne

/-- **Density of nonempty Zariski opens in `𝔸ⁿ_K(K)`**. -/
theorem dense_zariskiOpen_affineSpace {K : Type u} [NontriviallyNormedField K] (n : ℕ)
    (U : (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K))).Opens)
    (hU : (U : Set (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)))).Nonempty) :
    let str := (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))
    let _ := padicTopology str
    Dense { x : KPointOver str | x.1 (specFieldPoint K) ∈ U } := by
  let str := (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))
  let _ := padicTopology str
  let htop : IsAffineOpen (⊤ : (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K))).Opens) :=
    isAffineOpen_top _
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨r, hrU, hu₀r⟩ := htop.exists_basicOpen_le ⟨u₀, hu₀⟩ trivial
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, Scheme.basicOpen_zero] at hu₀r
    exact hu₀r
  let φ : CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) Γ(Spec (CommRingCat.of K), ⊤)) ⟶
      Γ(𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)), ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (str.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of K))))
  let eIso := AffineSpace.isoOfIsAffine (ULift.{u} (Fin n)) (Spec (CommRingCat.of K))
  have heq_φ : φ = (Scheme.ΓSpecIso _).inv ≫ eIso.hom.appTop := by
    rw [AffineSpace.isoOfIsAffine_hom_appTop, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hiso_app : IsIso eIso.hom.appTop :=
    ⟨⟨eIso.inv.appTop,
      by rw [← Scheme.Hom.comp_appTop, eIso.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, eIso.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩
  have hiso_φ : IsIso φ := by
    rw [heq_φ]
    infer_instance
  obtain ⟨P₀, hP₀⟩ := (ConcreteCategory.bijective_of_isIso φ).2 r
  let P₁ : MvPolynomial (ULift.{u} (Fin n)) K :=
    MvPolynomial.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom P₀
  let P : MvPolynomial (Fin n) K := MvPolynomial.rename ULift.down P₁
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hr_ne
    have hP₁_eq : P₁ = 0 :=
      (MvPolynomial.rename_injective ULift.down fun _ _ h => congrArg ULift.up h)
        (by simpa [P] using h0)
    have hP₀_eq : P₀ = 0 := (MvPolynomial.map_injective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom).1)
        (by simpa [P₁] using hP₁_eq)
    rw [← hP₀, hP₀_eq, map_zero]
  have hdense := dense_nonvanishing_mvPolynomial n P hP_ne
  let H := homeomorph_affineSpace K n
  have hsub : H.symm '' { v : Fin n → K | MvPolynomial.eval v P ≠ 0 } ⊆
      { x : KPointOver str | x.1 (specFieldPoint K) ∈ U } := by
    rintro _ ⟨v, hv, rfl⟩
    refine hrU ?_
    have hmem := chartEquiv_symm_mem_basicOpen str htop (chartEquiv str htop ⟨H.symm v, trivial⟩) r
    have hsymm : ((chartEquiv str htop).symm (chartEquiv str htop ⟨H.symm v, trivial⟩)).1.1
        (specFieldPoint K) = (H.symm v).1 (specFieldPoint K) := by
      rw [(chartEquiv str htop).symm_apply_apply]
    rw [hsymm] at hmem
    rw [hmem]
    have heq_chart : chartEquiv str htop ⟨H.symm v, trivial⟩ r = MvPolynomial.eval v P := by
      rw [← hP₀]
      dsimp [φ, P, P₁]
      rw [MvPolynomial.eval_rename, MvPolynomial.eval_map]
      let _ := chartAlg str ⊤
      let ψ : Γ(𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)), ⊤) →+* K :=
        (chartEquiv str htop ⟨H.symm v, trivial⟩).toRingHom
      change ψ (MvPolynomial.eval₂Hom (str.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of K))) P₀) =
        (MvPolynomial.eval₂Hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
          (v ∘ ULift.down)) P₀
      rw [MvPolynomial.map_eval₂Hom]
      refine MvPolynomial.eval₂Hom_congr ?_ ?_ rfl
      · ext a
        change chartEquiv str htop ⟨H.symm v, trivial⟩ (str.appTop a) =
          (Scheme.ΓSpecIso (CommRingCat.of K)).hom a
        have htop' : str.appLE ⊤ ⊤ (le_preimage_top str ⊤) = str.appTop :=
          appLE_top_top_eq str (le_preimage_top str ⊤)
        have h' : str.appTop a = algebraMap K Γ(𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of K)), ⊤)
            ((Scheme.ΓSpecIso (CommRingCat.of K)).hom a) := by
          rw [chartAlg_algebraMap, htop']
          have hid : (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫
              (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ str.appTop = str.appTop := by
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          exact (congrArg (fun f : Γ(Spec (CommRingCat.of K), ⊤) ⟶ _ => f a) hid).symm
        rw [h', AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      · funext i
        have hi : ψ (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
            H (H.symm v) i.down := rfl
        rw [hi, H.apply_symm_apply]
        rfl
    rw [heq_chart]
    exact hv
  exact ((⟨H.symm.isInducing, H.symm.surjective.denseRange⟩ :
    IsDenseInducing H.symm).dense_image.mpr hdense).mono hsub

end AffineSpaceTopology

/-! ### Newton / Banach contraction lifting for polynomials and étale morphisms -/

section NewtonContraction

private lemma sub_mul_sum_pow_eq {R : Type*} [CommRing R] (x y : R) :
    ∀ m : ℕ, (x - y) * ∑ j ∈ Finset.range m, x ^ j * y ^ (m - 1 - j) = x ^ m - y ^ m
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := sub_mul_sum_pow_eq x y (m + 1)
    rw [Finset.sum_range_succ]
    simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, mul_one]
    have hpow : ∀ j ∈ Finset.range (m + 1), x ^ j * y ^ (m + 1 - j) =
        y * (x ^ j * y ^ (m - j)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]
      ring
    have hsum_y : ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m + 1 - j) =
        y * ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hpow
    rw [hsum_y]
    calc
      (x - y) * (y * ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j) + x ^ (m + 1))
          = y * ((x - y) * ∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j)) +
              (x - y) * x ^ (m + 1) := by ring
      _ = y * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * x ^ (m + 1) := by
            simpa [Nat.succ_sub_one] using congrArg (fun t => y * t + (x - y) * x ^ (m + 1)) ih
      _ = x ^ (m + 2) - y ^ (m + 2) := by ring

private lemma continuous_sum_range_f {B R : Type*} [TopologicalSpace B] [TopologicalSpace R]
    [AddCommMonoid R] [ContinuousAdd R] (n : ℕ) (f : ℕ → B → R)
    (hf : ∀ j, Continuous (f j)) :
    Continuous (fun b : B => ∑ j ∈ Finset.range n, f j b) := by
  induction n with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf k)

noncomputable def polyFromCoeff {K : Type*} [CommRing K] (d : ℕ)
    (c : Fin (d + 1) → K) : Polynomial K :=
  ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

lemma polyFromCoeff_eq_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : Polynomial R) :
    polyFromCoeff p.natDegree (fun i => φ (p.coeff i)) = p.map φ := by
  ext k
  simp only [polyFromCoeff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [Polynomial.coeff_map]
    · intro b _ hne
      have hne' : k ≠ (b : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
        map_zero]
    · intro b _
      have hne : k ≠ (b : ℕ) := by have := b.isLt; omega
      simp [hne]

/-- **Uniform Newton/Banach contraction lemma** for a continuous family of degree-bounded
polynomials over a complete normed field `K`. -/
theorem newton_contraction_poly {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    {B : Type*} [TopologicalSpace B] (b₀ : B) (d : ℕ) (c : Fin (d + 1) → B → K)
    (hc : ∀ i, Continuous (c i)) (x₀ : K)
    (hroot : (polyFromCoeff d (fun i => c i b₀)).eval x₀ = 0)
    (hderiv : (polyFromCoeff d (fun i => c i b₀)).derivative.eval x₀ ≠ 0) :
    ∃ (W : Set B), IsOpen W ∧ b₀ ∈ W ∧
      ∃ σ : W → K, Continuous σ ∧ (∀ hb₀ : b₀ ∈ W, σ ⟨b₀, hb₀⟩ = x₀) ∧
        ∀ w : W, (polyFromCoeff d (fun i => c i w.1)).eval (σ w) = 0 := by
  classical
  let P : B → Polynomial K := fun b => polyFromCoeff d (fun i => c i b)
  set a : K := (P b₀).derivative.eval x₀
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr hderiv
  let Q : B → K → K → K := fun b x y =>
    ∑ i : Fin (d + 1), c i b * ∑ j ∈ Finset.range (i : ℕ), x ^ j * y ^ ((i : ℕ) - 1 - j)
  have hQ_cont : Continuous (fun p : B × K × K => Q p.1 p.2.1 p.2.2) := by
    refine continuous_finsetSum Finset.univ fun i _ => Continuous.mul
      ((hc i).comp continuous_fst) ?_
    exact continuous_sum_range_f (i : ℕ)
      (fun j (p : B × K × K) => p.2.1 ^ j * p.2.2 ^ ((i : ℕ) - 1 - j))
      fun j => Continuous.mul ((continuous_fst.comp continuous_snd).pow j)
        ((continuous_snd.comp continuous_snd).pow ((i : ℕ) - 1 - j))
  have hPQ : ∀ b x y, (P b).eval x - (P b).eval y = (x - y) * Q b x y := by
    intro b x y
    dsimp [P, polyFromCoeff, Q]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      c i b * x ^ (i : ℕ) - c i b * y ^ (i : ℕ) = c i b * (x ^ (i : ℕ) - y ^ (i : ℕ)) := by ring
      _ = c i b * ((x - y) * ∑ j ∈ Finset.range (i : ℕ), x ^ j * y ^ ((i : ℕ) - 1 - j)) := by
            rw [sub_mul_sum_pow_eq]
      _ = (x - y) * (c i b * ∑ j ∈ Finset.range (i : ℕ), x ^ j * y ^ ((i : ℕ) - 1 - j)) := by ring
  have hQ_diag : Q b₀ x₀ x₀ = a := by
    dsimp [a, P, polyFromCoeff, Q]
    simp only [Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
    · simp [hi0]
    · have hsum : (∑ j ∈ Finset.range (i : ℕ), x₀ ^ j * x₀ ^ ((i : ℕ) - 1 - j)) =
          ((i : ℕ) : K) * x₀ ^ ((i : ℕ) - 1) := by
        calc
          ∑ j ∈ Finset.range (i : ℕ), x₀ ^ j * x₀ ^ ((i : ℕ) - 1 - j)
              = ∑ j ∈ Finset.range (i : ℕ), x₀ ^ ((i : ℕ) - 1) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Finset.mem_range] at hj
                rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt hj)]
          _ = ((i : ℕ) : K) * x₀ ^ ((i : ℕ) - 1) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      simp [mul_assoc]
  have hcont_norm : Continuous (fun p : B × K × K => ‖a - Q p.1 p.2.1 p.2.2‖ / ‖a‖) :=
    (Continuous.norm (continuous_const.sub hQ_cont)).div_const _
  have hval0 : ‖a - Q b₀ x₀ x₀‖ / ‖a‖ = 0 := by simp [hQ_diag]
  have hmem0 : (fun p : B × K × K => ‖a - Q p.1 p.2.1 p.2.2‖ / ‖a‖) ⁻¹'
      Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (b₀, (x₀, x₀)) :=
    (isOpen_Iio.preimage hcont_norm).mem_nhds
      (by change ‖a - Q b₀ x₀ x₀‖ / ‖a‖ < 1 / 2; rw [hval0]; norm_num)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem0
  rcases hmem0 with ⟨W₁, hW₁, UV, hUV, hsub₁⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hUV
  rcases hUV with ⟨U₁, hU₁, U₂, hU₂, hsub₂⟩
  obtain ⟨W₁', hW₁'_sub, hW₁'_open, hb₀W₁'⟩ := mem_nhds_iff.mp hW₁
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  set δ₀ : ℝ := δ / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < δ := half_lt_self hδ_pos
  have hclosed_sub : Metric.closedBall x₀ δ₀ ⊆ U₁ ∩ U₂ := fun z hz =>
    hball_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hδ₀_lt)
  have hcontr_bound : ∀ b ∈ W₁', ∀ x ∈ Metric.closedBall x₀ δ₀,
      ∀ y ∈ Metric.closedBall x₀ δ₀, ‖a - Q b x y‖ / ‖a‖ ≤ (1 / 2 : ℝ) := by
    intro b hb x hx y hy
    have hp : (b, (x, y)) ∈ W₁ ×ˢ UV :=
      ⟨hW₁'_sub hb, hsub₂ ⟨(hclosed_sub hx).1, (hclosed_sub hy).2⟩⟩
    exact le_of_lt (hsub₁ hp)
  let T : B → K → K := fun b x => x - (P b).eval x / a
  have hT_cont : Continuous (fun p : B × K => T p.1 p.2) := by
    refine continuous_snd.sub (Continuous.div_const ?_ a)
    dsimp [P, polyFromCoeff]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact continuous_finsetSum Finset.univ fun i _ =>
      Continuous.mul ((hc i).comp continuous_fst) (continuous_snd.pow (i : ℕ))
  have hT_diff : ∀ b x y, T b x - T b y = (x - y) * ((a - Q b x y) / a) := by
    intro b x y
    dsimp [T]
    have hPQ' := hPQ b x y
    calc
      (x - (P b).eval x / a) - (y - (P b).eval y / a)
          = (x - y) - ((P b).eval x - (P b).eval y) / a := by ring
      _ = (x - y) - ((x - y) * Q b x y) / a := by rw [hPQ']
      _ = (x - y) * ((a - Q b x y) / a) := by
            field_simp [hderiv]
  have hT₀_cont : Continuous (fun b : B => ‖T b x₀ - x₀‖) :=
    Continuous.norm ((hT_cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const)
  have hT₀_val : ‖T b₀ x₀ - x₀‖ = 0 := by simp [T, P]; exact Or.inl hroot
  let W₂ : Set B := { b : B | ‖T b x₀ - x₀‖ < δ₀ / 2 }
  have hW₂_open : IsOpen W₂ := isOpen_lt hT₀_cont continuous_const
  have hb₀W₂ : b₀ ∈ W₂ := by
    change ‖T b₀ x₀ - x₀‖ < δ₀ / 2
    rw [hT₀_val]
    positivity
  let W : Set B := W₁' ∩ W₂
  have hW_open : IsOpen W := hW₁'_open.inter hW₂_open
  have hb₀W : b₀ ∈ W := ⟨hb₀W₁', hb₀W₂⟩
  let s : Set K := Metric.closedBall x₀ δ₀
  have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hx₀s : x₀ ∈ s := Metric.mem_closedBall_self hδ₀_pos.le
  have hT_maps : ∀ b ∈ W, Set.MapsTo (T b) s s := by
    intro b hb x hx_mem
    have hx : ‖x - x₀‖ ≤ δ₀ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx_mem
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖T b x - x₀‖ ≤ ‖T b x - T b x₀‖ + ‖T b x₀ - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x - x₀‖ * (‖a - Q b x x₀‖ / ‖a‖) + ‖T b x₀ - x₀‖ := by
            rw [hT_diff b x x₀, norm_mul, norm_div]
      _ ≤ δ₀ * (1 / 2) + δ₀ / 2 := by
            refine add_le_add ?_ (le_of_lt hb.2)
            exact mul_le_mul hx (hcontr_bound b hb.1 x hx_mem x₀ hx₀s) (by positivity) hδ₀_pos.le
      _ = δ₀ := by ring
  have hT_contr : ∀ b (hb : b ∈ W), ContractingWith (1 / 2 : NNReal)
      ((hT_maps b hb).restrict (T b) s s) := by
    intro b hb
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    change dist (T b x) (T b y) ≤ ((1 / 2 : NNReal) : ℝ) * dist x y
    rw [dist_eq_norm, dist_eq_norm, hT_diff b x y, norm_mul, norm_div, mul_comm]
    have hnorm_half : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hnorm_half]
    exact mul_le_mul_of_nonneg_right (hcontr_bound b hb.1 x hx y hy) (norm_nonneg _)
  let σ : W → K := fun w =>
    ContractingWith.efixedPoint' (T w.1) hsc (hT_maps w.1 w.2) (hT_contr w.1 w.2)
      x₀ hx₀s (edist_ne_top _ _)
  have hσ_mem : ∀ w : W, σ w ∈ s := fun w =>
    ContractingWith.efixedPoint_mem' hsc (hT_maps w.1 w.2) (hT_contr w.1 w.2)
      hx₀s (edist_ne_top _ _)
  have hσ_fix : ∀ w : W, T w.1 (σ w) = σ w := fun w =>
    (ContractingWith.efixedPoint_isFixedPt' hsc (hT_maps w.1 w.2) (hT_contr w.1 w.2)
      hx₀s (edist_ne_top _ _)).eq
  have hσ_root : ∀ w : W, (P w.1).eval (σ w) = 0 := by
    intro w
    have h := hσ_fix w
    dsimp [T] at h
    have hdiv : (P w.1).eval (σ w) / a = 0 := by
      have := congrArg (fun t => σ w - t) h
      simpa using this
    exact (div_eq_zero_iff.mp hdiv).resolve_right hderiv
  have hσ_b₀ : ∀ hb₀ : b₀ ∈ W, σ ⟨b₀, hb₀⟩ = x₀ := by
    intro hb₀
    let hf := hT_contr b₀ hb₀
    have _ : Nonempty s := ⟨⟨x₀, hx₀s⟩⟩
    have _ : CompleteSpace s := Metric.isClosed_closedBall.completeSpace_coe
    have hfix₀ : IsFixedPt ((hT_maps b₀ hb₀).restrict (T b₀) s s) ⟨x₀, hx₀s⟩ := by
      ext
      simp [T, P]; exact Or.inl hroot
    have hfix1 : IsFixedPt ((hT_maps b₀ hb₀).restrict (T b₀) s s)
        ⟨σ ⟨b₀, hb₀⟩, hσ_mem ⟨b₀, hb₀⟩⟩ := by
      ext
      exact hσ_fix ⟨b₀, hb₀⟩
    exact congrArg Subtype.val ((hf.fixedPoint_unique hfix1).trans (hf.fixedPoint_unique hfix₀).symm)
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    intro w₁
    have hcont_T : Continuous (fun w : W => T w.1 (σ w₁)) :=
      hT_cont.comp ((continuous_subtype_val).prodMk continuous_const)
    have hlim_T : Tendsto (fun w : W => T w.1 (σ w₁)) (𝓝 w₁) (𝓝 (T w₁.1 (σ w₁))) :=
      hcont_T.continuousAt
    rw [Metric.tendsto_nhds] at hlim_T
    change Tendsto σ (𝓝 w₁) (𝓝 (σ w₁))
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlim_T (ε / 2) (by positivity)] with w hw
    have hfix_w := hσ_fix w
    have hfix_w₁ := hσ_fix w₁
    have hle : dist (σ w) (σ w₁) ≤ (1 / 2 : ℝ) * dist (σ w) (σ w₁) + dist (T w.1 (σ w₁)) (σ w₁) := by
      calc
        dist (σ w) (σ w₁) = dist (T w.1 (σ w)) (σ w₁) := by rw [hfix_w]
        _ ≤ dist (T w.1 (σ w)) (T w.1 (σ w₁)) + dist (T w.1 (σ w₁)) (σ w₁) :=
              dist_triangle _ _ _
        _ ≤ (1 / 2 : ℝ) * dist (σ w) (σ w₁) + dist (T w.1 (σ w₁)) (σ w₁) := by
              refine add_le_add ?_ le_rfl
              rw [dist_eq_norm, dist_eq_norm, hT_diff w.1 (σ w) (σ w₁), norm_mul, norm_div, mul_comm]
              exact mul_le_mul_of_nonneg_right
                (hcontr_bound w.1 w.2.1 (σ w) (hσ_mem w) (σ w₁) (hσ_mem w₁)) (norm_nonneg _)
    have hdist_T : dist (T w.1 (σ w₁)) (σ w₁) < ε / 2 := by
      simpa [hfix_w₁] using hw
    linarith
  exact ⟨W, hW_open, hb₀W, σ, hσ_cont, hσ_b₀, hσ_root⟩

end NewtonContraction

/-! ### Étale local sections in the `p`-adic topology -/

section EtaleLifting

private lemma etale_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) [hf : Etale f]
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V hVU).hom.Etale :=
  HasRingHomProperty.appLE (@Etale) f hf ⟨U, hU⟩ ⟨V, hV⟩ hVU

set_option backward.isDefEq.respectTransparency false in
/-- **Continuous local section of an étale `K`-morphism in the `p`-adic topology**:
if `e : T ⟶ S` is étale over `Spec K` (`[NontriviallyNormedField K] [CompleteSpace K]`),
and `t₀ : T(K)` maps to `s₀ = e(t₀)`, then there exists a `p`-adic open neighborhood `W`
of `s₀` in `S(K)` and a continuous section `σ : W → T(K)` sending `s₀` to `t₀`. -/
theorem exists_section_in_padic_nhds_of_etale {K : Type u}
    [NontriviallyNormedField K] [CompleteSpace K]
    {T S : Scheme.{u}} {tStr : T ⟶ Spec (CommRingCat.of K)} {sStr : S ⟶ Spec (CommRingCat.of K)}
    (e : T ⟶ S) (he : e ≫ sStr = tStr) [Etale e] (t₀ : KPointOver tStr) :
    let _ := padicTopology sStr
    let _ := padicTopology tStr
    let s₀ := KPointOver.map e he t₀
    ∃ (W : Set (KPointOver sStr)), IsOpen W ∧ s₀ ∈ W ∧
      ∃ σ : W → KPointOver tStr, Continuous σ ∧ (∀ hs₀ : s₀ ∈ W, σ ⟨s₀, hs₀⟩ = t₀) ∧
        ∀ w : W, KPointOver.map e he (σ w) = w.1 := by
  let _ := padicTopology sStr
  let _ := padicTopology tStr
  let s₀ := KPointOver.map e he t₀
  obtain ⟨_, ⟨U, hU', rfl⟩, hs₀U, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (s₀.1 (specFieldPoint K)))
      isOpen_univ
  have hU : IsAffineOpen U := hU'
  have ht₀_pre : t₀.1 (specFieldPoint K) ∈ e ⁻¹ᵁ U := hs₀U
  obtain ⟨_, ⟨V, hV', rfl⟩, ht₀V, hVU'⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open ht₀_pre (e ⁻¹ᵁ U).isOpen
  have hV : IsAffineOpen V := hV'
  have hVU : V ≤ e ⁻¹ᵁ U := hVU'
  let _ := chartAlg sStr U
  let _ := chartAlg tStr V
  let R := Γ(S, U)
  let A := Γ(T, V)
  let _ : Algebra R A := (e.appLE U V hVU).hom.toAlgebra
  have _ : IsScalarTower K R A := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    ext c
    have hcomp : sStr.appLE ⊤ U (le_preimage_top sStr U) ≫ e.appLE U V hVU =
        tStr.appLE ⊤ V (le_preimage_top tStr V) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr_hom he _ _
    have hcomp' : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          sStr.appLE ⊤ U (le_preimage_top sStr U)) ≫ e.appLE U V hVU =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          tStr.appLE ⊤ V (le_preimage_top tStr V) := by
      rw [Category.assoc, hcomp]
    exact (congrArg (fun f : CommRingCat.of K ⟶ A => f c) hcomp').symm
  have het_RA : Algebra.Etale R A := by
    rw [← RingHom.etale_algebraMap]
    exact etale_appLE e hU hV hVU
  let q : Ideal A := (hV.primeIdealOf ⟨t₀.1 (specFieldPoint K), ht₀V⟩).asIdeal
  have _ : q.IsPrime := (hV.primeIdealOf ⟨t₀.1 (specFieldPoint K), ht₀V⟩).isPrime
  have het_loc1 : Algebra.Etale R (Localization.Away (1 : A)) :=
    Algebra.Etale.of_equiv ((IsLocalization.atUnits A (Submonoid.powers (1 : A))
      (fun _ hx => by
        obtain ⟨m, rfl⟩ := hx
        exact isUnit_one.pow m)).restrictScalars R)
  obtain ⟨g, hgq, hstd_loc⟩ :=
    Algebra.exists_isStandardEtale_of_exists_etale q ⟨(1 : A), q.primeCompl.one_mem, het_loc1⟩
  let V' := T.basicOpen g
  have hV' : IsAffineOpen V' := hV.basicOpen g
  have ht₀V' : t₀.1 (specFieldPoint K) ∈ V' := by
    have hpt : hV.fromSpec (hV.primeIdealOf ⟨t₀.1 (specFieldPoint K), ht₀V⟩) =
        t₀.1 (specFieldPoint K) :=
      hV.fromSpec_primeIdealOf ⟨t₀.1 (specFieldPoint K), ht₀V⟩
    rw [← hpt]
    change hV.primeIdealOf ⟨t₀.1 (specFieldPoint K), ht₀V⟩ ∈ hV.fromSpec ⁻¹ᵁ T.basicOpen g
    rw [hV.fromSpec_preimage_basicOpen]
    exact hgq
  have hV'V : V' ≤ V := T.basicOpen_le g
  have hV'U : V' ≤ e ⁻¹ᵁ U := hV'V.trans hVU
  let _ := chartAlg tStr V'
  let _ : Algebra R Γ(T, V') := (e.appLE U V' hV'U).hom.toAlgebra
  let _ : Algebra A Γ(T, V') := (T.presheaf.map (homOfLE hV'V).op).hom.toAlgebra
  have _ : IsScalarTower K R Γ(T, V') := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    ext c
    have hcomp : sStr.appLE ⊤ U (le_preimage_top sStr U) ≫ e.appLE U V' hV'U =
        tStr.appLE ⊤ V' (le_preimage_top tStr V') := by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr_hom he _ _
    have hcomp' : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          sStr.appLE ⊤ U (le_preimage_top sStr U)) ≫ e.appLE U V' hV'U =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          tStr.appLE ⊤ V' (le_preimage_top tStr V') := by
      rw [Category.assoc, hcomp]
    exact (congrArg (fun f : CommRingCat.of K ⟶ Γ(T, V') => f c) hcomp').symm
  have _ : IsScalarTower R A Γ(T, V') := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    ext r
    have h : e.appLE U V hVU ≫ T.presheaf.map (homOfLE hV'V).op = e.appLE U V' hV'U := by
      rw [Scheme.Hom.appLE_map]
    exact congrArg (fun f : R ⟶ Γ(T, V') => f r) h.symm
  have _ : IsLocalization.Away g Γ(T, V') := hV.isLocalization_of_eq_basicOpen g _ rfl
  have _ : Algebra.IsStandardEtale R Γ(T, V') := by
    let eLoc : Localization.Away g ≃ₐ[R] Γ(T, V') :=
      (IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Γ(T, V')).restrictScalars R
    exact Algebra.IsStandardEtale.of_equiv eLoc
  obtain ⟨⟨pres⟩⟩ := ‹Algebra.IsStandardEtale R Γ(T, V')›
  let P := pres.P
  let equivRing : P.Ring ≃ₐ[R] Γ(T, V') := pres.equivRing.symm
  let φ₀ : R →ₐ[K] K := chartEquiv sStr hU ⟨s₀, hs₀U⟩
  let ψ₀ : Γ(T, V') →ₐ[K] K := chartEquiv tStr hV' ⟨t₀, ht₀V'⟩
  have hψ₀_comp : ∀ r : R, ψ₀ (algebraMap R Γ(T, V') r) = φ₀ r := by
    intro r
    dsimp [φ₀, ψ₀, chartEquiv, s₀]
    have hcomp : e.appLE U V' hV'U ≫ t₀.1.appLE V' ⊤ (kPoint_top_le_preimage ht₀V') =
        (t₀.1 ≫ e).appLE U ⊤ (kPoint_top_le_preimage hs₀U) := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have hcomp' :
        e.appLE U V' hV'U ≫ (t₀.1.appLE V' ⊤ (kPoint_top_le_preimage ht₀V') ≫
          (Scheme.ΓSpecIso (CommRingCat.of K)).hom) =
        (t₀.1 ≫ e).appLE U ⊤ (kPoint_top_le_preimage hs₀U) ≫
          (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
      rw [← Category.assoc, hcomp]
    exact congrArg (fun f : R ⟶ CommRingCat.of K => f r) hcomp'
  let x₀ : K := ψ₀ (equivRing P.X)
  have hP_eval : ∀ (φ : R →ₐ[K] K) (x : K),
      (polyFromCoeff P.f.natDegree (fun i => φ (P.f.coeff i))).eval x =
        (P.f.map φ.toRingHom).eval x := by
    intro φ x
    rw [show (fun i : Fin (P.f.natDegree + 1) => φ (P.f.coeff i)) =
        (fun i : Fin (P.f.natDegree + 1) => φ.toRingHom (P.f.coeff i)) from rfl,
      polyFromCoeff_eq_map φ.toRingHom P.f]
  let _ : Algebra R K := φ₀.toRingHom.toAlgebra
  have hx₀_map : P.HasMap (S := K) x₀ := by
    let ψR : Γ(T, V') →ₐ[R] K :=
      { toRingHom := ψ₀.toRingHom
        commutes' := hψ₀_comp }
    change P.HasMap (S := K) (ψR (equivRing P.X))
    exact (StandardEtalePair.hasMap_X.map equivRing.toAlgHom).map ψR
  have hx₀_root : (P.f.map φ₀.toRingHom).eval x₀ = 0 := by
    have h := hx₀_map.1
    rw [Polynomial.aeval_def, ← Polynomial.eval_map] at h
    exact h
  have hx₀_deriv : (P.f.map φ₀.toRingHom).derivative.eval x₀ ≠ 0 := by
    rw [Polynomial.derivative_map]
    have h := hx₀_map.isUnit_derivative_f.ne_zero
    rw [Polynomial.aeval_def, ← Polynomial.eval_map] at h
    exact h
  let _ := algHomPadicTopology K R
  let _ := algHomPadicTopology K Γ(T, V')
  have hcoeff_cont : ∀ i : Fin (P.f.natDegree + 1),
      Continuous (fun φ : R →ₐ[K] K => φ (P.f.coeff i)) := fun i =>
    algHomPadic_continuous_eval (P.f.coeff i)
  obtain ⟨W_alg, hW_alg_open, hφ₀W, σx, hσx_cont, hσx_b₀, hσx_root⟩ :=
    newton_contraction_poly φ₀ P.f.natDegree (fun i φ => φ (P.f.coeff i)) hcoeff_cont x₀
      (by rw [hP_eval φ₀ x₀]; exact hx₀_root)
      (by
        rw [show (fun i : Fin (P.f.natDegree + 1) => φ₀ (P.f.coeff i)) =
            (fun i : Fin (P.f.natDegree + 1) => φ₀.toRingHom (P.f.coeff i)) from rfl,
          polyFromCoeff_eq_map φ₀.toRingHom P.f]
        exact hx₀_deriv)
  have hg_cont : Continuous (fun w : W_alg => (P.g.map w.1.toRingHom).eval (σx w)) := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    exact continuous_sum_range_f (P.g.natDegree + 1)
      (fun j (w : W_alg) => w.1 (P.g.coeff j) * (σx w) ^ j)
      fun j => Continuous.mul
        ((algHomPadic_continuous_eval (P.g.coeff j)).comp continuous_subtype_val) (hσx_cont.pow j)
  have hg_φ₀ : (P.g.map φ₀.toRingHom).eval (σx ⟨φ₀, hφ₀W⟩) ≠ 0 := by
    rw [hσx_b₀ hφ₀W]
    have h := hx₀_map.2.ne_zero
    rw [Polynomial.aeval_def, ← Polynomial.eval_map] at h
    exact h
  let W'_alg : Set (R →ₐ[K] K) :=
    Subtype.val '' { w : W_alg | (P.g.map w.1.toRingHom).eval (σx w) ≠ 0 }
  have hW'_alg_open : IsOpen W'_alg := by
    refine hW_alg_open.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp ?_
    exact (isClosed_singleton.preimage hg_cont).isOpen_compl
  have hφ₀W' : φ₀ ∈ W'_alg := ⟨⟨φ₀, hφ₀W⟩, hg_φ₀, rfl⟩
  let W : Set (KPointOver sStr) := chartImage sStr hU W'_alg
  have hW_open : IsOpen W := isOpen_chartImage sStr hU W'_alg hW'_alg_open
  have hs₀W : s₀ ∈ W := ⟨hs₀U, hφ₀W'⟩
  let toW_alg : W → { w : W_alg // (P.g.map w.1.toRingHom).eval (σx w) ≠ 0 } := fun w =>
    let φ := chartEquiv sStr hU ⟨w.1, w.2.1⟩
    have hw_mem : ∃ hw1 : φ ∈ W_alg, (P.g.map φ.toRingHom).eval (σx ⟨φ, hw1⟩) ≠ 0 := by
      obtain ⟨⟨φ', hw1⟩, hg', heq⟩ := w.2.2
      have hφ' : φ' = φ := heq
      subst hφ'
      exact ⟨hw1, hg'⟩
    ⟨⟨φ, hw_mem.choose⟩, hw_mem.choose_spec⟩
  let mkHasMap : ∀ w' : { w : W_alg // (P.g.map w.1.toRingHom).eval (σx w) ≠ 0 },
      @StandardEtalePair.HasMap R K _ _ w'.1.1.toRingHom.toAlgebra P (σx w'.1) := fun w' =>
    let _ : Algebra R K := w'.1.1.toRingHom.toAlgebra
    ⟨by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      change (P.f.map w'.1.1.toRingHom).eval (σx w'.1) = 0
      rw [← polyFromCoeff_eq_map w'.1.1.toRingHom P.f]
      exact hσx_root w'.1,
     by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact isUnit_iff_ne_zero.mpr w'.2⟩
  let mkQ : Polynomial (Polynomial R) →+* P.Ring :=
    P.equivPolynomialQuotient.symm.toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {Polynomial.C P.f, Polynomial.X * Polynomial.C P.g - 1}))
  let ψHom : W → P.Ring →+* K := fun w =>
    let w' := toW_alg w
    let _ : Algebra R K := w'.1.1.toRingHom.toAlgebra
    (P.lift (σx w'.1) (mkHasMap w')).toRingHom
  have hψHom_C_C : ∀ (w : W) (r : R),
      ψHom w (mkQ (Polynomial.C (Polynomial.C r))) = (toW_alg w).1.1 r := by
    intro w r
    let w' := toW_alg w
    let _ : Algebra R K := w'.1.1.toRingHom.toAlgebra
    exact (P.lift (σx w'.1) (mkHasMap w')).commutes r
  have hψHom_C_X : ∀ w : W,
      ψHom w (mkQ (Polynomial.C Polynomial.X)) = σx (toW_alg w).1 := by
    intro w
    let w' := toW_alg w
    let _ : Algebra R K := w'.1.1.toRingHom.toAlgebra
    exact P.lift_X (σx w'.1) (mkHasMap w')
  have hψHom_X : ∀ w : W,
      ψHom w (mkQ Polynomial.X) =
        ((P.g.map (toW_alg w).1.1.toRingHom).eval (σx (toW_alg w).1))⁻¹ := by
    intro w
    let w' := toW_alg w
    let _ : Algebra R K := w'.1.1.toRingHom.toAlgebra
    have hmul := congrArg (ψHom w) P.aeval_X_g_mul_mk_X
    rw [map_mul, map_one] at hmul
    have hga : ψHom w (Polynomial.aeval P.X P.g) =
        (P.g.map w'.1.1.toRingHom).eval (σx w'.1) := by
      change (P.lift (σx w'.1) (mkHasMap w')) (Polynomial.aeval P.X P.g) = _
      rw [← Polynomial.aeval_algHom_apply, P.lift_X (σx w'.1) (mkHasMap w'),
        Polynomial.aeval_def, ← Polynomial.eval_map]
      rfl
    rw [hga] at hmul
    change _ * ψHom w (mkQ Polynomial.X) = 1 at hmul
    exact mul_left_cancel₀ w'.2 (hmul.trans (mul_inv_cancel₀ w'.2).symm)
  let ψMap : W → (Γ(T, V') →ₐ[K] K) := fun w =>
    { toRingHom := (ψHom w).comp equivRing.symm.toRingHom
      commutes' := fun c => by
        change ψHom w (equivRing.symm (algebraMap K Γ(T, V') c)) = c
        rw [IsScalarTower.algebraMap_apply K R Γ(T, V')]
        have hsymm : equivRing.symm (algebraMap R Γ(T, V') (algebraMap K R c)) =
            mkQ (Polynomial.C (Polynomial.C (algebraMap K R c))) := by
          rw [equivRing.symm.commutes]
          rfl
        rw [hsymm, hψHom_C_C]
        exact (toW_alg w).1.1.commutes c }
  have htoW_cont : Continuous (fun w : W => (toW_alg w).1) := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun w : W => chartEquiv sStr hU ⟨w.1, w.2.1⟩)
    exact (continuous_chartEval sStr hU).comp (Continuous.subtype_mk continuous_subtype_val
      (fun w => w.2.1))
  have hψ_cont : Continuous ψMap := by
    rw [algHomPadic_continuous_iff]
    intro a
    obtain ⟨Q, hQ⟩ :=
      (P.equivPolynomialQuotient.symm.surjective.comp Ideal.Quotient.mk_surjective)
        (equivRing.symm a)
    have hcont_C : ∀ p : Polynomial R, Continuous (fun w : W =>
        ψHom w (mkQ (Polynomial.C p))) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        have heq : (fun w : W => ψHom w (mkQ (Polynomial.C (p₁ + p₂)))) =
            fun w => ψHom w (mkQ (Polynomial.C p₁)) +
              ψHom w (mkQ (Polynomial.C p₂)) := by
          ext w
          rw [Polynomial.C_add, map_add, map_add]
        rw [heq]
        exact hp₁.add hp₂
      | monomial n r =>
        have heq : (fun w : W =>
            ψHom w (mkQ (Polynomial.C (Polynomial.monomial n r)))) =
            fun w => (toW_alg w).1.1 r * (σx (toW_alg w).1) ^ n := by
          ext w
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
            map_mul, map_pow, map_mul, map_pow, hψHom_C_C, hψHom_C_X]
        rw [heq]
        exact Continuous.mul
          ((algHomPadic_continuous_eval r).comp (continuous_subtype_val.comp htoW_cont))
          ((hσx_cont.comp htoW_cont).pow n)
    have hcont_eval : ∀ Q' : Polynomial (Polynomial R), Continuous (fun w : W =>
        ψHom w (mkQ Q')) := by
      intro Q'
      induction Q' using Polynomial.induction_on' with
      | add Q₁ Q₂ hQ₁ hQ₂ =>
        have heq : (fun w : W => ψHom w (mkQ (Q₁ + Q₂))) =
            fun w => ψHom w (mkQ Q₁) + ψHom w (mkQ Q₂) := by
          ext w
          rw [map_add, map_add]
        rw [heq]
        exact hQ₁.add hQ₂
      | monomial m p =>
        have hY : Continuous (fun w : W =>
            ((P.g.map (toW_alg w).1.1.toRingHom).eval (σx (toW_alg w).1))⁻¹) :=
          (hg_cont.comp htoW_cont |>.inv₀ fun w => (toW_alg w).2)
        have heq : (fun w : W => ψHom w (mkQ (Polynomial.monomial m p))) =
            fun w => ψHom w (mkQ (Polynomial.C p)) *
                (((P.g.map (toW_alg w).1.1.toRingHom).eval (σx (toW_alg w).1))⁻¹) ^ m := by
          ext w
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hψHom_X]
        rw [heq]
        exact (hcont_C p).mul (hY.pow m)
    have hψ_eq : (fun w : W => ψMap w a) =
        fun w : W => ψHom w (mkQ Q) := by
      ext w
      change ψHom w (equivRing.symm a) = _
      rw [← hQ]
      rfl
    rw [hψ_eq]
    exact hcont_eval Q
  let σ : W → KPointOver tStr := fun w => ((chartEquiv tStr hV').symm (ψMap w)).1
  have hσ_cont : Continuous σ := by
    refine continuous_of_chart tStr hV' (fun w => ((chartEquiv tStr hV').symm (ψMap w)).2) ?_
    convert hψ_cont using 1
    ext w r
    exact congrArg (fun f : Γ(T, V') →ₐ[K] K => f r)
      ((chartEquiv tStr hV').apply_symm_apply (ψMap w))
  have hσ_s₀ : ∀ hs : s₀ ∈ W, σ ⟨s₀, hs⟩ = t₀ := by
    intro hs
    have hψ_eq : ψMap ⟨s₀, hs⟩ = ψ₀ := by
      have hto : (toW_alg ⟨s₀, hs⟩).1 = ⟨φ₀, hφ₀W⟩ := rfl
      let _ : Algebra R K := (toW_alg ⟨s₀, hs⟩).1.1.toRingHom.toAlgebra
      let ψR₁ : P.Ring →ₐ[R] K :=
        { toRingHom := ψHom ⟨s₀, hs⟩
          commutes' := fun r => by
            change ψHom ⟨s₀, hs⟩ (algebraMap R P.Ring r) = (toW_alg ⟨s₀, hs⟩).1.1 r
            exact (P.lift (σx (toW_alg ⟨s₀, hs⟩).1) (mkHasMap (toW_alg ⟨s₀, hs⟩))).commutes r }
      let ψR₀ : P.Ring →ₐ[R] K :=
        { toRingHom := ψ₀.toRingHom.comp equivRing.toRingHom
          commutes' := fun r => by
            change ψ₀ (equivRing (algebraMap R P.Ring r)) = (toW_alg ⟨s₀, hs⟩).1.1 r
            rw [equivRing.commutes, hψ₀_comp] }
      have hsame : ψR₁ = ψR₀ := by
        apply P.hom_ext
        have h1 : ψR₁ P.X = σx (toW_alg ⟨s₀, hs⟩).1 := by
          change (P.lift (σx (toW_alg ⟨s₀, hs⟩).1) (mkHasMap (toW_alg ⟨s₀, hs⟩))) P.X = _
          exact P.lift_X (σx (toW_alg ⟨s₀, hs⟩).1) (mkHasMap (toW_alg ⟨s₀, hs⟩))
        have h2 : ψR₀ P.X = x₀ := rfl
        rw [h1, h2, hto, hσx_b₀ hφ₀W]
      ext a
      have ha := congrArg (fun f : P.Ring →ₐ[R] K => f (equivRing.symm a)) hsame
      exact ha.trans (congrArg ψ₀ (equivRing.apply_symm_apply a))
    dsimp [σ]
    rw [hψ_eq]
    exact congrArg (fun p : { x : KPointOver tStr // x.1 (specFieldPoint K) ∈ V' } => p.1)
      ((chartEquiv tStr hV').left_inv ⟨t₀, ht₀V'⟩)
  have hσ_section : ∀ w : W, KPointOver.map e he (σ w) = w.1 := by
    intro w
    let t := σ w
    have htV' : t.1 (specFieldPoint K) ∈ V' := ((chartEquiv tStr hV').symm (ψMap w)).2
    have htu : (KPointOver.map e he t).1 (specFieldPoint K) ∈ U := hV'U htV'
    have heq_chart : chartEquiv sStr hU ⟨KPointOver.map e he t, htu⟩ =
        chartEquiv sStr hU ⟨w.1, w.2.1⟩ := by
      ext r
      have ht_eq : chartEquiv tStr hV' ⟨t, htV'⟩ = ψMap w :=
        (chartEquiv tStr hV').apply_symm_apply (ψMap w)
      have hr : (KPointOver.map e he t).1.appLE U ⊤ (kPoint_top_le_preimage htu) =
          e.appLE U V' hV'U ≫ t.1.appLE V' ⊤ (kPoint_top_le_preimage htV') := by
        rw [Scheme.Hom.appLE_comp_appLE]; rfl
      have hcomp := congrArg (fun f : R ⟶ CommRingCat.of K => f r)
        (by rw [hr, Category.assoc] :
          (KPointOver.map e he t).1.appLE U ⊤ (kPoint_top_le_preimage htu) ≫
            (Scheme.ΓSpecIso (CommRingCat.of K)).hom =
          e.appLE U V' hV'U ≫ (t.1.appLE V' ⊤ (kPoint_top_le_preimage htV') ≫
            (Scheme.ΓSpecIso (CommRingCat.of K)).hom))
      rw [show chartEquiv sStr hU ⟨KPointOver.map e he t, htu⟩ r =
          ((KPointOver.map e he t).1.appLE U ⊤ (kPoint_top_le_preimage htu) ≫
            (Scheme.ΓSpecIso (CommRingCat.of K)).hom) r from rfl, hcomp]
      change (chartEquiv tStr hV' ⟨t, htV'⟩) (algebraMap R Γ(T, V') r) =
        chartEquiv sStr hU ⟨w.1, w.2.1⟩ r
      rw [ht_eq]
      have h1 : ψMap w (algebraMap R Γ(T, V') r) =
          ψHom w (mkQ (Polynomial.C (Polynomial.C r))) := by
        change ψHom w (equivRing.symm (algebraMap R Γ(T, V') r)) = _
        rw [equivRing.symm.commutes]
        rfl
      rw [h1, hψHom_C_C]
    exact congrArg (fun p : { x : KPointOver sStr // x.1 (specFieldPoint K) ∈ U } => p.1)
      ((chartEquiv sStr hU).injective heq_chart)
  exact ⟨W, hW_open, hs₀W, σ, hσ_cont, hσ_s₀, hσ_section⟩

/-- **Curve/family specialization of étale `p`-adic lifting**: over a finite extension `K / ℚ_[p]`,
if `e : T ⟶ S` is étale over `Spec K` and `s₀ : S(K)` lifts to `t₀ : T(K)`, then every point in a
`p`-adic open neighborhood of `s₀` lifts to `T(K)` (with a continuous section). -/
theorem exists_point_in_padic_nhds_of_etale_curve {p : ℕ} [Fact (Nat.Prime p)]
    (K : Type u) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {T S : Scheme.{u}} {tStr : T ⟶ Spec (CommRingCat.of K)} {sStr : S ⟶ Spec (CommRingCat.of K)}
    (e : T ⟶ S) (he : e ≫ sStr = tStr) [Etale e] (t₀ : KPointOver tStr) :
    let _ := padicTopology sStr
    let _ := padicTopology tStr
    let s₀ := KPointOver.map e he t₀
    ∃ (W : Set (KPointOver sStr)), IsOpen W ∧ s₀ ∈ W ∧
      ∀ w ∈ W, ∃ t : KPointOver tStr, KPointOver.map e he t = w := by
  have _ : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  obtain ⟨W, hW_open, hs₀W, σ, _, _, hσ_sec⟩ :=
    exists_section_in_padic_nhds_of_etale e he t₀
  exact ⟨W, hW_open, hs₀W, fun w hw => ⟨σ ⟨w, hw⟩, hσ_sec ⟨w, hw⟩⟩⟩

end EtaleLifting

end Padic

end SimplyBranched
