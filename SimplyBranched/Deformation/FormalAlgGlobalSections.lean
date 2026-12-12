/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgAlgebraSheaf
public import SimplyBranched.Deformation.FormalAlgRelativeSpec
public import SimplyBranched.Deformation.FormalAlgTwistSections
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-!
# Global sections, level transition compatibility, and geometric connectedness for Prop 2.8

This module provides the global-sections and geometric-connectedness infrastructure needed for
Spencer Proposition 2.8:

1. `isIso_appTop_defAt`: by induction on `n`, `(sys.defAt n).C_A.str.appTop` is an isomorphism
   for every `n : ℕ`.
2. `formalModulePullbackIso_compat` and `formalAlgebraLevelHom_comp_u`: compatibility of
   `formalModulePullbackIso` and `formalAlgebraLevelHom` with the transition morphisms
   `u_n : (sys.defAt n).C_A.toScheme ⟶ (sys.defAt (n + 1)).C_A.toScheme`.
3. `isIso_appTop_formalAlgebra`: global sections of `C_inf := relativeSpec (formalAlgebraSheaf ...)`
   over `Spec (PowerSeries k)` satisfy `IsIso str_inf.appTop`.
4. `geometricallyConnected_of_isProper_smooth_isIso_appTop`: deduces `GeometricallyConnected`
   from properness, smoothness, closed-fibre geometric connectedness, and `IsIso str.appTop` via
   flat base change to `LaurentSeries k`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.RelativeSpec Stacks.AffineAlgebraEquivalence
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section TruncPolyExactSequence

variable {k : Type u} [Field k]

private def truncPolyUniformizer (n : ℕ) : TruncPoly k n :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}) Polynomial.X

private theorem truncPolyUniformizer_pow_eq_zero (n : ℕ) :
    (truncPolyUniformizer (k := k) (n + 1)) ^ (n + 2) = 0 := by
  rw [truncPolyUniformizer, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

private theorem mul_truncPolyUniformizer_pow_succ {n : ℕ} (a : TruncPoly k (n + 1)) :
    a * (truncPolyUniformizer (k := k) (n + 1)) ^ (n + 1) =
      algebraMap k (TruncPoly k (n + 1)) (TruncPoly.aug (k := k) (n + 1) a) *
        (truncPolyUniformizer (k := k) (n + 1)) ^ (n + 1) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr (show (p - Polynomial.C (p.eval 0)).coeff 0 = 0 by simp [Polynomial.coeff_zero_eq_eval_zero])
  have hp_eq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 2)}) p =
      algebraMap k (TruncPoly k (n + 1)) (p.eval 0) + truncPolyUniformizer (k := k) (n + 1) *
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 2)}) q := by
    (conv_lhs => rw [eq_add_of_sub_eq' hq, map_add, map_mul]); rfl
  have haug : TruncPoly.aug (k := k) (n + 1) (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 2)}) p) = p.eval 0 := by simp [TruncPoly.aug]
  have hzero : truncPolyUniformizer (k := k) (n + 1) *
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 2)}) q *
      truncPolyUniformizer (k := k) (n + 1) ^ (n + 1) = 0 := by
    have hpow : truncPolyUniformizer (k := k) (n + 1) ^ (n + 1 + 1) = 0 := truncPolyUniformizer_pow_eq_zero n
    rw [mul_right_comm, ← pow_succ', hpow, zero_mul]
  rw [haug, hp_eq, add_mul, hzero, add_zero]

private theorem truncPoly_kernel_linear_seq (n : ℕ) :
    let A' := TruncPoly k (n + 1); let A := TruncPoly k n
    let _ : Algebra A' k := (TruncPoly.aug (k := k) (n + 1)).toRingHom.toAlgebra
    let _ : Algebra A' A := (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom.toAlgebra
    ∃ (μ : k →ₗ[A'] A'), Function.Injective μ ∧ Function.Exact μ (Algebra.linearMap A' A) ∧
      Function.Surjective (Algebra.linearMap A' A) ∧
      (∀ x : A', μ (TruncPoly.aug (k := k) (n + 1) x) = x * (truncPolyUniformizer (k := k) (n + 1)) ^ (n + 1)) := by
  intro A' A algk algA; let t : A' := truncPolyUniformizer (k := k) (n + 1)
  let μ : k →ₗ[A'] A' := {
    toFun := fun c => algebraMap k A' c * t ^ (n + 1)
    map_add' := fun c₁ c₂ => by rw [map_add, add_mul]
    map_smul' := fun r c => by
      dsimp only [RingHom.id_apply]
      have hr : r • c = TruncPoly.aug (k := k) (n + 1) r * c := rfl
      have hsmul : r • (algebraMap k A' c * t ^ (n + 1)) = r * (algebraMap k A' c * t ^ (n + 1)) := rfl
      rw [hr, map_mul, mul_comm (algebraMap k A' (TruncPoly.aug (k := k) (n + 1) r)), mul_assoc, hsmul, mul_left_comm r]
      exact congrArg (algebraMap k A' c * ·) (mul_truncPolyUniformizer_pow_succ r).symm }
  refine ⟨μ, fun c₁ c₂ h => ?_, ?_, TruncPoly.proj_surjective (Nat.le_succ n), fun x => (mul_truncPolyUniformizer_pow_succ x).symm⟩
  · have h' : algebraMap k A' c₁ * t ^ (n + 1) = algebraMap k A' c₂ * t ^ (n + 1) := h
    have hsub : algebraMap k A' (c₁ - c₂) * t ^ (n + 1) = 0 := by rw [map_sub, sub_mul, h', sub_self]
    have hdvd : (Polynomial.X : Polynomial k) ^ (n + 2) ∣ Polynomial.C (c₁ - c₂) * Polynomial.X ^ (n + 1) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
    rw [show (Polynomial.X : Polynomial k) ^ (n + 2) = Polynomial.X * Polynomial.X ^ (n + 1) by ring] at hdvd
    have h0 := Polynomial.X_dvd_iff.mp ((mul_dvd_mul_iff_right (pow_ne_zero (n + 1) Polynomial.X_ne_zero)).mp hdvd)
    simp only [Polynomial.coeff_C_zero] at h0; exact sub_eq_zero.mp h0
  · intro a; change TruncPoly.proj (k := k) (Nat.le_succ n) a = 0 ↔ ∃ c : k, μ c = a
    constructor
    · intro ha; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      refine ⟨q.eval 0, ?_⟩
      change algebraMap k A' (q.eval 0) * t ^ (n + 1) = Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 2)}) (Polynomial.X ^ (n + 1) * q)
      have haug_q : TruncPoly.aug (k := k) (n + 1) (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 2)}) q) = q.eval 0 := by simp [TruncPoly.aug]
      rw [← haug_q, ← mul_truncPolyUniformizer_pow_succ (Ideal.Quotient.mk _ q), mul_comm]
      dsimp only [t, truncPolyUniformizer]; rw [← map_pow, ← map_mul]
    · rintro ⟨c, rfl⟩; change TruncPoly.proj (k := k) (Nat.le_succ n) (algebraMap k A' c * t ^ (n + 1)) = 0
      rw [map_mul, map_pow, show (TruncPoly.proj (k := k) (Nat.le_succ n) t) ^ (n + 1) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), mul_zero]

end TruncPolyExactSequence

section GlobalSectionsFiniteLevel

variable {k : Type u} [Field k] {C D : SmoothCurve k}
variable {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

private theorem isIso_appTop_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : IsIso f.appTop :=
  ⟨⟨(inv f).appTop, by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop],
    by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]⟩⟩

private theorem isIso_appTop_specIso {R S : CommRingCat.{u}} (e : R ≅ S)
    {X Y : Scheme.{u}} (f : X ⟶ Spec R) (g : Y ⟶ Spec S) (eXY : X ≅ Y)
    (hcomm : eXY.hom ≫ g = f ≫ Spec.map e.inv) (hf : IsIso f.appTop) : IsIso g.appTop := by
  have hsq : g.appTop ≫ eXY.hom.appTop = (Spec.map e.inv).appTop ≫ f.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hcomm]
  have _ : IsIso f.appTop := hf
  have _ := isIso_appTop_of_isIso (Spec.map e.inv); have _ := isIso_appTop_of_isIso eXY.hom
  have _ : IsIso (g.appTop ≫ eXY.hom.appTop) := by rw [hsq]; exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right g.appTop eXY.hom.appTop

private theorem isIso_appTop_smoothCurve (C : SmoothCurve k) : IsIso C.str.appTop := by
  have _ : IsProper C.str := C.proper; have _ : Smooth C.str := SmoothOfRelativeDimension.smooth 1 C.str
  have _ : GeometricallyReduced C.str := AlgebraicGeometry.geometricallyReduced_of_smooth C.str
  have _ := (AlgebraicGeometry.isIso_globalSections_iff_geometricallyConnected k C.str).mpr C.geometricallyConnected
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv C.str.appTop

private theorem isIso_appTop_defAt_zero : IsIso ((sys.defAt 0).C_A.str.appTop) := by
  let e_ring : CommRingCat.of (TruncPoly k 0) ≅ CommRingCat.of k := (truncPolyZeroEquivBase k).toCommRingCatIso
  let i₀ : Spec (.of k) ⟶ Spec (.of (TruncPoly k 0)) := reductionPoint (TruncPoly.aug (k := k) 0)
  have hi₀ : i₀ = Spec.map e_ring.hom := rfl
  have _ : IsIso i₀ := by rw [hi₀]; infer_instance
  let p₀ := (sys.defAt 0).C_A.str
  have hpb_iso : IsIso (pullback.snd i₀ p₀) := (IsPullback.of_hasPullback i₀ p₀).isIso_snd_of_isIso
  let e_fib : C.toScheme ≅ (sys.defAt 0).C_A.toScheme := (sys.defAt 0).redIso.symm ≪≫ @asIso _ _ _ _ (pullback.snd i₀ p₀) hpb_iso
  have hcomm : e_fib.hom ≫ p₀ = C.str ≫ Spec.map (e_ring.symm).inv := by
    have hred : (sys.defAt 0).redIso.inv ≫ pullback.fst i₀ p₀ = C.str := (Iso.inv_comp_eq _).mpr (sys.defAt 0).redIso_str.symm
    calc e_fib.hom ≫ p₀
        = (sys.defAt 0).redIso.inv ≫ (pullback.snd i₀ p₀ ≫ p₀) := Category.assoc _ _ _
      _ = (sys.defAt 0).redIso.inv ≫ (pullback.fst i₀ p₀ ≫ i₀) :=
        congrArg ((sys.defAt 0).redIso.inv ≫ ·) (pullback.condition (f := i₀) (g := p₀)).symm
      _ = ((sys.defAt 0).redIso.inv ≫ pullback.fst i₀ p₀) ≫ i₀ := (Category.assoc _ _ _).symm
      _ = C.str ≫ Spec.map (e_ring.symm).inv := by rw [hred, Iso.symm_inv, ← hi₀]
  exact isIso_appTop_specIso e_ring.symm C.str p₀ e_fib hcomm (isIso_appTop_smoothCurve C)

private theorem isPullback_compatIso (n : ℕ) :
    let φ := TruncPoly.proj (k := k) (Nat.le_succ n); let i_n := Spec.map (CommRingCat.ofHom φ.toRingHom)
    let u_n := (sys.compatIso n).inv ≫ pullback.snd i_n (sys.defAt (n + 1)).C_A.str
    IsPullback u_n (sys.defAt n).C_A.str (sys.defAt (n + 1)).C_A.str i_n := by
  intro φ i_n u_n
  have hstr : (sys.compatIso n).hom ≫ (sys.defAt n).C_A.str = pullback.fst i_n (sys.defAt (n + 1)).C_A.str := by
    rw [← (sys.defAt n).cover.over, ← Category.assoc, sys.compatIso_cover n]
    exact ((sys.defAt (n + 1)).baseChange φ (TruncPoly.comp_aug (Nat.le_succ n))).cover.over
  refine IsPullback.of_iso' (IsPullback.of_hasPullback i_n (sys.defAt (n + 1)).C_A.str).flip
    (sys.compatIso n).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by dsimp [u_n, Iso.symm_hom, Iso.refl_hom]; simp only [Category.comp_id]; rfl) ?_ (by simp) (by simp)
  rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]; exact (Iso.inv_comp_eq (sys.compatIso n)).mpr hstr.symm

private theorem isPullback_closedFibre (n : ℕ) :
    let i₀ := reductionPoint (TruncPoly.aug (k := k) n)
    let c_n := (sys.defAt n).redIso.inv ≫ pullback.snd i₀ (sys.defAt n).C_A.str
    IsPullback c_n C.str (sys.defAt n).C_A.str i₀ := by
  intro i₀ c_n
  refine IsPullback.of_iso' (IsPullback.of_hasPullback i₀ (sys.defAt n).C_A.str).flip
    (sys.defAt n).redIso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by dsimp [c_n, Iso.symm_hom, Iso.refl_hom]; simp only [Category.comp_id]; rfl) ?_ (by simp) (by simp)
  rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]; exact (Iso.inv_comp_eq (sys.defAt n).redIso).mpr (sys.defAt n).redIso_str.symm

private theorem bijective_of_exact_four_lemma
    {R₀ R' R B₀ B' B : Type*} [AddCommGroup R₀] [AddCommGroup R'] [AddCommGroup R]
    [AddCommGroup B₀] [AddCommGroup B'] [AddCommGroup B]
    (iR : R₀ →+ R') (pR : R' →+ R) (iB : B₀ →+ B') (pB : B' →+ B) (φ₀ : R₀ →+ B₀) (φ' : R' →+ B') (φ : R →+ B)
    (hsq1 : ∀ x, φ' (iR x) = iB (φ₀ x)) (hsq2 : ∀ x, φ (pR x) = pB (φ' x))
    (hpR_surj : Function.Surjective pR) (hexR : ∀ a, pR a = 0 → ∃ c, iR c = a)
    (hiB_inj : Function.Injective iB) (hexB : ∀ b, pB b = 0 → ∃ u, iB u = b)
    (hφ₀ : Function.Bijective φ₀) (hφ : Function.Bijective φ) : Function.Bijective φ' := by
  refine ⟨fun a₁ a₂ ha => sub_eq_zero.mp ?_, fun s => ?_⟩
  · have hsub : φ' (a₁ - a₂) = 0 := by rw [map_sub, ha, sub_self]
    obtain ⟨c, hc⟩ := hexR (a₁ - a₂) (hφ.1 (by rw [hsq2, hsub, map_zero, map_zero]))
    have hc0 : φ₀ c = 0 := hiB_inj (by rw [← hsq1, hc, hsub, map_zero])
    rw [← hc, hφ₀.1 (hc0.trans (map_zero φ₀).symm), map_zero]
  · obtain ⟨b, hb⟩ := hφ.2 (pB s)
    obtain ⟨a, rfl⟩ := hpR_surj b
    obtain ⟨u, hu⟩ := hexB (s - φ' a) (by rw [map_sub, ← hsq2, hb, sub_self])
    obtain ⟨c, rfl⟩ := hφ₀.2 u
    exact ⟨a + iR c, by rw [map_add, hsq1, hu, add_sub_cancel]⟩

private theorem appLE_eq_of_hom_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V hg := by subst h; rfl

private theorem chart_exact_sequence_of_pullback
    {S₀ S' S C₀ X' X : Scheme.{u}} {i₀ : S₀ ⟶ S'} {i_n : S ⟶ S'} {p_C : C₀ ⟶ S₀} {p' : X' ⟶ S'} {p : X ⟶ S} {c_n : C₀ ⟶ X'} {u_n : X ⟶ X'}
    (hpb_u : IsPullback u_n p p' i_n) (hpb_c : IsPullback c_n p_C p' i₀) [IsAffine S'] [IsAffine S] [IsAffine S₀] [Flat p']
    [Algebra Γ(S', ⊤) Γ(S₀, ⊤)] [Algebra Γ(S', ⊤) Γ(S, ⊤)]
    (halg₀ : algebraMap Γ(S', ⊤) Γ(S₀, ⊤) = i₀.appTop.hom) (halgS : algebraMap Γ(S', ⊤) Γ(S, ⊤) = i_n.appTop.hom)
    (t_pow : Γ(S', ⊤)) (μ_S : Γ(S₀, ⊤) →ₗ[Γ(S', ⊤)] Γ(S', ⊤))
    (hμ_inj : Function.Injective μ_S) (hμ_ex : Function.Exact μ_S (Algebra.linearMap Γ(S', ⊤) Γ(S, ⊤)))
    (hi₀_surj : Function.Surjective (i₀.appTop).hom) (hμ_one : μ_S 1 = t_pow) (V : X'.affineOpens) :
    ∃ (ι_V : Γ(C₀, c_n ⁻¹ᵁ V.1) →+ Γ(X', V.1)), Function.Injective ι_V ∧
      (∀ b : Γ(X', V.1), ι_V ((c_n.appLE V.1 (c_n ⁻¹ᵁ V.1) le_rfl).hom b) = (p'.appLE ⊤ V.1 le_top).hom t_pow * b) ∧
      (∀ u : Γ(C₀, c_n ⁻¹ᵁ V.1), ∃ b : Γ(X', V.1), (c_n.appLE V.1 (c_n ⁻¹ᵁ V.1) le_rfl).hom b = u) ∧
      (∀ b : Γ(X', V.1), (u_n.appLE V.1 (u_n ⁻¹ᵁ V.1) le_rfl).hom b = 0 ↔ ∃ u, ι_V u = b) := by
  let B := Γ(X', V.1); let B_n := Γ(X, u_n ⁻¹ᵁ V.1); let B₀ := Γ(C₀, c_n ⁻¹ᵁ V.1)
  let _ : Algebra Γ(S', ⊤) B := (p'.appLE ⊤ V.1 le_top).hom.toAlgebra
  let _ : Algebra Γ(S, ⊤) B_n := (p.appLE ⊤ (u_n ⁻¹ᵁ V.1) le_top).hom.toAlgebra
  let _ : Algebra B B_n := (u_n.appLE V.1 (u_n ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  let _ : Algebra Γ(S', ⊤) B_n := ((p.appLE ⊤ (u_n ⁻¹ᵁ V.1) le_top).hom.comp i_n.appTop.hom).toAlgebra
  let _ : IsScalarTower Γ(S', ⊤) Γ(S, ⊤) B_n := IsScalarTower.of_algebraMap_eq fun r => by
    change (p.appLE ⊤ (u_n ⁻¹ᵁ V.1) le_top).hom (i_n.appTop.hom r) = (p.appLE ⊤ (u_n ⁻¹ᵁ V.1) le_top).hom (algebraMap Γ(S', ⊤) Γ(S, ⊤) r); rw [halgS]
  let _ : IsScalarTower Γ(S', ⊤) B B_n := IsScalarTower.of_algebraMap_eq fun r => by
    have hw' : p'.appLE ⊤ V.1 le_top ≫ u_n.appLE V.1 (u_n ⁻¹ᵁ V.1) le_rfl = i_n.appLE ⊤ ⊤ le_top ≫ p.appLE ⊤ (u_n ⁻¹ᵁ V.1) le_top :=
      (Scheme.Hom.appLE_comp_appLE u_n p' ⊤ V.1 (u_n ⁻¹ᵁ V.1) le_top le_rfl).trans
        ((appLE_eq_of_hom_eq hpb_u.w ⊤ (u_n ⁻¹ᵁ V.1) _ le_top).trans (Scheme.Hom.appLE_comp_appLE p i_n ⊤ ⊤ (u_n ⁻¹ᵁ V.1) le_top le_top).symm)
    change (p.appLE ⊤ (u_n ⁻¹ᵁ V.1) le_top).hom (i_n.appTop.hom r) = (u_n.appLE V.1 (u_n ⁻¹ᵁ V.1) le_rfl).hom ((p'.appLE ⊤ V.1 le_top).hom r)
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; exact (congrArg (fun f : Γ(S', ⊤) ⟶ B_n => f.hom r) hw').symm
  let _ : Algebra Γ(S₀, ⊤) B₀ := (p_C.appLE ⊤ (c_n ⁻¹ᵁ V.1) le_top).hom.toAlgebra
  let _ : Algebra B B₀ := (c_n.appLE V.1 (c_n ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  let _ : Algebra Γ(S', ⊤) B₀ := ((p_C.appLE ⊤ (c_n ⁻¹ᵁ V.1) le_top).hom.comp i₀.appTop.hom).toAlgebra
  let _ : IsScalarTower Γ(S', ⊤) Γ(S₀, ⊤) B₀ := IsScalarTower.of_algebraMap_eq fun r => by
    change (p_C.appLE ⊤ (c_n ⁻¹ᵁ V.1) le_top).hom (i₀.appTop.hom r) = (p_C.appLE ⊤ (c_n ⁻¹ᵁ V.1) le_top).hom (algebraMap Γ(S', ⊤) Γ(S₀, ⊤) r); rw [halg₀]
  let _ : IsScalarTower Γ(S', ⊤) B B₀ := IsScalarTower.of_algebraMap_eq fun r => by
    have hw' : p'.appLE ⊤ V.1 le_top ≫ c_n.appLE V.1 (c_n ⁻¹ᵁ V.1) le_rfl = i₀.appLE ⊤ ⊤ le_top ≫ p_C.appLE ⊤ (c_n ⁻¹ᵁ V.1) le_top :=
      (Scheme.Hom.appLE_comp_appLE c_n p' ⊤ V.1 (c_n ⁻¹ᵁ V.1) le_top le_rfl).trans
        ((appLE_eq_of_hom_eq hpb_c.w ⊤ (c_n ⁻¹ᵁ V.1) _ le_top).trans (Scheme.Hom.appLE_comp_appLE p_C i₀ ⊤ ⊤ (c_n ⁻¹ᵁ V.1) le_top le_top).symm)
    change (p_C.appLE ⊤ (c_n ⁻¹ᵁ V.1) le_top).hom (i₀.appTop.hom r) = (c_n.appLE V.1 (c_n ⁻¹ᵁ V.1) le_rfl).hom ((p'.appLE ⊤ V.1 le_top).hom r)
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; exact (congrArg (fun f : Γ(S', ⊤) ⟶ B₀ => f.hom r) hw').symm
  have _ : Algebra.IsPushout Γ(S', ⊤) B Γ(S, ⊤) B_n :=
    (Stacks.AlgebraicGeometry.SectionsBaseChange.algebraIsPushout_sections hpb_u V.1 (u_n ⁻¹ᵁ V.1) le_top le_top (by simp)
      (isIso_pushoutSection_of_isAffineOpen hpb_u le_top le_top (by simp) (isAffineOpen_top S') (isAffineOpen_top S) V.2) le_rfl le_top
      (fun x => by rw [halgS]; exact congrArg (·.hom x) (Scheme.Hom.appLE_eq_app i_n (U := ⊤)).symm) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).symm
  have _ : Algebra.IsPushout Γ(S', ⊤) B Γ(S₀, ⊤) B₀ :=
    (Stacks.AlgebraicGeometry.SectionsBaseChange.algebraIsPushout_sections hpb_c V.1 (c_n ⁻¹ᵁ V.1) le_top le_top (by simp)
      (isIso_pushoutSection_of_isAffineOpen hpb_c le_top le_top (by simp) (isAffineOpen_top S') (isAffineOpen_top S₀) V.2) le_rfl le_top
      (fun x => by rw [halg₀]; exact congrArg (·.hom x) (Scheme.Hom.appLE_eq_app i₀ (U := ⊤)).symm) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).symm
  have _ : Module.Flat Γ(S', ⊤) B := RingHom.flat_algebraMap_iff.mp (p'.flat_appLE (isAffineOpen_top S') V.2 le_top)
  let eB₀ := Algebra.IsPushout.equiv Γ(S', ⊤) B Γ(S₀, ⊤) B₀; let eBn := Algebra.IsPushout.equiv Γ(S', ⊤) B Γ(S, ⊤) B_n
  let ridB := Algebra.TensorProduct.rid Γ(S', ⊤) B B
  let ι_V : B₀ →+ B := (ridB.toLinearMap.toAddMonoidHom.comp (μ_S.lTensor B).toAddMonoidHom).comp eB₀.symm.toAddMonoidHom
  refine ⟨ι_V, ridB.injective.comp ((Module.Flat.lTensor_preserves_injective_linearMap μ_S hμ_inj).comp eB₀.symm.injective), fun b => ?_, fun u => ?_, fun b => ?_⟩
  · change ridB (μ_S.lTensor B (eB₀.symm (algebraMap B B₀ b))) = _
    rw [Algebra.IsPushout.equiv_symm_algebraMap_left, LinearMap.lTensor_tmul, hμ_one, Algebra.TensorProduct.rid_tmul]; exact Algebra.smul_def _ _
  · have hi₀_lin : Function.Surjective (Algebra.linearMap Γ(S', ⊤) Γ(S₀, ⊤)) := fun y => let ⟨x, hx⟩ := hi₀_surj y; ⟨x, by rw [Algebra.linearMap_apply, halg₀, hx]⟩
    obtain ⟨t, ht⟩ := LinearMap.lTensor_surjective B hi₀_lin (eB₀.symm u); refine ⟨ridB t, ?_⟩; change algebraMap B B₀ (ridB t) = u
    rw [← eB₀.symm.injective.eq_iff, Algebra.IsPushout.equiv_symm_algebraMap_left, ← ht]
    have hlin : ((TensorProduct.mk Γ(S', ⊤) B Γ(S₀, ⊤)).flip (1 : Γ(S₀, ⊤))).comp (ridB.toLinearMap.restrictScalars Γ(S', ⊤)) =
        (Algebra.linearMap Γ(S', ⊤) Γ(S₀, ⊤)).lTensor B := by
      apply TensorProduct.ext'; intro b a
      change (ridB (b ⊗ₜ[Γ(S', ⊤)] a)) ⊗ₜ[Γ(S', ⊤)] (1 : Γ(S₀, ⊤)) = b ⊗ₜ[Γ(S', ⊤)] algebraMap Γ(S', ⊤) Γ(S₀, ⊤) a
      rw [Algebra.TensorProduct.rid_tmul, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    exact LinearMap.congr_fun hlin t
  · have hcomm_lin : (eBn.toLinearMap.restrictScalars Γ(S', ⊤)).comp ((Algebra.linearMap Γ(S', ⊤) Γ(S, ⊤)).lTensor B) =
        ((Algebra.linearMap B B_n).restrictScalars Γ(S', ⊤)).comp (ridB.toLinearMap.restrictScalars Γ(S', ⊤)) := by
      apply TensorProduct.ext'; intro x r
      change eBn (x ⊗ₜ[Γ(S', ⊤)] algebraMap Γ(S', ⊤) Γ(S, ⊤) r) = algebraMap B B_n (ridB (x ⊗ₜ[Γ(S', ⊤)] r))
      rw [Algebra.TensorProduct.rid_tmul, Algebra.IsPushout.equiv_tmul, Algebra.smul_def, map_mul,
        mul_comm (algebraMap B B_n x), ← IsScalarTower.algebraMap_apply Γ(S', ⊤) Γ(S, ⊤) B_n r, ← IsScalarTower.algebraMap_apply Γ(S', ⊤) B B_n r]
    have hcomm_n (t : B ⊗[Γ(S', ⊤)] Γ(S', ⊤)) : eBn ((Algebra.linearMap Γ(S', ⊤) Γ(S, ⊤)).lTensor B t) = (u_n.appLE V.1 (u_n ⁻¹ᵁ V.1) le_rfl).hom (ridB t) :=
      LinearMap.congr_fun hcomm_lin t
    conv_lhs => rw [← ridB.apply_symm_apply b, ← hcomm_n (ridB.symm b), map_eq_zero_iff eBn eBn.injective]
    have hmem : ((Algebra.linearMap Γ(S', ⊤) Γ(S, ⊤)).lTensor B) (ridB.symm b) = 0 ↔ ∃ y, μ_S.lTensor B y = ridB.symm b :=
      Module.Flat.lTensor_exact B hμ_ex (ridB.symm b)
    exact ⟨fun hk => let ⟨y, hy⟩ := hmem.mp hk; ⟨eB₀ y, by change ridB (μ_S.lTensor B (eB₀.symm (eB₀ y))) = b; rw [eB₀.symm_apply_apply, hy, ridB.apply_symm_apply]⟩,
      fun ⟨u, hu⟩ => hmem.mpr ⟨eB₀.symm u, by rw [← hu]; exact (ridB.symm_apply_apply _).symm⟩⟩

private theorem glue_exact_globalSections_of_charts
    {S₀ S' C₀ X' X : Scheme.{u}} {i₀ : S₀ ⟶ S'} {p_C : C₀ ⟶ S₀} {p' : X' ⟶ S'} {c_n : C₀ ⟶ X'} {u_n : X ⟶ X'} (hpb_c : IsPullback c_n p_C p' i₀)
    (t_pow : Γ(S', ⊤)) (μ_S : Γ(S₀, ⊤) →+ Γ(S', ⊤)) (hμ_map : ∀ c : Γ(S₀, ⊤), ∃ x : Γ(S', ⊤), μ_S c = x * t_pow ∧ i₀.appTop.hom x = c)
    (ι_V : ∀ V : X'.affineOpens, Γ(C₀, c_n ⁻¹ᵁ V.1) →+ Γ(X', V.1)) (hι_inj : ∀ V : X'.affineOpens, Function.Injective (ι_V V))
    (hι_mul : ∀ (V : X'.affineOpens) b, ι_V V ((c_n.appLE V.1 (c_n ⁻¹ᵁ V.1) le_rfl).hom b) = (p'.appLE ⊤ V.1 le_top).hom t_pow * b)
    (hc_surj : ∀ (V : X'.affineOpens) u, ∃ b, (c_n.appLE V.1 (c_n ⁻¹ᵁ V.1) le_rfl).hom b = u)
    (hker_V : ∀ (V : X'.affineOpens) b, (u_n.appLE V.1 (u_n ⁻¹ᵁ V.1) le_rfl).hom b = 0 ↔ ∃ u, ι_V V u = b) :
    ∃ ι_top : Γ(C₀, ⊤) →+ Γ(X', ⊤), Function.Injective ι_top ∧
      (∀ s : Γ(X', ⊤), (u_n.appTop).hom s = 0 → ∃ u, ι_top u = s) ∧ (∀ c : Γ(S₀, ⊤), (p'.appTop).hom (μ_S c) = ι_top ((p_C.appTop).hom c)) := by
  have hcover_X' : (⊤ : X'.Opens) ≤ ⨆ V : X'.affineOpens, V.1 := by rw [iSup_affineOpens_eq_top]
  have hcover_le (O : X'.Opens) : O ≤ ⨆ W : {W : X'.affineOpens // W.1 ≤ O}, W.1.1 := fun x hx =>
    let ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ := X'.isBasis_affineOpens.exists_subset_of_mem_open hx O.2; Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hWO⟩, hxW⟩
  have hcover_c (O : X'.Opens) : c_n ⁻¹ᵁ O ≤ ⨆ W : {W : X'.affineOpens // W.1 ≤ O}, c_n ⁻¹ᵁ W.1.1 := fun z hz =>
    let ⟨W, hzW⟩ := Opens.mem_iSup.mp (c_n.preimage_mono (hcover_le O) hz); Opens.mem_iSup.mpr ⟨W, hzW⟩
  have hcover_c_top : (⊤ : C₀.Opens) ≤ ⨆ V : X'.affineOpens, c_n ⁻¹ᵁ V.1 := fun z _ =>
    let ⟨V, hV⟩ := Opens.mem_iSup.mp (hcover_X' (show c_n z ∈ ⊤ from trivial)); Opens.mem_iSup.mpr ⟨V, hV⟩
  have hι_res {W V : X'.affineOpens} (hWV : W.1 ≤ V.1) (u : Γ(C₀, c_n ⁻¹ᵁ V.1)) :
      (X'.presheaf.map (homOfLE hWV).op).hom (ι_V V u) = ι_V W ((C₀.presheaf.map (homOfLE (c_n.preimage_mono hWV)).op).hom u) := by
    obtain ⟨b, rfl⟩ := hc_surj V u
    have hpt : (X'.presheaf.map (homOfLE hWV).op).hom ((p'.appLE ⊤ V.1 le_top).hom t_pow) = (p'.appLE ⊤ W.1 le_top).hom t_pow := by
      rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map p' le_top (homOfLE hWV).op]
    rw [hι_mul V b, map_mul, hpt, ← hι_mul W ((X'.presheaf.map (homOfLE hWV).op).hom b)]; congr 1
    exact congrArg (fun f : Γ(X', V.1) ⟶ Γ(C₀, c_n ⁻¹ᵁ W.1) => f.hom b)
      ((Scheme.Hom.map_appLE c_n le_rfl (homOfLE hWV).op).trans (Scheme.Hom.appLE_map c_n le_rfl (homOfLE (c_n.preimage_mono hWV)).op).symm)
  have hι_glue (u : Γ(C₀, ⊤)) : ∃! s : Γ(X', ⊤), ∀ V : X'.affineOpens,
      (X'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom s = ι_V V ((C₀.presheaf.map (homOfLE (le_top : c_n ⁻¹ᵁ V.1 ≤ ⊤)).op).hom u) := by
    refine X'.sheaf.existsUnique_gluing' (fun V : X'.affineOpens => V.1) ⊤ (fun V => homOfLE le_top) hcover_X' _
      fun V₁ V₂ => X'.sheaf.eq_of_locally_eq' (fun W : {W : X'.affineOpens // W.1 ≤ V₁.1 ⊓ V₂.1} => W.1.1)
        (V₁.1 ⊓ V₂.1) (fun W => homOfLE W.2) (hcover_le (V₁.1 ⊓ V₂.1)) _ _ fun W => ?_
    have hstep (V : X'.affineOpens) (hmid : V₁.1 ⊓ V₂.1 ⟶ V.1) :
        (X'.presheaf.map (homOfLE W.2).op).hom ((X'.presheaf.map hmid.op).hom (ι_V V ((C₀.presheaf.map (homOfLE (le_top : c_n ⁻¹ᵁ V.1 ≤ ⊤)).op).hom u))) =
        ι_V W.1 ((C₀.presheaf.map (homOfLE (le_top : c_n ⁻¹ᵁ W.1.1 ≤ ⊤)).op).hom u) := by
      rw [← ConcreteCategory.comp_apply, ← X'.presheaf.map_comp, ← op_comp,
        show homOfLE W.2 ≫ hmid = homOfLE (W.2.trans hmid.le) from rfl, hι_res (W.2.trans hmid.le), ← ConcreteCategory.comp_apply, ← C₀.presheaf.map_comp]; rfl
    change (X'.presheaf.map (homOfLE W.2).op).hom ((X'.presheaf.map (Opens.infLELeft V₁.1 V₂.1).op).hom _) =
      (X'.presheaf.map (homOfLE W.2).op).hom ((X'.presheaf.map (Opens.infLERight V₁.1 V₂.1).op).hom _)
    exact (hstep V₁ (Opens.infLELeft V₁.1 V₂.1)).trans (hstep V₂ (Opens.infLERight V₁.1 V₂.1)).symm
  let ι_top : Γ(C₀, ⊤) →+ Γ(X', ⊤) := {
    toFun := fun u => (hι_glue u).choose
    map_zero' := (hι_glue 0).unique (hι_glue 0).choose_spec.1 fun V => by simp [map_zero]
    map_add' := fun u₁ u₂ => (hι_glue (u₁ + u₂)).unique (hι_glue (u₁ + u₂)).choose_spec.1 fun V => by
      rw [map_add, (hι_glue u₁).choose_spec.1, (hι_glue u₂).choose_spec.1, map_add, map_add] }
  have hι_top_apply (w : Γ(C₀, ⊤)) (V : X'.affineOpens) :
      (X'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom (ι_top w) = ι_V V ((C₀.presheaf.map (homOfLE (le_top : c_n ⁻¹ᵁ V.1 ≤ ⊤)).op).hom w) :=
    (hι_glue w).choose_spec.1 V
  refine ⟨ι_top, fun u₁ u₂ hu => ?_, fun s hs => ?_, fun c => ?_⟩
  · refine C₀.sheaf.eq_of_locally_eq' (fun V : X'.affineOpens => c_n ⁻¹ᵁ V.1) ⊤ (fun V => homOfLE le_top) hcover_c_top u₁ u₂ fun V => hι_inj V ?_
    change ι_V V ((C₀.presheaf.map (homOfLE (le_top : c_n ⁻¹ᵁ V.1 ≤ ⊤)).op).hom u₁) = ι_V V ((C₀.presheaf.map (homOfLE (le_top : c_n ⁻¹ᵁ V.1 ≤ ⊤)).op).hom u₂)
    rw [← hι_top_apply u₁ V, ← hι_top_apply u₂ V]; exact congrArg (X'.presheaf.map (homOfLE le_top).op).hom hu
  · choose uV huV using fun V : X'.affineOpens =>
      (hker_V V ((X'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom s)).mp (by
        have hcomm : X'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op ≫ u_n.appLE V.1 (u_n ⁻¹ᵁ V.1) le_rfl =
            u_n.appTop ≫ X.presheaf.map (homOfLE (le_top : u_n ⁻¹ᵁ V.1 ≤ ⊤)).op := by
          dsimp only [Scheme.Hom.appTop]; rw [Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE]
          exact (Scheme.Hom.appLE_map u_n (e := (le_top : ⊤ ≤ u_n ⁻¹ᵁ ⊤)) (homOfLE (le_top : u_n ⁻¹ᵁ V.1 ≤ ⊤)).op).symm
        exact (congrArg (·.hom s) hcomm).trans (by change (X.presheaf.map _).hom (u_n.appTop.hom s) = 0; rw [hs, map_zero]))
    obtain ⟨u, hu, -⟩ := C₀.sheaf.existsUnique_gluing' (fun V : X'.affineOpens => c_n ⁻¹ᵁ V.1) ⊤
      (fun V => homOfLE le_top) hcover_c_top uV fun V₁ V₂ => C₀.sheaf.eq_of_locally_eq'
        (fun W : {W : X'.affineOpens // W.1 ≤ V₁.1 ⊓ V₂.1} => c_n ⁻¹ᵁ W.1.1) (c_n ⁻¹ᵁ V₁.1 ⊓ c_n ⁻¹ᵁ V₂.1)
        (fun W => homOfLE (le_inf (c_n.preimage_mono (W.2.trans inf_le_left)) (c_n.preimage_mono (W.2.trans inf_le_right))))
        (hcover_c (V₁.1 ⊓ V₂.1)) _ _ fun W => hι_inj W.1 (by
          let iW : c_n ⁻¹ᵁ W.1.1 ⟶ c_n ⁻¹ᵁ V₁.1 ⊓ c_n ⁻¹ᵁ V₂.1 := homOfLE (le_inf (c_n.preimage_mono (W.2.trans inf_le_left)) (c_n.preimage_mono (W.2.trans inf_le_right)))
          have hs₂ (V : X'.affineOpens) (hW : W.1.1 ≤ V.1) (hmid : c_n ⁻¹ᵁ V₁.1 ⊓ c_n ⁻¹ᵁ V₂.1 ⟶ c_n ⁻¹ᵁ V.1) :
              ι_V W.1 ((C₀.presheaf.map iW.op).hom ((C₀.presheaf.map hmid.op).hom (uV V))) = (X'.presheaf.map (homOfLE (le_top : W.1.1 ≤ ⊤)).op).hom s := by
            rw [← ConcreteCategory.comp_apply, ← C₀.presheaf.map_comp, ← op_comp,
              show iW ≫ hmid = homOfLE (c_n.preimage_mono hW) from rfl, ← hι_res hW, huV V, ← ConcreteCategory.comp_apply, ← X'.presheaf.map_comp]; rfl
          change ι_V W.1 ((C₀.presheaf.map iW.op).hom ((C₀.presheaf.map (Opens.infLELeft (c_n ⁻¹ᵁ V₁.1) (c_n ⁻¹ᵁ V₂.1)).op).hom (uV V₁))) =
            ι_V W.1 ((C₀.presheaf.map iW.op).hom ((C₀.presheaf.map (Opens.infLERight (c_n ⁻¹ᵁ V₁.1) (c_n ⁻¹ᵁ V₂.1)).op).hom (uV V₂)))
          exact (hs₂ V₁ (W.2.trans inf_le_left) (Opens.infLELeft _ _)).trans (hs₂ V₂ (W.2.trans inf_le_right) (Opens.infLERight _ _)).symm)
    refine ⟨u, X'.sheaf.eq_of_locally_eq' (fun V : X'.affineOpens => V.1) ⊤ (fun V => homOfLE le_top) hcover_X' (ι_top u) s fun V => ?_⟩
    change (X'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom (ι_top u) = _
    rw [hι_top_apply u V, show (C₀.presheaf.map (homOfLE (le_top : c_n ⁻¹ᵁ V.1 ≤ ⊤)).op).hom u = uV V from hu V, huV V]; rfl
  · refine X'.sheaf.eq_of_locally_eq' (fun V : X'.affineOpens => V.1) ⊤ (fun V => homOfLE le_top) hcover_X' _ _ fun V => ?_
    change (X'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom ((p'.appTop).hom (μ_S c)) = (X'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom (ι_top _)
    rw [hι_top_apply _ V]; obtain ⟨x, hc_eq, hx_app⟩ := hμ_map c
    have hpb_p' : (X'.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom ((p'.appTop).hom (μ_S c)) =
        (p'.appLE ⊤ V.1 le_top).hom t_pow * (p'.appLE ⊤ V.1 le_top).hom x := by
      change (p'.appLE ⊤ V.1 le_top).hom (μ_S c) = _; rw [hc_eq, map_mul, mul_comm]
    rw [hpb_p', ← hι_mul V ((p'.appLE ⊤ V.1 le_top).hom x)]; congr 1
    have hc_app : (c_n.appLE V.1 (c_n ⁻¹ᵁ V.1) le_rfl).hom ((p'.appLE ⊤ V.1 le_top).hom x) = (p_C.appLE ⊤ (c_n ⁻¹ᵁ V.1) le_top).hom ((i₀.appTop).hom x) := by
      have hw' : p'.appLE ⊤ V.1 le_top ≫ c_n.appLE V.1 (c_n ⁻¹ᵁ V.1) le_rfl = i₀.appLE ⊤ ⊤ le_top ≫ p_C.appLE ⊤ (c_n ⁻¹ᵁ V.1) le_top :=
        (Scheme.Hom.appLE_comp_appLE c_n p' ⊤ V.1 (c_n ⁻¹ᵁ V.1) le_top le_rfl).trans
          ((appLE_eq_of_hom_eq hpb_c.w ⊤ (c_n ⁻¹ᵁ V.1) _ le_top).trans (Scheme.Hom.appLE_comp_appLE p_C i₀ ⊤ ⊤ (c_n ⁻¹ᵁ V.1) le_top le_top).symm)
      dsimp only [Scheme.Hom.appTop]; rw [Scheme.Hom.app_eq_appLE]; exact congrArg (fun k : Γ(S', ⊤) ⟶ Γ(C₀, c_n ⁻¹ᵁ V.1) => k.hom x) hw'
    rw [hc_app, hx_app]; rfl

private theorem exists_exact_globalSections_step (n : ℕ) :
    let S' := Spec (.of (TruncPoly k (n + 1))); let S := Spec (.of (TruncPoly k n)); let S₀ := Spec (.of k)
    let i_n : S ⟶ S' := Spec.map (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom)
    let X' := (sys.defAt (n + 1)).C_A.toScheme; let p' := (sys.defAt (n + 1)).C_A.str
    let u_n : (sys.defAt n).C_A.toScheme ⟶ X' := (sys.compatIso n).inv ≫ pullback.snd i_n p'
    ∃ (μ_S : Γ(S₀, ⊤) →+ Γ(S', ⊤)) (ι_top : Γ(C.toScheme, ⊤) →+ Γ(X', ⊤)),
      Function.Surjective (i_n.appTop).hom ∧ (∀ a, (i_n.appTop).hom a = 0 → ∃ c, μ_S c = a) ∧
      Function.Injective ι_top ∧ (∀ s, (u_n.appTop).hom s = 0 → ∃ u, ι_top u = s) ∧
      (∀ c : Γ(S₀, ⊤), (p'.appTop).hom (μ_S c) = ι_top ((C.str.appTop).hom c)) := by
  intro S' S S₀ i_n X' p' u_n
  let i₀ : S₀ ⟶ S' := reductionPoint (TruncPoly.aug (k := k) (n + 1))
  let c_n : C.toScheme ⟶ X' := (sys.defAt (n + 1)).redIso.inv ≫ pullback.snd i₀ p'
  let e' := (Scheme.ΓSpecIso (.of (TruncPoly k (n + 1)))).symm.commRingCatIsoToRingEquiv
  let e₀ := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let e_n := (Scheme.ΓSpecIso (.of (TruncPoly k n))).symm.commRingCatIsoToRingEquiv
  let _ : Algebra (TruncPoly k (n + 1)) k := (TruncPoly.aug (k := k) (n + 1)).toRingHom.toAlgebra
  let _ : Algebra (TruncPoly k (n + 1)) (TruncPoly k n) := (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom.toAlgebra
  obtain ⟨μ₀, hμ₀_inj, hμ₀_ex, hμ₀_surj, hμ₀_mul⟩ := truncPoly_kernel_linear_seq (k := k) n
  let _ : Algebra Γ(S', ⊤) Γ(S₀, ⊤) := i₀.appTop.hom.toAlgebra; let _ : Algebra Γ(S', ⊤) Γ(S, ⊤) := i_n.appTop.hom.toAlgebra
  have hnat₀ (x : TruncPoly k (n + 1)) : (i₀.appTop).hom (e' x) = e₀ (TruncPoly.aug (k := k) (n + 1) x) :=
    congrArg (fun k : CommRingCat.of (TruncPoly k (n + 1)) ⟶ Γ(S₀, ⊤) => k.hom x)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (TruncPoly.aug (k := k) (n + 1)).toRingHom)).symm
  have hnat_n (x : TruncPoly k (n + 1)) : (i_n.appTop).hom (e' x) = e_n (TruncPoly.proj (k := k) (Nat.le_succ n) x) :=
    congrArg (fun k : CommRingCat.of (TruncPoly k (n + 1)) ⟶ Γ(S, ⊤) => k.hom x)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom)).symm
  let t_pow : Γ(S', ⊤) := e' (truncPolyUniformizer (k := k) (n + 1) ^ (n + 1))
  let μ_S : Γ(S₀, ⊤) →ₗ[Γ(S', ⊤)] Γ(S', ⊤) := {
    toFun := fun c => e' (μ₀ (e₀.symm c))
    map_add' := fun c₁ c₂ => by rw [map_add, map_add, map_add]
    map_smul' := fun r c => by
      have hr0 : (i₀.appTop).hom r = e₀ (TruncPoly.aug (k := k) (n + 1) (e'.symm r)) := by
        (conv_lhs => rw [← e'.apply_symm_apply r]); rw [hnat₀]
      change e' (μ₀ (e₀.symm ((i₀.appTop).hom r * c))) = r * e' (μ₀ (e₀.symm c)); rw [hr0, map_mul, e₀.symm_apply_apply]
      exact (congrArg e' (μ₀.map_smul (e'.symm r) (e₀.symm c))).trans (by rw [smul_eq_mul, map_mul, e'.apply_symm_apply]) }
  have hμ_inj : Function.Injective μ_S := e'.injective.comp (hμ₀_inj.comp e₀.symm.injective)
  have hμ_ex : Function.Exact μ_S (Algebra.linearMap Γ(S', ⊤) Γ(S, ⊤)) := by
    intro a; obtain ⟨x, rfl⟩ := e'.surjective a
    change (i_n.appTop).hom (e' x) = 0 ↔ ∃ c : Γ(S₀, ⊤), e' (μ₀ (e₀.symm c)) = e' x; rw [hnat_n, e_n.map_eq_zero_iff]
    have hx_iff : TruncPoly.proj (k := k) (Nat.le_succ n) x = 0 ↔ ∃ c : k, μ₀ c = x := hμ₀_ex x
    rw [hx_iff]; exact ⟨fun ⟨c, hc⟩ => ⟨e₀ c, by rw [e₀.symm_apply_apply, hc]⟩, fun ⟨c, hc⟩ => ⟨e₀.symm c, e'.injective hc⟩⟩
  have h_in_surj : Function.Surjective (i_n.appTop).hom := fun y =>
    let ⟨y', hy'⟩ := e_n.surjective y; let ⟨x', hx'⟩ := hμ₀_surj y'; ⟨e' x', (hnat_n x').trans ((congrArg e_n hx').trans hy')⟩
  have hi₀_surj : Function.Surjective (i₀.appTop).hom := fun y => let ⟨z', hz'⟩ := e₀.surjective y
    ⟨e' (algebraMap k (TruncPoly k (n + 1)) z'), by rw [hnat₀, show TruncPoly.aug (k := k) (n + 1) (algebraMap k (TruncPoly k (n + 1)) z') = z' from (TruncPoly.aug (k := k) (n + 1)).commutes z', hz']⟩
  have hμ_one : μ_S 1 = t_pow := by
    change e' (μ₀ (e₀.symm 1)) = e' (truncPolyUniformizer (k := k) (n + 1) ^ (n + 1))
    have h1 := hμ₀_mul 1; rw [show TruncPoly.aug (k := k) (n + 1) 1 = (1 : k) from map_one _, one_mul] at h1; rw [map_one, h1]
  have hpb_u := isPullback_compatIso sys n; have hpb_c := isPullback_closedFibre sys (n + 1); have _ : Smooth p' := SmoothOfRelativeDimension.smooth 1 p'
  choose ι_V hι_inj hι_mul hc_surj hker_V using fun V : X'.affineOpens =>
    chart_exact_sequence_of_pullback hpb_u hpb_c rfl rfl t_pow μ_S hμ_inj hμ_ex hi₀_surj hμ_one V
  obtain ⟨ι_top, hι_inj_top, hex_X', hcomm₀⟩ := glue_exact_globalSections_of_charts hpb_c t_pow μ_S.toAddMonoidHom
    (fun c => ⟨e' (algebraMap k (TruncPoly k (n + 1)) (e₀.symm c)), by
      have haug : TruncPoly.aug (k := k) (n + 1) (algebraMap k (TruncPoly k (n + 1)) (e₀.symm c)) = e₀.symm c := (TruncPoly.aug (k := k) (n + 1)).commutes (e₀.symm c)
      have h := hμ₀_mul (algebraMap k (TruncPoly k (n + 1)) (e₀.symm c)); rw [haug] at h
      change e' (μ₀ (e₀.symm c)) = e' (algebraMap k (TruncPoly k (n + 1)) (e₀.symm c)) * e' (truncPolyUniformizer (k := k) (n + 1) ^ (n + 1)); rw [h, map_mul],
      by rw [hnat₀, show TruncPoly.aug (k := k) (n + 1) (algebraMap k (TruncPoly k (n + 1)) (e₀.symm c)) = e₀.symm c from (TruncPoly.aug (k := k) (n + 1)).commutes (e₀.symm c), e₀.apply_symm_apply]⟩)
    ι_V hι_inj hι_mul hc_surj hker_V
  exact ⟨μ_S.toAddMonoidHom, ι_top, h_in_surj, fun a ha => (hμ_ex a).mp ha, hι_inj_top, hex_X', hcomm₀⟩

/-- Global sections of the `n`-th deformation `(sys.defAt n).C_A` coincide with `TruncPoly k n`. -/
theorem isIso_appTop_defAt (n : ℕ) : IsIso ((sys.defAt n).C_A.str.appTop) := by
  induction n with
  | zero => exact isIso_appTop_defAt_zero sys
  | succ n ih =>
    let S' := Spec (.of (TruncPoly k (n + 1))); let S := Spec (.of (TruncPoly k n))
    let i_n : S ⟶ S' := Spec.map (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom)
    let p' := (sys.defAt (n + 1)).C_A.str; let p := (sys.defAt n).C_A.str
    let u_n := (sys.compatIso n).inv ≫ pullback.snd i_n p'
    obtain ⟨μ_S, ι_top, h_in_surj, hex_S, hι_inj, hex_X', hcomm₀⟩ := exists_exact_globalSections_step sys n
    have hpb_u := isPullback_compatIso sys n
    have hcomm_n : ∀ x, p.appTop.hom (i_n.appTop.hom x) = u_n.appTop.hom (p'.appTop.hom x) := fun x => by
      have hw : p'.appTop ≫ u_n.appTop = i_n.appTop ≫ p.appTop := by rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hpb_u.w]
      exact (congrArg (fun k : Γ(S', ⊤) ⟶ Γ((sys.defAt n).C_A.toScheme, ⊤) => k.hom x) hw).symm
    have hC_iso : IsIso C.str.appTop := isIso_appTop_smoothCurve C
    exact (ConcreteCategory.isIso_iff_bijective p'.appTop).mpr <|
      bijective_of_exact_four_lemma μ_S i_n.appTop.hom.toAddMonoidHom ι_top u_n.appTop.hom.toAddMonoidHom C.str.appTop.hom.toAddMonoidHom
        p'.appTop.hom.toAddMonoidHom p.appTop.hom.toAddMonoidHom hcomm₀ hcomm_n h_in_surj hex_S hι_inj hex_X'
        ((ConcreteCategory.isIso_iff_bijective C.str.appTop).mp hC_iso) ((ConcreteCategory.isIso_iff_bijective p.appTop).mp ih)

end GlobalSectionsFiniteLevel

section LevelTransitionCompatibility

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

private theorem pullbackCompCongr_paste {X₁ X₂ X₃ Y : Scheme.{u}}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₁ ⟶ X₃) (g : X₃ ⟶ Y) (g₂ : X₂ ⟶ Y) (g₃ : X₁ ⟶ Y)
    (hf : f₁ ≫ f₂ = f₃) (hg₂ : f₂ ≫ g = g₂) (hg₃ : f₃ ≫ g = g₃) (hg₁ : f₁ ≫ g₂ = g₃) (M : Y.Modules) :
    ((Scheme.Modules.pullbackComp f₃ g).app M ≪≫ (Scheme.Modules.pullbackCongr hg₃).app M).inv ≫
      (Scheme.Modules.pullbackCongr hf).inv.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackComp f₁ f₂).inv.app ((Scheme.Modules.pullback g).obj M) =
    ((Scheme.Modules.pullbackComp f₁ g₂).app M ≪≫ (Scheme.Modules.pullbackCongr hg₁).app M).inv ≫
      (Scheme.Modules.pullback f₁).map (((Scheme.Modules.pullbackComp f₂ g).app M ≪≫
        (Scheme.Modules.pullbackCongr hg₂).app M).inv) := by
  subst hf; subst hg₂; subst hg₃
  dsimp only [Iso.trans_inv, Iso.app_inv, Scheme.Modules.pullbackCongr, eqToIso_refl, eqToIso.inv, Iso.refl_inv, NatTrans.id_app]
  have hnat : eqToHom (congrArg Scheme.Modules.pullback hg₁.symm) ≫ (Scheme.Modules.pullbackComp f₁ (f₂ ≫ g)).inv ≫
      Functor.whiskerRight (Scheme.Modules.pullbackComp f₂ g).inv (Scheme.Modules.pullback f₁) ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (Scheme.Modules.pullback g) (Scheme.Modules.pullbackComp f₁ f₂).hom ≫
      (Scheme.Modules.pullbackComp (f₁ ≫ f₂) g).hom = 𝟙 _ := by
    rw [Scheme.Modules.pseudofunctor_associativity f₁ f₂ g, eqToHom_trans, eqToHom_refl]
  have heq := congrArg (fun α : Scheme.Modules.pullback ((f₁ ≫ f₂) ≫ g) ⟶ Scheme.Modules.pullback ((f₁ ≫ f₂) ≫ g) => α.app M) hnat
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app, NatTrans.id_app] at heq
  have h1 := congrArg (· ≫ (Scheme.Modules.pullbackComp (f₁ ≫ f₂) g).inv.app M) heq
  simp only [Category.assoc, Category.id_comp, (Scheme.Modules.pullbackComp (f₁ ≫ f₂) g).hom_inv_id_app, Category.comp_id] at h1
  have h2 := congrArg (· ≫ (Scheme.Modules.pullbackComp f₁ f₂).inv.app ((Scheme.Modules.pullback g).obj M)) h1
  simp only [Category.assoc, (Scheme.Modules.pullbackComp f₁ f₂).hom_inv_id_app] at h2
  simp only [Category.assoc, Category.id_comp]; exact h2.symm

private theorem pullbackCongrComp_inv_naturality {X₁ X₂ X₃ : Scheme.{u}} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₁ ⟶ X₃)
    (hf : f₁ ≫ f₂ = f₃) {M N : X₃.Modules} (α : M ⟶ N) :
    (Scheme.Modules.pullback f₃).map α ≫ (Scheme.Modules.pullbackCongr hf).inv.app N ≫ (Scheme.Modules.pullbackComp f₁ f₂).inv.app N =
      (Scheme.Modules.pullbackCongr hf).inv.app M ≫ (Scheme.Modules.pullbackComp f₁ f₂).inv.app M ≫
        (Scheme.Modules.pullback f₁).map ((Scheme.Modules.pullback f₂).map α) := by
  rw [← Category.assoc, (Scheme.Modules.pullbackCongr hf).inv.naturality, Category.assoc, (Scheme.Modules.pullbackComp f₁ f₂).inv.naturality]; rfl

private theorem pullback_inv_eq_of_nat {X₀ X₁ Y : Scheme.{u}} {q : X₀ ⟶ X₁} {g₁ : X₁ ⟶ Y} {g₀ : X₀ ⟶ Y}
    {hg : q ≫ g₁ = g₀} {G : Y.Modules} {F₁ : X₁.Modules} {F₀ : X₀.Modules}
    {pb₁ : (Scheme.Modules.pullback g₁).obj G ≅ F₁} {pb₀ : (Scheme.Modules.pullback g₀).obj G ≅ F₀}
    {e : (Scheme.Modules.pullback q).obj F₁ ≅ F₀}
    (hnat : e.inv ≫ (Scheme.Modules.pullback q).map pb₁.inv ≫ ((Scheme.Modules.pullbackComp q g₁).app G ≪≫
      (Scheme.Modules.pullbackCongr hg).app G).hom = pb₀.inv) :
    e.inv = pb₀.inv ≫ ((Scheme.Modules.pullbackComp q g₁).app G ≪≫ (Scheme.Modules.pullbackCongr hg).app G).inv ≫
      (Scheme.Modules.pullback q).map pb₁.hom := by
  have h1 := congrArg (· ≫ ((Scheme.Modules.pullbackComp q g₁).app G ≪≫ (Scheme.Modules.pullbackCongr hg).app G).inv) hnat
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h1
  have h2 := congrArg (· ≫ (Scheme.Modules.pullback q).map pb₁.hom) h1
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc] at h2
  exact h2

private theorem pullback_paste_of_naturality {X₀ X₁ X₂ Y : Scheme.{u}}
    (j : X₀ ⟶ X₁) (p₁ : X₁ ⟶ X₂) (p₀ : X₀ ⟶ X₂) (g₂ : X₂ ⟶ Y) (g₁ : X₁ ⟶ Y) (g₀ : X₀ ⟶ Y)
    (hqn : j ≫ p₁ = p₀) (hg₁ : p₁ ≫ g₂ = g₁) (hg₀ : p₀ ≫ g₂ = g₀) (hgj : j ≫ g₁ = g₀) (G : Y.Modules)
    {F₂ : X₂.Modules} {F₁ : X₁.Modules} {F₀ : X₀.Modules} (pb₂ : (Scheme.Modules.pullback g₂).obj G ≅ F₂)
    (pb₁ : (Scheme.Modules.pullback g₁).obj G ≅ F₁) (pb₀ : (Scheme.Modules.pullback g₀).obj G ≅ F₀)
    (e₀ : (Scheme.Modules.pullback p₀).obj F₂ ≅ F₀) (e₁ : (Scheme.Modules.pullback p₁).obj F₂ ≅ F₁) (ej : (Scheme.Modules.pullback j).obj F₁ ≅ F₀)
    (hnat₀ : e₀.inv ≫ (Scheme.Modules.pullback p₀).map pb₂.inv ≫ ((Scheme.Modules.pullbackComp p₀ g₂).app G ≪≫ (Scheme.Modules.pullbackCongr hg₀).app G).hom = pb₀.inv)
    (hnat₁ : e₁.inv ≫ (Scheme.Modules.pullback p₁).map pb₂.inv ≫ ((Scheme.Modules.pullbackComp p₁ g₂).app G ≪≫ (Scheme.Modules.pullbackCongr hg₁).app G).hom = pb₁.inv)
    (hnatⱼ : ej.inv ≫ (Scheme.Modules.pullback j).map pb₁.inv ≫ ((Scheme.Modules.pullbackComp j g₁).app G ≪≫ (Scheme.Modules.pullbackCongr hgj).app G).hom = pb₀.inv) :
    e₀.inv ≫ (Scheme.Modules.pullbackCongr hqn).inv.app F₂ ≫ (Scheme.Modules.pullbackComp j p₁).inv.app F₂ =
      ej.inv ≫ (Scheme.Modules.pullback j).map e₁.inv := by
  rw [pullback_inv_eq_of_nat hnat₀, pullback_inv_eq_of_nat hnatⱼ, pullback_inv_eq_of_nat hnat₁]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]; congr 1
  rw [pullbackCongrComp_inv_naturality j p₁ p₀ hqn pb₂.hom, ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  conv_lhs => rw [← Category.assoc, ← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  congr 1; rw [Category.assoc]; exact pullbackCompCongr_paste j p₁ p₀ g₂ g₁ g₀ hqn hg₁ hg₀ hgj G

private theorem pullbackBiprodTwistIso_paste_alg {A₂ A₁ A₀ : Type u} [CommRing A₂] [CommRing A₁] [CommRing A₀]
    [Algebra k A₂] [Algebra k A₁] [Algebra k A₀] (φ₁ : A₂ →ₐ[k] A₁) (φ₂ : A₁ →ₐ[k] A₀) (φ₀ : A₂ →ₐ[k] A₀)
    (r : ℕ) (m : ℤ) (hqn : CompatibleFormalSystem.constCurveProj D φ₂ ≫ CompatibleFormalSystem.constCurveProj D φ₁ =
      CompatibleFormalSystem.constCurveProj D φ₀) :
    let F₂ := biproductMod r (twistAt D hproj A₂ (-m))
    (twistAtBiprodPullbackIso D hproj φ₀ r (-m)).inv ≫ (Scheme.Modules.pullbackCongr hqn).inv.app F₂ ≫
      (Scheme.Modules.pullbackComp (CompatibleFormalSystem.constCurveProj D φ₂) (CompatibleFormalSystem.constCurveProj D φ₁)).inv.app F₂ =
    (twistAtBiprodPullbackIso D hproj φ₂ r (-m)).inv ≫ (Scheme.Modules.pullback (CompatibleFormalSystem.constCurveProj D φ₂)).map
      (twistAtBiprodPullbackIso D hproj φ₁ r (-m)).inv :=
  pullback_paste_of_naturality (CompatibleFormalSystem.constCurveProj D φ₂) (CompatibleFormalSystem.constCurveProj D φ₁)
    (CompatibleFormalSystem.constCurveProj D φ₀) (constCurveToCurve D A₂) (constCurveToCurve D A₁) (constCurveToCurve D A₀) hqn
    (constCurveProj_comp_toCurve D φ₁) (constCurveProj_comp_toCurve D φ₀) (constCurveProj_comp_toCurve D φ₂)
    (biproductMod r (twistBase D hproj (-m))) (pullbackBiprodTwistIso D hproj r m A₂) (pullbackBiprodTwistIso D hproj r m A₁)
    (pullbackBiprodTwistIso D hproj r m A₀) (twistAtBiprodPullbackIso D hproj φ₀ r (-m)) (twistAtBiprodPullbackIso D hproj φ₁ r (-m))
    (twistAtBiprodPullbackIso D hproj φ₂ r (-m)) (pullbackBiprodTwistIso_naturality D hproj r m φ₀)
    (pullbackBiprodTwistIso_naturality D hproj r m φ₁) (pullbackBiprodTwistIso_naturality D hproj r m φ₂)

private theorem pullbackBiprodTwistIso_paste_alg_of_eq {A₂ A₁ A₀ : Type u} [CommRing A₂] [CommRing A₁] [CommRing A₀]
    [Algebra k A₂] [Algebra k A₁] [Algebra k A₀] (φ₁ : A₂ →ₐ[k] A₁) (φ₂ : A₁ →ₐ[k] A₀) (φ₀ : A₂ →ₐ[k] A₀)
    (j : (constCurve D A₀).toScheme ⟶ (constCurve D A₁).toScheme)
    (p₁ : (constCurve D A₁).toScheme ⟶ (constCurve D A₂).toScheme)
    (p₀ : (constCurve D A₀).toScheme ⟶ (constCurve D A₂).toScheme)
    (hj : j = CompatibleFormalSystem.constCurveProj D φ₂)
    (hp₁ : p₁ = CompatibleFormalSystem.constCurveProj D φ₁)
    (hp₀ : p₀ = CompatibleFormalSystem.constCurveProj D φ₀)
    (r : ℕ) (m : ℤ) (hqn : j ≫ p₁ = p₀)
    (e₀ : (Scheme.Modules.pullback p₀).obj (biproductMod r (twistAt D hproj A₂ (-m))) ≅ biproductMod r (twistAt D hproj A₀ (-m)))
    (e₁ : (Scheme.Modules.pullback p₁).obj (biproductMod r (twistAt D hproj A₂ (-m))) ≅ biproductMod r (twistAt D hproj A₁ (-m)))
    (ej : (Scheme.Modules.pullback j).obj (biproductMod r (twistAt D hproj A₁ (-m))) ≅ biproductMod r (twistAt D hproj A₀ (-m)))
    (he₀ : HEq e₀ (twistAtBiprodPullbackIso D hproj φ₀ r (-m)))
    (he₁ : HEq e₁ (twistAtBiprodPullbackIso D hproj φ₁ r (-m)))
    (hej : HEq ej (twistAtBiprodPullbackIso D hproj φ₂ r (-m))) :
    e₀.inv ≫ (Scheme.Modules.pullbackCongr hqn).inv.app (biproductMod r (twistAt D hproj A₂ (-m))) ≫
      (Scheme.Modules.pullbackComp j p₁).inv.app (biproductMod r (twistAt D hproj A₂ (-m))) =
      ej.inv ≫ (Scheme.Modules.pullback j).map e₁.inv := by
  subst hj; subst hp₁; subst hp₀; cases he₀; cases he₁; cases hej
  exact pullbackBiprodTwistIso_paste_alg D hproj φ₁ φ₂ φ₀ r m hqn

private theorem pullback_hcomp_of_iso {X₀ X : Scheme.{u}} {p : X₀ ⟶ X} {F K M : X.Modules} {Fp N₀ : X₀.Modules}
    {eT : (Scheme.Modules.pullback p).obj F ≅ Fp} {eK : (Scheme.Modules.pullback p).obj K ≅ N₀} {eM : (Scheme.Modules.pullback p).obj M ≅ N₀}
    {cπ : F ⟶ K} {fc : K ≅ M} {q₀ : Fp ⟶ N₀} (hfc : eK.inv ≫ (Scheme.Modules.pullback p).map fc.hom = eM.inv)
    (hfk : eT.inv ≫ (Scheme.Modules.pullback p).map cπ ≫ eK.hom = q₀) :
    eT.inv ≫ (Scheme.Modules.pullback p).map (cπ ≫ fc.hom) ≫ eM.hom = q₀ := by
  have hpb := congrArg (· ≫ eM.hom) hfc; rw [Category.assoc, Iso.inv_hom_id, Iso.inv_comp_eq, Category.comp_id] at hpb
  rw [(Scheme.Modules.pullback p).map_comp, Category.assoc ((Scheme.Modules.pullback p).map cπ), hpb]; exact hfk

private theorem pullbackIso_compat_of_epi_pair {X₀ X₁ X₂ : Scheme.{u}} (j : X₀ ⟶ X₁) (p₁ : X₁ ⟶ X₂) (p₀ : X₀ ⟶ X₂) (hqn : j ≫ p₁ = p₀)
    {F K M : X₂.Modules} {F₁ N₁ : X₁.Modules} {F₀ N₀ : X₀.Modules} (cπ : F ⟶ K) (hepi : Epi cπ) (fc : K ≅ M)
    (eT₀ : (Scheme.Modules.pullback p₀).obj F ≅ F₀) (eT₁ : (Scheme.Modules.pullback p₁).obj F ≅ F₁) (eTj : (Scheme.Modules.pullback j).obj F₁ ≅ F₀)
    (eK₀ : (Scheme.Modules.pullback p₀).obj K ≅ N₀) (eK₁ : (Scheme.Modules.pullback p₁).obj K ≅ N₁)
    (eM₀ : (Scheme.Modules.pullback p₀).obj M ≅ N₀) (eM₁ : (Scheme.Modules.pullback p₁).obj M ≅ N₁) (proj : (Scheme.Modules.pullback j).obj N₁ ≅ N₀)
    (q₀ : F₀ ⟶ N₀) (q₁ : F₁ ⟶ N₁)
    (hfc₀ : eK₀.inv ≫ (Scheme.Modules.pullback p₀).map fc.hom = eM₀.inv) (hfc₁ : eK₁.inv ≫ (Scheme.Modules.pullback p₁).map fc.hom = eM₁.inv)
    (hfk₀ : eT₀.inv ≫ (Scheme.Modules.pullback p₀).map cπ ≫ eK₀.hom = q₀) (hfk₁ : eT₁.inv ≫ (Scheme.Modules.pullback p₁).map cπ ≫ eK₁.hom = q₁)
    (hpaste : eT₀.inv ≫ (Scheme.Modules.pullbackCongr hqn).inv.app F ≫ (Scheme.Modules.pullbackComp j p₁).inv.app F =
      eTj.inv ≫ (Scheme.Modules.pullback j).map eT₁.inv) (hp₁ : eTj.inv ≫ (Scheme.Modules.pullback j).map q₁ ≫ proj.hom = q₀) :
    (Scheme.Modules.pullbackCongr hqn).inv.app M ≫ (Scheme.Modules.pullbackComp j p₁).inv.app M ≫ (Scheme.Modules.pullback j).map eM₁.hom ≫ proj.hom = eM₀.hom := by
  let π_inf : F ⟶ M := cπ ≫ fc.hom
  let _ : Epi cπ := hepi
  let _ : Epi π_inf := epi_comp cπ fc.hom
  let _ : (Scheme.Modules.pullback p₀).IsLeftAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction p₀).isLeftAdjoint
  let _ : Epi (eT₀.inv ≫ (Scheme.Modules.pullback p₀).map π_inf) := epi_comp eT₀.inv ((Scheme.Modules.pullback p₀).map π_inf)
  apply (cancel_epi (eT₀.inv ≫ (Scheme.Modules.pullback p₀).map π_inf)).mp
  have hcomp_0 : eT₀.inv ≫ (Scheme.Modules.pullback p₀).map π_inf ≫ eM₀.hom = q₀ := pullback_hcomp_of_iso hfc₀ hfk₀
  have hcomp_1 : eT₁.inv ≫ (Scheme.Modules.pullback p₁).map π_inf ≫ eM₁.hom = q₁ := pullback_hcomp_of_iso hfc₁ hfk₁
  have hnat_pi := pullbackCongrComp_inv_naturality j p₁ p₀ hqn π_inf; conv_rhs => rw [Category.assoc, hcomp_0]
  calc (eT₀.inv ≫ (Scheme.Modules.pullback p₀).map π_inf) ≫ (Scheme.Modules.pullbackCongr hqn).inv.app M ≫
        (Scheme.Modules.pullbackComp j p₁).inv.app M ≫ (Scheme.Modules.pullback j).map eM₁.hom ≫ proj.hom
      = eT₀.inv ≫ ((Scheme.Modules.pullback p₀).map π_inf ≫ (Scheme.Modules.pullbackCongr hqn).inv.app M ≫
          (Scheme.Modules.pullbackComp j p₁).inv.app M) ≫ (Scheme.Modules.pullback j).map eM₁.hom ≫ proj.hom := by simp only [Category.assoc]
    _ = eT₀.inv ≫ ((Scheme.Modules.pullbackCongr hqn).inv.app F ≫ (Scheme.Modules.pullbackComp j p₁).inv.app F ≫
          (Scheme.Modules.pullback j).map ((Scheme.Modules.pullback p₁).map π_inf)) ≫ (Scheme.Modules.pullback j).map eM₁.hom ≫ proj.hom := by rw [hnat_pi]
    _ = (eT₀.inv ≫ (Scheme.Modules.pullbackCongr hqn).inv.app F ≫ (Scheme.Modules.pullbackComp j p₁).inv.app F) ≫
          ((Scheme.Modules.pullback j).map ((Scheme.Modules.pullback p₁).map π_inf) ≫ (Scheme.Modules.pullback j).map eM₁.hom) ≫ proj.hom := by simp only [Category.assoc]
    _ = (eTj.inv ≫ (Scheme.Modules.pullback j).map eT₁.inv) ≫ (Scheme.Modules.pullback j).map ((Scheme.Modules.pullback p₁).map π_inf ≫ eM₁.hom) ≫ proj.hom := by
        rw [hpaste, ← (Scheme.Modules.pullback j).map_comp]
    _ = eTj.inv ≫ (Scheme.Modules.pullback j).map (eT₁.inv ≫ (Scheme.Modules.pullback p₁).map π_inf ≫ eM₁.hom) ≫ proj.hom := by
        simp only [Category.assoc, (Scheme.Modules.pullback j).map_comp]
    _ = q₀ := by rw [hcomp_1]; exact hp₁

/-- Compatibility of the formal module pullback isomorphisms across adjacent truncation levels
`n` and `n + 1`. -/
theorem formalModulePullbackIso_compat (n : ℕ) :
    let j_n := truncProjImm D n; let p_n := powerSeriesToTruncImm D n; let p_n1 := powerSeriesToTruncImm D (n + 1)
    let hpn : j_n ≫ p_n1 = p_n := truncProjImm_comp_powerSeriesToTruncImm D n
    (Scheme.Modules.pullbackCongr hpn).inv.app (formalModule D hproj sys) ≫ (Scheme.Modules.pullbackComp j_n p_n1).inv.app (formalModule D hproj sys) ≫
      (Scheme.Modules.pullback j_n).map (formalModulePullbackIso D hproj sys (n + 1)).hom ≫ ((coverModuleSeq sys).projIso n).hom = (formalModulePullbackIso D hproj sys n).hom := by
  intro j_n p_n p_n1 hpn; let T := liftTwistPresentationSeq D hproj (coverModuleSeq sys)
  have hpaste := @pullbackBiprodTwistIso_paste_alg_of_eq k _ D hproj (PowerSeries k) (TruncPoly k (n + 1)) (TruncPoly k n) _ _ _
    (@MvPowerSeries.instAlgebra Unit k k (@Semifield.toCommSemiring k (@Field.toSemifield k _))
      (@Ring.toSemiring k (@CommRing.toRing k (@Field.toCommRing k _)))
      (@Algebra.id k (@Semifield.toCommSemiring k (@Field.toSemifield k _)))) _ _
    (truncToTruncPoly k (n + 1)) (TruncPoly.proj (Nat.le_succ n)) (truncToTruncPoly k n)
    j_n p_n1 p_n rfl rfl rfl (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).r₁ (liftTwistPresentationSeq D hproj (coverModuleSeq sys)).m₁ hpn
    (@twistAtBiprodPullbackIso k _ D hproj (PowerSeries k) (TruncPoly k n) _ _
      (@MvPowerSeries.instAlgebra Unit k k (@Semifield.toCommSemiring k (@Field.toSemifield k _))
        (@Ring.toSemiring k (@CommRing.toRing k (@Field.toCommRing k _)))
        (@Algebra.id k (@Semifield.toCommSemiring k (@Field.toSemifield k _)))) _ (truncToTruncPoly k n) T.r₁ (-T.m₁))
    (@twistAtBiprodPullbackIso k _ D hproj (PowerSeries k) (TruncPoly k (n + 1)) _ _
      (@MvPowerSeries.instAlgebra Unit k k (@Semifield.toCommSemiring k (@Field.toSemifield k _))
        (@Ring.toSemiring k (@CommRing.toRing k (@Field.toCommRing k _)))
        (@Algebra.id k (@Semifield.toCommSemiring k (@Field.toSemifield k _)))) _ (truncToTruncPoly k (n + 1)) T.r₁ (-T.m₁))
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) T.r₁ (-T.m₁))
    HEq.rfl HEq.rfl HEq.rfl
  exact pullbackIso_compat_of_epi_pair j_n p_n1 p_n hpn (cokernel.π (formalPresMap D hproj sys)) inferInstance (formalComparison D hproj sys)
    (@twistAtBiprodPullbackIso k _ D hproj (PowerSeries k) (TruncPoly k n) _ _
      (@MvPowerSeries.instAlgebra Unit k k (@Semifield.toCommSemiring k (@Field.toSemifield k _))
        (@Ring.toSemiring k (@CommRing.toRing k (@Field.toCommRing k _)))
        (@Algebra.id k (@Semifield.toCommSemiring k (@Field.toSemifield k _)))) _ (truncToTruncPoly k n) T.r₁ (-T.m₁))
    (@twistAtBiprodPullbackIso k _ D hproj (PowerSeries k) (TruncPoly k (n + 1)) _ _
      (@MvPowerSeries.instAlgebra Unit k k (@Semifield.toCommSemiring k (@Field.toSemifield k _))
        (@Ring.toSemiring k (@CommRing.toRing k (@Field.toCommRing k _)))
        (@Algebra.id k (@Semifield.toCommSemiring k (@Field.toSemifield k _)))) _ (truncToTruncPoly k (n + 1)) T.r₁ (-T.m₁))
    (twistAtBiprodPullbackIso D hproj (TruncPoly.proj (Nat.le_succ n)) T.r₁ (-T.m₁))
    (formalCokernelPullbackIso D hproj sys n) (formalCokernelPullbackIso D hproj sys (n + 1))
    (formalModulePullbackIso D hproj sys n) (formalModulePullbackIso D hproj sys (n + 1))
    ((coverModuleSeq sys).projIso n) (T.p₁ n) (T.p₁ (n + 1))
    (formalComparison_pullback D hproj sys n) (formalComparison_pullback D hproj sys (n + 1))
    (formalCokernelPullbackIso_hom_comp D hproj sys n) (formalCokernelPullbackIso_hom_comp D hproj sys (n + 1))
    hpaste (T.p₁_compat n)

private theorem homEquiv_conjugateEquiv_apply {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) (M : C) (N : D) (φ : L₁.obj M ⟶ N) :
    adj₂.homEquiv M N (α.app M ≫ φ) = adj₁.homEquiv M N φ ≫ (conjugateEquiv adj₁ adj₂ α).app N := by
  apply (adj₂.homEquiv M N).symm.injective
  rw [Equiv.symm_apply_apply, adj₂.homEquiv_symm_apply, L₂.map_comp, Category.assoc,
    conjugateEquiv_counit adj₁ adj₂ α N, ← Category.assoc, α.naturality, Category.assoc, ← adj₁.homEquiv_symm_apply, Equiv.symm_apply_apply]

private theorem homEquiv_pullbackCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules) (N : X.Modules)
    (φ : (Scheme.Modules.pullback f).obj M ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M N ((Scheme.Modules.pullbackCongr h).inv.app M ≫ φ) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N φ ≫ (Scheme.Modules.pushforwardCongr h).hom.app N := by
  subst h; dsimp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app]; rw [Category.id_comp]
  have hpfc : (Scheme.Modules.pushforwardCongr (rfl : f = f)).hom.app N = 𝟙 _ := by ext U; simp
  rw [hpfc, Category.comp_id]

end LevelTransitionCompatibility

private theorem presheaf_map_comp_apply {X : Scheme.{u}} {U V W : X.Opens}
    (i₁ : V ⟶ U) (i₂ : W ⟶ V) (i₃ : W ⟶ U) (x : Γ(X, U)) :
    (X.presheaf.map i₂.op).hom ((X.presheaf.map i₁.op).hom x) = (X.presheaf.map i₃.op).hom x := by
  have hi : i₂ ≫ i₁ = i₃ := Subsingleton.elim _ _
  rw [← hi, op_comp, X.presheaf.map_comp]; rfl

private theorem app_presheaf_map_comp_eq_appLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : Y.Opens} {V W : X.Opens} (i₁ : V ⟶ f ⁻¹ᵁ U) (i₂ : W ⟶ V) (h : W ≤ f ⁻¹ᵁ U) (x : Γ(Y, U)) :
    (X.presheaf.map i₂.op).hom ((X.presheaf.map i₁.op).hom ((f.app U).hom x)) = (f.appLE U W h).hom x :=
  presheaf_map_comp_apply i₁ i₂ (homOfLE h) ((f.app U).hom x)

private theorem pushforward_level_compat_abs {X₀ X₁ X₂ C₀ C₁ : Scheme.{u}}
    (j : X₀ ⟶ X₁) (p₁ : X₁ ⟶ X₂) (p₀ : X₀ ⟶ X₂) (hpn : j ≫ p₁ = p₀)
    (cov₀ : C₀ ⟶ X₀) (cov₁ : C₁ ⟶ X₁) [IsAffineHom cov₁] (u : C₀ ⟶ C₁)
    (hpb : IsPullback u cov₀ cov₁ j) (M : X₂.Modules)
    (e₁ : (Scheme.Modules.pullback p₁).obj M ≅ Stacks.Morphisms.pushforwardStructureSheaf cov₁)
    (e₀ : (Scheme.Modules.pullback p₀).obj M ≅ Stacks.Morphisms.pushforwardStructureSheaf cov₀)
    (hcompat : (Scheme.Modules.pullbackCongr hpn).inv.app M ≫ (Scheme.Modules.pullbackComp j p₁).inv.app M ≫
      (Scheme.Modules.pullback j).map e₁.hom ≫ (pullbackPushforwardStructureSheafIso hpb).hom = e₀.hom)
    (O : X₂.Opens) (a : Γ(M, O)) (hpre : cov₀ ⁻¹ᵁ (p₀ ⁻¹ᵁ O) ≤ u ⁻¹ᵁ (cov₁ ⁻¹ᵁ (p₁ ⁻¹ᵁ O))) :
    (((Scheme.Modules.pullbackPushforwardAdjunction p₀).homEquiv M _ e₀.hom).val.app (.op O)).hom a =
      (u.appLE (cov₁ ⁻¹ᵁ (p₁ ⁻¹ᵁ O)) (cov₀ ⁻¹ᵁ (p₀ ⁻¹ᵁ O)) hpre).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction p₁).homEquiv M _ e₁.hom).val.app (.op O)).hom a) := by
  let N₁ := Stacks.Morphisms.pushforwardStructureSheaf cov₁; let N₀ := Stacks.Morphisms.pushforwardStructureSheaf cov₀
  let proj := pullbackPushforwardStructureSheafIso hpb
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction p₁).comp (Scheme.Modules.pullbackPushforwardAdjunction j)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (j ≫ p₁)
  have hadj : adj₂.homEquiv M N₀ ((Scheme.Modules.pullbackComp j p₁).inv.app M ≫
        (Scheme.Modules.pullback j).map e₁.hom ≫ proj.hom) =
      (Scheme.Modules.pullbackPushforwardAdjunction p₁).homEquiv M N₁ e₁.hom ≫
        (Scheme.Modules.pushforward p₁).map ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv N₁ N₀ proj.hom) ≫
        (Scheme.Modules.pushforwardComp j p₁).hom.app N₀ := by
    have hconj := homEquiv_conjugateEquiv_apply adj₁ adj₂ (Scheme.Modules.pullbackComp j p₁).inv M N₀
      ((Scheme.Modules.pullback j).map e₁.hom ≫ proj.hom)
    rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hconj; rw [hconj, ← Category.assoc]; congr 1
    rw [Adjunction.comp_homEquiv]; dsimp only [Equiv.trans_apply]
    rw [(Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv_naturality_left,
      (Scheme.Modules.pullbackPushforwardAdjunction p₁).homEquiv_naturality_right]
  have hmod : (Scheme.Modules.pullbackPushforwardAdjunction p₀).homEquiv M N₀ e₀.hom =
      ((Scheme.Modules.pullbackPushforwardAdjunction p₁).homEquiv M N₁ e₁.hom ≫
        (Scheme.Modules.pushforward p₁).map ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv N₁ N₀ proj.hom) ≫
        (Scheme.Modules.pushforwardComp j p₁).hom.app N₀) ≫ (Scheme.Modules.pushforwardCongr hpn).hom.app N₀ := by
    rw [← hcompat, homEquiv_pullbackCongr hpn M N₀ _, hadj]
  have happ := congrArg (fun φ : M ⟶ (Scheme.Modules.pushforward p₀).obj N₀ => (φ.val.app (.op O)).hom a) hmod
  rw [happ]
  let b : Γ(C₁, cov₁ ⁻¹ᵁ (p₁ ⁻¹ᵁ O)) := (((Scheme.Modules.pullbackPushforwardAdjunction p₁).homEquiv M N₁ e₁.hom).val.app (.op O)).hom a
  have hstep := homEquiv_pullbackPushforwardStructureSheafIso_apply hpb (.op (p₁ ⁻¹ᵁ O)) b
  change (((Scheme.Modules.pushforwardCongr hpn).hom.app N₀).app O).hom ((((Scheme.Modules.pushforwardComp j p₁).hom.app N₀).app O).hom
    ((((Scheme.Modules.pushforward p₁).map ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv N₁ N₀ proj.hom)).val.app (.op O)).hom b)) = _
  rw [Scheme.Modules.pushforwardComp_hom_app_app]
  change (((Scheme.Modules.pushforwardCongr hpn).hom.app N₀).app O).hom
    ((((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv N₁ N₀ proj.hom).val.app (.op (p₁ ⁻¹ᵁ O))).hom b) = _
  rw [hstep, Scheme.Modules.pushforwardCongr_hom_app_app]
  exact app_presheaf_map_comp_eq_appLE u _ _ hpre b

private theorem exists_powerSeries_of_compatible_trunc {k : Type u} [Field k]
    (f_seq : ∀ n : ℕ, TruncPoly k n) (hf_compat : ∀ n : ℕ, TruncPoly.proj (k := k) (Nat.le_succ n) (f_seq (n + 1)) = f_seq n) :
    ∃ f_inf : PowerSeries k, ∀ n : ℕ, truncToTruncPoly k n f_inf = f_seq n := by
  have hf_compat_le : ∀ {m n : ℕ} (h : n ≤ m), TruncPoly.proj (k := k) h (f_seq m) = f_seq n := by
    intro m n h; induction h with
    | refl => obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f_seq n); rw [← hp]; simp [TruncPoly.proj]
    | @step m h ih => rw [← ih, ← hf_compat m]; obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f_seq (m + 1)); rw [← hp]; simp [TruncPoly.proj]
  refine ⟨PowerSeries.mk fun j => truncPolyCoeffAt k j j le_rfl (f_seq j), fun n => truncPoly_ext k fun j hj => ?_⟩
  rw [truncPolyCoeffAt_truncToTruncPoly, PowerSeries.coeff_mk, ← hf_compat_le hj]; exact truncPolyCoeffAt_proj k hj j le_rfl (f_seq n)

private theorem appTop_level_comp_abs {X Y Z : Scheme.{u}} {R S : CommRingCat.{u}}
    (strX : X ⟶ Spec R) (strY : Y ⟶ Spec S) (strZ : Z ⟶ Spec S) (cov : Z ⟶ Y) (p : Y ⟶ X) (φ : R ⟶ S)
    (hstr : p ≫ strX = strY ≫ Spec.map φ) (hover : cov ≫ strY = strZ) :
    (Scheme.ΓSpecIso R).inv ≫ strX.appTop ≫ (cov ≫ p).appTop = φ ≫ (Scheme.ΓSpecIso S).inv ≫ strZ.appTop := by
  rw [Scheme.Hom.comp_appTop, ← Category.assoc strX.appTop, ← Scheme.Hom.comp_appTop, hstr, Scheme.Hom.comp_appTop]
  simp only [Category.assoc]
  rw [← Category.assoc (Scheme.ΓSpecIso R).inv, ← Scheme.ΓSpecIso_inv_naturality φ, Category.assoc, ← Scheme.Hom.comp_appTop, hover]

private theorem appLE_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop := by
  dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
  exact (congrArg (f.app ⊤ ≫ ·) (X.presheaf.map_id (op ⊤))).trans (Category.comp_id _)

section FormalGlobalSectionsAndConnectedness

variable {k : Type u} [Field k] (D : SmoothCurve k)
variable (hproj : Stacks.HProjective.IsHProjective D.str)
variable {C : SmoothCurve k} {π : CurveCover k C D} (sys : CompatibleFormalSystem π)

/-- Compatibility of `formalAlgebraLevelHom` with the transition map `u_n` from level `n` to
level `n + 1`. -/
theorem formalAlgebraLevelHom_comp_u (n : ℕ) (O : (constCurve D (PowerSeries k)).toScheme.Opens) (a : Γ(formalModule D hproj sys, O)) :
    let p_n := powerSeriesToTruncImm D n; let p_n1 := powerSeriesToTruncImm D (n + 1); let j_n := truncProjImm D n
    let u_n := (sys.compatIso n).inv ≫ pullback.snd (Spec.map (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom)) (sys.defAt (n + 1)).C_A.str
    let hpre : (sys.defAt n).cover.toHom ⁻¹ᵁ (p_n ⁻¹ᵁ O) ≤ u_n ⁻¹ᵁ ((sys.defAt (n + 1)).cover.toHom ⁻¹ᵁ (p_n1 ⁻¹ᵁ O)) := by
      dsimp only [p_n, p_n1, j_n]
      rw [← truncProjImm_comp_powerSeriesToTruncImm D n, Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← (isPullback_cover_truncProj sys n).w, Scheme.Hom.comp_preimage]
    ((formalAlgebraLevelHom D hproj sys n).right.hom.app (.op O)).hom a =
      (u_n.appLE ((sys.defAt (n + 1)).cover.toHom ⁻¹ᵁ (p_n1 ⁻¹ᵁ O)) ((sys.defAt n).cover.toHom ⁻¹ᵁ (p_n ⁻¹ᵁ O)) hpre).hom
        (((formalAlgebraLevelHom D hproj sys (n + 1)).right.hom.app (.op O)).hom a) :=
  pushforward_level_compat_abs (truncProjImm D n) (powerSeriesToTruncImm D (n + 1)) (powerSeriesToTruncImm D n)
    (truncProjImm_comp_powerSeriesToTruncImm D n) (sys.defAt n).cover.toHom (sys.defAt (n + 1)).cover.toHom _
    (isPullback_cover_truncProj sys n) (formalModule D hproj sys)
    (formalModulePullbackIso D hproj sys (n + 1)) (formalModulePullbackIso D hproj sys n)
    (formalModulePullbackIso_compat D hproj sys n) O a _

private theorem sheafOfModules_eq_of_locally_eq {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
    (M : SheafOfModules.{u} R) {ι : Type*} (V : ι → Opens X) (hcov : (⊤ : Opens X) ≤ ⨆ i, V i) (x y : M.val.obj (.op ⊤))
    (h : ∀ i, (M.val.map (homOfLE (le_top : V i ≤ ⊤)).op).hom x = (M.val.map (homOfLE (le_top : V i ≤ ⊤)).op).hom y) : x = y :=
  TopCat.Sheaf.eq_of_locally_eq' (C := AddCommGrpCat.{u}) ⟨M.val.presheaf, M.isSheaf⟩ V ⊤ (fun _ => homOfLE le_top) hcov x y h

private theorem formalModule_eq_of_forall_level_top (x y : Γ(formalModule D hproj sys, ⊤))
    (h : ∀ n : ℕ, formalModuleLevelSectionMap D hproj sys n ⊤ x = formalModuleLevelSectionMap D hproj sys n ⊤ y) : x = y := by
  let D_inf := (constCurve D (PowerSeries k)).toScheme
  have hcov_D : (⊤ : D.toScheme.Opens) ≤ ⨆ U : D.toScheme.affineOpens, U.1 := by rw [iSup_affineOpens_eq_top]
  have hcov_Dinf : (⊤ : D_inf.Opens) ≤ ⨆ U : D.toScheme.affineOpens, constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1 :=
    fun z _ => let ⟨U, hzU⟩ := Opens.mem_iSup.mp (hcov_D (show constCurveToCurve D (PowerSeries k) z ∈ ⊤ from trivial)); Opens.mem_iSup.mpr ⟨U, hzU⟩
  refine sheafOfModules_eq_of_locally_eq (formalModule D hproj sys) (fun U : D.toScheme.affineOpens => constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1) hcov_Dinf x y
    fun U => formalChart_eq_of_forall_level D hproj sys U _ _ fun n => by
      have hnat_sec (z : Γ(formalModule D hproj sys, ⊤)) : formalModuleLevelSectionMap D hproj sys n (constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1)
          (((formalModule D hproj sys).val.map (homOfLE le_top).op).hom z) = ((sys.defAt n).C_A.toScheme.presheaf.map (homOfLE (le_top :
            (sys.defAt n).cover.toHom ⁻¹ᵁ (powerSeriesToTruncImm D n ⁻¹ᵁ (constCurveToCurve D (PowerSeries k) ⁻¹ᵁ U.1)) ≤ ⊤)).op).hom
            (formalModuleLevelSectionMap D hproj sys n ⊤ z) := PresheafOfModules.naturality_apply (formalModuleLevelSectionHom D hproj sys n).val (homOfLE le_top).op z
      rw [hnat_sec x, hnat_sec y, h n]

private theorem formalAlgebraLevelHom_app_apply (n : ℕ) (O : (constCurve D (PowerSeries k)).toScheme.Opens) (x : Γ(formalModule D hproj sys, O)) :
    ((formalAlgebraLevelHom D hproj sys n).right.hom.app (.op O)).hom x = formalModuleLevelSectionMap D hproj sys n O x := rfl

private theorem formalAlgebra_globalSection_level (n : ℕ) (f : PowerSeries k) :
    let A := formalAlgebraSheaf D hproj sys
    let e_PS : PowerSeries k ≃+* Γ(Spec (.of (PowerSeries k)), ⊤) := (Scheme.ΓSpecIso (.of (PowerSeries k))).symm.commRingCatIsoToRingEquiv
    let ψ_inf : PowerSeries k →+* A.right.obj.obj (.op ⊤) := (A.hom.hom.app (.op ⊤)).hom.comp ((constCurve D (PowerSeries k)).str.appTop.hom.comp e_PS.toRingHom)
    formalModuleLevelSectionMap D hproj sys n ⊤ (ψ_inf f) =
      ((sys.defAt n).C_A.str.appTop).hom ((Scheme.ΓSpecIso (.of (TruncPoly k n))).inv.hom (truncToTruncPoly k n f)) := by
  intro A e_PS ψ_inf
  have hw : A.hom.hom.app (.op ⊤) ≫ (formalAlgebraLevelHom D hproj sys n).right.hom.app (.op ⊤) =
      ((sys.defAt n).cover.toHom ≫ powerSeriesToTruncImm D n).appTop :=
    congrArg (fun θ => θ.hom.app (.op ⊤)) (Under.w (formalAlgebraLevelHom D hproj sys n))
  have h1 := congrArg ((constCurve D (PowerSeries k)).str.appTop ≫ ·) hw
  have h2 := congrArg (·.hom (e_PS f)) h1
  have h3 := congrArg (fun m : CommRingCat.of (PowerSeries k) ⟶ Γ((sys.defAt n).C_A.toScheme, ⊤) => m.hom f)
    (appTop_level_comp_abs (constCurve D (PowerSeries k)).str (constCurve D (TruncPoly k n)).str
      (sys.defAt n).C_A.str (sys.defAt n).cover.toHom (powerSeriesToTruncImm D n)
      (CommRingCat.ofHom (truncToTruncPoly k n).toRingHom) (constCurveProj_comp_str D (truncToTruncPoly k n)) (sys.defAt n).cover.over)
  exact ((formalAlgebraLevelHom_app_apply D hproj sys n ⊤ (ψ_inf f)).symm.trans h2).trans h3

private theorem formalAlgebra_comp_u_top (n : ℕ) (s : Γ(formalModule D hproj sys, ⊤)) :
    let u_n := (sys.compatIso n).inv ≫ pullback.snd (Spec.map (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom)) (sys.defAt (n + 1)).C_A.str
    formalModuleLevelSectionMap D hproj sys n ⊤ s = u_n.appTop.hom (formalModuleLevelSectionMap D hproj sys (n + 1) ⊤ s) := by
  intro u_n; have hcomp := formalAlgebraLevelHom_comp_u D hproj sys n ⊤ s
  exact ((formalAlgebraLevelHom_app_apply D hproj sys n ⊤ s).symm.trans hcomp).trans
    (congrArg (·.hom (formalModuleLevelSectionMap D hproj sys (n + 1) ⊤ s)) (appLE_eq_appTop u_n _))

private theorem truncPoly_compat_of_pullback (n : ℕ) (a_n : TruncPoly k n) (a_n1 : TruncPoly k (n + 1))
    (h : ((sys.defAt n).C_A.str.appTop).hom ((Scheme.ΓSpecIso (.of (TruncPoly k n))).inv.hom a_n) =
      (((sys.compatIso n).inv ≫ pullback.snd (Spec.map (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom)) (sys.defAt (n + 1)).C_A.str).appTop).hom
        (((sys.defAt (n + 1)).C_A.str.appTop).hom ((Scheme.ΓSpecIso (.of (TruncPoly k (n + 1)))).inv.hom a_n1))) :
    TruncPoly.proj (k := k) (Nat.le_succ n) a_n1 = a_n := by
  have hinj := ((ConcreteCategory.isIso_iff_bijective _).mp (isIso_appTop_defAt sys n)).1
  let e_n : TruncPoly k n ≃+* Γ(Spec (.of (TruncPoly k n)), ⊤) := (Scheme.ΓSpecIso (.of (TruncPoly k n))).symm.commRingCatIsoToRingEquiv
  apply e_n.injective; apply hinj
  change ((sys.defAt n).C_A.str.appTop).hom ((Scheme.ΓSpecIso (.of (TruncPoly k n))).inv.hom _) =
    ((sys.defAt n).C_A.str.appTop).hom ((Scheme.ΓSpecIso (.of (TruncPoly k n))).inv.hom a_n)
  rw [h]; let u_n := (sys.compatIso n).inv ≫ pullback.snd (Spec.map (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom)) (sys.defAt (n + 1)).C_A.str
  have hsq := congrArg (fun m => m.appTop) (isPullback_compatIso sys n).w; rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hsq
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom)
  have hcomp_app : (Scheme.ΓSpecIso (.of (TruncPoly k (n + 1)))).inv ≫ (sys.defAt (n + 1)).C_A.str.appTop ≫ u_n.appTop =
      CommRingCat.ofHom (TruncPoly.proj (k := k) (Nat.le_succ n)).toRingHom ≫ (Scheme.ΓSpecIso (.of (TruncPoly k n))).inv ≫ (sys.defAt n).C_A.str.appTop := by
    rw [hsq, ← Category.assoc, ← hnat, Category.assoc]
  exact (congrArg (fun m : CommRingCat.of (TruncPoly k (n + 1)) ⟶ _ => m.hom a_n1) hcomp_app).symm

private theorem formalAlgebra_psi_injective :
    let A := formalAlgebraSheaf D hproj sys
    let e_PS : PowerSeries k ≃+* Γ(Spec (.of (PowerSeries k)), ⊤) := (Scheme.ΓSpecIso (.of (PowerSeries k))).symm.commRingCatIsoToRingEquiv
    let ψ_inf : PowerSeries k →+* A.right.obj.obj (.op ⊤) := (A.hom.hom.app (.op ⊤)).hom.comp ((constCurve D (PowerSeries k)).str.appTop.hom.comp e_PS.toRingHom)
    Function.Injective ψ_inf := by
  intro A e_PS ψ_inf f₁ f₂ hf; refine sub_eq_zero.mp ?_
  have hf' : ψ_inf (f₁ - f₂) = 0 := by rw [map_sub, hf, sub_self]
  have hker : f₁ - f₂ ∈ ⨅ n : ℕ, RingHom.ker (truncToTruncPoly k n).toRingHom := Ideal.mem_iInf.mpr fun n => by
    have hinj := ((ConcreteCategory.isIso_iff_bijective _).mp (isIso_appTop_defAt sys n)).1
    rw [RingHom.mem_ker]; apply (Scheme.ΓSpecIso (.of (TruncPoly k n))).symm.commRingCatIsoToRingEquiv.injective; apply hinj
    change ((sys.defAt n).C_A.str.appTop).hom ((Scheme.ΓSpecIso _).inv.hom (truncToTruncPoly k n (f₁ - f₂))) = ((sys.defAt n).C_A.str.appTop).hom ((Scheme.ΓSpecIso _).inv.hom 0)
    rw [map_zero, map_zero, ← formalAlgebra_globalSection_level D hproj sys n (f₁ - f₂), hf']; exact map_zero _
  rw [iInf_ker_truncToTruncPoly k] at hker; exact Ideal.mem_bot.mp hker

private theorem formalAlgebra_psi_surjective :
    let A := formalAlgebraSheaf D hproj sys
    let e_PS : PowerSeries k ≃+* Γ(Spec (.of (PowerSeries k)), ⊤) := (Scheme.ΓSpecIso (.of (PowerSeries k))).symm.commRingCatIsoToRingEquiv
    let ψ_inf : PowerSeries k →+* A.right.obj.obj (.op ⊤) := (A.hom.hom.app (.op ⊤)).hom.comp ((constCurve D (PowerSeries k)).str.appTop.hom.comp e_PS.toRingHom)
    Function.Surjective ψ_inf := by
  intro A e_PS ψ_inf s
  have hfn : ∀ n : ℕ, ∃ f : TruncPoly k n, ((sys.defAt n).C_A.str.appTop).hom ((Scheme.ΓSpecIso (.of (TruncPoly k n))).inv.hom f) =
      formalModuleLevelSectionMap D hproj sys n ⊤ s := fun n => by
    obtain ⟨y, hy⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (isIso_appTop_defAt sys n)).2 (formalModuleLevelSectionMap D hproj sys n ⊤ s)
    let e_n : TruncPoly k n ≃+* Γ(Spec (.of (TruncPoly k n)), ⊤) := (Scheme.ΓSpecIso (.of (TruncPoly k n))).symm.commRingCatIsoToRingEquiv
    exact ⟨e_n.symm y, by change ((sys.defAt n).C_A.str.appTop).hom (e_n (e_n.symm y)) = _; rw [e_n.apply_symm_apply, hy]⟩
  choose f_seq hf_seq using hfn
  obtain ⟨f_inf, hf_trunc⟩ := exists_powerSeries_of_compatible_trunc f_seq fun n =>
    truncPoly_compat_of_pullback D sys n (f_seq n) (f_seq (n + 1)) (by rw [hf_seq n, formalAlgebra_comp_u_top D hproj sys n s, ← hf_seq (n + 1)])
  exact ⟨f_inf, formalModule_eq_of_forall_level_top D hproj sys (ψ_inf f_inf) s fun n => by rw [formalAlgebra_globalSection_level D hproj sys n f_inf, hf_trunc n, hf_seq n]⟩

/-- The global-sections structure map of `relativeSpec (formalAlgebraSheaf D hproj sys)` over
`Spec k[[t]]` is an isomorphism. -/
theorem isIso_appTop_formalAlgebra :
    let A := formalAlgebraSheaf D hproj sys; let cov_inf := relativeSpecToBase A
    let str_inf := cov_inf ≫ (constCurve D (PowerSeries k)).str; IsIso str_inf.appTop := by
  intro A cov_inf str_inf; let D_inf := (constCurve D (PowerSeries k)).toScheme; let C_inf := relativeSpec A
  let φ_top : Γ(C_inf, ⊤) ⟶ (A.right.obj.obj (.op ⊤)) := (pushforwardAlgebraIso A).hom.right.hom.app (.op ⊤)
  have _ : IsIso φ_top := ⟨⟨(pushforwardAlgebraIso A).inv.right.hom.app (.op ⊤),
    congrArg (fun θ => θ.right.hom.app (.op ⊤)) (pushforwardAlgebraIso A).hom_inv_id, congrArg (fun θ => θ.right.hom.app (.op ⊤)) (pushforwardAlgebraIso A).inv_hom_id⟩⟩
  have hcov_str : (constCurve D (PowerSeries k)).str.appTop ≫ A.hom.hom.app (.op ⊤) = str_inf.appTop ≫ φ_top := by
    have hw := congrArg (fun ψ : D_inf.sheaf ⟶ A.right => ψ.hom.app (.op ⊤)) (Under.w (pushforwardAlgebraIso A).hom)
    change cov_inf.appTop ≫ φ_top = A.hom.hom.app (.op ⊤) at hw; rw [← hw, ← Category.assoc, ← Scheme.Hom.comp_appTop]
  let e_PS : PowerSeries k ≃+* Γ(Spec (.of (PowerSeries k)), ⊤) := (Scheme.ΓSpecIso (.of (PowerSeries k))).symm.commRingCatIsoToRingEquiv
  let ψ_inf : PowerSeries k →+* A.right.obj.obj (.op ⊤) := (A.hom.hom.app (.op ⊤)).hom.comp ((constCurve D (PowerSeries k)).str.appTop.hom.comp e_PS.toRingHom)
  have hbij : Function.Bijective (fun x => ψ_inf (e_PS.symm x)) :=
    Function.Bijective.comp ⟨formalAlgebra_psi_injective D hproj sys, formalAlgebra_psi_surjective D hproj sys⟩ e_PS.symm.bijective
  have hfun : ∀ x, ((constCurve D (PowerSeries k)).str.appTop ≫ A.hom.hom.app (.op ⊤)).hom x = ψ_inf (e_PS.symm x) := fun x => by
    change (A.hom.hom.app (.op ⊤)).hom ((constCurve D (PowerSeries k)).str.appTop.hom x) =
      (A.hom.hom.app (.op ⊤)).hom ((constCurve D (PowerSeries k)).str.appTop.hom (e_PS (e_PS.symm x)))
    rw [e_PS.apply_symm_apply]
  have hcomp_iso : IsIso (str_inf.appTop ≫ φ_top) := by
    rw [← hcov_str]; refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    exact ⟨fun x y h => hbij.1 ((hfun x).symm.trans (h.trans (hfun y))), fun y => let ⟨x, hx⟩ := hbij.2 y; ⟨x, (hfun x).trans hx⟩⟩
  exact IsIso.of_isIso_comp_right str_inf.appTop φ_top

set_option backward.isDefEq.respectTransparency false in
/-- A proper smooth morphism `X ⟶ Spec k[[t]]` with geometrically connected special fibre and
isomorphic global sections `k[[t]] ≅ Γ(X, ⊤)` is geometrically connected. -/
theorem geometricallyConnected_of_isProper_smooth_isIso_appTop
    {X : Scheme.{u}} (str : X ⟶ Spec (.of (PowerSeries k))) [IsProper str] [Smooth str]
    (hclosed : GeometricallyConnected (pullback.snd str (reductionPoint (powerSeriesAug k))))
    (happ : IsIso str.appTop) : GeometricallyConnected str := by
  let K := LaurentSeries k
  let j_eta : Spec (.of K) ⟶ Spec (.of (PowerSeries k)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) K))
  let X_eta := pullback str j_eta; let p_eta : X_eta ⟶ Spec (.of K) := pullback.snd str j_eta
  have _ : IsProper p_eta := inferInstance; have _ : Smooth p_eta := inferInstance
  have _ : GeometricallyReduced p_eta := AlgebraicGeometry.geometricallyReduced_of_smooth p_eta
  have _ : Flat j_eta := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors (PowerSeries k))))
  have _ : IsIso str.appTop := happ; have _ : CompactSpace X := (quasiCompact_iff_compactSpace str).mp inferInstance
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated str
  have hiso_push := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right (IsPullback.of_hasPullback str j_eta) (US := ⊤) (UT := ⊤)
    (UX := ⊤) (UY := ⊤) (by simp) (by simp) (by simp) (isAffineOpen_top _) (isAffineOpen_top _)
    (show IsCompact (X := X) (⊤ : X.Opens) from isCompact_univ) (show IsQuasiSeparated (α := X) (⊤ : X.Opens) from isQuasiSeparated_univ)
  rw [isIso_pushoutSection_iff] at hiso_push
  have hpo : IsPushout str.appTop j_eta.appTop (pullback.fst str j_eta).appTop p_eta.appTop := by
    simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using hiso_push
  have _ : IsIso p_eta.appTop := hpo.isIso_inr_of_isIso
  have _ : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ p_eta.appTop) := IsIso.comp_isIso
  have hgc_eta : GeometricallyConnected p_eta := (AlgebraicGeometry.isIso_globalSections_iff_geometricallyConnected K p_eta).mp inferInstance
  rw [geometricallyConnected_iff, AlgebraicGeometry.geometrically_iff_of_isClosedUnderIsomorphisms]
  intro Ω _ y; obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  by_cases hx : φ.hom PowerSeries.X = 0
  · let ψ : k →+* Ω := φ.hom.comp (algebraMap k (PowerSeries k))
    have hfac : φ = CommRingCat.ofHom (powerSeriesAug k).toRingHom ≫ CommRingCat.ofHom ψ := by
      apply CommRingCat.hom_ext; ext f
      obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff (f - PowerSeries.C (PowerSeries.constantCoeff f)) = 0 by simp)
      change φ.hom f = ψ (powerSeriesAug k f)
      conv_lhs => rw [eq_add_of_sub_eq' hg, map_add, map_mul, hx, zero_mul, add_zero]
      rfl
    rw [hfac, Spec.map_comp]
    let pbIso := (pullbackLeftPullbackSndIso str (reductionPoint (powerSeriesAug k)) (Spec.map (CommRingCat.ofHom ψ))).symm
    exact pbIso.hom.homeomorph.connectedSpace_iff.mpr
      (AlgebraicGeometry.pullback_of_geometrically hclosed.geometrically_connectedSpace Ω (Spec.map (CommRingCat.ofHom ψ)))
  · have hunit : ∀ r : nonZeroDivisors (PowerSeries k), IsUnit (φ.hom r) := fun r => by
      obtain ⟨m, hassoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero r.2) PowerSeries.X_irreducible
      obtain ⟨u, hu⟩ := hassoc.symm; rw [← hu, map_mul, map_pow]; exact ((IsUnit.mk0 _ hx).pow m).mul (u.isUnit.map φ.hom)
    let ψ : K →+* Ω := IsLocalization.lift hunit
    have hfac : φ = CommRingCat.ofHom (algebraMap (PowerSeries k) K) ≫ CommRingCat.ofHom ψ := by
      apply CommRingCat.hom_ext; ext f; exact (IsLocalization.lift_eq hunit f).symm
    rw [hfac, Spec.map_comp]
    let pbIso := (pullbackLeftPullbackSndIso str j_eta (Spec.map (CommRingCat.ofHom ψ))).symm
    exact pbIso.hom.homeomorph.connectedSpace_iff.mpr
      (AlgebraicGeometry.pullback_of_geometrically hgc_eta.geometrically_connectedSpace Ω (Spec.map (CommRingCat.ofHom ψ)))

end FormalGlobalSectionsAndConnectedness

end SimplyBranched.Deformation
