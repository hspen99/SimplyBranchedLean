/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.PadicTopology
public import SimplyBranched.Deformation.Definitions
public import SimplyBranched.Deformation.SimplyBranchedOpen
public import SimplyBranched.Deformation.MainTheoremPopescu
public import SimplyBranched.FixedSource.CurveFoundations
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.EtaleLocalStructure
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleAffineSpace
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.Normal
public import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint

/-!
# Passage from spread-out smooth base to connected normal component and `p`-adic density

This file completes the proof of Spencer's Theorem 2.7 / 1.1 from the Popescu spread-out
deformation constructed in `SimplyBranched.Deformation.MainTheoremPopescu`:

* `SimplyBranched.Deformation.theorem_2_7_of_formal_deformation`: given a formal deformation `𝒟inf`
  over `K[[t]]` whose generic fibre over `K((t))` is simply branched (with `K` a complete
  nontrivially normed field of characteristic zero), restricts the spread-out family `(S, strS)` to
  the connected component `T` of `s₀` inside an étale-affine-space neighbourhood `U`, shows `T`
  is smooth and geometrically integral over `K`, proves the simply branched Zariski open
  `T' ⊆ T` is nonempty (containing `t_η`) and `p`-adically dense at `t₀` by pulling back along
  a local `p`-adic section of `T ⟶ 𝔸ᵈ_K` and intersecting with `Padic.dense_zariskiOpen_affineSpace`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

universe u

namespace SimplyBranched.Deformation

/-! ### Part 1: Nonzero polynomial-multiple relation for étale maps of domains -/

private theorem exists_nonzero_multiple_dvd_of_etale {A R : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsDomain A] [IsDomain R]
    [Algebra.Etale A R] {f : R} (hf : f ≠ 0) :
    ∃ (d₀ : A) (r : R), d₀ ≠ 0 ∧ algebraMap A R d₀ = f * r := by
  have hinj : Function.Injective (algebraMap A R) := algebraMap_injective_of_flat_of_isDomain
  let K_A := FractionRing A
  let K_R := FractionRing R
  let g_A : A →+* K_R := (algebraMap R K_R).comp (algebraMap A R)
  have hg_A_inj : Function.Injective g_A := (IsFractionRing.injective R K_R).comp hinj
  let φ_K : K_A →+* K_R := IsFractionRing.lift hg_A_inj
  let _ : Algebra K_A K_R := φ_K.toAlgebra
  have hφ_comp : ∀ a : A, algebraMap K_A K_R (algebraMap A K_A a) =
      algebraMap R K_R (algebraMap A R a) := fun a =>
    IsLocalization.lift_eq (M := nonZeroDivisors A) (g := g_A) _ a
  let _ : IsScalarTower A K_A K_R :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (IsScalarTower.algebraMap_apply A R K_R a).trans (hφ_comp a).symm
  have _ : Algebra.Etale K_A (K_A ⊗[A] R) := inferInstance
  obtain ⟨ι, _, Ai, _, _, e_prod, hAi⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K_A (K_A ⊗[A] R)).mp inferInstance
  have _ : ∀ i, Module.Finite K_A (Ai i) := fun i => (hAi i).1
  have _ : Module.Finite K_A (Π i, Ai i) := Module.Finite.pi
  have _ : Module.Finite K_A (K_A ⊗[A] R) := Module.Finite.equiv e_prod.symm.toLinearEquiv
  have hint : IsIntegral K_A (1 ⊗ₜ[A] f : K_A ⊗[A] R) :=
    (Algebra.IsIntegral.of_finite K_A (K_A ⊗[A] R)).isIntegral _
  obtain ⟨P, hP_monic, hP_eval⟩ := hint
  let g_R : R →ₐ[A] K_R := (Algebra.ofId R K_R).restrictScalars A
  let ψ : (K_A ⊗[A] R) →ₐ[A] K_R :=
    Algebra.TensorProduct.lift ((Algebra.ofId K_A K_R).restrictScalars A) g_R
      fun _ _ => Commute.all _ _
  have hψ_comp : ψ.toRingHom.comp (algebraMap K_A (K_A ⊗[A] R)) = algebraMap K_A K_R := by
    ext x
    change ψ (x ⊗ₜ[A] 1) = algebraMap K_A K_R x
    dsimp only [ψ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  have hψ_f : ψ (1 ⊗ₜ[A] f) = algebraMap R K_R f := by
    dsimp only [ψ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  have hP_KR : Polynomial.eval₂ (algebraMap K_A K_R) (algebraMap R K_R f) P = 0 := by
    have h0 := congrArg ψ.toRingHom hP_eval
    rw [Polynomial.hom_eval₂, hψ_comp, show ψ.toRingHom (1 ⊗ₜ[A] f) = algebraMap R K_R f from hψ_f,
      map_zero] at h0
    exact h0
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) P.support P.coeff
  let c : ℕ → A := fun i => if hi : i ∈ P.support then (hs i hi).choose else 0
  have hc : ∀ i ∈ P.support, algebraMap A K_A (c i) = (s : A) • P.coeff i := by
    intro i hi
    simp only [c, hi, ↓reduceDIte]
    exact (hs i hi).choose_spec
  let Q : Polynomial A := ∑ i ∈ P.support, Polynomial.monomial i (c i)
  have hQ_coeff : ∀ i, Q.coeff i = if i ∈ P.support then c i else 0 := by
    intro i
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    exact Finset.sum_ite_eq' P.support i c
  have hQ_ne : Q ≠ 0 := by
    have hdeg_mem : P.natDegree ∈ P.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_monic.ne_zero)
    intro h0
    have hc_eq : algebraMap A K_A (Q.coeff P.natDegree) = algebraMap A K_A (s : A) := by
      simp only [hQ_coeff, hdeg_mem, ↓reduceIte, hc P.natDegree hdeg_mem,
        show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff, Algebra.smul_def, mul_one]
    rw [h0, Polynomial.coeff_zero, map_zero] at hc_eq
    have hs_zero : (s : A) = 0 := (IsFractionRing.injective A K_A) (hc_eq.symm.trans (map_zero _).symm)
    exact nonZeroDivisors.coe_ne_zero s hs_zero
  have hQ_map : Q.map (algebraMap A K_A) = Polynomial.C (algebraMap A K_A (s : A)) * P := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hQ_coeff]
    by_cases hi : i ∈ P.support
    · simp only [hi, ↓reduceIte]
      rw [hc i hi, Algebra.smul_def]
    · simp only [hi, ↓reduceIte]
      rw [Polynomial.notMem_support_iff.mp hi, map_zero, mul_zero]
  have hQ_R : Polynomial.eval₂ (algebraMap A R) f Q = 0 := by
    apply IsFractionRing.injective R K_R
    rw [Polynomial.hom_eval₂,
      show (algebraMap R K_R).comp (algebraMap A R) = algebraMap A K_R from
        RingHom.ext fun a => (IsScalarTower.algebraMap_apply A R K_R a).symm,
      map_zero]
    have h1 : Polynomial.eval₂ (algebraMap A K_R) (algebraMap R K_R f) Q =
        Polynomial.eval₂ (algebraMap K_A K_R) (algebraMap R K_R f)
          (Q.map (algebraMap A K_A)) := by
      rw [Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext (IsScalarTower.algebraMap_apply A K_A K_R)
    rw [h1, hQ_map, Polynomial.eval₂_mul, Polynomial.eval₂_C, hP_KR, mul_zero]
  let k := Q.natTrailingDegree
  have hk_ne : Q.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ_ne
  have hk_le : k ≤ Q.natDegree :=
    Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  have hsum : ∑ i ∈ Finset.range (Q.natDegree + 1), algebraMap A R (Q.coeff i) * f ^ i = 0 := by
    simpa only [Polynomial.eval₂_eq_sum_range] using hQ_R
  have hsplit : Q.natDegree + 1 = k + (Q.natDegree - k + 1) := by omega
  rw [hsplit, Finset.sum_range_add] at hsum
  have hlow : ∑ i ∈ Finset.range k, algebraMap A R (Q.coeff i) * f ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hi), map_zero, zero_mul]
  rw [hlow, zero_add] at hsum
  have hpow : ∑ j ∈ Finset.range (Q.natDegree - k + 1),
      algebraMap A R (Q.coeff (k + j)) * f ^ (k + j) =
      f ^ k * ∑ j ∈ Finset.range (Q.natDegree - k + 1),
        algebraMap A R (Q.coeff (k + j)) * f ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hpow, mul_eq_zero] at hsum
  have htail : ∑ j ∈ Finset.range (Q.natDegree - k + 1),
      algebraMap A R (Q.coeff (k + j)) * f ^ j = 0 :=
    hsum.resolve_left (pow_ne_zero k hf)
  rw [Finset.sum_range_succ'] at htail
  simp only [add_zero, pow_zero, mul_one] at htail
  have htail' :
      ∑ j ∈ Finset.range (Q.natDegree - k), algebraMap A R (Q.coeff (k + (j + 1))) * f ^ (j + 1) =
      f * ∑ j ∈ Finset.range (Q.natDegree - k),
        algebraMap A R (Q.coeff (k + (j + 1))) * f ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    ring
  rw [htail'] at htail
  refine ⟨Q.coeff k, -∑ j ∈ Finset.range (Q.natDegree - k),
    algebraMap A R (Q.coeff (k + (j + 1))) * f ^ j, hk_ne, ?_⟩
  rw [add_comm] at htail
  exact (eq_neg_of_add_eq_zero_left htail).trans (by ring)

/-! ### Part 2: Restricting to the connected component and proving `Theorem 2.7` -/

private lemma connectedSpace_of_openImmersion_connectedComponent {U : Scheme.{u}}
    (u₀ : U) (hopen : IsOpen (connectedComponent u₀)) :
    ConnectedSpace ((⟨connectedComponent u₀, hopen⟩ : U.Opens) : Scheme.{u}) := by
  let V : U.Opens := ⟨connectedComponent u₀, hopen⟩
  have hconn : _root_.IsConnected (connectedComponent u₀) := isConnected_connectedComponent
  have hu₀_range : u₀ ∈ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact mem_connectedComponent
  obtain ⟨v₀, _⟩ := hu₀_range
  exact
    { isPreconnected_univ := by
        rw [← (V.ι.isOpenEmbedding.isInducing).isPreconnected_image, Set.image_univ,
          Scheme.Opens.range_ι]
        exact hconn.isPreconnected
      toNonempty := ⟨v₀⟩ }

private lemma isAffineOpen_of_isClopen {U : Scheme.{u}} [IsAffine U]
    (V : U.Opens) (hcl : IsClopen (V : Set U)) : IsAffineOpen V := by
  let e := U.isoSpec.hom.homeomorph
  have hcl' : IsClopen (e '' (V : Set U)) :=
    ⟨e.isClosed_image.mpr hcl.1, e.isOpen_image.mpr hcl.2⟩
  obtain ⟨idemp, _, heq⟩ := PrimeSpectrum.isClopen_iff.mp hcl'
  have hV_eq : V = U.basicOpen idemp := by
    rw [← Scheme.map_PrimeSpectrum_basicOpen_of_affine U idemp]
    ext x
    change x ∈ (V : Set U) ↔ e x ∈ (PrimeSpectrum.basicOpen idemp : Set (PrimeSpectrum Γ(U, ⊤)))
    rw [← heq]
    exact e.injective.mem_set_image.symm
  rw [hV_eq]
  exact (isAffineOpen_top U).basicOpen idemp

private def pullbackCompIso {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (p : W ⟶ Z) :
    pullback f (pullback.fst g p) ≅ pullback (f ≫ g) p where
  hom := pullback.lift (pullback.fst f _) (pullback.snd f _ ≫ pullback.snd g p) (by
    rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition, Category.assoc])
  inv := pullback.lift (pullback.fst (f ≫ g) p)
    (pullback.lift (pullback.fst (f ≫ g) p ≫ f) (pullback.snd (f ≫ g) p)
      (by rw [Category.assoc, pullback.condition]))
    (by rw [pullback.lift_fst])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · apply pullback.hom_ext <;> simp [pullback.condition]
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

private lemma pullbackCompIso_hom_fst {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (p : W ⟶ Z) :
    (pullbackCompIso f g p).hom ≫ pullback.fst (f ≫ g) p = pullback.fst f (pullback.fst g p) :=
  pullback.lift_fst _ _ _

private lemma pullbackCompIso_hom_snd {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (p : W ⟶ Z) :
    (pullbackCompIso f g p).hom ≫ pullback.snd (f ≫ g) p =
      pullback.snd f (pullback.fst g p) ≫ pullback.snd g p :=
  pullback.lift_snd _ _ _

private lemma pullbackComp_hom_ext {X Y Z W A : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (p : W ⟶ Z)
    (u v : A ⟶ pullback f (pullback.fst g p))
    (hfst : u ≫ pullback.fst f (pullback.fst g p) = v ≫ pullback.fst f (pullback.fst g p))
    (hsnd : u ≫ (pullback.snd f (pullback.fst g p) ≫ pullback.snd g p) =
      v ≫ (pullback.snd f (pullback.fst g p) ≫ pullback.snd g p)) : u = v := by
  apply pullback.hom_ext hfst
  apply pullback.hom_ext
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hfst,
      Category.assoc, pullback.condition, ← Category.assoc]
  · rw [Category.assoc, Category.assoc]; exact hsnd

private def restrictBaseChangeIso {K : Type u} [Field K] (D : SmoothCurve K)
    {S T : Scheme.{u}} (strS : S ⟶ Spec (.of K)) (ι : T ⟶ S) :
    ((D.toRelativeSmoothCurve.baseChange strS).baseChange ι).toScheme ≅
      (D.toRelativeSmoothCurve.baseChange (ι ≫ strS)).toScheme :=
  pullbackCompIso ι strS D.str

private theorem restrictFibreIso {K : Type u} [Field K] {D : SmoothCurve K}
    {S T : Scheme.{u}} (strS : S ⟶ Spec (.of K)) (ι : T ⟶ S)
    {qS : RelativeSmoothCurve S}
    (covS : RelativeCurveCover S qS (D.toRelativeSmoothCurve.baseChange strS))
    (covT : RelativeCurveCover T (qS.baseChange ι) (D.toRelativeSmoothCurve.baseChange (ι ≫ strS)))
    (hcovT : covT.toHom = (covS.baseChange ι).toHom ≫ (restrictBaseChangeIso D strS ι).hom)
    {F : Type u} [Field F] (y : Spec (.of F) ⟶ T) (y_S : Spec (.of F) ⟶ S) (hy : y ≫ ι = y_S) :
    ∃ (eC : ((qS.baseChange ι).fibre y).toScheme ≅ (qS.fibre y_S).toScheme)
      (eD : ((D.toRelativeSmoothCurve.baseChange (ι ≫ strS)).fibre y).toScheme ≅
        ((D.toRelativeSmoothCurve.baseChange strS).fibre y_S).toScheme),
      eC.hom ≫ (qS.fibre y_S).str = ((qS.baseChange ι).fibre y).str ∧
      eD.hom ≫ ((D.toRelativeSmoothCurve.baseChange strS).fibre y_S).str =
        ((D.toRelativeSmoothCurve.baseChange (ι ≫ strS)).fibre y).str ∧
      (covT.fibre y).toHom ≫ eD.hom = eC.hom ≫ (covS.fibre y_S).toHom ∧
      eD.hom ≫ pullback.snd y_S (D.toRelativeSmoothCurve.baseChange strS).str ≫
          pullback.snd strS D.str =
        pullback.snd y (D.toRelativeSmoothCurve.baseChange (ι ≫ strS)).str ≫
          pullback.snd (ι ≫ strS) D.str := by
  subst hy
  let qT := qS.baseChange ι
  let D_S := D.toRelativeSmoothCurve.baseChange strS
  let D_T := D.toRelativeSmoothCurve.baseChange (ι ≫ strS)
  let eC : (qT.fibre y).toScheme ≅ (qS.fibre (y ≫ ι)).toScheme := pullbackCompIso y ι qS.str
  let eD : (D_T.fibre y).toScheme ≅ (D_S.fibre (y ≫ ι)).toScheme :=
    pullbackCompIso y (ι ≫ strS) D.str ≪≫
      eqToIso (congrArg (fun k => pullback k D.str) (Category.assoc y ι strS).symm) ≪≫
      (pullbackCompIso (y ≫ ι) strS D.str).symm
  have heC_fst : eC.hom ≫ (qS.fibre (y ≫ ι)).str = (qT.fibre y).str :=
    pullbackCompIso_hom_fst y ι qS.str
  have hfst_eq : ∀ (f g : Spec (.of F) ⟶ Spec (.of K)) (hf : f = g),
      (eqToIso (congrArg (fun k => pullback k D.str) hf)).hom ≫ pullback.fst g D.str =
        pullback.fst f D.str := by
    intro f g hf
    subst hf
    simp
  have hsnd_eq : ∀ (f g : Spec (.of F) ⟶ Spec (.of K)) (hf : f = g),
      (eqToIso (congrArg (fun k => pullback k D.str) hf)).hom ≫ pullback.snd g D.str =
        pullback.snd f D.str := by
    intro f g hf
    subst hf
    simp
  have heD_fst : eD.hom ≫ (D_S.fibre (y ≫ ι)).str = (D_T.fibre y).str := by
    have hinv_fst : (pullbackCompIso (y ≫ ι) strS D.str).inv ≫
        pullback.fst (y ≫ ι) (pullback.fst strS D.str) = pullback.fst ((y ≫ ι) ≫ strS) D.str :=
      pullback.lift_fst _ _ _
    change ((pullbackCompIso y (ι ≫ strS) D.str).hom ≫
        (eqToIso _).hom ≫ (pullbackCompIso (y ≫ ι) strS D.str).inv) ≫
        pullback.fst (y ≫ ι) (pullback.fst strS D.str) = _
    rw [Category.assoc, Category.assoc, hinv_fst, hfst_eq _ _ (Category.assoc y ι strS).symm]
    exact pullbackCompIso_hom_fst y (ι ≫ strS) D.str
  have heD_snd : eD.hom ≫ pullback.snd (y ≫ ι) D_S.str ≫ pullback.snd strS D.str =
      pullback.snd y D_T.str ≫ pullback.snd (ι ≫ strS) D.str := by
    have hinv_snd : (pullbackCompIso (y ≫ ι) strS D.str).inv ≫
        pullback.snd (y ≫ ι) (pullback.fst strS D.str) ≫ pullback.snd strS D.str =
        pullback.snd ((y ≫ ι) ≫ strS) D.str := by
      rw [← pullbackCompIso_hom_snd, Iso.inv_hom_id_assoc]
    change ((pullbackCompIso y (ι ≫ strS) D.str).hom ≫
        (eqToIso _).hom ≫ (pullbackCompIso (y ≫ ι) strS D.str).inv) ≫
        pullback.snd (y ≫ ι) (pullback.fst strS D.str) ≫ pullback.snd strS D.str = _
    rw [Category.assoc, Category.assoc, hinv_snd, hsnd_eq _ _ (Category.assoc y ι strS).symm]
    exact pullbackCompIso_hom_snd y (ι ≫ strS) D.str
  refine ⟨eC, eD, heC_fst, heD_fst, ?_, heD_snd⟩
  refine pullbackComp_hom_ext (y ≫ ι) strS D.str _ _ ?_ ?_
  · change ((covT.fibre y).toHom ≫ eD.hom) ≫ (D_S.fibre (y ≫ ι)).str =
      (eC.hom ≫ (covS.fibre (y ≫ ι)).toHom) ≫ (D_S.fibre (y ≫ ι)).str
    rw [Category.assoc, heD_fst, (covT.fibre y).over, Category.assoc,
      (covS.fibre (y ≫ ι)).over, heC_fst]
  · have s1 : ((covT.fibre y).toHom ≫ eD.hom) ≫
        (pullback.snd (y ≫ ι) D_S.str ≫ pullback.snd strS D.str) =
        (covT.fibre y).toHom ≫ (pullback.snd y D_T.str ≫ pullback.snd (ι ≫ strS) D.str) :=
      (Category.assoc _ _ _).trans (congrArg ((covT.fibre y).toHom ≫ ·) heD_snd)
    have s2 : (covT.fibre y).toHom ≫ (pullback.snd y D_T.str ≫ pullback.snd (ι ≫ strS) D.str) =
        (pullback.snd y qT.str ≫ covT.toHom) ≫ pullback.snd (ι ≫ strS) D.str :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd (ι ≫ strS) D.str)
        (RelativeCurveCover.isPullback_baseChangeRelCover y covT).w.symm)
    have s3 : (pullback.snd y qT.str ≫ covT.toHom) ≫ pullback.snd (ι ≫ strS) D.str =
        (pullback.snd y qT.str ≫ (covS.baseChange ι).toHom) ≫
          (pullback.snd ι D_S.str ≫ pullback.snd strS D.str) :=
      (congrArg (fun k => (pullback.snd y qT.str ≫ k) ≫ pullback.snd (ι ≫ strS) D.str) hcovT).trans
        ((congrArg (· ≫ pullback.snd (ι ≫ strS) D.str) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).trans
            (congrArg ((pullback.snd y qT.str ≫ (covS.baseChange ι).toHom) ≫ ·)
              (pullbackCompIso_hom_snd ι strS D.str))))
    have s4 : (pullback.snd y qT.str ≫ (covS.baseChange ι).toHom) ≫
        (pullback.snd ι D_S.str ≫ pullback.snd strS D.str) =
        (pullback.snd y qT.str ≫ pullback.snd ι qS.str) ≫
          (covS.toHom ≫ pullback.snd strS D.str) :=
      (Category.assoc (pullback.snd y qT.str ≫ (covS.baseChange ι).toHom)
        (pullback.snd ι D_S.str) (pullback.snd strS D.str)).symm.trans
        ((congrArg (· ≫ pullback.snd strS D.str)
          ((Category.assoc (pullback.snd y qT.str) (covS.baseChange ι).toHom
              (pullback.snd ι D_S.str)).trans
            (congrArg (pullback.snd y qT.str ≫ ·)
              (RelativeCurveCover.isPullback_baseChangeRelCover ι covS).w.symm))).trans
          ((congrArg (· ≫ pullback.snd strS D.str) (Category.assoc _ _ _).symm).trans
            (Category.assoc _ _ _)))
    have s5 : (pullback.snd y qT.str ≫ pullback.snd ι qS.str) ≫
        (covS.toHom ≫ pullback.snd strS D.str) =
        (eC.hom ≫ (covS.fibre (y ≫ ι)).toHom) ≫
          (pullback.snd (y ≫ ι) D_S.str ≫ pullback.snd strS D.str) :=
      (congrArg (· ≫ (covS.toHom ≫ pullback.snd strS D.str))
        (pullbackCompIso_hom_snd y ι qS.str).symm).trans
        ((Category.assoc eC.hom (pullback.snd (y ≫ ι) qS.str) _).trans
          ((congrArg (eC.hom ≫ ·)
            ((Category.assoc (pullback.snd (y ≫ ι) qS.str) covS.toHom (pullback.snd strS D.str)).symm.trans
              ((congrArg (· ≫ pullback.snd strS D.str)
                (RelativeCurveCover.isPullback_baseChangeRelCover (y ≫ ι) covS).w).trans
                (Category.assoc (covS.fibre (y ≫ ι)).toHom (pullback.snd (y ≫ ι) D_S.str)
                  (pullback.snd strS D.str))))).trans
            (Category.assoc eC.hom (covS.fibre (y ≫ ι)).toHom
              (pullback.snd (y ≫ ι) D_S.str ≫ pullback.snd strS D.str)).symm))
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- **Spencer Theorem 2.7 / 1.1 (descent and `p`-adic density half).** Given a formal deformation
`𝒟inf` over `K[[t]]` whose generic fibre over `K((t))` is simply branched, there exists a smooth
geometrically integral `K`-scheme `(T, strT)`, a `K`-point `t₀`, a relative smooth curve `qT`
matching `C` at `t₀`, a finite flat cover `covT` matching `π` at `t₀`, and a Zariski open `T' ⊆ T`
over which every `K`-fibre is simply branched and which meets every `p`-adic neighbourhood of `t₀`. -/
theorem theorem_2_7_of_formal_deformation {K : Type u}
    [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {C D : SmoothCurve K} (π : CurveCover K C D)
    (𝒟inf : DeformationOver π (powerSeriesAug K))
    (hη_sb : (𝒟inf.cover.fibre
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K))))).IsSimplyBranched) :
    ∃ (T : Scheme.{u}) (strT : T ⟶ Spec (.of K)) (_instSm : Smooth strT)
      (_instGI : GeometricallyIntegral strT)
      (t₀ : SimplyBranched.Padic.KPointOver strT) (qT : RelativeSmoothCurve T)
      (covT : RelativeCurveCover T qT (D.toRelativeSmoothCurve.baseChange strT))
      (eC : (qT.fibre t₀.1).toScheme ≅ C.toScheme),
      eC.hom ≫ C.str = (qT.fibre t₀.1).str ∧
      (covT.fibre t₀.1).toHom ≫
        (pullback.snd t₀.1 (D.toRelativeSmoothCurve.baseChange strT).str ≫
          pullback.snd strT D.str) = eC.hom ≫ π.toHom ∧
      ∃ T' : T.Opens,
        (∀ t : SimplyBranched.Padic.KPointOver strT,
          t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ T' → (covT.fibre t.1).IsSimplyBranched) ∧
        (∀ W : Set (SimplyBranched.Padic.KPointOver strT),
          @IsOpen _ (SimplyBranched.Padic.padicTopology strT) W → t₀ ∈ W →
          ∃ t ∈ W, t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ T') := by
  obtain ⟨data⟩ := spread_out_formal_deformation π 𝒟inf hη_sb
  let S := data.S
  let strS := data.strS
  let s₀ := data.s₀
  let qS := data.qS
  let covS := data.covS
  -- Step 1: étale chart to affine space at `s₀`
  let V_top : (Spec (.of K)).Opens := ⊤
  obtain ⟨d, U, hUaff, hs₀U, hUV, π_U, hπ_U_et, hπ_U_comp⟩ :=
    exists_affine_open_etale_affineSpace strS (s₀.1 (SimplyBranched.Padic.specFieldPoint K))
      V_top (isAffineOpen_top _) (by simp [V_top])
      (InfinitesimalLifting.smoothAt_of_smooth strS (s₀.1 (SimplyBranched.Padic.specFieldPoint K)))
  let s₀U : U.toScheme := ⟨s₀.1 (SimplyBranched.Padic.specFieldPoint K), hs₀U⟩
  have _ : IsAffine U.toScheme := hUaff
  have _ : IsLocallyNoetherian U.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ strS)
  have _ : IsNoetherian U.toScheme := ⟨⟩
  have _ : Finite (_root_.ConnectedComponents U.toScheme) :=
    Stacks.AlgebraicGeometry.ProperGeomConnected.finite_connectedComponents_of_noetherianSpace
  have hC_open : IsOpen (connectedComponent s₀U) :=
    Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite s₀U
  let T_open : U.toScheme.Opens := ⟨connectedComponent s₀U, hC_open⟩
  have hT_aff_open : IsAffineOpen T_open :=
    isAffineOpen_of_isClopen T_open ⟨isClosed_connectedComponent, hC_open⟩
  -- Step 2: form `T`, `strT`, `t₀`, `e_T`, `GeometricallyIntegral strT`, `IsDomain Γ(T, ⊤)`
  let T : Scheme.{u} := T_open.toScheme
  let ι_TS : T ⟶ S := T_open.ι ≫ U.ι
  let strT : T ⟶ Spec (.of K) := ι_TS ≫ strS
  have _ : IsAffine T := hT_aff_open
  have _ : IsOpenImmersion ι_TS := inferInstance
  have hSmT : Smooth strT := inferInstance
  have _ : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian strT
  have _ : ConnectedSpace T := connectedSpace_of_openImmersion_connectedComponent s₀U hC_open
  let n := ULift.{u} (Fin d)
  let A_space := 𝔸(n; Spec (.of K))
  let str𝔸 : A_space ⟶ Spec (.of K) := A_space ↘ Spec (.of K)
  have _ : IsIso V_top.ι := inferInstanceAs (IsIso (Scheme.topIso (Spec (.of K))).hom)
  have _ : IsIso (AffineSpace.map n V_top.ι) := by
    refine ⟨⟨AffineSpace.map n (inv V_top.ι), ?_, ?_⟩⟩ <;>
    · rw [← AffineSpace.map_comp]; simp
  let e_T : T ⟶ A_space := T_open.ι ≫ π_U ≫ AffineSpace.map n V_top.ι
  have he_T_et : Etale e_T := inferInstance
  have he_T_comp : e_T ≫ str𝔸 = strT := by
    dsimp only [e_T, strT, ι_TS]
    rw [Category.assoc, Category.assoc, AffineSpace.map_over, ← Category.assoc π_U, hπ_U_comp,
      Scheme.Hom.resLE_comp_ι, Category.assoc]
  have ht₀_sub : Set.range s₀.1.base ⊆ Set.range ι_TS.base := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (SimplyBranched.Padic.specFieldPoint K)]
    exact ⟨⟨s₀U, mem_connectedComponent⟩, rfl⟩
  let t₀ : SimplyBranched.Padic.KPointOver strT :=
    ⟨IsOpenImmersion.lift ι_TS s₀.1 ht₀_sub, by
      dsimp only [strT]
      rw [← Category.assoc, IsOpenImmersion.lift_fac, s₀.2]⟩
  have ht₀_ι : t₀.1 ≫ ι_TS = s₀.1 := IsOpenImmersion.lift_fac _ _ _
  have _ : LocallyOfFiniteType strT := inferInstance
  have _ : QuasiCompact strT := inferInstance
  have _ : GeometricallyConnected strT :=
    geometricallyConnected_of_connectedSpace_of_section strT t₀.1 t₀.2
  have _ : GeometricallyIrreducible strT :=
    geometricallyIrreducible_of_geometricallyConnected_of_smooth strT inferInstance
  have _ : GeometricallyReduced strT := geometricallyReduced_of_smooth strT
  have hGI : GeometricallyIntegral strT :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible strT
  have _ : IsIntegral T := GeometricallyIntegral.isIntegral_of_subsingleton strT
  have _ : IsDomain Γ(T, ⊤) :=
    (affine_isIntegral_iff Γ(T, ⊤)).mp (IsIntegral.of_isIso T.isoSpec.hom)
  -- Step 3: restrict `qS`, `covS`, `eC` to `T` and define simply branched open `T'`
  let qT := qS.baseChange ι_TS
  let D_S := D.toRelativeSmoothCurve.baseChange strS
  let D_T := D.toRelativeSmoothCurve.baseChange strT
  let isoDT := restrictBaseChangeIso D strS ι_TS
  have hDT_fst : isoDT.hom ≫ D_T.str = (D_S.baseChange ι_TS).str :=
    pullbackCompIso_hom_fst ι_TS strS D.str
  let covT : RelativeCurveCover T qT D_T :=
    { toHom := (covS.baseChange ι_TS).toHom ≫ isoDT.hom
      «over» := by rw [Category.assoc, hDT_fst, (covS.baseChange ι_TS).over]
      finite := inferInstance
      flat := inferInstance
      lfp := inferInstance
      deg := (covS.baseChange ι_TS).deg
      deg_pos := (covS.baseChange ι_TS).deg_pos
      finrank_eq := fun p => by
        have hpb : IsPullback (𝟙 _) ((covS.baseChange ι_TS).toHom ≫ isoDT.hom)
            (covS.baseChange ι_TS).toHom isoDT.inv :=
          IsPullback.of_horiz_isIso
            ⟨by rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
        rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb p, (covS.baseChange ι_TS).finrank_eq] }
  obtain ⟨eC_0, eD_0, heC0_str, _, he0_cov, he0_proj⟩ :=
    restrictFibreIso strS ι_TS covS covT rfl t₀.1 s₀.1 ht₀_ι
  let eC : (qT.fibre t₀.1).toScheme ≅ C.toScheme := eC_0 ≪≫ data.eC
  have heC_str : eC.hom ≫ C.str = (qT.fibre t₀.1).str := by
    dsimp only [eC, Iso.trans_hom]
    rw [Category.assoc, data.eC_str, heC0_str]
  have heC_cov : (covT.fibre t₀.1).toHom ≫ (pullback.snd t₀.1 D_T.str ≫ pullback.snd strT D.str) =
      eC.hom ≫ π.toHom := by
    dsimp only [eC, Iso.trans_hom]
    exact (congrArg ((covT.fibre t₀.1).toHom ≫ ·) he0_proj.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (pullback.snd s₀.1 D_S.str ≫ pullback.snd strS D.str)) he0_cov).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (eC_0.hom ≫ ·) data.eC_cov).trans (Category.assoc _ _ _).symm))))
  let T' : T.Opens :=
    ⟨{ t : T | (covT.fibre (T.fromSpecResidueField t)).IsSimplyBranched },
      SimplyBranched.isOpen_simplyBranched strT covT⟩
  have hT'_sb : ∀ t : SimplyBranched.Padic.KPointOver strT,
      t.1 (SimplyBranched.Padic.specFieldPoint K) ∈ T' → (covT.fibre t.1).IsSimplyBranched := by
    intro t ht
    have hpt : t.1 (IsLocalRing.closedPoint K) =
        t.1 (SimplyBranched.Padic.specFieldPoint K) :=
      congrArg t.1 (Subsingleton.elim _ _)
    let _ : Algebra (T.residueField (t.1 (SimplyBranched.Padic.specFieldPoint K))) K :=
      ((T.residueFieldCongr hpt).inv ≫
        T.descResidueField (Scheme.stalkClosedPointTo t.1)).hom.toAlgebra
    have hfac : Spec.map (CommRingCat.ofHom
          (algebraMap (T.residueField (t.1 (SimplyBranched.Padic.specFieldPoint K))) K)) ≫
        T.fromSpecResidueField (t.1 (SimplyBranched.Padic.specFieldPoint K)) = t.1 := by
      have halg_map : CommRingCat.ofHom
            (algebraMap (T.residueField (t.1 (SimplyBranched.Padic.specFieldPoint K))) K) =
          (T.residueFieldCongr hpt).inv ≫
            T.descResidueField (Scheme.stalkClosedPointTo t.1) :=
        CommRingCat.hom_ext rfl
      rw [halg_map, Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_inv,
        Scheme.residueFieldCongr_fromSpecResidueField]
      exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T t.1
    have hiff := @fibre_baseChange_isSimplyBranched_iff _ _ _ covT
      (T.residueField (t.1 (SimplyBranched.Padic.specFieldPoint K))) K _ _ _
      (T.fromSpecResidueField (t.1 (SimplyBranched.Padic.specFieldPoint K)))
    dsimp only at hiff
    rw [← hfac]
    exact hiff.mp ht
  -- Step 4: show `t_η ∈ T'` and deduce `p`-adic density at `t₀`
  have hs_η_mem : data.s_η ∈ Set.range ι_TS.base := by
    by_contra hnot
    have hVS_open : IsOpen (Set.range ι_TS.base) := ι_TS.isOpenEmbedding.isOpen_range
    have hcl : closure ({data.s_η} : Set S) ⊆ (Set.range ι_TS.base)ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hnot) hVS_open.isClosed_compl
    exact hcl data.s₀_mem_closure ⟨⟨s₀U, mem_connectedComponent⟩, rfl⟩
  obtain ⟨t_η, ht_η⟩ := hs_η_mem
  have ht_η_T' : t_η ∈ T' := by
    let _ : Algebra (S.residueField data.s_η) (T.residueField t_η) :=
      ((S.residueFieldCongr ht_η).inv ≫ ι_TS.residueFieldMap t_η).hom.toAlgebra
    have halg_map : CommRingCat.ofHom (algebraMap (S.residueField data.s_η) (T.residueField t_η)) =
        (S.residueFieldCongr ht_η).inv ≫ ι_TS.residueFieldMap t_η :=
      CommRingCat.hom_ext rfl
    have hfac_η : Spec.map (CommRingCat.ofHom
          (algebraMap (S.residueField data.s_η) (T.residueField t_η))) ≫
        S.fromSpecResidueField data.s_η = T.fromSpecResidueField t_η ≫ ι_TS := by
      rw [halg_map, Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_inv,
        Scheme.residueFieldCongr_fromSpecResidueField,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    have hSη_ext : (covS.fibre (T.fromSpecResidueField t_η ≫ ι_TS)).IsSimplyBranched := by
      have hiff := @fibre_baseChange_isSimplyBranched_iff _ _ _ covS
        (S.residueField data.s_η) (T.residueField t_η) _ _ _
        (S.fromSpecResidueField data.s_η)
      dsimp only at hiff
      exact hfac_η ▸ hiff.mp data.s_η_sb
    obtain ⟨eC_η, eD_η, _, _, heη_cov, _⟩ :=
      restrictFibreIso strS ι_TS covS covT rfl (T.fromSpecResidueField t_η)
        (T.fromSpecResidueField t_η ≫ ι_TS) rfl
    exact CurveCover.isSimplyBranched_of_isoCover
      (covS.fibre (T.fromSpecResidueField t_η ≫ ι_TS))
      (covT.fibre (T.fromSpecResidueField t_η)) eC_η.symm eD_η.symm
      (by
        simp only [Iso.symm_hom]
        exact (Iso.comp_inv_eq eD_η).mpr
          (((Category.assoc _ _ _).trans
            ((congrArg (eC_η.inv ≫ ·) heη_cov).trans
              (Iso.inv_hom_id_assoc eC_η _))).symm))
      hSη_ext
  obtain ⟨f, hf_le, ht_η_f⟩ :=
    (isAffineOpen_top T).exists_basicOpen_le ⟨t_η, ht_η_T'⟩ trivial
  have hf_ne : f ≠ 0 := by
    intro hf0
    rw [hf0, Scheme.basicOpen_zero] at ht_η_f
    exact ht_η_f
  have _ : IsIntegral A_space := inferInstance
  have _ : IsDomain Γ(A_space, ⊤) :=
    (affine_isIntegral_iff Γ(A_space, ⊤)).mp (IsIntegral.of_isIso A_space.isoSpec.hom)
  let _ : Algebra Γ(A_space, ⊤) Γ(T, ⊤) := e_T.appTop.hom.toAlgebra
  have he_T_ring_et : e_T.appTop.hom.Etale := by
    have hspec_nat : Spec.map e_T.appTop = T.isoSpec.inv ≫ e_T ≫ A_space.isoSpec.hom := by
      rw [Iso.eq_inv_comp]
      exact (Scheme.toSpecΓ_naturality e_T).symm
    have hspec_et : Etale (Spec.map e_T.appTop) := by
      rw [hspec_nat]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp hspec_et
  have _ : Algebra.Etale Γ(A_space, ⊤) Γ(T, ⊤) := he_T_ring_et.toAlgebra
  obtain ⟨d₀, r, hd₀_ne, hd₀_eq⟩ := exists_nonzero_multiple_dvd_of_etale (A := Γ(A_space, ⊤)) hf_ne
  let V_A : A_space.Opens := A_space.basicOpen d₀
  have hVA_ne : (V_A : Set A_space).Nonempty := by
    have h1 : (PrimeSpectrum.basicOpen d₀ : Set (PrimeSpectrum Γ(A_space, ⊤))).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hbot : PrimeSpectrum.basicOpen d₀ = ⊥ := Opens.ext hne
      exact hd₀_ne ((PrimeSpectrum.basicOpen_eq_bot_iff d₀).mp hbot).eq_zero
    obtain ⟨p, hp⟩ := h1
    refine ⟨A_space.isoSpec.inv.base p, ?_⟩
    have hmem : A_space.isoSpec.hom.base (A_space.isoSpec.inv.base p) ∈ PrimeSpectrum.basicOpen d₀ := by
      have hcomp : A_space.isoSpec.hom.base (A_space.isoSpec.inv.base p) = p :=
        congrArg (fun g : Spec Γ(A_space, ⊤) ⟶ Spec Γ(A_space, ⊤) => g.base p) A_space.isoSpec.inv_hom_id
      rwa [hcomp]
    change A_space.isoSpec.inv.base p ∈ A_space.basicOpen d₀
    rw [← Scheme.map_PrimeSpectrum_basicOpen_of_affine A_space d₀]
    exact hmem
  have heT_VA_le : e_T ⁻¹ᵁ V_A ≤ T' := by
    rw [Scheme.preimage_basicOpen_top, show e_T.appTop d₀ = f * r from hd₀_eq,
      Scheme.basicOpen_mul]
    exact inf_le_left.trans hf_le
  have hdense :
      @Dense _ (SimplyBranched.Padic.padicTopology str𝔸)
        { x : SimplyBranched.Padic.KPointOver str𝔸 |
          x.1 (SimplyBranched.Padic.specFieldPoint K) ∈ V_A } :=
    SimplyBranched.Padic.dense_zariskiOpen_affineSpace d V_A hVA_ne
  obtain ⟨W₀, hW₀_open, hs₀A_mem, σ, hσ_cont, hσ_t₀, hσ_sec⟩ :=
    SimplyBranched.Padic.exists_section_in_padic_nhds_of_etale e_T he_T_comp t₀
  let _ := SimplyBranched.Padic.padicTopology str𝔸
  let _ := SimplyBranched.Padic.padicTopology strT
  refine ⟨T, strT, hSmT, hGI, t₀, qT, covT, eC, heC_str, heC_cov, T', hT'_sb, ?_⟩
  intro W hW ht₀W
  let W₁ : Set (SimplyBranched.Padic.KPointOver str𝔸) := Subtype.val '' (σ ⁻¹' W)
  have hW₁_open : IsOpen W₁ :=
    hW₀_open.isOpenEmbedding_subtypeVal.isOpenMap _ (hσ_cont.isOpen_preimage W hW)
  have hW₁_ne : W₁.Nonempty := by
    refine ⟨SimplyBranched.Padic.KPointOver.map e_T he_T_comp t₀,
      ⟨⟨SimplyBranched.Padic.KPointOver.map e_T he_T_comp t₀, hs₀A_mem⟩, ?_, rfl⟩⟩
    change σ ⟨SimplyBranched.Padic.KPointOver.map e_T he_T_comp t₀, hs₀A_mem⟩ ∈ W
    rw [hσ_t₀ hs₀A_mem]
    exact ht₀W
  obtain ⟨x, ⟨w, hwW, rfl⟩, hx_VA⟩ := hdense.inter_open_nonempty W₁ hW₁_open hW₁_ne
  refine ⟨σ w, hwW, heT_VA_le ?_⟩
  change e_T ((σ w).1 (SimplyBranched.Padic.specFieldPoint K)) ∈ V_A
  have hx_eq : e_T ((σ w).1 (SimplyBranched.Padic.specFieldPoint K)) =
      w.1.1 (SimplyBranched.Padic.specFieldPoint K) := by
    have := congrArg (fun p : SimplyBranched.Padic.KPointOver str𝔸 =>
      p.1 (SimplyBranched.Padic.specFieldPoint K)) (hσ_sec w)
    exact this
  rw [hx_eq]
  exact hx_VA

end SimplyBranched.Deformation

end
