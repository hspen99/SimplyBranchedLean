/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.HyperellipticSmoothCurve

/-!
# `SmoothCurve` and `CurveCover` Packaging for `y² = g(x)`

Packages the 2-chart glued hyperelliptic curve from `HyperellipticSmoothCurve.lean` as:
- `smoothHyperellipticCurve h2 g hg_mon hg_sep hg_deg : SmoothCurve k`,
- `smoothHyperellipticCover h2 g hg_mon hg_sep hg_deg : CurveCover k _ (projectiveLine k)` of degree `2`,
- `isHyperellipticAffineModel_smoothHyperellipticCurve`: verifies `IsHyperellipticAffineModel _ 1 g`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched
open scoped Polynomial TensorProduct

universe u

section SmoothHyperellipticCurvePackaging

variable {k : Type u} [Field k]

private lemma hyperelliptic_isDomain_of_separable {K : Type u} [Field K] (h : K[X])
    (hh_ne : h ≠ 0) (hh_sep : h.Separable) (hh_deg : 1 ≤ h.natDegree) :
    IsDomain (HyperellipticAffineRing 1 h) := by
  let a : K := h.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  let h' : K[X] := Polynomial.C a⁻¹ * h
  have hh'_mon : h'.Monic := by
    dsimp only [h']
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ ha_ne]
  have hh'_sep : h'.Separable :=
    hh_sep.unit_mul ((isUnit_iff_ne_zero.mpr (inv_ne_zero ha_ne)).map Polynomial.C)
  have hh'_deg : 1 ≤ h'.natDegree := by
    rwa [Polynomial.natDegree_C_mul (inv_ne_zero ha_ne)]
  have hnsq : ¬ IsSquare (fRat 1 h) := by
    have heq : fRat 1 h = fRat a h' := by
      rw [fRat_eq_algebraMap, fRat_eq_algebraMap]
      congr 1
      dsimp only [h']
      rw [map_one, one_mul, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha_ne, map_one, one_mul]
    rw [heq]; exact not_isSquare_fRat ha_ne hh'_mon hh'_sep hh'_deg
  let _ : Field (QuadExt (RatFunc K) (fRat 1 h)) := quadExtField hnsq
  exact (hyperellipticToQuadExtRatFunc_injective 1 h).isDomain

private def hyperellipticTensorFieldEquivAux (K : Type u) [Field K] [Algebra k K] (h : k[X]) :
    { e : HyperellipticAffineRing 1 h ⊗[k] K ≃+* HyperellipticAffineRing 1 (h.map (algebraMap k K)) //
      ∀ p : k[X], e (algebraMap k[X] (HyperellipticAffineRing 1 h) p ⊗ₜ[k] (1 : K)) =
        algebraMap K[X] (HyperellipticAffineRing 1 (h.map (algebraMap k K))) (p.map (algebraMap k K)) } :=
  let hK := h.map (algebraMap k K)
  let _ : Algebra k (HyperellipticAffineRing 1 hK) :=
    ((algebraMap K (HyperellipticAffineRing 1 hK)).comp (algebraMap k K)).toAlgebra
  have _ : IsScalarTower k K (HyperellipticAffineRing 1 hK) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra k[X] (HyperellipticAffineRing 1 hK) :=
    ((algebraMap K[X] (HyperellipticAffineRing 1 hK)).comp (Polynomial.mapRingHom (algebraMap k K))).toAlgebra
  have _ : IsScalarTower k k[X] (HyperellipticAffineRing 1 hK) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap K (HyperellipticAffineRing 1 hK) (algebraMap k K c) =
        algebraMap K[X] (HyperellipticAffineRing 1 hK) ((Polynomial.C c).map (algebraMap k K))
      rw [Polynomial.map_C]
      rfl
  have hy_sq : hyperellipticY 1 hK ^ 2 =
      algebraMap k[X] (HyperellipticAffineRing 1 hK) (Polynomial.C 1 * h) := by
    rw [hyperellipticY_sq]
    change algebraMap K[X] (HyperellipticAffineRing 1 hK) (Polynomial.C 1 * hK) =
      algebraMap K[X] (HyperellipticAffineRing 1 hK) ((Polynomial.C 1 * h).map (algebraMap k K))
    congr 1
    simp [hK]
  let fL : HyperellipticAffineRing 1 h →ₐ[k] HyperellipticAffineRing 1 hK :=
    (hyperellipticLift (B := HyperellipticAffineRing 1 hK) 1 h (hyperellipticY 1 hK) hy_sq).restrictScalars k
  let fwd : HyperellipticAffineRing 1 h ⊗[k] K →ₐ[k] HyperellipticAffineRing 1 hK :=
    Algebra.TensorProduct.lift fL ((Algebra.ofId K (HyperellipticAffineRing 1 hK)).restrictScalars k)
      (fun _ _ => Commute.all _ _)
  have hfwd_tmul : ∀ (a : HyperellipticAffineRing 1 h) (b : K),
      fwd (a ⊗ₜ[k] b) = fL a * algebraMap K (HyperellipticAffineRing 1 hK) b := fun _ _ => rfl
  let xT : HyperellipticAffineRing 1 h ⊗[k] K := hyperellipticX 1 h ⊗ₜ[k] 1
  let yT : HyperellipticAffineRing 1 h ⊗[k] K := hyperellipticY 1 h ⊗ₜ[k] 1
  let _ : Algebra K (HyperellipticAffineRing 1 h ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra K[X] (HyperellipticAffineRing 1 h ⊗[k] K) :=
    (Polynomial.aeval (R := K) xT).toRingHom.toAlgebra
  have haev : ∀ p : k[X], Polynomial.aeval (R := K) xT (p.map (algebraMap k K)) =
      algebraMap k[X] (HyperellipticAffineRing 1 h) p ⊗ₜ[k] 1 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [Polynomial.map_add, map_add, map_add, TensorProduct.add_tmul, hp₁, hp₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow]
      calc (1 ⊗ₜ[k] algebraMap k K c) * (hyperellipticX 1 h ⊗ₜ[k] (1 : K)) ^ n
          = (1 * hyperellipticX 1 h ^ n) ⊗ₜ[k] (algebraMap k K c * 1) := by
              rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul]
        _ = (hyperellipticX 1 h ^ n) ⊗ₜ[k] (c • (1 : K)) := by
              rw [one_mul, mul_one, Algebra.smul_def, mul_one]
        _ = (c • hyperellipticX 1 h ^ n) ⊗ₜ[k] (1 : K) := by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        _ = (algebraMap k (HyperellipticAffineRing 1 h) c * hyperellipticX 1 h ^ n) ⊗ₜ[k] (1 : K) := by
              rw [Algebra.smul_def]
  have hyT_sq : yT ^ 2 = algebraMap K[X] (HyperellipticAffineRing 1 h ⊗[k] K) (Polynomial.C 1 * hK) := by
    change yT ^ 2 = Polynomial.aeval (R := K) xT (Polynomial.C 1 * hK)
    rw [map_one, one_mul, haev h]
    change (hyperellipticY 1 h ⊗ₜ[k] (1 : K)) ^ 2 = _
    rw [Algebra.TensorProduct.tmul_pow, one_pow, hyperellipticY_sq, map_one, one_mul]
  let inv : HyperellipticAffineRing 1 hK →+* HyperellipticAffineRing 1 h ⊗[k] K :=
    (hyperellipticLift (B := HyperellipticAffineRing 1 h ⊗[k] K) 1 hK yT hyT_sq).toRingHom
  ⟨RingEquiv.ofRingHom fwd.toRingHom inv
    (by
      ext q
      obtain ⟨q', rfl⟩ : ∃ q', hyperellipticMk 1 hK q' = q := Ideal.Quotient.mk_surjective q
      induction q' using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | monomial n p =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        change fwd (inv (algebraMap K[X] _ p * hyperellipticY 1 hK ^ n)) =
          algebraMap K[X] _ p * hyperellipticY 1 hK ^ n
        rw [map_mul, map_pow, map_mul, map_pow]
        have hp : fwd (inv (algebraMap K[X] _ p)) = algebraMap K[X] _ p := by
          change fwd (hyperellipticLift (B := HyperellipticAffineRing 1 h ⊗[k] K) 1 hK yT hyT_sq
            (algebraMap K[X] _ p)) = _
          rw [(hyperellipticLift (B := HyperellipticAffineRing 1 h ⊗[k] K) 1 hK yT hyT_sq).commutes p]
          change fwd (Polynomial.aeval (R := K) xT p) = _
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow]
            have hc : fwd (algebraMap K (HyperellipticAffineRing 1 h ⊗[k] K) c) = algebraMap K _ c := by
              change fwd (1 ⊗ₜ[k] c) = _
              rw [hfwd_tmul, map_one, one_mul]
            have hx : fwd xT = hyperellipticX 1 hK := by
              dsimp only [xT]
              rw [hfwd_tmul, map_one, mul_one]
              change (hyperellipticLift (B := HyperellipticAffineRing 1 hK) 1 h (hyperellipticY 1 hK) hy_sq)
                (algebraMap k[X] _ Polynomial.X) = _
              rw [(hyperellipticLift (B := HyperellipticAffineRing 1 hK) 1 h (hyperellipticY 1 hK) hy_sq).commutes]
              change algebraMap K[X] _ (Polynomial.X.map (algebraMap k K)) = _
              rw [Polynomial.map_X]; rfl
            rw [hc, hx]; rfl
        have hy : fwd (inv (hyperellipticY 1 hK)) = hyperellipticY 1 hK := by
          change fwd (hyperellipticLift (B := HyperellipticAffineRing 1 h ⊗[k] K) 1 hK yT hyT_sq
            (hyperellipticY 1 hK)) = _
          rw [hyperellipticLift_Y]
          dsimp only [yT]
          rw [hfwd_tmul, map_one, mul_one]
          exact hyperellipticLift_Y 1 h (hyperellipticY 1 hK) hy_sq
        exact congrArg₂ (· * ·) hp (congrArg (· ^ n) hy))
    (by
      ext x
      · obtain ⟨q, rfl⟩ : ∃ q, hyperellipticMk 1 h q = x := Ideal.Quotient.mk_surjective x
        induction q using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
        | monomial n p =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          have hp : inv (fwd (algebraMap k[X] (HyperellipticAffineRing 1 h) p ⊗ₜ[k] (1 : K))) =
              algebraMap k[X] (HyperellipticAffineRing 1 h) p ⊗ₜ[k] (1 : K) := by
            have hfwd : fwd (algebraMap k[X] (HyperellipticAffineRing 1 h) p ⊗ₜ[k] (1 : K)) =
                algebraMap K[X] (HyperellipticAffineRing 1 hK) (p.map (algebraMap k K)) := by
              rw [hfwd_tmul, map_one, mul_one]
              exact (hyperellipticLift (B := HyperellipticAffineRing 1 hK) 1 h (hyperellipticY 1 hK) hy_sq).commutes p
            rw [hfwd]
            exact ((hyperellipticLift (B := HyperellipticAffineRing 1 h ⊗[k] K) 1 hK yT hyT_sq).commutes
              (p.map (algebraMap k K))).trans (haev p)
          have hy : inv (fwd (hyperellipticY 1 h ⊗ₜ[k] (1 : K))) = yT := by
            have hfwd : fwd (hyperellipticY 1 h ⊗ₜ[k] (1 : K)) = hyperellipticY 1 hK := by
              rw [hfwd_tmul, map_one, mul_one]
              exact hyperellipticLift_Y 1 h (hyperellipticY 1 hK) hy_sq
            rw [hfwd]
            exact hyperellipticLift_Y 1 hK yT hyT_sq
          have htm : (algebraMap k[X] (HyperellipticAffineRing 1 h) p * hyperellipticY 1 h ^ n) ⊗ₜ[k] (1 : K) =
              (algebraMap k[X] (HyperellipticAffineRing 1 h) p ⊗ₜ[k] 1) * (hyperellipticY 1 h ⊗ₜ[k] 1) ^ n := by
            rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          have hmk : hyperellipticMk 1 h (Polynomial.C p * Polynomial.X ^ n) =
              algebraMap k[X] (HyperellipticAffineRing 1 h) p * hyperellipticY 1 h ^ n := by
            rw [map_mul, map_pow]; rfl
          rw [hmk]
          change inv (fwd ((algebraMap k[X] (HyperellipticAffineRing 1 h) p * hyperellipticY 1 h ^ n) ⊗ₜ[k] (1 : K))) =
            (algebraMap k[X] (HyperellipticAffineRing 1 h) p * hyperellipticY 1 h ^ n) ⊗ₜ[k] (1 : K)
          rw [htm, map_mul, map_pow, map_mul, map_pow, hp, hy]
      · change inv (fwd (1 ⊗ₜ[k] x)) = 1 ⊗ₜ[k] x
        have hfwd : fwd (1 ⊗ₜ[k] x) = algebraMap K (HyperellipticAffineRing 1 hK) x := by
          rw [hfwd_tmul, map_one, one_mul]
        rw [hfwd]
        change (hyperellipticLift (B := HyperellipticAffineRing 1 h ⊗[k] K) 1 hK yT hyT_sq)
          (algebraMap K[X] (HyperellipticAffineRing 1 hK) (Polynomial.C x)) = 1 ⊗ₜ[k] x
        rw [(hyperellipticLift (B := HyperellipticAffineRing 1 h ⊗[k] K) 1 hK yT hyT_sq).commutes (Polynomial.C x)]
        change Polynomial.aeval (R := K) xT (Polynomial.C x) = 1 ⊗ₜ[k] x
        rw [Polynomial.aeval_C]; rfl),
   fun p => by
     change fwd (algebraMap k[X] (HyperellipticAffineRing 1 h) p ⊗ₜ[k] (1 : K)) =
       algebraMap K[X] (HyperellipticAffineRing 1 hK) (p.map (algebraMap k K))
     rw [hfwd_tmul, map_one, mul_one]
     exact (hyperellipticLift (B := HyperellipticAffineRing 1 hK) 1 h (hyperellipticY 1 hK) hy_sq).commutes p⟩

private def hyperellipticTensorFieldEquiv (K : Type u) [Field K] [Algebra k K] (h : k[X]) :
    HyperellipticAffineRing 1 h ⊗[k] K ≃+* HyperellipticAffineRing 1 (h.map (algebraMap k K)) :=
  (hyperellipticTensorFieldEquivAux K h).1

private lemma hyperellipticTensorFieldEquiv_tmul_one_poly (K : Type u) [Field K] [Algebra k K]
    (h : k[X]) (p : k[X]) :
    hyperellipticTensorFieldEquiv K h (algebraMap k[X] (HyperellipticAffineRing 1 h) p ⊗ₜ[k] (1 : K)) =
      algebraMap K[X] (HyperellipticAffineRing 1 (h.map (algebraMap k K))) (p.map (algebraMap k K)) :=
  (hyperellipticTensorFieldEquivAux K h).2 p

private lemma hyperA1_tensor_isDomain (K : Type u) [Field K] [Algebra k K] (g : k[X])
    (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    IsDomain (hyperA1Subalgebra g ⊗[k] K) := by
  let gK : K[X] := g.map (algebraMap k K)
  have _ : IsDomain (HyperellipticAffineRing 1 gK) :=
    hyperelliptic_isDomain_of_separable gK (hg_mon.map _).ne_zero hg_sep.map
      (by rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective])
  let e' : hyperA1Subalgebra g ⊗[k] K ≃+* HyperellipticAffineRing 1 gK :=
    (Algebra.TensorProduct.congr (hyperA1Equiv g).symm (AlgEquiv.refl)).toRingEquiv.trans
      (hyperellipticTensorFieldEquiv K g)
  exact e'.injective.isDomain

private lemma hyperInf_tensor_isDomain (K : Type u) [Field K] [Algebra k K] (g : k[X])
    (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    IsDomain (hyperInfSubalgebra g ⊗[k] K) := by
  let gK : K[X] := g.map (algebraMap k K)
  have hgK_mon : gK.Monic := hg_mon.map _
  have hgK_sep : gK.Separable := hg_sep.map
  have hgK_deg : 1 ≤ gK.natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective]
  have hmap_inf : (hyperellipticInfPoly g).map (algebraMap k K) = hyperellipticInfPoly gK := by
    ext d
    rw [Polynomial.coeff_map, hyperellipticInfPoly_coeff, hyperellipticInfPoly_coeff]
    have hm : halfDegCeil gK = halfDegCeil g := by
      dsimp [halfDegCeil]; rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective]
    rw [hm]; split_ifs <;> simp [gK]
  have hne_inf : (hyperellipticInfPoly g).map (algebraMap k K) ≠ 0 := by
    rw [hmap_inf]; exact hyperellipticInfPoly_ne_zero hgK_mon
  have hsep_inf : ((hyperellipticInfPoly g).map (algebraMap k K)).Separable := by
    rw [hmap_inf]; exact hyperellipticInfPoly_separable hgK_mon hgK_sep hgK_deg
  have hdeg_inf : 1 ≤ ((hyperellipticInfPoly g).map (algebraMap k K)).natDegree := by
    rw [hmap_inf]; exact hyperellipticInfPoly_natDegree_pos hgK_mon hgK_sep hgK_deg
  have _ : IsDomain (HyperellipticAffineRing 1 ((hyperellipticInfPoly g).map (algebraMap k K))) :=
    hyperelliptic_isDomain_of_separable _ hne_inf hsep_inf hdeg_inf
  let e' : hyperInfSubalgebra g ⊗[k] K ≃+* HyperellipticAffineRing 1 ((hyperellipticInfPoly g).map (algebraMap k K)) :=
    (Algebra.TensorProduct.congr (hyperInfEquiv g).symm (AlgEquiv.refl)).toRingEquiv.trans
      (hyperellipticTensorFieldEquiv K (hyperellipticInfPoly g))
  exact e'.injective.isDomain

private lemma hyperSup_tensor_nontrivial (K : Type u) [Field K] [Algebra k K] (g : k[X]) :
    Nontrivial ((hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g)) ⊗[k] K) := by
  let gK : K[X] := g.map (algebraMap k K)
  let _ : Algebra k (HyperCurveField gK) :=
    ((algebraMap K (HyperCurveField gK)).comp (algebraMap k K)).toAlgebra
  have _ : IsScalarTower k K (HyperCurveField gK) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f_ring : hyperA1Subalgebra g →+* HyperCurveField gK :=
    (hyperellipticToQuadExtRatFunc 1 gK).toRingHom.comp
      (((hyperellipticTensorFieldEquiv K g).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom).comp
        (hyperA1Equiv g).symm.toRingHom)
  let e0 : hyperA1Subalgebra g →ₐ[k] HyperCurveField gK :=
    { toRingHom := f_ring
      commutes' := fun c => by
        change hyperellipticToQuadExtRatFunc 1 gK
          (hyperellipticTensorFieldEquiv K g ((hyperA1Equiv g).symm (algebraMap k _ c) ⊗ₜ[k] (1 : K))) =
          algebraMap K (HyperCurveField gK) (algebraMap k K c)
        rw [AlgEquiv.commutes]
        have hte : hyperellipticTensorFieldEquiv K g
            (algebraMap k (HyperellipticAffineRing 1 g) c ⊗ₜ[k] (1 : K)) =
            algebraMap K[X] (HyperellipticAffineRing 1 gK) (Polynomial.C (algebraMap k K c)) := by
          change hyperellipticTensorFieldEquiv K g
            (algebraMap k[X] (HyperellipticAffineRing 1 g) (Polynomial.C c) ⊗ₜ[k] (1 : K)) = _
          rw [hyperellipticTensorFieldEquiv_tmul_one_poly, Polynomial.map_C]
        rw [hte]
        rw [(hyperellipticToQuadExtRatFunc 1 gK).commutes (Polynomial.C (algebraMap k K c))]
        apply QuadExt.ext
        · exact (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) (algebraMap k K c)).symm
        · rfl }
  let f₀ : hyperA1Subalgebra g :=
    ⟨⟨ratX k, 0⟩, Algebra.subset_adjoin (Set.mem_singleton _), zero_mem _⟩
  have hloc_val : e0 f₀ = ⟨ratX K, 0⟩ := by
    have hloc_eq : (hyperA1Equiv g).symm f₀ = hyperellipticX 1 g := by
      apply (hyperA1Equiv g).injective; rw [AlgEquiv.apply_symm_apply]
      have hq : (hyperellipticEquivQuadExt 1 g) (hyperellipticX 1 g) = ⟨Polynomial.X, 0⟩ :=
        (hyperellipticEquivQuadExt 1 g).commutes Polynomial.X
      apply Eq.symm; apply Subtype.ext
      change (hyperA1Equiv g (hyperellipticX 1 g)).1 = ⟨ratX k, 0⟩
      dsimp only [hyperA1Equiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
      rw [hq]
      apply QuadExt.ext
      · change ((polyEquivP1A1Ring k Polynomial.X : p1A1Ring k) : RatFunc k) = ratX k
        rw [polyEquivP1A1Ring_coe_eq]; exact RatFunc.algebraMap_X
      · change ((polyEquivP1A1Ring k 0 : p1A1Ring k) : RatFunc k) = 0
        rw [map_zero]; rfl
    have h2 : hyperellipticTensorFieldEquiv K g (hyperellipticX 1 g ⊗ₜ[k] (1 : K)) = hyperellipticX 1 gK := by
      change hyperellipticTensorFieldEquiv K g
        (algebraMap k[X] (HyperellipticAffineRing 1 g) Polynomial.X ⊗ₜ[k] (1 : K)) = _
      rw [hyperellipticTensorFieldEquiv_tmul_one_poly, Polynomial.map_X]; rfl
    change hyperellipticToQuadExtRatFunc 1 gK
      (hyperellipticTensorFieldEquiv K g ((hyperA1Equiv g).symm f₀ ⊗ₜ[k] (1 : K))) = ⟨ratX K, 0⟩
    rw [hloc_eq, h2]
    change hyperellipticToQuadExtRatFunc 1 gK (algebraMap K[X] _ Polynomial.X) = ⟨ratX K, 0⟩
    rw [(hyperellipticToQuadExtRatFunc 1 gK).commutes Polynomial.X]
    apply QuadExt.ext
    · exact RatFunc.algebraMap_X
    · rfl
  have hloc_unit : IsUnit (e0 f₀) := by
    rw [hloc_val]
    refine isUnit_iff_exists_inv.mpr ⟨⟨(ratX K)⁻¹, 0⟩, ?_⟩
    apply QuadExt.ext
    · rw [quadExt_mul_fst, mul_zero, add_zero, mul_inv_cancel₀ (ratX_ne_zero K)]; rfl
    · rw [quadExt_mul_snd, mul_zero, zero_mul, add_zero]; rfl
  let _ : Algebra (hyperA1Subalgebra g)
      (hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g)) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  have _ : IsLocalization.Away f₀
      (hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g)) :=
    isLoc_hyperA1_hyperInf g
  let φL : (hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g)) →ₐ[k]
      HyperCurveField gK :=
    { toRingHom := IsLocalization.Away.lift f₀ hloc_unit
      commutes' := fun c => by
        change IsLocalization.Away.lift f₀ hloc_unit
          (algebraMap (hyperA1Subalgebra g) _ (algebraMap k (hyperA1Subalgebra g) c)) = _
        rw [IsLocalization.Away.lift_eq]; exact e0.commutes c }
  have _ : Nontrivial (HyperCurveField gK) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg QuadExt.fst h)⟩⟩
  let φT : (hyperA1Subalgebra g ⊔ hyperInfSubalgebra g : Subalgebra k (HyperCurveField g)) ⊗[k] K →+*
      HyperCurveField gK :=
    (Algebra.TensorProduct.lift φL
      ((Algebra.ofId K (HyperCurveField gK)).restrictScalars k) (fun _ _ => Commute.all _ _)).toRingHom
  exact φT.domain_nontrivial

private lemma subringGlueData_geometricallyConnected_of_two_charts {F : Type u} [CommRing F]
    [Algebra k F] (D : SubringGlueData k F) (i₀ i₁ : D.J)
    (hJ : ∀ i : D.J, i = i₀ ∨ i = i₁)
    (hdom : ∀ (K : Type u) [Field K] [Algebra k K] (i : D.J), IsDomain (D.A i ⊗[k] K))
    (hne : ∀ (K : Type u) [Field K] [Algebra k K],
      Nontrivial ((D.A i₀ ⊔ D.A i₁ : Subalgebra k F) ⊗[k] K)) :
    GeometricallyConnected D.str := by
  rw [GeometricallyConnected.eq_geometrically,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let gK : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let X : Scheme := pullback D.str gK
  let f_b : ∀ i : D.J,
      pullback (Spec.map (CommRingCat.ofHom (algebraMap k (D.A i)))) gK ⟶ X := fun i =>
    pullback.map _ _ _ _ (D.ι i) (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (D.ι_str i).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hpb_b : ∀ i : D.J,
      IsPullback (f_b i) (pullback.fst _ gK) (pullback.fst D.str gK) (D.ι i) := fun i => by
    have hs_top : f_b i ≫ pullback.snd D.str gK = pullback.snd _ gK :=
      (pullback.map_snd _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
    have hs_comm : f_b i ≫ pullback.fst D.str gK = pullback.fst _ gK ≫ D.ι i :=
      pullback.map_fst _ _ _ _ _ _ _ _ _
    have hs : IsPullback (f_b i ≫ pullback.snd D.str gK)
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k (D.A i)))) gK) gK
        (D.ι i ≫ D.str) := by
      rw [hs_top, D.ι_str i]
      exact (IsPullback.of_hasPullback
        (Spec.map (CommRingCat.ofHom (algebraMap k (D.A i)))) gK).flip
    exact IsPullback.of_right hs hs_comm (IsPullback.of_hasPullback D.str gK).flip
  have hf_open : ∀ i : D.J, IsOpenImmersion (f_b i) := fun i => by
    have _ : IsOpenImmersion (D.ι i) := D.toSchemeGlueData.ι_isOpenImmersion i
    exact MorphismProperty.of_isPullback (hpb_b i).flip inferInstance
  have hirr_b : ∀ i : D.J, IsIrreducible ((f_b i).opensRange : Set X) := fun i => by
    have _ : IsDomain (D.A i ⊗[k] K) := hdom K i
    let P_i : Scheme := pullback (Spec.map (CommRingCat.ofHom (algebraMap k (D.A i)))) gK
    let iso : P_i ≅ Spec (.of (D.A i ⊗[k] K)) := pullbackSpecIso k (D.A i) K
    have _ : IrreducibleSpace P_i :=
      iso.symm.hom.homeomorph.irreducibleSpace_iff.mp inferInstance
    rw [Scheme.Hom.coe_opensRange, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ P_i).image _ (f_b i).continuous.continuousOn
  have hcov : (Set.univ : Set X) = ((f_b i₀).opensRange : Set X) ∪ ((f_b i₁).opensRange : Set X) := by
    ext x; simp only [Set.mem_univ, Set.mem_union, true_iff]
    obtain ⟨i, y, hy⟩ := D.toSchemeGlueData.ι_jointly_surjective ((pullback.fst D.str gK).base x)
    obtain ⟨z, hz1, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.fst D.str gK) (g := D.ι i) x y hy.symm
    let u := (hpb_b i).isoPullback.inv.base z
    have hu : (f_b i).base u = x := by
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]; exact hz1
    rcases hJ i with rfl | rfl
    · exact Or.inl ⟨u, hu⟩
    · exact Or.inr ⟨u, hu⟩
  have h01_ne : (((f_b i₀).opensRange : Set X) ∩ ((f_b i₁).opensRange : Set X)).Nonempty := by
    have _ : Nontrivial ((D.A i₀ ⊔ D.A i₁ : Subalgebra k F) ⊗[k] K) := hne K
    obtain ⟨m, hm⟩ := Ideal.exists_maximal ((D.A i₀ ⊔ D.A i₁ : Subalgebra k F) ⊗[k] K)
    let q : PrimeSpectrum ((D.A i₀ ⊔ D.A i₁ : Subalgebra k F) ⊗[k] K) := ⟨m, hm.isPrime⟩
    let pb12 : Scheme :=
      pullback (Spec.map (CommRingCat.ofHom (algebraMap k (D.A i₀ ⊔ D.A i₁ : Subalgebra k F)))) gK
    let q' : pb12 := (pullbackSpecIso k (D.A i₀ ⊔ D.A i₁ : Subalgebra k F) K).inv.base q
    let m1 : pb12 ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k (D.A i₀)))) gK :=
      pullback.map _ _ _ _ (D.toSchemeGlueData.f i₀ i₁) (𝟙 _) (𝟙 _)
        (by
          rw [Category.comp_id]
          dsimp only [SubringGlueData.toSchemeGlueData]
          rw [← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    let m2 : pb12 ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k (D.A i₁)))) gK :=
      pullback.map _ _ _ _
        (D.toSchemeGlueData.t i₀ i₁ ≫ D.toSchemeGlueData.f i₁ i₀) (𝟙 _) (𝟙 _)
        (by
          rw [Category.comp_id]
          dsimp only [SubringGlueData.toSchemeGlueData]
          rw [← Spec.map_comp, ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl)))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hcomm : m1 ≫ f_b i₀ = m2 ≫ f_b i₁ := by
      have hfst_f : ∀ i, f_b i ≫ pullback.fst D.str gK = pullback.fst _ gK ≫ D.ι i :=
        fun i => pullback.map_fst _ _ _ _ _ _ _ _ _
      have hsnd_f : ∀ i, f_b i ≫ pullback.snd D.str gK = pullback.snd _ gK :=
        fun i => (pullback.map_snd _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
      have hfst_m1 : m1 ≫ pullback.fst _ gK = pullback.fst _ gK ≫ D.toSchemeGlueData.f i₀ i₁ :=
        pullback.map_fst _ _ _ _ _ _ _ _ _
      have hfst_m2 : m2 ≫ pullback.fst _ gK =
          pullback.fst _ gK ≫ (D.toSchemeGlueData.t i₀ i₁ ≫ D.toSchemeGlueData.f i₁ i₀) :=
        pullback.map_fst _ _ _ _ _ _ _ _ _
      have hsnd_m1 : m1 ≫ pullback.snd _ gK = pullback.snd _ gK :=
        (pullback.map_snd _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
      have hsnd_m2 : m2 ≫ pullback.snd _ gK = pullback.snd _ gK :=
        (pullback.map_snd _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
      apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans
          ((congrArg (m1 ≫ ·) (hfst_f i₀)).trans
          ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ D.ι i₀) hfst_m1).trans
          ((Category.assoc _ _ _).trans
          ((congrArg (pullback.fst _ gK ≫ ·) (D.toSchemeGlueData.glue_condition i₀ i₁).symm).trans
          ((congrArg (pullback.fst _ gK ≫ ·) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ D.ι i₁) hfst_m2.symm).trans
          ((Category.assoc _ _ _).trans
          ((congrArg (m2 ≫ ·) (hfst_f i₁).symm).trans
          (Category.assoc _ _ _).symm))))))))))
      · rw [Category.assoc, hsnd_f, hsnd_m1, Category.assoc, hsnd_f, hsnd_m2]
    exact ⟨(m1 ≫ f_b i₀).base q', ⟨m1.base q', rfl⟩, ⟨m2.base q', by rw [← Scheme.Hom.comp_apply, hcomm]⟩⟩
  have _ : IrreducibleSpace X := by
    have hdense : ∀ (V : Set X), IsOpen V → V.Nonempty → (V ∩ (f_b i₀).opensRange).Nonempty := fun V hV ⟨x, hx⟩ => by
      by_cases hx0 : x ∈ ((f_b i₀).opensRange : Set X)
      · exact ⟨x, hx, hx0⟩
      · have hx1 : x ∈ ((f_b i₁).opensRange : Set X) :=
          (Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ x) |>.resolve_left hx0
        obtain ⟨z, _, hzV, hz0⟩ := (hirr_b i₁).2 V (f_b i₀).opensRange hV
          (f_b i₀).opensRange.isOpen ⟨x, hx1, hx⟩
          (by obtain ⟨w, hw0, hw1⟩ := h01_ne; exact ⟨w, hw1, hw0⟩)
        exact ⟨z, hzV, hz0⟩
    have _ : PreirreducibleSpace X := ⟨fun U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ => by
      obtain ⟨z, _, hzU, hzV⟩ := (hirr_b i₀).2 U V hU hV
        (by obtain ⟨a, haU, ha0⟩ := hdense U hU ⟨x, hxU⟩; exact ⟨a, ha0, haU⟩)
        (by obtain ⟨b, hbV, hb0⟩ := hdense V hV ⟨y, hyV⟩; exact ⟨b, hb0, hbV⟩)
      exact ⟨z, Set.mem_univ z, hzU, hzV⟩⟩
    exact ⟨⟨(hirr_b i₀).1.some⟩⟩
  exact inferInstance

lemma smoothHyperellipticGlueData_geometricallyConnected (g : k[X]) (hg_mon : g.Monic)
    (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    GeometricallyConnected (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).str := by
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
  refine subringGlueData_geometricallyConnected_of_two_charts DC (⟨false⟩ : ULift.{u} Bool)
    (⟨true⟩ : ULift.{u} Bool) ?_ ?_ ?_
  · intro (b : ULift.{u} Bool)
    rcases b with ⟨_ | _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro K _ _ (b : ULift.{u} Bool)
    rcases b with ⟨_ | _⟩
    · exact hyperA1_tensor_isDomain K g hg_mon hg_sep hg_deg
    · exact hyperInf_tensor_isDomain K g hg_mon hg_sep hg_deg
  · intro K _ _
    exact hyperSup_tensor_nontrivial K g

set_option backward.isDefEq.respectTransparency false in
lemma smoothHyperellipticGlueCover_over (g : k[X]) (hg_mon : g.Monic) (hg_sep : g.Separable)
    (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg ≫ (p1GlueData k).str =
      (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).str := by
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
  refine DC.glued_hom_ext fun (b : ULift.{u} Bool) => ?_
  rcases b with ⟨_ | _⟩ <;>
  · rw [← Category.assoc, ι_smoothHyperellipticGlueCover, Category.assoc, (p1GlueData k).ι_str,
      DC.ι_str, ← Spec.map_comp]
    congr 1

set_option backward.isDefEq.respectTransparency false in
lemma smoothHyperellipticGlueData_smoothRelDim (h2 : (2 : k) ≠ 0) (g : k[X]) (hg_mon : g.Monic)
    (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    SmoothOfRelativeDimension 1 (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).str := by
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
  have _ : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} 1)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension.{u} 1)
    DC.toSchemeGlueData.openCover]
  intro (b : ULift.{u} Bool)
  change SmoothOfRelativeDimension 1 (DC.ι b ≫ DC.str)
  rw [DC.ι_str]
  rcases b with ⟨_ | _⟩
  · let eSpec := Scheme.Spec.mapIso (hyperA1Equiv g).toRingEquiv.toCommRingCatIso.op
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap k (DC.A ⟨false⟩))) =
        eSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (HyperellipticAffineRing 1 g))) := by
      change _ = Spec.map (CommRingCat.ofHom (hyperA1Equiv g).toRingHom) ≫ _
      rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
      exact RingHom.ext fun c => ((hyperA1Equiv g).commutes c).symm
    rw [hcomp, MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension.{u} 1) eSpec.hom]
    exact smoothOfRelativeDimension_hyperellipticAffine h2 g hg_mon.ne_zero hg_sep
  · let eSpec := Scheme.Spec.mapIso (hyperInfEquiv g).toRingEquiv.toCommRingCatIso.op
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap k (DC.A ⟨true⟩))) =
        eSpec.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (HyperellipticAffineRing 1 (hyperellipticInfPoly g)))) := by
      change _ = Spec.map (CommRingCat.ofHom (hyperInfEquiv g).toRingHom) ≫ _
      rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
      exact RingHom.ext fun c => ((hyperInfEquiv g).commutes c).symm
    rw [hcomp, MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension.{u} 1) eSpec.hom]
    exact smoothOfRelativeDimension_hyperellipticAffine h2 (hyperellipticInfPoly g)
      (hyperellipticInfPoly_ne_zero hg_mon) (hyperellipticInfPoly_separable hg_mon hg_sep hg_deg)

lemma smoothHyperellipticGlueData_isProper (g : k[X]) (hg_mon : g.Monic)
    (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    IsProper (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).str := by
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let π := smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg
  have _ : IsFinite π := (smoothHyperellipticGlueCover_properties g hg_mon hg_sep hg_deg).1
  have hπ_str := smoothHyperellipticGlueCover_over g hg_mon hg_sep hg_deg
  have hP1 : (p1GlueData k).str = (p1GlueIsoProjectiveLine k).hom ≫ (projectiveLine k).str :=
    (p1GlueIsoProjectiveLine_over k).symm
  rw [← hπ_str, hP1, ← Category.assoc]
  infer_instance

/-- The smooth proper geometrically connected hyperelliptic curve `C_g : SmoothCurve k` for `y² = g(x)`. -/
def smoothHyperellipticCurve (h2 : (2 : k) ≠ 0) (g : k[X]) (hg_mon : g.Monic)
    (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) : SmoothCurve k :=
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  { toScheme := (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).glued
    str := (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).str
    smoothRelDim := smoothHyperellipticGlueData_smoothRelDim h2 g hg_mon hg_sep hg_deg
    proper := smoothHyperellipticGlueData_isProper g hg_mon hg_sep hg_deg
    geometricallyConnected := smoothHyperellipticGlueData_geometricallyConnected g hg_mon hg_sep hg_deg }

/-- The degree-2 `CurveCover` `smoothHyperellipticCurve g ⟶ projectiveLine k`. -/
def smoothHyperellipticCover (h2 : (2 : k) ≠ 0) (g : k[X]) (hg_mon : g.Monic)
    (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    CurveCover k (smoothHyperellipticCurve h2 g hg_mon hg_sep hg_deg) (projectiveLine k) :=
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
  let π := smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg
  have hprops := smoothHyperellipticGlueCover_properties g hg_mon hg_sep hg_deg
  have hπ_str := smoothHyperellipticGlueCover_over g hg_mon hg_sep hg_deg
  { toHom := π ≫ (p1GlueIsoProjectiveLine k).hom
    «over» := (Category.assoc π (p1GlueIsoProjectiveLine k).hom (projectiveLine k).str).trans
      ((congrArg (π ≫ ·) (p1GlueIsoProjectiveLine_over k)).trans hπ_str)
    finite := MorphismProperty.comp_mem @IsFinite π (p1GlueIsoProjectiveLine k).hom hprops.1 inferInstance
    flat := MorphismProperty.comp_mem @Flat π (p1GlueIsoProjectiveLine k).hom hprops.2.1 inferInstance
    lfp := MorphismProperty.comp_mem @LocallyOfFinitePresentation π (p1GlueIsoProjectiveLine k).hom hprops.2.2.1 inferInstance
    deg := 2
    deg_pos := by norm_num
    finrank_eq := fun y => by
      have _ : IsFinite π := hprops.1
      have _ : Flat π := hprops.2.1
      have hpb : IsPullback (𝟙 DC.glued) (π ≫ (p1GlueIsoProjectiveLine k).hom)
          π (p1GlueIsoProjectiveLine k).inv :=
        IsPullback.of_horiz_isIso ⟨by simp⟩
      exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb y).trans (hprops.2.2.2 _) }

set_option backward.isDefEq.respectTransparency false in
/-- `smoothHyperellipticCover g` admits `IsHyperellipticAffineModel _ 1 g`. -/
lemma isHyperellipticAffineModel_smoothHyperellipticCurve (h2 : (2 : k) ≠ 0) (g : k[X])
    (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    IsHyperellipticAffineModel (smoothHyperellipticCover h2 g hg_mon hg_sep hg_deg) 1 g := by
  let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
  let DC := smoothHyperellipticGlueData g hg_mon hg_sep hg_deg
  let π := smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg
  let π_H := smoothHyperellipticCover h2 g hg_mon hg_sep hg_deg
  refine ⟨one_ne_zero, hg_mon, hg_sep, hg_deg, ?_⟩
  have hrange : Set.range (DC.ι ⟨false⟩).base =
      (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of k))).carrier := by
    ext x
    have hpb0 := isPullback_chart_smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg ⟨false⟩
    have hA1 : Set.range ((p1GlueData k).ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom).base =
        (A1Open (Spec (.of k))).carrier := by
      ext y
      rw [ι_false_p1GlueIsoProjectiveLine k]
      constructor
      · rintro ⟨q, rfl⟩
        change (Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring k).toRingHom) ≫
          (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι) q ∈ (A1Open (Spec (.of k))).carrier
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        exact ((A1SpecIso k).inv (Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring k).toRingHom) q)).2
      · intro hy
        let eA1 : Spec (.of (p1A1Ring k)) ≅ (A1Open (Spec (.of k))).toScheme :=
          Scheme.Spec.mapIso (polyEquivP1A1Ring k).toRingEquiv.toCommRingCatIso.op ≪≫ (A1SpecIso k).symm
        refine ⟨eA1.inv ⟨y, hy⟩, ?_⟩
        change (Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring k).toRingHom) ≫
          (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι) (eA1.inv ⟨y, hy⟩) = y
        rw [← Category.assoc]
        change (eA1.hom ≫ (A1Open (Spec (.of k))).ι) (eA1.inv ⟨y, hy⟩) = y
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
        rfl
    constructor
    · rintro ⟨q, rfl⟩
      have hcomp : DC.ι ⟨false⟩ ≫ π ≫ (p1GlueIsoProjectiveLine k).hom =
          Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg ⟨false⟩)) ≫
            ((p1GlueData k).ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom) :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (p1GlueIsoProjectiveLine k).hom)
            (ι_smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg ⟨false⟩)).trans
            (Category.assoc _ _ _))
      change (DC.ι ⟨false⟩ ≫ π ≫ (p1GlueIsoProjectiveLine k).hom).base q ∈ (A1Open (Spec (.of k))).carrier
      rw [← hA1, hcomp]
      exact ⟨_, rfl⟩
    · intro hx
      change π_H.toHom.base x ∈ (A1Open (Spec (.of k))).carrier at hx
      rw [← hA1] at hx
      obtain ⟨p, hp⟩ := hx
      have hp' : π.base x = ((p1GlueData k).ι ⟨false⟩).base p :=
        (p1GlueIsoProjectiveLine k).hom.homeomorph.injective (by
          change (π ≫ (p1GlueIsoProjectiveLine k).hom).base x = _
          exact hp.symm)
      obtain ⟨z, hz1, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := (p1GlueData k).ι ⟨false⟩) x p hp'
      refine ⟨hpb0.isoPullback.inv.base z, ?_⟩
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]; exact hz1
  have _ : IsOpenImmersion (DC.ι ⟨false⟩) := DC.toSchemeGlueData.ι_isOpenImmersion ⟨false⟩
  let e_open : (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of k))).toScheme ≅ Spec (.of (DC.A ⟨false⟩)) :=
    IsOpenImmersion.isoOfRangeEq (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of k))).ι (DC.ι ⟨false⟩)
      ((Scheme.Opens.range_ι _).trans hrange.symm)
  let e_ring : Spec (.of (DC.A ⟨false⟩)) ≅ Spec (.of (HyperellipticAffineRing 1 g)) :=
    Scheme.Spec.mapIso (hyperA1Equiv g).toRingEquiv.toCommRingCatIso.op
  refine ⟨⟨e_open ≪≫ e_ring, ?_⟩⟩
  apply (cancel_mono ((A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι)).mp
  have hRHS : (π_H.toHom.resLE (A1Open (Spec (.of k))) (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of k))) le_rfl ≫
      (A1SpecIso k).hom) ≫ (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι =
      (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of k))).ι ≫ π_H.toHom := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]
  have h0 : e_ring.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] (HyperellipticAffineRing 1 g))) =
      Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg ⟨false⟩)) ≫
        Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring k).toRingHom) := by
    change Spec.map (CommRingCat.ofHom (hyperA1Equiv g).toRingHom) ≫ _ = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    refine RingHom.ext fun p => ?_
    have hq : (hyperellipticEquivQuadExt 1 g) (algebraMap k[X] (HyperellipticAffineRing 1 g) p) = ⟨p, 0⟩ :=
      (hyperellipticEquivQuadExt 1 g).commutes p
    apply Subtype.ext
    change (hyperA1Equiv g (algebraMap k[X] (HyperellipticAffineRing 1 g) p)).1 =
      ⟨(polyEquivP1A1Ring k p : p1A1Ring k).1, 0⟩
    dsimp only [hyperA1Equiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
    rw [hq]
    apply QuadExt.ext
    · rfl
    · change ((polyEquivP1A1Ring k 0 : p1A1Ring k) : RatFunc k) = 0
      rw [map_zero]; rfl
  have h1 : e_ring.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] (HyperellipticAffineRing 1 g))) ≫
      (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι =
      Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg ⟨false⟩)) ≫
        (p1GlueData k).ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom := by
    rw [ι_false_p1GlueIsoProjectiveLine k, ← Category.assoc, ← Category.assoc, h0]
    simp only [Category.assoc]
  have he_open : e_open.hom ≫ DC.ι ⟨false⟩ = (π_H.toHom ⁻¹ᵁ A1Open (Spec (.of k))).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h2 : e_open.hom ≫ (Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg ⟨false⟩)) ≫
      (p1GlueData k).ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom) =
      (e_open.hom ≫ DC.ι ⟨false⟩) ≫ (π ≫ (p1GlueIsoProjectiveLine k).hom) := by
    have ha : Spec.map (CommRingCat.ofHom (hyperCoverChartHom g hg_mon hg_sep hg_deg ⟨false⟩)) ≫
        (p1GlueData k).ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom =
        DC.ι ⟨false⟩ ≫ π ≫ (p1GlueIsoProjectiveLine k).hom :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (p1GlueIsoProjectiveLine k).hom)
          (ι_smoothHyperellipticGlueCover g hg_mon hg_sep hg_deg ⟨false⟩).symm).trans
          (Category.assoc _ _ _))
    exact (congrArg (e_open.hom ≫ ·) ha).trans (Category.assoc _ _ _).symm
  exact ((Category.assoc (e_open ≪≫ e_ring).hom _ _).trans
    ((Category.assoc e_open.hom e_ring.hom _).trans
      ((congrArg (e_open.hom ≫ ·) h1).trans
        (h2.trans (congrArg (· ≫ (π ≫ (p1GlueIsoProjectiveLine k).hom)) he_open))))).trans hRHS.symm

end SmoothHyperellipticCurvePackaging

end SimplyBranched.Conductors.DDMM
