/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNodalPts

/-!
# Abstract Transport & Chart Helpers for `SpecialFibreNormCharts`

Isolates abstract open-immersion, prime-lifting, `SubringGlueData`, tensor-product `Spec.map`,
and `quadExtAwayEquiv` evaluation lemmas so `SpecialFibreNormCharts.lean` stays fast, concise,
and free of `OreLocalization.instAlgebra` / `whnf` bottlenecks.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section SpecialFibreNormChartsHelpers

/-! ## Open-Immersion & Localization-Lift Helpers -/

/-- Composition of `Spec.map` of an isomorphism, a localization away from `r`, and an isomorphism
is an open immersion. -/
lemma isOpenImmersion_spec_loc_comp {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (e1 : R ≃+* A) (r : A) (e2 : Localization.Away r ≃+* B) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (e2.toRingHom.comp ((algebraMap A (Localization.Away r)).comp e1.toRingHom)))) := by
  rw [show CommRingCat.ofHom (e2.toRingHom.comp ((algebraMap A (Localization.Away r)).comp e1.toRingHom)) =
      CommRingCat.ofHom e1.toRingHom ≫ CommRingCat.ofHom (algebraMap A (Localization.Away r)) ≫
        CommRingCat.ofHom e2.toRingHom from rfl, Spec.map_comp, Spec.map_comp]
  have _ : IsIso (Spec.map (CommRingCat.ofHom e1.toRingHom)) :=
    (Scheme.Spec.mapIso e1.toCommRingCatIso.op).isIso_hom
  have _ : IsIso (Spec.map (CommRingCat.ofHom e2.toRingHom)) :=
    (Scheme.Spec.mapIso e2.toCommRingCatIso.op).isIso_hom
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r)))) :=
    IsOpenImmersion.of_isLocalization r
  infer_instance

/-- Open-immersion helper for the hyperelliptic chart localization map via `quadExtAwayEquiv`. -/
lemma isOpenImmersion_hyper_loc {k R0 : Type u} [Field k] [CommRing R0] [Algebra k R0]
    (h d : k[X]) (e : HyperellipticAffineRing 1 h ≃ₐ[k] R0) :
    let R := HyperellipticAffineRing 1 h
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((quadExtAwayEquiv h d).symm.toRingHom.comp ((algebraMap R S).comp e.symm.toRingHom)))) := by
  intro R S _ _ _
  exact isOpenImmersion_spec_loc_comp e.symm.toRingEquiv (algebraMap k[X] R d)
    (quadExtAwayEquiv h d).symm.toRingEquiv

/-- Open-immersion helper for a `ℙ¹` affine chart localization map. -/
lemma isOpenImmersion_poly_loc {k R0 : Type u} [Field k] [CommRing R0] [Algebra k R0]
    (d : k[X]) (e : k[X] ≃ₐ[k] R0) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((algebraMap k[X] (Localization.Away d)).comp e.symm.toRingHom))) := by
  have h := isOpenImmersion_spec_loc_comp e.symm.toRingEquiv d (RingEquiv.refl (Localization.Away d))
  simpa [RingHom.id_comp] using h

/-- Lifting a prime `y : PrimeSpectrum R0` along `e2.symm ∘ algebraMap R (Away r) ∘ e1.symm`
when `r ∉ (Spec.map e1 y).asIdeal`. -/
lemma spec_comap_loc_equiv_lift {R0 R B : Type u} [CommRing R0] [CommRing R] [CommRing B]
    (e1 : R ≃+* R0) (r : R) (e2 : B ≃+* Localization.Away r)
    (y : PrimeSpectrum R0)
    (hr : r ∉ ((Spec.map (CommRingCat.ofHom e1.toRingHom)).base y).asIdeal) :
    ∃ Q : PrimeSpectrum B,
      (Spec.map (CommRingCat.ofHom
        (e2.symm.toRingHom.comp ((algebraMap R (Localization.Away r)).comp e1.symm.toRingHom)))).base Q = y := by
  let yR : PrimeSpectrum R := (Spec.map (CommRingCat.ofHom e1.toRingHom)).base y
  have hmem : yR ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
    exact hr
  obtain ⟨Q0, hQ0⟩ := hmem
  refine ⟨(Spec.map (CommRingCat.ofHom e2.toRingHom)).base Q0, ?_⟩
  apply PrimeSpectrum.ext
  ext z
  change e2.symm (algebraMap R (Localization.Away r) (e1.symm z)) ∈
      Ideal.comap e2.toRingHom Q0.asIdeal ↔ z ∈ y.asIdeal
  rw [Ideal.mem_comap]
  change e2 (e2.symm (algebraMap R (Localization.Away r) (e1.symm z))) ∈ Q0.asIdeal ↔ z ∈ y.asIdeal
  rw [e2.apply_symm_apply]
  have h1 : algebraMap R (Localization.Away r) (e1.symm z) ∈ Q0.asIdeal ↔ e1.symm z ∈ yR.asIdeal := by
    rw [← hQ0]
    rfl
  have h2 : e1.symm z ∈ yR.asIdeal ↔ z ∈ y.asIdeal := by
    change e1 (e1.symm z) ∈ y.asIdeal ↔ z ∈ y.asIdeal
    rw [e1.apply_symm_apply]
  exact h1.trans h2

/-- Lifting a prime `y : PrimeSpectrum R0` along `(algebraMap R (Away r)).comp e1.symm`. -/
lemma spec_comap_loc_lift {R0 R : Type u} [CommRing R0] [CommRing R]
    (e1 : R ≃+* R0) (r : R) (y : PrimeSpectrum R0)
    (hr : r ∉ ((Spec.map (CommRingCat.ofHom e1.toRingHom)).base y).asIdeal) :
    ∃ Q : PrimeSpectrum (Localization.Away r),
      (Spec.map (CommRingCat.ofHom
        ((algebraMap R (Localization.Away r)).comp e1.symm.toRingHom))).base Q = y := by
  obtain ⟨Q, hQ⟩ := spec_comap_loc_equiv_lift e1 r (RingEquiv.refl (Localization.Away r)) y hr
  exact ⟨Q, hQ⟩

/-- Lifting a prime `y : PrimeSpectrum R0` along the hyperelliptic chart localization map. -/
lemma spec_comap_hyper_loc_lift {k R0 : Type u} [Field k] [CommRing R0] [Algebra k R0]
    (h d : k[X]) (e1 : HyperellipticAffineRing 1 h ≃ₐ[k] R0)
    (y : PrimeSpectrum R0)
    (hd : algebraMap k[X] (HyperellipticAffineRing 1 h) d ∉
      ((Spec.map (CommRingCat.ofHom e1.toRingHom)).base y).asIdeal) :
    let R := HyperellipticAffineRing 1 h
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    ∃ Q : PrimeSpectrum (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)),
      (Spec.map (CommRingCat.ofHom
        ((quadExtAwayEquiv h d).symm.toRingHom.comp
          ((algebraMap R S).comp e1.symm.toRingHom)))).base Q = y := by
  intro R S _ _ _
  exact spec_comap_loc_equiv_lift e1.toRingEquiv (algebraMap k[X] R d)
    (quadExtAwayEquiv h d).toRingEquiv y hd

/-! ## `SubringGlueData` & `Spec.map` Structure Helpers -/

/-- For any `SubringGlueData k F`, a point `y : PrimeSpectrum (D.A i)` not containing `D.loc i j`
lifts to a point `y' : PrimeSpectrum (D.A j)` with the same image in `D.glued`. -/
lemma subringGlue_exists_other_chart {k F : Type u} [CommRing k] [CommRing F] [Algebra k F]
    (D : SubringGlueData k F) (i j : D.J) (y : PrimeSpectrum (D.A i))
    (hloc : D.loc i j ∉ y.asIdeal) :
    ∃ y' : PrimeSpectrum (D.A j), (D.ι j).base y' = (D.ι i).base y := by
  let _ : Algebra (D.A i) (D.A i ⊔ D.A j : Subalgebra k F) :=
    (Subalgebra.inclusion le_sup_left).toAlgebra
  have _ : IsLocalization.Away (D.loc i j) (D.A i ⊔ D.A j : Subalgebra k F) := D.isLoc i j
  have hy_range : y ∈ Set.range (D.toSchemeGlueData.f i j).base := by
    change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (D.A i) (D.A i ⊔ D.A j : Subalgebra k F)))
    rw [PrimeSpectrum.localization_away_comap_range (D.A i ⊔ D.A j : Subalgebra k F) (D.loc i j)]
    exact hloc
  obtain ⟨w, hw⟩ := hy_range
  refine ⟨(D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i).base w, ?_⟩
  change ((D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ D.toSchemeGlueData.ι j).base w =
    (D.toSchemeGlueData.ι i).base y
  have hgc : (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ D.toSchemeGlueData.ι j =
      D.toSchemeGlueData.f i j ≫ D.toSchemeGlueData.ι i := by
    rw [Category.assoc]; exact D.toSchemeGlueData.glue_condition i j
  rw [hgc]
  exact congrArg (D.toSchemeGlueData.ι i).base hw

/-- `hyperInfEquiv g` maps `X` to the gluing localization element `loc ⟨true⟩ ⟨false⟩`. -/
lemma hyperInfEquiv_X_eq_loc {k : Type u} [Field k] (g : k[X])
    (hg_mon : g.Monic) (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree) :
    let _ : Field (HyperCurveField g) := quadExtRatFuncField one_ne_zero hg_mon hg_sep hg_deg
    (hyperInfEquiv g) (algebraMap k[X] (HyperellipticAffineRing 1 (hyperellipticInfPoly g)) Polynomial.X) =
      (smoothHyperellipticGlueData g hg_mon hg_sep hg_deg).loc ⟨true⟩ ⟨false⟩ := by
  intro _
  apply Subtype.ext
  apply QuadExt.ext
  · change ((polyEquivP1InfRing k
      ((hyperellipticEquivQuadExt 1 (hyperellipticInfPoly g))
        (algebraMap k[X] (HyperellipticAffineRing 1 (hyperellipticInfPoly g)) Polynomial.X)).fst).1 : RatFunc k) =
      (ratX k)⁻¹
    rw [(hyperellipticEquivQuadExt 1 (hyperellipticInfPoly g)).commutes Polynomial.X]
    exact polyEquivP1InfRing_X k
  · change ((polyEquivP1InfRing k
      ((hyperellipticEquivQuadExt 1 (hyperellipticInfPoly g))
        (algebraMap k[X] (HyperellipticAffineRing 1 (hyperellipticInfPoly g)) Polynomial.X)).snd).1 : RatFunc k) /
      (ratX k) ^ halfDegCeil g = 0
    rw [(hyperellipticEquivQuadExt 1 (hyperellipticInfPoly g)).commutes Polynomial.X]
    change ((polyEquivP1InfRing k 0 : p1InfRing k) : RatFunc k) / (ratX k) ^ halfDegCeil g = 0
    rw [map_zero, ZeroMemClass.coe_zero, zero_div]

/-- For any ring hom `φ : (A ⊗[R₀] k) →+* B` agreeing with `algebraMap k B` on `1 ⊗ₜ r`,
composing `Spec.map φ` with `Spec.map includeRight` equals `Spec.map (algebraMap k B)`. -/
lemma spec_map_comp_includeRight {R₀ A k B : Type u} [CommRing R₀] [CommRing A]
    [CommRing k] [CommRing B] [Algebra R₀ A] [Algebra R₀ k] [Algebra k B]
    (φ : (A ⊗[R₀] k) →+* B)
    (hφ : ∀ r : k, φ ((1 : A) ⊗ₜ[R₀] r) = algebraMap k B r) :
    Spec.map (CommRingCat.ofHom φ) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := A) (B := k)).toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
  rw [← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext
  ext r
  exact hφ r

/-- Abstract structure-map compatibility for `Spec.map φ ≫ D.ι i ≫ D.str`. -/
lemma spec_map_comp_subringGlue_str {k F B : Type u} [CommRing k] [CommRing F] [CommRing B]
    [Algebra k F] [Algebra k B] (D : SubringGlueData k F) (i : D.J) (φ : D.A i →+* B)
    (hφ : ∀ r : k, φ (algebraMap k (D.A i) r) = algebraMap k B r) :
    Spec.map (CommRingCat.ofHom φ) ≫ D.ι i ≫ D.str =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
  rw [D.ι_str, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext
  ext r
  exact hφ r

/-- For any `SubringGlueData k F`, the canonical generic-point morphisms through any two charts agree. -/
lemma subringGlue_val_comp_ι_eq {k F : Type u} [CommRing k] [CommRing F] [Algebra k F]
    (D : SubringGlueData k F) (i j : D.J) :
    Spec.map (CommRingCat.ofHom (Subalgebra.val (D.A i)).toRingHom) ≫ D.ι i =
      Spec.map (CommRingCat.ofHom (Subalgebra.val (D.A j)).toRingHom) ≫ D.ι j := by
  let toSup : (D.A i ⊔ D.A j : Subalgebra k F) →+* F := (Subalgebra.val (D.A i ⊔ D.A j)).toRingHom
  have hL : Spec.map (CommRingCat.ofHom (Subalgebra.val (D.A i)).toRingHom) =
      Spec.map (CommRingCat.ofHom toSup) ≫ D.toSchemeGlueData.f i j := by
    dsimp only [SubringGlueData.toSchemeGlueData]
    rw [← Spec.map_comp]
    refine congrArg Spec.map ?_
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ => rfl
  have hR : Spec.map (CommRingCat.ofHom (Subalgebra.val (D.A j)).toRingHom) =
      Spec.map (CommRingCat.ofHom toSup) ≫ D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i := by
    dsimp only [SubringGlueData.toSchemeGlueData]
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map ?_
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ => rfl
  have h1 : Spec.map (CommRingCat.ofHom (Subalgebra.val (D.A i)).toRingHom) ≫ D.toSchemeGlueData.ι i =
      Spec.map (CommRingCat.ofHom toSup) ≫ (D.toSchemeGlueData.f i j ≫ D.toSchemeGlueData.ι i) :=
    (congrArg (· ≫ D.toSchemeGlueData.ι i) hL).trans
      (Category.assoc (Spec.map (CommRingCat.ofHom toSup)) (D.toSchemeGlueData.f i j) (D.toSchemeGlueData.ι i))
  have h2 : Spec.map (CommRingCat.ofHom toSup) ≫ (D.toSchemeGlueData.f i j ≫ D.toSchemeGlueData.ι i) =
      Spec.map (CommRingCat.ofHom toSup) ≫
        (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i ≫ D.toSchemeGlueData.ι j) :=
    congrArg (Spec.map (CommRingCat.ofHom toSup) ≫ ·) (D.toSchemeGlueData.glue_condition i j).symm
  have h3a : Spec.map (CommRingCat.ofHom toSup) ≫
        (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i ≫ D.toSchemeGlueData.ι j) =
      Spec.map (CommRingCat.ofHom toSup) ≫
        ((D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ D.toSchemeGlueData.ι j) :=
    congrArg (Spec.map (CommRingCat.ofHom toSup) ≫ ·)
      (Category.assoc (D.toSchemeGlueData.t i j) (D.toSchemeGlueData.f j i) (D.toSchemeGlueData.ι j)).symm
  have h3b : Spec.map (CommRingCat.ofHom toSup) ≫
        ((D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) ≫ D.toSchemeGlueData.ι j) =
      (Spec.map (CommRingCat.ofHom toSup) ≫ (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i)) ≫
        D.toSchemeGlueData.ι j :=
    (Category.assoc (Spec.map (CommRingCat.ofHom toSup))
      (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i) (D.toSchemeGlueData.ι j)).symm
  have h3c : (Spec.map (CommRingCat.ofHom toSup) ≫ (D.toSchemeGlueData.t i j ≫ D.toSchemeGlueData.f j i)) ≫
        D.toSchemeGlueData.ι j =
      Spec.map (CommRingCat.ofHom (Subalgebra.val (D.A j)).toRingHom) ≫ D.toSchemeGlueData.ι j :=
    congrArg (· ≫ D.toSchemeGlueData.ι j) hR.symm
  exact h1.trans (h2.trans (h3a.trans (h3b.trans h3c)))

/-! ## `quadExtAwayEquiv`, `ℙ¹` Polynomial Unit, and Dominance Helpers -/

/-- `k`-algebra compatibility of `(quadExtAwayEquiv h d).symm`. -/
lemma quadExtAwayEquiv_symm_comp_algebraMap {k : Type u} [Field k] (h d : k[X]) (r : k) :
    let R := HyperellipticAffineRing 1 h
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    (quadExtAwayEquiv h d).symm (algebraMap R S (algebraMap k R r)) =
      algebraMap k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)) r := by
  intro R S _ _ _
  exact (quadExtAwayEquiv h d).symm.commutes r

/-- Evaluation of `quadExtAwayEquiv h d` on polynomial pairs `⟨algebraMap a, algebraMap b⟩`. -/
lemma quadExtAwayEquiv_mk {k : Type u} [Field k] (h d a b : k[X]) :
    let R := HyperellipticAffineRing 1 h
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    quadExtAwayEquiv h d
        ⟨algebraMap k[X] (Localization.Away d) a, algebraMap k[X] (Localization.Away d) b⟩ =
      algebraMap R S (algebraMap k[X] R a + algebraMap k[X] R b * hyperellipticY 1 h) := by
  intro R S _ _ _
  let _ : Algebra k[X] S := ((algebraMap R S).comp (algebraMap k[X] R)).toAlgebra
  have hlift : ∀ x : k[X],
      IsLocalization.Away.lift (S := Localization.Away d) d
        (g := (algebraMap R S).comp (algebraMap k[X] R))
        (IsLocalization.Away.algebraMap_isUnit (algebraMap k[X] R d))
        (algebraMap k[X] (Localization.Away d) x) = algebraMap R S (algebraMap k[X] R x) := fun x =>
    IsLocalization.Away.lift_eq (S := Localization.Away d) d
      (g := (algebraMap R S).comp (algebraMap k[X] R))
      (IsLocalization.Away.algebraMap_isUnit (algebraMap k[X] R d)) x
  change IsLocalization.Away.lift d _ (algebraMap k[X] (Localization.Away d) a) +
    IsLocalization.Away.lift d _ (algebraMap k[X] (Localization.Away d) b) *
      algebraMap R S (hyperellipticY 1 h) =
    algebraMap R S (algebraMap k[X] R a + algebraMap k[X] R b * hyperellipticY 1 h)
  rw [hlift a, hlift b, map_add, map_mul]

/-- Explicit formula for `(quadExtAwayEquiv g d).symm (algebraMap _ _ ((hyperA1Equiv g).symm z))`. -/
lemma quadExtAwayEquiv_symm_hyperA1Equiv_symm {k : Type u} [Field k] (g d : k[X])
    (z : hyperA1Subalgebra g) :
    let R := HyperellipticAffineRing 1 g
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    (quadExtAwayEquiv g d).symm (algebraMap R S ((hyperA1Equiv g).symm z)) =
      ⟨algebraMap k[X] (Localization.Away d) ((polyEquivP1A1Ring k).symm ⟨z.1.fst, z.2.1⟩),
       algebraMap k[X] (Localization.Away d) ((polyEquivP1A1Ring k).symm ⟨z.1.snd, z.2.2⟩)⟩ := by
  intro R S _ _ _
  apply (quadExtAwayEquiv g d).injective
  rw [AlgEquiv.apply_symm_apply, quadExtAwayEquiv_mk]
  rfl

/-- Explicit formula for `(quadExtAwayEquiv (hyperellipticInfPoly g) d).symm (algebraMap _ _ ((hyperInfEquiv g).symm z))`. -/
lemma quadExtAwayEquiv_symm_hyperInfEquiv_symm {k : Type u} [Field k] (g d : k[X])
    (z : hyperInfSubalgebra g) :
    let R := HyperellipticAffineRing 1 (hyperellipticInfPoly g)
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) (hyperellipticInfPoly g))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    (quadExtAwayEquiv (hyperellipticInfPoly g) d).symm (algebraMap R S ((hyperInfEquiv g).symm z)) =
      ⟨algebraMap k[X] (Localization.Away d) ((polyEquivP1InfRing k).symm ⟨z.1.fst, z.2.1⟩),
       algebraMap k[X] (Localization.Away d)
         ((polyEquivP1InfRing k).symm ⟨z.1.snd * (ratX k) ^ halfDegCeil g, z.2.2⟩)⟩ := by
  intro R S _ _ _
  apply (quadExtAwayEquiv (hyperellipticInfPoly g) d).injective
  rw [AlgEquiv.apply_symm_apply, quadExtAwayEquiv_mk]
  rfl

/-- Structure-map compatibility for a hyperelliptic chart localization map into `D.glued`. -/
lemma spec_map_hyper_loc_comp_str {k F : Type u} [Field k] [CommRing F] [Algebra k F]
    (D : SubringGlueData k F) (i : D.J) (h d : k[X])
    (e : HyperellipticAffineRing 1 h ≃ₐ[k] D.A i) :
    let R := HyperellipticAffineRing 1 h
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    Spec.map (CommRingCat.ofHom
      ((quadExtAwayEquiv h d).symm.toRingHom.comp ((algebraMap R S).comp e.symm.toRingHom))) ≫
      D.ι i ≫ D.str =
      Spec.map (CommRingCat.ofHom
        (algebraMap k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) h)))) := by
  intro R S _ _ _
  exact spec_map_comp_subringGlue_str D i _ fun r => by
    change (quadExtAwayEquiv h d).symm (algebraMap R S (e.symm (algebraMap k (D.A i) r))) = _
    rw [e.symm.commutes r]
    exact quadExtAwayEquiv_symm_comp_algebraMap h d r

/-- Structure-map compatibility for a `ℙ¹` chart localization map into `D.glued`. -/
lemma spec_map_poly_loc_comp_str {k F : Type u} [Field k] [CommRing F] [Algebra k F]
    (D : SubringGlueData k F) (i : D.J) (d : k[X]) (e : k[X] ≃ₐ[k] D.A i) :
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    Spec.map (CommRingCat.ofHom ((algebraMap k[X] (Localization.Away d)).comp e.symm.toRingHom)) ≫
      D.ι i ≫ D.str =
      Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away d))) := by
  intro _
  exact spec_map_comp_subringGlue_str D i _ fun r => by
    change algebraMap k[X] (Localization.Away d) (e.symm (algebraMap k (D.A i) r)) = _
    rw [e.symm.commutes r]
    rfl

/-- Any nonzero polynomial `q : k[X]` maps to a unit in `RatFunc k` via `polyEquivP1A1Ring k`. -/
lemma isUnit_polyEquivP1A1Ring_val (k : Type u) [Field k] (q : k[X]) (hq : q ≠ 0) :
    IsUnit (((polyEquivP1A1Ring k q : p1A1Ring k) : RatFunc k)) :=
  isUnit_iff_ne_zero.mpr fun h0 =>
    hq ((polyEquivP1A1Ring k).injective
      (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (polyEquivP1A1Ring k))).symm)))

/-- Any nonzero polynomial `q : k[X]` maps to a unit in `RatFunc k` via `polyEquivP1InfRing k`. -/
lemma isUnit_polyEquivP1InfRing_val (k : Type u) [Field k] (q : k[X]) (hq : q ≠ 0) :
    IsUnit (((polyEquivP1InfRing k q : p1InfRing k) : RatFunc k)) :=
  isUnit_iff_ne_zero.mpr fun h0 =>
    hq ((polyEquivP1InfRing k).injective
      (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (polyEquivP1InfRing k))).symm)))

/-- Function-field evaluation on `hyperA1Subalgebra g` through `quadExtAwayEquiv g d`. -/
lemma quadExtA1_loc_lift_hyperA1 {k : Type u} [Field k] (g d : k[X]) (hd : d ≠ 0)
    (z : hyperA1Subalgebra g) :
    let R := HyperellipticAffineRing 1 g
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    let m : k[X] →+* RatFunc k :=
      (Subalgebra.val (p1A1Ring k)).toRingHom.comp (polyEquivP1A1Ring k).toRingHom
    let base : Localization.Away d →+* RatFunc k :=
      IsLocalization.Away.lift d (g := m) (isUnit_polyEquivP1A1Ring_val k d hd)
    let q := (quadExtAwayEquiv g d).symm (algebraMap R S ((hyperA1Equiv g).symm z))
    (⟨base q.fst, base q.snd⟩ : HyperCurveField g) = z.1 := by
  intro R S _ _ _ m base q
  have hmu : IsUnit (m d) := isUnit_polyEquivP1A1Ring_val k d hd
  dsimp only [q]
  rw [quadExtAwayEquiv_symm_hyperA1Equiv_symm g d z]
  apply QuadExt.ext
  · exact (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu
      ((polyEquivP1A1Ring k).symm ⟨z.1.fst, z.2.1⟩)).trans
      (congrArg Subtype.val ((polyEquivP1A1Ring k).apply_symm_apply ⟨z.1.fst, z.2.1⟩))
  · exact (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu
      ((polyEquivP1A1Ring k).symm ⟨z.1.snd, z.2.2⟩)).trans
      (congrArg Subtype.val ((polyEquivP1A1Ring k).apply_symm_apply ⟨z.1.snd, z.2.2⟩))

/-- Function-field evaluation on `hyperInfSubalgebra g` through `quadExtAwayEquiv (hyperellipticInfPoly g) d`. -/
lemma quadExtInf_loc_lift_hyperInf {k : Type u} [Field k] (g d : k[X]) (hd : d ≠ 0)
    (z : hyperInfSubalgebra g) :
    let R := HyperellipticAffineRing 1 (hyperellipticInfPoly g)
    let S := Localization.Away (algebraMap k[X] R d)
    let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) (hyperellipticInfPoly g))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    let m : k[X] →+* RatFunc k :=
      (Subalgebra.val (p1InfRing k)).toRingHom.comp (polyEquivP1InfRing k).toRingHom
    let base : Localization.Away d →+* RatFunc k :=
      IsLocalization.Away.lift d (g := m) (isUnit_polyEquivP1InfRing_val k d hd)
    let q := (quadExtAwayEquiv (hyperellipticInfPoly g) d).symm (algebraMap R S ((hyperInfEquiv g).symm z))
    (⟨base q.fst, base q.snd / (ratX k) ^ halfDegCeil g⟩ : HyperCurveField g) = z.1 := by
  intro R S _ _ _ m base q
  have hmu : IsUnit (m d) := isUnit_polyEquivP1InfRing_val k d hd
  dsimp only [q]
  rw [quadExtAwayEquiv_symm_hyperInfEquiv_symm g d z]
  have hxm_ne : (ratX k) ^ halfDegCeil g ≠ 0 := pow_ne_zero _ (ratX_ne_zero k)
  apply QuadExt.ext
  · exact (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu
      ((polyEquivP1InfRing k).symm ⟨z.1.fst, z.2.1⟩)).trans
      (congrArg Subtype.val ((polyEquivP1InfRing k).apply_symm_apply ⟨z.1.fst, z.2.1⟩))
  · have h1 := (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu
      ((polyEquivP1InfRing k).symm ⟨z.1.snd * (ratX k) ^ halfDegCeil g, z.2.2⟩)).trans
      (congrArg Subtype.val ((polyEquivP1InfRing k).apply_symm_apply ⟨z.1.snd * (ratX k) ^ halfDegCeil g, z.2.2⟩))
    exact (congrArg (· / (ratX k) ^ halfDegCeil g) h1).trans (mul_div_cancel_right₀ _ hxm_ne)

/-- For an open immersion `f : Spec R ⟶ X` into an irreducible scheme and an injective ring hom
`ι : R →+* F` into a field, the composite `Spec F ⟶ Spec R ⟶ X` is dominant. -/
lemma isDominant_spec_inj_comp_open {X : Scheme.{u}} [IrreducibleSpace X]
    {R F : Type u} [CommRing R] [Field F]
    (f : Spec (.of R) ⟶ X) [IsOpenImmersion f] (ι : R →+* F) (hι : Function.Injective ι) :
    IsDominant (Spec.map (CommRingCat.ofHom ι) ≫ f) := by
  have _ : IsDomain R := Function.Injective.isDomain ι hι
  have _ : Nonempty (Spec (.of R)) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  have _ : IsDominant f := isDominant_of_openImmersion_irreducible f
  have hbot : (Spec.map (CommRingCat.ofHom ι)).base ⟨⊥, Ideal.isPrime_bot⟩ = ⟨⊥, Ideal.isPrime_bot⟩ := by
    apply PrimeSpectrum.ext
    ext r
    change ι r = 0 ↔ r = 0
    exact ⟨fun h => hι (h.trans (map_zero ι).symm), fun h => by rw [h, map_zero]⟩
  have _ : IsDominant (Spec.map (CommRingCat.ofHom ι)) := by
    rw [isDominant_iff, denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro P
    have hcl : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈
        Set.range (Spec.map (CommRingCat.ofHom ι)).base :=
      ⟨⟨⊥, Ideal.isPrime_bot⟩, hbot⟩
    let P' : PrimeSpectrum R := P
    have hgen : P' ∈ closure ({(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)} : Set (PrimeSpectrum R)) := by
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
      simp
    exact closure_mono (Set.singleton_subset_iff.mpr hcl) hgen
  infer_instance

/-- Injectivity of `IsLocalization.Away.lift d` into `RatFunc k` via `polyEquivP1A1Ring k`. -/
lemma p1A1LocLift_injective (k : Type u) [Field k] (d : k[X])
    (hu : IsUnit (((polyEquivP1A1Ring k d : p1A1Ring k) : RatFunc k))) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away d) d
      (g := (Subalgebra.val (p1A1Ring k)).toRingHom.comp (polyEquivP1A1Ring k).toRingHom) hu) := by
  intro a b hab
  let m : k[X] →+* RatFunc k :=
    (Subalgebra.val (p1A1Ring k)).toRingHom.comp (polyEquivP1A1Ring k).toRingHom
  have hmu : IsUnit (m d) := hu
  let φ : Localization.Away d →+* RatFunc k := IsLocalization.Away.lift d (g := m) hmu
  have hlift : ∀ p : k[X], φ (algebraMap k[X] (Localization.Away d) p) = m p :=
    fun p => IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu p
  obtain ⟨p₁, s₁, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) a
  obtain ⟨p₂, s₂, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers d) b
  have hm1 : φ (IsLocalization.mk' (Localization.Away d) p₁ s₁) * m s₁.1 = m p₁ := by
    have h := congrArg φ (IsLocalization.mk'_spec (Localization.Away d) p₁ s₁)
    rw [map_mul, hlift s₁.1, hlift p₁] at h
    exact h
  have hm2 : φ (IsLocalization.mk' (Localization.Away d) p₂ s₂) * m s₂.1 = m p₂ := by
    have h := congrArg φ (IsLocalization.mk'_spec (Localization.Away d) p₂ s₂)
    rw [map_mul, hlift s₂.1, hlift p₂] at h
    exact h
  have h1 : m (p₁ * s₂.1) = m (p₂ * s₁.1) := by
    rw [map_mul, map_mul, ← hm1, ← hm2]
    rw [show φ (IsLocalization.mk' (Localization.Away d) p₁ s₁) =
        φ (IsLocalization.mk' (Localization.Away d) p₂ s₂) from hab]
    ring
  have h2 : p₁ * s₂.1 = p₂ * s₁.1 := (polyEquivP1A1Ring k).injective (Subtype.ext h1)
  rw [IsLocalization.mk'_eq_iff_eq']
  exact (IsLocalization.eq_iff_exists (Submonoid.powers d) _).mpr
    ⟨1, by simp only [OneMemClass.coe_one, one_mul]; linear_combination h2⟩

/-! ## Scheme-Base & Function-Field Chart Embedding Helpers -/

lemma scheme_comp_base_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {p : X} {y : Y} {z : Z}
    (hf : f.base p = y) (hg : g.base y = z) : (f ≫ g).base p = z := by
  rw [Scheme.Hom.comp_apply, hf, hg]

lemma spec_map_comp_eq_of_apply {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {Y : Scheme.{u}} (ι : Spec (.of R) ⟶ Y) (f : R →+* S) (g : S →+* T) (h : R →+* T)
    (heq : ∀ z : R, g (f z) = h z) :
    Spec.map (CommRingCat.ofHom g) ≫ (Spec.map (CommRingCat.ofHom f) ≫ ι) =
      Spec.map (CommRingCat.ofHom h) ≫ ι := by
  rw [← Category.assoc, ← Spec.map_comp]
  refine congrArg (· ≫ ι) (congrArg Spec.map ?_)
  apply CommRingCat.hom_ext
  exact RingHom.ext heq

/-- `A¹`-chart `k`-algebra embedding `QuadExt (Localization.Away d) g →ₐ[k] HyperCurveField g`. -/
def quadExtA1LocToFuncField {k : Type u} [Field k] (g d : k[X]) (hd : d ≠ 0) :
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    let _ : Algebra k (HyperCurveField g) :=
      ((algebraMap (RatFunc k) (HyperCurveField g)).comp (algebraMap k (RatFunc k))).toAlgebra
    QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g) →ₐ[k] HyperCurveField g :=
  let _ : Algebra k (Localization.Away d) :=
    ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
  let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g)) :=
    ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
  let _ : Algebra k (HyperCurveField g) :=
    ((algebraMap (RatFunc k) (HyperCurveField g)).comp (algebraMap k (RatFunc k))).toAlgebra
  let m : k[X] →+* RatFunc k :=
    (Subalgebra.val (p1A1Ring k)).toRingHom.comp (polyEquivP1A1Ring k).toRingHom
  have hmu : IsUnit (m d) := isUnit_polyEquivP1A1Ring_val k d hd
  let base : Localization.Away d →+* RatFunc k :=
    IsLocalization.Away.lift (S := Localization.Away d) d (g := m) hmu
  have hbg : base (algebraMap k[X] (Localization.Away d) g) = fRat 1 g := by
    have h1 := IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu g
    change base (algebraMap k[X] (Localization.Away d) g) = m g at h1
    rw [h1]
    change ((polyEquivP1A1Ring k g : p1A1Ring k) : RatFunc k) = fRat 1 g
    rw [polyEquivP1A1Ring_coe_eq, fRat_eq_algebraMap, map_one, one_mul]
  { toFun := fun z => ⟨base z.fst, base z.snd⟩
    map_one' := QuadExt.ext (map_one base) (map_zero base)
    map_mul' := fun x y => QuadExt.ext
      (by simp only [quadExt_mul_fst, map_add, map_mul, hbg])
      (by simp only [quadExt_mul_snd, map_add, map_mul])
    map_zero' := QuadExt.ext (map_zero base) (map_zero base)
    map_add' := fun x y => QuadExt.ext (map_add base _ _) (map_add base _ _)
    commutes' := fun r => QuadExt.ext (by
      have h1 := IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu (Polynomial.C r)
      change base (algebraMap k[X] (Localization.Away d) (Polynomial.C r)) = algebraMap k (RatFunc k) r
      change base (algebraMap k[X] (Localization.Away d) (Polynomial.C r)) = m (Polynomial.C r) at h1
      rw [h1]
      change ((polyEquivP1A1Ring k (Polynomial.C r) : p1A1Ring k) : RatFunc k) = algebraMap k (RatFunc k) r
      rw [← Polynomial.algebraMap_eq, (polyEquivP1A1Ring k).commutes r]; rfl) (map_zero base) }

/-- `∞`-chart `k`-algebra embedding `QuadExt (Localization.Away d) (hyperellipticInfPoly g) →ₐ[k] HyperCurveField g`. -/
def quadExtInfLocToFuncField {k : Type u} [Field k] (g d : k[X]) (hd : d ≠ 0) :
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) (hyperellipticInfPoly g))) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    let _ : Algebra k (HyperCurveField g) :=
      ((algebraMap (RatFunc k) (HyperCurveField g)).comp (algebraMap k (RatFunc k))).toAlgebra
    QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) (hyperellipticInfPoly g)) →ₐ[k]
      HyperCurveField g :=
  let _ : Algebra k (Localization.Away d) :=
    ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
  let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) (hyperellipticInfPoly g))) :=
    ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
  let _ : Algebra k (HyperCurveField g) :=
    ((algebraMap (RatFunc k) (HyperCurveField g)).comp (algebraMap k (RatFunc k))).toAlgebra
  let m : k[X] →+* RatFunc k :=
    (Subalgebra.val (p1InfRing k)).toRingHom.comp (polyEquivP1InfRing k).toRingHom
  have hmu : IsUnit (m d) := isUnit_polyEquivP1InfRing_val k d hd
  let base : Localization.Away d →+* RatFunc k :=
    IsLocalization.Away.lift (S := Localization.Away d) d (g := m) hmu
  have hbg : base (algebraMap k[X] (Localization.Away d) (hyperellipticInfPoly g)) =
      ((ratX k)⁻¹) ^ (2 * halfDegCeil g) * fRat 1 g := by
    have h1 := IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu (hyperellipticInfPoly g)
    change base (algebraMap k[X] (Localization.Away d) (hyperellipticInfPoly g)) =
      m (hyperellipticInfPoly g) at h1
    rw [h1]
    change ((polyEquivP1InfRing k (hyperellipticInfPoly g) : p1InfRing k) : RatFunc k) = _
    rw [polyEquivP1InfRing_coe_eq, hyperellipticInfPoly_eval_inv]
  { toFun := fun z => ⟨base z.fst, base z.snd / (ratX k) ^ halfDegCeil g⟩
    map_one' := QuadExt.ext (map_one base) (by change base 0 / _ = 0; rw [map_zero, zero_div])
    map_mul' := fun x y => QuadExt.ext
      (by
        simp only [quadExt_mul_fst, map_add, map_mul, hbg]
        rw [inv_pow, show (ratX k) ^ (2 * halfDegCeil g) =
          (ratX k) ^ halfDegCeil g * (ratX k) ^ halfDegCeil g by rw [← pow_add, two_mul],
          mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring)
      (by simp only [quadExt_mul_snd, map_add, map_mul, div_eq_mul_inv]; ring)
    map_zero' := QuadExt.ext (map_zero base) (by change base 0 / _ = 0; rw [map_zero, zero_div])
    map_add' := fun x y => QuadExt.ext (map_add base _ _) (by change base (x.snd + y.snd) / _ = _; rw [map_add, add_div]; rfl)
    commutes' := fun r => QuadExt.ext (by
      have h1 := IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu (Polynomial.C r)
      change base (algebraMap k[X] (Localization.Away d) (Polynomial.C r)) = algebraMap k (RatFunc k) r
      change base (algebraMap k[X] (Localization.Away d) (Polynomial.C r)) = m (Polynomial.C r) at h1
      rw [h1]
      change ((polyEquivP1InfRing k (Polynomial.C r) : p1InfRing k) : RatFunc k) = algebraMap k (RatFunc k) r
      rw [← Polynomial.algebraMap_eq, (polyEquivP1InfRing k).commutes r]; rfl)
      (by change base 0 / _ = 0; rw [map_zero, zero_div]) }

/-- `A¹`-chart `k`-algebra embedding `Localization.Away d →ₐ[k] RatFunc k`. -/
def p1A1LocToFuncField (k : Type u) [Field k] (d : k[X]) (hd : d ≠ 0) :
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    Localization.Away d →ₐ[k] RatFunc k :=
  let _ : Algebra k (Localization.Away d) :=
    ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
  let m : k[X] →+* RatFunc k :=
    (Subalgebra.val (p1A1Ring k)).toRingHom.comp (polyEquivP1A1Ring k).toRingHom
  have hmu : IsUnit (m d) := isUnit_polyEquivP1A1Ring_val k d hd
  { toRingHom := IsLocalization.Away.lift (S := Localization.Away d) d (g := m) hmu
    commutes' := fun r => by
      have h1 := IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu (Polynomial.C r)
      change IsLocalization.Away.lift (S := Localization.Away d) d (g := m) hmu
        (algebraMap k[X] (Localization.Away d) (Polynomial.C r)) = algebraMap k (RatFunc k) r
      rw [h1]
      change ((polyEquivP1A1Ring k (Polynomial.C r) : p1A1Ring k) : RatFunc k) = algebraMap k (RatFunc k) r
      rw [← Polynomial.algebraMap_eq, (polyEquivP1A1Ring k).commutes r]; rfl }

/-- `∞`-chart `k`-algebra embedding `Localization.Away d →ₐ[k] RatFunc k`. -/
def p1InfLocToFuncField (k : Type u) [Field k] (d : k[X]) (hd : d ≠ 0) :
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    Localization.Away d →ₐ[k] RatFunc k :=
  let _ : Algebra k (Localization.Away d) :=
    ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
  let m : k[X] →+* RatFunc k :=
    (Subalgebra.val (p1InfRing k)).toRingHom.comp (polyEquivP1InfRing k).toRingHom
  have hmu : IsUnit (m d) := isUnit_polyEquivP1InfRing_val k d hd
  { toRingHom := IsLocalization.Away.lift (S := Localization.Away d) d (g := m) hmu
    commutes' := fun r => by
      have h1 := IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := m) hmu (Polynomial.C r)
      change IsLocalization.Away.lift (S := Localization.Away d) d (g := m) hmu
        (algebraMap k[X] (Localization.Away d) (Polynomial.C r)) = algebraMap k (RatFunc k) r
      rw [h1]
      change ((polyEquivP1InfRing k (Polynomial.C r) : p1InfRing k) : RatFunc k) = algebraMap k (RatFunc k) r
      rw [← Polynomial.algebraMap_eq, (polyEquivP1InfRing k).commutes r]; rfl }

lemma quadExtA1LocToFuncField_injective {k : Type u} [Field k] (g d : k[X]) (hd : d ≠ 0) :
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    let _ : Algebra k (QuadExt (Localization.Away d) (algebraMap k[X] (Localization.Away d) g)) :=
      ((algebraMap (Localization.Away d) _).comp (algebraMap k (Localization.Away d))).toAlgebra
    let _ : Algebra k (HyperCurveField g) :=
      ((algebraMap (RatFunc k) (HyperCurveField g)).comp (algebraMap k (RatFunc k))).toAlgebra
    Function.Injective (quadExtA1LocToFuncField g d hd).toRingHom := by
  intro _ _ _ x y hxy
  exact QuadExt.ext
    (p1A1LocLift_injective k d (isUnit_polyEquivP1A1Ring_val k d hd) (congrArg QuadExt.fst hxy))
    (p1A1LocLift_injective k d (isUnit_polyEquivP1A1Ring_val k d hd) (congrArg QuadExt.snd hxy))

lemma p1A1LocToFuncField_injective (k : Type u) [Field k] (d : k[X]) (hd : d ≠ 0) :
    let _ : Algebra k (Localization.Away d) :=
      ((algebraMap k[X] (Localization.Away d)).comp Polynomial.C).toAlgebra
    Function.Injective (p1A1LocToFuncField k d hd).toRingHom := by
  intro _
  exact p1A1LocLift_injective k d (isUnit_polyEquivP1A1Ring_val k d hd)

end SpecialFibreNormChartsHelpers

end SimplyBranched.Conductors.DDMM
