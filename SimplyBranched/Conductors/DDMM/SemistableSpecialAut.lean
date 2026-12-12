/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreNormProps

/-!
# Special-Fibre Inertia Automorphism `clusterSpecialAut` and `clusterCompIso_ν`

Constructs `clusterSpecialFibreAction : SpecialFibreActionData ...` and packages the complete
`clusterSemistableModel : SemistableModel p L H`:
1. `clusterSpecialAut σ : X₀ ≅ X₀` (induced by `clusterCoverAut σ` on `X₀ = ℋ ×_{Spec 𝒪_L} Spec k̄`),
   with `one`, `mul`, `over`, `compat`.
2. `clusterCompIso_ν`: `(clusterCompIso σ v).hom ≫ ν_{σ•v} = ν_v ≫ (clusterSpecialAut σ).hom`,
   proved by `ext_of_isDominant_of_isSeparated` on the generic point of `C_v`.
3. `clusterCompIso_p_dst` (on `A¹` via `ι_false_smoothHyperellipticGlueHomOfAffine` & `p1AffineIso_restrict_A1`),
   3-line `clusterNodeIso_smul`, 5-line `clusterCompIso_p_src`, and 2-line `clusterWild_branch_pres`.
4. `clusterSpecialFibreAction` and `clusterSemistableModel : SemistableModel p L H`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open AlgebraicGeometry CategoryTheory Limits
open scoped Polynomial TensorProduct IntermediateField

universe u

section AbstractSpecialAutHelpers

lemma p1Glue_ι_false_p1AffineIso {k : Type u} [Field k] (a : kˣ) (γ : k) :
    ((p1GlueData k).ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom) ≫ (p1AffineIso k a γ).hom =
      Spec.map (CommRingCat.ofHom (p1A1AffineHom k a γ)) ≫
        (p1GlueData k).ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine k).hom := by
  have hι := ι_false_p1GlueIsoProjectiveLine k
  have hring : CommRingCat.ofHom (polyAffineEquiv a γ).toRingHom ≫
      CommRingCat.ofHom (polyEquivP1A1Ring k).toRingEquiv.toRingHom =
      CommRingCat.ofHom (polyEquivP1A1Ring k).toRingEquiv.toRingHom ≫ CommRingCat.ofHom (p1A1AffineHom k a γ) := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro q
    apply Subtype.ext
    change ((polyEquivP1A1Ring k (polyAffineEquiv a γ q) : p1A1Ring k) : RatFunc k) =
      ratAffineEquiv k a γ ((polyEquivP1A1Ring k q : p1A1Ring k) : RatFunc k)
    rw [polyEquivP1A1Ring_coe_eq, polyEquivP1A1Ring_coe_eq, ratAffineEquiv_algebraMap]
  refine (congrArg (· ≫ (p1AffineIso k a γ).hom) hι).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom (polyEquivP1A1Ring k).toRingEquiv.toRingHom) ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg ((A1SpecIso k).inv ≫ ·) (p1AffineIso_restrict_A1 k a γ)).trans
      (Iso.inv_hom_id_assoc _ _)))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (A1SpecIso k).inv ≫ (A1Open (Spec (.of k))).ι)
    ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map hring).trans (Spec.map_comp _ _)))).trans
    (Category.assoc _ _ _))).trans ?_
  exact congrArg (Spec.map (CommRingCat.ofHom (p1A1AffineHom k a γ)) ≫ ·) hι.symm

def specialPullbackMapIso {C : Type*} [Category C]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    [HasPullback f₁ g₁] [HasPullback f₂ g₂]
    (e₁ : X₁ ≅ X₂) (e₂ : Y₁ ≅ Y₂) (e₃ : Z₁ ≅ Z₂)
    (h₁ : e₁.hom ≫ f₂ = f₁ ≫ e₃.hom) (h₂ : e₂.hom ≫ g₂ = g₁ ≫ e₃.hom) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.map f₁ g₁ f₂ g₂ e₁.hom e₂.hom e₃.hom h₁.symm h₂.symm
  inv := pullback.map f₂ g₂ f₁ g₁ e₁.inv e₂.inv e₃.inv
    (by rw [← cancel_epi e₁.hom, Iso.hom_inv_id_assoc, ← Category.assoc, h₁, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
    (by rw [← cancel_epi e₂.hom, Iso.hom_inv_id_assoc, ← Category.assoc, h₂, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]

private lemma subringGlue_ι_gluedAut_hom_eq {R F : Type u} [CommRing R] [CommRing F] [Algebra R F]
    (D : SubringGlueData R F) (τ : F ≃+* F) (π : D.J ≃ D.J)
    (hτ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π i) ↔ τ x ∈ D.A i)
    (i j : D.J) (hij : π i = j) :
    D.ι i ≫ (D.gluedAut τ π hτ).hom =
      Spec.map (CommRingCat.ofHom
        ({ toFun := fun x => ⟨τ x.1, (hτ i x.1).mp (hij.symm ▸ x.2)⟩
           map_one' := Subtype.ext (map_one τ)
           map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _)
           map_zero' := Subtype.ext (map_zero τ)
           map_add' := fun _ _ => Subtype.ext (map_add τ _ _) } : D.A j →+* D.A i)) ≫
      D.ι j := by
  subst hij
  exact D.ι_gluedAut_hom τ π hτ i

private lemma spec_map_comp3 {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] {X : Scheme.{u}} (f₀ : A →+* B) (f₁ : B →+* C) (f₂ : C →+* D)
    (g : A →+* D) (hg : ∀ x, g x = f₂ (f₁ (f₀ x))) (ι : Spec (.of A) ⟶ X) :
    Spec.map (CommRingCat.ofHom f₂) ≫ Spec.map (CommRingCat.ofHom f₁) ≫
      Spec.map (CommRingCat.ofHom f₀) ≫ ι =
    Spec.map (CommRingCat.ofHom g) ≫ ι := by
  simp only [← Category.assoc, ← Spec.map_comp]
  exact congrArg (· ≫ ι) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => (hg x).symm)))

end AbstractSpecialAutHelpers

section SemistableSpecialAut

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ) (c : K) (f : K[X])

/-! ## Section 1: Special-Fibre Inertia Automorphism `clusterSpecialAut` -/

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma closedPointMorph_galRingEquiv (σ : inertiaSubgroup p K L) :
    closedPointMorph L ≫ Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹.1).toRingHom) =
      closedPointMorph L := by
  dsimp only [closedPointMorph]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext r
  exact resBar_galRingEquiv_inertia σ⁻¹ r

/-- Contravariant inertia automorphism `clusterSpecialAut σ : X₀ ≅ X₀` over `Spec k̄`. -/
def clusterSpecialAut (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) :
    specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) ≅
      specialFibreOf L (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) :=
  let aut := clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ.1
  let eBase : Spec (.of (normRingOfIntegers L)) ≅ Spec (.of (normRingOfIntegers L)) :=
    Scheme.Spec.mapIso (galRingEquiv σ⁻¹.1).toCommRingCatIso.op
  specialPullbackMapIso aut (Iso.refl _) eBase
    (clusterCoverAut_str (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ.1)
    (by rw [Iso.refl_hom, Category.id_comp]; exact (closedPointMorph_galRingEquiv σ).symm)

lemma clusterSpecialAut_one (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 1 =
      Iso.refl _ := by
  ext1; apply pullback.hom_ext
  · dsimp only [clusterSpecialAut, specialPullbackMapIso]
    rw [pullback.lift_fst, Iso.refl_hom, Category.id_comp,
      show (1 : inertiaSubgroup p K L).1 = 1 from rfl, clusterCoverAut_one, Iso.refl_hom, Category.comp_id]
  · dsimp only [clusterSpecialAut, specialPullbackMapIso]
    rw [pullback.lift_snd, Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]

lemma clusterSpecialAut_mul (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ τ : inertiaSubgroup p K L) :
    clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (σ * τ) =
      clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 τ ≪≫
        clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ := by
  ext1; apply pullback.hom_ext
  · dsimp only [clusterSpecialAut, specialPullbackMapIso]
    rw [Iso.trans_hom, pullback.lift_fst, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc,
      show (σ * τ).1 = σ.1 * τ.1 from rfl, clusterCoverAut_mul, Iso.trans_hom, Category.assoc]
  · dsimp only [clusterSpecialAut, specialPullbackMapIso]
    simp only [Iso.trans_hom, Category.assoc, pullback.lift_snd, Iso.refl_hom, Category.comp_id]

lemma clusterSpecialAut_over (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) :
    (clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom ≫
        pullback.snd (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
          (closedPointMorph L) =
      pullback.snd (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
        (closedPointMorph L) := by
  dsimp only [clusterSpecialAut, specialPullbackMapIso]; rw [pullback.lift_snd, Iso.refl_hom, Category.comp_id]

lemma clusterSpecialAut_compat (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) :
    (clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom ≫
        pullback.fst (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
          (closedPointMorph L) =
      pullback.fst (clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
        (closedPointMorph L) ≫
        (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ.1).hom := by
  dsimp only [clusterSpecialAut, specialPullbackMapIso]; rw [pullback.lift_fst]

/-! ## Section 2: Component Compatibility `clusterCompIso_ν` -/

omit [IsDiscreteValuationRing (normRingOfIntegers L)] in
lemma inertiaUnitBar_zpow_val (σ : inertiaSubgroup p K L) (z : ℤ) :
    ((inertiaUnitBar ϖ hϖ σ) ^ z).1 =
      resBar L ⟨((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ z, mem_normRingOfIntegers_iff.mpr (by
        have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
        rw [norm_zpow, norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne), one_zpow])⟩ := by
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hσϖ_ne : σ⁻¹.1 (ϖ : L) ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne
  have hnorm1 : ‖(ϖ : L) / σ⁻¹.1 (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  have hnorm2 : ‖σ⁻¹.1 (ϖ : L) / (ϖ : L)‖ = 1 := by
    rw [norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne)]
  have hu1 : (inertiaUnitBar ϖ hϖ σ).1 =
      resBar L ⟨(ϖ : L) / σ⁻¹.1 (ϖ : L), mem_normRingOfIntegers_iff.mpr hnorm1.le⟩ := rfl
  have hu2 : ((inertiaUnitBar ϖ hϖ σ)⁻¹).1 =
      resBar L ⟨σ⁻¹.1 (ϖ : L) / (ϖ : L), mem_normRingOfIntegers_iff.mpr hnorm2.le⟩ := rfl
  induction z using Int.induction_on with
  | zero =>
    simp only [zpow_zero, Units.val_one]
    exact (map_one (resBar L)).symm
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih, hu1, ← map_mul]
    refine congrArg (resBar L) (Subtype.ext ?_)
    change ((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ (n : ℤ) * ((ϖ : L) / σ⁻¹.1 (ϖ : L)) =
      ((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ ((n : ℤ) + 1)
    rw [zpow_add₀ (div_ne_zero hϖ_ne hσϖ_ne), zpow_one]
  | pred n ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, ih, hu2, ← map_mul]
    refine congrArg (resBar L) (Subtype.ext ?_)
    change ((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ (-(n : ℤ)) * (σ⁻¹.1 (ϖ : L) / (ϖ : L)) =
      ((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ (-(n : ℤ) - 1)
    rw [zpow_sub₀ (div_ne_zero hϖ_ne hσϖ_ne), zpow_one,
      show (σ⁻¹.1 (ϖ : L) / (ϖ : L)) = ((ϖ : L) / σ⁻¹.1 (ϖ : L))⁻¹ from (inv_div _ _).symm]
    exact (div_eq_mul_inv _ _).symm

private lemma smUnitPoly_comp_inertia (σ : inertiaSubgroup p K L) (s : ProperCluster L f) :
    (smUnitPoly ϖ hϖ f (properClusterAction σ.1 s)).comp
        (Polynomial.C (inertiaScaleA ϖ hϖ f σ s).1 * Polynomial.X + Polynomial.C (inertiaShiftGamma ϖ hϖ f σ s)) =
      Polynomial.C ((inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ properChildren f s, w.card / 2)) *
        smUnitPoly ϖ hϖ f s := by
  let s' := properClusterAction σ.1 s
  have himg : (properChildren f s).image (fun w => w.image σ.1) = properChildren f s' := by
    ext u; simp only [Finset.mem_image, properChildren, Finset.mem_filter, clusterChildren, Finset.mem_powerset]
    constructor
    · rintro ⟨w, ⟨⟨_, hw⟩, h2⟩, rfl⟩
      have hw' := (isChildCluster_image_galois_iff L f σ.1).mpr hw
      exact ⟨⟨hw'.2.1.1, hw'⟩, by rw [Finset.card_image_of_injective _ σ.1.injective]; exact h2⟩
    · rintro ⟨⟨_, hu⟩, h2⟩
      let w := u.image σ.1.symm
      have hweq : w.image σ.1 = u := by
        ext x; simp only [w, Finset.mem_image]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hx⟩ => by rw [← hx, AlgEquiv.apply_symm_apply]; exact hz,
          fun hx => ⟨σ.1.symm x, ⟨x, hx, rfl⟩, AlgEquiv.apply_symm_apply _ _⟩⟩
      have hw := (isChildCluster_image_galois_iff L f σ.1).mp (hweq.symm ▸ hu)
      exact ⟨w, ⟨⟨hw.2.1.1, hw⟩, by rw [← hweq, Finset.card_image_of_injective _ σ.1.injective] at h2; exact h2⟩, hweq⟩
  dsimp only [smUnitPoly]
  rw [Polynomial.prod_comp, ← himg, Finset.prod_image (fun w₁ _ w₂ _ h => by
    ext x
    have hmem : σ.1 x ∈ w₁.image σ.1 ↔ σ.1 x ∈ w₂.image σ.1 := by rw [h]
    simp only [Finset.mem_image] at hmem
    exact ⟨fun hx => by obtain ⟨y, hy, hyx⟩ := hmem.mp ⟨x, hx, rfl⟩; exact σ.1.injective hyx ▸ hy,
      fun hx => by obtain ⟨y, hy, hyx⟩ := hmem.mpr ⟨x, hx, rfl⟩; exact σ.1.injective hyx ▸ hy⟩)]
  rw [← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hch : IsChildCluster (polyRootSetIn L f) s.1 w := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  rw [Finset.card_image_of_injective _ σ.1.injective, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp, ← childCenterBar_inertia_map ϖ hϖ f σ s hch,
    map_add, map_mul, map_pow, ← mul_pow]
  congr 1; ring

lemma resBar_beta_inertia_ratio (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L) (s : ProperCluster L f) :
    let s' := properClusterAction σ.1 s
    have hnorm : ‖S.β s / σ⁻¹.1 (S.β s')‖ = 1 := by
      have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
      have h2 : ‖(2 : L)‖ = 1 := norm_two_eq_one_of_residue_charP hp
      have hsq := inertiaSign_ratio_sq_lt_one hc heven S σ s
      have hr_norm : ‖(S.β s / σ⁻¹.1 (S.β s')) *
          (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))‖ = 1 := by
        rcases norm_sub_one_or_add_one_of_sq_lt_one h2 hsq with h | h
        · exact norm_eq_one_of_norm_sub_lt_one norm_one h
        · have hneg1 : ∀ x : L, ‖-x - 1‖ = ‖x + 1‖ := fun x => by
            rw [show -x - 1 = -(x + 1) by ring, norm_neg]
          rw [← norm_neg]; exact norm_eq_one_of_norm_sub_lt_one norm_one (by rwa [hneg1])
      have hfac : ‖(σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))‖ = 1 := by
        rw [norm_zpow, norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne), one_zpow]
      rw [norm_mul, hfac, mul_one] at hr_norm
      exact hr_norm
    resBar L ⟨S.β s / σ⁻¹.1 (S.β s'), mem_normRingOfIntegers_iff.mpr hnorm.le⟩ =
      (if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
        ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1 := by
  intro s' hnorm
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hσϖ_ne : σ⁻¹.1 (ϖ : L) ≠ 0 := (map_ne_zero_iff _ σ⁻¹.1.injective).mpr hϖ_ne
  have h2 : ‖(2 : L)‖ = 1 := norm_two_eq_one_of_residue_charP hp
  let rFn : L := (S.β s / σ⁻¹.1 (S.β s')) *
    (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))
  have hr_norm : ‖rFn‖ = 1 := by
    dsimp only [rFn]; rw [norm_mul, hnorm, one_mul, norm_zpow, norm_div, galois_norm_eq,
      div_self (norm_ne_zero_iff.mpr hϖ_ne), one_zpow]
  have hr_res : resBar L ⟨rFn, mem_normRingOfIntegers_iff.mpr hr_norm.le⟩ =
      if inertiaSign S σ s then (-1 : residueAlgCl L) else 1 := by
    by_cases h : ‖rFn - 1‖ < 1
    · have hsign : inertiaSign S σ s = false := decide_eq_false (not_not.mpr h)
      rw [hsign, ite_eq_right Bool.false_ne_true, ← map_one (resBar L), resBar_eq_iff]; exact h
    · have hsign : inertiaSign S σ s = true := decide_eq_true h
      rw [hsign, ite_eq_left rfl]
      have hadd := (norm_sub_one_or_add_one_of_sq_lt_one h2 (inertiaSign_ratio_sq_lt_one hc heven S σ s)).resolve_left h
      rw [← map_one (resBar L), ← map_neg (resBar L), resBar_eq_iff]
      change ‖rFn - (-1 : L)‖ < 1; rw [sub_neg_eq_add]; exact hadd
  rw [inertiaUnitBar_zpow_val, ← hr_res, ← map_mul]
  congr 1; apply Subtype.ext
  change S.β s / σ⁻¹.1 (S.β s') = rFn * ((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))
  dsimp only [rFn]; rw [mul_assoc, ← mul_zpow]
  have h1 : (σ⁻¹.1 (ϖ : L) / (ϖ : L)) * ((ϖ : L) / σ⁻¹.1 (ϖ : L)) = 1 := by field_simp [hϖ_ne, hσϖ_ne]
  rw [h1, one_zpow, mul_one]

/-- Induced function-field ring isomorphism `CompFuncField (σ • v) ≃+* CompFuncField v`. -/
private def clusterCompFuncEquiv (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L) :
    ∀ u : ClusterVertex L f,
      CompFuncField ϖ hϖ f ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ u) ≃+*
        CompFuncField ϖ hϖ f u
  | Sum.inl s0 =>
      let sp : ProperCluster L f := ⟨s0.1, s0.2.1, s0.2.2.1⟩
      hyperFieldAffineEquiv (inertiaScaleA ϖ hϖ f σ sp) (inertiaShiftGamma ϖ hϖ f σ sp)
        (inertiaScaleB ϖ hϖ f S σ sp) (compPoly_comp_inertia ϖ hϖ f S heven_d σ sp)
  | Sum.inr (s0, _) =>
      let sp : ProperCluster L f := ⟨s0.1, s0.2.1, s0.2.2.1⟩
      ratAffineEquiv (residueAlgCl L) (inertiaScaleA ϖ hϖ f σ sp) (inertiaShiftGamma ϖ hϖ f σ sp)

private lemma clusterCompIso_generic_compat (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) (v : ClusterVertex L f) :
    let v' := (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v
    let Φ := clusterCompFuncEquiv ϖ hϖ c f hp hc heven heven_d S σ v
    (Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 v none) ≫
        (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ v).hom =
      Spec.map (CommRingCat.ofHom Φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v' none).toRingHom) ≫
        compChartOpen ϖ hϖ f hp hR2 v' none := by
  intro v' Φ
  let s := vertexCluster f v
  let a := inertiaScaleA ϖ hϖ f σ s
  let γ := inertiaShiftGamma ϖ hϖ f σ s
  let b := inertiaScaleB ϖ hϖ f S σ s
  cases v with
  | inl s0 =>
    let sp : ProperCluster L f := ⟨s0.1, s0.2.1, s0.2.2.1⟩
    let s0' : NonUberEvenCluster L f := ⟨s0.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s0.2.1,
      by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s0.2.2.1,
      fun h => s0.2.2.2 ((isUberEven_image_galois_iff L f σ.1).mp h)⟩
    let g := compPoly ϖ hϖ f sp
    let g' := compPoly ϖ hϖ f (properClusterAction σ.1 sp)
    let _ : Field (HyperCurveField g) :=
      quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp)
        (compPoly_natDegree_pos ϖ hϖ f s0)
    let _ : Field (HyperCurveField g') :=
      quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f (properClusterAction σ.1 sp))
        (compPoly_separable ϖ hϖ f (properClusterAction σ.1 sp)) (compPoly_natDegree_pos ϖ hϖ f s0')
    let DC := smoothHyperellipticGlueData g (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp)
      (compPoly_natDegree_pos ϖ hϖ f s0)
    let DC' := smoothHyperellipticGlueData g' (compPoly_monic ϖ hϖ f (properClusterAction σ.1 sp))
      (compPoly_separable ϖ hϖ f (properClusterAction σ.1 sp)) (compPoly_natDegree_pos ϖ hϖ f s0')
    have hgen_eq : ∀ (w : NonUberEvenCluster L f),
        let gw := compPoly ϖ hϖ f ⟨w.1, w.2.1, w.2.2.1⟩
        let _ : Field (HyperCurveField gw) :=
          quadExtRatFuncField one_ne_zero (compPoly_monic ϖ hϖ f _) (compPoly_separable ϖ hϖ f _) (compPoly_natDegree_pos ϖ hϖ f w)
        let DCw := smoothHyperellipticGlueData gw (compPoly_monic ϖ hϖ f _) (compPoly_separable ϖ hϖ f _) (compPoly_natDegree_pos ϖ hϖ f w)
        Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 (Sum.inl w) none).toRingHom) ≫
          compChartOpen ϖ hϖ f hp hR2 (Sum.inl w) none =
        Spec.map (CommRingCat.ofHom (Subalgebra.val (DCw.A ⟨false⟩)).toRingHom) ≫ DCw.ι ⟨false⟩ := fun w => by
      intro gw _ DCw
      dsimp only [compChartOpen]
      exact spec_map_comp_eq_of_apply (DCw.ι ⟨false⟩) _ _ _ fun z =>
        quadExtA1_loc_lift_hyperA1 gw (compChartDenom ϖ hϖ f hR2 (Sum.inl w) none)
          (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inl w) none) z
    refine (congrArg (· ≫ (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (Sum.inl s0)).hom) (hgen_eq s0)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Spec.map (CommRingCat.ofHom (Subalgebra.val (DC.A ⟨false⟩)).toRingHom) ≫ ·)
      (ι_false_smoothHyperellipticGlueHomOfAffine
        (compPoly_monic ϖ hϖ f (properClusterAction σ.1 sp))
        (compPoly_separable ϖ hϖ f (properClusterAction σ.1 sp))
        (compPoly_natDegree_pos ϖ hϖ f s0')
        (compPoly_monic ϖ hϖ f sp) (compPoly_separable ϖ hϖ f sp) (compPoly_natDegree_pos ϖ hϖ f s0)
        a γ b (compPoly_comp_inertia ϖ hϖ f S heven_d σ sp))).trans ?_
    refine (spec_map_comp_eq_of_apply (DC'.ι ⟨false⟩) _ _
      (Φ.toRingHom.comp (Subalgebra.val (DC'.A ⟨false⟩)).toRingHom) fun _ => rfl).trans ?_
    refine (spec_map_comp_eq_of_apply (DC'.ι ⟨false⟩) (Subalgebra.val (DC'.A ⟨false⟩)).toRingHom Φ.toRingHom
      (Φ.toRingHom.comp (Subalgebra.val (DC'.A ⟨false⟩)).toRingHom) fun _ => rfl).symm.trans ?_
    exact congrArg (Spec.map (CommRingCat.ofHom Φ.toRingHom) ≫ ·) (hgen_eq s0').symm
  | inr sb =>
    rcases sb with ⟨s0, b0⟩
    let P1 := p1GlueData (residueAlgCl L)
    let mA1 : (residueAlgCl L)[X] →+* RatFunc (residueAlgCl L) :=
      (Subalgebra.val (p1A1Ring (residueAlgCl L))).toRingHom.comp (polyEquivP1A1Ring (residueAlgCl L)).toRingHom
    have hgen_eq : ∀ (w : UberEvenCluster L f) (bw : Bool),
        Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 (Sum.inr (w, bw)) none).toRingHom) ≫
          compChartOpen ϖ hϖ f hp hR2 (Sum.inr (w, bw)) none =
        Spec.map (CommRingCat.ofHom (Subalgebra.val (P1.A ⟨false⟩)).toRingHom) ≫
          P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine (residueAlgCl L)).hom := fun w bw => by
      let d := compChartDenom ϖ hϖ f hR2 (Sum.inr (w, bw)) none
      have hmu : IsUnit (mA1 d) :=
        isUnit_polyEquivP1A1Ring_val (residueAlgCl L) d (compChartDenom_ne_zero ϖ hϖ f hR2 (Sum.inr (w, bw)) none)
      dsimp only [compChartOpen]
      exact spec_map_comp_eq_of_apply (P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine (residueAlgCl L)).hom) _ _ _ fun z =>
        (IsLocalization.Away.lift_eq (S := Localization.Away d) d (g := mA1) hmu
          ((polyEquivP1A1Ring (residueAlgCl L)).symm z)).trans
          (congrArg Subtype.val ((polyEquivP1A1Ring (residueAlgCl L)).apply_symm_apply z))
    let s0' : UberEvenCluster L f := ⟨s0.1.image σ.1, (isCluster_image_galois_iff L f σ.1).mpr s0.2.1,
      by rw [Finset.card_image_of_injective _ σ.1.injective]; exact s0.2.2.1,
      (isUberEven_image_galois_iff L f σ.1).mpr s0.2.2.2⟩
    let b0' : Bool := xor (inertiaSign S σ ⟨s0.1, s0.2.1, s0.2.2.1⟩) b0
    refine (congrArg (· ≫ (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ (Sum.inr (s0, b0))).hom) (hgen_eq s0 b0)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Spec.map (CommRingCat.ofHom (Subalgebra.val (P1.A ⟨false⟩)).toRingHom) ≫ ·)
      (p1Glue_ι_false_p1AffineIso a γ)).trans ?_
    refine (spec_map_comp_eq_of_apply (P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine (residueAlgCl L)).hom) _ _
      (Φ.toRingHom.comp (Subalgebra.val (P1.A ⟨false⟩)).toRingHom) fun _ => rfl).trans ?_
    refine (spec_map_comp_eq_of_apply (P1.ι ⟨false⟩ ≫ (p1GlueIsoProjectiveLine (residueAlgCl L)).hom)
      (Subalgebra.val (P1.A ⟨false⟩)).toRingHom Φ.toRingHom
      (Φ.toRingHom.comp (Subalgebra.val (P1.A ⟨false⟩)).toRingHom) fun _ => rfl).symm.trans ?_
    exact congrArg (Spec.map (CommRingCat.ofHom Φ.toRingHom) ≫ ·) (hgen_eq s0' b0').symm

private lemma compChartOpen_clusterNormComp_fst (hp : 2 < p) (hc : c ≠ 0) (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (u : ClusterVertex L f) :
    let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
    let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let i := compChartToChartIdx f hR2 u none
    let _ : Algebra (residueAlgCl L)
        (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
          ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    (compChartOpen ϖ hϖ f hp hR2 u none ≫
        clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u) ≫
      pullback.fst DH.str (closedPointMorph L) =
    Spec.map (CommRingCat.ofHom
      ((compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u none).toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom (R := normRingOfIntegers L) (A := DH.A i) (B := residueAlgCl L)))) ≫
      DH.ι i := by
  intro _ DH i _
  have h1 := congrArg (· ≫ pullback.fst DH.str (closedPointMorph L))
    (compChartOpen_clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u none)
  have h2 := specChartX₀_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
  dsimp only [compChartToX₀] at h1
  refine h1.trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (Spec.map (CommRingCat.ofHom
    (R := DH.A i ⊗[normRingOfIntegers L] residueAlgCl L) (S := compChartRing ϖ hϖ f hR2 u none)
    (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u none).toRingHom) ≫ ·) h2).trans ?_
  exact spec_map_comp_eq_of_apply (DH.ι i) _ _ _ fun _ => rfl

private def compChartPsi (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (u : ClusterVertex L f) :
    coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f u) →+*
      CompFuncField ϖ hϖ f u :=
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 u none) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  (compChartToFuncField ϖ hϖ f hR2 u none).toRingHom.comp
    ((compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u none).toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom (R := normRingOfIntegers L)
        (A := coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f u))
        (B := residueAlgCl L)))

private lemma compChartPsi_O (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (u : ClusterVertex L f) (r0 : normRingOfIntegers L) :
    compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u
        (algebraMap (normRingOfIntegers L) _ r0) =
      algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f u) (resBar L r0) := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let _ : Algebra (residueAlgCl L)
      (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
        (compChartToChartIdx f hR2 u none) ⊗[normRingOfIntegers L] residueAlgCl L) :=
    Algebra.TensorProduct.rightAlgebra
  exact algHom_tensor_algebraMap_tmul_one
    ((compChartToFuncField ϖ hϖ f hR2 u none).comp
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u none)) r0

private lemma compChartPsi_x (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (u : ClusterVertex L f)
    (hx : (⟨xCoord ϖ hϖ f (vertexCluster f u), 0⟩ : CoverAmbientField L c f) ∈
      coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f u)) :
    compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u
        ⟨⟨xCoord ϖ hϖ f (vertexCluster f u), 0⟩, hx⟩ =
      algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f u) (ratX (residueAlgCl L)) :=
  compChartToFuncField_sm_x (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u

private def compChartYVal (u : ClusterVertex L f) : CompFuncField ϖ hϖ f u :=
  match u with
  | Sum.inl _ => ⟨0, Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f u))⟩
  | Sum.inr (_, b) =>
      if b then -Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f u))
      else Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (vertexCluster f u))

private lemma compChartPsi_y (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (u : ClusterVertex L f)
    (hy : (⟨0, (ratC (S.β (vertexCluster f u)))⁻¹⟩ : CoverAmbientField L c f) ∈
      coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f u)) :
    compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u
        ⟨⟨0, (ratC (S.β (vertexCluster f u)))⁻¹⟩, hy⟩ =
      compChartYVal ϖ hϖ f u :=
  compChartToFuncField_sm_y (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 u

private lemma vertexCluster_inertiaSmul (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (σ : inertiaSubgroup p K L) (v : ClusterVertex L f) :
    vertexCluster f ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v) =
      properClusterAction σ.1 (vertexCluster f v) := by
  cases v <;> rfl

private lemma clusterCompFuncEquiv_algebraMap_k (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (σ : inertiaSubgroup p K L) (v : ClusterVertex L f) (x : residueAlgCl L) :
    clusterCompFuncEquiv ϖ hϖ c f hp hc heven heven_d S σ v
        (algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f
          ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)) x) =
      algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v) x := by
  cases v with
  | inl s0 =>
    apply QuadExt.ext
    · exact ratAffineEquiv_ratC (inertiaScaleA ϖ hϖ f σ (vertexCluster f (Sum.inl s0)))
        (inertiaShiftGamma ϖ hϖ f σ (vertexCluster f (Sum.inl s0))) x
    · change ratC (inertiaScaleB ϖ hϖ f S σ (vertexCluster f (Sum.inl s0))).1 *
          ratAffineEquiv (residueAlgCl L) _ _ 0 = 0
      rw [map_zero, mul_zero]
  | inr sb =>
    exact ratAffineEquiv_ratC (inertiaScaleA ϖ hϖ f σ (vertexCluster f (Sum.inr sb)))
      (inertiaShiftGamma ϖ hϖ f σ (vertexCluster f (Sum.inr sb))) x

private lemma clusterCompFuncEquiv_ratX (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (σ : inertiaSubgroup p K L) (v : ClusterVertex L f) :
    clusterCompFuncEquiv ϖ hϖ c f hp hc heven heven_d S σ v
        (algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f
          ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)) (ratX (residueAlgCl L))) =
      algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v) (inertiaScaleA ϖ hϖ f σ (vertexCluster f v)).1 *
        algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) (ratX (residueAlgCl L)) +
      algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v) (inertiaShiftGamma ϖ hϖ f σ (vertexCluster f v)) := by
  cases v with
  | inl s0 =>
    apply QuadExt.ext
    · change ratAffineEquiv (residueAlgCl L) _ _ (ratX (residueAlgCl L)) =
        ratC _ * ratX (residueAlgCl L) + _ * 0 * 0 + ratC _
      rw [mul_zero, add_zero]; exact ratAffineEquiv_ratX _ _
    · change ratC _ * ratAffineEquiv (residueAlgCl L) _ _ 0 =
        ratC _ * 0 + 0 * ratX (residueAlgCl L) + 0
      rw [map_zero, mul_zero, mul_zero, zero_mul, add_zero, add_zero]
  | inr sb => exact ratAffineEquiv_ratX _ _

private lemma smUnitPoly_inertia_rat (σ : inertiaSubgroup p K L) (s : ProperCluster L f) :
    let a := inertiaScaleA ϖ hϖ f σ s
    let γ := inertiaShiftGamma ϖ hϖ f σ s
    ratAffineEquiv (residueAlgCl L) a γ
        (Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (properClusterAction σ.1 s))) =
      ratC (a.1 ^ (∑ w ∈ properChildren f s, w.card / 2)) *
        Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f s) := by
  intro a γ
  have haev_alg : ∀ q : (residueAlgCl L)[X],
      Polynomial.aeval (ratX (residueAlgCl L)) q = algebraMap (residueAlgCl L)[X] (RatFunc (residueAlgCl L)) q :=
    fun q => (polyEquivP1A1Ring_coe_eq_aeval q).symm.trans (polyEquivP1A1Ring_coe_eq q)
  rw [haev_alg, ratAffineEquiv_algebraMap]
  have hcomp : polyAffineEquiv a γ (smUnitPoly ϖ hϖ f (properClusterAction σ.1 s)) =
      (smUnitPoly ϖ hϖ f (properClusterAction σ.1 s)).comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C γ) := by
    change Polynomial.aeval _ _ = _; rw [Polynomial.aeval_def]; rfl
  rw [hcomp, smUnitPoly_comp_inertia ϖ hϖ f σ s, map_mul, RatFunc.algebraMap_C, haev_alg]

private lemma inertiaUnitBar_pow_match (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    (σ : inertiaSubgroup p K L) (s : ProperCluster L f) :
    ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * ((compPoly ϖ hϖ f s).natDegree : ℤ))).1 *
        ((inertiaScaleA ϖ hϖ f σ s).1 ^ (∑ w ∈ properChildren f s, w.card / 2)) =
      ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1 := by
  have hcard_eq : (s.1.card : ℤ) = ((compPoly ϖ hϖ f s).natDegree : ℤ) + 2 * (∑ w ∈ properChildren f s, w.card / 2 : ℕ) := by
    have h1 := halfDegCeil_compPoly_add_sum_half_card ϖ hϖ f s
    have hmod := compPoly_natDegree_mod_two ϖ hϖ f s
    dsimp only [halfDegCeil] at h1; omega
  obtain ⟨m_d, hm_d⟩ := heven_d s
  have hd2 : clusterDepth ϖ hϖ f s = 2 * m_d := by omega
  have hd_div : clusterDepth ϖ hϖ f s / 2 = m_d := by omega
  dsimp only [inertiaScaleA]
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (Units.ne_zero _)]
  congr 1; rw [hcard_eq, hd_div, hd2]; ring

private lemma ringHom_xor_neg_mul {R S : Type*} [Ring R] [Ring S] (φ : S →+* S) (ψ : R →+* S)
    (u w : Bool) (x y : S) (c0 : R) (hxy : φ x = ψ c0 * y) :
    φ (if xor u w then -x else x) = ψ ((if u then (-1 : R) else 1) * c0) * (if w then -y else y) := by
  cases u <;> cases w <;> simp [map_neg, hxy]

private lemma clusterCompFuncEquiv_smUnitPoly (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f) (σ : inertiaSubgroup p K L) (v : ClusterVertex L f) :
    clusterCompFuncEquiv ϖ hϖ c f hp hc heven heven_d S σ v
        (compChartYVal ϖ hϖ f ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)) =
      algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v)
        ((if inertiaSign S σ (vertexCluster f v) then (-1 : residueAlgCl L) else 1) *
          ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f (vertexCluster f v) / 2) *
            ((vertexCluster f v).1.card : ℤ))).1) *
        compChartYVal ϖ hϖ f v := by
  let s := vertexCluster f v
  let a := inertiaScaleA ϖ hϖ f σ s
  let γ := inertiaShiftGamma ϖ hϖ f σ s
  let b := inertiaScaleB ϖ hϖ f S σ s
  have hsm_rat := smUnitPoly_inertia_rat ϖ hϖ f σ s
  have hpow_match := inertiaUnitBar_pow_match ϖ hϖ f heven_d σ s
  cases v with
  | inl s0 =>
    apply QuadExt.ext
    · change ratAffineEquiv (residueAlgCl L) a γ 0 = ratC _ * 0 + _ * 0 * _
      rw [map_zero, mul_zero, mul_zero, zero_mul, add_zero]
    · change ratC b.1 * ratAffineEquiv (residueAlgCl L) a γ
          (Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (properClusterAction σ.1 s))) =
        ratC _ * Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f s) + 0 * 0
      rw [mul_zero, add_zero, hsm_rat, ← mul_assoc, ← map_mul]; congr 2
      dsimp only [b, inertiaScaleB]; rw [Units.val_mul, mul_assoc, hpow_match]
      cases inertiaSign S σ s <;> simp only [↓reduceIte, Bool.false_eq_true, Units.val_neg, Units.val_one] <;> rfl
  | inr sb =>
    rcases sb with ⟨s0, b0⟩
    have hdeg0 : (compPoly ϖ hϖ f s).natDegree = 0 := by
      dsimp only [s, vertexCluster]
      rw [compPoly_eq_one_of_isUberEven ϖ hϖ f s0, Polynomial.natDegree_one]
    rw [hdeg0, Nat.cast_zero, mul_zero, zpow_zero, Units.val_one, one_mul] at hpow_match
    have hrhs_c : ((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
        ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1) =
        (if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
          (a.1 ^ (∑ w ∈ properChildren f s, w.card / 2)) :=
      congrArg ((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) * ·) hpow_match.symm
    change ratAffineEquiv (residueAlgCl L) a γ (if xor (inertiaSign S σ s) b0 then
        -Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (properClusterAction σ.1 s))
        else Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f (properClusterAction σ.1 s))) =
      ratC ((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
        ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1) *
        (if b0 then -Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f s)
        else Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f s))
    exact (ringHom_xor_neg_mul (ratAffineEquiv (residueAlgCl L) a γ).toRingHom ratC _ _ _ _ _ hsm_rat).trans
      (congrArg (fun z => ratC z * (if b0 then
        -Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f s)
        else Polynomial.aeval (ratX (residueAlgCl L)) (smUnitPoly ϖ hϖ f s))) hrhs_c.symm)

omit [FiniteDimensional K L] [IsDiscreteValuationRing (normRingOfIntegers L)] in
private lemma algebraMap_int_coverAmbient (r0 : normRingOfIntegers L) :
    algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) r0 = ⟨ratC (r0 : L), 0⟩ := by
  rw [IsScalarTower.algebraMap_apply (normRingOfIntegers L) (RatFunc L) (CoverAmbientField L c f)]
  refine QuadExt.ext ?_ rfl
  rw [quadExt_algebraMap_fst, IsScalarTower.algebraMap_apply (normRingOfIntegers L) L[X] (RatFunc L)]
  exact RatFunc.algebraMap_C (r0 : L)

private lemma clusterCompIso_ringHom_y (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) (v : ClusterVertex L f)
    (φ_gal : coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits
        (vertexCluster f ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)) →+*
      coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v))
    (hφ_val : ∀ x, (φ_gal x).1 = galQuadExt c f σ⁻¹.1 x.1) :
    let v' := (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v
    let s_v' := vertexCluster f v'
    let Φ := clusterCompFuncEquiv ϖ hϖ c f hp hc heven heven_d S σ v
    let hy_mem : (⟨0, (ratC (S.β s_v'))⁻¹⟩ : CoverAmbientField L c f) ∈
        coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s_v' :=
      ⟨zero_mem _, by rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne s_v')))]; exact one_mem _⟩
    Φ (compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v'
        ⟨⟨0, (ratC (S.β s_v'))⁻¹⟩, hy_mem⟩) =
      compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
        (φ_gal ⟨⟨0, (ratC (S.β s_v'))⁻¹⟩, hy_mem⟩) := by
  intro v' s_v' Φ hy_mem
  let s := vertexCluster f v
  let s' := properClusterAction σ.1 s
  have hs_v' : s_v' = s' := vertexCluster_inertiaSmul ϖ hϖ c f hp hc heven S σ v
  have hβ_norm : ‖S.β s / σ⁻¹.1 (S.β s')‖ = 1 := by
    have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    have h2 : ‖(2 : L)‖ = 1 := norm_two_eq_one_of_residue_charP hp
    have hsq := inertiaSign_ratio_sq_lt_one hc heven S σ s
    have hr_norm : ‖(S.β s / σ⁻¹.1 (S.β s')) *
        (σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))‖ = 1 := by
      rcases norm_sub_one_or_add_one_of_sq_lt_one h2 hsq with h | h
      · exact norm_eq_one_of_norm_sub_lt_one norm_one h
      · have hneg1 : ∀ x : L, ‖-x - 1‖ = ‖x + 1‖ := fun x => by
          rw [show -x - 1 = -(x + 1) by ring, norm_neg]
        rw [← norm_neg]; exact norm_eq_one_of_norm_sub_lt_one norm_one (by rwa [hneg1])
    have hfac : ‖(σ⁻¹.1 (ϖ : L) / (ϖ : L)) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))‖ = 1 := by
      rw [norm_zpow, norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne), one_zpow]
    rw [norm_mul, hfac, mul_one] at hr_norm
    exact hr_norm
  let rB : normRingOfIntegers L := ⟨S.β s / σ⁻¹.1 (S.β s'), mem_normRingOfIntegers_iff.mpr hβ_norm.le⟩
  have hgal_y : φ_gal ⟨⟨0, (ratC (S.β s_v'))⁻¹⟩, hy_mem⟩ =
      algebraMap (normRingOfIntegers L) _ rB *
        ⟨⟨0, (ratC (S.β s))⁻¹⟩, ⟨zero_mem _, by
          rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne s)))]; exact one_mem _⟩⟩ := by
    apply Subtype.ext
    rw [hφ_val]
    change galQuadExt c f σ⁻¹.1 ⟨0, (ratC (S.β s_v'))⁻¹⟩ =
      algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) rB * ⟨0, (ratC (S.β s))⁻¹⟩
    rw [hs_v', algebraMap_int_coverAmbient c f rB]
    apply QuadExt.ext
    · simp only [galQuadExt_fst, quadExt_mul_fst, map_zero, mul_zero, zero_mul, add_zero]
    · simp only [galQuadExt_snd, quadExt_mul_snd, zero_mul, add_zero]
      change galRatFunc σ⁻¹.1 (ratC (S.β s'))⁻¹ = ratC (S.β s / σ⁻¹.1 (S.β s')) * (ratC (S.β s))⁻¹
      have h1 : ratC (S.β s) ≠ 0 := (map_ne_zero _).mpr (S.β_ne s)
      rw [map_inv₀, galRatFunc_ratC, map_div₀, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ h1, one_mul]
  have h1 := compChartPsi_y (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v' hy_mem
  have h2 := compChartPsi_y (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
    ⟨zero_mem _, by rw [div_self (inv_ne_zero ((map_ne_zero _).mpr (S.β_ne s)))]; exact one_mem _⟩
  have h3 := compChartPsi_O (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v rB
  have h4 := resBar_beta_inertia_ratio ϖ hϖ c f hp hc heven S σ s
  have hR : compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
      (φ_gal ⟨⟨0, (ratC (S.β s_v'))⁻¹⟩, hy_mem⟩) =
      algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v)
        ((if inertiaSign S σ s then (-1 : residueAlgCl L) else 1) *
          ((inertiaUnitBar ϖ hϖ σ) ^ ((clusterDepth ϖ hϖ f s / 2) * (s.1.card : ℤ))).1) *
      compChartYVal ϖ hϖ f v := by
    rw [hgal_y, RingHom.map_mul, h3, h2]
    exact congrArg (fun z => algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v) z * compChartYVal ϖ hϖ f v) h4
  exact (congrArg Φ h1).trans
    ((clusterCompFuncEquiv_smUnitPoly ϖ hϖ c f hp hc heven heven_d S σ v).trans hR.symm)

private lemma clusterCompIso_ringHom_x (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) (v : ClusterVertex L f)
    (φ_gal : coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits
        (vertexCluster f ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)) →+*
      coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v))
    (hφ_val : ∀ x, (φ_gal x).1 = galQuadExt c f σ⁻¹.1 x.1) :
    let v' := (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v
    let s_v' := vertexCluster f v'
    let Φ := clusterCompFuncEquiv ϖ hϖ c f hp hc heven heven_d S σ v
    let hx_mem : (⟨xCoord ϖ hϖ f s_v', 0⟩ : CoverAmbientField L c f) ∈
        coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s_v' :=
      ⟨Algebra.subset_adjoin (Set.mem_insert _ _), by change (0 : RatFunc L) / _ ∈ _; rw [zero_div]; exact zero_mem _⟩
    Φ (compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v'
        ⟨⟨xCoord ϖ hϖ f s_v', 0⟩, hx_mem⟩) =
      compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
        (φ_gal ⟨⟨xCoord ϖ hϖ f s_v', 0⟩, hx_mem⟩) := by
  intro v' s_v' Φ hx_mem
  let s := vertexCluster f v
  let s' := properClusterAction σ.1 s
  have hs_v' : s_v' = s' := vertexCluster_inertiaSmul ϖ hϖ c f hp hc heven S σ v
  let hx_v : (⟨xCoord ϖ hϖ f s, 0⟩ : CoverAmbientField L c f) ∈
      coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits s :=
    ⟨Algebra.subset_adjoin (Set.mem_insert _ _), by change (0 : RatFunc L) / _ ∈ _; rw [zero_div]; exact zero_mem _⟩
  have hϖ_ne : (ϖ : L) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hmem : σ⁻¹.1 (finsetCenter s'.1) ∈ s.1 := by
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (finsetCenter_mem s'.2.1.2.1)
    have hinv : σ⁻¹.1 (σ.1 r) = r := σ.1.symm_apply_apply r
    dsimp only [s', properClusterAction]
    rw [← heq, hinv]; exact hr
  let rA : normRingOfIntegers L := ⟨((ϖ : L) / σ⁻¹.1 (ϖ : L)) ^ clusterDepth ϖ hϖ f s,
    mem_normRingOfIntegers_iff.mpr (by rw [norm_zpow, norm_div, galois_norm_eq, div_self (norm_ne_zero_iff.mpr hϖ_ne), one_zpow])⟩
  let rG : normRingOfIntegers L := ⟨(finsetCenter s.1 - σ⁻¹.1 (finsetCenter s'.1)) / σ⁻¹.1 (ϖ : L) ^ clusterDepth ϖ hϖ f s,
    mem_normRingOfIntegers_iff.mpr (by
      rw [norm_div, norm_zpow, galois_norm_eq, norm_varpi_zpow_clusterDepth ϖ hϖ f s]
      exact (div_le_one (clusterDiam_pos f s)).mpr (norm_sub_le_clusterDiam f s (finsetCenter_mem s.2.1.2.1) hmem))⟩
  have hgal_x : φ_gal ⟨⟨xCoord ϖ hϖ f s_v', 0⟩, hx_mem⟩ =
      algebraMap (normRingOfIntegers L) _ rA * ⟨⟨xCoord ϖ hϖ f s, 0⟩, hx_v⟩ +
      algebraMap (normRingOfIntegers L) _ rG := by
    apply Subtype.ext; rw [hφ_val]
    change galQuadExt c f σ⁻¹.1 ⟨xCoord ϖ hϖ f s_v', 0⟩ =
      algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) rA * ⟨xCoord ϖ hϖ f s, 0⟩ +
      algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) rG
    rw [hs_v', algebraMap_int_coverAmbient c f rA, algebraMap_int_coverAmbient c f rG]
    apply QuadExt.ext
    · simp only [galQuadExt_fst, quadExt_add_fst, quadExt_mul_fst, mul_zero, add_zero]
      dsimp only [xCoord, rA, rG, s']
      simp only [map_div₀, map_sub, map_zpow₀, galRatFunc_ratX, galRatFunc_ratC,
        clusterDepth_galois ϖ hϖ f σ.1 s, div_zpow]
      have h1 : (ratC (ϖ : L)) ^ clusterDepth ϖ hϖ f s ≠ 0 :=
        zpow_ne_zero _ ((map_ne_zero _).mpr hϖ_ne)
      rw [div_mul_div_comm, mul_comm ((ratC (σ⁻¹.1 (ϖ : L))) ^ _), mul_div_mul_left _ _ h1, ← add_div]
      exact congrArg (· / (ratC (σ⁻¹.1 (ϖ : L))) ^ clusterDepth ϖ hϖ f s) (sub_add_sub_cancel _ _ _).symm
    · simp only [galQuadExt_snd, quadExt_add_snd, quadExt_mul_snd, map_zero, mul_zero, zero_mul, add_zero]
  have h1 := compChartPsi_x (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v' hx_mem
  have h2 := compChartPsi_x (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v hx_v
  have h3 := compChartPsi_O (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v rA
  have h4 := compChartPsi_O (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v rG
  have hrA_eq : resBar L rA = (inertiaScaleA ϖ hϖ f σ s).1 :=
    (inertiaUnitBar_zpow_val ϖ hϖ σ (clusterDepth ϖ hϖ f s)).symm
  have hrG_eq : resBar L rG = inertiaShiftGamma ϖ hϖ f σ s := rfl
  have hR : compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
      (φ_gal ⟨⟨xCoord ϖ hϖ f s_v', 0⟩, hx_mem⟩) =
      algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v) (inertiaScaleA ϖ hϖ f σ s).1 *
        algebraMap (RatFunc (residueAlgCl L)) (CompFuncField ϖ hϖ f v) (ratX (residueAlgCl L)) +
      algebraMap (residueAlgCl L) (CompFuncField ϖ hϖ f v) (inertiaShiftGamma ϖ hϖ f σ s) := by
    rw [hgal_x, RingHom.map_add, RingHom.map_mul, h3, h4, hrA_eq, hrG_eq, h2]
  exact (congrArg Φ h1).trans
    ((clusterCompFuncEquiv_ratX ϖ hϖ c f hp hc heven heven_d S σ v).trans hR.symm)

private lemma clusterCompIso_ringHom_eq (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) (v : ClusterVertex L f)
    (φ_gal : coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits
        (vertexCluster f ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v)) →+*
      coverRingSm (p := p) ϖ hϖ c f S hf_mon hf_sep hf_splits (vertexCluster f v))
    (hφ_val : ∀ x, (φ_gal x).1 = galQuadExt c f σ⁻¹.1 x.1) :
    let v' := (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v
    (clusterCompFuncEquiv ϖ hϖ c f hp hc heven heven_d S σ v).toRingHom.comp
        (compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v') =
      (compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v).comp φ_gal := by
  intro v'
  let s_v' := vertexCluster f v'
  let Φ := clusterCompFuncEquiv ϖ hϖ c f hp hc heven heven_d S σ v
  refine coverRingSm_hom_ext ϖ hϖ c f S hf_mon hf_sep hf_splits s_v' ?_ ?_ ?_
  · intro r
    have hgal_r : φ_gal (algebraMap (normRingOfIntegers L) _ r) =
        algebraMap (normRingOfIntegers L) _ (galRingEquiv σ⁻¹.1 r) := by
      apply Subtype.ext; rw [hφ_val]
      change galQuadExt c f σ⁻¹.1 (algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) r) =
        algebraMap (normRingOfIntegers L) (CoverAmbientField L c f) (galRingEquiv σ⁻¹.1 r)
      rw [IsScalarTower.algebraMap_apply (normRingOfIntegers L) (RatFunc L) (CoverAmbientField L c f),
        IsScalarTower.algebraMap_apply (normRingOfIntegers L) (RatFunc L) (CoverAmbientField L c f),
        galQuadExt_algebraMap_ratFunc, galRatFunc_algebraMap_int]
    have hR := compChartPsi_O (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
      (galRingEquiv σ⁻¹.1 r)
    rw [resBar_galRingEquiv_inertia σ⁻¹ r] at hR
    have hL := compChartPsi_O (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v' r
    exact (congrArg Φ hL).trans
      ((clusterCompFuncEquiv_algebraMap_k ϖ hϖ c f hp hc heven heven_d S σ v (resBar L r)).trans
        (hR.symm.trans (congrArg
          (compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v) hgal_r.symm)))
  · exact clusterCompIso_ringHom_x (p := p) ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2 σ v
      φ_gal hφ_val
  · exact clusterCompIso_ringHom_y (p := p) ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2 σ v
      φ_gal hφ_val

/-- Exact equivariance `(clusterCompIso σ v).hom ≫ ν_{σ•v} = ν_v ≫ (clusterSpecialAut σ).hom`. -/
lemma clusterCompIso_ν (hp : 2 < p) (hc : c ≠ 0)
    (heven : ∀ r₁ ∈ polyRootSetIn L f, ∀ r₂ ∈ polyRootSetIn L f, r₁ ≠ r₂ →
      ∃ (u : (normRingOfIntegers L)ˣ) (n : ℤ), r₁ - r₂ = (u.1 : L) * (ϖ : L) ^ (2 * n))
    (heven_d : ∀ u : ProperCluster L f, Even (clusterDepth ϖ hϖ f u))
    [CharP (IsLocalRing.ResidueField (normRingOfIntegers L)) p]
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : inertiaSubgroup p K L) (v : ClusterVertex L f) :
    (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ v).hom ≫
        clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
          ((clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v) =
      clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v ≫
        (clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom := by
  let _ : Algebra (normRingOfIntegers L) (residueAlgCl L) := instAlgebraNormRingResidueAlgCl L
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  let v' := (clusterInertiaActionV ϖ hϖ f hp hc heven S).smul σ v
  let s := vertexCluster f v
  let s' := properClusterAction σ.1 s
  have hv'_cl : vertexCluster f v' = s' := by rcases v with s0 | ⟨s0, b0⟩ <;> rfl
  have _ : IsProper DH.str := (clusterCover_properties (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).2.1
  have _ : IsSeparated (pullback.snd DH.str (closedPointMorph L)) := inferInstance
  have _ : IsIntegral (clusterCompCurve ϖ hϖ f hp v).toScheme := smoothCurve_isIntegral _
  let ι_v := Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
    compChartOpen ϖ hϖ f hp hR2 v none
  have _ : IsDominant ι_v := compChartToFuncField_open_dominant ϖ hϖ f hp hR2 v
  refine ext_of_isDominant_of_isSeparated (pullback.snd DH.str (closedPointMorph L))
    (by rw [Category.assoc, clusterNormComp_over, clusterCompIso_over, Category.assoc, clusterSpecialAut_over, clusterNormComp_over])
    ι_v ?_
  let Φ : CompFuncField ϖ hϖ f v' ≃+* CompFuncField ϖ hϖ f v := clusterCompFuncEquiv ϖ hϖ c f hp hc heven heven_d S σ v
  have hι_comp := clusterCompIso_generic_compat ϖ hϖ c f hp hc heven heven_d S hR2 σ v
  apply pullback.hom_ext
  · let s_v' := vertexCluster f v'
    have hs_v' : s_v' = s' := hv'_cl
    let i₀ : ChartIdx L f := compChartToChartIdx f hR2 v none
    let i₀' : ChartIdx L f := compChartToChartIdx f hR2 v' none
    have hi₀'_eq : chartIdxEquiv f σ.1 i₀ = i₀' :=
      congrArg (fun u => (Sum.inr (Sum.inl u) : ChartIdx L f)) hs_v'.symm
    let _ : Algebra (residueAlgCl L) (coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i₀ ⊗[normRingOfIntegers L] residueAlgCl L) := Algebra.TensorProduct.rightAlgebra
    let f₂ : (DH.A i₀ ⊗[normRingOfIntegers L] residueAlgCl L) →+* compChartRing ϖ hϖ f hR2 v none :=
      (compChartRingHom (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v none).toRingHom
    let ψ_v : DH.A i₀ →+* CompFuncField ϖ hϖ f v :=
      compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
    let ψ_v' : DH.A i₀' →+* CompFuncField ϖ hϖ f v' :=
      compChartPsi (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v'
    let φ_gal : DH.A i₀' →+* DH.A i₀ :=
      { toFun := fun x => ⟨galQuadExt c f σ⁻¹.1 x.1,
          (coverRing_galois_iff (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ.1 i₀ x.1).mp
            (hi₀'_eq.symm ▸ x.2)⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    have haut : DH.ι i₀ ≫ (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ.1).hom =
        Spec.map (CommRingCat.ofHom φ_gal) ≫ DH.ι i₀' :=
      subringGlue_ι_gluedAut_hom_eq DH (galQuadExt c f σ⁻¹.1) (chartIdxEquiv f σ.1)
        (coverRing_galois_iff (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ.1)
        i₀ i₀' hi₀'_eq
    have hLHS : (ι_v ≫ (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ v).hom ≫
        clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v') ≫
        pullback.fst DH.str (closedPointMorph L) =
        Spec.map (CommRingCat.ofHom (Φ.toRingHom.comp ψ_v')) ≫ DH.ι i₀' := by
      have h1 : (ι_v ≫ (clusterCompIso ϖ hϖ f hp hc heven heven_d S σ v).hom ≫
          clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v') ≫
          pullback.fst DH.str (closedPointMorph L) =
          Spec.map (CommRingCat.ofHom Φ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v' none).toRingHom) ≫
          (compChartOpen ϖ hϖ f hp hR2 v' none ≫
            clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v') ≫
          pullback.fst DH.str (closedPointMorph L) := by
        rw [← Category.assoc ι_v, hι_comp]; simp only [Category.assoc]; rfl
      have h2 := compChartOpen_clusterNormComp_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v'
      exact h1.trans ((congrArg (Spec.map (CommRingCat.ofHom Φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v' none).toRingHom) ≫ ·) h2).trans
        (spec_map_comp3 _ (compChartToFuncField ϖ hϖ f hR2 v' none).toRingHom Φ.toRingHom
          (Φ.toRingHom.comp ψ_v') (fun _ => rfl) (DH.ι i₀')))
    have hRHS : (ι_v ≫ clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v ≫
        (clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom) ≫
        pullback.fst DH.str (closedPointMorph L) =
        Spec.map (CommRingCat.ofHom (ψ_v.comp φ_gal)) ≫ DH.ι i₀' := by
      have h1 : (ι_v ≫ clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v ≫
          (clusterSpecialAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom) ≫
          pullback.fst DH.str (closedPointMorph L) =
          Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫
          ((compChartOpen ϖ hϖ f hp hR2 v none ≫
            clusterNormComp (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v) ≫
          pullback.fst DH.str (closedPointMorph L)) ≫
          (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ.1).hom := by
        dsimp only [ι_v]; simp only [Category.assoc]
        rw [clusterSpecialAut_compat (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ]
      have h2 := compChartOpen_clusterNormComp_fst (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 v
      have h2' := (congrArg (· ≫ (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ.1).hom) h2).trans
        ((Category.assoc _ _ _).trans (congrArg (Spec.map (CommRingCat.ofHom (f₂.comp
          (Algebra.TensorProduct.includeLeftRingHom (R := normRingOfIntegers L) (A := DH.A i₀) (B := residueAlgCl L)))) ≫ ·) haut))
      exact h1.trans ((congrArg (Spec.map (CommRingCat.ofHom (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom) ≫ ·) h2').trans
        (spec_map_comp3 φ_gal _ (compChartToFuncField ϖ hϖ f hR2 v none).toRingHom
          (ψ_v.comp φ_gal) (fun _ => rfl) (DH.ι i₀')))
    have hring : Φ.toRingHom.comp ψ_v' = ψ_v.comp φ_gal :=
      clusterCompIso_ringHom_eq (p := p) ϖ hϖ c f hp hc heven heven_d S hf_mon hf_sep hf_even hf_splits hR2 σ v
        φ_gal (fun _ => rfl)
    exact hLHS.trans ((congrArg (· ≫ DH.ι i₀') (congrArg Spec.map (CommRingCat.hom_ext hring))).trans hRHS.symm)
  · rw [Category.assoc ι_v, Category.assoc ι_v]
    congr 1
    rw [Category.assoc, clusterNormComp_over, clusterCompIso_over,
      Category.assoc, clusterSpecialAut_over, clusterNormComp_over]

end SemistableSpecialAut

end SimplyBranched.Conductors.DDMM
