/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ClusterCoverNormality
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Normal Cluster-Tree Cover `ℋ` Over `ℳ`

Glues the explicit chart rings `coverRing S i ≤ CoverAmbientField L c f` via `SubringGlueData`
to build the normal flat proper integral model `ℋ → Spec 𝒪_L`:
1. `isIso_normalizationDesc_of_normal_integral`: universal characterization — any normal
   integral scheme `Z` with an integral morphism `Z → Y` extending an open immersion `X ↪ Z`
   is canonically isomorphic to `(X → Y).normalization`!
2. `clusterCoverGlueData`, `clusterCover` (`ℋ`), `clusterCoverStr`, and `clusterCoverToModel`
   (`IsFinite` over `clusterModel`).
3. `IsProper`, `Flat`, `IsIntegral`, and stalkwise `IsIntegrallyClosed` for `clusterCover`.
4. Contravariant Galois automorphisms `clusterCoverAut` with `one`, `mul`, `str`, `toModel`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite Classical
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors
open scoped Polynomial IntermediateField TensorProduct

universe u

section NormalizationCharacterization

/-- Any normal integral scheme `Z` with an integral morphism `f₂ : Z ⟶ Y` extending a nonempty
open immersion `f₁ : X ↪ Z` is canonically isomorphic to `(f₁ ≫ f₂).normalization`. -/
lemma isIso_normalizationDesc_of_normal_integral
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (f₁ : X ⟶ Z) [IsOpenImmersion f₁] [Nonempty X]
    (f₂ : Z ⟶ Y) [IsIntegralHom f₂]
    [IsIntegral Z] (hnormZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (H : f = f₁ ≫ f₂) :
    IsIso (f.normalizationDesc f₁ f₂ H) := by
  let ψ : f.normalization ⟶ Z := f.normalizationDesc f₁ f₂ H
  have hψ_f₂ : ψ ≫ f₂ = f.fromNormalization := f.normalizationDesc_comp f₁ f₂ H
  have _ : IsIntegralHom ψ := inferInstance
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _)
    (fun U : Y.affineOpens => f₂ ⁻¹ᵁ U.1)
    (f₂.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y))).mpr fun U => ?_
  let V : Z.Opens := f₂ ⁻¹ᵁ U.1
  have hV : IsAffineOpen V := U.2.preimage f₂
  change IsIso (ψ ∣_ V)
  rw [isIso_morphismRestrict_iff_isIso_app (f := ψ) (hU := hV)]
  have hψV : ψ ⁻¹ᵁ V = f.fromNormalization ⁻¹ᵁ U.1 := by
    dsimp only [V]; rw [← Scheme.Hom.comp_preimage, hψ_f₂]
  let _ : Algebra Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := (f.app U.1).hom.toAlgebra
  have hf_le : f ⁻¹ᵁ U.1 ≤ f₁ ⁻¹ᵁ V := by
    intro x hx
    change f₂.base (f₁.base x) ∈ U.1
    rw [← Scheme.Hom.comp_apply, ← H]
    exact hx
  have hfac : ψ.app V ≫ f.normalization.presheaf.map (eqToHom hψV.symm).op ≫ (f.normalizationObjIso U.2).hom ≫
      CommRingCat.ofHom (integralClosure Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)).val.toRingHom =
      f₁.appLE V (f ⁻¹ᵁ U.1) hf_le := by
    rw [f.normalizationObjIso_hom_val U.2, Scheme.Hom.map_appLE]
    exact (Scheme.Hom.comp_appLE f.toNormalization ψ V (f ⁻¹ᵁ U.1) _).symm.trans
      (appLE_eq_of_eq (f.toNormalization_normalizationDesc f₁ f₂ H) V (f ⁻¹ᵁ U.1) _ hf_le)
  let φ : Γ(Z, V) ⟶ CommRingCat.of (integralClosure Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)) :=
    ψ.app V ≫ f.normalization.presheaf.map (eqToHom hψV.symm).op ≫ (f.normalizationObjIso U.2).hom
  suffices hbij : Function.Bijective φ by
    have _ : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr hbij
    have h1 : ψ.app V = φ ≫ (f.normalizationObjIso U.2).inv ≫
        f.normalization.presheaf.map (eqToHom hψV).op := by
      dsimp only [φ]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
        ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id,
        Category.comp_id]
    rw [h1]; infer_instance
  by_cases hVne : Nonempty V
  · have _ : Nonempty V := hVne
    have _ : IsDomain Γ(Z, V) := IsIntegral.component_integral V
    have _ : IsIntegrallyClosed Γ(Z, V) := by
      refine IsIntegrallyClosed.of_localization_maximal fun P _ hP => ?_
      have _ : P.IsMaximal := hP
      let q : PrimeSpectrum Γ(Z, V) := ⟨P, hP.isPrime⟩
      have hq_mem : hV.fromSpec q ∈ V :=
        show hV.fromSpec q ∈ (V : Set Z) from hV.range_fromSpec ▸ Set.mem_range_self q
      let _ : Algebra Γ(Z, V) (Z.presheaf.stalk (hV.fromSpec q)) :=
        TopCat.Presheaf.algebra_section_stalk Z.presheaf ⟨hV.fromSpec q, hq_mem⟩
      have _ : IsLocalization.AtPrime (Z.presheaf.stalk (hV.fromSpec q)) P :=
        hV.isLocalization_stalk' q hq_mem
      have _ : IsIntegrallyClosed (Z.presheaf.stalk (hV.fromSpec q)) := hnormZ (hV.fromSpec q)
      exact IsIntegrallyClosed.of_equiv
        (IsLocalization.algEquiv P.primeCompl (Z.presheaf.stalk (hV.fromSpec q))
          (Localization.AtPrime P)).toRingEquiv
    have _ : IsIntegral X := isIntegral_of_isOpenImmersion f₁
    have hgen_in_V : genericPoint Z ∈ V :=
      ((genericPoint_spec Z).mem_open_set_iff V.isOpen).mpr ⟨hVne.some.1, Set.mem_univ _, hVne.some.2⟩
    have hgen_in_W : genericPoint Z ∈ f₁.opensRange :=
      ((genericPoint_spec Z).mem_open_set_iff f₁.opensRange.isOpen).mpr
        (by obtain ⟨x₀⟩ := ‹Nonempty X›; exact ⟨f₁.base x₀, Set.mem_univ _, ⟨x₀, rfl⟩⟩)
    obtain ⟨x_gen, hx_gen⟩ := hgen_in_W
    have hx_gen_in : x_gen ∈ f ⁻¹ᵁ U.1 := by
      change f.base x_gen ∈ U.1; rw [H]; change f₂.base (f₁.base x_gen) ∈ U.1
      rw [hx_gen]; exact hgen_in_V
    have _ : IsIso (f₁.stalkMap x_gen) := inferInstance
    let toFF : Γ(X, f ⁻¹ᵁ U.1) ⟶ Z.functionField :=
      X.presheaf.germ (f ⁻¹ᵁ U.1) x_gen hx_gen_in ≫
        inv (f₁.stalkMap x_gen) ≫ (Z.presheaf.stalkCongr (.of_eq hx_gen)).hom
    have htoFF_inj : Function.Injective toFF.hom := fun a b hab => by
      have h1 : Function.Injective (X.presheaf.germ (f ⁻¹ᵁ U.1) x_gen hx_gen_in) :=
        AlgebraicGeometry.germ_injective_of_isIntegral X x_gen hx_gen_in
      have h2 : Function.Injective (inv (f₁.stalkMap x_gen)) :=
        (ConcreteCategory.bijective_of_isIso (inv (f₁.stalkMap x_gen))).1
      have h3 : Function.Injective (Z.presheaf.stalkCongr (.of_eq hx_gen)).hom :=
        (ConcreteCategory.bijective_of_isIso (Z.presheaf.stalkCongr (.of_eq hx_gen)).hom).1
      exact h1 (h2 (h3 hab))
    have htoFF_comp : f₁.appLE V (f ⁻¹ᵁ U.1) hf_le ≫ toFF = Z.germToFunctionField V := by
      dsimp only [toFF, Scheme.germToFunctionField]
      rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res_assoc]
      refine (Scheme.Hom.germ_stalkMap_assoc f₁ V x_gen (by rw [hx_gen]; exact hgen_in_V)
        (inv (f₁.stalkMap x_gen) ≫ (Z.presheaf.stalkCongr (.of_eq hx_gen)).hom)).symm.trans ?_
      rw [IsIso.hom_inv_id_assoc]
      exact TopCat.Presheaf.germ_stalkSpecializes Z.presheaf _ (Inseparable.of_eq hx_gen).ge
    have _ : IsFractionRing Γ(Z, V) Z.functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen Z V hV
    have hfac_φ : φ ≫ CommRingCat.ofHom (integralClosure Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)).val.toRingHom =
        f₁.appLE V (f ⁻¹ᵁ U.1) hf_le := by
      dsimp only [φ]; rw [Category.assoc, Category.assoc]; exact hfac
    have hφ_val : ∀ a : Γ(Z, V),
        ((φ a : integralClosure Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)) : Γ(X, f ⁻¹ᵁ U.1)) =
          (f₁.appLE V (f ⁻¹ᵁ U.1) hf_le) a :=
      fun a => congrArg (fun m : Γ(Z, V) ⟶ Γ(X, f ⁻¹ᵁ U.1) => m a) hfac_φ
    have hinj : Function.Injective φ := fun a b hab => by
      have h1 : (f₁.appLE V (f ⁻¹ᵁ U.1) hf_le) a = (f₁.appLE V (f ⁻¹ᵁ U.1) hf_le) b := by
        rw [← hφ_val a, ← hφ_val b, hab]
      have h2 : (Z.germToFunctionField V) a = (Z.germToFunctionField V) b := by
        rw [← htoFF_comp]; exact congrArg toFF.hom h1
      exact Z.germToFunctionField_injective V h2
    have hsurj : Function.Surjective φ := fun ⟨y, hy⟩ => by
      obtain ⟨q, hq_mon, hq_ev⟩ := hy
      have hy_int : IsIntegral Γ(Z, V) (toFF.hom y) := by
        refine ⟨q.map (f₂.app U.1).hom, hq_mon.map _, ?_⟩
        have hcomm : ∀ r : Γ(Y, U.1),
            algebraMap Γ(Z, V) Z.functionField ((f₂.app U.1).hom r) =
              toFF.hom (algebraMap Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) r) := by
          intro r
          change (Z.germToFunctionField V) ((f₂.app U.1).hom r) = toFF.hom ((f.app U.1).hom r)
          rw [← htoFF_comp]
          change toFF.hom ((f₂.app U.1 ≫ f₁.appLE V (f ⁻¹ᵁ U.1) hf_le) r) = toFF.hom ((f.app U.1) r)
          congr 1
          have hcomp_app : f₂.app U.1 ≫ f₁.appLE V (f ⁻¹ᵁ U.1) hf_le = f.app U.1 :=
            (Scheme.Hom.comp_appLE f₁ f₂ U.1 (f ⁻¹ᵁ U.1) hf_le).symm.trans <|
              (appLE_eq_of_eq H.symm U.1 (f ⁻¹ᵁ U.1) hf_le le_rfl).trans (Scheme.Hom.appLE_eq_app f)
          exact congrArg (fun m : Γ(Y, U.1) ⟶ Γ(X, f ⁻¹ᵁ U.1) => m r) hcomp_app
        have hcomm_hom : (algebraMap Γ(Z, V) Z.functionField).comp (f₂.app U.1).hom =
            toFF.hom.comp (algebraMap Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)) :=
          RingHom.ext hcomm
        have h1 : toFF.hom (Polynomial.eval₂ (algebraMap Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)) y q) = 0 := by
          rw [hq_ev, map_zero]
        have h2 : Polynomial.eval₂ (algebraMap Γ(Z, V) Z.functionField) (toFF.hom y)
            (q.map (f₂.app U.1).hom) =
            toFF.hom (Polynomial.eval₂ (algebraMap Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)) y q) := by
          rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomm_hom]
        rw [h2, h1]
      obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Γ(Z, V))
        (K := Z.functionField) hy_int
      refine ⟨b, Subtype.ext (htoFF_inj ?_)⟩
      rw [hφ_val b]
      change (f₁.appLE V (f ⁻¹ᵁ U.1) hf_le ≫ toFF) b = toFF.hom y
      rw [htoFF_comp]
      exact hb
    exact ⟨hinj, hsurj⟩
  · have hV_bot : V = ⊥ := eq_bot_iff.mpr fun z hz => hVne ⟨⟨z, hz⟩⟩
    have hfU_bot : f ⁻¹ᵁ U.1 = ⊥ := eq_bot_iff.mpr fun x hx =>
      hVne ⟨⟨f₁.base x, by
        change f₂.base (f₁.base x) ∈ U.1; rw [← Scheme.Hom.comp_apply, ← H]; exact hx⟩⟩
    have _ : Subsingleton Γ(Z, V) := by
      rw [hV_bot]; exact CommRingCat.subsingleton_of_isTerminal Z.sheaf.isTerminalOfEmpty
    have _ : Subsingleton Γ(X, f ⁻¹ᵁ U.1) := by
      rw [hfU_bot]; exact CommRingCat.subsingleton_of_isTerminal X.sheaf.isTerminalOfEmpty
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩⟩

end NormalizationCharacterization

section AbstractSubringGlueHelpers

/-- Abstract morphism `DH.glued ⟶ DM.glued` induced by compatible chart ring homomorphisms. -/
def subringGlueDataMap {R F E : Type u} [CommRing R] [CommRing F] [CommRing E]
    [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    (DM : SubringGlueData R F) (DH : SubringGlueData R E)
    (idx : DH.J → DM.J) (φ : ∀ i : DH.J, DM.A (idx i) →+* DH.A i)
    (hφ : ∀ (i : DH.J) (x : DM.A (idx i)), (φ i x : E) = algebraMap F E x.1) :
    DH.glued ⟶ DM.glued :=
  Multicoequalizer.desc DH.toSchemeGlueData.diagram _
    (fun i => Spec.map (CommRingCat.ofHom (φ i)) ≫ DM.ι (idx i))
    (by
      rintro ⟨(i : DH.J), (j : DH.J)⟩
      let incIJ : (DM.A (idx i) ⊔ DM.A (idx j) : Subalgebra R F) →+*
          (DH.A i ⊔ DH.A j : Subalgebra R E) :=
        { toFun := fun a => ⟨algebraMap F E a.1, by
            let S' : Subalgebra R F :=
              (DH.A i ⊔ DH.A j : Subalgebra R E).comap (IsScalarTower.toAlgHom R F E)
            have hle : (DM.A (idx i) ⊔ DM.A (idx j) : Subalgebra R F) ≤ S' :=
              sup_le
                (fun z hz => by
                  change algebraMap F E z ∈ (DH.A i ⊔ DH.A j : Subalgebra R E)
                  rw [← hφ i ⟨z, hz⟩]
                  exact (le_sup_left : DH.A i ≤ DH.A i ⊔ DH.A j) (φ i ⟨z, hz⟩).2)
                (fun z hz => by
                  change algebraMap F E z ∈ (DH.A i ⊔ DH.A j : Subalgebra R E)
                  rw [← hφ j ⟨z, hz⟩]
                  exact (le_sup_right : DH.A j ≤ DH.A i ⊔ DH.A j) (φ j ⟨z, hz⟩).2)
            exact hle a.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
      have hL : DH.toSchemeGlueData.f i j ≫ Spec.map (CommRingCat.ofHom (φ i)) =
          Spec.map (CommRingCat.ofHom incIJ) ≫ DM.toSchemeGlueData.f (idx i) (idx j) :=
        spec_map_comp2_eq_comp2
          (φ i) (Subalgebra.inclusion (le_sup_left : DH.A i ≤ DH.A i ⊔ DH.A j)).toRingHom
          (Subalgebra.inclusion (le_sup_left : DM.A (idx i) ≤ DM.A (idx i) ⊔ DM.A (idx j))).toRingHom
          incIJ
          (fun x => Subtype.ext (hφ i x))
      have hR : (DH.toSchemeGlueData.t i j ≫ DH.toSchemeGlueData.f j i) ≫
            Spec.map (CommRingCat.ofHom (φ j)) =
          Spec.map (CommRingCat.ofHom incIJ) ≫
            DM.toSchemeGlueData.t (idx i) (idx j) ≫ DM.toSchemeGlueData.f (idx j) (idx i) :=
        spec_map_comp3_eq_comp3
          (φ j)
          (Subalgebra.inclusion (le_sup_left : DH.A j ≤ DH.A j ⊔ DH.A i)).toRingHom
          (Subalgebra.inclusion (le_of_eq (sup_comm (DH.A j) (DH.A i)))).toRingHom
          (Subalgebra.inclusion (le_sup_left : DM.A (idx j) ≤ DM.A (idx j) ⊔ DM.A (idx i))).toRingHom
          (Subalgebra.inclusion (le_of_eq (sup_comm (DM.A (idx j)) (DM.A (idx i))))).toRingHom
          incIJ
          (fun x => Subtype.ext (hφ j x))
      let fij := DH.toSchemeGlueData.f i j
      let tij := DH.toSchemeGlueData.t i j
      let fji := DH.toSchemeGlueData.f j i
      let φi := Spec.map (CommRingCat.ofHom (φ i))
      let φj := Spec.map (CommRingCat.ofHom (φ j))
      let φs := Spec.map (CommRingCat.ofHom incIJ)
      let f' := DM.toSchemeGlueData.f (idx i) (idx j)
      let t' := DM.toSchemeGlueData.t (idx i) (idx j)
      let f'ji := DM.toSchemeGlueData.f (idx j) (idx i)
      let ιi := DM.ι (idx i)
      let ιj := DM.ι (idx j)
      exact
        (Category.assoc fij φi ιi).symm.trans <|
        (congrArg (· ≫ ιi) hL).trans <|
        (Category.assoc φs f' ιi).trans <|
        (congrArg (φs ≫ ·) (DM.toSchemeGlueData.glue_condition (idx i) (idx j)).symm).trans <|
        (((Category.assoc φs (t' ≫ f'ji) ιj).trans
          (congrArg (φs ≫ ·) (Category.assoc t' f'ji ιj))).symm).trans <|
        (congrArg (· ≫ ιj) hR.symm).trans <|
        Category.assoc (tij ≫ fji) φj ιj)

private lemma subringGlueDataMap_ι {R F E : Type u} [CommRing R] [CommRing F] [CommRing E]
    [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    (DM : SubringGlueData R F) (DH : SubringGlueData R E)
    (idx : DH.J → DM.J) (φ : ∀ i : DH.J, DM.A (idx i) →+* DH.A i)
    (hφ : ∀ (i : DH.J) (x : DM.A (idx i)), (φ i x : E) = algebraMap F E x.1) (i : DH.J) :
    DH.ι i ≫ subringGlueDataMap DM DH idx φ hφ =
      Spec.map (CommRingCat.ofHom (φ i)) ≫ DM.ι (idx i) :=
  Multicoequalizer.π_desc DH.toSchemeGlueData.diagram _ _ _ i

private lemma subringGlueDataMap_str {R F E : Type u} [CommRing R] [CommRing F] [CommRing E]
    [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    (DM : SubringGlueData R F) (DH : SubringGlueData R E)
    (idx : DH.J → DM.J) (φ : ∀ i : DH.J, DM.A (idx i) →+* DH.A i)
    (hφ : ∀ (i : DH.J) (x : DM.A (idx i)), (φ i x : E) = algebraMap F E x.1) :
    subringGlueDataMap DM DH idx φ hφ ≫ DM.str = DH.str := by
  refine DH.glued_hom_ext fun i => ?_
  rw [DH.ι_str, ← Category.assoc, subringGlueDataMap_ι, Category.assoc, DM.ι_str, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_))
  change (φ i (algebraMap R (DM.A (idx i)) r) : E) = algebraMap R E r
  rw [hφ i, Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]

set_option backward.isDefEq.respectTransparency false in
private lemma subringGlueDataMap_isFinite {R F E : Type u} [CommRing R] [CommRing F] [CommRing E]
    [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    (DM : SubringGlueData R F) (DH : SubringGlueData R E)
    (idx : DH.J → DM.J) (hsurj : Function.Surjective idx)
    (φ : ∀ i : DH.J, DM.A (idx i) →+* DH.A i)
    (hφ : ∀ (i : DH.J) (x : DM.A (idx i)), (φ i x : E) = algebraMap F E x.1)
    (hloc : ∀ i j : DH.J, DH.loc i j = φ i (DM.loc (idx i) (idx j)))
    (hfin : ∀ i : DH.J, let _ : Algebra (DM.A (idx i)) (DH.A i) := (φ i).toAlgebra
      Module.Finite (DM.A (idx i)) (DH.A i)) :
    IsFinite (subringGlueDataMap DM DH idx φ hφ) := by
  let π := subringGlueDataMap DM DH idx φ hφ
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) DM.toSchemeGlueData.openCover]
  intro (iM : DM.J)
  obtain ⟨i, rfl⟩ := hsurj iM
  dsimp only [Scheme.Cover.pullbackHom]
  change IsFinite (pullback.snd π (DM.ι (idx i)))
  let φ_i := Spec.map (CommRingCat.ofHom (φ i))
  have hcomm_i : DH.ι i ≫ π = φ_i ≫ DM.ι (idx i) := subringGlueDataMap_ι DM DH idx φ hφ i
  have _ : IsOpenImmersion (DH.ι i) := DH.toSchemeGlueData.ι_isOpenImmersion i
  have _ : IsOpenImmersion (DM.ι (idx i)) := DM.toSchemeGlueData.ι_isOpenImmersion (idx i)
  let g_i : Spec (.of (DH.A i)) ⟶ pullback π (DM.ι (idx i)) := pullback.lift (DH.ι i) φ_i hcomm_i
  have _ : IsIso g_i := by
    have _ : IsOpenImmersion g_i := by
      have _ : IsOpenImmersion (g_i ≫ pullback.fst π (DM.ι (idx i))) := by
        rw [pullback.lift_fst]; infer_instance
      exact IsOpenImmersion.of_comp _ (pullback.fst π (DM.ι (idx i)))
    refine isIso_of_isOpenImmersion_of_opensRange_eq_top g_i (top_le_iff.mp fun x _ => ?_)
    obtain ⟨(j : DH.J), (y : Spec (.of (DH.A j))), hy⟩ :=
      DH.toSchemeGlueData.ι_jointly_surjective ((pullback.fst π (DM.ι (idx i))).base x)
    have hy' : (DH.ι j).base y = (pullback.fst π (DM.ι (idx i))).base x := hy
    let yP : PrimeSpectrum (DH.A j) := y
    let yM : PrimeSpectrum (DM.A (idx j)) := (Spec.map (CommRingCat.ofHom (φ j))).base y
    have hyM_eq : (DM.ι (idx j)).base yM =
        (DM.ι (idx i)).base ((pullback.snd π (DM.ι (idx i))).base x) := by
      have hcomm_j : DH.ι j ≫ π = Spec.map (CommRingCat.ofHom (φ j)) ≫ DM.ι (idx j) :=
        subringGlueDataMap_ι DM DH idx φ hφ j
      have h1 : (DM.ι (idx j)).base yM = π.base ((DH.ι j).base y) :=
        (congrArg (fun m : Spec (.of (DH.A j)) ⟶ DM.glued => m.base y) hcomm_j).symm
      rw [h1, hy', ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    have hpbM : IsPullback (DM.toSchemeGlueData.f (idx j) (idx i))
        (DM.toSchemeGlueData.t (idx j) (idx i) ≫ DM.toSchemeGlueData.f (idx i) (idx j))
        (DM.ι (idx j)) (DM.ι (idx i)) :=
      ⟨⟨by rw [Category.assoc, DM.toSchemeGlueData.glue_condition]⟩,
       ⟨DM.toSchemeGlueData.vPullbackConeIsLimit (idx j) (idx i)⟩⟩
    obtain ⟨uM, huM, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := DM.ι (idx j)) (g := DM.ι (idx i)) yM ((pullback.snd π (DM.ι (idx i))).base x) hyM_eq
    let wM := hpbM.isoPullback.inv.base uM
    have hwM : (DM.toSchemeGlueData.f (idx j) (idx i)).base wM = yM := by
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]; exact huM
    have hloc_not_mem : DM.loc (idx j) (idx i) ∉ yM.asIdeal := by
      let _ : Algebra (DM.A (idx j)) (DM.A (idx j) ⊔ DM.A (idx i) : Subalgebra R F) :=
        (Subalgebra.inclusion le_sup_left).toAlgebra
      have _ : IsLocalization.Away (DM.loc (idx j) (idx i)) (DM.A (idx j) ⊔ DM.A (idx i) : Subalgebra R F) :=
        DM.isLoc (idx j) (idx i)
      let wMP : PrimeSpectrum (DM.A (idx j) ⊔ DM.A (idx i) : Subalgebra R F) := wM
      have hwM_ideal : yM.asIdeal = wMP.asIdeal.comap
          (algebraMap (DM.A (idx j)) (DM.A (idx j) ⊔ DM.A (idx i) : Subalgebra R F)) :=
        congrArg PrimeSpectrum.asIdeal hwM.symm
      rw [hwM_ideal]
      intro hmem
      exact wMP.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem (IsLocalization.Away.algebraMap_isUnit (DM.loc (idx j) (idx i))))
    have hlocH_not_mem : DH.loc j i ∉ yP.asIdeal := by
      rw [hloc j i]; exact hloc_not_mem
    let _ : Algebra (DH.A j) (DH.A j ⊔ DH.A i : Subalgebra R E) :=
      (Subalgebra.inclusion le_sup_left).toAlgebra
    have _ : IsLocalization.Away (DH.loc j i) (DH.A j ⊔ DH.A i : Subalgebra R E) :=
      DH.isLoc j i
    let q_loc_sub :=
      (IsLocalization.orderIsoOfPrime (Submonoid.powers (DH.loc j i))
        (DH.A j ⊔ DH.A i : Subalgebra R E)).symm
        ⟨yP.asIdeal, yP.isPrime, Set.disjoint_left.mpr fun a ha hay => by
          obtain ⟨n, rfl⟩ := ha
          exact hlocH_not_mem (yP.isPrime.mem_of_pow_mem n hay)⟩
    let wH : PrimeSpectrum (DH.A j ⊔ DH.A i : Subalgebra R E) := ⟨q_loc_sub.1, q_loc_sub.2⟩
    have hwH : (DH.toSchemeGlueData.f j i).base wH = y := by
      apply PrimeSpectrum.ext
      exact congrArg Subtype.val
        ((IsLocalization.orderIsoOfPrime (Submonoid.powers (DH.loc j i))
          (DH.A j ⊔ DH.A i : Subalgebra R E)).apply_symm_apply _)
    let i' : DH.toSchemeGlueData.J := i
    let j' : DH.toSchemeGlueData.J := j
    let wH' : DH.toSchemeGlueData.V (j', i') := wH
    refine ⟨(DH.toSchemeGlueData.t j' i' ≫ DH.toSchemeGlueData.f i' j').base wH', ?_⟩
    apply (pullback.fst π (DM.ι (idx i))).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    have hstep :
        (DH.toSchemeGlueData.ι i').base
          ((DH.toSchemeGlueData.t j' i' ≫ DH.toSchemeGlueData.f i' j').base wH') =
        (DH.toSchemeGlueData.ι j').base ((DH.toSchemeGlueData.f j' i').base wH') := by
      rw [← Scheme.Hom.comp_apply, Category.assoc, DH.toSchemeGlueData.glue_condition j' i',
        Scheme.Hom.comp_apply]
    exact hstep.trans ((congrArg (DH.toSchemeGlueData.ι j).base hwH).trans hy)
  have hfac : g_i ≫ pullback.snd π (DM.ι (idx i)) = φ_i := pullback.lift_snd _ _ _
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite g_i, hfac, IsFinite.SpecMap_iff]
  let _ : Algebra (DM.A (idx i)) (DH.A i) := (φ i).toAlgebra
  change (algebraMap (DM.A (idx i)) (DH.A i)).Finite
  exact RingHom.finite_algebraMap.mpr (hfin i)

private lemma subringGlueDataMap_gluedAut {R F E : Type u} [CommRing R] [CommRing F] [CommRing E]
    [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    (DM : SubringGlueData R F) (DH : SubringGlueData R E)
    (idx : DH.J → DM.J) (φ : ∀ i : DH.J, DM.A (idx i) →+* DH.A i)
    (hφ : ∀ (i : DH.J) (x : DM.A (idx i)), (φ i x : E) = algebraMap F E x.1)
    (τM : F ≃+* F) (πM : DM.J ≃ DM.J)
    (hτM : ∀ i : DM.J, ∀ x : F, x ∈ DM.A (πM i) ↔ τM x ∈ DM.A i)
    (τH : E ≃+* E) (πH : DH.J ≃ DH.J)
    (hτH : ∀ i : DH.J, ∀ x : E, x ∈ DH.A (πH i) ↔ τH x ∈ DH.A i)
    (hidx : ∀ i : DH.J, idx (πH i) = πM (idx i))
    (hτ : ∀ x : F, τH (algebraMap F E x) = algebraMap F E (τM x)) :
    (DH.gluedAut τH πH hτH).hom ≫ subringGlueDataMap DM DH idx φ hφ =
      subringGlueDataMap DM DH idx φ hφ ≫ (DM.gluedAut τM πM hτM).hom := by
  refine DH.glued_hom_ext fun i => ?_
  rw [← Category.assoc, DH.ι_gluedAut_hom, Category.assoc, subringGlueDataMap_ι,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← Category.assoc, subringGlueDataMap_ι, Category.assoc, DM.ι_gluedAut_hom,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hspec_eq : ∀ {a b : DM.J} (hab : a = b) (f₁ : DM.A a →+* DH.A i) (f₂ : DM.A b →+* DH.A i),
      (∀ (x : DM.A a) (y : DM.A b), (x : F) = (y : F) → (f₁ x : E) = (f₂ y : E)) →
      Spec.map (CommRingCat.ofHom f₁) ≫ DM.ι a = Spec.map (CommRingCat.ofHom f₂) ≫ DM.ι b := by
    intro a b hab f₁ f₂ hf; subst hab
    exact congrArg (· ≫ DM.ι a) (congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x => Subtype.ext (hf x x rfl))))
  refine hspec_eq (hidx i) _ _ fun x y hxy => ?_
  change τH (φ (πH i) x : E) = (φ i ⟨τM y.1, _⟩ : E)
  rw [hφ (πH i) x, hφ i, hxy]
  exact hτ y.1

private lemma subringGlueData_isIntegral {R F : Type u} [CommRing R] [CommRing F] [IsDomain F]
    [Algebra R F] (D : SubringGlueData R F) (i0 : D.J) : IsIntegral D.glued := by
  have _ : IsReduced D.glued := by
    have _ : ∀ i : D.toSchemeGlueData.openCover.I₀, IsReduced (D.toSchemeGlueData.openCover.X i) := fun i => by
      change IsReduced (Spec (.of (D.A i)))
      infer_instance
    exact IsReduced.of_openCover _ D.toSchemeGlueData.openCover
  have _ : IrreducibleSpace D.glued := by
    have _ : IsOpenImmersion (D.ι i0) := D.toSchemeGlueData.ι_isOpenImmersion i0
    let U0 : D.glued.Opens := (D.ι i0).opensRange
    have h0_irr : IsIrreducible (U0 : Set D.glued) := by
      have hEq : (U0 : Set D.glued) = (D.ι i0).base '' Set.univ := Set.image_univ.symm
      rw [hEq]
      exact (IrreducibleSpace.isIrreducible_univ _).image _ (D.ι i0).continuous.continuousOn
    have hdense : ∀ (V : Set D.glued), IsOpen V → V.Nonempty → (V ∩ U0).Nonempty := fun V hV ⟨x, hx⟩ => by
      obtain ⟨(j : D.J), y, rfl⟩ := D.toSchemeGlueData.ι_jointly_surjective x
      have _ : IsOpenImmersion (D.ι j) := D.toSchemeGlueData.ι_isOpenImmersion j
      let Uj : D.glued.Opens := (D.ι j).opensRange
      have hj_irr : IsIrreducible (Uj : Set D.glued) := by
        have hEq : (Uj : Set D.glued) = (D.ι j).base '' Set.univ := Set.image_univ.symm
        rw [hEq]
        exact (IrreducibleSpace.isIrreducible_univ _).image _ (D.ι j).continuous.continuousOn
      have hij_ne : ((Uj : Set D.glued) ∩ U0).Nonempty := by
        let pt : PrimeSpectrum (D.A j ⊔ D.A i0 : Subalgebra R F) := ⟨⊥, Ideal.isPrime_bot⟩
        refine ⟨(D.toSchemeGlueData.f j i0 ≫ D.ι j).base pt, ⟨(D.toSchemeGlueData.f j i0).base pt, rfl⟩, ?_⟩
        change (D.toSchemeGlueData.f j i0 ≫ D.ι j).base pt ∈ Set.range (D.ι i0).base
        rw [← D.toSchemeGlueData.glue_condition j i0]
        exact ⟨(D.toSchemeGlueData.f i0 j).base ((D.toSchemeGlueData.t j i0).base pt), rfl⟩
      obtain ⟨z, _, hzV, hz0⟩ := hj_irr.2 V U0 hV U0.isOpen ⟨(D.ι j).base y, ⟨y, rfl⟩, hx⟩ hij_ne
      exact ⟨z, hzV, hz0⟩
    exact {
      isPreirreducible_univ := fun U V hU hV ⟨a0, _, ha0⟩ ⟨b0, _, hb0⟩ => by
        obtain ⟨a, haU, haU0⟩ := hdense U hU ⟨a0, ha0⟩
        obtain ⟨b, hbV, hbU0⟩ := hdense V hV ⟨b0, hb0⟩
        obtain ⟨z, _, hzU, hzV⟩ := h0_irr.2 U V hU hV ⟨a, haU0, haU⟩ ⟨b, hbU0, hbV⟩
        exact ⟨z, Set.mem_univ z, hzU, hzV⟩
      toNonempty := ⟨(D.ι i0).base ⟨⊥, Ideal.isPrime_bot⟩⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced D.glued

private lemma subringGlueData_normal_stalks {R F : Type u} [CommRing R] [CommRing F] [IsDomain F]
    [Algebra R F] (D : SubringGlueData R F) (hnorm : ∀ i : D.J, IsIntegrallyClosed (D.A i))
    (x : D.glued) : IsIntegrallyClosed (D.glued.presheaf.stalk x) := by
  obtain ⟨i, P, rfl⟩ := D.toSchemeGlueData.ι_jointly_surjective x
  let P' : PrimeSpectrum (D.A i) := P
  have _ : IsIntegrallyClosed (D.A i) := hnorm i
  have _ : P'.asIdeal.IsPrime := P'.isPrime
  let _ : Algebra (D.A i) ((Spec (.of (D.A i))).presheaf.stalk P') :=
    StructureSheaf.stalkAlgebra (D.A i) P'
  have _ : IsLocalization P'.asIdeal.primeCompl ((Spec (.of (D.A i))).presheaf.stalk P') :=
    StructureSheaf.IsLocalization.to_stalk (D.A i) P'
  have _ : IsIntegrallyClosed ((Spec (.of (D.A i))).presheaf.stalk P) :=
    isIntegrallyClosed_of_isLocalization ((Spec (.of (D.A i))).presheaf.stalk P')
      P'.asIdeal.primeCompl P'.asIdeal.primeCompl_le_nonZeroDivisors
  have _ : IsIso ((D.ι i).stalkMap P) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (D.toSchemeGlueData.ι_isOpenImmersion i)).2 P
  exact IsIntegrallyClosed.of_equiv (asIso ((D.ι i).stalkMap P)).symm.commRingCatIsoToRingEquiv

private lemma subringGlueData_gluedAut_congr {R F : Type u} [CommRing R] [CommRing F] [Algebra R F]
    (D : SubringGlueData R F) {τ₁ τ₂ : F ≃+* F} {π₁ π₂ : D.J ≃ D.J}
    (hτ : τ₁ = τ₂) (hπ : π₁ = π₂)
    (h₁ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π₁ i) ↔ τ₁ x ∈ D.A i)
    (h₂ : ∀ i : D.J, ∀ x : F, x ∈ D.A (π₂ i) ↔ τ₂ x ∈ D.A i) :
    D.gluedAut τ₁ π₁ h₁ = D.gluedAut τ₂ π₂ h₂ := by
  subst hτ; subst hπ; rfl

end AbstractSubringGlueHelpers

section ClusterTreeCoverGluing

variable {p : ℕ} [Fact p.Prime]
  {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  [IsDiscreteValuationRing (normRingOfIntegers L)]
  (ϖ : normRingOfIntegers L) (hϖ : Irreducible ϖ)
  (c : K) (f : K[X])

/-- `SubringGlueData` gluing the explicit normal cover rings `coverRing S i ≤ CoverAmbientField L c f`. -/
def clusterCoverGlueData (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    SubringGlueData (normRingOfIntegers L) (CoverAmbientField L c f) :=
  { J := ChartIdx L f
    A := coverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2
    loc i j := chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2 i
      ((clusterModelGlueData ϖ hϖ f hR2).loc i j)
    isLoc i j := coverRing_sup_isLoc (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 i j }

/-- The normal cluster-tree cover `ℋ := (clusterCoverGlueData ...).glued`. -/
abbrev clusterCover (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) : Scheme.{u} :=
  (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).glued

/-- Structure morphism `ℋ ⟶ Spec 𝒪_L`. -/
abbrev clusterCoverStr (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    clusterCover (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ⟶
      Spec (.of (normRingOfIntegers L)) :=
  (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).str

/-- Finite cover morphism `clusterCoverToModel : ℋ ⟶ ℳ` over `Spec 𝒪_L`. -/
def clusterCoverToModel (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    clusterCover (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ⟶
      clusterModel ϖ hϖ f hR2 := by
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
          have := polyRootSetIn_card L hf_sep hf_splits; omega)
  exact subringGlueDataMap (clusterModelGlueData ϖ hϖ f hR2)
    (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    id
    (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (fun _ _ => rfl)

lemma clusterCoverToModel_str (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
      clusterModelStr ϖ hϖ f hR2 =
      clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 := by
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
          have := polyRootSetIn_card L hf_sep hf_splits; omega)
  exact subringGlueDataMap_str (clusterModelGlueData ϖ hϖ f hR2)
    (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    id
    (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (fun _ _ => rfl)

/-- `clusterCoverToModel : ℋ ⟶ ℳ` is a finite morphism. -/
lemma clusterCoverToModel_isFinite (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    IsFinite (clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) := by
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
          have := polyRootSetIn_card L hf_sep hf_splits; omega)
  exact subringGlueDataMap_isFinite (clusterModelGlueData ϖ hϖ f hR2)
    (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    id Function.surjective_id
    (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (coverRing_finite (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2)

/-- `clusterCoverStr : ℋ ⟶ Spec 𝒪_L` is proper, flat, and `ℋ` is integral & stalkwise normal. -/
lemma clusterCover_properties (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    let ℋ := clusterCover (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    let str := clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    Flat str ∧ IsProper str ∧ IsIntegral ℋ ∧ ∀ x : ℋ, IsIntegrallyClosed (ℋ.presheaf.stalk x) := by
  have _ : IsDomain (CoverAmbientField L c f) :=
    let _ : Field (CoverAmbientField L c f) :=
      quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
        (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
            have := polyRootSetIn_card L hf_sep hf_splits; omega)
    inferInstance
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact DH.flat_str (fun a b hab => Subtype.ext (RatFunc.C_injective (congrArg QuadExt.fst hab)))
  · rw [← clusterCoverToModel_str (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2]
    have _ : IsFinite (clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2) :=
      clusterCoverToModel_isFinite (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
    have _ : IsProper (clusterModelStr ϖ hϖ f hR2) := clusterModelStr_isProper ϖ hϖ f hR2
    infer_instance
  · exact subringGlueData_isIntegral DH (Sum.inr (Sum.inl (rootProper f hR2)))
  · exact subringGlueData_normal_stalks DH
      (coverRing_isIntegrallyClosed (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)

/-- Contravariant Galois automorphism `clusterCoverAut σ : ℋ ≅ ℋ`. -/
def clusterCoverAut (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : L ≃ₐ[K] L) :
    clusterCover (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≅
      clusterCover (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 := by
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
          have := polyRootSetIn_card L hf_sep hf_splits; omega)
  exact (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).gluedAut
    (galQuadExt c f σ⁻¹) (chartIdxEquiv f σ)
    (coverRing_galois_iff (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)

lemma clusterCoverAut_one (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card) :
    clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 1 = Iso.refl _ := by
  have _ : IsDomain (CoverAmbientField L c f) :=
    let _ : Field (CoverAmbientField L c f) :=
      quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
        (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
            have := polyRootSetIn_card L hf_sep hf_splits; omega)
    inferInstance
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  dsimp only [clusterCoverAut]
  have h1 : galQuadExt (L := L) c f (1⁻¹ : L ≃ₐ[K] L) = RingEquiv.refl (CoverAmbientField L c f) := by
    rw [inv_one]; exact galQuadExt_one c f
  have h2 : chartIdxEquiv (L := L) f 1 = Equiv.refl DH.J := chartIdxEquiv_one f
  exact (subringGlueData_gluedAut_congr DH h1 h2 _ (fun _ _ => Iff.rfl)).trans DH.gluedAut_one

lemma clusterCoverAut_mul (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ τ : L ≃ₐ[K] L) :
    clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (σ * τ) =
      clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 τ ≪≫
      clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ := by
  have _ : IsDomain (CoverAmbientField L c f) :=
    let _ : Field (CoverAmbientField L c f) :=
      quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
        (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
            have := polyRootSetIn_card L hf_sep hf_splits; omega)
    inferInstance
  let DH := clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2
  dsimp only [clusterCoverAut]
  have h1 : galQuadExt (L := L) c f (σ * τ)⁻¹ =
      (galQuadExt c f σ⁻¹).trans (galQuadExt c f τ⁻¹) := by
    rw [mul_inv_rev, galQuadExt_mul]
  have h2 : chartIdxEquiv (L := L) f (σ * τ) =
      (chartIdxEquiv f τ).trans (chartIdxEquiv f σ) := chartIdxEquiv_mul f σ τ
  have h12 : ∀ (i : DH.J) (x : CoverAmbientField L c f),
      x ∈ DH.A (((chartIdxEquiv f τ).trans (chartIdxEquiv f σ)) i) ↔
        ((galQuadExt c f σ⁻¹).trans (galQuadExt c f τ⁻¹)) x ∈ DH.A i := fun i x => by
    have := coverRing_galois_iff (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 (σ * τ) i x
    rwa [chartIdxEquiv_mul, mul_inv_rev, galQuadExt_mul] at this
  exact (subringGlueData_gluedAut_congr DH h1 h2 _ h12).trans
    (DH.gluedAut_mul (galQuadExt c f σ⁻¹) (galQuadExt c f τ⁻¹)
      (chartIdxEquiv f σ) (chartIdxEquiv f τ)
      (coverRing_galois_iff (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)
      (coverRing_galois_iff (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 τ) h12)

lemma clusterCoverAut_str (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : L ≃ₐ[K] L) :
    (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom ≫
      clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 =
      clusterCoverStr (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
        Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹).toRingHom) := by
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
          have := polyRootSetIn_card L hf_sep hf_splits; omega)
  exact (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2).gluedAut_str
    _ _ _ (galRingEquiv σ⁻¹) (fun r => by
      change galQuadExt c f σ⁻¹ (algebraMap (RatFunc L) _ (algebraMap (normRingOfIntegers L) (RatFunc L) r)) = _
      rw [galQuadExt_algebraMap_ratFunc, galRatFunc_algebraMap_int]; rfl)

lemma clusterCoverAut_toModel (hp : 2 < p) (hc : c ≠ 0)
    (S : ClusterScaling (p := p) ϖ hϖ c f)
    (heven_d : ∀ s : ProperCluster L f, Even (clusterDepth ϖ hϖ f s))
    (hf_mon : f.Monic) (hf_sep : f.Separable) (hf_even : Even f.natDegree)
    (hf_splits : (f.map (algebraMap K L)).Splits) (hR2 : 2 ≤ (polyRootSetIn L f).card)
    (σ : L ≃ₐ[K] L) :
    (clusterCoverAut (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ).hom ≫
      clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 =
      clusterCoverToModel (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 ≫
        (clusterModelAut ϖ hϖ f hR2 σ).hom := by
  let _ : Field (CoverAmbientField L c f) :=
    quadExtRatFuncField ((_root_.map_ne_zero _).mpr hc) (hf_mon.map _) hf_sep.map
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
          have := polyRootSetIn_card L hf_sep hf_splits; omega)
  exact subringGlueDataMap_gluedAut (clusterModelGlueData ϖ hϖ f hR2)
    (clusterCoverGlueData (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    id
    (chartRingToCoverRing (p := p) ϖ hϖ c f hp S heven_d hf_mon hf_sep hf_even hf_splits hR2)
    (fun _ _ => rfl)
    (galRatFunc σ⁻¹) (chartIdxEquiv f σ) (chartRing_galois_iff ϖ hϖ f hR2 σ)
    (galQuadExt c f σ⁻¹) (chartIdxEquiv f σ)
    (coverRing_galois_iff (p := p) ϖ hϖ c f hp hc S heven_d hf_mon hf_sep hf_even hf_splits hR2 σ)
    (fun _ => rfl)
    (galQuadExt_algebraMap_ratFunc c f σ⁻¹)

end ClusterTreeCoverGluing

end SimplyBranched.Conductors.DDMM
