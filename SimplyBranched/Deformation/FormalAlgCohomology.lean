/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgTwist
public import StacksFrontier.AlgebraicGeometry.Cohomology.DerivedSections

/-!
# Serre vanishing, compatible twist presentations, and flat base change on curves

1. Serre finiteness and vanishing for coherent sheaves on `D` given `IsHProjective D.str`.
2. Compatible finite twist presentations `𝒪(-m₂)^{r₂} → 𝒪(-m₁)^{r₁} ↠ G → 0` with `H¹`-vanishing.
3. Flat base change `R ⊗[k] Γ(G, ⊤) ≃ₗ[R] Γ(p^* G, ⊤)` for quasi-coherent modules on `D`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

/-! ### Serre finiteness and vanishing, twist presentations, and flat base change -/

section SerreVanishingCurve

open Stacks.SheafOfModules.Tensor
open Stacks.SheafOfModules.TensorStalkRingedSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem moduleFinite_rightDerived_twist_of_isBilimit {k : Type u} [Field k] (m : ℕ)
    (c : ℤ) (q : ℕ) {r : ℕ}
    (b_fin : Bicone (fun _ : Fin r =>
      (Stacks.Ample.tensorPowModule
        (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) 1)
        (-c) :
        (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).Modules)))
    (hb_fin : b_fin.IsBilimit)
    (eTw : twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) (-c) ≅
      Stacks.Ample.tensorPowModule
        (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) 1) (-c)) :
    Module.Finite k ((ModuleCat.restrictScalars
      (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))).obj
      (((Stacks.Cohomology.sectionsFunctor
        (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
        ⊤).rightDerived q).obj b_fin.pt)) := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k
  let P := AlgebraicGeometry.Proj 𝒮
  let L_P : P.Modules := twistingSheaf 𝒮 1
  let rsc := ModuleCat.restrictScalars (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))
  let F_q_rd := (Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q
  have _ : F_q_rd.Additive := inferInstance
  have _ : rsc.Additive := inferInstance
  have hAdd : (F_q_rd ⋙ rsc).Additive :=
    ⟨fun {_ _ f g} => by
      change rsc.map (F_q_rd.map (f + g)) = rsc.map (F_q_rd.map f) + rsc.map (F_q_rd.map g)
      rw [F_q_rd.map_add]
      exact rsc.map_add⟩
  have hfin_term : ∀ _ : Fin r, Module.Finite k
      ((F_q_rd ⋙ rsc).obj (Stacks.Ample.tensorPowModule P L_P (-c))) := fun _ => by
    have _ : Module.Finite k ((F_q_rd ⋙ rsc).obj (twistingSheaf 𝒮 (-c))) := by
      change Module.Finite k (Stacks.ProjectiveSpace.Cohomology.twistCohomology k (m + 1) (-c) q)
      exact Stacks.ProjectiveSpace.Cohomology.moduleFinite_twistCohomology_succ k m (-c) q
    let eTwIso := (F_q_rd ⋙ rsc).mapIso
      ⟨eTw.inv, eTw.hom, eTw.inv_hom_id, eTw.hom_inv_id⟩
    exact Module.Finite.equiv eTwIso.symm.toLinearEquiv
  exact @moduleFinite_of_isBilimit k _ (SheafOfModules.{u} P.ringCatSheaf)
    SheafOfModules.instCategory inferInstance (F_q_rd ⋙ rsc) hAdd r _ b_fin hb_fin
    hfin_term

private theorem serreFiniteness_proj_step {k : Type u} [Field k] (m q : ℕ)
    (ih_fin : ∀ (F : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).Modules)
        [F.IsCoherent],
        Module.Finite k ((ModuleCat.restrictScalars
          (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))).obj
          (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor _ ⊤).functor (q + 1)).obj F)))
    (F : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).Modules)
    [F.IsCoherent] :
    Module.Finite k ((ModuleCat.restrictScalars
      (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))).obj
      (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor _ ⊤).functor q).obj F)) := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k
  let P := AlgebraicGeometry.Proj 𝒮
  obtain ⟨c, r, b_fin, hb_fin, p, hp, eTw, hB_coh⟩ := exists_coherent_twist_bicone m F
  let F_sh : SheafOfModules.{u} P.ringCatSheaf := F
  let B_sh : SheafOfModules.{u} P.ringCatSheaf := b_fin.pt
  let p_sh : B_sh ⟶ F_sh := p
  have hF_coh : F.IsCoherent := inferInstance
  have _ : Stacks.SheafOfModules.IsCoherent F_sh :=
    ⟨hF_coh.isFiniteType, hF_coh.kernel_isFiniteType⟩
  have _ : Stacks.SheafOfModules.IsCoherent B_sh :=
    ⟨hB_coh.isFiniteType, hB_coh.kernel_isFiniteType⟩
  have hp_sh : @Epi (SheafOfModules.{u} P.ringCatSheaf) SheafOfModules.instCategory
      B_sh F_sh p_sh :=
    @Epi.mk (SheafOfModules.{u} P.ringCatSheaf) SheafOfModules.instCategory _ _ p_sh
      (fun {Z} g h hg => @Epi.left_cancellation P.Modules _ _ _ p hp Z g h hg)
  let S : ShortComplex (SheafOfModules.{u} P.ringCatSheaf) :=
    ShortComplex.mk (kernel.ι p_sh) p_sh (kernel.condition p_sh)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel p_sh
      mono_f := inferInstance
      epi_g := hp_sh }
  have hK_stacks := Stacks.SheafOfModules.isCoherent_kernel p_sh
  have _ : S.X₁.IsCoherent := ⟨hK_stacks.isFiniteType, hK_stacks.kernel_isFiniteType⟩
  let rsc := ModuleCat.restrictScalars (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))
  let sc : ShortComplex (ModuleCat (Stacks.Cohomology.CechSheaf.SectionRing
      (Stacks.ProjectiveSpace.Cohomology.projRingSheaf k (m + 1)) ⊤)) :=
    ((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).scδ₁ hS q)
  have hex : sc.Exact :=
    (Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).scδ₁_exact hS q
  have hfinX₁ : Module.Finite k (sc.map rsc).X₁ := by
    change Module.Finite k (rsc.obj
      (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).functor q).obj B_sh))
    rw [Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor_functor]
    change Module.Finite k (rsc.obj
      (((Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q).obj b_fin.pt))
    exact moduleFinite_rightDerived_twist_of_isBilimit m c q b_fin hb_fin eTw
  have hfinX₃ : Module.Finite k (sc.map rsc).X₃ := by
    change Module.Finite k (rsc.obj
      (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).functor (q + 1)).obj S.X₁))
    exact ih_fin S.X₁
  have _ : rsc.PreservesZeroMorphisms := inferInstance
  have hex_rsc : (sc.map rsc).Exact :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (sc.map rsc)).mpr
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact sc).mp hex)
  exact @moduleFinite_middle_of_exact k _ (sc.map rsc) hex_rsc hfinX₁ hfinX₃

private theorem isZero_of_isBilimit_functor {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D]
    (G : C ⥤ D) [G.Additive] {r : ℕ} {X : Fin r → C}
    (b : Bicone X) (hb : b.IsBilimit)
    (hX : ∀ i, IsZero (G.obj (X i))) : IsZero (G.obj b.pt) := by
  have hbilim := Limits.isBilimitOfPreserves G hb
  rw [IsZero.iff_id_eq_zero]
  refine hbilim.isLimit.hom_ext fun ⟨i⟩ => ?_
  exact (hX i).eq_of_tgt _ _

private theorem isZero_rightDerived_twist_of_isBilimit {k : Type u} [Field k] (m : ℕ)
    (c d : ℤ) (q : ℕ) (hdc : 0 ≤ d - c) (hqpos : 0 < q) {r : ℕ}
    (b_fin : Bicone (fun _ : Fin r =>
      (Stacks.Ample.tensorPowModule
        (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) 1)
        (-c) :
        (AlgebraicGeometry.Proj
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).Modules)))
    (hb_fin : b_fin.IsBilimit)
    (eTw : twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) (-c) ≅
      Stacks.Ample.tensorPowModule
        (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) 1) (-c)) :
    IsZero (((Stacks.Cohomology.sectionsFunctor
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k))
      ⊤).rightDerived q).obj
      ((Stacks.AlgebraicGeometry.ProjTwistFunctor.twistFunctor
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) d).obj b_fin.pt)) := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k
  let P := AlgebraicGeometry.Proj 𝒮
  let L_P : P.Modules := twistingSheaf 𝒮 1
  have _ : Stacks.SheafOfModules.IsInvertible (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj
      (Stacks.AlgebraicGeometry.ProjTwistFunctor.projRingSheaf 𝒮).property
      (twistingSheaf 𝒮 d) :=
    Stacks.PowerFamilyBridge.instIsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
      (twistingSheaf 𝒮 d)
  let T_d := Stacks.AlgebraicGeometry.ProjTwistFunctor.twistFunctor 𝒮 d
  have hTd_add : T_d.Additive := inferInstance
  let T_d_P : P.Modules ⥤ P.Modules := T_d
  let F_q_rd := (Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q
  have _ : F_q_rd.Additive := inferInstance
  have _ : T_d_P.Additive := hTd_add
  have hAdd_Td : (T_d_P ⋙ F_q_rd).Additive :=
    ⟨fun {_ _ f g} => by
      change F_q_rd.map (T_d_P.map (f + g)) = F_q_rd.map (T_d_P.map f) + F_q_rd.map (T_d_P.map g)
      rw [T_d_P.map_add]
      exact F_q_rd.map_add⟩
  refine @isZero_of_isBilimit_functor (SheafOfModules.{u} P.ringCatSheaf)
    (ModuleCat.{u} (P.ringCatSheaf.obj.obj (op ⊤)))
    SheafOfModules.instCategory inferInstance inferInstance inferInstance
    (T_d_P ⋙ F_q_rd) hAdd_Td r _ b_fin hb_fin fun _ => ?_
  dsimp only [F_q_rd, Stacks.Cohomology.sectionsFunctor]
  refine (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    P.ringCatSheaf ⊤ q _).mpr ?_
  let e₁ : T_d_P.obj (Stacks.Ample.tensorPowModule P L_P (-c)) ≅
      T_d_P.obj (twistingSheaf 𝒮 (-c)) :=
    T_d_P.mapIso ⟨eTw.inv, eTw.hom, eTw.inv_hom_id, eTw.hom_inv_id⟩
  let e2Sch := @asIso _ _ _ _ (twistMulHom (R := k) (m + 1) (-c) d) (isIso_twistMulHom _ _ _)
  let e₂ : T_d_P.obj (twistingSheaf 𝒮 (-c)) ≅ twistingSheaf 𝒮 (-c + d) :=
    ⟨e2Sch.hom, e2Sch.inv, e2Sch.hom_inv_id, e2Sch.inv_hom_id⟩
  let e₃ : twistingSheaf 𝒮 (-c + d) ≅ twistingSheaf 𝒮 (d - c) :=
    eqToIso (congrArg (twistingSheaf 𝒮) (by omega))
  refine ((Hfunctor P.ringCatSheaf ⊤ q).mapIso (e₁ ≪≫ e₂ ≪≫ e₃)).isZero_iff.mpr ?_
  exact isZero_Hgroup_twistingSheaf_nonneg m hdc hqpos

private theorem serreVanishing_proj_step {k : Type u} [Field k] (m q : ℕ) (hqpos : 0 < q)
    (ih_van : ∀ (F : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).Modules)
        [F.IsCoherent],
        ∃ m₀ : ℤ, ∀ d : ℤ, m₀ ≤ d →
          IsZero (Hgroup _ ⊤ (q + 1)
            (twistSheafOfModules (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) F d)))
    (F : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).Modules)
    [F.IsCoherent] :
    ∃ m₀ : ℤ, ∀ d : ℤ, m₀ ≤ d →
      IsZero (Hgroup _ ⊤ q
        (twistSheafOfModules (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) F d)) := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k
  let P := AlgebraicGeometry.Proj 𝒮
  obtain ⟨c, r, b_fin, hb_fin, p, hp, eTw, hB_coh⟩ := exists_coherent_twist_bicone m F
  have hF_coh : F.IsCoherent := inferInstance
  let R_proj := Stacks.AlgebraicGeometry.ProjTwistFunctor.projRingSheaf 𝒮
  let F_sh : SheafOfModules.{u} R_proj := F
  let B_sh : SheafOfModules.{u} R_proj := b_fin.pt
  let p_sh : B_sh ⟶ F_sh := p
  have _ : Stacks.SheafOfModules.IsCoherent F_sh :=
    ⟨hF_coh.isFiniteType, hF_coh.kernel_isFiniteType⟩
  have _ : Stacks.SheafOfModules.IsCoherent B_sh :=
    ⟨hB_coh.isFiniteType, hB_coh.kernel_isFiniteType⟩
  have hp_sh : @Epi (SheafOfModules.{u} R_proj) SheafOfModules.instCategory
      B_sh F_sh p_sh :=
    @Epi.mk (SheafOfModules.{u} R_proj) SheafOfModules.instCategory _ _ p_sh
      (fun {Z} g h hg => @Epi.left_cancellation P.Modules _ _ _ p hp Z g h hg)
  let S : ShortComplex (SheafOfModules.{u} R_proj) :=
    ShortComplex.mk (kernel.ι p_sh) p_sh (kernel.condition p_sh)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel p_sh
      mono_f := inferInstance
      epi_g := hp_sh }
  have hK_stacks := Stacks.SheafOfModules.isCoherent_kernel p_sh
  let K_mod : P.Modules := S.X₁
  have hK_coh : K_mod.IsCoherent := ⟨hK_stacks.isFiniteType, hK_stacks.kernel_isFiniteType⟩
  obtain ⟨m₁, hm₁⟩ := @ih_van K_mod hK_coh
  refine ⟨max m₁ c, fun d hd => ?_⟩
  have hdm₁ : m₁ ≤ d := (le_max_left m₁ c).trans hd
  have hdc : 0 ≤ d - c := by
    have := (le_max_right m₁ c).trans hd
    omega
  have _ : Stacks.SheafOfModules.IsInvertible (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj
      (Stacks.AlgebraicGeometry.ProjTwistFunctor.projRingSheaf 𝒮).property
      (twistingSheaf 𝒮 d) :=
    Stacks.PowerFamilyBridge.instIsInvertible P.toRingedSpace.presheaf P.ringCatSheaf.2
      (twistingSheaf 𝒮 d)
  have _ : (Stacks.AlgebraicGeometry.ProjTwistFunctor.twistFunctor 𝒮 d).IsEquivalence :=
    Stacks.AlgebraicGeometry.ProjTwistFunctor.isEquivalence_twistFunctor 𝒮 d
  let T_d := Stacks.AlgebraicGeometry.ProjTwistFunctor.twistFunctor 𝒮 d
  have hTd_add : T_d.Additive := inferInstance
  have hTd_pz : T_d.PreservesZeroMorphisms := inferInstance
  let T_d_P : P.Modules ⥤ P.Modules := T_d
  have hSd : (S.map T_d).ShortExact :=
    Stacks.AlgebraicGeometry.ProjTwistFunctor.shortExact_map_twistFunctor 𝒮 d hS
  let S_d_P : ShortComplex P.Modules :=
    ShortComplex.mk (T_d.map (S.f)) (T_d.map (S.g)) (S.map T_d).zero
  have hSd_P : S_d_P.ShortExact := hSd
  have hzK : IsZero (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).functor
      (q + 1)).obj S_d_P.X₁) := by
    rw [Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor_functor]
    exact (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
      P.ringCatSheaf ⊤ (q + 1) _).mpr (hm₁ d hdm₁)
  have hzE : IsZero (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).functor q).obj
      S_d_P.X₂) := by
    rw [Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor_functor]
    change IsZero (((Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q).obj
      ((Stacks.AlgebraicGeometry.ProjTwistFunctor.twistFunctor 𝒮 d).obj b_fin.pt))
    exact isZero_rightDerived_twist_of_isBilimit m c d q hdc hqpos b_fin hb_fin eTw
  have hex := ((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).exact_δ₁ hSd_P q)
  have hzero : IsZero (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).functor q).obj
      S_d_P.X₃) :=
    hex.isZero_of_both_isZero hzE hzK
  rw [Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor_functor] at hzero
  exact (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
    P.ringCatSheaf ⊤ q _).mp hzero

private theorem serreFiniteness_and_vanishing_proj {k : Type u} [Field k] (m : ℕ) :
    ∀ k_rem : ℕ, ∀ q : ℕ, m + 2 - k_rem ≤ q →
      (∀ (F : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k)).Modules)
          [F.IsCoherent],
          Module.Finite k ((ModuleCat.restrictScalars
            (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))).obj
            (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor _ ⊤).functor q).obj F))) ∧
        (0 < q → ∀ (F : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule
            (Fin (m + 1 + 1)) k)).Modules) [F.IsCoherent],
            ∃ m₀ : ℤ, ∀ d : ℤ, m₀ ≤ d →
              IsZero (Hgroup _ ⊤ q
                (twistSheafOfModules (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k) F d))) := by
  let 𝒮 := MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) k
  let P := AlgebraicGeometry.Proj 𝒮
  intro k_rem
  induction k_rem with
  | zero =>
    intro q hq
    have hgt : m + 1 < q := by omega
    refine ⟨fun F _ => ?_, fun _ F _ => ⟨0, fun d _ => ?_⟩⟩
    · have _ : F.IsQuasicoherent :=
        (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
      have hz : IsZero (Hgroup P.ringCatSheaf ⊤ q F) :=
        Stacks.ProjectiveCohomology.isZero_Hgroup_proj_of_lt k (m + 1) F q hgt
      have hz_rd := (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
        P.ringCatSheaf ⊤ q F).mpr hz
      rw [← Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor_functor] at hz_rd
      have hsub_rd : Subsingleton
          (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).functor q).obj F) :=
        ModuleCat.isZero_iff_subsingleton.mp hz_rd
      have hsub : Subsingleton ((ModuleCat.restrictScalars
          (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (m + 1))).obj
          (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).functor q).obj F)) :=
        hsub_rd
      exact ⟨⟨(∅ : Finset _), top_unique fun x _ => by
        rw [hsub.elim x 0]
        exact zero_mem _⟩⟩
    · have hFqc : F.IsQuasicoherent :=
        (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
      have hTwQc : (twistingSheaf 𝒮 d : P.Modules).IsQuasicoherent :=
        Stacks.SheafOfModules.Scheme.isQuasicoherent_of_isInvertible P (twistingSheaf 𝒮 d)
      have hqc_tw : (twistSheafOfModules 𝒮 F d).IsQuasicoherent :=
        @AlgebraicGeometry.tensorSheaf_isQuasicoherent P.toRingedSpace F
          (twistingSheaf 𝒮 d : P.Modules) hFqc hTwQc
      exact @Stacks.ProjectiveCohomology.isZero_Hgroup_proj_of_lt k _ (m + 1)
        (twistSheafOfModules 𝒮 F d) hqc_tw q hgt
  | succ k_rem ih =>
    intro q hq
    by_cases hq_prev : m + 2 - k_rem ≤ q
    · exact ih q hq_prev
    · have hq1 : m + 2 - k_rem ≤ q + 1 := by omega
      have ih1 := ih (q + 1) hq1
      exact ⟨fun F _ => serreFiniteness_proj_step m q ih1.1 F,
        fun hqpos F _ => serreVanishing_proj_step m q hqpos (ih1.2 (by omega)) F⟩

/-- For `h : X ⟶ Spec (.of R)` and `G : X.Modules`, the `R`-module structure on `Γ(G, ⊤)`
induced along `R ≅ Γ(Spec R, ⊤) → Γ(X, ⊤)`. -/
@[instance_reducible]
def baseGlobalModule {R : Type u} [CommRing R] {X : Scheme.{u}}
    (h : X ⟶ Spec (.of R)) (G : X.Modules) : Module R Γ(G, ⊤) :=
  Module.compHom _ (((Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop).hom)

/-- Every coherent module on `D` has finite-dimensional global sections over `k`. -/
theorem coherent_finiteDim_globalSections {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str)
    (G : D.toScheme.Modules) [G.IsCoherent] :
    let _ := baseGlobalModule D.str G
    FiniteDimensional k Γ(G, ⊤) := by
  let _ := baseGlobalModule D.str G
  let ι := projEmbed D hproj
  let P := projAmbient D hproj
  have _ : IsLocallyNoetherian P := isLocallyNoetherian_proj_polyGrading k (projEmbedDimSucc D hproj + 1)
  have _ : ((Scheme.Modules.pushforward ι).obj G).IsCoherent :=
    Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite
      ι G
  let rsc := ModuleCat.restrictScalars
    (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (projEmbedDimSucc D hproj + 1))
  have hfin_rd : Module.Finite k (rsc.obj
      (((Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor P ⊤).functor 0).obj
        ((Scheme.Modules.pushforward ι).obj G))) :=
    (serreFiniteness_and_vanishing_proj (k := k) (projEmbedDimSucc D hproj)
      (projEmbedDimSucc D hproj + 2) 0 (by omega)).1 ((Scheme.Modules.pushforward ι).obj G)
  rw [Stacks.AmpleCohomologicalCriterion.sectionsDeltaFunctor_functor] at hfin_rd
  let e0 := rsc.mapIso
    ((Functor.rightDerivedZeroIsoSelf (SheafOfModules.evaluation P.ringCatSheaf (op ⊤))).app
      ((Scheme.Modules.pushforward ι).obj G))
  have _ : Module.Finite k (rsc.obj
      ((SheafOfModules.evaluation P.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pushforward ι).obj G))) :=
    Module.Finite.equiv e0.toLinearEquiv
  let eSec : Γ(G, ⊤) ≃ₗ[k] rsc.obj
      ((SheafOfModules.evaluation P.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pushforward ι).obj G)) :=
    { toFun := fun s => s
      invFun := fun s => s
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r s => by
        have hring : (ι.appTop).hom
            (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (projEmbedDimSucc D hproj + 1) r) =
            ((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appTop).hom r := by
          change ((Scheme.ΓSpecIso (.of k)).inv ≫
            (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k
              (projEmbedDimSucc D hproj + 1)).appTop ≫ ι.appTop).hom r = _
          rw [← Scheme.Hom.comp_appTop, projEmbed_comp_projToSpecCoeff]
        change (((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appTop).hom r) • s =
          (ι.appTop).hom
            (Stacks.ProjectiveSpace.Cohomology.coeffScalar k (projEmbedDimSucc D hproj + 1) r) • s
        rw [hring] }
  exact Module.Finite.equiv eSec.symm

/-- Every twist `twistBase D hproj m` on `D` is coherent. -/
theorem isCoherent_twistBase {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str) (m : ℤ) :
    (twistBase D hproj m).IsCoherent := by
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  exact isCoherent_of_isInvertible (twistBase D hproj m)

/-- **Serre vanishing on `D`**: for every coherent module `G` on `D`, `H¹(D, G(m)) = 0` for
`m ≫ 0`. -/
theorem coherent_serreVanishing_H1 {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str)
    (G : D.toScheme.Modules) [G.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
        (schemeTensor G (twistBase D hproj m))) := by
  let ι := projEmbed D hproj
  let P := projAmbient D hproj
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  have _ : IsLocallyNoetherian P := isLocallyNoetherian_proj_polyGrading k (projEmbedDimSucc D hproj + 1)
  have hGqc : G.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G).1
  have _ : ((Scheme.Modules.pushforward ι).obj G).IsCoherent :=
    Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite
      ι G
  obtain ⟨m₀, hm₀⟩ := (serreFiniteness_and_vanishing_proj (k := k) (projEmbedDimSucc D hproj)
    (projEmbedDimSucc D hproj + 2) 1 (by omega)).2 (by omega) ((Scheme.Modules.pushforward ι).obj G)
  refine ⟨m₀, fun m hm => ?_⟩
  have _ : (twistBase D hproj m).IsCoherent := isCoherent_twistBase D hproj m
  have hTwQc : (twistBase D hproj m).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
      (twistBase D hproj m)).1
  have hqc : (schemeTensor G (twistBase D hproj m)).IsQuasicoherent :=
    @AlgebraicGeometry.tensorSheaf_isQuasicoherent D.toScheme.toRingedSpace G
      (twistBase D hproj m) hGqc hTwQc
  have haff := ((Stacks.AffineCohomologyResolution.cohomologyPushforwardIso ι 1).app
    ⟨schemeTensor G (twistBase D hproj m), hqc⟩)
  refine IsZero.of_iso ?_ haff
  let eProj := (closedImmersion_projectionFormula ι G (twistingSheaf _ m)).symm
  exact IsZero.of_iso (hm₀ m hm)
    ((Hfunctor P.ringCatSheaf ⊤ 1).mapIso ⟨eProj.hom, eProj.inv, eProj.hom_inv_id, eProj.inv_hom_id⟩)

private theorem epiBiproductTwistOfIsCoherent {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str)
    (M : D.toScheme.Modules) [M.IsCoherent] (nMin : ℤ) :
    ∃ (m : ℤ) (r : ℕ) (p : (biproduct fun _ : Fin r => twistBase D hproj (-m)) ⟶ M),
      nMin ≤ m ∧ Epi p := by
  have _ : IsProper D.str := D.proper
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  obtain ⟨hMqc, hMft⟩ :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M
  obtain ⟨n₀, hn₀⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple
    (twistBase D hproj 1) (isAmple_twistBase_one D hproj) M hMqc hMft
  let m : ℤ := max n₀ nMin
  obtain ⟨σ, hfin⟩ := hn₀ m (le_max_left n₀ nMin)
  have _ : Finite σ.I := hfin
  let _ := Stacks.SheafInternalHom.schemeMonoidalCategory D.toScheme
  obtain ⟨b, hb, p₀, hp₀, -⟩ :=
    Stacks.AmpleGlobalGeneration.exists_epi_biproduct_of_epi_free
      (twistBase D hproj 1) m M σ.π σ.epi
  obtain ⟨r, ⟨eI⟩⟩ := Finite.exists_equiv_fin σ.I
  let b' := b.whisker eI.symm
  have hb' : b'.IsBilimit := (b.whiskerIsBilimitIff eI.symm).symm hb
  let e1 : (biproduct fun _ : Fin r =>
      Stacks.Ample.tensorPowModule D.toScheme (twistBase D hproj 1) (-m)) ≅ b.pt :=
    Limits.IsLimit.conePointUniqueUpToIso (biproduct.isLimit _) hb'.isLimit
  let e2 : (biproduct fun _ : Fin r => twistBase D hproj (-m)) ≅
      (biproduct fun _ : Fin r =>
        Stacks.Ample.tensorPowModule D.toScheme (twistBase D hproj 1) (-m)) :=
    biproduct.mapIso fun _ => (tensorPowModule_twistBase_iso D hproj (-m)).symm
  have _ : Epi p₀ := hp₀
  exact ⟨m, r, e2.hom ≫ e1.hom ≫ p₀, le_max_right n₀ nMin, inferInstance⟩

/-- **Compatible finite twist presentation with `H¹`-vanishing on `D`**: every coherent module
`G` on `D` sits in an exact sequence `(⨁ _ : Fin r₂, 𝒪_D(-m₂)) → (⨁ _ : Fin r₁, 𝒪_D(-m₁)) ↠ G`
with `0 ≤ m₁ ≤ m₂`, factoring via an epimorphism `p₂ : ⨁ 𝒪_D(-m₂) ↠ kernel M₀`, such that
`H¹(D, G(m₁)) = 0`, `H¹(D, (kernel M₀)(m₂)) = 0`, and `H¹(D, 𝒪_D(m₂ - m₁)) = 0`. -/
theorem exists_finiteTwistPresentation_with_vanishing {k : Type u} [Field k] (D : SmoothCurve k)
    (hproj : Stacks.HProjective.IsHProjective D.str)
    (G : D.toScheme.Modules) [G.IsCoherent] :
    ∃ (m₁ m₂ : ℤ) (r₁ r₂ : ℕ), 0 ≤ m₁ ∧ m₁ ≤ m₂ ∧
      ∃ (M₀ : (biproduct fun _ : Fin r₁ => twistBase D hproj (-m₁)) ⟶ G)
        (p₂ : (biproduct fun _ : Fin r₂ => twistBase D hproj (-m₂)) ⟶ kernel M₀),
        Epi M₀ ∧ Epi p₂ ∧
        IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
          (schemeTensor G (twistBase D hproj m₁))) ∧
        IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
          (schemeTensor (kernel M₀) (twistBase D hproj m₂))) ∧
        IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
          (twistBase D hproj (m₂ - m₁))) := by
  have _ : IsProper D.str := D.proper
  have _ : IsLocallyNoetherian D.toScheme := LocallyOfFiniteType.isLocallyNoetherian D.str
  obtain ⟨h₁, hh₁⟩ := coherent_serreVanishing_H1 D hproj G
  obtain ⟨m₁, r₁, M₀, hm₁_lb, hM₀_epi⟩ := epiBiproductTwistOfIsCoherent D hproj G (max 0 h₁)
  have hm₁_0 : 0 ≤ m₁ := (le_max_left 0 h₁).trans hm₁_lb
  have hm₁_h : h₁ ≤ m₁ := (le_max_right 0 h₁).trans hm₁_lb
  have hzG : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      (schemeTensor G (twistBase D hproj m₁))) := hh₁ m₁ hm₁_h
  have _ : (twistBase D hproj (-m₁)).IsCoherent := isCoherent_twistBase D hproj (-m₁)
  have _ : (biproduct fun _ : Fin r₁ => twistBase D hproj (-m₁)).IsCoherent :=
    isCoherent_biproduct_fin (twistBase D hproj (-m₁))
  have _ : (kernel M₀).IsCoherent := by
    let B₁_mod : D.toScheme.Modules := biproduct fun _ : Fin r₁ => twistBase D hproj (-m₁)
    have hB₁_coh : B₁_mod.IsCoherent := inferInstance
    have _ : Stacks.SheafOfModules.IsCoherent (B₁_mod : SheafOfModules.{u} D.toScheme.ringCatSheaf) :=
      ⟨hB₁_coh.isFiniteType, hB₁_coh.kernel_isFiniteType⟩
    have hG_coh : G.IsCoherent := inferInstance
    have _ : Stacks.SheafOfModules.IsCoherent (G : SheafOfModules.{u} D.toScheme.ringCatSheaf) :=
      ⟨hG_coh.isFiniteType, hG_coh.kernel_isFiniteType⟩
    have hK_stacks := Stacks.SheafOfModules.isCoherent_kernel (φ := M₀)
    exact ⟨hK_stacks.isFiniteType, hK_stacks.kernel_isFiniteType⟩
  obtain ⟨h₂, hh₂⟩ := coherent_serreVanishing_H1 D hproj (kernel M₀)
  obtain ⟨h₃, hh₃⟩ := coherent_serreVanishing_H1 D hproj (twistBase D hproj (-m₁))
  obtain ⟨m₂, r₂, p₂, hm₂_lb, hp₂_epi⟩ :=
    epiBiproductTwistOfIsCoherent D hproj (kernel M₀) (max m₁ (max h₂ h₃))
  have hm₁₂ : m₁ ≤ m₂ := (le_max_left m₁ _).trans hm₂_lb
  have hm₂_2 : h₂ ≤ m₂ := ((le_max_left h₂ h₃).trans (le_max_right m₁ _)).trans hm₂_lb
  have hm₂_3 : h₃ ≤ m₂ := ((le_max_right h₂ h₃).trans (le_max_right m₁ _)).trans hm₂_lb
  have hzK : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      (schemeTensor (kernel M₀) (twistBase D hproj m₂))) := hh₂ m₂ hm₂_2
  have hzT : IsZero (Hgroup D.toScheme.ringCatSheaf ⊤ 1
      (twistBase D hproj (m₂ - m₁))) := by
    let eT : schemeTensor (twistBase D hproj (-m₁)) (twistBase D hproj m₂) ≅
        twistBase D hproj (m₂ - m₁) :=
      twistBaseTensorIso D hproj (-m₁) m₂ ≪≫
        eqToIso (congrArg (twistBase D hproj) (show -m₁ + m₂ = m₂ - m₁ by omega))
    exact IsZero.of_iso (hh₃ m₂ hm₂_3)
      ((Hfunctor D.toScheme.ringCatSheaf ⊤ 1).mapIso
        ⟨eT.hom, eT.inv, eT.hom_inv_id, eT.inv_hom_id⟩).symm
  exact ⟨m₁, m₂, r₁, r₂, hm₁_0, hm₁₂, M₀, p₂, hM₀_epi, hp₂_epi, hzG, hzK, hzT⟩

theorem bijective_tensorRingEquivTensorBase
    {A B A₀ B₀ M : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing A₀] [CommRing B₀] [Algebra A₀ B₀]
    [AddCommGroup M] (modAM : Module A M) (modA₀M : Module A₀ M)
    (eA : A ≃+* A₀) (eB : B ≃+* B₀)
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A₀ B₀ (eA a))
    (hact : ∀ (a : A) (m : M),
      @SMul.smul A M modAM.toSMul a m =
        @SMul.smul A₀ M modA₀M.toSMul (eA a) m) :
    let _ := modAM
    let _ := modA₀M
    ∃ g : (B ⊗[A] M) →+ (B₀ ⊗[A₀] M),
      Function.Bijective g ∧ ∀ (b : B) (m : M), g (b ⊗ₜ[A] m) = (eB b) ⊗ₜ[A₀] m := by
  let _ := modAM
  let _ := modA₀M
  let _ : Algebra A A₀ := eA.toRingHom.toAlgebra
  let fwdBil : B →ₗ[A] M →ₗ[A] RestrictScalars A A₀ (B₀ ⊗[A₀] M) :=
    { toFun := fun b =>
        { toFun := fun m => (RestrictScalars.addEquiv A A₀ (B₀ ⊗[A₀] M)).symm ((eB b) ⊗ₜ[A₀] m)
          map_add' := fun m₁ m₂ => by
            rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun a m => by
            change _ = a • ((RestrictScalars.addEquiv A A₀ (B₀ ⊗[A₀] M)).symm _)
            have hact_eq : a • m = (eA a) • m := hact a m
            rw [hact_eq, TensorProduct.tmul_smul]
            exact RestrictScalars.addEquiv_symm_map_algebraMap_smul A A₀ (B₀ ⊗[A₀] M) a
              ((eB b) ⊗ₜ[A₀] m) }
      map_add' := fun b₁ b₂ => by
        ext m
        simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun a b => by
        ext m
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        change (RestrictScalars.addEquiv A A₀ (B₀ ⊗[A₀] M)).symm
            ((eB (a • b)) ⊗ₜ[A₀] m) =
          a • (RestrictScalars.addEquiv A A₀ (B₀ ⊗[A₀] M)).symm ((eB b) ⊗ₜ[A₀] m)
        rw [Algebra.smul_def, map_mul, hcomm, ← Algebra.smul_def, ← TensorProduct.smul_tmul']
        exact RestrictScalars.addEquiv_symm_map_algebraMap_smul A A₀ (B₀ ⊗[A₀] M) a
          ((eB b) ⊗ₜ[A₀] m) }
  let fwd : (B ⊗[A] M) →+ (B₀ ⊗[A₀] M) :=
    (RestrictScalars.addEquiv A A₀ (B₀ ⊗[A₀] M)).toAddMonoidHom.comp
      (TensorProduct.lift fwdBil).toAddMonoidHom
  let _ : Algebra A₀ A := eA.symm.toRingHom.toAlgebra
  have hcomm' : ∀ a₀ : A₀, eB.symm (algebraMap A₀ B₀ a₀) = algebraMap A B (eA.symm a₀) := by
    intro a₀
    apply eB.injective
    rw [eB.apply_symm_apply, hcomm, eA.apply_symm_apply]
  have hact' : ∀ (a₀ : A₀) (m : M), a₀ • m = (eA.symm a₀) • m := fun a₀ m => by
    have ha := hact (eA.symm a₀) m
    rw [eA.apply_symm_apply] at ha
    exact ha.symm
  let bwdBil : B₀ →ₗ[A₀] M →ₗ[A₀] RestrictScalars A₀ A (B ⊗[A] M) :=
    { toFun := fun b₀ =>
        { toFun := fun m =>
            (RestrictScalars.addEquiv A₀ A (B ⊗[A] M)).symm ((eB.symm b₀) ⊗ₜ[A] m)
          map_add' := fun m₁ m₂ => by
            rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun a₀ m => by
            change _ = a₀ • ((RestrictScalars.addEquiv A₀ A (B ⊗[A] M)).symm _)
            rw [hact' a₀ m, TensorProduct.tmul_smul]
            exact RestrictScalars.addEquiv_symm_map_algebraMap_smul A₀ A (B ⊗[A] M) a₀
              ((eB.symm b₀) ⊗ₜ[A] m) }
      map_add' := fun b₁ b₂ => by
        ext m
        simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun a₀ b₀ => by
        ext m
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        change (RestrictScalars.addEquiv A₀ A (B ⊗[A] M)).symm
            ((eB.symm (a₀ • b₀)) ⊗ₜ[A] m) =
          a₀ • (RestrictScalars.addEquiv A₀ A (B ⊗[A] M)).symm ((eB.symm b₀) ⊗ₜ[A] m)
        rw [Algebra.smul_def, map_mul, hcomm', ← Algebra.smul_def, ← TensorProduct.smul_tmul']
        exact RestrictScalars.addEquiv_symm_map_algebraMap_smul A₀ A (B ⊗[A] M) a₀
          ((eB.symm b₀) ⊗ₜ[A] m) }
  let bwd : (B₀ ⊗[A₀] M) →+ (B ⊗[A] M) :=
    (RestrictScalars.addEquiv A₀ A (B ⊗[A] M)).toAddMonoidHom.comp
      (TensorProduct.lift bwdBil).toAddMonoidHom
  refine ⟨fwd, ⟨fun x y hxy => ?_, fun z => ⟨bwd z, ?_⟩⟩, fun b m => rfl⟩
  · have hinv : ∀ u : B ⊗[A] M, bwd (fwd u) = u := fun u => by
      induction u using TensorProduct.inductionOn with
      | tmul b m =>
        change (eB.symm (eB b)) ⊗ₜ[A] m = b ⊗ₜ[A] m
        rw [eB.symm_apply_apply]
      | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
    calc x = bwd (fwd x) := (hinv x).symm
      _ = bwd (fwd y) := congrArg bwd hxy
      _ = y := hinv y
  · induction z using TensorProduct.inductionOn with
    | tmul b₀ m =>
      change (eB (eB.symm b₀)) ⊗ₜ[A₀] m = b₀ ⊗ₜ[A₀] m
      rw [eB.apply_symm_apply]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]

theorem appLE_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    (f.appLE ⊤ ⊤ e : Γ(Y, ⊤) ⟶ Γ(X, ⊤)) = f.appTop :=
  Scheme.Hom.appLE_eq_app f

/-- **Flat base change of global sections on a `SmoothCurve k`**: for any `k`-algebra `R` and any
cartesian square `Y —p→ D`, `k' : Y ⟶ Spec R`, `H : IsPullback p k' D.str (Spec.map (algebraMap k R))`,
the canonical map `R ⊗[k] Γ(G, ⊤) → Γ(p^* G, ⊤)` is an `R`-linear isomorphism for every
quasi-coherent `𝒪_D`-module `G`. -/
def baseChangeGlobalSectionsEquiv {k : Type u} [Field k] (D : SmoothCurve k)
    {R : Type u} [CommRing R] [Algebra k R]
    {Y : Scheme.{u}} {p : Y ⟶ D.toScheme} {k' : Y ⟶ Spec (.of R)}
    (H : IsPullback p k' D.str (Spec.map (CommRingCat.ofHom (algebraMap k R))))
    (G : D.toScheme.Modules) [G.IsQuasicoherent] :
    let _ := baseGlobalModule D.str G
    let _ := baseGlobalModule k' ((Scheme.Modules.pullback p).obj G)
    (R ⊗[k] Γ(G, ⊤)) ≃ₗ[R] Γ((Scheme.Modules.pullback p).obj G, ⊤) := by
  let _ := baseGlobalModule D.str G
  let _ := baseGlobalModule k' ((Scheme.Modules.pullback p).obj G)
  let _ : Module k Γ((Scheme.Modules.pullback p).obj G, ⊤) :=
    Module.compHom _ (((Scheme.ΓSpecIso (.of R)).inv ≫ k'.appTop).hom.comp (algebraMap k R))
  have _ : IsScalarTower k R Γ((Scheme.Modules.pullback p).obj G, ⊤) :=
    ⟨fun r b y => by
      rw [Algebra.smul_def]
      change (((Scheme.ΓSpecIso (.of R)).inv ≫ k'.appTop).hom (algebraMap k R r * b)) • y =
        (((Scheme.ΓSpecIso (.of R)).inv ≫ k'.appTop).hom (algebraMap k R r)) •
          ((((Scheme.ΓSpecIso (.of R)).inv ≫ k'.appTop).hom b) • y)
      rw [map_mul, mul_smul]⟩
  let q : Spec (.of R) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have hcomm_app : ∀ r : k, (p.appTop).hom (((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appTop).hom r) =
      (((Scheme.ΓSpecIso (.of R)).inv ≫ k'.appTop).hom (algebraMap k R r)) := by
    intro r
    have hnat : CommRingCat.ofHom (algebraMap k R) ≫ (Scheme.ΓSpecIso (.of R)).inv =
        (Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop :=
      Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))
    have hpb_app : D.str.appTop ≫ p.appTop = q.appTop ≫ k'.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, H.w]
    change (((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appTop ≫ p.appTop).hom r) =
      (((CommRingCat.ofHom (algebraMap k R) ≫ (Scheme.ΓSpecIso (.of R)).inv) ≫
        k'.appTop).hom r)
    rw [hpb_app, hnat, Category.assoc]
  let pbTop := Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom p G ⊤ ⊤
    (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top p ⊤)
  let ρ₀ : Γ(G, ⊤) →ₗ[k] Γ((Scheme.Modules.pullback p).obj G, ⊤) :=
    { toFun := pbTop
      map_add' := pbTop.map_add
      map_smul' := fun r a => by
        change pbTop ((((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appTop).hom r) • a) =
          (((Scheme.ΓSpecIso (.of R)).inv ≫ k'.appTop).hom (algebraMap k R r)) • pbTop a
        dsimp only [pbTop]
        rw [Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom_apply,
          ← Stacks.AlgebraicGeometry.SectionsBaseChange.map_pullbackUnitSections,
          Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackUnitSections_smul,
          Scheme.Modules.map_smul,
          Stacks.AlgebraicGeometry.SectionsBaseChange.map_pullbackUnitSections,
          ← Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom_apply]
        have happ : (Y.presheaf.map (homOfLE
            (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top p ⊤)).op).hom
            ((p.app ⊤).hom (((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appTop).hom r)) =
          (p.appTop).hom (((Scheme.ΓSpecIso (.of k)).inv ≫ D.str.appTop).hom r) := by
          change (p.appLE ⊤ (p ⁻¹ᵁ ⊤) le_rfl).hom _ = (p.app ⊤).hom _
          rw [Scheme.Hom.appLE_eq_app]
        rw [happ, hcomm_app r] }
  have hbij : Function.Bijective (ρ₀.liftBaseChange R) := by
    have _ : IsProper D.str := D.proper
    have _ : CompactSpace D.toScheme := QuasiCompact.compactSpace_of_compactSpace D.str
    have _ : QuasiSeparatedSpace D.toScheme :=
      AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated D.str
    have _ : Module.Free k R := Module.Free.of_divisionRing k R
    have _ : Module.Flat k R := Module.Flat.of_free
    have _ : Flat q :=
      AlgebraicGeometry.Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    obtain ⟨e, he⟩ :=
      Stacks.AlgebraicGeometry.SectionsBaseChange.exists_linearEquiv_sections_baseChange H G
    let eA : k ≃+* Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    let eB : R ≃+* Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
    let _ := Stacks.AlgebraicGeometry.SectionsBaseChange.baseAlgebra q
    have hcomm_e : ∀ a : k, eB (algebraMap k R a) =
        @algebraMap Γ(Spec (.of k), ⊤) Γ(Spec (.of R), ⊤) _ _
          (Stacks.AlgebraicGeometry.SectionsBaseChange.baseAlgebra q) (eA a) := by
      intro a
      change ((CommRingCat.ofHom (algebraMap k R) ≫ (Scheme.ΓSpecIso (.of R)).inv).hom a) =
        ((q.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top q ⊤)).hom
          ((Scheme.ΓSpecIso (.of k)).inv.hom a))
      rw [Scheme.ΓSpecIso_inv_naturality]
      change (q.app ⊤).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) =
        (q.appLE ⊤ (q ⁻¹ᵁ ⊤) le_rfl).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)
      rw [Scheme.Hom.appLE_eq_app]
    have hact : ∀ (a : k) (m : Γ(G, ⊤)),
        @SMul.smul k Γ(G, ⊤) (baseGlobalModule D.str G).toSMul a m =
          @SMul.smul Γ(Spec (.of k), ⊤) Γ(G, ⊤)
            (Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule D.str G ⊤).toSMul
            (eA a) m := by
      intro a m
      exact congrArg (fun φ : Γ(Spec (.of k), ⊤) ⟶ Γ(D.toScheme, ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) • m)
        (appLE_top_eq_appTop D.str
          (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top D.str ⊤)).symm
    obtain ⟨g, hg_bij, hg_tmul⟩ := bijective_tensorRingEquivTensorBase
      (baseGlobalModule D.str G) (Stacks.AlgebraicGeometry.SectionsBaseChange.baseModule D.str G ⊤)
      eA eB hcomm_e hact
    refine Stacks.FlatSectionsDescent.bijective_liftBaseChange_of_tmul ρ₀
      (e.toAddMonoidHom.comp g) (e.bijective.comp hg_bij) fun b m => ?_
    change e (g (b ⊗ₜ[k] m)) = b • ρ₀ m
    rw [hg_tmul, he]
    exact congrArg (fun φ : Γ(Spec (.of R), ⊤) ⟶ Γ(Y, ⊤) =>
      φ.hom ((Scheme.ΓSpecIso (.of R)).inv.hom b) • pbTop m)
      (appLE_top_eq_appTop k'
        (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top k' ⊤))
  exact LinearEquiv.ofBijective (ρ₀.liftBaseChange R) hbij

/-- Normalization of `baseChangeGlobalSectionsEquiv` on pure tensors. -/
theorem baseChangeGlobalSectionsEquiv_tmul {k : Type u} [Field k] (D : SmoothCurve k)
    {R : Type u} [CommRing R] [Algebra k R]
    {Y : Scheme.{u}} {p : Y ⟶ D.toScheme} {k' : Y ⟶ Spec (.of R)}
    (H : IsPullback p k' D.str (Spec.map (CommRingCat.ofHom (algebraMap k R))))
    (G : D.toScheme.Modules) [G.IsQuasicoherent] (b : R) (s : Γ(G, ⊤)) :
    let _ := baseGlobalModule D.str G
    let _ := baseGlobalModule k' ((Scheme.Modules.pullback p).obj G)
    baseChangeGlobalSectionsEquiv D H G (b ⊗ₜ[k] s) =
      b • Stacks.AlgebraicGeometry.SectionsBaseChange.pullbackSectionsHom p G ⊤ ⊤
        (Stacks.AlgebraicGeometry.SectionsBaseChange.le_preimage_top p ⊤) s :=
  rfl

end SerreVanishingCurve

end SimplyBranched.Deformation
