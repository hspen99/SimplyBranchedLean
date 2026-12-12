/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Deformation.FormalAlgInverseHom
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.OrzechProperty
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankFromBasis
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
public import StacksFrontier.AlgebraicGeometry.StalkFiniteType.FinitePresentation

/-!
# Stalk/global freeness spreading and dual naturality

This module establishes:

* `exists_open_restrict_free_of_stalk_basis`: on a locally Noetherian scheme, a coherent
  quasi-coherent module `M` whose stalk at `z` is free of rank `r` is trivial of rank `r` on an
  open neighborhood of `z` (via `exists_basis_localizedModule_powers` and
  `tilde_restrict_basicOpen_fixed_free_iff`).
* `isFiniteLocallyFreeOfRank_of_forall_pullback`: if a coherent quasi-coherent module `M` on
  `D_∞ := constCurve D (PowerSeries k)` pulls back along every `powerSeriesToTruncImm D n` to a
  finite locally free sheaf of rank `r`, then `M` is finite locally free of rank `r` on `D_∞`
  (Nakayama + Orzech + Krull intersection on closed-fiber stalks + `IsClosedMap str`).
* `epi_of_pullback_powerSeriesAug_epi`: Nakayama + closedness surjectivity criterion for
  morphisms of coherent modules on `D_∞` from surjectivity modulo `(t)`.
* `curryToDual_comp_left`, `curryToDual_comp_dualMapMod`, `pullbackDualHom_naturality`,
  `pullbackDualHom_congr`, and `toDoubleDualMod_naturality`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct ZeroObject

universe u

namespace SimplyBranched.Deformation

section StalkToOpenAndClosedSpread

/-- Base-changing a finite-rank linear equivalence `M ≃ₗ[A] (Fin r → A)` along `Algebra A B`
yields `(B ⊗[A] M) ≃ₗ[B] (Fin r → B)`. -/
theorem baseChange_equiv_fin_of_equiv_fin {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {M : Type u} [AddCommGroup M] [Module A M] (r : ℕ) (e : M ≃ₗ[A] (Fin r → A)) :
    Nonempty ((B ⊗[A] M) ≃ₗ[B] (Fin r → B)) :=
  ⟨((Module.Basis.ofEquivFun e).baseChange B).equivFun⟩

/-- On an affine scheme `Spec R`, if a finitely presented `R`-module `N` has stalk of `tilde N` at
`p` linearly equivalent to `Fin r → 𝒪_{Spec R, p}`, then there exists `f : R` with
`p ∈ PrimeSpectrum.basicOpen f` such that `(tilde N)|_{D(f)}` is free of rank `r`. -/
theorem exists_basicOpen_restrict_free_of_tilde_stalk_basis (R : CommRingCat.{u})
    (N : ModuleCat.{u} R) [Module.FinitePresentation R N] (r : ℕ) (p : PrimeSpectrum R)
    (hz : let _ := Scheme.Modules.moduleStalk (tilde N) p
      Nonempty (ToType (TopCat.Presheaf.stalk (tilde N).val.presheaf p) ≃ₗ[ToType ((Spec R).presheaf.stalk p)]
        (Fin r → ToType ((Spec R).presheaf.stalk p)))) :
    ∃ (f : R) (_hf : p ∈ PrimeSpectrum.basicOpen f),
      Nonempty (((Scheme.Modules.restrictFunctor (_root_.specBasicOpen (R : Type u) f).ι).obj
        (tilde N)) ≅ SheafOfModules.free.{u} (ULift.{u} (Fin r))) := by
  obtain ⟨e_p⟩ := hz
  let _ : Module (ToType ((Spec R).presheaf.stalk p))
      (ToType ((tilde N).presheaf.stalk p)) :=
    Scheme.Modules.moduleStalk (tilde N) p
  let b_p : Module.Basis (Fin r) (ToType ((Spec R).presheaf.stalk p))
      (ToType ((tilde N).presheaf.stalk p)) := Module.Basis.ofEquivFun e_p
  have _ : p.asIdeal.IsPrime := p.isPrime
  let _ : Algebra R (ToType ((Spec R).presheaf.stalk p)) := StructureSheaf.stalkAlgebra R p
  have _ : IsLocalization.AtPrime (ToType ((Spec R).presheaf.stalk p)) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have _ : IsScalarTower R (ToType ((Spec R).presheaf.stalk p))
      (ToType ((tilde N).presheaf.stalk p)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨f, hf, b_f, _⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    p.asIdeal.primeCompl (tilde.toStalk N p).hom (ToType ((Spec R).presheaf.stalk p)) b_p
  obtain ⟨eTildeFree⟩ := (_root_.tilde_restrict_basicOpen_fixed_free_iff
    (R : Type u) (N : Type u) f (ULift.{u} (Fin r))).mpr
    ((_root_.tilde_fixed_free_iff_basis
      (Localization.Away f) (LocalizedModule.Away f (N : Type u)) (ULift.{u} (Fin r))).mpr
      ⟨b_f.reindex Equiv.ulift.symm⟩)
  exact ⟨f, hf, ⟨eTildeFree⟩⟩

/-- On a locally Noetherian scheme, if a coherent quasi-coherent sheaf `M` has stalk at `z`
linearly equivalent to `Fin r → 𝒪_{X, z}`, then `M` restricts to `free (ULift (Fin r))` on an
open neighborhood `V` of `z`. -/
theorem exists_open_restrict_free_of_stalk_basis {X : Scheme.{u}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsCoherent] (r : ℕ) (z : X)
    (hz : Nonempty (ToType (TopCat.Presheaf.stalk M.val.presheaf z) ≃ₗ[ToType (X.presheaf.stalk z)]
      (Fin r → ToType (X.presheaf.stalk z)))) :
    ∃ (V : X.Opens), z ∈ V ∧
      Nonempty (M.restrict V.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin r))) := by
  obtain ⟨e_z⟩ := hz
  let U : X.Opens := (X.affineCover.f (X.affineCover.idx z)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hzU : z ∈ U := X.affineCover.covers z
  let e : U.toScheme ≅ Spec Γ(X, U) := hU.isoSpec
  let R : CommRingCat.{u} := Γ(X, U)
  let M' : U.toScheme.Modules := (Scheme.Modules.pullback U.ι).obj M
  let M'' : (Spec R).Modules := (Scheme.Modules.pullback e.inv).obj M'
  have _ : M.IsFinitePresentation :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' M
  have _ : M'.IsFinitePresentation := Stacks.StalkFiniteType.isFinitePresentation_pullback U.ι M
  have _ : M''.IsFinitePresentation :=
    Stacks.StalkFiniteType.isFinitePresentation_pullback e.inv M'
  have _ : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion (e.inv ≫ U.ι)
  have _ : M''.IsQuasicoherent := by
    obtain ⟨q, _⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M''
    exact q.isQuasicoherent
  have hFromTilde : IsIso M''.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M''
  let N : ModuleCat.{u} R := (modulesSpecToSheaf.obj M'').presheaf.obj (.op ⊤)
  have hN_fp : Module.FinitePresentation R N := (tilde_isFinitePresentation_iff N).mp
    ((SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
      (asIso M''.fromTildeΓ).symm inferInstance)
  let f_loc : Spec R ⟶ X := e.inv ≫ U.ι
  have _ : IsOpenImmersion f_loc := inferInstance
  let p : PrimeSpectrum R := e.hom.base ⟨z, hzU⟩
  have hp_base : f_loc.base p = z := by
    change U.ι.base (e.inv.base (e.hom.base ⟨z, hzU⟩)) = z
    have heinv : e.inv.base (e.hom.base ⟨z, hzU⟩) = ⟨z, hzU⟩ := by
      change (e.hom ≫ e.inv).base ⟨z, hzU⟩ = _
      rw [e.hom_inv_id]
      rfl
    rw [heinv]
    rfl
  let e_stalk_comp := (Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) p).mapIso
    ((Scheme.Modules.pullbackComp e.inv U.ι).app M)
  let e_tilde := ((Stacks.ModuleSkyscraper.modulesStalkFunctor (Spec R) p).mapIso
    (asIso M''.fromTildeΓ)).toLinearEquiv
  let _ : Algebra (ToType (X.presheaf.stalk (f_loc.base p)))
      (ToType ((Spec R).presheaf.stalk p)) := (f_loc.stalkMap p).hom.toAlgebra
  have hbase_fin : Nonempty (ToType (TopCat.Presheaf.stalk (tilde N).val.presheaf p) ≃ₗ[ToType ((Spec R).presheaf.stalk p)]
      (Fin r → ToType ((Spec R).presheaf.stalk p))) := by
    let ez' : ToType (TopCat.Presheaf.stalk M.val.presheaf (f_loc.base p)) ≃ₗ[ToType (X.presheaf.stalk (f_loc.base p))]
        (Fin r → ToType (X.presheaf.stalk (f_loc.base p))) := by
      rw [hp_base]; exact e_z
    obtain ⟨eB⟩ := baseChange_equiv_fin_of_equiv_fin (B := ToType ((Spec R).presheaf.stalk p)) r ez'
    let e_pb : (ToType ((Spec R).presheaf.stalk p) ⊗[ToType (X.presheaf.stalk (f_loc.base p))]
          ToType (TopCat.Presheaf.stalk M.val.presheaf (f_loc.base p))) ≃ₗ[ToType ((Spec R).presheaf.stalk p)]
        ToType (TopCat.Presheaf.stalk ((Scheme.Modules.pullback f_loc).obj M).val.presheaf p) :=
      Stacks.ModuleSkyscraper.pullbackStalkLinearEquiv f_loc p M
    exact ⟨e_tilde.trans (e_stalk_comp.toLinearEquiv.trans (e_pb.symm.trans eB))⟩
  obtain ⟨f, hf, ⟨eTildeFree⟩⟩ :=
    exists_basicOpen_restrict_free_of_tilde_stalk_basis R N r p hbase_fin
  let specU := _root_.specBasicOpen (R : Type u) f
  let ιV : specU.toScheme ⟶ X := specU.ι ≫ f_loc
  have _ : IsOpenImmersion ιV := inferInstance
  let V : X.Opens := ιV.opensRange
  have hzV : z ∈ V := by
    refine ⟨⟨p, hf⟩, ?_⟩
    exact hp_base
  have hrange : Set.range V.ι = Set.range ιV := by
    rw [Scheme.Opens.range_ι]
    rfl
  let k_iso := IsOpenImmersion.isoOfRangeEq V.ι ιV hrange
  have hk_fac : k_iso.hom ≫ ιV = V.ι := IsOpenImmersion.isoOfRangeEq_hom_fac V.ι ιV hrange
  let eRestrM : (Scheme.Modules.restrictFunctor ιV).obj M ≅
      SheafOfModules.free.{u} (ULift.{u} (Fin r)) :=
    (Scheme.Modules.restrictFunctorComp specU.ι f_loc).app M ≪≫
      (Scheme.Modules.restrictFunctor specU.ι).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback f_loc).app M ≪≫
          (Scheme.Modules.pullbackComp e.inv U.ι).symm.app M ≪≫
          (asIso M''.fromTildeΓ).symm) ≪≫
      eTildeFree
  let eV : M.restrict V.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin r)) :=
    (Scheme.Modules.restrictFunctorCongr hk_fac.symm).app M ≪≫
      (Scheme.Modules.restrictFunctorComp k_iso.hom ιV).app M ≪≫
      (Scheme.Modules.restrictFunctor k_iso.hom).mapIso eRestrM ≪≫
      (Scheme.Modules.restrictFreeIso k_iso.hom (ULift.{u} (Fin r))).symm
  exact ⟨V, hzV, ⟨eV⟩⟩

variable {k : Type u} [Field k]

/-- Closed-fiber stalk isomorphism `(M ⧸ (t^{n+1} • ⊤)) ≃ₗ[𝒪_{D_∞, z}] (Fin r → 𝒪_{D_∞, z} ⧸ ...)`
when `i_n^* M` is finite locally free of rank `r`. -/
theorem nonempty_quotStalk_equiv_fin_of_pullback (D : SmoothCurve k)
    (M : (constCurve D (PowerSeries k)).toScheme.Modules)
    (n r : ℕ)
    (hFree : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (powerSeriesToTruncImm D n)).obj M) r)
    (z : (constCurve D (PowerSeries k)).toScheme)
    (hz : ∃ y : (constCurve D (TruncPoly k n)).toScheme,
      (powerSeriesToTruncImm D n).base y = z) :
    let X := (constCurve D (PowerSeries k)).toScheme
    let A := ToType (X.presheaf.stalk z)
    let t : A := (X.presheaf.germ ⊤ z (Set.mem_univ z)).hom (powerSeriesGlobalVar D 0)
    let I_n : Ideal A := Ideal.span {t ^ (n + 1)}
    Nonempty ((ToType (TopCat.Presheaf.stalk M.val.presheaf z) ⧸
        (I_n • (⊤ : Submodule A (ToType (TopCat.Presheaf.stalk M.val.presheaf z))))) ≃ₗ[A]
      (Fin r → A ⧸ I_n)) := by
  classical
  obtain ⟨y, rfl⟩ := hz
  let X := (constCurve D (PowerSeries k)).toScheme
  let i_n := powerSeriesToTruncImm D n
  let A := ToType (X.presheaf.stalk (i_n.base y))
  let B := ToType ((constCurve D (TruncPoly k n)).toScheme.presheaf.stalk y)
  let N := ToType (TopCat.Presheaf.stalk M.val.presheaf (i_n.base y))
  let t : A := (X.presheaf.germ ⊤ (i_n.base y) (Set.mem_univ _)).hom (powerSeriesGlobalVar D 0)
  let I_n : Ideal A := Ideal.span {t ^ (n + 1)}
  let ρ : A →+* B := (i_n.stalkMap y).hom
  have hsurj : Function.Surjective ρ := i_n.stalkMap_surjective y
  have hker_eq : RingHom.ker ρ = I_n := by
    ext a
    constructor
    · intro ha
      obtain ⟨W₀, hyW₀, _, a₀, rfl⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis
        X.isBasis_affineOpens X.presheaf (i_n.base y) a
      have ha_zero : TopCat.Presheaf.germ (constCurve D (TruncPoly k n)).toScheme.presheaf
          (i_n ⁻¹ᵁ W₀) y hyW₀ ((i_n.app W₀).hom a₀) = 0 := by
        have hg := congrArg (fun φ : Γ(X, W₀) ⟶
            (constCurve D (TruncPoly k n)).toScheme.presheaf.stalk y => φ.hom a₀)
          (i_n.germ_stalkMap W₀ y hyW₀)
        exact hg.symm.trans ha
      obtain ⟨V, hyV, iVW₀, iVtop, hres0⟩ := TopCat.Presheaf.germ_eq
        ((constCurve D (TruncPoly k n)).toScheme.presheaf) (U := i_n ⁻¹ᵁ W₀) (V := ⊤)
        y hyW₀ (Set.mem_univ y) ((i_n.app W₀).hom a₀) 0 (ha_zero.trans (map_zero _).symm)
      have hres0' : ((constCurve D (TruncPoly k n)).toScheme.presheaf.map iVW₀.op).hom
          ((i_n.app W₀).hom a₀) = 0 := hres0.trans (map_zero _)
      let U_open : X.Opens :=
        ⟨(i_n.base '' (V : Set (constCurve D (TruncPoly k n)).toScheme)ᶜ)ᶜ,
          ((IsClosedImmersion.isClosedEmbedding i_n).isClosedMap _
            V.isOpen.isClosed_compl).isOpen_compl⟩
      have hyU_open : i_n.base y ∈ U_open := by
        rintro ⟨y', hy', hyy'⟩
        have heq := (IsClosedImmersion.isClosedEmbedding i_n).injective hyy'
        subst heq
        exact hy' hyV
      obtain ⟨_, ⟨W, hW_aff, rfl⟩, hyW, hW_le⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open
          (⟨hyU_open, hyW₀⟩ : i_n.base y ∈ ((U_open ⊓ W₀ : X.Opens) : Set X))
          (U_open ⊓ W₀).isOpen
      have hWW₀ : W ≤ W₀ := hW_le.trans inf_le_right
      have hpre_le : i_n ⁻¹ᵁ W ≤ V := by
        intro z hz
        by_contra hzV
        have hmem : i_n.base z ∈ i_n.base '' (V : Set _)ᶜ := ⟨z, hzV, rfl⟩
        exact (hW_le.trans inf_le_left hz) hmem
      have hnat := i_n.c.naturality (homOfLE hWW₀).op
      have haW0 : (i_n.app W).hom ((X.presheaf.map (homOfLE hWW₀).op).hom a₀) = 0 := by
        have h1 := congrArg (fun φ : Γ(X, W₀) ⟶
            (constCurve D (TruncPoly k n)).toScheme.presheaf.obj (op (i_n ⁻¹ᵁ W)) =>
            φ.hom a₀) hnat
        change (i_n.app W).hom ((X.presheaf.map (homOfLE hWW₀).op).hom a₀) =
          ((constCurve D (TruncPoly k n)).toScheme.presheaf.map
            ((Opens.map i_n.base).map (homOfLE hWW₀)).op).hom ((i_n.app W₀).hom a₀) at h1
        rw [h1]
        have hfac : ((Opens.map i_n.base).map (homOfLE hWW₀)).op =
            iVW₀.op ≫ (homOfLE hpre_le).op := by
          congr 1
        rw [hfac, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply, hres0', map_zero]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
        ((mem_ker_powerSeriesToTruncImm_app D n ⟨W, hW_aff⟩ _).mp haW0)
      have ha_eq : X.presheaf.germ W₀ (i_n.base y) hyW₀ a₀ =
          X.presheaf.germ W (i_n.base y) hyW c *
            (X.presheaf.germ ⊤ (i_n.base y) (Set.mem_univ _)).hom
              (powerSeriesGlobalVar D n) := by
        rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hWW₀) (i_n.base y) hyW a₀,
          hc, map_mul, TopCat.Presheaf.germ_res_apply]
        exact mul_comm _ _
      rw [ha_eq, powerSeriesGlobalVar_eq_pow, map_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · intro ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [RingHom.mem_ker, map_mul]
      have ht_pow : ρ (t ^ (n + 1)) = 0 := by
        have hvar : t ^ (n + 1) = (X.presheaf.germ ⊤ (i_n.base y) (Set.mem_univ _)).hom
            (powerSeriesGlobalVar D n) := by
          rw [powerSeriesGlobalVar_eq_pow, map_pow]
        rw [hvar]
        dsimp only [ρ]
        rw [Scheme.Hom.germ_stalkMap_apply]
        change ((constCurve D (TruncPoly k n)).toScheme.presheaf.germ ⊤ y (Set.mem_univ y)).hom
            ((i_n.appTop).hom (powerSeriesGlobalVar D n)) = 0
        rw [appTop_powerSeriesGlobalVar_eq_zero, map_zero]
      rw [ht_pow, zero_mul]
  let _ : Algebra A B := ρ.toAlgebra
  let hB_quot : A ⧸ I_n ≃+* B :=
    (Ideal.quotEquivOfEq hker_eq.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  let eAB : (A ⧸ I_n) ≃ₗ[A] B :=
    { toFun := hB_quot
      invFun := hB_quot.symm
      left_inv := hB_quot.left_inv
      right_inv := hB_quot.right_inv
      map_add' := hB_quot.map_add
      map_smul' := fun a q => by
        obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective q
        have hqmk : ∀ x : A, hB_quot (Ideal.Quotient.mk I_n x) = ρ x := fun x => by
          dsimp only [hB_quot, RingEquiv.trans_apply]
          rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
        change hB_quot (a • Ideal.Quotient.mk I_n a') = ρ a * hB_quot (Ideal.Quotient.mk I_n a')
        rw [Algebra.smul_def, show algebraMap A (A ⧸ I_n) a = Ideal.Quotient.mk I_n a from rfl,
          ← map_mul, hqmk, hqmk, map_mul] }
  let eQuot : (N ⧸ (I_n • (⊤ : Submodule A N))) ≃ₗ[A] (B ⊗[A] N) :=
    (TensorProduct.quotTensorEquivQuotSMul N I_n).symm.trans
      (TensorProduct.congr eAB (LinearEquiv.refl A N))
  let ePB : (B ⊗[A] N) ≃ₗ[B]
      ToType (TopCat.Presheaf.stalk ((Scheme.Modules.pullback i_n).obj M).val.presheaf y) :=
    Stacks.ModuleSkyscraper.pullbackStalkLinearEquiv i_n y M
  obtain ⟨eB⟩ := stalkLinearEquivFinOfRank ((Scheme.Modules.pullback i_n).obj M) r hFree y
  let e_res : (N ⧸ (I_n • (⊤ : Submodule A N))) ≃ₗ[A] (Fin r → A ⧸ I_n) :=
    eQuot.trans ((ePB.trans eB).restrictScalars A |>.trans
      (LinearEquiv.piCongrRight fun _ => eAB.symm))
  exact ⟨e_res⟩

/-- Every point of `(constCurve D (PowerSeries k)).toScheme` mapping to `closedPoint (PowerSeries k)`
under `(constCurve D (PowerSeries k)).str` lies in the image of `powerSeriesAugImm D`. -/
theorem exists_powerSeriesAugImm_preimage_of_str_eq_closedPoint (D : SmoothCurve k)
    {z : (constCurve D (PowerSeries k)).toScheme}
    (hz : (constCurve D (PowerSeries k)).str.base z = IsLocalRing.closedPoint (PowerSeries k)) :
    ∃ x₀ : D.toScheme, (powerSeriesAugImm D).base x₀ = z := by
  let augMap := Spec.map (CommRingCat.ofHom (powerSeriesAug (k := k)).toRingHom)
  have haug_pt : augMap.base (IsLocalRing.closedPoint k) =
      IsLocalRing.closedPoint (PowerSeries k) := by
    apply PrimeSpectrum.ext
    ext x
    change (powerSeriesAug (k := k) x ∈ IsLocalRing.maximalIdeal k) ↔
      x ∈ IsLocalRing.maximalIdeal (PowerSeries k)
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, powerSeriesAug_apply,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_ne_iff]
  have hsq : IsPullback (CompatibleFormalSystem.constCurveProj D (powerSeriesAug (k := k)))
      (constCurve D k).str (constCurve D (PowerSeries k)).str augMap :=
    isPullback_constCurveProj D (powerSeriesAug (k := k))
  let ePb := hsq.isoPullback
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (constCurve D (PowerSeries k)).str) (g := augMap) z (IsLocalRing.closedPoint k)
    (hz.trans haug_pt.symm)
  refine ⟨(curveIsoConstCurveBase D).inv.base (ePb.inv.base w), ?_⟩
  change (((curveIsoConstCurveBase D).inv ≫ powerSeriesAugImm D).base (ePb.inv.base w)) = z
  have hcomp : (curveIsoConstCurveBase D).inv ≫ powerSeriesAugImm D =
      CompatibleFormalSystem.constCurveProj D (powerSeriesAug (k := k)) := by
    dsimp only [powerSeriesAugImm]
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hcomp2 : ePb.inv ≫ CompatibleFormalSystem.constCurveProj D (powerSeriesAug (k := k)) =
      pullback.fst _ _ := by
    rw [← hsq.isoPullback_hom_fst, ← Category.assoc, ePb.inv_hom_id, Category.id_comp]
  rw [hcomp]
  change (ePb.inv ≫ CompatibleFormalSystem.constCurveProj D (powerSeriesAug (k := k))).base w = z
  rw [hcomp2]
  exact hw1

/-- Any open subset of `(constCurve D (PowerSeries k)).toScheme` containing the closed fiber
`range (powerSeriesAugImm D)` equals `⊤`. -/
theorem eq_top_of_range_powerSeriesAugImm_le (D : SmoothCurve k)
    (U : (constCurve D (PowerSeries k)).toScheme.Opens)
    (hU : ∀ x₀ : D.toScheme, (powerSeriesAugImm D).base x₀ ∈ U) : U = ⊤ := by
  by_contra hne
  let X := (constCurve D (PowerSeries k)).toScheme
  let Z : Set X := (U : Set X)ᶜ
  have hZ_closed : IsClosed Z := U.isOpen.isClosed_compl
  have hZ_ne : Z.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hEmp
    exact hne (Opens.ext hEmp)
  have _ : IsProper (constCurve D (PowerSeries k)).str := (constCurve D (PowerSeries k)).proper
  have hK_closed : IsClosed ((constCurve D (PowerSeries k)).str.base '' Z) :=
    (constCurve D (PowerSeries k)).str.isClosedMap Z hZ_closed
  obtain ⟨z₀, hz₀⟩ := hZ_ne
  have hmem_closed : IsLocalRing.closedPoint (PowerSeries k) ∈
      (constCurve D (PowerSeries k)).str.base '' Z :=
    (IsLocalRing.specializes_closedPoint _).mem_closed hK_closed ⟨z₀, hz₀, rfl⟩
  obtain ⟨z, hzZ, hz_str⟩ := hmem_closed
  obtain ⟨x₀, rfl⟩ := exists_powerSeriesAugImm_preimage_of_str_eq_closedPoint D hz_str
  exact hzZ (hU x₀)

/-- If a coherent quasi-coherent module `M` on `D_∞` pulls back along every `powerSeriesToTruncImm D n`
to a finite locally free module of rank `r`, then `M` itself is finite locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_of_forall_pullback (D : SmoothCurve k)
    (M : (constCurve D (PowerSeries k)).toScheme.Modules) [M.IsQuasicoherent] [M.IsCoherent]
    (r : ℕ)
    (hFree : ∀ n : ℕ, SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (powerSeriesToTruncImm D n)).obj M) r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r := by
  let X := (constCurve D (PowerSeries k)).toScheme
  have _ : IsLocallyNoetherian X := isLocallyNoetherian_constCurve_powerSeries D
  have _ : M.IsFinitePresentation :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' M
  have hClosedFiber : ∀ x₀ : D.toScheme,
      ∃ (V : X.Opens), (powerSeriesAugImm D).base x₀ ∈ V ∧
        Nonempty (M.restrict V.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin r))) := by
    intro x₀
    let z := (powerSeriesAugImm D).base x₀
    let A := ToType (X.presheaf.stalk z)
    have _ : IsLocalRing A := inferInstanceAs (IsLocalRing (X.presheaf.stalk z))
    let N := ToType (TopCat.Presheaf.stalk M.val.presheaf z)
    let t : A := (X.presheaf.germ ⊤ z (Set.mem_univ z)).hom (powerSeriesGlobalVar D 0)
    have ht_max : t ∈ IsLocalRing.maximalIdeal A :=
      powerSeriesGlobalVar_germ_mem_maximalIdeal D x₀
    have _ : Module.FinitePresentation A N := Stacks.StalkFiniteType.finitePresentation_stalk M z
    have hN_fin : Module.Finite A N := inferInstance
    have hquot : ∀ n : ℕ,
        Nonempty ((N ⧸ (Ideal.span {t ^ (n + 1)} • (⊤ : Submodule A N))) ≃ₗ[A]
          (Fin r → A ⧸ Ideal.span {t ^ (n + 1)})) := fun n =>
      nonempty_quotStalk_equiv_fin_of_pullback D M n r (hFree n) z
        ⟨(truncAugImm D n).base x₀, by
          change ((truncAugImm D n ≫ powerSeriesToTruncImm D n).base x₀) = _
          rw [truncAugImm_comp_powerSeriesToTruncImm]⟩
    obtain ⟨e0⟩ := hquot 0
    have hI0 : Ideal.span {t ^ (0 + 1)} = Ideal.span {t} := by simp
    let v : Fin r → N := fun i => Classical.choose (Submodule.Quotient.mk_surjective
      (Ideal.span {t ^ (0 + 1)} • (⊤ : Submodule A N)) (e0.symm (Pi.single i 1)))
    have hv : ∀ i : Fin r, Submodule.Quotient.mk (v i) = e0.symm (Pi.single i 1) := fun i =>
      Classical.choose_spec (Submodule.Quotient.mk_surjective _ _)
    let ψ : (Fin r → A) →ₗ[A] N := Fintype.linearCombination A v
    have hψ_surj : Function.Surjective ψ := by
      have hsup : LinearMap.range ψ ⊔ (Ideal.span {t} • (⊤ : Submodule A N)) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        let q_fun := e0 (Submodule.Quotient.mk x)
        let c : Fin r → A := fun i => Classical.choose (Ideal.Quotient.mk_surjective (q_fun i))
        have hc : ∀ i, Ideal.Quotient.mk (Ideal.span {t ^ (0 + 1)}) (c i) = q_fun i := fun i =>
          Classical.choose_spec (Ideal.Quotient.mk_surjective _)
        have hmk_eq : Submodule.Quotient.mk (p := Ideal.span {t ^ (0 + 1)} • (⊤ : Submodule A N))
            (ψ c) = Submodule.Quotient.mk x := by
          apply e0.injective
          have hq : e0 (Submodule.Quotient.mk (ψ c)) = q_fun := by
            ext i
            dsimp [ψ, Fintype.linearCombination]
            change e0 (Submodule.mkQ (Ideal.span {t ^ (0 + 1)} • (⊤ : Submodule A N))
                (∑ j : Fin r, c j • v j)) i = q_fun i
            rw [map_sum]
            simp only [Submodule.mkQ_apply, map_sum, map_smul, hv,
              LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
              Pi.single_apply, smul_ite_zero]
            rw [Finset.sum_ite_eq_of_mem Finset.univ i
                (fun j => c j • (1 : A ⧸ Ideal.span {t ^ (0 + 1)})) (Finset.mem_univ i),
              Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one, hc i]
          exact hq
        have hsub : x - ψ c ∈ Ideal.span {t ^ (0 + 1)} • (⊤ : Submodule A N) :=
          (Submodule.Quotient.eq _).mp hmk_eq.symm
        rw [hI0] at hsub
        have hx_eq : x = ψ c + (x - ψ c) := (add_sub_cancel _ _).symm
        rw [hx_eq]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self ψ c) hsub
      have hsup' : (⊤ : Submodule A N) ≤ LinearMap.range ψ ⊔ Ideal.span {t} • ⊤ := by
        rw [hsup]
      have hnak := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson
        (Module.Finite.fg_top (R := A) (M := N))
        ((Ideal.span_singleton_le_iff_mem _).mpr ht_max |>.trans
          (IsLocalRing.maximalIdeal_le_jacobson ⊥))
        hsup'
      rw [Submodule.bot_smul, sup_bot_eq, sup_top_eq] at hnak
      rw [← LinearMap.range_eq_top]
      exact hnak.symm
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro c hc_zero
      have hmem_pow : ∀ n : ℕ, ∀ i : Fin r, c i ∈ (Ideal.span {t}) ^ n := by
        intro n
        cases n with
        | zero => intro _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
        | succ m =>
          obtain ⟨em⟩ := hquot m
          let I_m := Ideal.span {t ^ (m + 1)}
          let mk_i (i : Fin r) : A →ₗ[A] (N ⧸ (I_m • (⊤ : Submodule A N))) :=
            { toFun := fun a => Submodule.Quotient.mk (a • v i)
              map_add' := fun a₁ a₂ => by rw [add_smul, Submodule.Quotient.mk_add]
              map_smul' := fun r₀ a => by rw [smul_eq_mul, mul_smul, Submodule.Quotient.mk_smul, RingHom.id_apply] }
          let g_i (i : Fin r) : (A ⧸ I_m) →ₗ[A] (N ⧸ (I_m • (⊤ : Submodule A N))) :=
            I_m.liftQ (mk_i i) fun a ha => by
              change Submodule.Quotient.mk (a • v i) = 0
              rw [Submodule.Quotient.mk_eq_zero]
              exact Submodule.smul_mem_smul ha trivial
          let ψ_m : (Fin r → A ⧸ I_m) →ₗ[A] (N ⧸ (I_m • (⊤ : Submodule A N))) :=
            ∑ i : Fin r, (g_i i).comp (LinearMap.proj i)
          have hψ_m_mk : ∀ (d : Fin r → A),
              ψ_m (fun i => Ideal.Quotient.mk I_m (d i)) = Submodule.Quotient.mk (ψ d) := by
            intro d
            dsimp [ψ_m, ψ, Fintype.linearCombination]
            rw [LinearMap.sum_apply]
            change ∑ i : Fin r, g_i i (Ideal.Quotient.mk I_m (d i)) =
              Submodule.mkQ (I_m • (⊤ : Submodule A N)) (∑ i : Fin r, d i • v i)
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => rfl
          have hψ_m_surj : Function.Surjective ψ_m := by
            intro y
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
            obtain ⟨d, rfl⟩ := hψ_surj x
            exact ⟨fun i => Ideal.Quotient.mk I_m (d i), hψ_m_mk d⟩
          have _ : Module.Finite A (Fin r → A ⧸ I_m) := Module.Finite.pi
          have hbij_end : Function.Bijective (em.toLinearMap.comp ψ_m) :=
            OrzechProperty.bijective_of_surjective_endomorphism _
              (em.surjective.comp hψ_m_surj)
          have hψ_m_inj : Function.Injective ψ_m :=
            fun a b hab => hbij_end.1 (congrArg em hab)
          have hzero_mk : ψ_m (fun i => Ideal.Quotient.mk I_m (c i)) = 0 := by
            rw [hψ_m_mk, hc_zero, Submodule.Quotient.mk_zero]
          have hbar_zero : (fun i => Ideal.Quotient.mk I_m (c i)) = 0 :=
            hψ_m_inj (hzero_mk.trans (map_zero ψ_m).symm)
          intro i
          have hi_zero : Ideal.Quotient.mk I_m (c i) = 0 := congrFun hbar_zero i
          rw [Ideal.Quotient.eq_zero_iff_mem] at hi_zero
          dsimp only [I_m] at hi_zero
          rwa [← Ideal.span_singleton_pow] at hi_zero
      have hne_top : Ideal.span {t} ≠ (⊤ : Ideal A) := by
        intro htop
        have hle : (⊤ : Ideal A) ≤ IsLocalRing.maximalIdeal A :=
          htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr ht_max
        exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp hle)
      have hiInf : (⨅ n : ℕ, (Ideal.span {t}) ^ n) = ⊥ :=
        Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {t}) hne_top
      ext i
      have hi_bot : c i ∈ (⊥ : Ideal A) := hiInf ▸ Ideal.mem_iInf.mpr fun n => hmem_pow n i
      exact hi_bot
    exact exists_open_restrict_free_of_stalk_basis M r z ⟨(LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm⟩
  choose V hxV hV using hClosedFiber
  have htop : (⨆ x₀, V x₀) = ⊤ := eq_top_of_range_powerSeriesAugImm_le D _ fun x₀ =>
    Opens.mem_iSup.mpr ⟨x₀, hxV x₀⟩
  rw [← Scheme.Modules.isFiniteLocallyFreeOfRank_iff]
  intro x
  obtain ⟨x₀, hx₀⟩ := Opens.mem_iSup.mp (htop ▸ trivial : x ∈ ⨆ x₀, V x₀)
  exact ⟨V x₀, hx₀, hV x₀⟩

/-- Surjectivity of a morphism of coherent quasi-coherent sheaves on `D_∞` follows from
surjectivity after pullback along `powerSeriesAugImm D`. -/
theorem epi_of_pullback_powerSeriesAug_epi (D : SmoothCurve k)
    {E F : (constCurve D (PowerSeries k)).toScheme.Modules}
    [E.IsQuasicoherent] [E.IsCoherent] [F.IsQuasicoherent] [F.IsCoherent]
    (φ : E ⟶ F)
    (hepi : Epi ((Scheme.Modules.pullback (powerSeriesAugImm D)).map φ)) :
    Epi φ := by
  let X := (constCurve D (PowerSeries k)).toScheme
  have _ : IsLocallyNoetherian X := isLocallyNoetherian_constCurve_powerSeries D
  let Q := cokernel φ
  have _ : Q.IsQuasicoherent := Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel φ
  have _ : Q.IsCoherent := AlgebraicGeometry.CoherentAbelian.isCoherent_cokernel φ
  have _ : Q.IsFinitePresentation :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent' Q
  have hIsoAug0 : IsIso (truncAugImm D 0) := by
    have heq : TruncPoly.aug (k := k) 0 = (truncPolyZeroEquivBase k).toAlgHom := by
      ext p
      rfl
    have hcomp : truncAugImm D 0 =
        (curveIsoConstCurveBase D).hom ≫
          CompatibleFormalSystem.constCurveProj D (truncPolyZeroEquivBase k).toAlgHom := by
      dsimp only [truncAugImm]; rw [heq]
    have hproj_id (A : Type u) [CommRing A] [Algebra k A] :
        CompatibleFormalSystem.constCurveProj D (AlgHom.id k A) =
          𝟙 (constCurve D A).toScheme := by
      apply pullback.hom_ext
      · change CompatibleFormalSystem.constCurveProj D (AlgHom.id k A) ≫ (constCurve D A).str =
          𝟙 _ ≫ (constCurve D A).str
        rw [constCurveProj_comp_str, Category.id_comp, show CommRingCat.ofHom (AlgHom.id k A).toRingHom =
          𝟙 (CommRingCat.of A) from by apply CommRingCat.hom_ext; ext x; rfl, Spec.map_id,
          Category.comp_id]
      · change CompatibleFormalSystem.constCurveProj D (AlgHom.id k A) ≫ constCurveToCurve D A =
          𝟙 _ ≫ constCurveToCurve D A
        rw [constCurveProj_comp_toCurve, Category.id_comp]
    have hIso_proj :
        IsIso (CompatibleFormalSystem.constCurveProj D (truncPolyZeroEquivBase k).toAlgHom) := by
      refine ⟨⟨CompatibleFormalSystem.constCurveProj D (truncPolyZeroEquivBase k).symm.toAlgHom,
        ?_, ?_⟩⟩
      · rw [constCurveProj_comp]
        have hid : (truncPolyZeroEquivBase k).toAlgHom.comp (truncPolyZeroEquivBase k).symm.toAlgHom =
            AlgHom.id k k := Subsingleton.elim _ _
        rw [hid]
        exact hproj_id k
      · rw [constCurveProj_comp]
        have hid : (truncPolyZeroEquivBase k).symm.toAlgHom.comp (truncPolyZeroEquivBase k).toAlgHom =
            AlgHom.id k (TruncPoly k 0) := by ext p; simp
        rw [hid]
        exact hproj_id (TruncPoly k 0)
    rw [hcomp]
    exact IsIso.comp_isIso
  have hepi_aug0 : Epi ((Scheme.Modules.pullback (truncAugImm D 0)).map
      ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map φ)) := by
    have hnat : (Scheme.Modules.pullback (powerSeriesAugImm D)).map φ ≫
        (Scheme.Modules.pullbackCongr (truncAugImm_comp_powerSeriesToTruncImm D 0).symm).hom.app F ≫
        (Scheme.Modules.pullbackComp (truncAugImm D 0) (powerSeriesToTruncImm D 0)).symm.hom.app F =
        (Scheme.Modules.pullbackCongr (truncAugImm_comp_powerSeriesToTruncImm D 0).symm).hom.app E ≫
        (Scheme.Modules.pullbackComp (truncAugImm D 0) (powerSeriesToTruncImm D 0)).symm.hom.app E ≫
        (Scheme.Modules.pullback (truncAugImm D 0)).map
          ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map φ) := by
      have h1 := (Scheme.Modules.pullbackCongr
        (truncAugImm_comp_powerSeriesToTruncImm D 0).symm).hom.naturality φ
      have h2 := (Scheme.Modules.pullbackComp (truncAugImm D 0)
        (powerSeriesToTruncImm D 0)).symm.hom.naturality φ
      rw [← Category.assoc, h1, Category.assoc, h2]; rfl
    have hle : Epi ((Scheme.Modules.pullback (truncAugImm D 0)).map
        ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map φ)) := by
      have _ : IsIso ((Scheme.Modules.pullbackCongr
          (truncAugImm_comp_powerSeriesToTruncImm D 0).symm).hom.app F) :=
        NatIso.isIso_app_of_isIso _ F
      have _ : IsIso ((Scheme.Modules.pullbackComp (truncAugImm D 0)
          (powerSeriesToTruncImm D 0)).symm.hom.app F) :=
        NatIso.isIso_app_of_isIso _ F
      have _ : Epi ((Scheme.Modules.pullbackCongr
          (truncAugImm_comp_powerSeriesToTruncImm D 0).symm).hom.app F) :=
        IsIso.epi_of_iso _
      have _ : Epi ((Scheme.Modules.pullbackComp (truncAugImm D 0)
          (powerSeriesToTruncImm D 0)).symm.hom.app F) :=
        IsIso.epi_of_iso _
      have _ : Epi ((Scheme.Modules.pullbackCongr
          (truncAugImm_comp_powerSeriesToTruncImm D 0).symm).hom.app F ≫
          (Scheme.Modules.pullbackComp (truncAugImm D 0) (powerSeriesToTruncImm D 0)).symm.hom.app F) :=
        epi_comp _ _
      have hepi_lhs : Epi ((Scheme.Modules.pullback (powerSeriesAugImm D)).map φ ≫
          (Scheme.Modules.pullbackCongr (truncAugImm_comp_powerSeriesToTruncImm D 0).symm).hom.app F ≫
          (Scheme.Modules.pullbackComp (truncAugImm D 0) (powerSeriesToTruncImm D 0)).symm.hom.app F) :=
        epi_comp _ _
      rw [hnat, ← Category.assoc] at hepi_lhs
      exact epi_of_epi
        ((Scheme.Modules.pullbackCongr (truncAugImm_comp_powerSeriesToTruncImm D 0).symm).hom.app E ≫
          (Scheme.Modules.pullbackComp (truncAugImm D 0) (powerSeriesToTruncImm D 0)).symm.hom.app E) _
    exact hle
  have hepi_0 : Epi ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map φ) := by
    let ψ := (Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map φ
    let q := truncAugImm D 0
    let qinv := inv q
    let F₁ := (Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).obj E
    let F₂ := (Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).obj F
    have hnat₁₂ := pullbackComp_congr_natural qinv q (𝟙 _) (IsIso.inv_hom_id q) ψ
    have hnat_id := (Scheme.Modules.pullbackId _).hom.naturality ψ
    dsimp only [CategoryTheory.Functor.id_map] at hnat_id
    have hpb_id_epi : Epi ((Scheme.Modules.pullback (𝟙 (constCurve D (TruncPoly k 0)).toScheme)).map ψ) := by
      rw [← hnat₁₂]
      have hmap_epi : Epi ((Scheme.Modules.pullback qinv).map ((Scheme.Modules.pullback q).map ψ)) :=
        (Scheme.Modules.pullback qinv).map_epi _
      exact epi_comp _ _
    have _ : IsIso ((Scheme.Modules.pullbackId _).hom.app F₂) :=
      NatIso.isIso_app_of_isIso _ F₂
    have _ : Epi ((Scheme.Modules.pullbackId _).hom.app F₂) := IsIso.epi_of_iso _
    have hcomp_epi : Epi ((Scheme.Modules.pullback (𝟙 _)).map ψ ≫
        (Scheme.Modules.pullbackId _).hom.app F₂) := epi_comp _ _
    rw [hnat_id] at hcomp_epi
    exact epi_of_epi ((Scheme.Modules.pullbackId _).hom.app F₁) _
  have hQ0 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).obj Q) 0 := by
    let eCok : (Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).obj Q ≅
        cokernel ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map φ) :=
      Limits.PreservesCokernel.iso (Scheme.Modules.pullback (powerSeriesToTruncImm D 0)) φ
    have hZeroCok : IsZero (cokernel ((Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).map φ)) :=
      Limits.isZero_cokernel_of_epi _
    have hIsoFree0 : (Scheme.Modules.pullback (powerSeriesToTruncImm D 0)).obj Q ≅
        SheafOfModules.free.{u} (ULift.{u} (Fin 0)) := by
      have hz0 : IsZero (SheafOfModules.free (R := (constCurve D (TruncPoly k 0)).toScheme.ringCatSheaf)
          (ULift.{u} (Fin 0))) := by
        rw [Limits.IsZero.iff_id_eq_zero]
        apply (SheafOfModules.freeHomEquiv _).injective
        funext u
        exact Fin.elim0 u.down
      exact eCok ≪≫ Limits.IsZero.iso hZeroCok hz0
    exact SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso hIsoFree0.symm
      (AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_free.{u, u, u} 0)
  have hClosedFiber : ∀ x₀ : D.toScheme,
      ∃ (V : X.Opens), (powerSeriesAugImm D).base x₀ ∈ V ∧
        Nonempty (Q.restrict V.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin 0))) := by
    intro x₀
    let z := (powerSeriesAugImm D).base x₀
    let A := ToType (X.presheaf.stalk z)
    have _ : IsLocalRing A := inferInstanceAs (IsLocalRing (X.presheaf.stalk z))
    let N := ToType (TopCat.Presheaf.stalk Q.val.presheaf z)
    let t : A := (X.presheaf.germ ⊤ z (Set.mem_univ z)).hom (powerSeriesGlobalVar D 0)
    have ht_max : t ∈ IsLocalRing.maximalIdeal A :=
      powerSeriesGlobalVar_germ_mem_maximalIdeal D x₀
    have _ : Module.FinitePresentation A N := Stacks.StalkFiniteType.finitePresentation_stalk Q z
    have hN_fin : Module.Finite A N := inferInstance
    obtain ⟨e0⟩ := nonempty_quotStalk_equiv_fin_of_pullback D Q 0 0 hQ0 z
      ⟨(truncAugImm D 0).base x₀, by
        change ((truncAugImm D 0 ≫ powerSeriesToTruncImm D 0).base x₀) = _
        rw [truncAugImm_comp_powerSeriesToTruncImm]⟩
    have hSub_quot : Subsingleton (N ⧸ (Ideal.span {t ^ (0 + 1)} • (⊤ : Submodule A N))) :=
      e0.toEquiv.subsingleton
    have hle_smul : (⊤ : Submodule A N) ≤ Ideal.span {t} • (⊤ : Submodule A N) := by
      intro n _
      have hm0 : (Submodule.Quotient.mk n : N ⧸ (Ideal.span {t ^ (0 + 1)} • (⊤ : Submodule A N))) = 0 :=
        Subsingleton.elim _ _
      rw [Submodule.Quotient.mk_eq_zero] at hm0
      simpa using hm0
    have hbot : (⊤ : Submodule A N) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {t}) ⊤
        (Module.Finite.fg_top (R := A) (M := N)) hle_smul
        ((Ideal.span_singleton_le_iff_mem _).mpr ht_max |>.trans
          (IsLocalRing.maximalIdeal_le_jacobson ⊥))
    have hSub : Subsingleton N := ⟨fun a b => by
      have ha : a ∈ (⊥ : Submodule A N) := hbot ▸ Submodule.mem_top
      have hb : b ∈ (⊥ : Submodule A N) := hbot ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at ha hb
      exact ha.trans hb.symm⟩
    let ez0 : N ≃ₗ[A] (Fin 0 → A) :=
      { toFun := 0, invFun := 0, left_inv := fun _ => Subsingleton.elim _ _,
        right_inv := fun _ => Subsingleton.elim _ _, map_add' := fun _ _ => Subsingleton.elim _ _,
        map_smul' := fun _ _ => Subsingleton.elim _ _ }
    exact exists_open_restrict_free_of_stalk_basis Q 0 z ⟨ez0⟩
  choose V hxV hV using hClosedFiber
  have htop : (⨆ x₀, V x₀) = ⊤ := eq_top_of_range_powerSeriesAugImm_le D _ fun x₀ =>
    Opens.mem_iSup.mpr ⟨x₀, hxV x₀⟩
  have hQ_zero : IsZero Q := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply hom_ext_stalk
    intro x
    obtain ⟨x₀, hx₀⟩ := Opens.mem_iSup.mp (htop ▸ trivial : x ∈ ⨆ x₀, V x₀)
    obtain ⟨eV⟩ := hV x₀
    let x' : (V x₀).toScheme := ⟨x, hx₀⟩
    have hfree_zero : IsZero (SheafOfModules.free (R := (V x₀).toScheme.ringCatSheaf)
        (ULift.{u} (Fin 0))) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      apply (SheafOfModules.freeHomEquiv _).injective
      funext u
      exact Fin.elim0 u.down
    have hQ_res_zero : IsZero (Q.restrict (V x₀).ι) := IsZero.of_iso hfree_zero eV
    have hstalk_isZero :=
      (Stacks.ModuleSkyscraper.modulesStalkFunctor (V x₀).toScheme x').map_isZero hQ_res_zero
    have hstalk_V : Subsingleton (ToType (TopCat.Presheaf.stalk (Q.restrict (V x₀).ι).val.presheaf x')) := by
      have hid0 : (𝟙 _ : _ ⟶ _) = 0 := hstalk_isZero.eq_of_src _ _
      exact ⟨fun a b => by
        have ha := congrArg (fun f => f.hom a) hid0
        have hb := congrArg (fun f => f.hom b) hid0
        exact ha.trans hb.symm⟩
    have hiso_stalk : ToType (TopCat.Presheaf.stalk Q.val.presheaf x) ≃+
        ToType (TopCat.Presheaf.stalk (Q.restrict (V x₀).ι).val.presheaf x') :=
      ((Scheme.Modules.restrictStalkNatIso (V x₀).ι x').app Q).symm.addCommGroupIsoToAddEquiv
    have hSub_x : Subsingleton (ToType (TopCat.Presheaf.stalk Q.val.presheaf x)) :=
      hiso_stalk.subsingleton
    ext m
    exact Subsingleton.elim _ _
  exact Abelian.epi_of_cokernel_π_eq_zero φ (hQ_zero.eq_of_tgt (cokernel.π φ) 0)

end StalkToOpenAndClosedSpread

section DualNaturality

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition on the left pulls inside `curryToDual`. -/
theorem curryToDual_comp_left {X : Scheme.{u}} {M N E : X.Modules} (f : M ⟶ N)
    (p : schemeTensor N E ⟶ SheafOfModules.unit X.ringCatSheaf) :
    f ≫ curryToDual p = curryToDual ((tensorRightFunctor E).map f ≫ p) := by
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun m =>
    PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun e => ?_))
  dsimp [curryToDual]
  change p.val.app (op W.unop.left) (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf
      (structureRingPresheaf_isSheaf X) N E (op W.unop.left) (N.presheaf.map W.unop.hom.op (f.val.app U m)) e) =
    p.val.app (op W.unop.left) (((tensorRightFunctor E).map f).val.app (op W.unop.left)
      (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X) M E
        (op W.unop.left) (M.presheaf.map W.unop.hom.op m) e))
  have hf_nat : N.presheaf.map W.unop.hom.op (f.val.app U m) =
      f.val.app (op W.unop.left) (M.presheaf.map W.unop.hom.op m) :=
    (congrArg (fun φ => φ.hom m) (f.val.naturality W.unop.hom.op)).symm
  rw [hf_nat]
  congr 1
  have hmap : (tensorRightFunctor E).map f =
      (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
          ((f, 𝟙 E) : (M, E) ⟶ (N, E)) :=
    (Stacks.SheafOfModules.Tensor.sheafTensor_map_app _ f E).trans
      (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ f (𝟙 E)).symm
  have happ := congrArg (fun g : (tensorRightFunctor E).obj M ⟶ (tensorRightFunctor E).obj N =>
    (g.val.app (op W.unop.left))
      (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X)
        M E (op W.unop.left) (M.presheaf.map W.unop.hom.op m) e)) hmap
  have htm := Stacks.RingedSpace.tensorSheaf_map_unit_tmul X.toRingedSpace f (𝟙 E)
    (op W.unop.left) (M.presheaf.map W.unop.hom.op m) e
  exact (happ.trans htm).symm

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with `dualMapMod ψ` pulls inside `curryToDual`. -/
theorem curryToDual_comp_dualMapMod {X : Scheme.{u}} {N A B : X.Modules} (ψ : A ⟶ B)
    (p : schemeTensor N B ⟶ SheafOfModules.unit X.ringCatSheaf) :
    curryToDual p ≫ dualMapMod ψ =
      curryToDual (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj N).map ψ ≫ p) := by
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun n =>
    PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
  dsimp [curryToDual, dualMapMod]
  change (p.val.app (op W.unop.left)) (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf
      (structureRingPresheaf_isSheaf X) N B (op W.unop.left)
      (N.presheaf.map W.unop.hom.op n) ((ψ.val.app (op W.unop.left)).hom a)) =
    (p.val.app (op W.unop.left)) ((((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj N).map ψ).val.app
        (op W.unop.left)
        (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X)
          N A (op W.unop.left) (N.presheaf.map W.unop.hom.op n) a))
  congr 1
  have hmap : ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj N).map ψ =
      (Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
          ((𝟙 N, ψ) : (N, A) ⟶ (N, B)) :=
    (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 N) ψ).symm
  have happ := congrArg (fun g =>
    (g.val.app (op W.unop.left))
      (Stacks.SheafOfModules.tensorPt X.toRingedSpace.presheaf (structureRingPresheaf_isSheaf X)
        N A (op W.unop.left) (N.presheaf.map W.unop.hom.op n) a)) hmap
  have htm := Stacks.RingedSpace.tensorSheaf_map_unit_tmul X.toRingedSpace (𝟙 N) ψ
    (op W.unop.left) (N.presheaf.map W.unop.hom.op n) a
  exact (happ.trans htm).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `pullbackDualHom q` with respect to an arbitrary morphism `ψ : A ⟶ B`. -/
theorem pullbackDualHom_naturality {X Y : Scheme.{u}} (q : X ⟶ Y) {A B : Y.Modules} (ψ : A ⟶ B) :
    (Scheme.Modules.pullback q).map (dualMapMod ψ) ≫ pullbackDualHom q A =
      pullbackDualHom q B ≫ dualMapMod ((Scheme.Modules.pullback q).map ψ) := by
  dsimp only [pullbackDualHom]
  rw [curryToDual_comp_left, curryToDual_comp_dualMapMod]
  congr 1
  let T_Y := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩
  let T_X := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩
  have hnatL : (Scheme.Modules.pullback q).map ((T_Y.flip.obj A).map (dualMapMod ψ)) ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod A) A).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod B) A).hom ≫
        (T_X.flip.obj ((Scheme.Modules.pullback q).obj A)).map
          ((Scheme.Modules.pullback q).map (dualMapMod ψ)) :=
    pullbackTensorIso_naturality_left q A (dualMapMod ψ)
  have hnatR : (Scheme.Modules.pullback q).map ((T_Y.obj (dualMod B)).map ψ) ≫
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod B) B).hom =
      (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod B) A).hom ≫
        (T_X.obj ((Scheme.Modules.pullback q).obj (dualMod B))).map
          ((Scheme.Modules.pullback q).map ψ) :=
    pullbackTensorIso_naturality_right q (dualMod B) ψ
  have hdinat : (T_Y.flip.obj A).map (dualMapMod ψ) ≫
      Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y) A =
      (T_Y.obj (dualMod B)).map ψ ≫
        Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y) B := by
    refine PresheafOfModules.tensorSheaf_hom_ext
      (Osharp := ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩)
      (F := dualMod B) (G := A) (Q := SheafOfModules.unit Y.ringCatSheaf) fun U β a => ?_
    have hmap1 : (T_Y.flip.obj A).map (dualMapMod ψ) =
        (Functor.uncurry.obj T_Y).map ((dualMapMod ψ, 𝟙 A) : (dualMod B, A) ⟶ (dualMod A, A)) :=
      (Stacks.SheafOfModules.Tensor.sheafTensor_map_app _ (dualMapMod ψ) A).trans
        (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (dualMapMod ψ) (𝟙 A)).symm
    have h1 : (((T_Y.flip.obj A).map (dualMapMod ψ)).val.app U)
          ((PresheafOfModules.tensorSheafUnit (dualMod B) A).app U (β ⊗ₜ a)) =
        Stacks.SheafOfModules.tensorPt Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y)
          (dualMod A) A U (((dualMapMod ψ).val.app U).hom β) a :=
      (congrArg (fun g => (g.val.app U)
          ((PresheafOfModules.tensorSheafUnit (dualMod B) A).app U (β ⊗ₜ a))) hmap1).trans
        (Stacks.RingedSpace.tensorSheaf_map_unit_tmul Y.toRingedSpace (dualMapMod ψ) (𝟙 A) U β a)
    have hmap2 : (T_Y.obj (dualMod B)).map ψ =
        (Functor.uncurry.obj T_Y).map ((𝟙 (dualMod B), ψ) : (dualMod B, A) ⟶ (dualMod B, B)) :=
      (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 (dualMod B)) ψ).symm
    have h2 : (((T_Y.obj (dualMod B)).map ψ).val.app U)
          ((PresheafOfModules.tensorSheafUnit (dualMod B) A).app U (β ⊗ₜ a)) =
        Stacks.SheafOfModules.tensorPt Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y)
          (dualMod B) B U β ((ψ.val.app U).hom a) :=
      (congrArg (fun g => (g.val.app U)
          ((PresheafOfModules.tensorSheafUnit (dualMod B) A).app U (β ⊗ₜ a))) hmap2).trans
        (Stacks.RingedSpace.tensorSheaf_map_unit_tmul Y.toRingedSpace (𝟙 (dualMod B)) ψ U β a)
    change (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y)
        A).val.app U (((T_Y.flip.obj A).map (dualMapMod ψ)).val.app U
          ((PresheafOfModules.tensorSheafUnit (dualMod B) A).app U (β ⊗ₜ a))) =
      (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y)
        B).val.app U (((T_Y.obj (dualMod B)).map ψ).val.app U
          ((PresheafOfModules.tensorSheafUnit (dualMod B) A).app U (β ⊗ₜ a)))
    rw [h1, h2,
      Stacks.SheafOfModules.evaluation_tensorPt Y.toRingedSpace.presheaf
        (structureRingPresheaf_isSheaf Y) A U (((dualMapMod ψ).val.app U).hom β) a,
      Stacks.SheafOfModules.evaluation_tensorPt Y.toRingedSpace.presheaf
        (structureRingPresheaf_isSheaf Y) B U β ((ψ.val.app U).hom a)]
    rfl
  calc (T_X.flip.obj ((Scheme.Modules.pullback q).obj A)).map
          ((Scheme.Modules.pullback q).map (dualMapMod ψ)) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod A) A).inv ≫
        (Scheme.Modules.pullback q).map
          (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y) A) ≫
        (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso q.toLRSHom.toShHom).hom
      = (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod B) A).inv ≫
          (Scheme.Modules.pullback q).map ((T_Y.flip.obj A).map (dualMapMod ψ) ≫
            Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y) A) ≫
          (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso q.toLRSHom.toShHom).hom := by
        rw [Functor.map_comp, Category.assoc]
        rw [← Category.assoc ((T_X.flip.obj ((Scheme.Modules.pullback q).obj A)).map _),
          ← Category.assoc (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod B) A).inv]
        congr 1
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact hnatL.symm
    _ = (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod B) A).inv ≫
          (Scheme.Modules.pullback q).map ((T_Y.obj (dualMod B)).map ψ ≫
            Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y) B) ≫
          (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso q.toLRSHom.toShHom).hom := by
        rw [hdinat]
    _ = (T_X.obj ((Scheme.Modules.pullback q).obj (dualMod B))).map
          ((Scheme.Modules.pullback q).map ψ) ≫
        (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod B) B).inv ≫
        (Scheme.Modules.pullback q).map
          (Stacks.SheafOfModules.evaluation Y.toRingedSpace.presheaf (structureRingPresheaf_isSheaf Y) B) ≫
        (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso q.toLRSHom.toShHom).hom := by
        rw [Functor.map_comp, Category.assoc]
        rw [← Category.assoc (Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso q (dualMod B) A).inv,
          ← Category.assoc ((T_X.obj ((Scheme.Modules.pullback q).obj (dualMod B))).map _)]
        congr 1
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hnatR

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `toDoubleDualMod` for any morphism `f : M ⟶ N`. -/
theorem toDoubleDualMod_naturality {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) :
    f ≫ toDoubleDualMod N = toDoubleDualMod M ≫ dualMapMod (dualMapMod f) := by
  apply SheafOfModules.hom_ext
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun m =>
    PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun α => ?_))
  dsimp [toDoubleDualMod, dualMapMod]
  have hf_nat : N.presheaf.map W.unop.hom.op (f.val.app U m) =
      f.val.app (op W.unop.left) (M.presheaf.map W.unop.hom.op m) :=
    (congrArg (fun φ => φ.hom m) (f.val.naturality W.unop.hom.op)).symm
  change (α.app (op (Over.mk (𝟙 W.unop.left)))).hom
      (N.presheaf.map W.unop.hom.op (f.val.app U m)) =
    (α.app (op (Over.mk (𝟙 W.unop.left)))).hom
      (f.val.app (op W.unop.left) (M.presheaf.map W.unop.hom.op m))
  rw [hf_nat]

end DualNaturality


end SimplyBranched.Deformation
