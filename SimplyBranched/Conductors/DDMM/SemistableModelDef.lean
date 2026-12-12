/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.LocalMonogenicity
public import SimplyBranched.Conductors.DDMM.HyperellipticModelDef
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Semistable Model Definitions

Defines:
- `curveBaseChange C L`, `schemeBaseGalIso C L σ`, `wildToInertia`,
- `IsSmoothPoint`, `IsNodalPoint`,
- `residueAlgCl`, `closedPointMorph`, `specialFibreOf`,
- `IntegralModelData`, `DualGraphData`, `SpecialFibreNormData`, `SpecialFibreActionData`,
  and `SemistableModel`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

/-! ## Section 1: Base Change & Galois Automorphism of `H_L` -/

/-- Base change `C ×_{Spec K} Spec L` of a smooth curve `C` over `K` to an extension field `L`. -/
abbrev curveBaseChange {K : Type u} [Field K] (C : SmoothCurve K)
    (L : Type u) [Field L] [Algebra K L] : Scheme.{u} :=
  Limits.pullback C.str (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- Automorphism of `curveBaseChange C L` induced by `σ : L ≃ₐ[K] L` on the `Spec L` factor. -/
def schemeBaseGalIso {K : Type u} [Field K] (C : SmoothCurve K)
    (L : Type u) [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) :
    curveBaseChange C L ≅ curveBaseChange C L :=
  have hw : ∀ (τ : L ≃ₐ[K] L),
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    intro τ
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext x; exact τ.commutes x
  let hom : curveBaseChange C L ⟶ curveBaseChange C L :=
    Limits.pullback.map C.str _ C.str _ (𝟙 _)
      (Spec.map (CommRingCat.ofHom σ.toRingHom)) (𝟙 _)
      (by simp) (by simpa using (hw σ).symm)
  let inv : curveBaseChange C L ⟶ curveBaseChange C L :=
    Limits.pullback.map C.str _ C.str _ (𝟙 _)
      (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) (𝟙 _)
      (by simp) (by simpa using (hw σ⁻¹).symm)
  { hom := hom
    inv := inv
    hom_inv_id := by
      apply Limits.pullback.hom_ext
      · simp only [hom, inv, Category.assoc, Limits.pullback.map_fst, Category.comp_id,
          Category.id_comp]
      · have hcomp : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
            Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) = 𝟙 _ := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have h1 : RingHom.comp σ.toRingHom σ⁻¹.toRingHom = RingHom.id L := by
            ext x; exact σ.apply_symm_apply x
          change Spec.map (CommRingCat.ofHom (RingHom.comp σ.toRingHom σ⁻¹.toRingHom)) = 𝟙 _
          rw [h1, CommRingCat.ofHom_id, Spec.map_id]
        calc (hom ≫ inv) ≫ Limits.pullback.snd C.str _
            = hom ≫ (inv ≫ Limits.pullback.snd C.str _) := Category.assoc _ _ _
          _ = hom ≫ (Limits.pullback.snd C.str _ ≫
                Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) := by
              rw [Limits.pullback.map_snd]
          _ = (hom ≫ Limits.pullback.snd C.str _) ≫
                Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) :=
              (Category.assoc _ _ _).symm
          _ = (Limits.pullback.snd C.str _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) ≫
                Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) := by rw [Limits.pullback.map_snd]
          _ = Limits.pullback.snd C.str _ ≫ (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
                Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) := Category.assoc _ _ _
          _ = 𝟙 (curveBaseChange C L) ≫ Limits.pullback.snd C.str _ := by
              rw [hcomp, Category.comp_id, Category.id_comp]
    inv_hom_id := by
      apply Limits.pullback.hom_ext
      · simp only [hom, inv, Category.assoc, Limits.pullback.map_fst, Category.comp_id,
          Category.id_comp]
      · have hcomp : Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) ≫
            Spec.map (CommRingCat.ofHom σ.toRingHom) = 𝟙 _ := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have h1 : RingHom.comp σ⁻¹.toRingHom σ.toRingHom = RingHom.id L := by
            ext x; exact σ.symm_apply_apply x
          change Spec.map (CommRingCat.ofHom (RingHom.comp σ⁻¹.toRingHom σ.toRingHom)) = 𝟙 _
          rw [h1, CommRingCat.ofHom_id, Spec.map_id]
        calc (inv ≫ hom) ≫ Limits.pullback.snd C.str _
            = inv ≫ (hom ≫ Limits.pullback.snd C.str _) := Category.assoc _ _ _
          _ = inv ≫ (Limits.pullback.snd C.str _ ≫
                Spec.map (CommRingCat.ofHom σ.toRingHom)) := by
              rw [Limits.pullback.map_snd]
          _ = (inv ≫ Limits.pullback.snd C.str _) ≫
                Spec.map (CommRingCat.ofHom σ.toRingHom) :=
              (Category.assoc _ _ _).symm
          _ = (Limits.pullback.snd C.str _ ≫ Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom)) ≫
                Spec.map (CommRingCat.ofHom σ.toRingHom) := by rw [Limits.pullback.map_snd]
          _ = Limits.pullback.snd C.str _ ≫ (Spec.map (CommRingCat.ofHom σ⁻¹.toRingHom) ≫
                Spec.map (CommRingCat.ofHom σ.toRingHom)) := Category.assoc _ _ _
          _ = 𝟙 (curveBaseChange C L) ≫ Limits.pullback.snd C.str _ := by
              rw [hcomp, Category.comp_id, Category.id_comp] }

/-- Inclusion of the wild inertia subgroup `G₁(L/K)` into the inertia subgroup `G₀(L/K)`. -/
def wildToInertia {p : ℕ} [Fact p.Prime] {K L : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] [FiniteDimensional K L]
    (σ : wildInertiaSubgroup p K L) : inertiaSubgroup p K L :=
  ⟨σ.1, @lowerRamificationGroup_antitone K L _ _ (FiniteDimensional.complete ℚ_[p] K)
    _ _ _ (Algebra.IsAlgebraic.of_finite K L) 0 1 (Nat.zero_le 1) _ σ.2⟩

/-- Commutativity of `Spec 𝒪_L ← Spec L` with `galRingEquiv τ`. -/
lemma galRingEquiv_spec_comm {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (τ : L ≃ₐ[K] L) :
    Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)) ≫
        Spec.map (CommRingCat.ofHom (galRingEquiv τ).toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2

/-! ## Section 2: Smooth and Nodal Closed Points -/

/-- A point `x : X` is formally smooth (1-dimensional) if its completed local ring admits a
ring isomorphism (`≃+*`) onto `k[[t]]`. -/
def IsSmoothPoint (k : Type u) [Field k] (X : Scheme.{u}) (x : X) : Prop :=
  Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (X.presheaf.stalk x) ≃+* PowerSeries k)

/-- A point `x : X` is formally nodal if its completed local ring admits a ring isomorphism
(`≃+*`) onto `k[[u, v]] / (u·v)`. -/
def IsNodalPoint (k : Type u) [Field k] (X : Scheme.{u}) (x : X) : Prop :=
  Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (X.presheaf.stalk x) ≃+*
      (MvPowerSeries (Fin 2) k ⧸
        Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1}))

/-! ## Section 3: Modular Semistable Model Structures -/

/-- Algebraic closure of the residue field of `𝒪_L`. -/
abbrev residueAlgCl {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K)) : Type u :=
  AlgebraicClosure (IsLocalRing.ResidueField (normRingOfIntegers L))

/-- Canonical geometric closed-point morphism `Spec k̄ ⟶ Spec 𝒪_L`. -/
def closedPointMorph {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K)) :
    Spec (.of (residueAlgCl L)) ⟶ Spec (.of (normRingOfIntegers L)) :=
  Spec.map (CommRingCat.ofHom
    ((algebraMap (IsLocalRing.ResidueField (normRingOfIntegers L)) (residueAlgCl L)).comp
      (IsLocalRing.residue (normRingOfIntegers L))))

/-- Geometric special fibre `ℋ ×_{Spec 𝒪_L} Spec k̄` of a scheme `ℋ ⟶ Spec 𝒪_L`. -/
abbrev specialFibreOf {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (L : IntermediateField K (NormedAlgCl K))
    {ℋ : Scheme.{u}} (str : ℋ ⟶ Spec (.of (normRingOfIntegers L))) : Scheme.{u} :=
  Limits.pullback str (closedPointMorph L)

/-- Part 1 of a semistable model: the normal flat proper `𝒪_L`-scheme `ℋ` with its
generic fibre identification and contravariant inertia action. -/
structure IntegralModelData (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (H : SmoothCurve K) where
  ℋ : Scheme.{u}
  str : ℋ ⟶ Spec (.of (normRingOfIntegers L))
  flat : Flat str
  proper : IsProper str
  integral : IsIntegral ℋ
  normal : ∀ x : ℋ, IsIntegrallyClosed (ℋ.presheaf.stalk x)
  genericIso :
    Limits.pullback str (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L))) ≅
      curveBaseChange H L
  genericIso_over :
    genericIso.hom ≫ Limits.pullback.snd H.str (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      Limits.pullback.snd str (Spec.map (CommRingCat.ofHom (algebraMap (normRingOfIntegers L) L)))
  autℋ : inertiaSubgroup p K L → (ℋ ≅ ℋ)
  autℋ_one : autℋ 1 = Iso.refl ℋ
  autℋ_mul : ∀ σ τ : inertiaSubgroup p K L, autℋ (σ * τ) = autℋ τ ≪≫ autℋ σ
  autℋ_over : ∀ σ : inertiaSubgroup p K L, (autℋ σ).hom ≫ str =
    str ≫ Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹.1).toRingHom)
  autℋ_generic : ∀ σ : inertiaSubgroup p K L,
    Limits.pullback.map str _ str _ (autℋ σ).hom
      (Spec.map (CommRingCat.ofHom σ⁻¹.1.toRingHom))
      (Spec.map (CommRingCat.ofHom (galRingEquiv σ⁻¹.1).toRingHom))
      (autℋ_over σ).symm (galRingEquiv_spec_comm L σ⁻¹.1) ≫
      genericIso.hom = genericIso.hom ≫ (schemeBaseGalIso H L σ⁻¹.1).hom

/-- Part 2 of a semistable model: the dual graph `(V, E, src, dst)`, smooth irreducible
components `C v` over `k̄`, inertia actions, and component automorphisms. -/
structure DualGraphData (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L] where
  V : Type u
  fintypeV : Fintype V
  decEqV : DecidableEq V
  E : Type u
  fintypeE : Fintype E
  decEqE : DecidableEq E
  src : E → V
  dst : E → V
  C : V → SmoothCurve (residueAlgCl L)
  actionV : MulAction (inertiaSubgroup p K L) V
  actionE : MulAction (inertiaSubgroup p K L) E
  src_smul : ∀ σ e, src (actionE.smul σ e) = actionV.smul σ (src e)
  dst_smul : ∀ σ e, dst (actionE.smul σ e) = actionV.smul σ (dst e)
  compAut : ∀ (σ : inertiaSubgroup p K L) (v : V),
    actionV.smul σ v = v → ((C v).toScheme ≅ (C v).toScheme)
  compAut_over : ∀ σ v hv, (compAut σ v hv).hom ≫ (C v).str = (C v).str

/-- Part 3a of a semistable model: nodal special fibre `X₀` and its normalization `∐ C_v → X₀`. -/
structure SpecialFibreNormData {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    {H : SmoothCurve K}
    (M : IntegralModelData p L H) (G : DualGraphData p L) where
  specialFiberNodal :
    (∀ x : specialFibreOf L M.str, IsClosed ({x} : Set (specialFibreOf L M.str)) →
      IsSmoothPoint (residueAlgCl L) (specialFibreOf L M.str) x ∨
        IsNodalPoint (residueAlgCl L) (specialFibreOf L M.str) x) ∧
    Nonempty (G.E ≃ { x : specialFibreOf L M.str //
      IsNodalPoint (residueAlgCl L) (specialFibreOf L M.str) x })
  reduced_X₀ : IsReduced (specialFibreOf L M.str)
  connected_X₀ : ConnectedSpace (specialFibreOf L M.str)
  nonempty_X₀ : Nonempty (specialFibreOf L M.str)
  nodeIso : G.E ≃ { x : specialFibreOf L M.str //
    IsNodalPoint (residueAlgCl L) (specialFibreOf L M.str) x }
  ν_v : ∀ v : G.V, (G.C v).toScheme ⟶ specialFibreOf L M.str
  ν_v_over : ∀ v : G.V, ν_v v ≫ Limits.pullback.snd M.str (closedPointMorph L) = (G.C v).str
  ν_finite : IsFinite (Limits.Sigma.desc ν_v)
  ν_surj : Surjective (Limits.Sigma.desc ν_v)
  ν_smooth_iso :
    ∀ x : specialFibreOf L M.str, (∀ e : G.E, x ≠ (nodeIso e).1) →
      (∃! q : Σ v : G.V, (G.C v).toScheme, (ν_v q.1).base q.2 = x) ∧
      ∀ q : Σ v : G.V, (G.C v).toScheme, (ν_v q.1).base q.2 = x →
        IsIso ((Limits.Sigma.desc ν_v).stalkMap
          ((Limits.Sigma.ι (fun v : G.V => (G.C v).toScheme) q.1).base q.2))
  p_src : ∀ e : G.E, (G.C (G.src e)).toScheme
  p_dst : ∀ e : G.E, (G.C (G.dst e)).toScheme
  p_src_ne_p_dst : ∀ e : G.E,
    (⟨G.src e, p_src e⟩ : Σ v : G.V, (G.C v).toScheme) ≠ ⟨G.dst e, p_dst e⟩
  ν_node_fiber : ∀ (e : G.E) (v : G.V) (y : (G.C v).toScheme),
    (ν_v v).base y = (nodeIso e).1 ↔
      ((⟨v, y⟩ : Σ w : G.V, (G.C w).toScheme) = ⟨G.src e, p_src e⟩ ∨
       (⟨v, y⟩ : Σ w : G.V, (G.C w).toScheme) = ⟨G.dst e, p_dst e⟩)

/-- Part 3b of a semistable model: inertia and wild-inertia compatibility on `X₀`. -/
structure SpecialFibreActionData {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    {H : SmoothCurve K}
    (M : IntegralModelData p L H) (G : DualGraphData p L) (N : SpecialFibreNormData M G) where
  specialAut : inertiaSubgroup p K L → (specialFibreOf L M.str ≅ specialFibreOf L M.str)
  specialAut_one : specialAut 1 = Iso.refl (specialFibreOf L M.str)
  specialAut_mul : ∀ σ τ : inertiaSubgroup p K L,
    specialAut (σ * τ) = specialAut τ ≪≫ specialAut σ
  specialAut_over : ∀ σ : inertiaSubgroup p K L,
    (specialAut σ).hom ≫ Limits.pullback.snd M.str (closedPointMorph L) =
      Limits.pullback.snd M.str (closedPointMorph L)
  specialAut_compat : ∀ σ : inertiaSubgroup p K L,
    (specialAut σ).hom ≫ Limits.pullback.fst M.str (closedPointMorph L) =
      Limits.pullback.fst M.str (closedPointMorph L) ≫ (M.autℋ σ).hom
  compIso : ∀ (σ : inertiaSubgroup p K L) (v : G.V),
    (G.C v).toScheme ≅ (G.C (G.actionV.smul σ v)).toScheme
  compIso_over : ∀ (σ : inertiaSubgroup p K L) (v : G.V),
    (compIso σ v).hom ≫ (G.C (G.actionV.smul σ v)).str = (G.C v).str
  compIso_eq_compAut : ∀ (σ : inertiaSubgroup p K L) (v : G.V) (hv : G.actionV.smul σ v = v),
    (compIso σ v).hom ≫ eqToHom (by rw [hv]) = (G.compAut σ v hv).hom
  compIso_ν : ∀ (σ : inertiaSubgroup p K L) (v : G.V),
    (compIso σ v).hom ≫ N.ν_v (G.actionV.smul σ v) = N.ν_v v ≫ (specialAut σ).hom
  nodeIso_smul : ∀ (σ : inertiaSubgroup p K L) (e : G.E),
    (specialAut σ).hom.base (N.nodeIso e).1 = (N.nodeIso (G.actionE.smul σ e)).1
  wild_branch_pres : ∀ (σ : wildInertiaSubgroup p K L) (e : G.E),
    ((compIso (wildToInertia σ) (G.src e)).hom ≫
      eqToHom (congrArg (fun v => (G.C v).toScheme)
        (G.src_smul (wildToInertia σ) e).symm)).base (N.p_src e) =
      N.p_src (G.actionE.smul (wildToInertia σ) e) ∧
    ((compIso (wildToInertia σ) (G.dst e)).hom ≫
      eqToHom (congrArg (fun v => (G.C v).toScheme)
        (G.dst_smul (wildToInertia σ) e).symm)).base (N.p_dst e) =
      N.p_dst (G.actionE.smul (wildToInertia σ) e)

/-- Complete normal semistable model of `H_L` over `Spec 𝒪_L`. -/
structure SemistableModel (p : ℕ) [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (L : IntermediateField K (NormedAlgCl K)) [FiniteDimensional K L]
    (H : SmoothCurve K) where
  model : IntegralModelData p L H
  graph : DualGraphData p L
  norm : SpecialFibreNormData model graph
  action : SpecialFibreActionData model graph norm

instance instFintypeDualGraphV (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (G : DualGraphData p L) : Fintype G.V :=
  G.fintypeV

instance instDecidableEqDualGraphV (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (G : DualGraphData p L) : DecidableEq G.V :=
  G.decEqV

instance instFintypeDualGraphE (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (G : DualGraphData p L) : Fintype G.E :=
  G.fintypeE

instance instDecidableEqDualGraphE (p : ℕ) [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    (G : DualGraphData p L) : DecidableEq G.E :=
  G.decEqE

/-- Special fibre `X₀ = ℋ ×_{Spec 𝒪_L} Spec k̄` of a semistable model. -/
abbrev SemistableModel.specialFibre {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
    {H : SmoothCurve K} (M : SemistableModel p L H) : Scheme.{u} :=
  specialFibreOf L M.model.str

end SimplyBranched.Conductors.DDMM
