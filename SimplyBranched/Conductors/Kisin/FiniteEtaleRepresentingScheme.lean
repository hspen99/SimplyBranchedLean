/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Basic
public import SimplyBranched.PadicTopology
public import SimplyBranched.FixedSource.CurveFoundations
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveHigherDirectImageLisse
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.MainstreamRepresentability

/-!
# Finite Étale Scheme Representing `R¹ (q_U)_* (ZMod ℓ)`

Restricting a relative smooth proper curve `qT : RelativeSmoothCurve T` over a `K`-scheme `T`
locally of finite type to a Noetherian affine open `U ∋ t₀` (where `ℓ` is invertible), we combine:

1. `Stacks.EtaleCohomology.isFiniteLocallyConstant_rightDerived_constantSheaf_of_isUnit` (the
   finite-local-constancy step from `ProperSmoothCurveNoetherian.lean` L121–132), and
2. `Stacks.EtaleCohomology.exists_isFinite_iso_uliftYoneda_of_isFiniteLocallyConstant`
   (`MainstreamRepresentability.lean`),

to represent the sheaf of sets underlying `R¹ (q_U)_* (ZMod ℓ)` by a finite étale `U`-scheme
`e : Y ⟶ U` equipped with its Yoneda-induced addition morphism `addY : Y ×_U Y ⟶ Y`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.Kisin

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.Padic

universe u

/-! ## Section 1: Noetherian Affine Open Neighborhood Where `ℓ` is a Unit -/

section AffineNeighborhood

/-- Every `K`-point of a scheme `T` locally of finite type over a field `K` in which `ℓ` is a unit
admits a Noetherian affine open neighborhood `U` on which `ℓ` is a unit in `Γ(U, ⊤)`. -/
theorem exists_noetherian_affineOpen_unit {K : Type u} [Field K] {ℓ : ℕ} (hℓ : IsUnit (ℓ : K))
    {T : Scheme.{u}} (strT : T ⟶ Spec (.of K)) [LocallyOfFiniteType strT]
    (t₀ : KPointOver strT) :
    ∃ (U : T.Opens), IsAffineOpen U ∧ t₀.1 (specFieldPoint K) ∈ U ∧
      IsNoetherian U.toScheme ∧ IsUnit ((ℓ : ℕ) : Γ(U.toScheme, ⊤)) := by
  obtain ⟨_, ⟨U0, hU, rfl⟩, ht₀U, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (t₀.1 (specFieldPoint K))) isOpen_univ
  let U : T.Opens := U0
  have _ : IsAffine U.toScheme := hU
  have _ : LocallyOfFiniteType (U.ι ≫ strT) := inferInstance
  have _ : IsLocallyNoetherian U.toScheme :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ strT)
  have hNoeth : IsNoetherian U.toScheme := {}
  have hℓU : IsUnit ((ℓ : ℕ) : Γ(U.toScheme, ⊤)) := by
    let φ : K →+* Γ(U.toScheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (U.ι ≫ strT).appTop).hom
    simpa only [map_natCast] using hℓ.map φ
  exact ⟨U, hU, ht₀U, hNoeth, hℓU⟩

/-- Every scheme-theoretic fibre of a `RelativeSmoothCurve S` has topological Krull dimension `≤ 1`. -/
theorem relativeSmoothCurve_fiber_topologicalKrullDim_le_one {S : Scheme.{u}}
    (q : RelativeSmoothCurve S) (s : S) :
    topologicalKrullDim (q.str.fiber s) ≤ 1 := by
  let C_s : SmoothCurve (S.residueField s) := q.fibre (S.fromSpecResidueField s)
  have _ : IsCurve (S.residueField s) C_s.str := smoothCurve_isCurve C_s
  have hdim_Cs : topologicalKrullDim C_s.toScheme = 1 := IsCurve.topologicalKrullDim_eq_one (f := C_s.str)
  let e : q.str.fiber s ≅ C_s.toScheme := pullbackSymmetry q.str (S.fromSpecResidueField s)
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph, hdim_Cs]

end AffineNeighborhood

/-! ## Section 2: Finite Local Constancy and Representability of `R¹ q_* (ZMod ℓ)` -/

section Representability

/-- The abelian étale sheaf `R¹ q_* (ZMod ℓ)` on `S.smallEtaleTopology` for a relative smooth
proper curve `q : RelativeSmoothCurve S`. -/
def r1ModLSheaf {S : Scheme.{u}} (q : RelativeSmoothCurve S) (ℓ : ℕ) [Fact ℓ.Prime] :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  ((Stacks.EtaleCohomology.etaleAbelianDirectImage.{u, 0} q.str).rightDerived 1).obj
    ((constantSheaf q.toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))

/-- The underlying sheaf of sets of `R¹ q_* (ZMod ℓ)` on `S.smallEtaleTopology`. -/
abbrev r1ModLSetSheaf {S : Scheme.{u}} (q : RelativeSmoothCurve S) (ℓ : ℕ) [Fact ℓ.Prime] :
    Sheaf S.smallEtaleTopology (Type (u + 1)) :=
  (sheafCompose S.smallEtaleTopology (forget AddCommGrpCat.{u + 1})).obj (r1ModLSheaf q ℓ)

/-- Over a Noetherian base `S` on which `ℓ` is invertible, the underlying sheaf of sets of
`R¹ q_* (ZMod ℓ)` is finite locally constant on `S.smallEtaleTopology`. -/
theorem isFiniteLocallyConstant_r1ModLSetSheaf {S : Scheme.{u}} [IsNoetherian S]
    (q : RelativeSmoothCurve S) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit ((ℓ : ℕ) : Γ(S, ⊤))) :
    Stacks.ConstantSheaf.IsFiniteLocallyConstant S.smallEtaleTopology (r1ModLSetSheaf q ℓ) := by
  have hab : Stacks.ConstantSheaf.IsFiniteLocallyConstant S.smallEtaleTopology (r1ModLSheaf q ℓ) :=
    Stacks.EtaleCohomology.isFiniteLocallyConstant_rightDerived_constantSheaf_of_isUnit q.str
      (relativeSmoothCurve_fiber_topologicalKrullDim_le_one q) ℓ 1 hℓ
  have _ : ∀ U : S.Etale, HasWeakSheafify (S.smallEtaleTopology.over U) AddCommGrpCat.{u + 1} :=
    fun U => (Stacks.ModuleSheaf.hasSheafify_addCommGrpCat.{u + 1} (S.smallEtaleTopology.over U)).1
  exact Stacks.ConstantSheaf.isFiniteLocallyConstant_forget S.smallEtaleTopology (r1ModLSheaf q ℓ) hab

/-- Package representing `R¹ q_* (ZMod ℓ)` on `S.smallEtaleTopology` by a finite étale `S`-scheme
`Y` together with its Yoneda-induced addition morphism `addY : Y ×_S Y ⟶ Y`. -/
structure RepresentingFiniteEtaleData {S : Scheme.{u}} (q : RelativeSmoothCurve S) (ℓ : ℕ)
    [Fact ℓ.Prime] where
  /-- The representing étale `S`-scheme `e : Y ⟶ S`. -/
  Y : S.Etale
  /-- Finiteness of `e : Y ⟶ S`. -/
  isFinite : IsFinite Y.hom
  /-- Sheaf isomorphism identifying `R¹ q_* (ZMod ℓ)` (as a sheaf of sets) with `h_Y`. -/
  iso : r1ModLSetSheaf q ℓ ≅ S.smallEtaleTopology.uliftYoneda.{u + 1}.obj Y
  /-- Yoneda-induced addition morphism `addY : Y ×_S Y ⟶ Y` over `S`. -/
  addY : pullback Y.hom Y.hom ⟶ Y.left
  /-- `addY` is a morphism over `S`. -/
  addY_comp : addY ≫ Y.hom = pullback.fst Y.hom Y.hom ≫ Y.hom
  /-- Over every étale `W ⟶ S`, `addY` represents addition in the abelian group `(R¹ q_* (ZMod ℓ))(W)`. -/
  addY_spec :
    ∀ (W : S.Etale) (a b : W ⟶ Y),
      let xa : ToType ((r1ModLSheaf q ℓ).obj.obj (op W)) := iso.inv.hom.app (op W) (ULift.up a)
      let xb : ToType ((r1ModLSheaf q ℓ).obj.obj (op W)) := iso.inv.hom.app (op W) (ULift.up b)
      iso.hom.hom.app (op W) (xa + xb) =
        ULift.up
          (MorphismProperty.Over.homMk
            (pullback.lift a.left b.left
              (by rw [MorphismProperty.Over.w a, MorphismProperty.Over.w b]) ≫ addY)
            (by
              rw [Category.assoc, addY_comp, ← Category.assoc, pullback.lift_fst,
                MorphismProperty.Over.w a])
            (by trivial))

/-- Helper: build the Yoneda-induced addition morphism `addY : Y ×_S Y ⟶ Y` from a sheaf
isomorphism `iso : r1ModLSetSheaf q ℓ ≅ uliftYoneda.obj Y`. -/
def representingFiniteEtaleDataOfIso {S : Scheme.{u}} (q : RelativeSmoothCurve S) (ℓ : ℕ)
    [Fact ℓ.Prime] (Y : S.Etale) (hfin : IsFinite Y.hom)
    (iso : r1ModLSetSheaf q ℓ ≅ S.smallEtaleTopology.uliftYoneda.{u + 1}.obj Y) :
    RepresentingFiniteEtaleData q ℓ := by
  let Y2 : S.Etale := Scheme.Etale.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
  let p₁ : Y2 ⟶ Y := MorphismProperty.Over.homMk (pullback.fst Y.hom Y.hom) rfl (by trivial)
  let p₂ : Y2 ⟶ Y :=
    MorphismProperty.Over.homMk (pullback.snd Y.hom Y.hom) pullback.condition.symm (by trivial)
  let x₁ : ToType ((r1ModLSheaf q ℓ).obj.obj (op Y2)) := iso.inv.hom.app (op Y2) (ULift.up p₁)
  let x₂ : ToType ((r1ModLSheaf q ℓ).obj.obj (op Y2)) := iso.inv.hom.app (op Y2) (ULift.up p₂)
  let addMor : Y2 ⟶ Y := (iso.hom.hom.app (op Y2) (x₁ + x₂)).down
  refine
    { Y := Y
      isFinite := hfin
      iso := iso
      addY := addMor.left
      addY_comp := MorphismProperty.Over.w addMor
      addY_spec := fun W a b => ?_ }
  let pair : W ⟶ Y2 :=
    MorphismProperty.Over.homMk
      (pullback.lift a.left b.left (by rw [MorphismProperty.Over.w a, MorphismProperty.Over.w b]))
      (by
        change pullback.lift a.left b.left _ ≫ pullback.fst Y.hom Y.hom ≫ Y.hom = W.hom
        rw [← Category.assoc, pullback.lift_fst, MorphismProperty.Over.w a])
      (by trivial)
  have hp₁ : pair ≫ p₁ = a :=
    MorphismProperty.Over.Hom.ext (pullback.lift_fst a.left b.left _)
  have hp₂ : pair ≫ p₂ = b :=
    MorphismProperty.Over.Hom.ext (pullback.lift_snd a.left b.left _)
  have hnat_inv_1 :
      (r1ModLSheaf q ℓ).obj.map pair.op x₁ = iso.inv.hom.app (op W) (ULift.up a) := by
    have hn := congrArg (fun f => f (ULift.up p₁)) (iso.inv.hom.naturality pair.op).symm
    change (r1ModLSheaf q ℓ).obj.map pair.op (iso.inv.hom.app (op Y2) (ULift.up p₁)) =
      iso.inv.hom.app (op W) (ULift.up (pair ≫ p₁)) at hn
    rw [hp₁] at hn
    exact hn
  have hnat_inv_2 :
      (r1ModLSheaf q ℓ).obj.map pair.op x₂ = iso.inv.hom.app (op W) (ULift.up b) := by
    have hn := congrArg (fun f => f (ULift.up p₂)) (iso.inv.hom.naturality pair.op).symm
    change (r1ModLSheaf q ℓ).obj.map pair.op (iso.inv.hom.app (op Y2) (ULift.up p₂)) =
      iso.inv.hom.app (op W) (ULift.up (pair ≫ p₂)) at hn
    rw [hp₂] at hn
    exact hn
  have hnat_hom := congrArg (fun f => f (x₁ + x₂)) (iso.hom.hom.naturality pair.op)
  change iso.hom.hom.app (op W) ((r1ModLSheaf q ℓ).obj.map pair.op (x₁ + x₂)) =
      (S.smallEtaleTopology.uliftYoneda.{u + 1}.obj Y).obj.map pair.op
        (iso.hom.hom.app (op Y2) (x₁ + x₂)) at hnat_hom
  have hmap_add : (r1ModLSheaf q ℓ).obj.map pair.op (x₁ + x₂) =
      (r1ModLSheaf q ℓ).obj.map pair.op x₁ + (r1ModLSheaf q ℓ).obj.map pair.op x₂ :=
    map_add ((r1ModLSheaf q ℓ).obj.map pair.op).hom x₁ x₂
  rw [hmap_add, hnat_inv_1, hnat_inv_2] at hnat_hom
  exact hnat_hom

/-- **Existence of a finite étale representing scheme for `R¹ q_* (ZMod ℓ)`**:
over a Noetherian base `S` on which the prime `ℓ` is invertible, `R¹ q_* (ZMod ℓ)` is represented
by a finite étale `S`-scheme `e : Y ⟶ S` equipped with its Yoneda-induced addition morphism
`addY : Y ×_S Y ⟶ Y`. -/
theorem exists_representingFiniteEtaleData {S : Scheme.{u}} [IsNoetherian S]
    (q : RelativeSmoothCurve S) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit ((ℓ : ℕ) : Γ(S, ⊤))) :
    Nonempty (RepresentingFiniteEtaleData q ℓ) := by
  have _ : Stacks.ConstantSheaf.IsFiniteLocallyConstant S.smallEtaleTopology (r1ModLSetSheaf q ℓ) :=
    isFiniteLocallyConstant_r1ModLSetSheaf q ℓ hℓ
  obtain ⟨Y, hfin, ⟨iso⟩⟩ :=
    Stacks.EtaleCohomology.exists_isFinite_iso_uliftYoneda_of_isFiniteLocallyConstant
      (r1ModLSetSheaf q ℓ)
  exact ⟨representingFiniteEtaleDataOfIso q ℓ Y hfin iso⟩

end Representability

end SimplyBranched.Conductors.Kisin
