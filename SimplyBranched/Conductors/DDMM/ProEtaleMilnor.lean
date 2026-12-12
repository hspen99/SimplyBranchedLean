/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.ProEtaleSheafSES
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products

/-!
# Pro-Étale Countable-Product Cohomology and Milnor Sequence on `H¹`

Proves:
1. `proEtCohomologyPiMap_bijective`: countable products in `Sheaf (Scheme.ProEt.topology X) Ab`
   commute with sheaf cohomology `Sheaf.H _ k`, via `proEtAb_hasExactLimitsOfShape_nat` and
   `Stacks.DerivedProducts.preservesLimitsOfShape_Q`.
2. `proEtMilnor_red_bijective`: for connected nonempty `X`, the reduction maps
   `x ↦ (fun n => Sheaf.H.map (red n) 1 x)` give a bijection from `X.EllAdicCohomology ℓ 1` to
   the inverse limit `{ y : ∀ n, (proEtConstSheaf X (ZMod (ℓ ^ n))).H 1 // ... }`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory Limits Opposite
open SimplyBranched SimplyBranched.WildConductor

universe u

/-! ## Section 1: Countable Products Commute with Pro-Étale Cohomology -/

section CohomologyProducts

private def singleFunctorPiIsLimit (X : Scheme.{u})
    (F : ℕ → Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :
    IsLimit (Fan.mk
      ((CochainComplex.singleFunctor (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) 0).obj (∏ᶜ F))
      (fun n =>
        (CochainComplex.singleFunctor (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) 0).map
          (Limits.Pi.π F n))) := by
  let A := Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}
  let c := ComplexShape.up ℤ
  let t : Fan (fun n => (CochainComplex.singleFunctor A 0).obj (F n)) :=
    Fan.mk ((CochainComplex.singleFunctor A 0).obj (∏ᶜ F))
      (fun n => (CochainComplex.singleFunctor A 0).map (Limits.Pi.π F n))
  refine Fan.IsLimit.mk t (fun s => ?_) (fun s n => ?_) (fun s m hm => ?_)
  · let φn (n : ℕ) : s.pt.X 0 ⟶ F n :=
      (s.proj n).f 0 ≫ (HomologicalComplex.singleObjXSelf c 0 (F n)).hom
    have hφn : ∀ (n : ℕ) (i : ℤ), c.Rel i 0 → s.pt.d i 0 ≫ φn n = 0 := by
      intro n i hi
      dsimp only [φn]
      rw [← Category.assoc, ← (s.proj n).comm i 0, Category.assoc]
      change (s.proj n).f i ≫ ((HomologicalComplex.single A c 0).obj (F n)).d i 0 ≫ _ = 0
      rw [HomologicalComplex.single_obj_d, zero_comp, comp_zero]
    let φ : s.pt.X 0 ⟶ ∏ᶜ F := Limits.Pi.lift φn
    have hφ : ∀ (i : ℤ), c.Rel i 0 → s.pt.d i 0 ≫ φ = 0 := by
      intro i hi
      apply Limits.Pi.hom_ext
      intro n
      rw [Category.assoc, Limits.Pi.lift_comp_π, zero_comp]
      exact hφn n i hi
    exact HomologicalComplex.mkHomToSingle φ hφ
  · apply HomologicalComplex.to_single_hom_ext
    change (HomologicalComplex.mkHomToSingle _ _).f 0 ≫
        ((HomologicalComplex.single A c 0).map (Limits.Pi.π F n)).f 0 = (s.proj n).f 0
    rw [HomologicalComplex.mkHomToSingle_f, HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.lift_comp_π_assoc, Iso.hom_inv_id,
      Category.comp_id]
  · apply HomologicalComplex.to_single_hom_ext
    rw [HomologicalComplex.mkHomToSingle_f]
    rw [← cancel_mono (HomologicalComplex.singleObjXSelf c 0 (∏ᶜ F)).hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    apply Limits.Pi.hom_ext
    intro n
    rw [Limits.Pi.lift_comp_π, Category.assoc]
    have hmn := congrArg (fun (f : s.pt ⟶ (CochainComplex.singleFunctor A 0).obj (F n)) => f.f 0)
      (hm n)
    change m.f 0 ≫ ((HomologicalComplex.single A c 0).map (Limits.Pi.π F n)).f 0 = (s.proj n).f 0
      at hmn
    rw [HomologicalComplex.single_map_f_self] at hmn
    have hmn' := congrArg (fun f => f ≫ (HomologicalComplex.singleObjXSelf c 0 (F n)).hom) hmn
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hmn'

set_option backward.isDefEq.respectTransparency false in
/-- Canonical comparison map `H^k(X, ∏_n F_n) →+ ∀ n, H^k(X, F_n)`. -/
def proEtCohomologyPiMap (X : Scheme.{u})
    (F : ℕ → Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) (k : ℕ) :
    Sheaf.H.{u + 1} (∏ᶜ F) k →+ (∀ n : ℕ, Sheaf.H.{u + 1} (F n) k) where
  toFun x n := Sheaf.H.map.{u + 1} (Limits.Pi.π F n) k x
  map_zero' := funext fun n => map_zero (Sheaf.H.map.{u + 1} (Limits.Pi.π F n) k)
  map_add' x y := funext fun n => map_add (Sheaf.H.map.{u + 1} (Limits.Pi.π F n) k) x y

set_option backward.isDefEq.respectTransparency false in
lemma proEtCohomologyPiMap_bijective (X : Scheme.{u})
    (F : ℕ → Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) (k : ℕ) :
    Function.Bijective (proEtCohomologyPiMap X F k) := by
  let A := Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}
  let _ := HasDerivedCategory.standard A
  have _ : HasExactLimitsOfShape (Discrete ℕ) A := proEtAb_hasExactLimitsOfShape_nat X
  have _ : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := A)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q (A := A) (I := ℕ)
  let hFanC := singleFunctorPiIsLimit X F
  let hFanD : IsLimit (Fan.mk ((DerivedCategory.singleFunctor A 0).obj (∏ᶜ F))
      (fun n => (DerivedCategory.singleFunctor A 0).map (Limits.Pi.π F n))) :=
    Fan.isLimitMapConeEquiv DerivedCategory.Q
      (fun n => (CochainComplex.singleFunctor A 0).obj (F n))
      (Fan.mk ((CochainComplex.singleFunctor A 0).obj (∏ᶜ F))
        (fun n => (CochainComplex.singleFunctor A 0).map (Limits.Pi.π F n)))
      (isLimitOfPreserves DerivedCategory.Q hFanC)
  let S_k := shiftFunctor (DerivedCategory A) (k : ℤ)
  have _ : PreservesLimitsOfShape (Discrete ℕ) S_k := inferInstance
  let hFanShift : IsLimit (Fan.mk (((DerivedCategory.singleFunctor A 0).obj (∏ᶜ F))⟦(k : ℤ)⟧)
      (fun n => ((DerivedCategory.singleFunctor A 0).map (Limits.Pi.π F n))⟦(k : ℤ)⟧')) :=
    Fan.isLimitMapConeEquiv S_k
      (fun n => (DerivedCategory.singleFunctor A 0).obj (F n))
      (Fan.mk ((DerivedCategory.singleFunctor A 0).obj (∏ᶜ F))
        (fun n => (DerivedCategory.singleFunctor A 0).map (Limits.Pi.π F n)))
      (isLimitOfPreserves S_k hFanD)
  let constZ : A :=
    (constantSheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1, 0} ℤ))
  constructor
  · intro x y hxy
    apply Abelian.Ext.ext
    apply Fan.IsLimit.hom_ext hFanShift
    intro n
    change x.hom ≫ ((DerivedCategory.singleFunctor A 0).map (Limits.Pi.π F n))⟦(k : ℤ)⟧' =
      y.hom ≫ ((DerivedCategory.singleFunctor A 0).map (Limits.Pi.π F n))⟦(k : ℤ)⟧'
    rw [Abelian.Ext.hom_comp_singleFunctor_map_shift, Abelian.Ext.hom_comp_singleFunctor_map_shift]
    have hpt : Sheaf.H.map.{u + 1} (Limits.Pi.π F n) k x =
        Sheaf.H.map.{u + 1} (Limits.Pi.π F n) k y :=
      congrFun hxy n
    exact congrArg Abelian.Ext.hom hpt
  · intro y
    let s : Fan (fun n => ((DerivedCategory.singleFunctor A 0).obj (F n))⟦(k : ℤ)⟧) :=
      Fan.mk ((DerivedCategory.singleFunctor A 0).obj constZ) (fun n => (y n).hom)
    let u : ShiftedHom ((DerivedCategory.singleFunctor A 0).obj constZ)
        ((DerivedCategory.singleFunctor A 0).obj (∏ᶜ F)) (k : ℤ) :=
      hFanShift.lift s
    let x : Sheaf.H.{u + 1} (∏ᶜ F) k := Abelian.Ext.homEquiv.symm u
    refine ⟨x, funext fun n => ?_⟩
    apply Abelian.Ext.ext
    change (Abelian.Ext.comp x (Abelian.Ext.mk₀.{u + 1} (Limits.Pi.π F n))
      (add_zero k)).hom = (y n).hom
    rw [← Abelian.Ext.hom_comp_singleFunctor_map_shift]
    have hx : x.hom = u := Abelian.Ext.homEquiv.apply_symm_apply u
    rw [hx]
    exact hFanShift.fac s ⟨n⟩

end CohomologyProducts

/-! ## Section 2: Pro-Étale Milnor Sequence on `H¹` -/

section ProEtaleMilnor

private lemma sheafH_map_sub_apply {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
    {F G : Sheaf J AddCommGrpCat.{u + 1}} (f g : F ⟶ G) {k : ℕ} (x : Sheaf.H.{u + 1} F k) :
    Sheaf.H.map.{u + 1} (f - g) k x = Sheaf.H.map.{u + 1} f k x - Sheaf.H.map.{u + 1} g k x := by
  apply eq_sub_of_add_eq
  rw [← Sheaf.H.map_add_apply.{u + 1}, sub_add_cancel]

set_option backward.isDefEq.respectTransparency false in
private lemma surjective_proEtH0_cast (X : Scheme.{u}) [ConnectedSpace X] [Nonempty X]
    (ℓ n : ℕ) :
    Function.Surjective (Sheaf.H.map.{u + 1} (proEtConstCast X ℓ n) 0) := by
  let hT := isTerminal_proEtTerminal X
  let e₀ := Sheaf.H.equiv₀.{u + 1} (proEtConstSheaf X (ZMod (ℓ ^ n))) hT
  let e₁ := Sheaf.H.equiv₀.{u + 1} (proEtConstSheaf X (ZMod (ℓ ^ (n + 1)))) hT
  let iso₀ := proEtConstSheafIsoLocallyConstant X (ULift.{u + 1, 0} (ZMod (ℓ ^ n)))
  let iso₁ := proEtConstSheafIsoLocallyConstant X (ULift.{u + 1, 0} (ZMod (ℓ ^ (n + 1))))
  intro y
  let f : LocallyConstant X (ULift.{u + 1, 0} (ZMod (ℓ ^ n))) :=
    iso₀.hom.hom.app (op (proEtTerminal X)) (e₀ y)
  let x₀ : X := Classical.arbitrary X
  obtain ⟨c, hc⟩ := ZMod.ringHom_surjective
    (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))) (f x₀).down
  let g : LocallyConstant X (ULift.{u + 1, 0} (ZMod (ℓ ^ (n + 1)))) :=
    LocallyConstant.const X (ULift.up c)
  refine ⟨e₁.symm (iso₁.inv.hom.app (op (proEtTerminal X)) g), ?_⟩
  apply e₀.injective
  rw [← Sheaf.H.equiv₀_naturality.{u + 1}, e₁.apply_symm_apply]
  have hinj : Function.Injective (iso₀.hom.hom.app (op (proEtTerminal X))) := fun a b hab => by
    have ha : iso₀.inv.hom.app (op (proEtTerminal X)) (iso₀.hom.hom.app (op (proEtTerminal X)) a) =
        a := ConcreteCategory.congr_hom (congrArg (fun τ => τ.hom.app (op (proEtTerminal X)))
          iso₀.hom_inv_id) a
    have hb : iso₀.inv.hom.app (op (proEtTerminal X)) (iso₀.hom.hom.app (op (proEtTerminal X)) b) =
        b := ConcreteCategory.congr_hom (congrArg (fun τ => τ.hom.app (op (proEtTerminal X)))
          iso₀.hom_inv_id) b
    rw [← ha, ← hb, hab]
  apply hinj
  have hnat := proEtConstSheafIsoLocallyConstant_naturality X (zmodPowCastHom.{u} ℓ n).hom
  have hpt := ConcreteCategory.congr_hom (congrArg (fun τ => τ.hom.app (op (proEtTerminal X))) hnat)
    (iso₁.inv.hom.app (op (proEtTerminal X)) g)
  have hinv_hom : iso₁.inv.hom.app (op (proEtTerminal X)) ≫
      iso₁.hom.hom.app (op (proEtTerminal X)) = 𝟙 _ :=
    congrArg (fun τ => τ.hom.app (op (proEtTerminal X))) iso₁.inv_hom_id
  have hinv : iso₁.hom.hom.app (op (proEtTerminal X))
      (iso₁.inv.hom.app (op (proEtTerminal X)) g) =
      (g : (proEtLocallyConstantSheaf X (ULift.{u + 1, 0} (ZMod (ℓ ^ (n + 1))))).obj.obj
        (op (proEtTerminal X))) :=
    ConcreteCategory.congr_hom hinv_hom g
  change (iso₀.hom.hom.app (op (proEtTerminal X)))
      ((proEtConstCast X ℓ n).hom.app (op (proEtTerminal X))
        (iso₁.inv.hom.app (op (proEtTerminal X)) g)) = f
  change (iso₀.hom.hom.app (op (proEtTerminal X)))
      ((proEtConstCast X ℓ n).hom.app (op (proEtTerminal X))
        (iso₁.inv.hom.app (op (proEtTerminal X)) g)) =
    (proEtLocallyConstantMap X (zmodPowCastHom.{u} ℓ n).hom).hom.app (op (proEtTerminal X))
      (iso₁.hom.hom.app (op (proEtTerminal X)) (iso₁.inv.hom.app (op (proEtTerminal X)) g)) at hpt
  rw [hpt, hinv]
  rw [f.eq_const x₀]
  exact LocallyConstant.ext fun _ => congrArg ULift.up hc

set_option backward.isDefEq.respectTransparency false in
private lemma surjective_proEtMilnor_H0_g (X : Scheme.{u}) [ConnectedSpace X] [Nonempty X]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (red : ∀ n : ℕ,
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n)))
    (hcompat : ∀ n : ℕ, red (n + 1) ≫ proEtConstCast X ℓ n = red n) :
    Function.Surjective (Sheaf.H.map.{u + 1} (proEtMilnorShortComplex X ℓ red hcompat).g 0) := by
  let F : ℕ → Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
    fun n => proEtConstSheaf X (ZMod (ℓ ^ n))
  let S := proEtMilnorShortComplex X ℓ red hcompat
  let e0 := AddEquiv.ofBijective (proEtCohomologyPiMap X F 0) (proEtCohomologyPiMap_bijective X F 0)
  intro y
  obtain ⟨v, hv⟩ := surjective_pi_sub_shift
    (fun n => Sheaf.H.map.{u + 1} (proEtConstCast X ℓ n) 0)
    (fun n => surjective_proEtH0_cast X ℓ n) (e0 y)
  refine ⟨e0.symm v, ?_⟩
  apply e0.injective
  funext n
  let g_S : ∏ᶜ F ⟶ ∏ᶜ F := S.g
  have hfac : g_S ≫ Limits.Pi.π F n =
      Limits.Pi.π F n - Limits.Pi.π F (n + 1) ≫ proEtConstCast X ℓ n :=
    Limits.Pi.lift_comp_π _ n
  change Sheaf.H.map.{u + 1} (Limits.Pi.π F n) 0 (Sheaf.H.map.{u + 1} g_S 0 (e0.symm v)) = e0 y n
  rw [← Sheaf.H.map_comp_apply.{u + 1} g_S (Limits.Pi.π F n), hfac, sheafH_map_sub_apply,
    Sheaf.H.map_comp_apply.{u + 1}]
  have h1 : Sheaf.H.map.{u + 1} (Limits.Pi.π F n) 0 (e0.symm v) = v n :=
    congrFun (e0.apply_symm_apply v) n
  have h2 : Sheaf.H.map.{u + 1} (Limits.Pi.π F (n + 1)) 0 (e0.symm v) = v (n + 1) :=
    congrFun (e0.apply_symm_apply v) (n + 1)
  rw [h1, h2]
  exact congrFun hv n

set_option backward.isDefEq.respectTransparency false in
/-- Pro-étale Milnor bijection `H¹(X_proét, ℤ_ℓ) ≃ lim_n H¹(X_proét, ℤ/ℓ^n)` for connected
nonempty `X`. -/
theorem proEtMilnor_red_bijective (X : Scheme.{u}) [ConnectedSpace X] [Nonempty X]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (red : ∀ n : ℕ,
      (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf ℓ) ⟶ proEtConstSheaf X (ZMod (ℓ ^ n)))
    (hcompat : ∀ n : ℕ, red (n + 1) ≫ proEtConstCast X ℓ n = red n)
    (hS : (proEtMilnorShortComplex X ℓ red hcompat).ShortExact) :
    Function.Bijective (fun (x : X.EllAdicCohomology ℓ 1) =>
      (⟨fun n => Sheaf.H.map.{u + 1} (red n) 1 x, fun n => by
        rw [← Sheaf.H.map_comp_apply.{u + 1}, hcompat n]⟩ :
        { y : ∀ n : ℕ, Sheaf.H.{u + 1} (proEtConstSheaf X (ZMod (ℓ ^ n))) 1 //
            ∀ n : ℕ, Sheaf.H.map.{u + 1} (proEtConstCast X ℓ n) 1 (y (n + 1)) = y n })) := by
  let F : ℕ → Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
    fun n => proEtConstSheaf X (ZMod (ℓ ^ n))
  let S := proEtMilnorShortComplex X ℓ red hcompat
  let f_S : (sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
      (X.ellAdicSheaf ℓ) ⟶ ∏ᶜ F := S.f
  let g_S : ∏ᶜ F ⟶ ∏ᶜ F := S.g
  let e1 := AddEquiv.ofBijective (proEtCohomologyPiMap X F 1) (proEtCohomologyPiMap_bijective X F 1)
  have hpi_f : ∀ (x : X.EllAdicCohomology ℓ 1) (n : ℕ),
      e1 (Sheaf.H.map.{u + 1} S.f 1 x) n = Sheaf.H.map.{u + 1} (red n) 1 x := by
    intro x n
    let x' : Sheaf.H.{u + 1}
        ((sheafCompose (Scheme.ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
          (X.ellAdicSheaf ℓ)) 1 := x
    change Sheaf.H.map.{u + 1} (Limits.Pi.π F n) 1 (Sheaf.H.map.{u + 1} f_S 1 x') =
      Sheaf.H.map.{u + 1} (red n) 1 x'
    rw [← Sheaf.H.map_comp_apply.{u + 1} f_S (Limits.Pi.π F n) x']
    have hfac : f_S ≫ Limits.Pi.π F n = red n := Limits.Pi.lift_comp_π red n
    rw [hfac]
  constructor
  · intro x₁ x₂ h12
    have hsub0 : Sheaf.H.map.{u + 1} S.f 1 (x₁ - x₂) = 0 := by
      apply e1.injective
      funext n
      rw [map_zero, hpi_f (x₁ - x₂) n, map_sub]
      have hn : Sheaf.H.map.{u + 1} (red n) 1 x₁ = Sheaf.H.map.{u + 1} (red n) 1 x₂ :=
        congrArg (fun z => z.1 n) h12
      rw [hn, sub_self]
      rfl
    obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS (x₁ - x₂) hsub0 (zero_add 1)
    obtain ⟨z, hz⟩ := surjective_proEtMilnor_H0_g X ℓ red hcompat w
    have h0 : x₁ - x₂ = 0 := by
      rw [← hw, ← hz]
      change (z.comp (Abelian.Ext.mk₀.{u + 1} S.g) (add_zero 0)).comp hS.extClass (zero_add 1) = 0
      rw [Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add 1),
        ShortComplex.ShortExact.comp_extClass, Abelian.Ext.comp_zero]
    exact sub_eq_zero.mp h0
  · intro y
    let z : Sheaf.H.{u + 1} (∏ᶜ F) 1 := e1.symm y.1
    have hgz : Sheaf.H.map.{u + 1} S.g 1 z = 0 := by
      apply e1.injective
      funext n
      rw [map_zero]
      change Sheaf.H.map.{u + 1} (Limits.Pi.π F n) 1 (Sheaf.H.map.{u + 1} g_S 1 z) = 0
      rw [← Sheaf.H.map_comp_apply.{u + 1} g_S (Limits.Pi.π F n) z]
      have hfac : g_S ≫ Limits.Pi.π F n =
          Limits.Pi.π F n - Limits.Pi.π F (n + 1) ≫ proEtConstCast X ℓ n :=
        Limits.Pi.lift_comp_π _ n
      rw [hfac, sheafH_map_sub_apply, Sheaf.H.map_comp_apply.{u + 1}]
      have h1 : Sheaf.H.map.{u + 1} (Limits.Pi.π F n) 1 z = y.1 n :=
        congrFun (e1.apply_symm_apply y.1) n
      have h2 : Sheaf.H.map.{u + 1} (Limits.Pi.π F (n + 1)) 1 z = y.1 (n + 1) :=
        congrFun (e1.apply_symm_apply y.1) (n + 1)
      rw [h1, h2, y.2 n, sub_self]
    obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS z hgz
    refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
    change Sheaf.H.map.{u + 1} (red n) 1 x = y.1 n
    rw [← hpi_f x n]
    change e1 (x.comp (Abelian.Ext.mk₀.{u + 1} S.f) (add_zero 1)) n = y.1 n
    rw [hx]
    exact congrFun (e1.apply_symm_apply y.1) n

end ProEtaleMilnor

end SimplyBranched.Conductors.DDMM
