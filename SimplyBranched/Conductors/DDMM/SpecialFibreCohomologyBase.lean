/-
Copyright (c) 2026 SimplyBranched Formalisation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SimplyBranched.Conductors.DDMM.SpecialFibreStalkExactness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointDirectSumCohomology
public import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Special-Fibre Étale Cohomology: Foundational Identifications

For a semistable model `M : SemistableModel p L H` with special fibre `X₀ = M.specialFibre` and any
commutative ring `Λ`, this module establishes the foundational cohomology identifications used by
`SimplyBranched.Conductors.DDMM.SpecialFibreCohomology`:
1. `bijective_constantSheafAdj_unit_of_connected` and `etaleH0ConnectedEquiv : H⁰(W, Λ) ≃ₗ[Λ] Λ`
   for any connected scheme `W`.
2. `sheafHIntegralPushforwardEquiv : H^q(Y, f_* F) ≃+ H^q(X, F)` for any integral morphism `f`.
3. `sheafHBiproductEquiv : H^q(X, ⨁ F) ≃+ ∀ i, H^q(X, F i)` and vanishing
   `subsingleton_sheafH_normX3` in degrees `q ≥ 1`.
4. `normX2HqEquiv`, `normX2H0Equiv`, `normX3H0Equiv`, and the `H⁰` boundary identification
   `normShortComplex_H0_g_eq_coboundary`.
-/

@[expose] public noncomputable section

namespace SimplyBranched.Conductors.DDMM

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology
open SimplyBranched SimplyBranched.WildConductor SimplyBranched.Conductors

universe u

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section CohomologyIdentifications

variable {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {L : IntermediateField K (NormedAlgCl K)} [FiniteDimensional K L]
  {H : SmoothCurve K}

/-- On any connected scheme `W`, the unit `A ⟶ Γ(W, A_W)` of the constant-sheaf adjunction is
bijective. -/
theorem bijective_constantSheafAdj_unit_of_connected (W : Scheme.{u}) [ConnectedSpace W]
    (A : AddCommGrpCat.{u + 1}) :
    Function.Bijective ((smallEtaleConstantAdj W).unit.app A) := by
  let B := BigEtaleSite.containing W; have hW : B.Contains W := BigEtaleSite.contains_containing W
  let bW : B.Scheme := B.obj W hW; let J := SmallEtale.topology B W hW
  let ρ := (SmallEtale.sheafEquiv B W hW AddCommGrpCat.{u + 1}).inverse
  let F := ρ.obj (etaleConstObj W A); let Uf : SmallEtale B W hW := SmallEtale.final B W hW
  let val (s : F.obj.obj (op Uf)) (y : GeometricPoint W) : A :=
    (constStalkIso B bW y A).hom
      (colimit.ι ((Functor.Elements.π (geometricPointFiber B W hW y)).op ⋙ F.obj)
        (op (Functor.elementsMk _ Uf ⟨y.hom, Category.comp_id _⟩)) s)
  have hval_unit : ∀ (a : A) (y : GeometricPoint W), val ((smallEtaleConstantAdj W).unit.app A a) y = a :=
    fun a y => by
      rw [smallEtaleConstantAdj_unit_app]
      exact constStalkIso_germ B bW y A (Functor.elementsMk _ Uf ⟨y.hom, Category.comp_id _⟩) a
  have hloc : ∀ (s : F.obj.obj (op Uf)) (y : GeometricPoint W),
      ∃ O : Set W, IsOpen O ∧ y.hom default ∈ O ∧
        ∀ y' : GeometricPoint W, y'.hom default ∈ O → val s y' = val s y := by
    intro s y; let a := val s y
    let Dy := (Functor.Elements.π (geometricPointFiber B W hW y)).op ⋙ F.obj
    let eU := Functor.elementsMk (geometricPointFiber B W hW y) Uf ⟨y.hom, Category.comp_id _⟩
    have hsame : colimit.ι Dy (op eU) s = colimit.ι Dy (op eU) ((smallEtaleConstantAdj W).unit.app A a) :=
      (constStalkIso B bW y A).addCommGroupIsoToAddEquiv.injective (hval_unit a y).symm
    let Φy := geometricPointSitePoint B W hW y
    have _ : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{u + 1}) :=
      preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} _
    obtain ⟨V, g, qV, _, hsec⟩ := (Φy.toPresheafFiber_eq_iff' Uf eU.2 _ _).mp hsame
    have _ : Etale (B.inclusion.map V.obj.hom) := V.property
    refine ⟨Set.range (B.inclusion.map V.obj.hom), (B.inclusion.map V.obj.hom).isOpenMap.isOpen_range,
      ⟨qV.1 default, by simpa [Scheme.Hom.comp_apply] using congrArg (fun m : y.source ⟶ W => m default) qV.2⟩,
      fun y' ⟨v', hv'⟩ => ?_⟩
    obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (B.inclusion.map V.obj.hom) y'.hom v' hv'
    let Dy' := (Functor.Elements.π (geometricPointFiber B W hW y')).op ⋙ F.obj
    let eV' := Functor.elementsMk (geometricPointFiber B W hW y') V ⟨l, hl⟩
    let eU' := Functor.elementsMk (geometricPointFiber B W hW y') Uf ⟨y'.hom, Category.comp_id _⟩
    have hcol : colimit.ι Dy' (op eU') s = colimit.ι Dy' (op eV') (F.obj.map g.op s) :=
      (ConcreteCategory.congr_hom (colimit.w Dy'
        (Functor.Elements.homMk (x := eV') (y := eU') g (Subtype.ext (by
          have h1 : B.inclusion.map g.hom.left = B.inclusion.map V.obj.hom :=
            congrArg B.inclusion.map ((Category.comp_id g.hom.left).symm.trans (Over.w g.hom))
          exact (congrArg (l ≫ ·) h1).trans hl))).op) s).symm
    have hsec_a : F.obj.map g.op ((smallEtaleConstantAdj W).unit.app A a) =
        (toSheafify W.smallEtaleTopology ((Functor.const _).obj A)).app
          (op ((SmallEtale.toEtaleSite B W hW).obj V)) a := by
      rw [smallEtaleConstantAdj_unit_app]
      have hnat := (toSheafify W.smallEtaleTopology ((Functor.const _).obj A)).naturality
        ((SmallEtale.toEtaleSite B W hW).map g).op
      simp only [Functor.const_obj_map] at hnat
      exact ((ConcreteCategory.congr_hom hnat a).trans (ConcreteCategory.comp_apply _ _ a)).symm
    exact (congrArg (constStalkIso B bW y' A).hom
      (hcol.trans (congrArg (colimit.ι Dy' (op eV')) (hsec.trans hsec_a)))).trans
      (constStalkIso_germ B bW y' A eV' a)
  constructor
  · intro a₁ a₂ ha; obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
    simpa [hval_unit] using congrArg (fun s => val s (GeometricPoint.ofPoint W w₀)) ha
  · intro s; obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
    let a₀ : A := val s (GeometricPoint.ofPoint W w₀)
    have hopen_eq : ∀ a : A, IsOpen {w : W | val s (GeometricPoint.ofPoint W w) = a} := fun a => by
      rw [isOpen_iff_mem_nhds]; intro w hw
      obtain ⟨O, hO, hwO, hconst⟩ := hloc s (GeometricPoint.ofPoint W w)
      rw [GeometricPoint.ofPoint_liesOver] at hwO
      refine Filter.mem_of_superset (hO.mem_nhds hwO) fun w' hw' => ?_
      change val s (GeometricPoint.ofPoint W w') = a
      rw [hconst (GeometricPoint.ofPoint W w') (by simpa [GeometricPoint.ofPoint_liesOver] using hw'), hw]
    have hclopen : IsClopen {w : W | val s (GeometricPoint.ofPoint W w) = a₀} := by
      refine ⟨?_, hopen_eq a₀⟩; rw [← isOpen_compl_iff]
      have hcompl : ({w : W | val s (GeometricPoint.ofPoint W w) = a₀})ᶜ =
          ⋃ (a : A) (_ : a ≠ a₀), {w : W | val s (GeometricPoint.ofPoint W w) = a} := by
        ext w; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        constructor
        · intro h; exact ⟨val s (GeometricPoint.ofPoint W w), h, rfl⟩
        · rintro ⟨a, ha, hwa⟩ h; exact ha (hwa.symm.trans h)
      rw [hcompl]; exact isOpen_iUnion fun a => isOpen_iUnion fun _ => hopen_eq a
    have huniv : {w : W | val s (GeometricPoint.ofPoint W w) = a₀} = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨w₀, rfl⟩)
    refine ⟨a₀, ?_⟩
    let Z : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} ℤ)
    let adjB := constantSheafAdj J AddCommGrpCat.{u + 1} (SmallEtale.finalIsTerminal B W hW)
    let ψ₁ : Z ⟶ F.obj.obj (op Uf) := AddCommGrpCat.ofHom
      (AddMonoidHom.mk' (fun n => n.down • (smallEtaleConstantAdj W).unit.app A a₀) (fun _ _ => add_zsmul _ _ _))
    let ψ₂ : Z ⟶ F.obj.obj (op Uf) := AddCommGrpCat.ofHom
      (AddMonoidHom.mk' (fun n => n.down • s) (fun _ _ => add_zsmul _ _ _))
    let φ₁ : (constantSheaf J AddCommGrpCat.{u + 1}).obj Z ⟶ F := (adjB.homEquiv Z F).symm ψ₁
    let φ₂ : (constantSheaf J AddCommGrpCat.{u + 1}).obj Z ⟶ F := (adjB.homEquiv Z F).symm ψ₂
    have hφ_eval : ∀ (ψ : Z ⟶ F.obj.obj (op Uf)) (n : Z),
        ((adjB.homEquiv Z F).symm ψ).hom.app (op Uf)
          ((toSheafify J ((Functor.const _).obj Z)).app (op Uf) n) = ψ n := fun ψ n => by
      have h := (adjB.homEquiv Z F).apply_symm_apply ψ; rw [Adjunction.homEquiv_unit] at h
      have hunit : adjB.unit.app Z = (toSheafify J ((Functor.const _).obj Z)).app (op Uf) := by
        change ((constantPresheafAdj AddCommGrpCat.{u + 1} (SmallEtale.finalIsTerminal B W hW)).comp
          (sheafificationAdjunction J AddCommGrpCat.{u + 1})).unit.app Z = _
        rw [Adjunction.comp_unit_app, constantPresheafAdj_unit_app, Category.id_comp]; rfl
      exact ConcreteCategory.congr_hom
        ((congrArg (· ≫ ((adjB.homEquiv Z F).symm ψ).hom.app (op Uf)) hunit.symm).trans h) n
    have hφ_eq : φ₁ = φ₂ := by
      apply (jointlyFaithful_etaleStalkSheafFiber.{u, 0} B W hW).map_injective; intro y
      have hval_y : val s y = a₀ := by
        let w := y.hom default; obtain ⟨O, _, hwO, hconst⟩ := hloc s (GeometricPoint.ofPoint W w)
        rw [GeometricPoint.ofPoint_liesOver] at hwO
        exact (hconst y hwO).trans ((Set.ext_iff.mp huniv w).mpr trivial)
      let Dy := (Functor.Elements.π (geometricPointFiber B W hW y)).op ⋙ F.obj
      let eUy : (geometricPointFiber B W hW y).Elements := Functor.elementsMk _ Uf ⟨y.hom, Category.comp_id _⟩
      let Φy := geometricPointSitePoint B W hW y
      apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
      refine ((Sites.constantSheafFiberNatIso Φy).app Z).addCommGroupIsoToAddEquiv.symm.surjective.forall.mpr ?_
      intro n; apply (constStalkIso B bW y A).addCommGroupIsoToAddEquiv.injective
      have hstalk_eval : ∀ (ψ : Z ⟶ F.obj.obj (op Uf)),
          ((Φy.sheafFiber (A := AddCommGrpCat.{u + 1})).map ((adjB.homEquiv Z F).symm ψ))
              ((Sites.constantSheafFiberNatIso Φy).inv.app Z n) = colimit.ι Dy (op eUy) (ψ n) := fun ψ => by
        rw [constantSheafFiberNatIso_inv_app_apply B bW y Z Uf eUy.2 n]
        exact (Φy.toPresheafFiber_naturality_apply ((adjB.homEquiv Z F).symm ψ).hom Uf eUy.2 _).trans
          (congrArg (Φy.toPresheafFiber Uf eUy.2 F.obj) (hφ_eval ψ n))
      have hzsmul : ∀ u : F.obj.obj (op Uf),
          (constStalkIso B bW y A).hom (colimit.ι Dy (op eUy) (n.down • u)) = n.down • val u y := fun u =>
        (congrArg (constStalkIso B bW y A).hom ((colimit.ι Dy (op eUy)).hom.map_zsmul n.down u)).trans
          ((constStalkIso B bW y A).hom.hom.map_zsmul n.down _)
      exact ((congrArg (constStalkIso B bW y A).hom (hstalk_eval ψ₁)).trans
        ((hzsmul _).trans (congrArg (n.down • ·) ((hval_unit a₀ y).trans hval_y.symm)))).trans
        ((congrArg (constStalkIso B bW y A).hom (hstalk_eval ψ₂)).trans (hzsmul s)).symm
    have hψ : ψ₁ = ψ₂ := by
      have h := congrArg (adjB.homEquiv Z F) hφ_eq; rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact (one_zsmul ((smallEtaleConstantAdj W).unit.app A a₀)).symm.trans
      ((ConcreteCategory.congr_hom hψ (ULift.up (1 : ℤ))).trans (one_zsmul s))

/-- `H⁰(W, Λ) ≃ₗ[Λ] Λ` for any connected scheme `W`. -/
def etaleH0ConnectedEquiv (W : Scheme.{u}) [ConnectedSpace W] (Λ : Type) [CommRing Λ] :
    Sheaf.H.{u + 1} (etaleConstSheaf W Λ) 0 ≃ₗ[Λ] Λ :=
  have _ : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) := ⟨fun _ => inferInstance⟩
  let hT : IsTerminal (Scheme.Etale.mk (𝟙 W)) := MorphismProperty.Over.mkIdTerminal _ _
  let eU : AddCommGrpCat.of (ULift.{u + 1, 0} Λ) ≃+
      (etaleConstSheaf W Λ).obj.obj (op (Scheme.Etale.mk (𝟙 W))) :=
    AddEquiv.ofBijective ((smallEtaleConstantAdj W).unit.app _).hom (bijective_constantSheafAdj_unit_of_connected W _)
  { toAddEquiv := (Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT).trans (eU.symm.trans AddEquiv.ulift)
    map_smul' := fun r x => by
      change (eU.symm (Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT
        (Sheaf.H.map.{u + 1} (etaleConstSheafSMul W Λ r) 0 x))).down =
        r * (eU.symm (Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT x)).down
      rw [← Sheaf.H.equiv₀_naturality]
      have h1 := ConcreteCategory.congr_hom ((smallEtaleConstantAdj W).unit.naturality (etaleSMulHom.{u} Λ r))
        (eU.symm (Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT x))
      have h2 : eU (etaleSMulHom.{u} Λ r (eU.symm (Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT x))) =
          (etaleConstSheafSMul W Λ r).hom.app (op (Scheme.Etale.mk (𝟙 W)))
            (Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT x) :=
        h1.trans (congrArg ((etaleConstSheafSMul W Λ r).hom.app (op (Scheme.Etale.mk (𝟙 W)))) (eU.apply_symm_apply _))
      rw [← h2, eU.symm_apply_apply]; rfl }

/-- Counit `f⁻¹ f_* F ⟶ F` of `smallEtaleAdjunctionAb f` with codomain typed directly as `F`
(avoiding `(𝟭 _).obj F` mismatches in `Sheaf.H` / `HasExt`). -/
abbrev smallEtaleCounit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (smallEtalePullbackAb f).obj ((smallEtalePushforwardAb f).obj F) ⟶ F :=
  (smallEtaleAdjunctionAb f).counit.app F

theorem bijective_etaleCohomologyPullback_counit {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    Function.Bijective (etaleCohomologyPullback f (smallEtaleCounit f F) q) := by
  have hex := (exactFunctor_iff _).mp (smallEtalePushforwardAb_exact_of_isIntegralHom f)
  let CY := Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}
  let CX := Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
  let Z : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let cZ : CY := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj Z
  let eExt := @Stacks.ExtAdjunction.extMap CY _ _ CX _ _
    (smallEtalePullbackAb f) (smallEtalePushforwardAb f) (smallEtaleAdjunctionAb f)
    (smallEtalePullbackAb_additive f) (smallEtalePullbackAb_preservesFiniteLimits f)
    (smallEtalePullbackAb_preservesFiniteColimits f)
    (Stacks.EtaleCohomology.smallEtaleAbSheaf_hasExt Y)
    (Stacks.EtaleCohomology.smallEtaleAbSheaf_hasExt X) cZ F q
  let ePre := (Abelian.Ext.mk₀.{u + 1} ((smallEtalePullbackAbConstantIso f).inv.app Z)).precomp
    (a := q) (b := q) F (zero_add q)
  have hfun : ⇑(etaleCohomologyPullback f (smallEtaleCounit f F) q) = ⇑ePre ∘ ⇑eExt := by
    funext x; rw [etaleCohomologyPullback_apply, Function.comp_apply]
    dsimp only [ePre, eExt]; rw [Stacks.ExtAdjunction.precomp_apply, Stacks.ExtAdjunction.extMap_apply]
  rw [hfun]
  exact (@Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso CX _ _
      (Stacks.EtaleCohomology.smallEtaleAbSheaf_hasExt X)
      _ _ F ((smallEtalePullbackAbConstantIso f).inv.app Z) inferInstance q).comp
    (@Stacks.ExtAdjunction.extMap_bijective CY _ _ CX _ _
      (smallEtalePullbackAb f) (smallEtalePushforwardAb f) (smallEtaleAdjunctionAb f)
      (smallEtalePullbackAb_additive f) (smallEtalePullbackAb_preservesFiniteLimits f)
      (smallEtalePullbackAb_preservesFiniteColimits f)
      (Stacks.EtaleCohomology.smallEtaleAbSheaf_hasExt Y)
      (Stacks.EtaleCohomology.smallEtaleAbSheaf_hasExt X)
      (smallEtalePushforwardAb_additive f) hex.1 hex.2 (smallEtaleAbSheaf_enoughInjectives X) cZ F q)

/-- For an integral morphism `f : X ⟶ Y`, `etaleCohomologyPullback f (counit F) q` is an
additive equivalence `H^q(Y, f_* F) ≃+ H^q(X, F)`. -/
def sheafHIntegralPushforwardEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    Sheaf.H.{u + 1} ((smallEtalePushforwardAb f).obj F) q ≃+ Sheaf.H.{u + 1} F q :=
  { Equiv.ofBijective (etaleCohomologyPullback f (smallEtaleCounit f F) q)
      (bijective_etaleCohomologyPullback_counit f F q) with
    map_add' := (etaleCohomologyPullback f (smallEtaleCounit f F) q).map_add }

lemma sheafHIntegralPushforwardEquiv_apply {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ)
    (x : Sheaf.H.{u + 1} ((smallEtalePushforwardAb f).obj F) q) :
    sheafHIntegralPushforwardEquiv f F q x = etaleCohomologyPullback f (smallEtaleCounit f F) q x := rfl

lemma etaleHqPullback_apply {X Y : Scheme.{u}} (f : Y ⟶ X) (Λ : Type) [CommRing Λ] (q : ℕ)
    (x : Sheaf.H.{u + 1} (etaleConstSheaf X Λ) q) :
    etaleHqPullback f Λ q x = etaleCohomologyPullback f
      ((smallEtalePullbackAbConstantIso f).hom.app (AddCommGrpCat.of (ULift.{u + 1, 0} Λ)) :
        (smallEtalePullbackAb f).obj (etaleConstSheaf X Λ) ⟶ etaleConstSheaf Y Λ) q x := rfl

lemma sheafH_map_zero {X : Scheme.{u}} {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (q : ℕ) (x : Sheaf.H.{u + 1} F q) :
    Sheaf.H.map.{u + 1} (0 : F ⟶ G) q x = 0 := by
  rw [Sheaf.H.map_apply.{u + 1}, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

lemma sheafH_map_sub {X : Scheme.{u}} {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (f g : F ⟶ G) (q : ℕ) (x : Sheaf.H.{u + 1} F q) :
    Sheaf.H.map.{u + 1} (f - g) q x =
      Sheaf.H.map.{u + 1} f q x - Sheaf.H.map.{u + 1} g q x := by
  have h := Sheaf.H.map_add_apply.{u + 1} (f - g) g x
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma sheafH_map_sum {X : Scheme.{u}} {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    {ι : Type*} (s : Finset ι) (m : ι → (F ⟶ G)) (q : ℕ) (x : Sheaf.H.{u + 1} F q) :
    ∑ i ∈ s, Sheaf.H.map.{u + 1} (m i) q x = Sheaf.H.map.{u + 1} (∑ i ∈ s, m i) q x := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, sheafH_map_zero]
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Sheaf.H.map_add_apply.{u + 1}, ih]

theorem sheafHBiproductEquiv_left_inv {X : Scheme.{u}} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (F : ι → Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ)
    (x : Sheaf.H.{u + 1} (⨁ F) q) :
    ∑ i : ι, Sheaf.H.map.{u + 1} (biproduct.ι F i) q (Sheaf.H.map.{u + 1} (biproduct.π F i) q x) =
      x := by
  simp_rw [← Sheaf.H.map_comp_apply.{u + 1}]
  rw [sheafH_map_sum, biproduct.total, Sheaf.H.map_id_apply.{u + 1}]

theorem sheafHBiproductEquiv_right_inv {X : Scheme.{u}} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (F : ι → Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ)
    (y : ∀ i : ι, Sheaf.H.{u + 1} (F i) q) :
    (fun i => Sheaf.H.map.{u + 1} (biproduct.π F i) q
      (∑ j : ι, Sheaf.H.map.{u + 1} (biproduct.ι F j) q (y j))) = y := by
  funext i; rw [map_sum]; simp_rw [← Sheaf.H.map_comp_apply.{u + 1}]
  rw [Finset.sum_eq_single i]
  · rw [biproduct.ι_π_self, Sheaf.H.map_id_apply.{u + 1}]
  · intro j _ hji; rw [biproduct.ι_π_ne F hji, sheafH_map_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `H^q` of a finite biproduct of sheaves is the product of the `H^q`'s. -/
def sheafHBiproductEquiv {X : Scheme.{u}} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (F : ι → Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    Sheaf.H.{u + 1} (⨁ F) q ≃+ (∀ i : ι, Sheaf.H.{u + 1} (F i) q) where
  toFun x i := Sheaf.H.map.{u + 1} (biproduct.π F i) q x
  invFun y := ∑ i : ι, Sheaf.H.map.{u + 1} (biproduct.ι F i) q (y i)
  map_add' x y := funext fun i => (Sheaf.H.map.{u + 1} (biproduct.π F i) q).map_add x y
  left_inv := sheafHBiproductEquiv_left_inv F q
  right_inv := sheafHBiproductEquiv_right_inv F q

/-- Higher cohomology (`q ≥ 1`) of the nodal skyscraper term `(normShortComplex M Λ).X₃` vanishes. -/
theorem subsingleton_sheafH_normX3 (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (q : ℕ) (hq : 1 ≤ q) : Subsingleton (Sheaf.H.{u + 1} (normShortComplex M Λ).X₃ q) := by
  let hsh : StrictlyHenselianLocalRing (residueAlgCl L) :=
    StrictlyHenselianLocalRing.of_isSepClosed (residueAlgCl L)
  have _ : ∀ e : M.graph.E, Subsingleton (Sheaf.H.{u + 1} ((smallEtalePushforwardAb (nodeClosedPoint M e)).obj
      (etaleConstSheaf (Spec (.of (residueAlgCl L))) Λ)) q) := fun e => by
    have _ : Subsingleton (Sheaf.H.{u + 1} (etaleConstSheaf (Spec (.of (residueAlgCl L))) Λ) q) :=
      @Stacks.StrictlyHenselian.subsingleton_etaleCohomology_smallEtaleTopology.{u, u + 1}
        (residueAlgCl L) _ hsh
        (Stacks.EtaleCohomology.smallEtaleAbSheaf_hasExt (Spec (.of (residueAlgCl L))))
        (etaleConstSheaf (Spec (.of (residueAlgCl L))) Λ) q hq
    exact Equiv.subsingleton (sheafHIntegralPushforwardEquiv (nodeClosedPoint M e) _ q).toEquiv
  exact Equiv.subsingleton (sheafHBiproductEquiv _ q).toEquiv

lemma smallEtalePullbackAb_constSheafPushforwardUnit_counit {X Y : Scheme.{u}} (f : Y ⟶ X)
    (A : AddCommGrpCat.{u + 1}) :
    (smallEtalePullbackAb f).map (constSheafPushforwardUnit f A) ≫
      smallEtaleCounit f (etaleConstObj Y A) =
      (smallEtalePullbackAbConstantIso f).hom.app A :=
  ((smallEtaleAdjunctionAb f).homEquiv_counit (etaleConstObj X A) (etaleConstObj Y A)
    (constSheafPushforwardUnit f A)).symm.trans
    (((smallEtaleAdjunctionAb f).homEquiv (etaleConstObj X A) (etaleConstObj Y A)).symm_apply_apply
      ((smallEtalePullbackAbConstantIso f).hom.app A))

lemma etaleHqPullback_eq_pushforward_unit {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIntegralHom f]
    (Λ : Type) [CommRing Λ] (q : ℕ) (x : Sheaf.H.{u + 1} (etaleConstSheaf X Λ) q) :
    sheafHIntegralPushforwardEquiv f (etaleConstSheaf Y Λ) q
        (Sheaf.H.map.{u + 1} (constSheafPushforwardUnit f (AddCommGrpCat.of (ULift.{u + 1, 0} Λ)))
          q x) =
      etaleHqPullback f Λ q x := by
  let A : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  exact (sheafHIntegralPushforwardEquiv_apply f (etaleConstSheaf Y Λ) q _).trans
    ((etaleCohomologyPullback_mk₀_comp f (constSheafPushforwardUnit f A)
        (smallEtaleCounit f (etaleConstObj Y A)) q x).trans
      ((congrArg (fun φ => etaleCohomologyPullback f φ q x)
        (smallEtalePullbackAb_constSheafPushforwardUnit_counit f A)).trans
        (etaleHqPullback_apply f Λ q x).symm))

lemma etaleH0Pullback_connected {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (f : Y ⟶ X) (Λ : Type) [CommRing Λ] (x : Sheaf.H.{u + 1} (etaleConstSheaf X Λ) 0) :
    etaleH0ConnectedEquiv Y Λ (etaleHqPullback f Λ 0 x) = etaleH0ConnectedEquiv X Λ x := by
  obtain ⟨a, rfl⟩ := (etaleH0ConnectedEquiv X Λ).symm.surjective x; rw [LinearEquiv.apply_symm_apply]
  have _ : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) := ⟨fun _ => inferInstance⟩
  let A : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let Z : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let m : Z ⟶ A := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun n => ⟨n.down • a⟩) (fun _ _ => ULift.ext (add_zsmul _ _ _)))
  have hmk : ∀ (W : Scheme.{u}) [ConnectedSpace W],
      (etaleH0ConnectedEquiv W Λ).symm a = Abelian.Ext.mk₀.{u + 1} (etaleConstMap W m) := by
    intro W _; let hT : IsTerminal (Scheme.Etale.mk (𝟙 W)) := MorphismProperty.Over.mkIdTerminal _ _
    apply (Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT).injective
    have hlhs : Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT ((etaleH0ConnectedEquiv W Λ).symm a) =
        (smallEtaleConstantAdj W).unit.app A ⟨a⟩ := (Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT).apply_symm_apply _
    have h1a : (etaleConstMap W m).hom.app (op (Scheme.Etale.mk (𝟙 W))) ((smallEtaleConstantAdj W).unit.app Z ⟨1⟩) =
        (smallEtaleConstantAdj W).unit.app A (m ⟨1⟩) :=
      (ConcreteCategory.congr_hom ((smallEtaleConstantAdj W).unit.naturality m) (ULift.up (1 : ℤ))).symm
    have h3 : (smallEtaleConstantAdj W).unit.app A (m ⟨1⟩) = (smallEtaleConstantAdj W).unit.app A ⟨a⟩ :=
      congrArg ((smallEtaleConstantAdj W).unit.app A) (ULift.ext (one_zsmul a))
    have h2 : Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT (Abelian.Ext.mk₀.{u + 1} (etaleConstMap W m)) =
        (etaleConstMap W m).hom.app (op (Scheme.Etale.mk (𝟙 W))) ((smallEtaleConstantAdj W).unit.app Z ⟨1⟩) := by
      let cW : (constantSheaf W.smallEtaleTopology AddCommGrpCat.{u + 1}).obj Z ⟶ etaleConstSheaf W Λ :=
        etaleConstMap W m
      have hstep : Sheaf.H.equiv₀.{u + 1} (etaleConstSheaf W Λ) hT (Abelian.Ext.mk₀.{u + 1} cW) =
          AddCommGrpCat.uliftZMultiplesAddEquiv _
            (((constantSheafAdj W.smallEtaleTopology AddCommGrpCat.{u + 1} hT).homEquiv Z
              (etaleConstSheaf W Λ)) cW) :=
        congrArg (fun φ => AddCommGrpCat.uliftZMultiplesAddEquiv _
            (((constantSheafAdj W.smallEtaleTopology AddCommGrpCat.{u + 1} hT).homEquiv Z
              (etaleConstSheaf W Λ)) φ))
          (Ext.addEquiv₀.apply_symm_apply cW)
      have hunit : ((constantSheafAdj W.smallEtaleTopology AddCommGrpCat.{u + 1} hT).homEquiv Z
            (etaleConstSheaf W Λ)) cW =
          (smallEtaleConstantAdj W).unit.app Z ≫ cW.hom.app (op (Scheme.Etale.mk (𝟙 W))) :=
        (constantSheafAdj W.smallEtaleTopology AddCommGrpCat.{u + 1} hT).homEquiv_unit Z
          (etaleConstSheaf W Λ) cW
      exact hstep.trans (congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _) hunit)
    exact hlhs.trans (h3.symm.trans (h1a.symm.trans h2.symm))
  have hpull : etaleHqPullback f Λ 0 (Abelian.Ext.mk₀.{u + 1} (etaleConstMap X m)) =
      Abelian.Ext.mk₀.{u + 1} (etaleConstMap Y m) := by
    let ψ : (smallEtalePullbackAb f).obj (etaleConstSheaf X Λ) ⟶ etaleConstSheaf Y Λ :=
      (smallEtalePullbackAbConstantIso f).hom.app A
    have hnat : (smallEtalePullbackAb f).map (etaleConstMap X m) ≫ ψ =
        (smallEtalePullbackAbConstantIso f).hom.app Z ≫ etaleConstMap Y m :=
      (smallEtalePullbackAbConstantIso f).hom.naturality m
    have hcomp : (smallEtalePullbackAbConstantIso f).inv.app Z ≫ (smallEtalePullbackAb f).map (etaleConstMap X m) ≫
        ψ = etaleConstMap Y m :=
      (congrArg ((smallEtalePullbackAbConstantIso f).inv.app Z ≫ ·) hnat).trans
        (Iso.inv_hom_id_app_assoc (smallEtalePullbackAbConstantIso f) Z (etaleConstMap Y m))
    exact (etaleHqPullback_apply f Λ 0 _).trans
      ((etaleCohomologyPullback_mk₀ f ψ (etaleConstMap X m)).trans
        (congrArg Abelian.Ext.mk₀.{u + 1} hcomp))
  exact (congrArg (etaleH0ConnectedEquiv Y Λ)
    ((congrArg (etaleHqPullback f Λ 0) (hmk X)).trans (hpull.trans (hmk Y).symm))).trans
    ((etaleH0ConnectedEquiv Y Λ).apply_symm_apply a)

/-- Identification `H^q(X₀, X₂) ≃+ ∀ v, H^q(C_v, Λ)` for every degree `q`. -/
def normX2HqEquiv (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] (q : ℕ) :
    Sheaf.H.{u + 1} (normShortComplex M Λ).X₂ q ≃+
      (∀ v : M.graph.V, Sheaf.H.{u + 1} (etaleConstSheaf (M.graph.C v).toScheme Λ) q) :=
  (sheafHBiproductEquiv _ q).trans (AddEquiv.piCongrRight fun v =>
    sheafHIntegralPushforwardEquiv (M.norm.ν_v v) (etaleConstSheaf (M.graph.C v).toScheme Λ) q)

lemma normX2HqEquiv_apply (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] (q : ℕ)
    (x : Sheaf.H.{u + 1} (normShortComplex M Λ).X₂ q) (v : M.graph.V) :
    normX2HqEquiv M Λ q x v = sheafHIntegralPushforwardEquiv (M.norm.ν_v v)
      (etaleConstSheaf (M.graph.C v).toScheme Λ) q (Sheaf.H.map.{u + 1}
        (biproduct.π (fun w : M.graph.V => (smallEtalePushforwardAb (M.norm.ν_v w)).obj
          (etaleConstObj (M.graph.C w).toScheme (AddCommGrpCat.of (ULift.{u + 1, 0} Λ)))) v) q x) := rfl

/-- Identification `H⁰(X₀, X₂) ≃+ (V → Λ)`. -/
def normX2H0Equiv (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    Sheaf.H.{u + 1} (normShortComplex M Λ).X₂ 0 ≃+ (M.graph.V → Λ) :=
  (normX2HqEquiv M Λ 0).trans (AddEquiv.piCongrRight fun v => (etaleH0ConnectedEquiv (M.graph.C v).toScheme Λ).toAddEquiv)

lemma normX2H0Equiv_apply (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (x : Sheaf.H.{u + 1} (normShortComplex M Λ).X₂ 0) (v : M.graph.V) :
    normX2H0Equiv M Λ x v = etaleH0ConnectedEquiv (M.graph.C v).toScheme Λ (normX2HqEquiv M Λ 0 x v) := rfl

/-- Identification `H⁰(X₀, X₃) ≃+ (E → Λ)`. -/
def normX3H0Equiv (M : SemistableModel p L H) (Λ : Type) [CommRing Λ] :
    Sheaf.H.{u + 1} (normShortComplex M Λ).X₃ 0 ≃+ (M.graph.E → Λ) :=
  (sheafHBiproductEquiv _ 0).trans (AddEquiv.piCongrRight fun e =>
    (sheafHIntegralPushforwardEquiv (nodeClosedPoint M e) (etaleConstSheaf (Spec (.of (residueAlgCl L))) Λ) 0).trans
      (etaleH0ConnectedEquiv (Spec (.of (residueAlgCl L))) Λ).toAddEquiv)

lemma normX3H0Equiv_apply (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (x : Sheaf.H.{u + 1} (normShortComplex M Λ).X₃ 0) (e : M.graph.E) :
    normX3H0Equiv M Λ x e = etaleH0ConnectedEquiv (Spec (.of (residueAlgCl L))) Λ
      (sheafHIntegralPushforwardEquiv (nodeClosedPoint M e) (etaleConstSheaf (Spec (.of (residueAlgCl L))) Λ) 0
        (Sheaf.H.map.{u + 1} (biproduct.π (fun e' : M.graph.E => (smallEtalePushforwardAb (nodeClosedPoint M e')).obj
          (etaleConstObj (Spec (.of (residueAlgCl L))) (AddCommGrpCat.of (ULift.{u + 1, 0} Λ)))) e) 0 x)) := rfl

lemma smallEtalePullbackAb_counit_comp_pushforwardUnit {X Y Z : Scheme.{u}}
    (pt : X ⟶ Y) (ν : Y ⟶ Z) (ie : X ⟶ Z) (hpt : ie = pt ≫ ν) (A : AddCommGrpCat.{u + 1}) :
    let φ := (smallEtalePushforwardAb ν).map (constSheafPushforwardUnit pt A) ≫
      (smallEtalePushforwardAbComp' pt ν ie hpt).hom.app (etaleConstObj X A)
    (smallEtalePullbackAbComp' pt ν ie hpt).inv.app
        ((smallEtalePushforwardAb ν).obj (etaleConstObj Y A)) ≫
      (smallEtalePullbackAb pt).map (smallEtaleCounit ν (etaleConstObj Y A)) ≫
      ((smallEtalePullbackAbConstantIso pt).hom.app A :
        (smallEtalePullbackAb pt).obj (etaleConstObj Y A) ⟶ etaleConstObj X A) =
    (smallEtalePullbackAb ie).map φ ≫ smallEtaleCounit ie (etaleConstObj X A) := by
  intro φ
  have h1 : (smallEtalePullbackAb ie).map φ ≫ smallEtaleCounit ie (etaleConstObj X A) =
      (smallEtalePullbackAb ie).map
        ((smallEtalePushforwardAb ν).map (constSheafPushforwardUnit pt A)) ≫
      (smallEtalePullbackAbComp' pt ν ie hpt).inv.app
        ((smallEtalePushforwardAb ν).obj ((smallEtalePushforwardAb pt).obj (etaleConstObj X A))) ≫
      (smallEtalePullbackAb pt).map
        (smallEtaleCounit ν ((smallEtalePushforwardAb pt).obj (etaleConstObj X A))) ≫
      smallEtaleCounit pt (etaleConstObj X A) :=
    ((congrArg (· ≫ smallEtaleCounit ie (etaleConstObj X A))
      ((smallEtalePullbackAb ie).map_comp _ _)).trans (Category.assoc _ _ _)).trans
      (congrArg ((smallEtalePullbackAb ie).map
        ((smallEtalePushforwardAb ν).map (constSheafPushforwardUnit pt A)) ≫ ·)
        (smallEtalePullbackAbComp'_inv_counit pt ν ie hpt (etaleConstObj X A)).symm)
  have hnat := (smallEtalePullbackAbComp' pt ν ie hpt).inv.naturality
    ((smallEtalePushforwardAb ν).map (constSheafPushforwardUnit pt A))
  have hcnat : (smallEtalePullbackAb ν).map
        ((smallEtalePushforwardAb ν).map (constSheafPushforwardUnit pt A)) ≫
      smallEtaleCounit ν ((smallEtalePushforwardAb pt).obj (etaleConstObj X A)) =
      smallEtaleCounit ν (etaleConstObj Y A) ≫ constSheafPushforwardUnit pt A :=
    (smallEtaleAdjunctionAb ν).counit.naturality (constSheafPushforwardUnit pt A)
  have h2 : (smallEtalePullbackAb pt).map ((smallEtalePullbackAb ν).map
          ((smallEtalePushforwardAb ν).map (constSheafPushforwardUnit pt A))) ≫
        (smallEtalePullbackAb pt).map (smallEtaleCounit ν _) ≫
        smallEtaleCounit pt (etaleConstObj X A) =
      (smallEtalePullbackAb pt).map (smallEtaleCounit ν (etaleConstObj Y A)) ≫
        (smallEtalePullbackAbConstantIso pt).hom.app A := by
    rw [← Functor.map_comp_assoc, hcnat, Functor.map_comp_assoc,
      smallEtalePullbackAb_constSheafPushforwardUnit_counit pt A]
    rfl
  exact (h1.trans ((((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hnat)).trans
    (Category.assoc _ _ _)).trans
    (congrArg ((smallEtalePullbackAbComp' pt ν ie hpt).inv.app _ ≫ ·) h2))).symm

lemma sheafHIntegralPushforwardEquiv_comp_pushforwardUnit {X Y Z : Scheme.{u}}
    (pt : X ⟶ Y) (ν : Y ⟶ Z) (ie : X ⟶ Z) [IsIntegralHom ν] [IsIntegralHom ie]
    (hpt : ie = pt ≫ ν) (Λ : Type) [CommRing Λ] (q : ℕ)
    (x_v : Sheaf.H.{u + 1} ((smallEtalePushforwardAb ν).obj (etaleConstSheaf Y Λ)) q) :
    let A : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
    let φ := (smallEtalePushforwardAb ν).map (constSheafPushforwardUnit pt A) ≫
      (smallEtalePushforwardAbComp' pt ν ie hpt).hom.app (etaleConstObj X A)
    sheafHIntegralPushforwardEquiv ie (etaleConstSheaf X Λ) q (Sheaf.H.map.{u + 1} φ q x_v) =
      etaleHqPullback pt Λ q (sheafHIntegralPushforwardEquiv ν (etaleConstSheaf Y Λ) q x_v) := by
  intro A φ
  let ψ_pt : (smallEtalePullbackAb pt).obj (etaleConstObj Y A) ⟶ etaleConstObj X A :=
    (smallEtalePullbackAbConstantIso pt).hom.app A
  have h1 : sheafHIntegralPushforwardEquiv ie (etaleConstSheaf X Λ) q (Sheaf.H.map.{u + 1} φ q x_v) =
      etaleCohomologyPullback ie
        ((smallEtalePullbackAb ie).map φ ≫ smallEtaleCounit ie (etaleConstObj X A)) q x_v :=
    (sheafHIntegralPushforwardEquiv_apply ie (etaleConstSheaf X Λ) q _).trans
      (etaleCohomologyPullback_mk₀_comp ie φ (smallEtaleCounit ie (etaleConstObj X A)) q x_v)
  have h2 : etaleHqPullback pt Λ q (sheafHIntegralPushforwardEquiv ν (etaleConstSheaf Y Λ) q x_v) =
      etaleCohomologyPullback ie
        ((smallEtalePullbackAbComp' pt ν ie hpt).inv.app ((smallEtalePushforwardAb ν).obj (etaleConstObj Y A)) ≫
          (smallEtalePullbackAb pt).map (smallEtaleCounit ν (etaleConstObj Y A)) ≫ ψ_pt) q x_v :=
    (etaleHqPullback_apply pt Λ q _).trans
      ((congrArg (etaleCohomologyPullback pt ψ_pt q)
        (sheafHIntegralPushforwardEquiv_apply ν (etaleConstSheaf Y Λ) q x_v)).trans
        (etaleCohomologyPullback_comp pt ν ie hpt
          (smallEtaleCounit ν (etaleConstObj Y A)) ψ_pt q x_v))
  exact h1.trans ((congrArg (fun ψ => etaleCohomologyPullback ie ψ q x_v)
    (smallEtalePullbackAb_counit_comp_pushforwardUnit pt ν ie hpt A).symm).trans h2.symm)

/-- Under `normX2H0Equiv` and `normX3H0Equiv`, `H⁰((normShortComplex M Λ).g)` is `graphCoboundaryM`. -/
lemma normShortComplex_H0_g_eq_coboundary (M : SemistableModel p L H) (Λ : Type) [CommRing Λ]
    (x : Sheaf.H.{u + 1} (normShortComplex M Λ).X₂ 0) :
    normX3H0Equiv M Λ (Sheaf.H.map.{u + 1} (normShortComplex M Λ).g 0 x) =
      graphCoboundaryM M Λ (normX2H0Equiv M Λ x) := by
  let A : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1, 0} Λ)
  let sk := Spec (.of (residueAlgCl L))
  let G_V : M.graph.V → Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1} := fun v =>
    (smallEtalePushforwardAb (M.norm.ν_v v)).obj (etaleConstObj (M.graph.C v).toScheme A)
  let G_E : M.graph.E → Sheaf M.specialFibre.smallEtaleTopology AddCommGrpCat.{u + 1} := fun e =>
    (smallEtalePushforwardAb (nodeClosedPoint M e)).obj (etaleConstObj sk A)
  let x' : Sheaf.H.{u + 1} (⨁ G_V) 0 := x; let g_bi : ⨁ G_V ⟶ ⨁ G_E := (normShortComplex M Λ).g
  funext e; let ie := nodeClosedPoint M e
  have hev : ∀ (v : M.graph.V) (pt : sk ⟶ (M.graph.C v).toScheme) (hpt : ie = pt ≫ M.norm.ν_v v),
      let φ := (smallEtalePushforwardAb (M.norm.ν_v v)).map (constSheafPushforwardUnit pt A) ≫
        (smallEtalePushforwardAbComp' pt (M.norm.ν_v v) ie hpt).hom.app (etaleConstObj sk A)
      etaleH0ConnectedEquiv sk Λ (sheafHIntegralPushforwardEquiv ie (etaleConstSheaf sk Λ) 0
        (Sheaf.H.map.{u + 1} (biproduct.π G_V v ≫ φ) 0 x')) = normX2H0Equiv M Λ x v := by
    intro v pt hpt φ
    let x_v : Sheaf.H.{u + 1} (G_V v) 0 := Sheaf.H.map.{u + 1} (biproduct.π G_V v) 0 x'
    have hm : Sheaf.H.map.{u + 1} (biproduct.π G_V v ≫ φ) 0 x' = Sheaf.H.map.{u + 1} φ 0 x_v :=
      Sheaf.H.map_comp_apply.{u + 1} (biproduct.π G_V v) φ x'
    have hpull : sheafHIntegralPushforwardEquiv ie (etaleConstSheaf sk Λ) 0
          (Sheaf.H.map.{u + 1} (biproduct.π G_V v ≫ φ) 0 x') =
        etaleHqPullback pt Λ 0
          (sheafHIntegralPushforwardEquiv (M.norm.ν_v v) (etaleConstSheaf (M.graph.C v).toScheme Λ) 0 x_v) :=
      (congrArg (sheafHIntegralPushforwardEquiv ie (etaleConstSheaf sk Λ) 0) hm).trans
        (sheafHIntegralPushforwardEquiv_comp_pushforwardUnit pt (M.norm.ν_v v) ie hpt Λ 0 x_v)
    have h2 : etaleH0ConnectedEquiv (M.graph.C v).toScheme Λ
          (sheafHIntegralPushforwardEquiv (M.norm.ν_v v) (etaleConstSheaf (M.graph.C v).toScheme Λ) 0 x_v) =
        normX2H0Equiv M Λ x v :=
      (congrArg (etaleH0ConnectedEquiv (M.graph.C v).toScheme Λ) (normX2HqEquiv_apply M Λ 0 x v).symm).trans
        (normX2H0Equiv_apply M Λ x v).symm
    exact (congrArg (etaleH0ConnectedEquiv sk Λ) hpull).trans
      ((etaleH0Pullback_connected pt Λ _).trans h2)
  have hg_e : g_bi ≫ biproduct.π G_E e = normEvDst M A e - normEvSrc M A e :=
    biproduct.lift_π (fun e' => normEvDst M A e' - normEvSrc M A e') e
  have hmap_e : Sheaf.H.map.{u + 1} (biproduct.π G_E e) 0 (Sheaf.H.map.{u + 1} g_bi 0 x') =
      Sheaf.H.map.{u + 1} (normEvDst M A e) 0 x' - Sheaf.H.map.{u + 1} (normEvSrc M A e) 0 x' :=
    (Sheaf.H.map_comp_apply.{u + 1} g_bi (biproduct.π G_E e) x').symm.trans
      ((congrArg (fun m => Sheaf.H.map.{u + 1} m 0 x') hg_e).trans
        (sheafH_map_sub (normEvDst M A e) (normEvSrc M A e) 0 x'))
  let eqv := (sheafHIntegralPushforwardEquiv ie (etaleConstSheaf sk Λ) 0).trans (etaleH0ConnectedEquiv sk Λ).toAddEquiv
  exact (normX3H0Equiv_apply M Λ (Sheaf.H.map.{u + 1} (normShortComplex M Λ).g 0 x) e).trans
    (((congrArg eqv hmap_e).trans (eqv.map_sub _ _)).trans (congrArg₂ (· - ·)
      (hev (M.graph.dst e) (pDstPoint M e) (pDstPoint_comp_ν M e).symm)
      (hev (M.graph.src e) (pSrcPoint M e) (pSrcPoint_comp_ν M e).symm)))

end CohomologyIdentifications

end SimplyBranched.Conductors.DDMM
