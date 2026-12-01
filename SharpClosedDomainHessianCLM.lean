import SharpOddDiskClosedGraph
import ProjectionActualHolderJets

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder
open RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] {Ω : Set E} {α : ℝ≥0}

private def closedDomainJetExtension {S : Set E} {F : Type*} [Zero F]
    (v : S → F) (x : E) : F := by
  classical
  exact if hx : x ∈ S then v ⟨x, hx⟩ else 0

private theorem closedDomainJetExtension_eq {S : Set E} {F : Type*}
    [Zero F] (v : S → F) (x : S) :
    closedDomainJetExtension v x = v x := by
  simp [closedDomainJetExtension, x.2]

private theorem closedDomainJetExtension_continuousOn
    {S : Set E} {F : Type*} [Zero F] [TopologicalSpace F]
    {v : S → F} (hv : Continuous v) :
    ContinuousOn (closedDomainJetExtension v) S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hv using 1
  funext x
  exact closedDomainJetExtension_eq v x

def closedDomainHessianLinear
    (hUD : UniqueDiffOn ℝ (closure Ω))
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    (hC : ∀ a : X, ContDiffOn ℝ 2 (u a) (closure Ω))
    (hBH : ∀ a : X, IsBoundedHolder α
      (fun x : closure Ω =>
        iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x)) :
    X →ₗ[ℝ] BoundedHolderSpace (X := closure Ω) (F := H) α where
  toFun a := ⟨_, hBH a⟩
  map_add' a b := by
    apply boundedHolderSpace_ext
    intro x
    change iteratedFDerivWithin ℝ 2 (u (a + b)) (closure Ω) x =
      iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x +
        iteratedFDerivWithin ℝ 2 (u b) (closure Ω) x
    rw [iteratedFDerivWithin_congr (hadd a b) x.2 2]
    exact iteratedFDerivWithin_add_apply
      (hC a x x.2) (hC b x x.2) hUD x.2
  map_smul' t a := by
    apply boundedHolderSpace_ext
    intro x
    change iteratedFDerivWithin ℝ 2 (u (t • a)) (closure Ω) x =
      t • iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x
    rw [iteratedFDerivWithin_congr (hsmul t a) x.2 2]
    exact iteratedFDerivWithin_const_smul_apply (hC a x x.2) hUD x.2

omit [CompleteSpace X] in
@[simp]
theorem closedDomainHessianLinear_apply
    (hUD : UniqueDiffOn ℝ (closure Ω))
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    (hC : ∀ a : X, ContDiffOn ℝ 2 (u a) (closure Ω))
    (hBH : ∀ a : X, IsBoundedHolder α
      (fun x : closure Ω =>
        iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x))
    (a : X) (x : closure Ω) :
    closedDomainHessianLinear hUD u hadd hsmul hC hBH a x =
      iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x := rfl

omit [CompleteSpace X] in
theorem closedDomainHessianLinear_seq_closed_graph
    (hΩ : IsOpen Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω))
    (hα : 0 < α)
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    (hC : ∀ a : X, ContDiffOn ℝ 2 (u a) (closure Ω))
    (hBH : ∀ a : X, IsBoundedHolder α
      (fun x : closure Ω =>
        iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x))
    (hJ : ∀ x ∈ Ω, Continuous
      (fun a : X => iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x))
    (fn : ℕ → X) (a : X)
    (L : BoundedHolderSpace (X := closure Ω) (F := H) α)
    (ha : Tendsto fn atTop (𝓝 a))
    (hL : Tendsto
      (fun n => closedDomainHessianLinear hUD u hadd hsmul hC hBH (fn n))
      atTop (𝓝 L)) :
    L = closedDomainHessianLinear hUD u hadd hsmul hC hBH a := by
  let J (b : X) := iteratedFDerivWithin ℝ 1 (u b) (closure Ω)
  let K (b : X) := iteratedFDerivWithin ℝ 2 (u b) (closure Ω)
  let Lext := closedDomainJetExtension (fun x => L x)
  let curry := continuousMultilinearCurryLeftEquiv
    ℝ (fun _ : Fin 2 => E) ℝ
  have hfun :
      TendstoUniformlyOn (fun n => K (fn n)) Lext atTop (closure Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hL) ε hε] with n hn
    intro x hx
    have he : Lext x = L ⟨x, hx⟩ := by
      simp [Lext, closedDomainJetExtension, hx]
    rw [he, dist_comm, dist_eq_norm]
    have hb := norm_boundedHolderSpace_apply_le
      (closedDomainHessianLinear hUD u hadd hsmul hC hBH (fn n) - L)
      ⟨x, hx⟩
    exact hb.trans_lt (by simpa only [dist_eq_norm] using hn)
  have hd (b : X) (x : E) (hx : x ∈ Ω) :
      HasFDerivAt (J b) (curry (K b x)) x := by
    have hxcl : x ∈ closure Ω := subset_closure hx
    have hclnhds : closure Ω ∈ 𝓝 x :=
      mem_of_superset (hΩ.mem_nhds hx) subset_closure
    have h := ((hC b).differentiableOn_iteratedFDerivWithin
      (m := 1) (by norm_num) hUD) x hxcl
    convert! h.hasFDerivWithinAt.hasFDerivAt hclnhds using 1
  have hEq : EqOn Lext (K a) Ω := by
    intro x hx
    have hu := curry.isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hfun.mono subset_closure)
    have hp (y : E) (hy : y ∈ Ω) :
        Tendsto (fun n => J (fn n) y) atTop (𝓝 (J a y)) :=
      ((hJ y hy).tendsto a).comp ha
    have hD := hasFDerivAt_of_tendstoUniformlyOn hΩ hu
      (fun n y hy => hd (fn n) y hy) hp hx
    apply curry.injective
    exact hD.unique (hd a x hx)
  have hcL : ContinuousOn Lext (closure Ω) :=
    closedDomainJetExtension_continuousOn
      ((boundedHolderSpace_holderWith L).continuous hα)
  have hcK : ContinuousOn (K a) (closure Ω) :=
    (hC a).continuousOn_iteratedFDerivWithin le_rfl hUD
  have he := hEq.of_subset_closure hcL hcK subset_closure subset_rfl
  apply boundedHolderSpace_ext
  intro x
  change L x = K a x
  simpa only [Lext, closedDomainJetExtension_eq] using he x.2

def closedDomainHessianCLM
    (hΩ : IsOpen Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω))
    (hα : 0 < α)
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    (hC : ∀ a : X, ContDiffOn ℝ 2 (u a) (closure Ω))
    (hBH : ∀ a : X, IsBoundedHolder α
      (fun x : closure Ω =>
        iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x))
    (hJ : ∀ x ∈ Ω, Continuous
      (fun a : X => iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x)) :
    X →L[ℝ] BoundedHolderSpace (X := closure Ω) (F := H) α :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := closedDomainHessianLinear hUD u hadd hsmul hC hBH)
    (fun fn a L ha hL =>
      closedDomainHessianLinear_seq_closed_graph
        hΩ hUD hα u hadd hsmul hC hBH hJ fn a L ha hL)

@[simp]
theorem closedDomainHessianCLM_apply
    (hΩ : IsOpen Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω))
    (hα : 0 < α)
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    (hC : ∀ a : X, ContDiffOn ℝ 2 (u a) (closure Ω))
    (hBH : ∀ a : X, IsBoundedHolder α
      (fun x : closure Ω =>
        iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x))
    (hJ : ∀ x ∈ Ω, Continuous
      (fun a : X => iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x))
    (a : X) (x : closure Ω) :
    closedDomainHessianCLM hΩ hUD hα u hadd hsmul hC hBH hJ a x =
      iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x := rfl

theorem exists_closedDomainHessianCLM
    (hΩ : IsOpen Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω))
    (hα : 0 < α)
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    (hC : ∀ a : X, ContDiffOn ℝ 2 (u a) (closure Ω))
    (hBH : ∀ a : X, IsBoundedHolder α
      (fun x : closure Ω =>
        iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x))
    (hJ : ∀ x ∈ Ω, Continuous
      (fun a : X => iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x)) :
    ∃ T : X →L[ℝ] BoundedHolderSpace (X := closure Ω) (F := H) α,
      ∀ (a : X) (x : closure Ω),
        T a x = iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x := by
  refine ⟨closedDomainHessianCLM hΩ hUD hα u hadd hsmul hC hBH hJ, ?_⟩
  intro a x
  exact closedDomainHessianCLM_apply hΩ hUD hα u hadd hsmul hC hBH hJ a x

theorem actualC2HolderBound_hessian_isBoundedHolder
    {α : ℝ≥0} {S : Set E} {v : E → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hb : ActualC2HolderBound (α : ℝ) S v A) :
    IsBoundedHolder α
      (fun x : S => iteratedFDerivWithin ℝ 2 v S x) := by
  have hh : HolderWith (Real.toNNReal A) α
      (fun x : S => iteratedFDerivWithin ℝ 2 v S x) := by
    intro x y
    rw [edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
    change ENNReal.ofReal
        (dist (iteratedFDerivWithin ℝ 2 v S x)
          (iteratedFDerivWithin ℝ 2 v S y)) ≤
      ENNReal.ofReal A * ENNReal.ofReal (dist x y ^ (α : ℝ))
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    simpa only [dist_eq_norm, Subtype.dist_eq] using
      (hb.2.2 x x.2 y y.2).2.2
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [eSupNormOn_le]
    intro x _
    exact ENNReal.ofReal_le_ofReal (hb.2.1 x x.2).2.2
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top hh.eHolderNorm_le

theorem exists_closedDomainHessianCLM_of_actualBound
    (hΩ : IsOpen Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω))
    (hα : 0 < α)
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X),
      EqOn (u (t • a)) (t • u a) (closure Ω))
    (hB : ∀ a : X, ∃ A : ℝ,
      0 ≤ A ∧ ActualC2HolderBound (α : ℝ) (closure Ω) (u a) A)
    (hJ : ∀ x ∈ Ω, Continuous
      (fun a : X => iteratedFDerivWithin ℝ 1 (u a) (closure Ω) x)) :
    ∃ T : X →L[ℝ] BoundedHolderSpace (X := closure Ω) (F := H) α,
      ∀ (a : X) (x : closure Ω),
        T a x = iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x := by
  have hC : ∀ a : X, ContDiffOn ℝ 2 (u a) (closure Ω) := by
    intro a
    obtain ⟨A, _, hb⟩ := hB a
    exact hb.1
  have hBH : ∀ a : X, IsBoundedHolder α
      (fun x : closure Ω =>
        iteratedFDerivWithin ℝ 2 (u a) (closure Ω) x) := by
    intro a
    obtain ⟨A, hA, hb⟩ := hB a
    exact actualC2HolderBound_hessian_isBoundedHolder hA hb
  exact exists_closedDomainHessianCLM hΩ hUD hα u hadd hsmul hC hBH hJ

end RadialPower.SharpSchauder
