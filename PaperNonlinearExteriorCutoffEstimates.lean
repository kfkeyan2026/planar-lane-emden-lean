import PaperNonlinearExteriorCommutatorHolder
import PaperBoundedPoissonHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity
open SchauderBridge BoundaryGeometry.HolderGeometry
local notation "E" => PlanarPDE.Plane

/-- Geometric and coefficient control of a cutoff whose derivatives lie
strictly inside the original domain. The common radii and coefficient bound
allow this certificate to vary with the concentration centers. -/
structure ExteriorCutoffControl (Ω : Set E) (α R d K : ℝ) (η : E→ℝ) where
  region : Set E
  supportSet : Set E
  buffer : Set E
  region_open : IsOpen region
  region_subset : region⊆Ω
  support_subset : supportSet⊆buffer
  neighborhood : ∀x∈supportSet,∀y,dist x y≤d→y∈buffer
  interior_balls : ∀x∈buffer,ball x (8*R)⊆region
  smooth : ContDiff ℝ 2 η
  value_bound : ∀x,|η x|≤K
  value_holder : ∀x y,|η x-η y|≤K*dist x y^α
  derivatives_zero : ∀x∉supportSet,fderiv ℝ η x=0 ∧ Laplacian.laplacian η x=0
  coefficient_bound : ∀x,‖fderiv ℝ η x‖+|Laplacian.laplacian η x|≤K
  coefficient_holder : ∀x y,‖fderiv ℝ η x-fderiv ℝ η y‖+
    |Laplacian.laplacian η x-Laplacian.laplacian η y|≤K*dist x y^α

theorem ExteriorCutoffControl.support_in_domain {Ω : Set E} {α R d K : ℝ}
    {η : E→ℝ} (hR : 0<R) (a : ExteriorCutoffControl Ω α R d K η) :
    a.supportSet⊆Ω := by
  intro x hx
  exact a.region_subset (a.interior_balls x (a.support_subset hx) (mem_ball_self (by positivity)))

/-- The two cutoff stages use one constant fixed before the cutoff and
solution. Bounded localized sources give closed value Holder control;
Holder localized sources give actual closed C2 Holder control. -/
theorem cutoff_poisson_uniform_estimates (D : PlanarPDE.Domain)
    {α₀ α : ℝ≥0} (hg : ∀x∈frontier D.region,C2alphaGraphBoundaryAt α₀ D.region x)
    (hα : 0<α) (hα1 : α<1) (hα₀ : α≤α₀)
    {R d K : ℝ} (hR : 0<R) (hR1 : R≤1) (hd : 0<d) (hK : 0≤K) :
    ∃C>0,∀η : E→ℝ,∀a : ExteriorCutoffControl D.region (α:ℝ) R d K η,
      ∀f u : E→ℝ,ContinuousOn f (closure D.region) →
      ContDiffOn ℝ 1 u (closure D.region) → EqOn u 0 (frontier D.region) →
      ContDiffOn ℝ 2 u D.region → (∀x∈D.region,-Laplacian.laplacian u x=f x) →
      ∀A M : ℝ,0≤A → 0≤M →
      (∀x∈closure D.region,|η x*f x|≤A) →
      (∀x∈a.region,|u x|≤M) → (∀x∈a.region,|Laplacian.laplacian u x|≤M) →
      (∃F : OriginalHolderData D α,(∀x : closure D.region,F x=η x*u x) ∧ ‖F‖≤C*(A+M)) ∧
      ((∀x∈closure D.region,∀y∈closure D.region,|η x*f x-η y*f y|≤A*dist x y^(α:ℝ)) →
        ActualC2HolderBound (α:ℝ) (closure D.region) (fun x=>η x*u x) (C*(A+M))) := by
  let hC2 := fun x hx=>(hg x hx).to_C2
  obtain ⟨B,hB,hcomm⟩ := exterior_commutator_holder_of_balls hR hR1 hd
    (show 0<(α:ℝ) from hα) (show (α:ℝ)<1 from hα1) hK
  obtain ⟨G,hG,hgreen⟩ := bounded_poisson_closed_holder D hC2 hα hα1
  obtain ⟨H,hH,hschauder⟩ := uniform_schauder_of_actual_source D hg hα hα1 hα₀
  let C := (G+H)*(1+B)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro η a f u hf hu hz hui he A M hA hM hAf huM hΔM
  obtain ⟨hb,hh⟩ := hcomm a.region a.supportSet a.buffer a.region_open a.support_subset
    a.neighborhood a.interior_balls η a.derivatives_zero a.coefficient_bound a.coefficient_holder
    u M hM (hui.mono a.region_subset) huM hΔM
  have hcommEq := closedCutoffCommutator_eq_of_supported D.isOpen (a.support_in_domain hR)
    η u a.derivatives_zero
  let F := closedCutoffSource D.region η f u
  have hFc : ContinuousOn F (closure D.region) := closedCutoffSource_continuous
    (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hC2) a.smooth hf hu
  have hFbound (x:E) (hx:x∈closure D.region) : |F x|≤A+B*M := by
    dsimp only [F,closedCutoffSource]
    rw [hcommEq]
    exact (abs_add_le _ _).trans (add_le_add (hAf x hx) (hb x))
  have hPM := closed_cutoff_isH01Poisson D hC2 a.smooth hu hz hui hf he
  have huc : ContinuousOn (fun x=>η x*u x) (closure D.region) :=
    a.smooth.continuous.continuousOn.mul hu.continuousOn
  have hAM : 0≤A+B*M := by positivity
  have hGb : G*(A+B*M)≤C*(A+M) := by
    dsimp [C]
    nlinarith [mul_nonneg hG.le hM,mul_nonneg hH.le hA,
      mul_nonneg hH.le hM,mul_nonneg (mul_nonneg hG.le hB.le) hA,
      mul_nonneg (mul_nonneg hH.le hB.le) hA,mul_nonneg (mul_nonneg hH.le hB.le) hM]
  have hHb : H*(A+B*M)≤C*(A+M) := by
    dsimp [C]
    nlinarith [mul_nonneg hH.le hM,mul_nonneg hG.le hA,
      mul_nonneg hG.le hM,mul_nonneg (mul_nonneg hH.le hB.le) hA,
      mul_nonneg (mul_nonneg hG.le hB.le) hA,mul_nonneg (mul_nonneg hG.le hB.le) hM]
  constructor
  · obtain ⟨U,hU,hUn⟩ := hgreen F (fun x=>η x*u x)
      ((hFc.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet)
      (A+B*M) hAM (by
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
        exact hFbound x (subset_closure hx)) hPM huc
    exact ⟨U,hU,hUn.trans hGb⟩
  · intro hAfH
    have hFH (x:E) (hx:x∈closure D.region) (y:E) (hy:y∈closure D.region) :
        |F x-F y|≤(A+B*M)*dist x y^(α:ℝ) := by
      have heq : F x-F y=(η x*f x-η y*f y)+(cutoffCommutator η u x-cutoffCommutator η u y) := by
        dsimp [F,closedCutoffSource]
        rw [hcommEq]
        ring
      rw [heq]
      have ht:=(abs_add_le _ _).trans (add_le_add (hAfH x hx y hy) (hh x y))
      nlinarith only [ht]
    have hS := hschauder F (fun x=>η x*u x) (A+B*M) hAM hFbound hFH hPM huc
    refine ⟨hS.1,?_,?_⟩
    · intro x hx
      exact ⟨(hS.2.1 x hx).1.trans hHb,(hS.2.1 x hx).2.1.trans hHb,(hS.2.1 x hx).2.2.trans hHb⟩
    · intro x hx y hy
      have ht := mul_le_mul_of_nonneg_right hHb (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) (α:ℝ))
      exact ⟨(hS.2.2 x hx y hy).1.trans ht,(hS.2.2 x hx y hy).2.1.trans ht,(hS.2.2 x hx y hy).2.2.trans ht⟩

end PlanarArxiv.Construction
