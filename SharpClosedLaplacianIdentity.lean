import SharpClassicalDirichletWeak
import SharpPlaneHessianTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal ENNReal
namespace RadialPower.SharpSchauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The negative Laplacian on the closed domain uses the genuine within
Hessian. In the open domain it equals the ordinary negative Laplacian. -/
def closedNegativeLaplacian (Ω : Set E) (u : E → ℝ) (x : E) : ℝ :=
  -planeHessianTrace (iteratedFDerivWithin ℝ 2 u (closure Ω) x)

theorem closedNegativeLaplacian_eq {Ω : Set E} (hΩ : IsOpen Ω)
    (u : E → ℝ) {x : E} (hx : x ∈ Ω) :
    closedNegativeLaplacian Ω u x = -Laplacian.laplacian u x := by
  unfold closedNegativeLaplacian
  rw [planeHessianTrace_iteratedFDerivWithin hΩ hx]

theorem closedNegativeLaplacian_continuousOn {Ω : Set E}
    (hUD : UniqueDiffOn ℝ (closure Ω)) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure Ω)) :
    ContinuousOn (closedNegativeLaplacian Ω u) (closure Ω) :=
  (planeHessianTrace.continuous.comp_continuousOn
    (hu.continuousOn_iteratedFDerivWithin le_rfl hUD)).neg

/-- The original weak equation determines the closed-domain Hessian trace,
including boundary values obtained by continuity from the open domain. -/
theorem weak_poisson_closed_laplacian_identity {Ω : Set E}
    (hΩ : IsOpen Ω) (hUD : UniqueDiffOn ℝ (closure Ω))
    {u f : E → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hf : ContinuousOn f (closure Ω)) (hp : IsH01Poisson Ω f u) :
    EqOn (closedNegativeLaplacian Ω u) f (closure Ω) := by
  have he : EqOn (closedNegativeLaplacian Ω u) f Ω := by
    intro x hx
    rw [closedNegativeLaplacian_eq hΩ u hx]
    exact (poisson_pointwise_of_C2_representative hΩ (hf.mono subset_closure)
      hp (hu.mono subset_closure) EventuallyEq.rfl x hx).1
  exact he.of_subset_closure (closedNegativeLaplacian_continuousOn hUD hu)
    hf subset_closure subset_rfl

theorem closedNegativeLaplacian_holder {Ω : Set E} {u : E → ℝ}
    {α K : ℝ≥0}
    (hH : HolderOnWith K α (iteratedFDerivWithin ℝ 2 u (closure Ω)) (closure Ω)) :
    HolderOnWith (‖(-planeHessianTrace)‖₊*K) α
      (closedNegativeLaplacian Ω u) (closure Ω) := by
  convert! (-planeHessianTrace).lipschitz.holderWith.comp_holderOnWith hH using 1 <;>
    simp only [NNReal.coe_one, NNReal.rpow_one, one_mul]

/-- Every actual C2 zero-boundary function with Holder Hessian satisfies
the genuine all-H01 Dirichlet equation. No Sobolev membership is assumed. -/
theorem closedC2_zero_isH01Poisson {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hz : EqOn u (fun _ => 0) (frontier Ω))
    {α K : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith K α (iteratedFDerivWithin ℝ 2 u (closure Ω)) (closure Ω)) :
    IsH01Poisson Ω (closedNegativeLaplacian Ω u) u := by
  apply classical_dirichlet_isH01Poisson hΩ hb hgraph hu hz hα hα1
    (closedNegativeLaplacian_holder hH)
  intro x hx
  exact (closedNegativeLaplacian_eq hΩ u hx).symm

theorem closedC2_zero_memH01 {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hz : EqOn u (fun _ => 0) (frontier Ω))
    {α K : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith K α (iteratedFDerivWithin ℝ 2 u (closure Ω)) (closure Ω)) :
    DeGiorgi.MemH01 u Ω :=
  (closedC2_zero_isH01Poisson hΩ hb hgraph hu hz hα hα1 hH).1

theorem closedC2_zero_isH01Poisson_ordinary {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hz : EqOn u (fun _ => 0) (frontier Ω))
    {α K : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hH : HolderOnWith K α (iteratedFDerivWithin ℝ 2 u (closure Ω)) (closure Ω)) :
    IsH01Poisson Ω (fun x => -Laplacian.laplacian u x) u :=
  isH01Poisson_source_congr hΩ (closedC2_zero_isH01Poisson hΩ hb hgraph hu hz hα hα1 hH)
    (fun _ hx => closedNegativeLaplacian_eq hΩ u hx)

theorem actualC2Holder_zero_isH01Poisson {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {u : E → ℝ} {α : ℝ≥0} {A : ℝ}
    (hu : ActualC2HolderBound (α : ℝ) (closure Ω) u A)
    (hz : EqOn u (fun _ => 0) (frontier Ω))
    (hα : 0 < α) (hα1 : α < 1) :
    IsH01Poisson Ω (closedNegativeLaplacian Ω u) u := by
  apply closedC2_zero_isH01Poisson hΩ hb hgraph hu.1 hz hα hα1
    (K := Real.toNNReal (max A 0))
  intro x hx y hy
  rw [edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
  change ENNReal.ofReal (dist _ _) ≤
    ENNReal.ofReal (max A 0) * ENNReal.ofReal (dist x y ^ (α : ℝ))
  rw [← ENNReal.ofReal_mul (le_max_right A 0)]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm]
  exact (hu.2.2 x hx y hy).2.2.trans
    (mul_le_mul_of_nonneg_right (le_max_left A 0) (Real.rpow_nonneg dist_nonneg _))

end RadialPower.SharpSchauder
