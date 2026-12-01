import PaperC2GaussFunctional
import AllPathSourceRobinBoundaryNormal
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace PlanarPDE
open PlanarPDE.AllPathSourceRobin
open RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryGeometry
open scoped Topology RealInnerProductSpace
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

/-- The unit outward normal of the actual upper graph chart. -/
def graphUnitNormal {Ω : Set E} (A : BoundaryGaussChart Ω) (s : ℝ) : E :=
  -((tangentRotation (deriv A.graph s)).trans A.rotation) (EuclideanSpace.single 1 1)

theorem graphUnitNormal_norm {Ω : Set E} (A : BoundaryGaussChart Ω) (s : ℝ) :
    ‖graphUnitNormal A s‖=1 := by
  rw [graphUnitNormal,norm_neg,LinearIsometryEquiv.norm_map]
  simp

theorem graphUnitNormal_eq_raw {Ω : Set E} (A : BoundaryGaussChart Ω) (s : ℝ) :
    graphUnitNormal A s=tangentCos (deriv A.graph s) •
      A.rotation (coordinatesToPlane (deriv A.graph s,-1)) := by
  rw [graphUnitNormal,LinearIsometryEquiv.trans_apply,←map_neg,←map_smul]
  congr 1
  ext i
  fin_cases i
  · change -(tangentCos (deriv A.graph s)*0-tangentSin (deriv A.graph s)*1)=
      tangentCos (deriv A.graph s)*deriv A.graph s
    rw [tangentSin_eq_mul]
    ring
  · change -(tangentSin (deriv A.graph s)*0+tangentCos (deriv A.graph s)*1)=
      tangentCos (deriv A.graph s)*(-1)
    ring

/-- True graph flux, expressed in the unit outward normal. -/
theorem inner_graphUnitNormal_eq_flux {Ω : Set E} (A : BoundaryGaussChart Ω)
    (F : E→E) (s : ℝ) :
    ⟪F (A.chart (s,0)),graphUnitNormal A s⟫_ℝ=
      tangentCos (deriv A.graph s)*A.boundaryFluxIntegrand F s := by
  rw [graphUnitNormal_eq_raw,inner_smul_right]
  have hi : ⟪F (A.chart (s,0)),A.rotation (coordinatesToPlane (deriv A.graph s,-1))⟫_ℝ=
      ⟪coordinatesToPlane (deriv A.graph s,-1),A.rotation.symm (F (A.chart (s,0)))⟫_ℝ := by
    rw [real_inner_comm]
    exact A.rotation.inner_map_eq_flip _ _
  rw [hi]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,
    Fin.sum_univ_two,BoundaryGaussChart.boundaryFluxIntegrand]
  change tangentCos (deriv A.graph s)*
    ((A.rotation.symm (F (A.chart (s,0)))) 0*deriv A.graph s+
      (A.rotation.symm (F (A.chart (s,0)))) 1*(-1))=_
  ring

/-- The genuine zero trace annihilates the tangent of any actual Gauss
chart. Only the within derivative of the original function is involved. -/
theorem zero_trace_graph_tangent {Ω : Set E} (A : BoundaryGaussChart Ω)
    {s : ℝ} (hs : s∈Ioo A.left A.right) {u : E→ℝ}
    (hu : DifferentiableWithinAt ℝ u (closure Ω) (A.chart (s,0)))
    (hz : EqOn u (fun _=>0) (frontier Ω)) :
    fderivWithin ℝ u (closure Ω) (A.chart (s,0))
      (A.rotation (coordinatesToPlane (1,deriv A.graph s)))=0 := by
  have hcoord : HasDerivAt (fun t:ℝ=>coordinatesToPlane (t,A.graph t))
      (coordinatesToPlane (1,deriv A.graph s)) s :=
    coordinatesToPlane.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk ((A.smooth.differentiable (by norm_num) s).hasDerivAt))
  have hcurve : HasDerivAt (fun t:ℝ=>A.chart (t,0))
      (A.rotation (coordinatesToPlane (1,deriv A.graph s))) s := by
    convert! (Rigid.chart_hasFDerivAt A.rotation A.translation _).comp_hasDerivAt s hcoord using 1
    funext t
    simp only [Function.comp_def,BoundaryGaussChart.chart,rigidGraphChart_apply,zero_add]
  have hfront : ∀ᶠt in 𝓝 s,A.chart (t,0)∈frontier Ω := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact A.bottom_mem_frontier (Ioo_subset_Icc_self ht)
  have hcomp := hu.hasFDerivWithinAt.comp_hasDerivAt s hcurve
    (hfront.mono (fun _ hx=>frontier_subset_closure hx))
  have he : (u ∘ fun t:ℝ=>A.chart (t,0)) =ᶠ[𝓝 s] fun _=>0 :=
    hfront.mono (fun _ ht=>hz ht)
  exact hcomp.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq he)

/-- Both the actual orientation and scale of the normal are fixed by the
graph; this is not an existential sign choice. -/
theorem zero_trace_graph_normal {Ω : Set E} (A : BoundaryGaussChart Ω)
    {s : ℝ} (hs : s∈Ioo A.left A.right) {u : E→ℝ}
    (hu : DifferentiableWithinAt ℝ u (closure Ω) (A.chart (s,0)))
    (hz : EqOn u (fun _=>0) (frontier Ω)) :
    fderivWithin ℝ u (closure Ω) (A.chart (s,0))=
      fderivWithin ℝ u (closure Ω) (A.chart (s,0)) (graphUnitNormal A s) •
        innerSL ℝ (graphUnitNormal A s) := by
  let e := (tangentRotation (deriv A.graph s)).trans A.rotation
  have he : e (EuclideanSpace.single 0 1)=tangentCos (deriv A.graph s) •
      A.rotation (coordinatesToPlane (1,deriv A.graph s)) := by
    change A.rotation (tangentRotation (deriv A.graph s) (EuclideanSpace.single 0 1))=_
    rw [←map_smul]
    congr 1
    ext i
    fin_cases i
    · change tangentCos (deriv A.graph s)*1-tangentSin (deriv A.graph s)*0=
        tangentCos (deriv A.graph s)*1
      ring
    · change tangentSin (deriv A.graph s)*1+tangentCos (deriv A.graph s)*0=
        tangentCos (deriv A.graph s)*deriv A.graph s
      rw [tangentSin_eq_mul]
      ring
  apply clm_normal_of_basis_tangent e
  rw [he,map_smul,zero_trace_graph_tangent A hs hu hz,smul_zero]

end PlanarArxiv.BoundaryFlux
