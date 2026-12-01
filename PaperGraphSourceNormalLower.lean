import PaperGraphNormalSign
import PaperUniformSourceNormalLower
import PaperC2UniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace PlanarPDE
open PlanarPDE.AllPathSourceRobin PlanarPDE.NormalizedBoundary
open scoped Topology RealInnerProductSpace
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

/-- A bound in any inward tangent-ball direction controls the magnitude
of the true outward normal coefficient; no choice-of-normal identification
is needed. -/
theorem normal_coefficient_lower_of_direction {L : E→L[ℝ]ℝ} {ν n : E} {b : ℝ}
    (hν : ‖ν‖=1) (hn : ‖n‖=1) (hL : L=L ν•innerSL ℝ ν)
    (hneg : L ν ≤ 0) (hlower : b ≤ -L n) : b ≤ -L ν := by
  have hinner : ⟪ν,n⟫_ℝ ≤ 1 := by simpa only [hν,hn,mul_one] using real_inner_le_norm ν n
  have hmul := mul_le_mul_of_nonneg_left hinner (neg_nonneg.mpr hneg)
  have he := congrArg (fun M:E→L[ℝ]ℝ=>M n) hL
  change L n=L ν*⟪ν,n⟫_ℝ at he
  nlinarith only [hmul,he,hlower]

/-- Domain-uniform lower bounds for the two literal source masses in
every actual graph's outward unit normal. -/
theorem actual_graph_source_normal_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃c>0,∀p q : ℝ,2 ≤ p → 2 ≤ q → ∀Z : Solution D p q,
      ∀A : BoundaryGaussChart D.region,∀s∈Ioo A.left A.right,
        c*(∫y in D.region,(Z.v y)^p) ≤
          -fderivWithin ℝ Z.u (closure D.region) (A.chart (s,0)) (graphUnitNormal A s) ∧
        c*(∫y in D.region,(Z.u y)^q) ≤
          -fderivWithin ℝ Z.v (closure D.region) (A.chart (s,0)) (graphUnitNormal A s) := by
  obtain ⟨r,_hr,c,hc,hroll,hlower⟩ := actual_uniform_source_normal_lower D hg hconn
  refine ⟨c,hc,?_⟩
  intro p q hp hq Z A s hs
  have hx := A.bottom_mem_frontier (Ioo_subset_Icc_self hs)
  obtain ⟨n,hn,hin,_hout⟩ := hroll _ hx
  obtain ⟨hU,hV⟩ := hlower _ hx n hn hin p q hp hq Z
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  obtain ⟨hu,hv⟩ := BoundaryRegularity.solution_closed_C1 D hg hp0 hq0 Z
  have huD := hu.differentiableOn one_ne_zero _ (frontier_subset_closure hx)
  have hvD := hv.differentiableOn one_ne_zero _ (frontier_subset_closure hx)
  have hUD := BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg _
    (frontier_subset_closure hx)
  have hsign {w : E→ℝ}
      (hw : DifferentiableWithinAt ℝ w (closure D.region) (A.chart (s,0)))
      (hz : EqOn w (fun _=>0) (frontier D.region))
      (hpos : ∀x∈D.region,0<w x) :
      fderivWithin ℝ w (closure D.region) (A.chart (s,0)) (graphUnitNormal A s) ≤ 0 := by
    have hh := zero_trace_graph_normal_nonnegative A hs hw.neg
      (show EqOn (-w) (fun _=>0) (frontier D.region) from
        fun x hx=>by change -w x=0; rw [hz hx,neg_zero])
      (show ∀ᶠx in 𝓝[D.region] (A.chart (s,0)),(-w) x ≤ 0 from
        (show ∀ᶠx in 𝓝[D.region] (A.chart (s,0)),x∈D.region from self_mem_nhdsWithin).mono
          (fun x hx=>neg_nonpos.mpr (hpos x hx).le))
    rw [fderivWithin_neg hUD] at hh
    change 0 ≤ -(fderivWithin ℝ w (closure D.region) (A.chart (s,0)) (graphUnitNormal A s)) at hh
    exact neg_nonneg.mp hh
  constructor
  · exact normal_coefficient_lower_of_direction (graphUnitNormal_norm A s) hn
      (zero_trace_graph_normal A hs huD Z.boundary_u) (hsign huD Z.boundary_u Z.positive_u) hU
  · exact normal_coefficient_lower_of_direction (graphUnitNormal_norm A s) hn
      (zero_trace_graph_normal A hs hvD Z.boundary_v) (hsign hvD Z.boundary_v Z.positive_v) hV

end PlanarArxiv.BoundaryFlux
