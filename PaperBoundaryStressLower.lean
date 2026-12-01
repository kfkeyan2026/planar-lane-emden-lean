import PaperGraphSourceNormalLower
import PaperGraphFluxMonotonicity
import AllPathSourceRobinStressAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace PlanarPDE
open PlanarPDE.AllPathSourceRobin RadialPower.ReducedEquations
open scoped Topology RealInnerProductSpace
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

/-- The bilinear stress is self-adjoint in its field/normal arguments. -/
theorem crossStress_inner_symmetric (a b X n : E) :
    ⟪crossStress a b X,n⟫_ℝ=⟪X,crossStress a b n⟫_ℝ := by
  simp only [crossStress,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm X a,real_inner_comm X b]
  ring

theorem covectorStress_normal_flux {L M : E→L[ℝ]ℝ} {n : E} (hn : ‖n‖=1)
    (hL : L=L n•innerSL ℝ n) (hM : M=M n•innerSL ℝ n) (X : E) :
    ⟪covectorStress L M X,n⟫_ℝ=(L n*M n)*⟪X,n⟫_ℝ := by
  rw [covectorStress,crossStress_inner_symmetric,crossStress_normal_covectors hn hL hM,
    inner_smul_right]

/-- The domain-uniform true source bounds force a lower bound for the
same actual boundary stress flux used in the conformal identity. -/
theorem actual_boundary_stress_flux_lower (D : Domain)
    (hg : ∀x∈frontier D.region,NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃k>0,∀Γ : BoundaryGaussFunctional D,
      (∀F : E→E,ContinuousOn F (frontier D.region) →
        GraphOutwardNonnegative D.region F → 0 ≤ Γ.flux F) →
      ∀X : E→E,ContinuousOn X (frontier D.region) →
      (∀A : BoundaryGaussChart D.region,∀s∈Ioo A.left A.right,
        0 ≤ ⟪X (A.chart (s,0)),graphUnitNormal A s⟫_ℝ) →
      ∀p q : ℝ,2 ≤ p → 2 ≤ q → ∀Z : Solution D p q,
        k*(∫y in D.region,(Z.v y)^p)*(∫y in D.region,(Z.u y)^q)*Γ.flux X ≤
          Γ.flux (fun x=>covectorStress (fderivWithin ℝ Z.u (closure D.region) x)
            (fderivWithin ℝ Z.v (closure D.region) x) (X x)) := by
  obtain ⟨c,hc,hsource⟩ := actual_graph_source_normal_lower D hg hconn
  refine ⟨c^2,sq_pos_of_pos hc,?_⟩
  intro Γ hΓ X hX hout p q hp hq Z
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  obtain ⟨hu,hv⟩ := BoundaryRegularity.solution_closed_C1 D hg hp0 hq0 Z
  have hUD := BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg
  have hL := (hu.continuousOn_fderivWithin hUD (by norm_num)).mono frontier_subset_closure
  have hM := (hv.continuousOn_fderivWithin hUD (by norm_num)).mono frontier_subset_closure
  let α := ∫y in D.region,(Z.v y)^p
  let β := ∫y in D.region,(Z.u y)^q
  have hα : 0<α := NormalizedBoundary.domain_positive_power_integral_pos D
    Z.continuous_v Z.positive_v hp0
  have hβ : 0<β := NormalizedBoundary.domain_positive_power_integral_pos D
    Z.continuous_u Z.positive_u hq0
  have hh := gauss_flux_mono_graph Γ hΓ
    (show ContinuousOn (fun x:E=>(c^2*α*β)•X x) (frontier D.region) from
      (show Continuous (fun v:E=>(c^2*α*β)•v) by fun_prop).comp_continuousOn hX)
    (covectorStress_continuousOn hL hM hX) (by
      intro A s hs
      have hx := A.bottom_mem_frontier (Ioo_subset_Icc_self hs)
      have huD := hu.differentiableOn one_ne_zero _ (frontier_subset_closure hx)
      have hvD := hv.differentiableOn one_ne_zero _ (frontier_subset_closure hx)
      obtain ⟨hU,hV⟩ := hsource p q hp hq Z A s hs
      have hprod := mul_le_mul hU hV (mul_pos hc hβ).le ((mul_pos hc hα).le.trans hU)
      rw [real_inner_smul_left,covectorStress_normal_flux (graphUnitNormal_norm A s)
        (zero_trace_graph_normal A hs huD Z.boundary_u)
        (zero_trace_graph_normal A hs hvD Z.boundary_v)]
      apply mul_le_mul_of_nonneg_right _ (hout A s hs)
      dsimp only [α,β] at *
      nlinarith only [hprod])
  rw [Γ.smul] at hh
  exact hh

end PlanarArxiv.BoundaryFlux
