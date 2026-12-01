import AllPathSourceRobinBoundaryCharts
import NormalizedBoundaryExteriorBall

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.AllPathSourceRobin PlanarPDE.NormalizedBoundary
open RadialPower.ProjectionBoundaryGeometry
open scoped Topology ContDiff
namespace PlanarArxiv.BoundaryFlux
local notation "V" => EuclideanSpace ℝ (Fin 2)
/-- Every genuine original C2 boundary chart supplies the closed rectangle;
the global C2 graph is constructed by a real smooth cutoff extension. -/
theorem C2_boundary_gauss_chart_at {Ω : Set V} {x : V} (hx : C2GraphBoundaryAt Ω x) :
    ∃ A : BoundaryGaussChart Ω, x ∈ A.patch := by
  obtain ⟨e,t,ψ,I,W,c,hW,hI,hψ,hc,hbase,hx,hdom⟩ := hx
  obtain ⟨r,hr,χ,hχ2,heq⟩ := finite_C2_graph_extension hI hψ hc
  let G : (ℝ × ℝ) → V := fun z => euclideanGraphLift χ (coordinatesToPlane z)
  have hGc : Continuous G := (euclideanGraphLift_contDiff hχ2).continuous.comp coordinatesToPlane.continuous
  have heqc : χ c = ψ c := heq (mem_ball_self hr)
  have hGbase : G (c,0) ∈ W := by
    simpa only [G,euclideanGraphLift,graphLift,ContinuousLinearEquiv.symm_apply_apply,heqc] using hbase
  have hO : IsOpen (G ⁻¹' W ∩ {z : ℝ × ℝ | z.1 ∈ ball c r}) :=
    (hW.preimage hGc).inter (isOpen_ball.preimage continuous_fst)
  have hbO : (c,0) ∈ G ⁻¹' W ∩ {z : ℝ × ℝ | z.1 ∈ ball c r} := ⟨hGbase,mem_ball_self hr⟩
  obtain ⟨ε,hε,hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hbO)
  let d := ε/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hrect : Icc (c-d) (c+d) ×ˢ Icc (-d) d ⊆ G ⁻¹' W ∩ {z : ℝ × ℝ | z.1 ∈ ball c r} := by
    intro z hz
    apply hεO
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    constructor
    · rw [Real.dist_eq,abs_lt]
      dsimp [d] at hz ⊢
      constructor <;> linarith [hz.1.1,hz.1.2]
    · rw [Real.dist_eq,sub_zero,abs_lt]
      dsimp [d] at hz ⊢
      constructor <;> linarith [hz.2.1,hz.2.2]
  let A : BoundaryGaussChart Ω := {
    rotation := e, translation := t, graph := χ, smooth := hχ2,
    left := c-d, right := c+d, height := d,
    left_lt_right := by linarith,
    height_pos := hd,
    domain := by
      intro z hz
      have hw := (hrect hz).1
      have hcχ := heq (hrect hz).2
      change Rigid.chart e t (G z) ∈ Ω ↔ 0 < z.2
      rw [hdom (G z) hw]
      change ψ z.1 < z.2+χ z.1 ↔ 0 < z.2
      rw [hcχ]
      exact lt_add_iff_pos_left _ }
  refine ⟨A,?_⟩
  change x ∈ A.chart '' (Ioo (c-d) (c+d) ×ˢ Ioo (-d) d)
  refine ⟨(c,0),⟨⟨by linarith,by linarith⟩,⟨by linarith,hd⟩⟩,?_⟩
  change Rigid.chart e t (coordinatesToPlane (c,0+χ c)) = x
  rw [heqc]
  exact hx


end PlanarArxiv.BoundaryFlux
