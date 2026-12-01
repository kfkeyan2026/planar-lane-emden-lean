import AllPathSourceRobinGraphTrace
import LinearEuclideanTangentRotation
import TubeUniquenessClassicalPoisson
import ReducedCrossStressAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ProjectionBoundaryGeometry RadialPower.ProjectedLinear
open RadialPower.ReducedEquations NormalizedBoundary
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- In orthonormal tangent coordinates, an actual covector annihilating the
tangent is exactly its normal component. The sign of the unit normal is free. -/
theorem clm_normal_of_basis_tangent (e : V ≃ₗᵢ[ℝ] V) (L : V →L[ℝ] ℝ)
    (ht : L (e (EuclideanSpace.single 0 1))=0) :
    L = L (-e (EuclideanSpace.single 1 1)) • innerSL ℝ (-e (EuclideanSpace.single 1 1)) := by
  ext w
  have hw : w = (e.symm w 0) • e (EuclideanSpace.single 0 1) +
      (e.symm w 1) • e (EuclideanSpace.single 1 1) := by
    apply e.symm.injective
    simp only [map_add,map_smul,e.symm_apply_apply]
    ext i
    fin_cases i <;> simp
  have hL : L w = (e.symm w 1)*L (e (EuclideanSpace.single 1 1)) := by
    conv_lhs => rw [hw]
    rw [map_add,map_smul,map_smul,ht,smul_zero,zero_add]
    rfl
  change L w = L (-e (EuclideanSpace.single 1 1)) *
    ⟪-e (EuclideanSpace.single 1 1),w⟫_ℝ
  have hi : ⟪e (EuclideanSpace.single 1 1),w⟫_ℝ = e.symm w 1 := by
    rw [e.inner_map_eq_flip,EuclideanSpace.inner_single_left]
    simp
  rw [hL,map_neg,inner_neg_left,hi]
  ring

/-- The same boundary tangent is obtained from the actual C2 graph for both
zero-Dirichlet functions; no normal-derivative condition is assumed. -/
theorem actual_C2_zero_trace_common_normal {Ω : Set V} (hΩ : IsOpen Ω)
    {x : V} (hx : C2GraphBoundaryAt Ω x)
    {u v : V → ℝ} (hu : ContDiffOn ℝ 1 u (closure Ω))
    (hv : ContDiffOn ℝ 1 v (closure Ω))
    (hu0 : EqOn u (fun _=>0) (frontier Ω))
    (hv0 : EqOn v (fun _=>0) (frontier Ω)) :
    ∃ n : V, ‖n‖=1 ∧
      fderivWithin ℝ u (closure Ω) x =
        fderivWithin ℝ u (closure Ω) x n • innerSL ℝ n ∧
      fderivWithin ℝ v (closure Ω) x =
        fderivWithin ℝ v (closure Ω) x n • innerSL ℝ n := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,hxbase,hgraph⟩ := hx
  obtain ⟨r,hr,_hrI,χ,hχ,heq,_K,_hK,_hder⟩ :=
    finite_C1_graph_local_extension hI (hψ.of_le (by norm_num)) hc
  have hχc : χ c=ψ c := heq (Metric.mem_ball_self hr)
  let W' : Set V := W ∩ {y : V | y 0∈Metric.ball c r}
  have hW' : IsOpen W' := hW.inter (Metric.isOpen_ball.preimage (by fun_prop))
  have hbase' : coordinatesToPlane (c,χ c)∈W' := by
    refine ⟨?_,?_⟩
    · rw [hχc]
      simpa [euclideanGraphLift,graphLift] using hbase
    · exact Metric.mem_ball_self hr
  have hxbase' : Rigid.chart e a (coordinatesToPlane (c,χ c))=x := by
    rw [hχc]
    simpa [euclideanGraphLift,graphLift] using hxbase
  have hgraph' : ∀y∈W',Rigid.chart e a y∈Ω ↔ χ (y 0)<y 1 := by
    intro y hy
    rw [heq hy.2]
    exact hgraph y hy.1
  have hxF : x∈frontier Ω := hxbase' ▸
    local_graph_point_mem_frontier hΩ hW' (Rigid.chart e a) hgraph' hbase'
  have hxu := hu.differentiableOn one_ne_zero x (frontier_subset_closure hxF)
  have hxv := hv.differentiableOn one_ne_zero x (frontier_subset_closure hxF)
  have hut := zero_trace_annihilates_graph_tangent hΩ hW' e a hχ hgraph' hbase'
    (hxbase'.symm ▸ hxu) hu0
  have hvt := zero_trace_annihilates_graph_tangent hΩ hW' e a hχ hgraph' hbase'
    (hxbase'.symm ▸ hxv) hv0
  rw [hxbase'] at hut hvt
  let m := deriv χ c
  let e' : V ≃ₗᵢ[ℝ] V := (tangentRotation m).trans e
  have haxis : e' (EuclideanSpace.single 0 1) =
      tangentCos m • e (coordinatesToPlane (1,m)) := by
    change e (tangentRotation m (EuclideanSpace.single 0 1)) = _
    rw [←map_smul]
    congr 1
    ext i
    fin_cases i
    · change tangentCos m*1-tangentSin m*0=tangentCos m*1
      ring
    · change tangentSin m*1+tangentCos m*0=tangentCos m*m
      rw [tangentSin_eq_mul]
      ring
  have hut' : fderivWithin ℝ u (closure Ω) x (e' (EuclideanSpace.single 0 1))=0 := by
    rw [haxis,map_smul,hut,smul_zero]
  have hvt' : fderivWithin ℝ v (closure Ω) x (e' (EuclideanSpace.single 0 1))=0 := by
    rw [haxis,map_smul,hvt,smul_zero]
  refine ⟨-e' (EuclideanSpace.single 1 1),?_,clm_normal_of_basis_tangent e' _ hut',
    clm_normal_of_basis_tangent e' _ hvt'⟩
  rw [norm_neg,e'.norm_map]
  simp

/-- On zero-Dirichlet boundary data the actual bilinear stress flux is the
product of the two normal derivatives times the unit normal. -/
theorem crossStress_normal_covectors {L M : V →L[ℝ] ℝ} {n : V}
    (hn : ‖n‖=1) (hL : L=L n • innerSL ℝ n) (hM : M=M n • innerSL ℝ n) :
    crossStress ((toDual ℝ V).symm L) ((toDual ℝ V).symm M) n = (L n*M n) • n := by
  have hi : innerSL ℝ n = (toDual ℝ V) n := by ext w; rfl
  have hLn : (toDual ℝ V).symm L = L n • n := by
    calc
      _ = (toDual ℝ V).symm (L n • innerSL ℝ n) := congrArg (toDual ℝ V).symm hL
      _ = L n • n := by rw [map_smul,hi,(toDual ℝ V).symm_apply_apply]
  have hMn : (toDual ℝ V).symm M = M n • n := by
    calc
      _ = (toDual ℝ V).symm (M n • innerSL ℝ n) := congrArg (toDual ℝ V).symm hM
      _ = M n • n := by rw [map_smul,hi,(toDual ℝ V).symm_apply_apply]
  rw [hLn,hMn]
  simpa [crossStress] using crossStress_radial_decomposition (L n) (M n) 0 0 n hn

end PlanarPDE.AllPathSourceRobin
