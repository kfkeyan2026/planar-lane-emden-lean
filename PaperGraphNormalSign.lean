import PaperGraphNormalTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric InnerProductSpace PlanarPDE
open PlanarPDE.AllPathSourceRobin
open RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryGeometry
open scoped Topology RealInnerProductSpace
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

theorem graphUnitNormal_inner_vertical {Ω : Set E} (A : BoundaryGaussChart Ω) (s : ℝ) :
    ⟪graphUnitNormal A s,A.rotation (EuclideanSpace.single 1 1)⟫_ℝ=
      -tangentCos (deriv A.graph s) := by
  rw [graphUnitNormal_eq_raw,real_inner_smul_left,A.rotation.inner_map_map]
  simp only [EuclideanSpace.inner_single_right,one_mul]
  change tangentCos (deriv A.graph s)*(-1)=-tangentCos (deriv A.graph s)
  ring

/-- Nonpositivity on the true upper side fixes the sign of the actual
zero-trace normal coefficient. -/
theorem zero_trace_graph_normal_nonnegative {Ω : Set E} (A : BoundaryGaussChart Ω)
    {s : ℝ} (hs : s∈Ioo A.left A.right) {u : E→ℝ}
    (hu : DifferentiableWithinAt ℝ u (closure Ω) (A.chart (s,0)))
    (hz : EqOn u (fun _=>0) (frontier Ω))
    (hnonpos : ∀ᶠx in 𝓝[Ω] (A.chart (s,0)),u x ≤ 0) :
    0 ≤ fderivWithin ℝ u (closure Ω) (A.chart (s,0)) (graphUnitNormal A s) := by
  let L := fderivWithin ℝ u (closure Ω) (A.chart (s,0))
  have hvcurve : HasDerivAt (fun t:ℝ=>A.chart (s,t))
      (A.rotation (EuclideanSpace.single 1 1)) 0 := by
    have hc : HasDerivAt (fun t:ℝ=>coordinatesToPlane (s,t+A.graph s))
        (coordinatesToPlane (0,1)) 0 :=
      coordinatesToPlane.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 s).prodMk ((hasDerivAt_id 0).add_const (A.graph s)))
    have hh := (Rigid.chart_hasFDerivAt A.rotation A.translation _).comp_hasDerivAt 0 hc
    have hecoord : coordinatesToPlane (0,1)=EuclideanSpace.single 1 (1:ℝ) := by
      ext i
      fin_cases i <;> rfl
    rw [hecoord] at hh
    convert! hh using 1
  have hmap (t : ℝ) (ht : t∈Ioo 0 A.height) : A.chart (s,t)∈Ω := by
    apply (A.domain_iff (show (s,t)∈A.closedRectangle from
      ⟨Ioo_subset_Icc_self hs,by constructor <;> linarith [ht.1,ht.2,A.height_pos]⟩)).mpr
    exact ht.1
  have hd : HasDerivWithinAt (fun t:ℝ=>u (A.chart (s,t)))
      (L (A.rotation (EuclideanSpace.single 1 1))) (Ioo 0 A.height) 0 :=
    hu.hasFDerivWithinAt.comp_hasDerivWithinAt 0 hvcurve.hasDerivWithinAt
      (fun t ht=>subset_closure (hmap t ht))
  have hzero : u (A.chart (s,0))=0 := hz (A.bottom_mem_frontier (Ioo_subset_Icc_self hs))
  have hnh : 𝓝[Ioo (0:ℝ) A.height] 0=𝓝[>] 0 := by
    change 𝓝[Ioi (0:ℝ)∩Iio A.height] 0=𝓝[>] 0
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds A.height_pos))
  have hlim : Tendsto (fun t:ℝ=>t⁻¹*u (A.chart (s,t))) (𝓝[>] 0)
      (𝓝 (L (A.rotation (EuclideanSpace.single 1 1)))) := by
    have hh := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ)∉Ioo 0 A.height by simp)).mp hd
    have hslope : slope (fun t:ℝ=>u (A.chart (s,t))) 0 = fun t:ℝ=>t⁻¹*u (A.chart (s,t)) := by
      funext t
      simp only [slope_def_field,sub_zero,hzero,div_eq_mul_inv,mul_comm]
    rwa [hslope,hnh] at hh
  have hpath : Tendsto (fun t:ℝ=>A.chart (s,t)) (𝓝[>] 0) (𝓝[Ω] (A.chart (s,0))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hvcurve.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds A.height_pos)] with t ht hth
    exact hmap t ⟨ht,hth⟩
  have hvertical : L (A.rotation (EuclideanSpace.single 1 1)) ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,hpath.eventually hnonpos] with t ht htu
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht)) htu
  have hnorm := congrArg (fun M:E→L[ℝ]ℝ=>M (A.rotation (EuclideanSpace.single 1 1)))
    (zero_trace_graph_normal A hs hu hz)
  change L (A.rotation (EuclideanSpace.single 1 1))=
    L (graphUnitNormal A s)*⟪graphUnitNormal A s,A.rotation (EuclideanSpace.single 1 1)⟫_ℝ at hnorm
  rw [graphUnitNormal_inner_vertical] at hnorm
  have hc := tangentCos_pos (deriv A.graph s)
  change 0 ≤ L (graphUnitNormal A s)
  nlinarith only [hvertical,hnorm,hc]

end PlanarArxiv.BoundaryFlux
