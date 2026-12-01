import SignedGreenDomainChart
import SignedGreenChartInterpolation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
theorem finite_C4_boundary_interpolation_chart {Ω U : Set E} {x : E}
    (hgraph : C4GraphBoundaryAt Ω x) (hU : IsOpen U) (hxU : x∈U) :
    ∃ (T : E ≃ₜ E) (c : E) (r : ℝ),ContDiff ℝ 3 T ∧
      ContDiff ℝ 3 T.symm ∧ c 1=0 ∧ 0<r ∧ T c=x ∧
      let S := closedBall c r ∩ {z : E | 0≤z 1}
      IsCompact S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S ∧
      x∈T '' S ∧ T '' S⊆closure Ω∩U ∧ T '' (closedBall c (r/2) ∩ {z : E | 0≤z 1})∈𝓝[closure Ω] x := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,hex,hdom⟩ := hgraph
  obtain ⟨s,hs,_hsI,χ,hχ,_hcχ,he,_rest⟩ :=
    finite_C4_graph_lipschitz_extension hI hψ hc
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  let T := orientedGraphChart e a hχ1
  let z := coordinatesToPlane (c,0)
  have hec : χ c=ψ c := he (mem_ball_self hs)
  have heq : euclideanGraphLift χ z=euclideanGraphLift ψ z := by
    ext i
    fin_cases i
    · rfl
    · change 0+χ c=0+ψ c
      rw [hec]
  have hz : T z=x := by
    change Rigid.chart e a (euclideanGraphLift χ z)=x
    rw [heq]
    exact hex
  obtain ⟨R,hR,hlocal⟩ := graph_description_local_halfPlane
    (Ω := (Rigid.chart e a) ⁻¹' Ω) hW hχ1 hs he hbase hdom
  have hlocal' : ∀y∈ball z R,T y∈Ω ↔ 0<y 1 := hlocal
  obtain ⟨r,hr,_hrR,hcompact,hconv,hunique,hpoint,hsub,hnhds⟩ :=
    small_closed_halfBall_chart T (c := z) (by rfl) hR hlocal' hU (hz ▸ hxU)
  have hT : ContDiff ℝ 3 T :=
    (Rigid.chart_contDiff e a).comp (euclideanGraphLift_contDiff (hχ.of_le (by norm_num)))
  have hTi : ContDiff ℝ 3 T.symm :=
    (euclideanGraphFlatten_contDiff (hχ.of_le (by norm_num))).comp (Rigid.chart_symm_contDiff e a)
  have hsmall : T '' (closedBall z (r/2) ∩ {w : E | 0≤w 1})∈𝓝[closure Ω] (T z) := by
    have hb : T '' ball z (r/2)∈𝓝 (T z) :=
      (T.isOpenMap _ isOpen_ball).mem_nhds ⟨z,mem_ball_self (half_pos hr),rfl⟩
    apply Filter.mem_of_superset
      (inter_mem (mem_nhdsWithin_of_mem_nhds hb) self_mem_nhdsWithin)
    rintro y ⟨⟨w,hw,rfl⟩,hy⟩
    exact ⟨w,⟨ball_subset_closedBall hw,
      (chart_closed_domain_iff T (by rfl) hR hlocal'
        (ball_subset_ball (by linarith : r/2 ≤ R) hw)).mp hy⟩,rfl⟩
  exact ⟨T,z,r,hT,hTi,rfl,hr,hz,hcompact,hconv,hunique,hz ▸ hpoint,hsub,hz ▸ hsmall⟩


end RadialPower.SignedGreen
