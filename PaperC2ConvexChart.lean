import SignedGreenDomainChart
import PaperC2SmallSlope
import PaperC2UniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.BoundaryGeometry
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original C2 boundary supplies arbitrarily small compact convex
half-ball charts, with genuinely C1 coordinate maps in both directions. -/
theorem C2_boundary_compact_convex_chart {Ω U : Set E} {x : E}
    (hgraph : PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω x)
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (T : E ≃ₜ E) (S : Set E), ContDiff ℝ 1 T ∧ ContDiff ℝ 1 T.symm ∧
      IsCompact S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S ∧
      x ∈ T '' S ∧ T '' S ⊆ closure Ω ∩ U ∧ T '' S ∈ 𝓝[closure Ω] x := by
  obtain ⟨e,χ,hχ,_hc,_hs,_hz,_hd,hTx,R,hR,hside⟩ :=
    finite_C2_small_slope_chart hgraph (by norm_num : (0 : ℝ) < 1)
  let T := orientedGraphChart e x (hχ.of_le (by norm_num))
  have hT := orientedGraphChart_contDiff e x hχ
  obtain ⟨r,_hr,_hrR,hSc,hS,hSu,hpoint,hsub,hnhds⟩ :=
    small_closed_halfBall_chart T (c := 0) (by simp) hR hside hU (hTx ▸ hxU)
  exact ⟨T,closedBall 0 r ∩ {z : E | 0 ≤ z 1},
    hT.1.of_le (by norm_num),hT.2.of_le (by norm_num),hSc,hS,hSu,
    hTx ▸ hpoint,hsub,hTx ▸ hnhds⟩

/-- Every point of the literal closure has a compact convex coordinate
neighborhood inside any prescribed open set, using only C2 boundary charts. -/
theorem C2_closed_domain_compact_convex_chart {Ω U : Set E} (hΩ : IsOpen Ω)
    (hgraph : ∀ x ∈ frontier Ω, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω x)
    {x : E} (hx : x ∈ closure Ω) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (T : E ≃ₜ E) (S : Set E), ContDiff ℝ 1 T ∧ ContDiff ℝ 1 T.symm ∧
      IsCompact S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S ∧
      x ∈ T '' S ∧ T '' S ⊆ closure Ω ∩ U ∧ T '' S ∈ 𝓝[closure Ω] x := by
  by_cases hxi : x ∈ Ω
  · obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((hΩ.inter hU).mem_nhds ⟨hxi,hxU⟩)
    let S := closedBall x (r/2)
    have hS : S ⊆ Ω ∩ U := fun y hy => hs (lt_of_le_of_lt hy (half_lt_self hr))
    have huniq : UniqueDiffOn ℝ S := by
      apply uniqueDiffOn_convex (convex_closedBall x (r/2))
      rw [interior_closedBall x (half_pos hr).ne']
      exact ⟨x,mem_ball_self (half_pos hr)⟩
    refine ⟨Homeomorph.refl E,S,contDiff_id,contDiff_id,isCompact_closedBall x (r/2),
      convex_closedBall _ _,huniq,?_,?_,?_⟩
    · exact ⟨x,mem_closedBall_self (by positivity),rfl⟩
    · rintro y ⟨z,hz,rfl⟩
      exact ⟨subset_closure (hS hz).1,(hS hz).2⟩
    · simpa using mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos hr))
  · exact C2_boundary_compact_convex_chart
      (hgraph x ⟨hx,by simpa only [hΩ.interior_eq] using hxi⟩) hU hxU

end PlanarArxiv.BoundaryGeometry
