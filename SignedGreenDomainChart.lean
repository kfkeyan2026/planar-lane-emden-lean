import ProjectionClassicalGlobalGluing
import ProjectionFiniteBoundaryLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine graph description gives arbitrarily small compact convex
half-ball charts which are neighborhoods in the actual closed domain. -/
theorem small_closed_halfBall_chart (T : E ≃ₜ E) {Ω U : Set E}
    {c : E} {R : ℝ} (hc : 0≤c 1) (hR : 0<R)
    (hdom : ∀z∈ball c R,T z∈Ω ↔ 0<z 1)
    (hU : IsOpen U) (hxU : T c∈U) :
    ∃r : ℝ,0<r ∧ r<R ∧
      let S := closedBall c r ∩ {z : E | 0≤z 1}
      IsCompact S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S ∧
      T c∈T '' S ∧ T '' S⊆closure Ω∩U ∧ T '' S∈𝓝[closure Ω] (T c) := by
  obtain ⟨s,hs,hsU⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage T.continuous).mem_nhds hxU)
  let r := min R s/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrR : r<R := lt_of_lt_of_le (half_lt_self (lt_min hR hs)) (min_le_left _ _)
  have hrs : r<s := lt_of_lt_of_le (half_lt_self (lt_min hR hs)) (min_le_right _ _)
  let S := closedBall c r ∩ {z : E | 0≤z 1}
  have hlin : IsLinearMap ℝ (fun z : E=>z 1) := ⟨by intros; rfl,by intros; rfl⟩
  have hcS : IsCompact S := (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hvS : Convex ℝ S := (convex_closedBall c r).inter (convex_halfSpace_ge hlin 0)
  have huS : UniqueDiffOn ℝ S := (halfBall_geometry hc hr).2.2.2
  have hx : T c∈T '' S := ⟨c,⟨mem_closedBall_self hr.le,hc⟩,rfl⟩
  have hsub : T '' S⊆closure Ω∩U := by
    rintro y ⟨z,hz,rfl⟩
    have hzR : z∈ball c R := lt_of_le_of_lt hz.1 hrR
    exact ⟨(chart_closed_domain_iff T hc hR hdom hzR).mpr hz.2,
      hsU (lt_of_le_of_lt hz.1 hrs)⟩
  have hneigh : T '' S∈𝓝[closure Ω] (T c) := by
    have hb : T '' ball c r∈𝓝 (T c) :=
      (T.isOpenMap _ isOpen_ball).mem_nhds ⟨c,mem_ball_self hr,rfl⟩
    apply Filter.mem_of_superset
      (inter_mem (mem_nhdsWithin_of_mem_nhds hb) self_mem_nhdsWithin)
    rintro y ⟨⟨z,hz,rfl⟩,hy⟩
    exact ⟨z,⟨ball_subset_closedBall hz,
      (chart_closed_domain_iff T hc hR hdom (ball_subset_ball hrR.le hz)).mp hy⟩,rfl⟩
  exact ⟨r,hr,hrR,hcS,hvS,huS,hx,hsub,hneigh⟩

/-- Finite C4 boundary geometry, in arbitrary rigid coordinates, constructs
the real C1 diffeomorphism and closed convex half-ball inside any prescribed
open neighborhood. No chart or closed-domain agreement is assumed as output. -/
theorem finite_C4_boundary_compact_convex_chart {Ω U : Set E} {x : E}
    (hgraph : C4GraphBoundaryAt Ω x) (hU : IsOpen U) (hxU : x∈U) :
    ∃ (T : E ≃ₜ E) (c : E) (r : ℝ),ContDiff ℝ 1 T ∧
      ContDiff ℝ 1 T.symm ∧ c 1=0 ∧ 0<r ∧ T c=x ∧
      let S := closedBall c r ∩ {z : E | 0≤z 1}
      IsCompact S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S ∧
      x∈T '' S ∧ T '' S⊆closure Ω∩U ∧ T '' S∈𝓝[closure Ω] x := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,hex,hdom⟩ := hgraph
  obtain ⟨s,hs,_hsI,χ,hχ,_hcχ,he,_rest⟩ :=
    finite_C4_graph_lipschitz_extension hI hψ hc
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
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
  have hT := orientedGraphChart_contDiff e a hχ2
  exact ⟨T,z,r,hT.1.of_le (by norm_num),hT.2.of_le (by norm_num),rfl,hr,hz,
    hcompact,hconv,hunique,hz ▸ hpoint,hsub,hz ▸ hnhds⟩

/-- Interior points use the identity chart and an actual closed ball. Together
with the boundary theorem this covers every point of the original closure. -/
theorem closed_domain_compact_convex_chart {Ω U : Set E} (hΩ : IsOpen Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) {x : E} (hx : x∈closure Ω)
    (hU : IsOpen U) (hxU : x∈U) :
    ∃ (T : E ≃ₜ E) (S : Set E),ContDiff ℝ 1 T ∧ ContDiff ℝ 1 T.symm ∧
      IsCompact S ∧ Convex ℝ S ∧ UniqueDiffOn ℝ S ∧
      x∈T '' S ∧ T '' S⊆closure Ω∩U ∧ T '' S∈𝓝[closure Ω] x := by
  by_cases hxi : x∈Ω
  · obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((hΩ.inter hU).mem_nhds ⟨hxi,hxU⟩)
    let S := closedBall x (r/2)
    have hS : S⊆Ω∩U := fun y hy=>hs (lt_of_le_of_lt hy (half_lt_self hr))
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
  · have hxb : x∈frontier Ω := by
      rw [frontier,hΩ.interior_eq]
      exact ⟨hx,hxi⟩
    obtain ⟨T,c,r,hT,hTi,_hc,_hr,_hTx,hcompact,hconv,hunique,hpoint,hsub,hnhds⟩ :=
      finite_C4_boundary_compact_convex_chart (hgraph x hxb) hU hxU
    exact ⟨T,closedBall c r∩{z : E | 0≤z 1},hT,hTi,hcompact,hconv,hunique,hpoint,hsub,hnhds⟩

end RadialPower.SignedGreen
