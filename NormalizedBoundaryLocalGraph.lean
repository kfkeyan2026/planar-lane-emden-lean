import NormalizedBoundaryGraphGeometry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace PlanarPDE.NormalizedBoundary
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- A genuine local epigraph representation identifies actual frontier points. -/
theorem frontier_local_graph_eq {Ω W : Set V} (hΩ : IsOpen Ω) (hW : IsOpen W)
    (T : V ≃ₜ V) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hgraph : ∀y∈W, T y ∈ Ω ↔ χ (y 0) < y 1)
    {y : V} (hy : y ∈ W) (hyF : T y ∈ frontier Ω) : y 1 = χ (y 0) := by
  have hcl : y ∈ closure (T ⁻¹' Ω) := by
    rw [←T.preimage_closure]
    exact frontier_subset_closure hyF
  have hclW : y ∈ closure (W ∩ T ⁻¹' Ω) := hW.inter_closure ⟨hy,hcl⟩
  have hclosed : IsClosed {z : V | χ (z 0) ≤ z 1} :=
    isClosed_le (hχ.comp (by fun_prop)) (by fun_prop)
  have hle : χ (y 0) ≤ y 1 :=
    closure_minimal (fun z hz => (hgraph z hz.1).mp hz.2 |>.le) hclosed hclW
  have hn : ¬χ (y 0) < y 1 := by
    intro hh
    exact ((hΩ.frontier_eq ▸ hyF).2) ((hgraph y hy).mpr hh)
  exact le_antisymm (le_of_not_gt hn) hle

/-- Each original C2 boundary point has a neighborhood whose actual frontier
is contained in a rigid image of one compact globally Lipschitz graph arc. -/
theorem C2GraphBoundaryAt.local_lipschitz_arc {Ω : Set V} (hΩ : IsOpen Ω)
    {x : V} (hx : C2GraphBoundaryAt Ω x) :
    ∃ (e : V ≃ₗᵢ[ℝ] V) (a : V) (χ : ℝ → ℝ) (L : NNReal) (c r : ℝ)
      (U : Set V), 0 < r ∧ LipschitzWith L χ ∧ IsOpen U ∧ x ∈ U ∧
      ∀z∈frontier Ω ∩ U, ∃s∈Icc (c-r) (c+r),
        z = Rigid.chart e a (coordinatesToPlane (s,χ s)) := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,hxbase,hgraph⟩ := hx
  obtain ⟨r,hr,_hrI,χ,hχ,heq,L,hL⟩ :=
    finite_C1_graph_lipschitz_extension hI (hψ.of_le (by norm_num)) hc
  let W' : Set V := W ∩ {y : V | y 0 ∈ ball c r}
  have hW' : IsOpen W' := hW.inter (isOpen_ball.preimage (by fun_prop))
  have hbase' : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ W' := by
    refine ⟨hbase,?_⟩
    change c ∈ ball c r
    exact mem_ball_self hr
  refine ⟨e,a,χ,L,c,r,(Rigid.chart e a) '' W',hr,hL,
    (Rigid.chart e a).isOpenMap _ hW',?_,?_⟩
  · exact ⟨_,hbase',hxbase⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := hz.2
    have hyF : Rigid.chart e a y ∈ frontier Ω := hz.1
    have hgr : ∀y∈W',Rigid.chart e a y ∈ Ω ↔ χ (y 0) < y 1 := by
      intro v hv
      rw [heq hv.2]
      exact hgraph v hv.1
    have he := frontier_local_graph_eq hΩ hW' (Rigid.chart e a) hχ.continuous hgr hy hyF
    refine ⟨y 0,?_,?_⟩
    · have hh : |y 0-c| < r := by
        simpa only [mem_ofPred_eq,mem_ball,Real.dist_eq] using hy.2
      exact ⟨by linarith [(abs_lt.mp hh).1],by linarith [(abs_lt.mp hh).2]⟩
    · congr 1
      ext i
      fin_cases i
      · rfl
      · exact he

end PlanarPDE.NormalizedBoundary
