import ProjectionFiniteBoundaryLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- All chart and cutoff choices precede every input function. The actual
local equality with the original graph and its specified boundary point are
retained, so subsequent uniform estimates can use the same geometry. -/
theorem finite_C4_uniform_boundary_cutoff {Ω V : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hV : IsOpen V) {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I) {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ V)
    (hgraph : ∀ y ∈ V, y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ s > 0, Metric.ball c s ⊆ I ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧ EqOn χ ψ (Metric.ball c s) ∧
      χ c = ψ c ∧ ∃ R > 0,
      (∀ x ∈ Metric.ball (coordinatesToPlane (c,0)) R,
        x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) ∧
      ∃ r > 0, r < R ∧ ∃ η : EuclideanPlane → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (coordinatesToPlane (c,0)) R ∧
        EqOn η (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) r) ∧
        ∀ u : EuclideanPlane → ℝ, DeGiorgi.MemH01 u Ω →
          DeGiorgi.MemH01
            (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator
              (u ∘ euclideanGraphLift χ) x) HalfPlane ∧
          EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator
              (u ∘ euclideanGraphLift χ) x) (u ∘ euclideanGraphLift χ)
            (Metric.ball (coordinatesToPlane (c,0)) r ∩ HalfPlane) := by
  obtain ⟨s,hs,hsI,χ,hχ,hcompact,he,K,_,hK,_,_⟩ :=
    finite_C4_graph_lipschitz_extension hI hψ hc
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨R,hR,hlocal⟩ := graph_description_local_halfPlane hV hχ₁ hs he hbase hgraph
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ₁).continuous
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  let z := coordinatesToPlane (c,0)
  let β : ContDiffBump z := ⟨R/4,R/2,by positivity,by linarith⟩
  have hβs : tsupport β ⊆ Metric.ball z R := by
    rw [β.tsupport_eq]
    exact Metric.closedBall_subset_ball (show β.rOut < R by change R/2 < R; linarith)
  have hβ1 : EqOn (β : EuclideanPlane → ℝ) (fun _ => 1) (Metric.ball z (R/4)) := by
    intro x hx
    exact β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have htarget : tsupport β ∩ (euclideanGraphLift χ ⁻¹' Ω) ⊆ HalfPlane := by
    intro x hx
    exact (hlocal x (hβs hx.1)).mp hx.2
  refine ⟨s,hs,hsI,χ,hχ,hcompact,he,he (Metric.mem_ball_self hs),R,hR,hlocal,
    R/4,by positivity,by linarith,β,β.contDiff,β.hasCompactSupport,hβs,hβ1,?_⟩
  intro u hu
  have huS := h01_graph_pullback_memH01 hΩ hχ₁ (fun x _ => hK (x 0)) hu
  refine ⟨compact_smooth_cutoff_zero_extension_memH01 hS hT huS
    β.contDiff β.hasCompactSupport htarget,?_⟩
  intro x hx
  have hxR : x ∈ Metric.ball z R := Metric.ball_subset_ball (by linarith) hx.1
  have hxS := (hlocal x hxR).mpr hx.2
  change β x*(euclideanGraphLift χ ⁻¹' Ω).indicator (u ∘ euclideanGraphLift χ) x = _
  rw [hβ1 hx.1,indicator_of_mem hxS,one_mul]

#print axioms finite_C4_uniform_boundary_cutoff
end RadialPower.ProjectionBoundaryGeometry
