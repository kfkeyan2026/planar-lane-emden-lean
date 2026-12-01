import LinearPhysicalRoughH2
import LinearLocalRoughH2
import ProjectionClassicalGlobalGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual interior H2 follows from the same true half-plane theory after
placing a compact cutoff at positive height. No Hessian premise is added. -/
theorem original_interior_H2_patch {Ω : Set E}
    (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) →
        ProjectionWeak.IsH01Poisson Ω f P → MemW2 P (Ω ∩ U) := by
  let c : E := coordinatesToPlane (0,1)
  let e := LinearIsometryEquiv.refl ℝ E
  let a := x - c
  let T := Rigid.chart e a
  let S := T ⁻¹' Ω
  have hTc : T c = x := by change c + (x - c) = x; abel
  have hS : IsOpen S := hΩ.preimage T.continuous
  have hhalf : IsOpen ProjectionBoundaryRegularity.UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hcS : c ∈ S ∩ ProjectionBoundaryRegularity.UpperHalfPlane :=
    ⟨by change T c ∈ Ω; rwa [hTc], by norm_num [c, coordinatesToPlane]⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (hS.inter hhalf) c hcS
  have hzero : ContDiff ℝ 4 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hzc : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) := by simp [HasCompactSupport]
  have hlocal : ∀ y ∈ ball c R,
      y ∈ euclideanGraphLift (fun _ => 0) ⁻¹' S ↔ y ∈ ProjectionBoundaryRegularity.UpperHalfPlane := by
    intro y hy
    rw [euclideanGraphLift_zero]
    exact iff_of_true (hball hy).1 (hball hy).2
  obtain ⟨r, hr, hrR, η, hη, hηc, hηs, hη1, hall⟩ :=
    local_graph_uniform_rough_H2 hS hzero hzc hR hlocal
  let U := T '' ball c r
  have hUΩ : U ⊆ Ω := by
    rintro y ⟨z, hz, rfl⟩
    exact (hball (ball_subset_ball hrR.le hz)).1
  refine ⟨U, T.isOpenMap _ isOpen_ball, ⟨c, mem_ball_self hr, hTc⟩, hUΩ, ?_⟩
  intro f P hf hP
  obtain ⟨_, hagree, w, hw⟩ := hall (f ∘ T) (P ∘ T)
    (hf.comp_measurePreserving (Rigid.chart_restrict_measurePreserving e a Ω))
    (Rigid.isH01Poisson_comp_chart e a hΩ hP)
  have hTzero : orientedGraphChart e a (show ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)) from contDiff_const) = T := by
    apply Homeomorph.ext
    intro y
    change Rigid.chart e a (euclideanGraphLift (fun _ => 0) y) = T y
    rw [euclideanGraphLift_zero]
    rfl
  have hdom : ∀ y ∈ ball c R,
      orientedGraphChart e a (show ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)) from contDiff_const) y ∈ Ω ↔ y ∈ ProjectionBoundaryRegularity.UpperHalfPlane := by
    rw [hTzero]
    intro y hy
    exact iff_of_true (hball hy).1 (hball hy).2
  let v₀ : E → ℝ := fun y => η y * (euclideanGraphLift (fun _ => 0) ⁻¹' S).indicator
    ((P ∘ T) ∘ euclideanGraphLift (fun _ => 0)) y
  have hagree' : EqOn v₀ (P ∘ orientedGraphChart e a
      (show ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)) from contDiff_const))
      (ball c r ∩ ProjectionBoundaryRegularity.UpperHalfPlane) := by
    rw [hTzero]
    intro y hy
    exact (hagree hy).trans (by simp only [Function.comp_apply, euclideanGraphLift_zero, id_eq])
  have hh := graph_H2_returns_original_patch e a hΩ
    (show ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)) from contDiff_const)
    hzc hrR.le hdom ⟨w, hw⟩ hagree'
  simpa only [hTzero] using hh

/-- Every point of the original closure has a physical H2 patch, selected
before the L2 forcing and original all-H01 solution. -/
theorem finite_C4_physical_H2_patch_at {Ω : Set E} (hΩ : IsOpen Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {x : E} (hx : x ∈ closure Ω) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) →
        ProjectionWeak.IsH01Poisson Ω f P → MemW2 P (Ω ∩ U) := by
  by_cases hxi : x ∈ Ω
  · obtain ⟨U, hU, hxU, _, hreg⟩ := original_interior_H2_patch hΩ hxi
    exact ⟨U, hU, hxU, hreg⟩
  · have hxb : x ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨hx, hxi⟩
    obtain ⟨e, a, ψ, I, W, c, hW, hI, hψ, hc, hbase, he, hdom⟩ := hgraph x hxb
    obtain ⟨U, hU, hxU, hreg⟩ := finite_C4_original_boundary_H2_patch e a
      hΩ hW hI hψ hc hbase hdom
    exact ⟨U, hU, he ▸ hxU, hreg⟩

end RadialPower.ProjectionBoundaryGeometry
