import ProjectionTripleCutoffNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The actual zero-extended graph cutoff is Cn on the open half-plane.
Off the cutoff support it is locally zero; on its support the genuine
original-domain chart identity removes the indicator locally. -/
theorem graphCutoffProfile_contDiffOn {Ω:Set E} (hΩ:IsOpen Ω) {n:ℕ∞ω}
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ n χ) {η f:E→ℝ} (hη:ContDiff ℝ n η)
    (hf:ContDiffOn ℝ n f Ω)
    (hdom:∀x∈tsupport η,x∈euclideanGraphLift χ ⁻¹' Ω ↔ x∈HP) :
    ContDiffOn ℝ n (graphCutoffProfile Ω χ η f) HP := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hxη:x∈tsupport η
  · have hxΩ:euclideanGraphLift χ x∈Ω := (hdom x hxη).mpr hx
    have hfc:ContDiffAt ℝ n (f ∘ euclideanGraphLift χ) x :=
      ((hf _ hxΩ).contDiffAt (hΩ.mem_nhds hxΩ)).comp x (euclideanGraphLift_contDiff hχ).contDiffAt
    have he:graphCutoffProfile Ω χ η f =ᶠ[𝓝 x] (fun y=>η y*(f ∘ euclideanGraphLift χ) y) := by
      have hs:∀ᶠy in 𝓝 x,euclideanGraphLift χ y∈Ω :=
        (euclideanGraphLift_contDiff hχ).continuous.continuousAt (hΩ.mem_nhds hxΩ)
      filter_upwards [hs] with y hy
      have hy' : y ∈ euclideanGraphLift χ ⁻¹' Ω := hy
      simp only [graphCutoffProfile,indicator_of_mem hy']
    exact (hη.contDiffAt.mul hfc).congr_of_eventuallyEq he
  · have hz:η =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxη
    have he:graphCutoffProfile Ω χ η f =ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [hz] with y hy
      simp only [graphCutoffProfile,hy,Pi.zero_apply,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- The same support used by the energy proof supplies the actual compact
support hypothesis of the half-plane H2-to-L4 estimate. -/
theorem graphCutoffProfile_ae_indicator {Ω:Set E} {χ:ℝ→ℝ} {η f:E→ℝ} :
    graphCutoffProfile Ω χ η f =ᵐ[volume.restrict HP]
      (tsupport η).indicator (graphCutoffProfile Ω χ η f) := by
  filter_upwards [] with x
  by_cases hx:x∈tsupport η
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx,graphCutoffProfile,image_eq_zero_of_notMem_tsupport hx,zero_mul]

end RadialPower.Residual.Spatial
