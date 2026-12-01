import EnergyBoundaryKernelFubini

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.EnergyBoundary

/-- The actual source potential supplies a circle average bound. The
pointwise potential comparison remains explicit for a PDE bridge. -/
theorem actual_complex_potential_circle_average_bound
    {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (f w : ℂ→ℝ)
    (hf : Measurable f) (hi : IntegrableOn f Ω) (hn : ∀z∈Ω,0≤f z)
    (c : ℂ) {R D : ℝ} (hR : 0<R) (hD : 1≤D)
    (hdist : ∀t:ℝ,∀z∈Ω,‖circleMap c R t-z‖≤D)
    (hw : CircleIntegrable w c R)
    (hpot : ∀t:ℝ,w (circleMap c R t) ≤
      (∫z in Ω,f z*(Real.log D-Real.log ‖circleMap c R t-z‖))/(2*Real.pi)) :
    Real.circleAverage w c R ≤
      ((Real.log D-Real.log R)/(2*Real.pi))*(∫z in Ω,f z) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  let ν : Measure ℂ := volume.restrict Ω
  let F : ℝ × ℂ → ℝ := fun p=>f p.2*(Real.log D-Real.log ‖circleMap c R p.1-p.2‖)
  have hF : Integrable F (μ.prod ν) :=
    actual_log_kernel_source_integrable hΩ f hf hi hn c hR hD hdist
  have hP : 0<2*Real.pi := by positivity
  have hle : (∫t in Ioc 0 (2*Real.pi),w (circleMap c R t)) ≤
      (∫t in Ioc 0 (2*Real.pi),∫z in Ω,F (t,z))/(2*Real.pi) := by
    rw [←integral_div]
    exact integral_mono_ae hw.1 (hF.integral_prod_left.div_const _)
      (ae_of_all _ hpot)
  have hb := actual_log_kernel_source_circle_bound hΩ f hf hi hn c hR hD hdist
  have hh := hle.trans (div_le_div_of_nonneg_right hb hP.le)
  have hmean : Real.circleAverage w c R =
      (∫t in Ioc 0 (2*Real.pi),w (circleMap c R t))/(2*Real.pi) := by
    rw [Real.circleAverage,intervalIntegral.integral_of_le hP.le]
    simp only [smul_eq_mul,div_eq_mul_inv]
    ring
  rw [hmean]
  have hfinal := div_le_div_of_nonneg_right hh hP.le
  convert hfinal using 1
  · rfl
  · field_simp [Real.pi_ne_zero]

end PlanarPDE.EnergyBoundary
