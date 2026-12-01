import PaperIdentificationActualCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
local notation "Plane" => PlanarPDE.Plane

/-- Actual coefficient convergence for the same-center finite radial
comparison. The source coefficient limits are derived, not assumed. -/
theorem MulticoreEntry.actual_coefficient_limits {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) (hk:0<κ) {a:closure D.region} (ha:a∈F)
    {r:ℝ} (hr:0<r) : ∀R:ℝ,
    TendstoUniformlyOn (actualRadialCoefficientU Z (ξ a) hp hq r)
      (fun y=>Real.exp (canonicalV κ y)) atTop (closedBall (0:Plane) R) ∧
    TendstoUniformlyOn (actualRadialCoefficientV Z (ξ a) hp hq r)
      (fun y=>Real.exp (canonicalU κ y)) atTop (closedBall (0:Plane) R) := by
  have hv := H.fixed_ratio_values hκ hk ha
  have hrad := H.radial_slope_limits hp hq hpt hqt hκ hk ha
  have hcU : Continuous (canonicalU κ) := continuousOn_univ.mp
    ((globalSolution (massRatioParameter globalSolution κ)).equation_u.continuous.comp
      continuous_norm.continuousOn (fun y _=>norm_nonneg y))
  have hcV : Continuous (canonicalV κ) := continuousOn_univ.mp
    ((globalSolution (massRatioParameter globalSolution κ)).equation_v.continuous.comp
      continuous_norm.continuousOn (fun y _=>norm_nonneg y))
  have hdU := power_source_derivative_locally_uniform hqt hcU hv.1
  have hdV := power_source_derivative_locally_uniform hpt hcV hv.2.1
  have hδ : ∀ᶠn in atTop,0<peakScale Z (ξ a) n :=
    (H.normalization a ha).mono (fun _ hn=>hn.2.2.1)
  have hR := positive_shrinking_scale_radius (H.scales a ha) hδ hr
  exact fun R=>⟨truncatedMeanSlope_locally_uniform_of_slopes hpt hR (fun R=>(hrad R).1) hdV R,
    truncatedMeanSlope_locally_uniform_of_slopes hqt hR (fun R=>(hrad R).2) hdU R⟩

end PlanarArxiv.Multicore
