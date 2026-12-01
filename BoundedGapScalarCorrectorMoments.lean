import BoundedGapScalarCorrectorData
import BoundedGapScalarWronskian
import BoundedGapScalarWronskianLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter RadialShooting PlanarRadial
open scoped Topology
namespace RadialPower.BoundedGap

/-- The scalar correction constant is derived from the actual corrector IVP
and its actual integral flux. The explicit Wronskian primitive evaluates the
mass, without assuming a correction asymptotic or an integral value. -/
theorem actual_scalar_corrector_moments :
    (correctorMomentFamily globalSolution 1 0).1=((-12:ℝ),(-12:ℝ)) := by
  let a:=(correctorMomentFamily globalSolution 1 0).1.1
  let W:=fun r:ℝ=>r*(scalarFirstCorrector.dX r*scalarDilation r-
    scalarFirstCorrector.X r*scalarDilationSlope r)
  have hWr:∀r ≥ 0,W r=scalarCorrectionPrimitive r-12:=
    scalar_corrector_wronskian_identity
      scalarFirstCorrector.equation_X.continuous
      scalarFirstCorrector.equation_X.continuous_slope
      (fun r hr=>scalarFirstCorrector.equation_X.derivative r hr.le)
      scalar_firstCorrector_equation
  obtain ⟨C,_hC,hb⟩:=scalar_firstCorrector_log_bound
  have hb':∀ᶠr in atTop,|scalarFirstCorrector.X r| ≤ C*radialLogWeight r:=by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact hb r hr
  have hc:=scalar_corrector_mode_derivative_product_tendsto_zero hb'
  have hZa:Tendsto scalarDilation atTop (𝓝 (-1)):=scalar_dilation_mode_tendsto
  have hprod:=scalar_firstCorrector_flux_limit.mul hZa
  have hlimA:Tendsto W atTop (𝓝 a):=by
    convert hprod.sub hc using 1
    · funext r
      dsimp only [W,scalarDilationSlope]
      ring
    · dsimp only [a]
      ring
  have hlimP:Tendsto scalarCorrectionPrimitive atTop (𝓝 (0:ℝ)):=
    scalar_primitive_radial_tendsto_zero
  have hlim12:Tendsto W atTop (𝓝 (-12:ℝ)):=by
    have ht:Tendsto (fun r=>scalarCorrectionPrimitive r-12) atTop (𝓝 (-12:ℝ)):=by
      simpa using hlimP.sub_const 12
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact (hWr r hr).symm
  have ha:a=(-12:ℝ):=tendsto_nhds_unique hlimA hlim12
  apply Prod.ext
  · exact ha
  · exact scalar_firstCorrector_masses_eq.symm.trans ha

end RadialPower.BoundedGap
