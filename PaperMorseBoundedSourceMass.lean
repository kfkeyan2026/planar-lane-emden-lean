import LinearLocalDiskCenter
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.MorseSphere
open RadialPower.ProjectedLinear

/-- A bounded entire planar Poisson field with absolutely integrable source
and logarithmic source moment has zero total signed source mass. The proof
uses the actual disk-center Green formula, including its boundary average. -/
theorem bounded_entire_source_mass_zero {u f:ℂ→ℝ} {M:ℝ}
    (hu:ContDiff ℝ 2 u) (hPDE:∀z,-Laplacian.laplacian u z=f z)
    (hb:∀z,|u z|≤M) (hf:Integrable f)
    (hlog:Integrable (fun z=>Real.log ‖z‖*f z)) : (∫z,f z)=0 := by
  let L:ℝ:=∫z,‖Real.log ‖z‖*f z‖
  let C:ℝ:=4*Real.pi*M+L
  have hmass:Tendsto (fun R:ℝ=>∫z in closedBall (0:ℂ) R,f z) atTop (𝓝 (∫z,f z)):=
    (aecover_closedBall tendsto_id).integral_tendsto_of_countably_generated hf
  have hbound:∀ᶠR:ℝ in atTop,‖∫z in closedBall (0:ℂ) R,f z‖≤C/Real.log R:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
    have hR0:0<R:=zero_lt_one.trans hR
    have hform:=(local_disk_center_green_formula isOpen_univ hu.contDiffOn hR0
      (subset_univ _) (fun z _=>hPDE z)).2.2
    have hcircle:|∫θ in -Real.pi..Real.pi,u (Complex.polarCoord.symm (R,θ))|≤M*(2*Real.pi):=by
      have hh:=intervalIntegral.norm_integral_le_of_norm_le_const
        (a:= -Real.pi) (b:=Real.pi) (C:=M)
        (f:=fun θ=>u (Complex.polarCoord.symm (R,θ)))
        (fun θ _=>by simpa only [Real.norm_eq_abs] using hb (Complex.polarCoord.symm (R,θ)))
      have he:|Real.pi-(-Real.pi)|=2*Real.pi:=by
        rw [abs_of_nonneg (by linarith [Real.pi_pos])]
        ring
      simpa only [Real.norm_eq_abs,he] using hh
    have hlogR:|∫z in closedBall (0:ℂ) R,Real.log ‖z‖*f z|≤L:=by
      rw [←Real.norm_eq_abs]
      apply (norm_integral_le_integral_norm _).trans
      exact setIntegral_le_integral hlog.norm (Eventually.of_forall fun z=>norm_nonneg _)
    have hcenter:|(2*Real.pi)*u 0|≤2*Real.pi*M:=by
      rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
      exact mul_le_mul_of_nonneg_left (hb 0) (by positivity)
    have he:Real.log R*(∫z in closedBall (0:ℂ) R,f z)=
        (2*Real.pi)*u 0-(∫θ in -Real.pi..Real.pi,u (Complex.polarCoord.symm (R,θ)))+
        (∫z in closedBall (0:ℂ) R,Real.log ‖z‖*f z):=by linarith only [hform]
    have hh:|Real.log R*(∫z in closedBall (0:ℂ) R,f z)|≤C:=by
      rw [he]
      calc
        _≤|(2*Real.pi)*u 0-(∫θ in -Real.pi..Real.pi,u (Complex.polarCoord.symm (R,θ)))|+
            |∫z in closedBall (0:ℂ) R,Real.log ‖z‖*f z|:=abs_add_le _ _
        _≤|(2*Real.pi)*u 0|+|∫θ in -Real.pi..Real.pi,u (Complex.polarCoord.symm (R,θ))|+L:=
          add_le_add (abs_sub _ _) hlogR
        _≤C:=by dsimp only [C]; linarith only [hcenter,hcircle]
    rw [abs_mul,abs_of_pos (Real.log_pos hR)] at hh
    rw [Real.norm_eq_abs]
    exact (le_div_iff₀ (Real.log_pos hR)).mpr (by simpa only [mul_comm] using hh)
  have hzero:Tendsto (fun R:ℝ=>∫z in closedBall (0:ℂ) R,f z) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hbound
      (Real.tendsto_log_atTop.const_div_atTop C)
  exact tendsto_nhds_unique hmass hzero

end PlanarArxiv.MorseSphere
