import PaperLogFixedPointRegularity
import PaperLogGradientOperator
import PaperLogKernelClassification
import PaperLogPotentialDifferentiability
import RadialShootingPlanar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff BoundedContinuousFunction
namespace PlanarArxiv.LogInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "B" => (E →ᵇ ℝ)

def radialCoefficientU (s:ℝ) (z:E):ℝ:=Real.exp ((globalSolution s).u ‖z‖)
def radialCoefficientV (s:ℝ) (z:E):ℝ:=Real.exp ((globalSolution s).v ‖z‖)

theorem radial_coefficients_C1 (s:ℝ) :
    ContDiff ℝ 1 (radialCoefficientU s) ∧ ContDiff ℝ 1 (radialCoefficientV s) := by
  exact ⟨((globalSolution s).toPlanarEntire.smooth_u.of_le (by norm_num)).exp,
    ((globalSolution s).toPlanarEntire.smooth_v.of_le (by norm_num)).exp⟩

/-- The normalized BCF fixed-point kernel is killed by the actual two
center values and the gradient of the second physical potential. -/
theorem normalized_log_kernel_zero {s m C:ℝ}
    (hs:s∈finiteMassParameters globalSolution) (hm:2 < m) (hC:0 ≤ C)
    (hU:∀z,|radialCoefficientU s z| ≤ C*(1+‖z‖)^(-m))
    (hV:∀z,|radialCoefficientV s z| ≤ C*(1+‖z‖)^(-m))
    (f g:B)
    (hf:∀y,f y=bridgePotential (fun z=>radialCoefficientV s z*(ell z*g z)) y/ell y)
    (hg:∀y,g y=bridgePotential (fun z=>radialCoefficientU s z*(ell z*f z)) y/ell y)
    (hf0:f 0=0) (hg0:g 0=0)
    (hgrad:bridgeGradient (fun z=>radialCoefficientU s z*(ell z*f z))=0) :
    f=0 ∧ g=0 := by
  let u:E→ℝ:=fun z=>ell z*f z
  let v:E→ℝ:=fun z=>ell z*g z
  let M:=‖f‖+‖g‖
  have hM:0 ≤ M:=add_nonneg (norm_nonneg f) (norm_nonneg g)
  have hell (z:E):0 < ell z:=zero_lt_one.trans_le (one_le_ell z)
  have hub (z:E):|u z| ≤ M*ell z:=by
    have hz:=BoundedContinuousFunction.norm_coe_le_norm f z
    have hn:|f z| ≤ M:=(show |f z| ≤ ‖f‖ by simpa only [Real.norm_eq_abs] using hz).trans
      (le_add_of_nonneg_right (norm_nonneg g))
    simpa only [u,abs_mul,abs_of_pos (hell z),mul_comm (ell z)] using
      mul_le_mul_of_nonneg_right hn (hell z).le
  have hvb (z:E):|v z| ≤ M*ell z:=by
    have hz:=BoundedContinuousFunction.norm_coe_le_norm g z
    have hn:|g z| ≤ M:=(show |g z| ≤ ‖g‖ by simpa only [Real.norm_eq_abs] using hz).trans
      (le_add_of_nonneg_left (norm_nonneg f))
    simpa only [v,abs_mul,abs_of_pos (hell z),mul_comm (ell z)] using
      mul_le_mul_of_nonneg_right hn (hell z).le
  have hue (y:E):u y=bridgePotential (fun z=>radialCoefficientV s z*v z) y:=by
    dsimp only [u,v]
    rw [hf y,mul_div_cancel₀ _ (hell y).ne']
  have hve (y:E):v y=bridgePotential (fun z=>radialCoefficientU s z*u z) y:=by
    dsimp only [u,v]
    rw [hg y,mul_div_cancel₀ _ (hell y).ne']
  obtain ⟨hcu,hcv⟩:=radial_coefficients_C1 s
  obtain ⟨hu2,hv2,hpu,hpv⟩:=bridgePotential_fixedPoint_regularity hm hC hM
    hcv hcu hV hU (continuous_ell.mul f.continuous) (continuous_ell.mul g.continuous)
    hub hvb hue hve
  let src:=fun z=>radialCoefficientU s z*u z
  have hsrc:AEStronglyMeasurable src volume:=
    (hcu.continuous.mul (continuous_ell.mul f.continuous)).aestronglyMeasurable
  obtain ⟨K,hK,hpre⟩:=PaperLogInverseUniformTailPrerequisites m hm
  obtain ⟨hi,hw,hb⟩:=hpre (C*‖f‖) src (mul_nonneg hC (norm_nonneg f)) hsrc
    (Filter.Eventually.of_forall (weighted_bcf_source_envelope m C hC hU f))
  have hvD:fderiv ℝ v 0=0:=by
    have hd:=bridgePotential_hasFDerivAt_zero src hsrc hi (C*‖f‖*K)
      (mul_nonneg (mul_nonneg hC (norm_nonneg f)) hK.le) hb hw
    change bridgeGradient src=0 at hgrad
    rw [hgrad,map_zero] at hd
    have he:v=bridgePotential src:=funext hve
    rw [he]
    exact hd.fderiv
  have huBase:u 0=0:=by change ell 0 * f 0=0; rw [hf0,mul_zero]
  have hvBase:v 0=0:=by change ell 0 * g 0=0; rw [hg0,mul_zero]
  obtain ⟨hu0,hv0⟩:=actual_log_plane_kernel_zero (f:=u) (g:=v) hs hu2 hv2 hpu hpv
    ⟨M,hM,fun z=>⟨hub z,hvb z⟩⟩
    huBase hvBase hvD
  constructor
  · ext z
    have hz:ell z*f z=0:=congrFun hu0 z
    exact (mul_eq_zero.mp hz).resolve_left (hell z).ne'
  · ext z
    have hz:ell z*g z=0:=congrFun hv0 z
    exact (mul_eq_zero.mp hz).resolve_left (hell z).ne'

end PlanarArxiv.LogInverse
