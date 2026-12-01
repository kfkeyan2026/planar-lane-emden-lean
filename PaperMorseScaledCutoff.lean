import LinearCutoffCommutatorIntegral
import LinearLocalRescaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem fderiv_dilation {f:E→ℝ} (hf:ContDiff ℝ 1 f) (r:ℝ) (x:E) :
    fderiv ℝ (fun y:E=>f (r • y)) x=r • fderiv ℝ f (r • x) := by
  have hh:=((hf.differentiable (by norm_num) (r • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).const_smul r)
  convert! hh.fderiv using 1
  ext v
  simp

theorem gradient_dilation {f:E→ℝ} (hf:ContDiff ℝ 1 f) (r:ℝ) (x:E) :
    gradient (fun y:E=>f (r • y)) x=r • gradient f (r • x) := by
  simp only [gradient,fderiv_dilation hf,map_smul]

/-- Exact cancellation of the two-dimensional Jacobian and the second
derivative scale in a cutoff commutator. -/
theorem cutoffCommutator_dilation {χ ψ:E→ℝ}
    (hχ:ContDiff ℝ 2 χ) (hψ:ContDiff ℝ 1 ψ) {R:ℝ} (hR:0<R) (y:E) :
    cutoffCommutator (fun x:E=>χ (R⁻¹ • x)) ψ (R • y)=
      R⁻¹^2*cutoffCommutator χ (fun x:E=>ψ (R • x)) y := by
  have hl:=laplacian_translate_rescale χ (0:E) (inv_ne_zero hR.ne') (R • y)
  simp only [zero_add,smul_smul,inv_mul_cancel₀ hR.ne',one_smul] at hl
  dsimp only [cutoffCommutator]
  rw [gradient_dilation (hχ.of_le (by norm_num)),fderiv_dilation hψ,hl]
  simp only [smul_smul,inv_mul_cancel₀ hR.ne',one_smul,map_smul,_root_.smul_apply,smul_eq_mul]
  field_simp [hR.ne']

theorem rescaled_annular_decay {ψ:E→ℝ} (hψ:ContDiff ℝ 1 ψ) {C R:ℝ}
    (hC:0≤C) (hR:1≤R)
    (hval:∀x,|ψ x|≤C/(1+‖x‖))
    (hD:∀x,‖fderiv ℝ ψ x‖≤C/(1+‖x‖)^2)
    {y:E} (hy:1≤‖y‖) :
    |ψ (R • y)|+‖fderiv ℝ (fun x:E=>ψ (R • x)) y‖≤2*C/R := by
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hn:‖R • y‖=R*‖y‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR0]
  have hden:R≤1+‖R • y‖:=by rw [hn]; nlinarith
  have hv:|ψ (R • y)|≤C/R:=(hval _).trans (div_le_div_of_nonneg_left hC hR0 hden)
  have hd:‖fderiv ℝ (fun x:E=>ψ (R • x)) y‖≤C/R:=by
    rw [fderiv_dilation hψ,norm_smul,Real.norm_eq_abs,abs_of_pos hR0]
    calc
      _≤R*(C/(1+‖R • y‖)^2):=mul_le_mul_of_nonneg_left (hD _) hR0.le
      _≤R*(C/R^2):=mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hC (sq_pos_of_pos hR0) (by nlinarith)) hR0.le
      _=C/R:=by field_simp
  calc
    _ ≤ C/R+C/R := add_le_add hv hd
    _ = 2*C/R := by ring

end PlanarArxiv.MorseSphere
