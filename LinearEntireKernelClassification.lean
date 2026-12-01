import LinearEntireThreeModes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem radial_complex_circle_derivatives {w dw source : ℝ → ℝ}
    (hw : RegularEquation w dw source) (hd0 : dw 0=0)
    {r : ℝ} (hr : 0 ≤ r) {a : ℂ} (ha : ‖a‖=1) (d e : ℝ) :
    fderiv ℝ (fun z : ℂ => w ‖z‖) (r • a) (r • a) = r*deriv w r ∧
    fderiv ℝ (fun z : ℂ => w ‖z‖) (r • a) ((d:ℂ)+(e:ℂ)*Complex.I) =
      dw r*(d*a.re+e*a.im) := by
  have hn : ‖r • a‖=r := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,ha,mul_one]
  rw [(radial_hasFDerivAt hw.derivative hd0 (r • a)).fderiv]
  simp only [radialDerivative,smul_apply,smul_eq_mul,innerSL_apply_apply]
  have hii : inner ℝ a ((d:ℂ)+(e:ℂ)*Complex.I)=d*a.re+e*a.im := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
    simp [Complex.mul_re,Complex.mul_im]
  rw [real_inner_self_eq_norm_sq,hn,real_inner_smul_left,hii,←hw.slope_eq_deriv hr]
  by_cases hr0 : r=0
  · simp [hr0,hd0]
  · constructor <;> field_simp

/-- Every genuinely bounded classical entire solution of the coupled
linearization is a dilation plus an actual directional translation derivative.
No angular regularity, endpoint rates, or kernel representation is assumed. -/
theorem actual_entire_kernel_classification {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp ((globalSolution s).v ‖z‖)*g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp ((globalSolution s).u ‖z‖)*f z)
    (hb : ∃ M : ℝ, ∀ z : ℂ, |f z| ≤ M ∧ |g z| ≤ M) :
    ∃ c : ℝ, ∃ v : ℂ, ∀ z : ℂ,
      f z = c*(2+fderiv ℝ (fun x : ℂ => (globalSolution s).u ‖x‖) z z) +
        fderiv ℝ (fun x : ℂ => (globalSolution s).u ‖x‖) z v ∧
      g z = c*(2+fderiv ℝ (fun x : ℂ => (globalSolution s).v ‖x‖) z z) +
        fderiv ℝ (fun x : ℂ => (globalSolution s).v ‖x‖) z v := by
  obtain ⟨c,d,e,hc⟩ := actual_entire_three_modes hs hf hg hPDEf hPDEg hb
  refine ⟨c,(d:ℂ)+(e:ℂ)*Complex.I,fun z => ?_⟩
  let a : AddCircle (1:ℝ) := ((z.arg/(2*Real.pi) : ℝ) : AddCircle (1:ℝ))
  have he : fourier (T:=1) 1 a = Complex.exp ((z.arg:ℂ)*Complex.I) := by
    change fourier (T:=1) 1 ((z.arg/(2*Real.pi):ℝ):AddCircle (1:ℝ)) = _
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hz : ‖z‖ • fourier (T:=1) 1 a=z := by
    rw [he,Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I z
  have han : ‖fourier (T:=1) 1 a‖=1 := Circle.norm_coe _
  have hcu := radial_complex_circle_derivatives (globalSolution s).equation_u
    (globalSolution s).initial_du (norm_nonneg z) han d e
  have hcv := radial_complex_circle_derivatives (globalSolution s).equation_v
    (globalSolution s).initial_dv (norm_nonneg z) han d e
  have h := hc ‖z‖ (norm_nonneg z) a
  rw [hz] at h hcu hcv
  rw [hcu.1,hcu.2,hcv.1,hcv.2]
  constructor <;> nlinarith only [h.1,h.2]

end RadialPower.LinearInverse
