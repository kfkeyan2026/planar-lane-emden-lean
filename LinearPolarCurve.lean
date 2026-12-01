import LinearPolarHessianTrace
import Mathlib.Analysis.Fourier.AddCircle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- A genuine second derivative along an actual twice differentiable curve. -/
theorem second_deriv_comp_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {γ γ' γ'' : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : ∀ t, HasDerivAt γ' (γ'' t) t) (t : ℝ) :
    deriv (deriv (fun s => f (γ s))) t =
      fderiv ℝ (fderiv ℝ f) (γ t) (γ' t) (γ' t) + fderiv ℝ f (γ t) (γ'' t) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : deriv (fun s => f (γ s)) = (fun s => fderiv ℝ f (γ s) (γ' s)) := by
    funext s
    exact ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv
  rw [he]
  exact (((hdf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hγ t)).clm_apply
    (hγ' t)).deriv

def unitAngularCurve (t : ℝ) : ℂ := fourier (T:=1) 1 (t : AddCircle (1:ℝ))

theorem unitAngularCurve_C2 : ContDiff ℝ 2 unitAngularCurve := by
  unfold unitAngularCurve
  simp_rw [fourier_coe_apply]
  have hc : ContDiff ℝ 2 (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

theorem unitAngularCurve_hasDerivAt (t : ℝ) :
    HasDerivAt unitAngularCurve ((2*Real.pi) • (Complex.I*unitAngularCurve t)) t := by
  convert! (hasDerivAt_fourier (T:=1) 1 t) using 1
  simp only [unitAngularCurve,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Int.cast_one,Complex.ofReal_one,mul_one,div_one]
  ring

theorem unitAngularCurve_second (t : ℝ) :
    HasDerivAt (fun s => (2*Real.pi) • (Complex.I*unitAngularCurve s))
      (-((2*Real.pi)^2) • unitAngularCurve t) t := by
  have h := (unitAngularCurve_hasDerivAt t).const_mul Complex.I
  have hh := h.const_smul (2*Real.pi)
  convert! hh using 1
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_neg,
    Complex.ofReal_pow]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem unitAngularCurve_periodic : Function.Periodic unitAngularCurve 1 := by
  intro t
  unfold unitAngularCurve
  rw [AddCircle.coe_add_period]

/-- True second angular derivative with the exact period-one factor (2 pi)^2. -/
theorem actual_polar_second_derivative {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (r t : ℝ) :
    deriv (deriv (fun s => f (r • unitAngularCurve s))) t =
      (2*Real.pi)^2 * (r^2 *
        fderiv ℝ (fderiv ℝ f) (r • unitAngularCurve t)
          (Complex.I*unitAngularCurve t) (Complex.I*unitAngularCurve t) -
        r * fderiv ℝ f (r • unitAngularCurve t) (unitAngularCurve t)) := by
  have h := second_deriv_comp_curve hf
    (fun t => (unitAngularCurve_hasDerivAt t).const_smul r)
    (fun t => (unitAngularCurve_second t).const_smul r) t
  convert! h using 1
  simp only [map_smul,smul_apply,smul_eq_mul,Pi.smul_apply]
  ring

end RadialPower.LinearInverse
