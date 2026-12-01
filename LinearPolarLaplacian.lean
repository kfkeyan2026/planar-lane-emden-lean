import LinearPolarCurve
import LinearAngularIntegration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- The actual period-one polar trace has matching true first derivatives. -/
theorem actual_polar_trace_periodic {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (r : ℝ) :
    ContDiff ℝ 2 (fun t => f (r • unitAngularCurve t)) ∧
    f (r • unitAngularCurve 1) = f (r • unitAngularCurve 0) ∧
    deriv (fun t => f (r • unitAngularCurve t)) 1 =
      deriv (fun t => f (r • unitAngularCurve t)) 0 := by
  have hc : ContDiff ℝ 2 (fun t => f (r • unitAngularCurve t)) :=
    hf.comp (unitAngularCurve_C2.const_smul r)
  have he : unitAngularCurve 1 = unitAngularCurve 0 := by
    simpa only [zero_add] using unitAngularCurve_periodic 0
  have hd (t : ℝ) : deriv (fun t => f (r • unitAngularCurve t)) t =
      fderiv ℝ f (r • unitAngularCurve t) (r • ((2*Real.pi) • (Complex.I*unitAngularCurve t))) := by
    exact ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      ((unitAngularCurve_hasDerivAt t).const_smul r)).deriv
  exact ⟨hc,by rw [he],by rw [hd,hd,he]⟩

/-- A genuine polar Laplacian identity, including the exact period-one factor.
No radial or angular PDE is a hypothesis. -/
theorem actual_polar_laplacian {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (r t : ℝ) :
    (2*Real.pi)^2*r^2*Laplacian.laplacian f (r • unitAngularCurve t) =
      (2*Real.pi)^2*r^2*fderiv ℝ (fderiv ℝ f) (r • unitAngularCurve t)
        (unitAngularCurve t) (unitAngularCurve t) +
      (2*Real.pi)^2*r*fderiv ℝ f (r • unitAngularCurve t) (unitAngularCurve t) +
      deriv (deriv (fun s => f (r • unitAngularCurve s))) t := by
  have he : ‖unitAngularCurve t‖=1 := Circle.norm_coe _
  rw [laplacian_complex_rotated f _ he,actual_polar_second_derivative hf]
  ring

/-- Normalized Haar measure on the period-one circle is exactly integration
on one real angular period, without an extra geometric factor. -/
theorem haar_one_eq_interval (F : AddCircle (1:ℝ) → ℝ) :
    (∫ a, F a ∂AddCircle.haarAddCircle) = ∫ t in (0:ℝ)..1, F (t:AddCircle (1:ℝ)) := by
  have h := AddCircle.intervalIntegral_preimage (1:ℝ) 0 F
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  simpa using h.symm

/-- The genuine first two radial derivatives of a circle average expressed
in real angular coordinates for the actual integration-by-parts step. -/
theorem actual_radial_average_interval {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    (w : C(AddCircle (1:ℝ),ℝ)) (r : ℝ) :
    rayAngularAverage AddCircle.haarAddCircle f (fourier (T:=1) 1) w r =
      (∫ t in (0:ℝ)..1, f (r • unitAngularCurve t)*w (t:AddCircle (1:ℝ))) ∧
    deriv (rayAngularAverage AddCircle.haarAddCircle f (fourier (T:=1) 1) w) r =
      (∫ t in (0:ℝ)..1, fderiv ℝ f (r • unitAngularCurve t) (unitAngularCurve t)*w (t:AddCircle (1:ℝ))) ∧
    deriv (deriv (rayAngularAverage AddCircle.haarAddCircle f (fourier (T:=1) 1) w)) r =
      (∫ t in (0:ℝ)..1, fderiv ℝ (fderiv ℝ f) (r • unitAngularCurve t)
        (unitAngularCurve t) (unitAngularCurve t)*w (t:AddCircle (1:ℝ))) := by
  have h := rayAngularAverage_contDiff_two AddCircle.haarAddCircle hf
    (fourier (T:=1) 1).continuous w.continuous
  refine ⟨haar_one_eq_interval _,?_,?_⟩
  · rw [h.2.1]
    exact haar_one_eq_interval _
  · rw [h.2.2]
    exact haar_one_eq_interval _

end RadialPower.LinearInverse
