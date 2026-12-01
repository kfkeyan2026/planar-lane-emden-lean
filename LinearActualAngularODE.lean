import LinearAngularProjectionLaplacian
import LinearAngularWeightCalculus
import LinearEntireHigherModes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem actual_real_angular_laplacian {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (k : ℤ) (r : ℝ) :
    r^2*deriv (deriv (angularRealProfile f k)) r+r*deriv (angularRealProfile f k) r-
      (k:ℝ)^2*angularRealProfile f k r = r^2*angularRealProfile (Laplacian.laplacian f) k r := by
  let w : C(AddCircle (1:ℝ),ℝ) := ⟨fun a => (fourier (T:=1) (-k) a).re,
    Complex.continuous_re.comp (fourier (T:=1) (-k)).continuous⟩
  have he (t : ℝ) : deriv (deriv (fun s : ℝ => w (s:AddCircle (1:ℝ)))) t =
      -((2*Real.pi)^2*(k:ℝ)^2)*w (t:AddCircle (1:ℝ)) := by
    change deriv (deriv (realAngularWeight k)) t = -((2*Real.pi)^2*(k:ℝ)^2)*realAngularWeight k t
    rw [(angular_weights_second k t).1]
    ring
  exact actual_radial_projection_laplacian hf w (angular_weights_C2 k).1
    (angular_weights_periodic_endpoints k).1 (angular_weights_periodic_endpoints k).2.1 he r

theorem actual_imag_angular_laplacian {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (k : ℤ) (r : ℝ) :
    r^2*deriv (deriv (angularImagProfile f k)) r+r*deriv (angularImagProfile f k) r-
      (k:ℝ)^2*angularImagProfile f k r = r^2*angularImagProfile (Laplacian.laplacian f) k r := by
  let w : C(AddCircle (1:ℝ),ℝ) := ⟨fun a => (fourier (T:=1) (-k) a).im,
    Complex.continuous_im.comp (fourier (T:=1) (-k)).continuous⟩
  have he (t : ℝ) : deriv (deriv (fun s : ℝ => w (s:AddCircle (1:ℝ)))) t =
      -((2*Real.pi)^2*(k:ℝ)^2)*w (t:AddCircle (1:ℝ)) := by
    change deriv (deriv (imagAngularWeight k)) t = -((2*Real.pi)^2*(k:ℝ)^2)*imagAngularWeight k t
    rw [(angular_weights_second k t).2]
    ring
  exact actual_radial_projection_laplacian hf w (angular_weights_C2 k).2
    (angular_weights_periodic_endpoints k).2.2.1 (angular_weights_periodic_endpoints k).2.2.2 he r

/-- A genuine radial coefficient in the plane PDE factors through the
actual angular integral, because the circle has exactly radius r. -/
theorem actual_circle_average_radial_source {f g : ℂ → ℝ} {a : ℝ → ℝ}
    (hPDE : ∀ z : ℂ, -Laplacian.laplacian f z = a ‖z‖*g z)
    (w : AddCircle (1:ℝ) → ℝ) {r : ℝ} (hr : 0 < r) :
    rayAngularAverage AddCircle.haarAddCircle (Laplacian.laplacian f) (fourier (T:=1) 1) w r =
      -a r*rayAngularAverage AddCircle.haarAddCircle g (fourier (T:=1) 1) w r := by
  unfold rayAngularAverage
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    have hn : ‖r • fourier (T:=1) 1 t‖=r := by
      have hc : ‖fourier (T:=1) 1 t‖=1 := Circle.norm_coe _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hc,mul_one]
    have he := hPDE (r • fourier (T:=1) 1 t)
    rw [hn] at he
    change Laplacian.laplacian f (r • fourier (T:=1) 1 t)*w t =
      -a r*(g (r • fourier (T:=1) 1 t)*w t)
    have hl : Laplacian.laplacian f (r • fourier (T:=1) 1 t) = -(a r*g (r • fourier (T:=1) 1 t)) := by linarith
    rw [hl]
    ring

/-- The actual real Fourier profiles of a genuine entire-plane coupled
linearized solution satisfy the true angular radial ODE. -/
theorem entire_PDE_real_angular_mode {s : ℝ} (sol : Solution s) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp (sol.v ‖z‖)*g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp (sol.u ‖z‖)*f z) (k : ℤ) :
    EntireAngularMode sol ((k:ℝ)^2) (angularRealProfile f k) (angularRealProfile g k) := by
  refine ⟨fun r _ => (actual_angular_profiles_C2 hf k).1.contDiffAt,
    fun r _ => (actual_angular_profiles_C2 hg k).1.contDiffAt,?_,?_⟩
  · intro r hr
    have h := actual_real_angular_laplacian hf k r
    have he := actual_circle_average_radial_source (a:=fun r => Real.exp (sol.v r)) (f:=f) (g:=g) hPDEf (fun t => (fourier (T:=1) (-k) t).re) hr
    change angularRealProfile (Laplacian.laplacian f) k r =
      -Real.exp (sol.v r)*angularRealProfile g k r at he
    rw [he] at h
    field_simp
    nlinarith [h]
  · intro r hr
    have h := actual_real_angular_laplacian hg k r
    have he := actual_circle_average_radial_source (a:=fun r => Real.exp (sol.u r)) (f:=g) (g:=f) hPDEg (fun t => (fourier (T:=1) (-k) t).re) hr
    change angularRealProfile (Laplacian.laplacian g) k r =
      -Real.exp (sol.u r)*angularRealProfile f k r at he
    rw [he] at h
    field_simp
    nlinarith [h]

/-- The actual imaginary Fourier profiles of a genuine entire-plane coupled
linearized solution satisfy the true angular radial ODE. -/
theorem entire_PDE_imag_angular_mode {s : ℝ} (sol : Solution s) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp (sol.v ‖z‖)*g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp (sol.u ‖z‖)*f z) (k : ℤ) :
    EntireAngularMode sol ((k:ℝ)^2) (angularImagProfile f k) (angularImagProfile g k) := by
  refine ⟨fun r _ => (actual_angular_profiles_C2 hf k).2.contDiffAt,
    fun r _ => (actual_angular_profiles_C2 hg k).2.contDiffAt,?_,?_⟩
  · intro r hr
    have h := actual_imag_angular_laplacian hf k r
    have he := actual_circle_average_radial_source (a:=fun r => Real.exp (sol.v r)) (f:=f) (g:=g) hPDEf (fun t => (fourier (T:=1) (-k) t).im) hr
    change angularImagProfile (Laplacian.laplacian f) k r =
      -Real.exp (sol.v r)*angularImagProfile g k r at he
    rw [he] at h
    field_simp
    nlinarith [h]
  · intro r hr
    have h := actual_imag_angular_laplacian hg k r
    have he := actual_circle_average_radial_source (a:=fun r => Real.exp (sol.u r)) (f:=g) (g:=f) hPDEg (fun t => (fourier (T:=1) (-k) t).im) hr
    change angularImagProfile (Laplacian.laplacian g) k r =
      -Real.exp (sol.u r)*angularImagProfile f k r at he
    rw [he] at h
    field_simp
    nlinarith [h]

end RadialPower.LinearInverse
