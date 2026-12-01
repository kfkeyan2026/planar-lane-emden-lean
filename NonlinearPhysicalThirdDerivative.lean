import NonlinearPhysicalSecondDerivative
import FiniteExpansionArgumentRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.Residual
open PowerParameter ProjectionCell

/-- The positive-part physical power is genuinely C3 for p>3, including
across zero. -/
theorem positive_part_power_contDiff_three {p : ℝ} (hp : 3<p) :
    ContDiff ℝ 3 (fun t : ℝ => (max t 0)^p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have h := (positivePowerLog_contDiffAt 3 0
    (x := (t,p)) (by simpa using hp)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)
  convert! h using 1
  funext y
  simp only [Function.comp_apply,id_eq,
    positivePowerLog_zero_eq_max_rpow (by linarith : 0<p)]

/-- The actual third derivative, also at the threshold. -/
theorem third_deriv_positive_part_power {p : ℝ} (hp : 3<p) (x : ℝ) :
    deriv (deriv (deriv (fun t : ℝ => (max t 0)^p))) x =
      p*(p-1)*(p-2)*(max x 0)^(p-3) := by
  have he : deriv (deriv (fun t : ℝ => (max t 0)^p)) =
      fun t => p*(p-1)*(max t 0)^(p-2) := by
    funext t
    exact second_deriv_positive_part_power (by linarith) t
  rw [he]
  have hd := (positive_part_power_hasDerivAt (show 1<p-2 by linarith) x).const_mul (p*(p-1))
  convert! hd.deriv using 1
  rw [show p-2-1=p-3 by ring]
  ring

theorem third_deriv_powerSource {p : ℝ} (hp : 3<p) (z : ℝ) :
    deriv (deriv (deriv (powerSource p))) z =
      ((p-1)*(p-2)/p^2)*(max (1+z/p) 0)^(p-3) := by
  have he : deriv (deriv (powerSource p)) =
      fun t => ((p-1)/p)*(max (1+t/p) 0)^(p-2) := by
    funext t
    exact second_deriv_powerSource (by linarith) t
  rw [he]
  have hd := ((positive_part_power_hasDerivAt (show 1<p-2 by linarith)
      (1+z/p)).comp z (((hasDerivAt_id z).div_const p).const_add 1)).const_mul ((p-1)/p)
  convert! hd.deriv using 1
  rw [show p-2-1=p-3 by ring]
  ring

/-- Exact third-derivative scaling retains all powers of p and B; these
factors must be cancelled against the actual physical prefactors. -/
theorem scaled_cell_third_derivative {p B : ℝ} (hp : 3<p) (hB : 0<B) (z : ℝ) :
    deriv (deriv (deriv (fun t : ℝ => (max t 0)^p))) ((B/p)*(p+z)) =
      (p/B)^3*B^p*deriv (deriv (deriv (powerSource p))) z := by
  have hp0 : p≠0 := ne_of_gt (by linarith)
  have he : (B/p)*(p+z)=B*(1+z/p) := by field_simp
  rw [third_deriv_positive_part_power hp,he,←mul_zero B,
    ←mul_max_of_nonneg _ _ hB.le,Real.mul_rpow hB.le (le_max_right _ _),
    Real.rpow_sub hB p 3,third_deriv_powerSource hp]
  rw [show B^(3:ℝ)=B^3 from Real.rpow_natCast B 3]
  field_simp

end RadialPower.Residual
