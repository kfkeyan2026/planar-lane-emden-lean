import Mathlib
import GreenQuotientKernelNorm
import LinearCoreRadialRestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open MeasureTheory
open PlanarPDE.GreenQuotient

namespace PlanarArxiv.LogInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

def ell (y : E) : ℝ :=
  1 + Real.log (1 + ‖y‖)

def bridgePotential (g : E → ℝ) (y : E) : ℝ :=
  -(1 / (2 * Real.pi)) *
    ∫ z : E, Real.log (‖y - z‖ / ‖z‖) * g z

theorem continuous_ell : Continuous ell := by
  unfold ell
  have h : Continuous (fun y : E => (1 : ℝ) + ‖y‖) :=
    continuous_const.add continuous_norm
  exact continuous_const.add (h.log (fun y => by positivity))

theorem one_le_ell (y : E) : 1 ≤ ell y := by
  unfold ell
  have h : 0 ≤ Real.log (1 + ‖y‖) :=
    Real.log_nonneg (by linarith [norm_nonneg y])
  linarith

private def weight (g : E → ℝ) (z : E) : ℝ :=
  (1 + |Real.log ‖z‖|) * |g z|

private theorem integrable_weight {g : E → ℝ}
    (h : Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|)) :
    Integrable (weight g) := h

private def radialKernel (r : ℝ) : ℝ :=
  max (Real.log (1 / r)) 0 / (2 * Real.pi)

private theorem kernel_radial (x : E) :
    logKernel 1 x = radialKernel ‖x‖ := by
  exact logKernel_eq_positive_part (by norm_num : (0 : ℝ) < 1) x

private theorem kernel_integrable : Integrable (logKernel 1 : E → ℝ) := by
  have h := (logKernel_power_integral
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)).1
  simpa only [Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (logKernel_nonneg (by norm_num : (0 : ℝ) < 1) _)] using h

private theorem kernel_translate (y : E) :
    Integrable (fun z : E => logKernel 1 (y - z)) ∧
      (∫ z : E, logKernel 1 (y - z)) = ∫ z : E, logKernel 1 z := by
  have hr : Integrable (fun z : E => radialKernel ‖z‖) := by
    simpa only [← kernel_radial] using kernel_integrable
  have hi := RadialPower.ProjectedLinear.scaled_radial_integrable
    hr (by norm_num : (0 : ℝ) < 1) y
  have hv := RadialPower.ProjectedLinear.scaled_radial_integral
    radialKernel (by norm_num : (0 : ℝ) < 1) y
  have hs (z : E) : ‖z - y‖ = ‖y - z‖ := norm_sub_rev z y
  constructor
  · simpa only [one_pow, div_one, one_mul, hs, ← kernel_radial] using hi
  · simpa only [one_pow, div_one, one_mul, hs, ← kernel_radial] using hv

private theorem log_one_add_le (r : ℝ) (hr : 0 < r) :
    Real.log (1 + r) ≤ 1 + |Real.log r| := by
  have hlogTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  by_cases h : r ≤ 1
  · have hmono : Real.log (1 + r) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [abs_nonneg (Real.log r)]
  · have hmono : Real.log (1 + r) ≤ Real.log (2 * r) :=
      Real.log_le_log (by positivity) (by linarith [lt_of_not_ge h])
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr.ne'] at hmono
    linarith [le_abs_self (Real.log r)]

private theorem kernel_bound (y z : E) (hz : z ≠ 0) (hzy : z ≠ y) :
    |Real.log (‖y - z‖ / ‖z‖)| ≤
      2 * ell y * (1 + |Real.log ‖z‖|) +
        (2 * Real.pi) * logKernel 1 (y - z) := by
  have hb : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ha : 0 < ‖y - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzy))
  have hp : 0 < 2 * Real.pi := by positivity
  have hk : 0 ≤ logKernel 1 (y - z) := logKernel_nonneg (by norm_num) _
  have hupper : Real.log ‖y - z‖ ≤ ell y + |Real.log ‖z‖| := by
    have hn : ‖y - z‖ ≤ (1 + ‖y‖) * (1 + ‖z‖) := by
      calc
        ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ (1 + ‖y‖) * (1 + ‖z‖) := by
          nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg z)]
    have h := Real.log_le_log ha hn
    rw [Real.log_mul (by positivity : (1 + ‖y‖ : ℝ) ≠ 0)
      (by positivity : (1 + ‖z‖ : ℝ) ≠ 0)] at h
    unfold ell
    linarith [log_one_add_le ‖z‖ hb]
  have hlower : -Real.log ‖y - z‖ ≤ (2 * Real.pi) * logKernel 1 (y - z) := by
    rw [kernel_radial, radialKernel, mul_div_cancel₀ _ hp.ne']
    rw [← Real.log_inv, ← one_div]
    exact le_max_left _ _
  have hEll := one_le_ell y
  have hAbs := abs_nonneg (Real.log ‖z‖)
  have hfactor : 0 ≤ (ell y - 1) * |Real.log ‖z‖| :=
    mul_nonneg (sub_nonneg.mpr hEll) hAbs
  rw [Real.log_div ha.ne' hb.ne', abs_le]
  constructor
  · linarith [le_abs_self (Real.log ‖z‖)]
  · have hnear := mul_nonneg hp.le hk
    linarith [neg_abs_le (Real.log ‖z‖), one_le_ell y]

private theorem source_majorized (g : E → ℝ) (M : ℝ)
    (hb : ∀ᵐ z : E ∂volume, |g z| ≤ M) (y : E) :
    ∀ᵐ z : E ∂volume,
      |Real.log (‖y - z‖ / ‖z‖) * g z| ≤
        (2 * ell y) * weight g z +
          ((2 * Real.pi) * M) * logKernel 1 (y - z) := by
  have hzero : ∀ᵐ z : E ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  have hy : ∀ᵐ z : E ∂volume, z ≠ y := by
    rw [ae_iff]
    simp
  filter_upwards [hb, hzero, hy] with z hgz hz hzy
  have hk : 0 ≤ (2 * Real.pi) * logKernel 1 (y - z) :=
    mul_nonneg (by positivity) (logKernel_nonneg (by norm_num) _)
  rw [abs_mul]
  calc
    _ ≤ (2 * ell y * (1 + |Real.log ‖z‖|) +
          (2 * Real.pi) * logKernel 1 (y - z)) * |g z| :=
      mul_le_mul_of_nonneg_right (kernel_bound y z hz hzy) (abs_nonneg _)
    _ ≤ (2 * ell y) * weight g z +
          ((2 * Real.pi) * M) * logKernel 1 (y - z) := by
      have h := mul_le_mul_of_nonneg_left hgz hk
      unfold weight
      linarith only [h]

private theorem majorant_integrable (g : E → ℝ) (M : ℝ) (y : E)
    (hw : Integrable (weight g)) :
    Integrable (fun z : E =>
      (2 * ell y) * weight g z +
        ((2 * Real.pi) * M) * logKernel 1 (y - z)) :=
  (hw.const_mul (2 * ell y)).add
    ((kernel_translate y).1.const_mul ((2 * Real.pi) * M))

theorem bridgePotential_integrable (g : E → ℝ) (M : ℝ)
    (hg : AEStronglyMeasurable g volume)
    (hb : ∀ᵐ z : E ∂volume, |g z| ≤ M)
    (hw : Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|))
    (y : E) :
    Integrable (fun z : E => Real.log (‖y - z‖ / ‖z‖) * g z) := by
  have hn : Measurable (fun z : E => ‖y - z‖) :=
    (continuous_const.sub continuous_id).norm.measurable
  have hk : Measurable (fun z : E => Real.log (‖y - z‖ / ‖z‖)) :=
    (hn.div continuous_norm.measurable).log
  apply (majorant_integrable g M y hw).mono'
    (hk.aestronglyMeasurable.mul hg)
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using source_majorized g M hb y

@[simp] theorem bridgePotential_zero (g : E → ℝ) :
    bridgePotential g 0 = 0 := by
  have h : (fun z : E => Real.log (‖(0 : E) - z‖ / ‖z‖) * g z) =
      fun _ : E => (0 : ℝ) := by
    funext z
    by_cases hz : z = 0
    · simp [hz]
    · simp [norm_ne_zero_iff.mpr hz]
  unfold bridgePotential
  rw [h]
  simp

theorem PaperLogInversePotentialBound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℝ) (g : E → ℝ), 0 ≤ M →
        AEStronglyMeasurable g volume →
        (∀ᵐ z : E ∂volume, |g z| ≤ M) →
        Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g z|) →
        ∀ y : E,
          |bridgePotential g y| ≤
            C * (M + ∫ z : E, (1 + |Real.log ‖z‖|) * |g z|) * ell y := by
  let I : ℝ := ∫ z : E, logKernel 1 z
  have hI : 0 ≤ I :=
    integral_nonneg (fun z => logKernel_nonneg (by norm_num) z)
  have hp : 0 < 2 * Real.pi := by positivity
  let a : ℝ := 1 / (2 * Real.pi)
  have ha : 0 < a := one_div_pos.mpr hp
  refine ⟨a * (2 + (2 * Real.pi) * I), by positivity, ?_⟩
  intro M g hM hg hb hw y
  let W : ℝ := ∫ z : E, weight g z
  have hW : 0 ≤ W := integral_nonneg (fun z => by unfold weight; positivity)
  have he : 0 ≤ ell y := le_trans (by norm_num) (one_le_ell y)
  have hi := bridgePotential_integrable g M hg hb hw y
  have hfirst := (integrable_weight hw).const_mul (2 * ell y)
  have hsecond : Integrable
      (fun z : E => ((2 * Real.pi) * M) * logKernel 1 (y - z)) :=
    (kernel_translate y).1.const_mul _
  have hbound : (fun z : E => ‖Real.log (‖y-z‖/‖z‖)*g z‖) ≤ᵐ[volume]
      (fun z => (2*ell y)*weight g z) + (fun z => ((2*Real.pi)*M)*logKernel 1 (y-z)) := by
    filter_upwards [source_majorized g M hb y] with z hz
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hz
  have hnorm := integral_mono_ae hi.norm (hfirst.add hsecond) hbound
  simp only [Pi.add_apply] at hnorm
  rw [integral_add hfirst hsecond, integral_const_mul, integral_const_mul,
    (kernel_translate y).2] at hnorm
  have hlinear :
      (2 * ell y) * W + ((2 * Real.pi) * M) * I ≤
        (2 + (2 * Real.pi) * I) * (M + W) * ell y := by
    have hWle : W ≤ (M + W) * ell y :=
      calc
        W ≤ M + W := by linarith
        _ = (M + W) * 1 := by ring
        _ ≤ (M + W) * ell y :=
          mul_le_mul_of_nonneg_left (one_le_ell y) (add_nonneg hM hW)
    have hMle : M ≤ (M + W) * ell y :=
      calc
        M ≤ M * ell y := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (one_le_ell y) hM
        _ ≤ (M + W) * ell y :=
          mul_le_mul_of_nonneg_right (by linarith) he
    have h₁ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (show W ≤ M + W by linarith) he)
      (by norm_num : (0 : ℝ) ≤ 2)
    have h₂ := mul_le_mul_of_nonneg_left hMle (mul_nonneg hp.le hI)
    linarith only [h₁, h₂]
  change |bridgePotential g y| ≤ (a * (2 + (2 * Real.pi) * I)) * (M + W) * ell y
  calc
    |bridgePotential g y| =
        a * |∫ z : E, Real.log (‖y - z‖ / ‖z‖) * g z| := by
      change |(-a) * (∫ z : E, Real.log (‖y - z‖ / ‖z‖) * g z)| = _
      rw [abs_mul, abs_neg, abs_of_pos ha]
    _ ≤ a * ((2 * ell y) * W + ((2 * Real.pi) * M) * I) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      have hn : |∫ z : E, Real.log (‖y-z‖/‖z‖)*g z| ≤
          ∫ z : E, ‖Real.log (‖y-z‖/‖z‖)*g z‖ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun z : E => Real.log (‖y-z‖/‖z‖)*g z))
      exact hn.trans hnorm
    _ ≤ a * ((2 + (2 * Real.pi) * I) * (M + W) * ell y) :=
      mul_le_mul_of_nonneg_left hlinear ha.le
    _ = _ := by ring

end PlanarArxiv.LogInverse
