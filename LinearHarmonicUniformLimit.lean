import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.ProjectedLinear

theorem harmonicOnNhd_uniform_limit_disk {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℝ} {F : ℕ → ℂ → ℝ} (hf : Continuous f)
    (hF : ∀ n, HarmonicOnNhd (F n) (closedBall 0 R))
    (hlim : TendstoUniformlyOn F f atTop (closedBall 0 R)) :
    HarmonicOnNhd f (ball 0 R) := by
  have hc (θ : ℝ) : circleMap 0 R θ ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_eq_norm, sub_zero, norm_circleMap_zero, abs_of_pos hR]
  have hs (θ : ℝ) : circleMap 0 R θ ∈ sphere (0 : ℂ) |R| := by
    rw [mem_sphere, dist_eq_norm, sub_zero, norm_circleMap_zero]
  have hFc (n : ℕ) : ContinuousOn (F n) (closedBall (0 : ℂ) R) := by
    intro z hz
    exact (hF n z hz).1.continuousAt.continuousWithinAt
  have hbound :
      ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ‖F n z - f z‖ < 1 := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one] with n hn
    intro z hz
    have ht := hn z hz
    rwa [dist_eq_norm, norm_sub_rev] at ht
  have hpoint (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
      Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) :=
    hlim.tendsto_at hz
  have hrepr (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) :
      Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • f)
        0 R = f w := by
    let k : ℂ → ℝ := Complex.re ∘ herglotzRieszKernel 0 w
    have hk : ContinuousOn k (sphere (0 : ℂ) |R|) :=
      Complex.continuous_re.comp_continuousOn
        (continuousOn_herglotzRieszKernel_sphere hw)
    have hkθ : Continuous (fun θ : ℝ ↦ k (circleMap 0 R θ)) :=
      hk.comp_continuous (by fun_prop) hs
    have hfθ : Continuous (fun θ : ℝ ↦ f (circleMap 0 R θ)) := by
      fun_prop
    have hFθ (n : ℕ) :
        Continuous (fun θ : ℝ ↦ F n (circleMap 0 R θ)) :=
      (hFc n).comp_continuous (by fun_prop) hc
    let b : ℝ → ℝ := fun θ ↦
      ‖k (circleMap 0 R θ)‖ * (‖f (circleMap 0 R θ)‖ + 1)
    have hb : IntervalIntegrable b volume 0 (2 * Real.pi) := by
      apply Continuous.intervalIntegrable
      exact hkθ.norm.mul (hfθ.norm.add continuous_const)
    have hi :
        Tendsto
          (fun n ↦ ∫ θ in 0..2 * Real.pi,
            k (circleMap 0 R θ) * F n (circleMap 0 R θ))
          atTop
          (𝓝 (∫ θ in 0..2 * Real.pi,
            k (circleMap 0 R θ) * f (circleMap 0 R θ))) := by
      have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      simp only [intervalIntegral.integral_of_le hp]
      apply tendsto_integral_filter_of_dominated_convergence b
      · filter_upwards with n
        exact (hkθ.mul (hFθ n)).aestronglyMeasurable
      · filter_upwards [hbound] with n hn
        apply Filter.Eventually.of_forall
        intro θ
        dsimp [b]
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have ht := norm_add_le
          (F n (circleMap 0 R θ) - f (circleMap 0 R θ))
          (f (circleMap 0 R θ))
        have he := hn (circleMap 0 R θ) (hc θ)
        have heq :
            F n (circleMap 0 R θ) - f (circleMap 0 R θ) +
              f (circleMap 0 R θ) =
              F n (circleMap 0 R θ) := by ring
        rw [heq] at ht
        simp only [Real.norm_eq_abs] at ht he
        linarith
      · change IntegrableOn b (Set.Ioc 0 (2 * Real.pi)) volume
        exact hb.1
      · apply Filter.Eventually.of_forall
        intro θ
        exact tendsto_const_nhds.mul (hpoint (circleMap 0 R θ) (hc θ))
    have ha :
        Tendsto
          (fun n ↦ Real.circleAverage (k • F n) 0 R)
          atTop (𝓝 (Real.circleAverage (k • f) 0 R)) := by
      simpa only [Real.circleAverage_def, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
        using hi.const_mul ((2 * Real.pi)⁻¹)
    have he (n : ℕ) :
        Real.circleAverage (k • F n) 0 R = F n w :=
      (hF n).circleAverage_re_herglotzRieszKernel_smul hw
    have haw : Tendsto (fun n ↦ F n w) atTop
        (𝓝 (Real.circleAverage (k • f) 0 R)) := by
      simpa only [he] using ha
    exact tendsto_nhds_unique haw (hpoint w (ball_subset_closedBall hw))
  have hfi : CircleIntegrable f 0 R :=
    hf.continuousOn.circleIntegrable'
  have hci : CircleIntegrable (fun z ↦ (f z : ℂ)) 0 R :=
    (Complex.continuous_ofReal.comp hf).continuousOn.circleIntegrable'
  let G : ℂ → ℂ := fun w ↦
    Real.circleAverage
      (fun ζ ↦ herglotzRieszKernel 0 w ζ • (f ζ : ℂ)) 0 R
  have hG : AnalyticOnNhd ℂ G (ball (0 : ℂ) R) :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hci
  have heq : Set.EqOn (fun w ↦ (G w).re) f (ball (0 : ℂ) R) := by
    intro w hw
    exact (re_circleAverage_herglotzRieszKernel_smul hfi hw).trans (hrepr w hw)
  intro w hw
  have hevent : f =ᶠ[𝓝 w] (fun z ↦ (G z).re) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact (heq hz).symm
  rw [harmonicAt_congr_nhds hevent]
  exact (hG w hw).harmonicAt_re

end RadialPower.ProjectedLinear
