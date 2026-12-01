import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Metric MeasureTheory

namespace RadialPower.ProjectedLinear

private theorem quartic_real_part (w : ℂ) :
    (w ^ 4).re = w.re ^ 4 - 6 * (w.re ^ 2 * w.im ^ 2) + w.im ^ 4 := by
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

private theorem circleAverage_mul_const (k : ℝ) (g : ℂ → ℝ)
    (R : ℝ) :
    Real.circleAverage (fun z => k * g z) 0 R =
      k * Real.circleAverage g 0 R := by
  simpa only [smul_eq_mul] using
    (Real.circleAverage_fun_smul
      (a := k) (f := g) (c := (0 : ℂ)) (R := R))

private theorem continuousOn_circle
    {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 R)) :
    ContinuousOn F (sphere 0 |R|) := by
  apply hF.continuousOn.mono
  intro z hz
  rw [mem_sphere, abs_of_pos hR] at hz
  exact mem_closedBall.mpr hz.le

/-- The exact quartic identity supplied by the analytic mean value property. -/
theorem circleAverage_quartic_identity
    {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 R))
    (h0 : F 0 = 0) :
    Real.circleAverage (fun z => (F z).re ^ 4) 0 R +
        Real.circleAverage (fun z => (F z).im ^ 4) 0 R =
      6 * Real.circleAverage
        (fun z => (F z).re ^ 2 * (F z).im ^ 2) 0 R := by
  have hF4 : AnalyticOnNhd ℂ (fun z => F z ^ 4) (closedBall 0 R) :=
    hF.pow 4
  have hd : DiffContOnCl ℂ (fun z => F z ^ 4) (ball 0 |R|) := by
    constructor
    · apply hF4.differentiableOn.mono
      intro z hz
      rw [mem_ball, abs_of_pos hR] at hz
      exact mem_closedBall.mpr hz.le
    · apply hF4.continuousOn.mono
      intro z hz
      have hz' : z ∈ closedBall (0 : ℂ) |R| :=
        closure_ball_subset_closedBall hz
      simpa only [abs_of_pos hR] using hz'
  have hmean : Real.circleAverage (fun z => F z ^ 4) 0 R = 0 := by
    simpa only [h0, zero_pow (by norm_num : 4 ≠ 0)] using
      hd.circleAverage

  have hc := continuousOn_circle hR hF
  have hr : ContinuousOn (fun z => (F z).re) (sphere 0 |R|) :=
    Complex.continuous_re.comp_continuousOn hc
  have hi : ContinuousOn (fun z => (F z).im) (sphere 0 |R|) :=
    Complex.continuous_im.comp_continuousOn hc
  have hA : CircleIntegrable (fun z => (F z).re ^ 4) 0 R :=
    (hr.pow 4).circleIntegrable'
  have hB : CircleIntegrable (fun z => (F z).im ^ 4) 0 R :=
    (hi.pow 4).circleIntegrable'
  have hC : CircleIntegrable
      (fun z => 6 * ((F z).re ^ 2 * (F z).im ^ 2)) 0 R :=
    (continuousOn_const.mul ((hr.pow 2).mul (hi.pow 2))).circleIntegrable'
  have hAC : CircleIntegrable
      (fun z => (F z).re ^ 4 - 6 * ((F z).re ^ 2 * (F z).im ^ 2))
      0 R := by
    simpa only [Pi.sub_def] using hA.sub hC
  have hP : CircleIntegrable (fun z => F z ^ 4) 0 R :=
    (hc.pow 4).circleIntegrable'

  have hremean :
      Real.circleAverage (fun z => (F z ^ 4).re) 0 R = 0 := by
    have hcomm := Complex.reCLM.circleAverage_comp_comm hP
    change Real.circleAverage (fun z => (F z ^ 4).re) 0 R =
      (Real.circleAverage (fun z => F z ^ 4) 0 R).re at hcomm
    simpa only [hmean, Complex.zero_re] using hcomm

  have hexpand :
      Real.circleAverage (fun z => (F z ^ 4).re) 0 R =
        Real.circleAverage
          (fun z =>
            ((F z).re ^ 4 - 6 * ((F z).re ^ 2 * (F z).im ^ 2)) +
              (F z).im ^ 4) 0 R := by
    apply Real.circleAverage_congr_sphere
    intro z _
    exact quartic_real_part (F z)

  rw [hexpand,
    Real.circleAverage_fun_add hAC hB,
    Real.circleAverage_fun_sub hA hC,
    circleAverage_mul_const] at hremean
  linarith

/-- A uniform quartic bound for the harmonic conjugate on the circle. -/
theorem circleAverage_im_pow_four_le
    {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 R))
    (h0 : F 0 = 0) :
    Real.circleAverage (fun z => (F z).im ^ 4) 0 R ≤
      34 * Real.circleAverage (fun z => (F z).re ^ 4) 0 R := by
  have hid := circleAverage_quartic_identity hR hF h0
  have hc := continuousOn_circle hR hF
  have hr : ContinuousOn (fun z => (F z).re) (sphere 0 |R|) :=
    Complex.continuous_re.comp_continuousOn hc
  have hi : ContinuousOn (fun z => (F z).im) (sphere 0 |R|) :=
    Complex.continuous_im.comp_continuousOn hc
  have hA : CircleIntegrable
      (fun z => 36 * (F z).re ^ 4) 0 R :=
    (continuousOn_const.mul (hr.pow 4)).circleIntegrable'
  have hB : CircleIntegrable (fun z => (F z).im ^ 4) 0 R :=
    (hi.pow 4).circleIntegrable'
  have hC : CircleIntegrable
      (fun z => 12 * ((F z).re ^ 2 * (F z).im ^ 2)) 0 R :=
    (continuousOn_const.mul ((hr.pow 2).mul (hi.pow 2))).circleIntegrable'
  have hAB : CircleIntegrable
      (fun z => 36 * (F z).re ^ 4 + (F z).im ^ 4) 0 R := by
    simpa only [Pi.add_def] using hA.add hB

  have hnonneg :
      0 ≤ Real.circleAverage
        (fun z =>
          (36 * (F z).re ^ 4 + (F z).im ^ 4) -
            12 * ((F z).re ^ 2 * (F z).im ^ 2)) 0 R := by
    apply Real.circleAverage_nonneg_of_nonneg
    intro z _
    have hs := sq_nonneg (6 * (F z).re ^ 2 - (F z).im ^ 2)
    nlinarith [hs]

  rw [Real.circleAverage_fun_sub hAB hC,
    Real.circleAverage_fun_add hA hB,
    circleAverage_mul_const,
    circleAverage_mul_const] at hnonneg
  linarith

end RadialPower.ProjectedLinear
