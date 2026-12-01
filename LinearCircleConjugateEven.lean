import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Metric MeasureTheory

namespace RadialPower.ProjectedLinear

private theorem evenPower_abs (a : ℝ) (n : ℕ) :
    |a| ^ (2 * n) = a ^ (2 * n) := by
  rw [pow_mul, pow_mul, sq_abs]

private theorem signedPower_at_zero (n : ℕ) :
    (-1 : ℝ) ^ n * (((0 : ℂ) + Complex.I) ^ (2 * n)).re = 1 := by
  rw [zero_add, pow_mul, Complex.I_sq]
  have hcast :
      (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      (Complex.ofReal_pow (-1 : ℝ) n).symm
  rw [hcast, Complex.ofReal_re, ← mul_pow]
  norm_num

private theorem scaledPower_re (a : ℝ) (w : ℂ) (m : ℕ) :
    (((a : ℂ) * w) ^ m).re = a ^ m * (w ^ m).re := by
  rw [mul_pow]
  simp [← Complex.ofReal_pow, Complex.mul_re]

theorem complex_even_power_coercivity (n : ℕ) (_hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      z.im ^ (2 * n) ≤
        C * z.re ^ (2 * n) +
          2 * (-1 : ℝ) ^ n * (z ^ (2 * n)).re := by
  let m := 2 * n
  let s : ℝ := (-1) ^ n
  let p : ℝ → ℝ := fun t =>
    s * (((t : ℂ) + Complex.I) ^ m).re
  have hp : Continuous p := by
    dsimp [p]
    fun_prop
  have hp0 : p 0 = 1 := by
    exact signedPower_at_zero n
  have hneigh : ∀ᶠ t in nhds (0 : ℝ), 1 / 2 < p t :=
    hp.continuousAt.eventually_const_lt
      (show (1 / 2 : ℝ) < p 0 by
        rw [hp0]
        norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hneigh
  let K : ℝ := δ⁻¹
  let B : ℝ := (1 + K) ^ m
  let C : ℝ := K ^ m + 2 * B + 1
  have hK : 0 < K := inv_pos.mpr hδ
  have hB : 0 ≤ B := pow_nonneg (by positivity) _
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro z
  have hx : 0 ≤ z.re ^ m := by
    dsimp [m]
    exact pow_nonneg (sq_nonneg z.re) n |>.trans_eq (pow_mul z.re 2 n).symm
  have hy : 0 ≤ z.im ^ m := by
    dsimp [m]
    exact pow_nonneg (sq_nonneg z.im) n |>.trans_eq (pow_mul z.im 2 n).symm
  have hsabs : |s| = 1 := by
    simp [s, abs_pow]
  by_cases hcone : |z.re| < δ * |z.im|
  · have him : z.im ≠ 0 := by
      intro hz
      simp only [hz, abs_zero, mul_zero] at hcone
      exact (not_lt_of_ge (abs_nonneg z.re)) hcone
    have ht : |z.re / z.im| < δ := by
      rw [abs_div]
      exact (div_lt_iff₀ (abs_pos.mpr him)).mpr hcone
    have hpt : 1 / 2 < p (z.re / z.im) := by
      apply hball
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    have hz :
        z = (z.im : ℂ) * (((z.re / z.im : ℝ) : ℂ) + Complex.I) := by
      apply Complex.ext
      · simp [Complex.mul_re]
        field_simp [him]
      · simp [Complex.mul_im]
    have hscale :
        s * (z ^ m).re = z.im ^ m * p (z.re / z.im) := by
      have hh := congrArg (fun q : ℂ => (q ^ m).re) hz
      rw [hh, scaledPower_re]
      dsimp [p]
      ring
    have hmargin : z.im ^ m ≤ 2 * (s * (z ^ m).re) := by
      rw [hscale]
      nlinarith [mul_nonneg hy (le_of_lt (sub_pos.mpr hpt))]
    change z.im ^ m ≤ C * z.re ^ m + 2 * s * (z ^ m).re
    nlinarith [mul_nonneg (le_of_lt hC) hx]
  · have hcone' : δ * |z.im| ≤ |z.re| := le_of_not_gt hcone
    have himle : |z.im| ≤ K * |z.re| := by
      dsimp [K]
      apply (mul_le_mul_iff_right₀ hδ).mp
      calc
        δ * |z.im| ≤ |z.re| := hcone'
        _ = δ * (δ⁻¹ * |z.re|) := by field_simp
    have hnorm : ‖z‖ ≤ (1 + K) * |z.re| := by
      have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      calc
        ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := congrArg norm hz
        _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by simp
        _ ≤ (1 + K) * |z.re| := by nlinarith
    have hybound : z.im ^ m ≤ K ^ m * z.re ^ m := by
      have hh := pow_le_pow_left₀ (abs_nonneg z.im) himle m
      simpa [mul_pow, m, evenPower_abs] using hh
    have hpbound : |s * (z ^ m).re| ≤ B * z.re ^ m := by
      calc
        |s * (z ^ m).re| = |(z ^ m).re| := by rw [abs_mul, hsabs, one_mul]
        _ ≤ ‖z ^ m‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ ^ m := norm_pow _ _
        _ ≤ ((1 + K) * |z.re|) ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm m
        _ = B * z.re ^ m := by
          simp [B, mul_pow, m, evenPower_abs]
    have hlower : -(B * z.re ^ m) ≤ s * (z ^ m).re :=
      (abs_le.mp hpbound).1
    change z.im ^ m ≤ C * z.re ^ m + 2 * s * (z ^ m).re
    dsimp [C]
    nlinarith

private theorem evenCircle_continuousOn
    {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 R)) :
    ContinuousOn F (sphere 0 |R|) := by
  apply hF.continuousOn.mono
  intro z hz
  rw [mem_sphere, abs_of_pos hR] at hz
  exact mem_closedBall.mpr hz.le

private theorem evenCircle_mul_const (k : ℝ) (g : ℂ → ℝ) (R : ℝ) :
    Real.circleAverage (fun z => k * g z) 0 R =
      k * Real.circleAverage g 0 R := by
  simpa only [smul_eq_mul] using
    (Real.circleAverage_fun_smul
      (a := k) (f := g) (c := (0 : ℂ)) (R := R))

theorem circleAverage_im_even_pow_uniform (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : ℂ → ℂ} {R : ℝ}, 0 < R →
      AnalyticOnNhd ℂ F (closedBall 0 R) → F 0 = 0 →
      Real.circleAverage (fun z => (F z).im ^ (2 * n)) 0 R ≤
        C * Real.circleAverage (fun z => (F z).re ^ (2 * n)) 0 R := by
  obtain ⟨C, hC, hpoint⟩ := complex_even_power_coercivity n hn
  refine ⟨C, hC, ?_⟩
  intro F R hR hF h0
  have hm : 2 * n ≠ 0 := by omega
  have hFp :
      AnalyticOnNhd ℂ (fun z => F z ^ (2 * n)) (closedBall 0 R) :=
    hF.pow _
  have hd :
      DiffContOnCl ℂ (fun z => F z ^ (2 * n)) (ball 0 |R|) := by
    constructor
    · apply hFp.differentiableOn.mono
      intro z hz
      rw [mem_ball, abs_of_pos hR] at hz
      exact mem_closedBall.mpr hz.le
    · apply hFp.continuousOn.mono
      intro z hz
      have hz' : z ∈ closedBall (0 : ℂ) |R| :=
        closure_ball_subset_closedBall hz
      simpa only [abs_of_pos hR] using hz'
  have hmean :
      Real.circleAverage (fun z => F z ^ (2 * n)) 0 R = 0 := by
    simpa only [h0, zero_pow hm] using hd.circleAverage
  have hc := evenCircle_continuousOn hR hF
  have hr : ContinuousOn (fun z => (F z).re) (sphere 0 |R|) :=
    Complex.continuous_re.comp_continuousOn hc
  have hi : ContinuousOn (fun z => (F z).im) (sphere 0 |R|) :=
    Complex.continuous_im.comp_continuousOn hc
  have hp : CircleIntegrable (fun z => F z ^ (2 * n)) 0 R :=
    (hc.pow _).circleIntegrable'
  have hremean :
      Real.circleAverage (fun z => (F z ^ (2 * n)).re) 0 R = 0 := by
    have hcomm := Complex.reCLM.circleAverage_comp_comm hp
    change Real.circleAverage (fun z => (F z ^ (2 * n)).re) 0 R =
      (Real.circleAverage (fun z => F z ^ (2 * n)) 0 R).re at hcomm
    simpa only [hmean, Complex.zero_re] using hcomm
  have hA : CircleIntegrable
      (fun z => C * (F z).re ^ (2 * n)) 0 R :=
    (continuousOn_const.mul (hr.pow _)).circleIntegrable'
  have hB : CircleIntegrable
      (fun z => (F z).im ^ (2 * n)) 0 R :=
    (hi.pow _).circleIntegrable'
  have hP : ContinuousOn
      (fun z => (F z ^ (2 * n)).re) (sphere 0 |R|) :=
    Complex.continuous_re.comp_continuousOn (hc.pow _)
  have hD : CircleIntegrable
      (fun z => (2 * (-1 : ℝ) ^ n) * (F z ^ (2 * n)).re) 0 R :=
    (continuousOn_const.mul hP).circleIntegrable'
  have hAD : CircleIntegrable
      (fun z => C * (F z).re ^ (2 * n) +
        (2 * (-1 : ℝ) ^ n) * (F z ^ (2 * n)).re) 0 R := by
    simpa only [Pi.add_def] using hA.add hD
  have hnonneg :
      0 ≤ Real.circleAverage
        (fun z =>
          (C * (F z).re ^ (2 * n) +
            (2 * (-1 : ℝ) ^ n) * (F z ^ (2 * n)).re) -
              (F z).im ^ (2 * n)) 0 R := by
    apply Real.circleAverage_nonneg_of_nonneg
    intro z _
    have hh := hpoint (F z)
    nlinarith
  rw [Real.circleAverage_fun_sub hAD hB,
    Real.circleAverage_fun_add hA hD,
    evenCircle_mul_const, evenCircle_mul_const, hremean] at hnonneg
  linarith

end RadialPower.ProjectedLinear
