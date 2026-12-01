import NonlinearPhysicalSecondDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

namespace RadialPower.CoreGlobal

open Set Filter MeasureTheory
open scoped Topology

def meanValuePotential (p b h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, p * (max (b + t * h) 0) ^ (p - 1)

private theorem positivePartSlope_continuous {p : ℝ} (hp : 1 < p) :
    Continuous (fun x : ℝ => p * (max x 0) ^ (p - 1)) := by
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const
      (fun _ => Or.inr (show 0 ≤ p - 1 by linarith)))

theorem meanValuePotential_nonneg {p : ℝ} (hp : 1 < p) (b h : ℝ) :
    0 ≤ meanValuePotential p b h := by
  unfold meanValuePotential
  apply intervalIntegral.integral_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  intro t _
  exact mul_nonneg (show 0 ≤ p by linarith)
    (Real.rpow_nonneg (le_max_right _ _) _)

theorem meanValuePotential_continuous {p : ℝ} (hp : 1 < p) :
    Continuous (fun z : ℝ × ℝ => meanValuePotential p z.1 z.2) := by
  have hjoint : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      p * (max (z.1.1 + z.2 * z.1.2) 0) ^ (p - 1)) :=
    (positivePartSlope_continuous hp).comp
      ((continuous_fst.comp continuous_fst).add
        (continuous_snd.mul (continuous_snd.comp continuous_fst)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hjoint (0 : ℝ) 1

theorem meanValuePotential_mul {p : ℝ} (hp : 1 < p) (b h : ℝ) :
    meanValuePotential p b h * h =
      (max (b + h) 0) ^ p - (max b 0) ^ p := by
  have hc : Continuous (fun t : ℝ =>
      p * (max (b + t * h) 0) ^ (p - 1)) :=
    (positivePartSlope_continuous hp).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have hi : IntervalIntegrable
      (fun t : ℝ => p * (max (b + t * h) 0) ^ (p - 1) * h)
      volume 0 1 :=
    (hc.mul continuous_const).intervalIntegrable (μ := volume) 0 1
  have hd (t : ℝ) :
      HasDerivAt (fun s : ℝ => (max (b + s * h) 0) ^ p)
        (p * (max (b + t * h) 0) ^ (p - 1) * h) t := by
    simpa only [Function.comp_def, id_eq, one_mul] using
      (RadialPower.Residual.positive_part_power_hasDerivAt hp (b + t * h)).comp t
        (((hasDerivAt_id t).mul_const h).const_add b)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) hi
  rw [intervalIntegral.integral_mul_const] at he
  simpa only [meanValuePotential, one_mul, zero_mul, add_zero] using he

theorem meanValuePotential_pair_le {p : ℝ} (hp : 1 < p)
    {q B : ℝ} (hq : 1 < q) (b c h k : ℝ)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      p * (max (b + t * h) 0) ^ (p - 1) +
        q * (max (c + t * k) 0) ^ (q - 1) ≤ B) :
    meanValuePotential p b h + meanValuePotential q c k ≤ B := by
  have hcp : Continuous (fun t : ℝ =>
      p * (max (b + t * h) 0) ^ (p - 1)) :=
    (positivePartSlope_continuous hp).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have hcq : Continuous (fun t : ℝ =>
      q * (max (c + t * k) 0) ^ (q - 1)) :=
    (positivePartSlope_continuous hq).comp
      (continuous_const.add (continuous_id.mul continuous_const))
  have hip := hcp.intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hiq := hcq.intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hle := intervalIntegral.integral_mono_on
    (show (0 : ℝ) ≤ 1 by norm_num)
    (hip.add hiq)
    (show IntervalIntegrable (fun _ : ℝ => B) volume 0 1 from
      intervalIntegrable_const)
    hb
  rw [intervalIntegral.integral_add hip hiq] at hle
  simpa [meanValuePotential, intervalIntegral.integral_const] using hle

end RadialPower.CoreGlobal
