import PaperIdentificationMeanSlope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open RadialPower

/-- The normalized physical energy density at the same exponent. -/
def normalizedEnergySource (p t : ℝ) : ℝ := (max (1+t/p) 0)^(p+1)

theorem normalizedEnergySource_as_source {p : ℝ} (hp : 0 < p) (t : ℝ) :
    normalizedEnergySource p t = powerSource (p+1) (((p+1)/p)*t) := by
  have h : 1+(((p+1)/p)*t)/(p+1)=1+t/p := by
    field_simp [hp.ne', show p+1≠0 by positivity]
  simp only [normalizedEnergySource,powerSource,h]

theorem normalizedEnergySource_factor {p : ℝ} (hp : 0 < p) (t : ℝ) :
    normalizedEnergySource p t = max (1+t/p) 0 * powerSource p t := by
  by_cases hz : max (1+t/p) 0 = 0
  · simp only [normalizedEnergySource,powerSource,hz,
      Real.zero_rpow (show p+1≠0 by positivity),zero_mul]
  · have hpos : 0 < max (1+t/p) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hz)
    rw [normalizedEnergySource,Real.rpow_add hpos,Real.rpow_one,powerSource]
    exact mul_comm _ _

theorem normalizedEnergySource_nonnegative (p t : ℝ) :
    0 ≤ normalizedEnergySource p t := Real.rpow_nonneg (le_max_right _ _) _

theorem normalizedEnergySource_continuous {p : ℝ} (hp : 0 < p) :
    Continuous (normalizedEnergySource p) := by
  exact ((continuous_const.add (continuous_id.div_const p)).max continuous_const).rpow_const
    (fun _=>Or.inr (by linarith : 0 ≤ p+1))

theorem normalizedEnergySource_bound {p B : ℝ} (hp : 0 < p) (t : ℝ)
    (ht : max (1+t/p) 0 ≤ B) :
    |normalizedEnergySource p t| ≤ B * powerSource p t := by
  rw [abs_of_nonneg (normalizedEnergySource_nonnegative _ _),normalizedEnergySource_factor hp]
  exact mul_le_mul_of_nonneg_right ht (powerSource_nonneg _ _)

theorem powerSource_controls_base {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (t : ℝ) (ht : powerSource p t ≤ C) : max (1+t/p) 0 ≤ 1+C := by
  by_cases h : max (1+t/p) 0 ≤ 1
  · linarith
  · have hb : 1 ≤ max (1+t/p) 0 := (le_of_not_ge h)
    have hh := Real.rpow_le_rpow_of_exponent_le hb hp
    rw [Real.rpow_one] at hh
    exact (hh.trans ht).trans (by linarith)

/-- Passing from the ordinary source to the physical energy density
requires the same source values, rather than a stronger tail assumption. -/
theorem energy_rescaled_mean_slope_bound {p C : ℝ} (hp : 1 < p)
    (a b : ℝ) (ha : powerSource p a ≤ C) (hb : powerSource p b ≤ C) :
    |normalizedMeanSlope (p+1) (((p+1)/p)*a) (((p+1)/p)*b)| ≤ C := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p+1 := by linarith
  have hbase (t : ℝ) : 1+(((p+1)/p)*t)/(p+1)=1+t/p := by
    field_simp [hp0.ne',show p+1≠0 by positivity]
  rw [abs_of_nonneg (normalizedMeanSlope_nonnegative hp1 _ _)]
  have hh := (normalizedMeanSlope_sandwich hp1 (((p+1)/p)*a) (((p+1)/p)*b)).2
  simp only [hbase,add_sub_cancel_right] at hh
  exact hh.trans (max_le ha hb)

end PlanarArxiv.Multicore
