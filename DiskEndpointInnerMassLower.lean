import DiskEndpointInnerExactTail
import RadialKernelBounded
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

/-- A fixed-radius Bernoulli lower bound remains uniform in every real
exponent q>=1; no asymptotic approximation is used here. -/
theorem powerSource_quarter_lower {q : ℝ} (hq : 1 ≤ q) :
    (3/4:ℝ) ≤ powerSource q (-1/4) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hs : -1 ≤ (-1/4:ℝ)/q := (le_div_iff₀ hq0).mpr (by linarith)
  have hb := one_add_mul_self_le_rpow_one_add hs hq
  have he : q*((-1/4:ℝ)/q) = -1/4 := by field_simp
  rw [he] at hb
  norm_num only at hb
  unfold powerSource
  rw [max_eq_left (show 0 ≤ 1+(-1/4:ℝ)/q by linarith)]
  simpa only [neg_div] using hb

theorem actual_centralJ_lower (z : Exponents) : (3/8:ℝ) ≤ centralJ z := by
  let a := actualNormalizedSolution z
  have hc : ContinuousOn (fun r => powerSource (exponentQ z) (centralZ z r)) (Ici 0) :=
    (powerSource_continuous (zero_lt_one.trans z.2.2)).comp_continuousOn a.equation_z.continuous
  have hp0 : 0 < exponentP z := zero_lt_one.trans z.2.1
  have hq0 : 0 < exponentQ z := zero_lt_one.trans z.2.2
  have hi : IntervalIntegrable (fun r => r*powerSource (exponentQ z) (centralZ z r)) volume 0 1 :=
    (continuousOn_id.mul (hc.mono (fun _ hr => hr.1))).intervalIntegrable_of_Icc (by norm_num)
  have hg : IntervalIntegrable (fun r:ℝ => r*(3/4)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hlo : ∀r∈Icc (0:ℝ) 1,(3/4:ℝ) ≤ powerSource (exponentQ z) (centralZ z r) := by
    intro r hr
    have hquad := a.quadratic_bounds hp0 hq0 (centralTau_pos z).le hr.1
    have harg : (-1/4:ℝ) ≤ centralZ z r := by
      have hz : -r^2/4 ≤ centralZ z r := hquad.1
      nlinarith [hz,hr.1,hr.2]
    exact (powerSource_quarter_lower z.2.2.le).trans (powerSource_mono hq0 harg)
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hg hi
    (fun r hr => mul_le_mul_of_nonneg_left (hlo r hr) hr.1)
  rw [intervalIntegral.integral_mul_const,integral_id] at hm
  norm_num only at hm
  have hupper := (radial_mass_bounded hc (fun r _ => powerSource_nonneg _ _)
    (actual_central_source_integrable z).1 (by norm_num : (0:ℝ)≤1)).2
  change radialMass (fun r => powerSource (exponentQ z) (centralZ z r)) 1 ≤ centralJ z at hupper
  change _ ≤ radialMass (fun r => powerSource (exponentQ z) (centralZ z r)) 1 at hm
  exact hm.trans hupper

theorem actual_central_tau_mass_bound (z : Exponents) :
    centralTau z ≤ (8/3)*(centralTau z*centralJ z) := by
  have hh := mul_le_mul_of_nonneg_left (actual_centralJ_lower z) (centralTau_pos z).le
  nlinarith

end DiskEndpointInner
