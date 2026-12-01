import DiskRadialMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace PlanarRadial

lemma radial_green_log_upper {F w : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 1)) (hm : MonotoneOn F (Icc 0 1))
    {r : ℝ} (hr : r ∈ Ioc 0 1)
    (hgreen : w r = ∫ t in r..1, F t/t) : w r ≤ F 1 * Real.log (1/r) := by
  have hintF : IntervalIntegrable (fun t => F t/t) volume r 1 :=
    ((hc.mono (fun t ht => ⟨hr.1.le.trans ht.1, ht.2⟩)).div continuousOn_id
      (fun t ht => (hr.1.trans_le ht.1).ne')).intervalIntegrable_of_Icc hr.2
  have hintC : IntervalIntegrable (fun t => F 1 * (1/t)) volume r 1 :=
    ((continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun t ht => (hr.1.trans_le ht.1).ne')))).intervalIntegrable_of_Icc hr.2
  calc
    w r = _ := hgreen
    _ ≤ ∫ t in r..1, F 1 * (1/t) := by
      apply intervalIntegral.integral_mono_on hr.2 hintF hintC
      intro t ht
      have hFt : F t ≤ F 1 := hm ⟨hr.1.le.trans ht.1, ht.2⟩ ⟨by norm_num, le_rfl⟩ ht.2
      simpa only [div_eq_mul_inv, one_mul] using
        div_le_div_of_nonneg_right hFt (hr.1.le.trans ht.1)
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hr.1 zero_lt_one]

end PlanarRadial

namespace PlanarPDE

theorem Solution.disk_green_log_upper_u {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖=1) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    rayProfile s.u e r ≤ radialMass (fun t => (rayProfile s.v e t)^p) 1 * Real.log (1/r) := by
  exact radial_green_log_upper
    (radialMass_continuousOn (s.disk_source_profile_continuous_u hp.le he))
    (s.exchange.disk_radial_power_mass_monotone_u hp he) hr
    (s.disk_green_u hp.le hru hrv he hr)

theorem Solution.disk_green_log_upper_v {p q : ℝ} (s : Solution unitDisk p q)
    (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖=1) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    rayProfile s.v e r ≤ radialMass (fun t => (rayProfile s.u e t)^q) 1 * Real.log (1/r) :=
  s.exchange.disk_green_log_upper_u hq hrv hru he hr

end PlanarPDE

#print axioms PlanarRadial.radial_green_log_upper
#print axioms PlanarPDE.Solution.disk_green_log_upper_u
#print axioms PlanarPDE.Solution.disk_green_log_upper_v
