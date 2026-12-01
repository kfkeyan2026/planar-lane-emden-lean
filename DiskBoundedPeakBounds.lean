import DiskAllPathEnergyBridge
import LeastEnergyMaximumOriginalStatement
import DiskLogPeakBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE.DiskAllPath
open LeastEnergy

/-- The true disk logarithmic moment and the finite-exponent Laplace flux
lower bound give one coefficient for every p,q at least two. -/
theorem actual_disk_log_peak_lower :
    ∃ K : ℝ, 0 < K ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q →
      ∀ S : Solution unitDisk p q, Real.log q/p ≤ K*S.v 0 := by
  have hev : ∀ᶠ q : ℝ in atTop,
      (1/4:ℝ) ≤ diskMomentCoefficient q ∧ diskShrinkingRadius q < 1 :=
    (diskMomentCoefficient_tendsto.eventually_const_le (by norm_num : (1/4:ℝ)<1/2)).and
      diskShrinkingRadius_eventually_lt_one
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp hev
  let Q0 := max Q 2
  let K := max (4/Real.exp 1) (max (Real.log Q0) 1)
  have hK : 0 < K := (by positivity : 0 < 4/Real.exp 1).trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro p q hp hq S
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq1
  obtain ⟨hru,hrv⟩ := DiskAllPositive.actual_disk_radial S hp1 hq1
  have hN : 1 < S.v 0 := (S.disk_center_gt_one hp1 hq1 hru hrv).2
  by_cases hlarge : Q0 ≤ q
  · have hh := hQ q ((le_max_left Q 2).trans hlarge)
    let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have he : ‖e‖ = 1 := by simp [e]
    let B := radialMass (fun r => (rayProfile S.u e r)^q) 1
    have hB : 0 < B := S.disk_radial_power_mass_positive_u hq0 he
    have hm := S.exchange.disk_shrinking_log_moment_lower_u hq1 hp0.le hrv hru he hh.2
    have hmc : diskMomentCoefficient q*Real.log q ≤ S.v 0/B := by
      simpa only [diskMomentCoefficient,mul_assoc,div_mul_cancel₀ _ hlog.ne',
        Solution.exchange,B] using hm
    have hquarter : Real.log q/4 ≤ S.v 0/B := by
      have hz := mul_le_mul_of_nonneg_right hh.1 hlog.le
      linarith
    have hNB : Real.log q/4*B ≤ S.v 0 := (le_div_iff₀ hB).mp hquarter
    have hflux : Real.exp 1 ≤ p*B := S.disk_flux_lower_e hp1 hq1 hru hrv he
    have hcross : Real.exp 1*Real.log q ≤ 4*p*S.v 0 := by
      have h1 := mul_le_mul_of_nonneg_right hflux hlog.le
      have h2 := mul_le_mul_of_nonneg_left hNB hp0.le
      nlinarith
    have hbound : Real.log q/p ≤ (4/Real.exp 1)*S.v 0 := by
      apply (div_le_iff₀ hp0).mpr
      apply (mul_le_mul_iff_right₀ (Real.exp_pos 1)).mp
      field_simp
      nlinarith [hcross]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hqQ : q ≤ Q0 := (lt_of_not_ge hlarge).le
    have hlogQ : Real.log q ≤ Real.log Q0 := Real.log_le_log hq0 hqQ
    have hdiv : Real.log q/p ≤ Real.log q :=
      div_le_self hlog.le (by linarith)
    have hlogK : Real.log Q0 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    exact (hdiv.trans hlogQ).trans (hlogK.trans (by nlinarith [hK]))

/-- The full two-sided peak bounds, with absolute constants preceding both
exponents and the original positive disk solution. -/
theorem actual_disk_uniform_peak_bounds :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ p q : ℝ, 2 ≤ p → p ≤ q →
      ∀ S : Solution unitDisk p q,
      (1 < S.u 0 ∧ S.u 0 ≤ C) ∧
        c*(1+Real.log q/p) ≤ S.v 0 ∧ S.v 0 ≤ C*(1+Real.log q/p) := by
  obtain ⟨K,hK,hLower⟩ := actual_disk_log_peak_lower
  obtain ⟨C0,hC0,hUpper,_⟩ := original_least_energy_maximum_bounds
    unitDisk disk_C4_graph disk_preconnected
  let c := 1/(K+1)
  let C := max C0 (c+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcC : c < C := (lt_add_one c).trans_le (le_max_right _ _)
  refine ⟨c,C,hc,hcC,?_⟩
  intro p q hp hpq S
  have hq : 2 ≤ q := hp.trans hpq
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨hru,hrv⟩ := DiskAllPositive.actual_disk_radial S hp1 hq1
  have hpeak := S.disk_center_gt_one hp1 hq1 hru hrv
  have hu := (hUpper S hp hq (actual_disk_isLeastEnergy hp1 hq1 S)).1 hpq
  rw [S.disk_peak_at_center_u hru hrv,S.disk_peak_at_center_v hru hrv] at hu
  have hlog : Real.log ((q+1)/(p+1)) ≤ Real.log q := by
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ (by linarith : 0 < p+1)).mpr
    nlinarith
  have hfac : 0 ≤ 1+Real.log q/p := by
    have := (Real.log_pos hq1).le
    positivity
  refine ⟨⟨hpeak.1,hu.1.trans (le_max_left _ _)⟩,?_,?_⟩
  · have hl := hLower p q hp hq S
    dsimp [c]
    rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ (by linarith : 0 < K+1)).mpr
    nlinarith
  · calc
      S.v 0 ≤ C0*(1+Real.log ((q+1)/(p+1))/p) := hu.2
      _ ≤ C0*(1+Real.log q/p) := mul_le_mul_of_nonneg_left
        (by linarith [div_le_div_of_nonneg_right hlog hp0.le]) (by linarith)
      _ ≤ C*(1+Real.log q/p) := mul_le_mul_of_nonneg_right (le_max_left _ _) hfac

end PlanarPDE.DiskAllPath
