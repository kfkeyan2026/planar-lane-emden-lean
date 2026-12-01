import PaperSingleAtomConsequences
import AllPathSourceRobinPeakProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual PlanarPDE.EnergyGrowth
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- The peak/source inequalities use the actual interior energy identity;
no extra smoothness of the original boundary is assumed. -/
theorem solution_peak_product_lower (D : Domain) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (Z : Solution D p q) :
    (solutionEnergy Z)^2/
      ((∫ x in D.region, (Z.v x)^p)*(∫ x in D.region, (Z.u x)^q)) ≤
        peak D Z.u*peak D Z.v := by
  obtain ⟨_,hEV,hVU⟩ := LevelTest.solution_energy D hp hq Z
  change solutionEnergy Z=(∫ x in D.region, (Z.v x)^(p+1)) at hEV
  have hU := PlanarPDE.AllPathSourceRobin.domain_power_energy_le_peak_mass D
    Z.continuous_u Z.positive_u (by linarith : 0 ≤ q)
  have hV := PlanarPDE.AllPathSourceRobin.domain_power_energy_le_peak_mass D
    Z.continuous_v Z.positive_v (by linarith : 0 ≤ p)
  rw [←hVU,←hEV] at hU
  rw [←hEV] at hV
  have hE : 0 < solutionEnergy Z := by
    rw [hEV]
    exact domain_positive_power_integral_pos D Z.continuous_v Z.positive_v (by linarith)
  have hsrc := solution_source_integrals_pos D (by linarith : 0 < p) (by linarith : 0 < q) Z
  apply (div_le_iff₀ (mul_pos hsrc.1 hsrc.2)).mpr
  have hh := mul_le_mul hU hV hE.le (hE.le.trans hU)
  nlinarith only [hh]

/-- The liminf statement in the proof of Corollary 2.9 holds on the full
original sequence and remains meaningful for unbounded peaks. -/
theorem actual_peak_product_liminf (D : Domain)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n)) {L : ℝ} (hL : 0 < L)
    (hproduct : Tendsto (fun n =>
      ((∫ x in D.region, ((Z n).v x)^(p n))*(∫ x in D.region, ((Z n).u x)^(q n)))/
        (solutionEnergy (Z n))^2) atTop (𝓝 (8*Real.pi/L))) :
    ((L/(8*Real.pi) : ℝ) : EReal) ≤
      liminf (fun n => ((peak D (Z n).u*peak D (Z n).v : ℝ) : EReal)) atTop := by
  have hc : 8*Real.pi/L ≠ 0 := ne_of_gt (div_pos (by positivity) hL)
  have ht : Tendsto (fun n => (solutionEnergy (Z n))^2/
      ((∫ x in D.region, ((Z n).v x)^(p n))*(∫ x in D.region, ((Z n).u x)^(q n))))
      atTop (𝓝 (L/(8*Real.pi))) := by
    simpa only [inv_div] using hproduct.inv₀ hc
  have hbase := EReal.tendsto_coe.mpr ht
  rw [←hbase.liminf_eq]
  have he : ∀ᶠ n in atTop,
      (((solutionEnergy (Z n))^2/
        ((∫ x in D.region, ((Z n).v x)^(p n))*(∫ x in D.region, ((Z n).u x)^(q n))) : ℝ) : EReal) ≤
        ((peak D (Z n).u*peak D (Z n).v : ℝ) : EReal) := by
    filter_upwards [hpt.eventually_gt_atTop 1,hqt.eventually_gt_atTop 1] with n hn hm
    exact_mod_cast solution_peak_product_lower D hn hm (Z n)
  exact liminf_le_liminf he

end PlanarArxiv.Concentration
