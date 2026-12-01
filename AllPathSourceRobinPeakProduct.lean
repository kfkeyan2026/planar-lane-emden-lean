import AllPathSourceRobinActualMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open EnergyGrowth CommonConcentration LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- An actual power energy is at most the physical maximum times the
corresponding source mass. Integrability and the pointwise comparison are
derived from the same continuous positive function. -/
theorem domain_power_energy_le_peak_mass (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region))
    (hpos : ∀ x ∈ D.region, 0 < w x) {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in D.region,(w x)^(b+1)) ≤
      peak D w*(∫ x in D.region,(w x)^b) := by
  have hi : IntegrableOn (fun x => (w x)^b) D.region :=
    ((hw.rpow_const (fun _ _ => Or.inr hb)).integrableOn_compact D.compact).mono_set subset_closure
  have hi1 : IntegrableOn (fun x => (w x)^(b+1)) D.region :=
    ((hw.rpow_const (fun _ _ => Or.inr (by linarith : 0 ≤ b+1))).integrableOn_compact D.compact).mono_set subset_closure
  rw [← integral_const_mul]
  apply integral_mono_ae hi1 (hi.const_mul (peak D w))
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [Real.rpow_add (hpos x hx),Real.rpow_one]
  have hm := mul_le_mul_of_nonneg_right (le_peak D hw (subset_closure hx))
    (Real.rpow_nonneg (hpos x hx).le b)
  simpa only [mul_comm] using hm

/-- Both source/maximum energy inequalities use the same actual PDE
energy. No peak bounds or boundary-flux assumptions are needed. -/
theorem actual_energy_le_peaks_sources (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (Z : Solution D p q) :
    solutionEnergy Z ≤ peak D Z.u*(∫ x in D.region,(Z.u x)^q) ∧
    solutionEnergy Z ≤ peak D Z.v*(∫ x in D.region,(Z.v x)^p) := by
  obtain ⟨_,_,_,hEV,hVU⟩ := classical_solution_energy_identity D hg
    (by linarith : 1 < p) (by linarith : 1 < q) Z
  have hU := domain_power_energy_le_peak_mass D Z.continuous_u Z.positive_u
    (by linarith : 0 ≤ q)
  have hV := domain_power_energy_le_peak_mass D Z.continuous_v Z.positive_v
    (by linarith : 0 ≤ p)
  rw [← hVU,← hEV] at hU
  rw [← hEV] at hV
  exact ⟨hU,hV⟩

theorem actual_peak_product_lower (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (Z : Solution D p q) :
    (solutionEnergy Z)^2/
      ((∫ x in D.region,(Z.v x)^p)*(∫ x in D.region,(Z.u x)^q)) ≤
        peak D Z.u*peak D Z.v := by
  have ha := positive_domain_power_integral D (by linarith : 0 < p) Z.continuous_v Z.positive_v
  have hb := positive_domain_power_integral D (by linarith : 0 < q) Z.continuous_u Z.positive_u
  have hE := (actual_normalized_energy_source D hg hp hq Z).1
  obtain ⟨hU,hV⟩ := actual_energy_le_peaks_sources D hg hp hq Z
  apply (div_le_iff₀ (mul_pos ha hb)).mpr
  have hm := mul_le_mul hU hV hE.le (hE.le.trans hU)
  nlinarith only [hm]

/-- The final peak-product liminf follows from the separately derived
source-product limit. Extended reals preserve the assertion even for
unbounded maxima along arbitrary exponent ratios. -/
theorem actual_peak_product_liminf_of_source_product_limit (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (Z : ∀ n, Solution D (p n) (q n))
    (hproduct : Tendsto (fun n =>
      ((∫ x in D.region,((Z n).v x)^(p n))*(∫ x in D.region,((Z n).u x)^(q n)))/
        (solutionEnergy (Z n))^2) atTop (𝓝 ((Real.exp 1)⁻¹))) :
    ((Real.exp 1 : ℝ) : EReal) ≤
      liminf (fun n => ((peak D (Z n).u*peak D (Z n).v : ℝ) : EReal)) atTop := by
  have ht : Tendsto (fun n => (solutionEnergy (Z n))^2/
      ((∫ x in D.region,((Z n).v x)^(p n))*(∫ x in D.region,((Z n).u x)^(q n))))
      atTop (𝓝 (Real.exp 1)) := by
    simpa only [inv_div,inv_inv] using hproduct.inv₀ (inv_ne_zero (Real.exp_ne_zero _))
  have hbase := EReal.tendsto_coe.mpr ht
  rw [← hbase.liminf_eq]
  have he : ∀ᶠ n in atTop,
      (((solutionEnergy (Z n))^2/
        ((∫ x in D.region,((Z n).v x)^(p n))*(∫ x in D.region,((Z n).u x)^(q n))) : ℝ) : EReal) ≤
        ((peak D (Z n).u*peak D (Z n).v : ℝ) : EReal) := by
    apply Eventually.of_forall
    intro n
    exact_mod_cast actual_peak_product_lower D hg (hp n) (hq n) (Z n)
  exact liminf_le_liminf he

end PlanarPDE.AllPathSourceRobin
