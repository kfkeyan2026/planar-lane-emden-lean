import CommonConcentrationActualPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarPDE.CommonConcentration
open GreenQuotient EnergyGrowth LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Energy normalization gives a domain-only L1 budget, with no restriction
on the ratio of the two original exponents. -/
theorem actual_normalized_source_mass (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (S : Solution D p q) :
    let c := (solutionEnergy S)^(p/(p+1))
    let f := D.region.indicator (fun x => (S.v x)^p/c)
    (∫ x in D.region, f x) ≤ max (volume.real D.region) 1 := by
  dsimp only
  let μ := volume.restrict D.region
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hpp : 0 < p+1 := by linarith
  have hvM : AEStronglyMeasurable S.v μ :=
    (S.continuous_v.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hv0 : 0 ≤ᵐ[μ] S.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (S.positive_v x hx).le
  have hvB : ∀ᵐ x ∂μ, S.v x ≤ peak D S.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D S.continuous_v (subset_closure hx)
  have hmass := source_mass_le_energy hp0 hvM hv0 hvB
  obtain ⟨_,_,_,hEeq,_⟩ := classical_solution_energy_identity D hg
    (by linarith : 1 < p) (by linarith : 1 < q) S
  change solutionEnergy S = _ at hEeq
  have hE := (actual_normalized_energy_source D hg hp hq S).1
  have hc : 0 < (solutionEnergy S)^(p/(p+1)) := Real.rpow_pos_of_pos hE _
  have heq : (∫ x in D.region,
      D.region.indicator (fun y => (S.v y)^p/(solutionEnergy S)^(p/(p+1))) x) =
      (∫ x in D.region,(S.v x)^p)/(solutionEnergy S)^(p/(p+1)) := by
    rw [← integral_div]
    apply setIntegral_congr_fun D.isOpen.measurableSet
    intro x hx
    exact indicator_of_mem hx _
  rw [heq]
  have hmass' : (∫ x in D.region,(S.v x)^p) ≤
      (volume.real D.region)^(1/(p+1))*(solutionEnergy S)^(p/(p+1)) := by
    simpa only [μ,Measure.real,Measure.restrict_apply_univ,← hEeq] using hmass
  have hdiv := (div_le_iff₀ hc).mpr hmass'
  exact hdiv.trans (fractional_power_le_max ENNReal.toReal_nonneg
    (by positivity) ((div_le_one hpp).mpr (by linarith)))

/-- The far-source term is bounded uniformly in every output exponent s≥1
and every measurable observation subset of the original domain. -/
theorem localization_far_term_uniform {Ω T : Set Plane} (hΩfin : volume Ω ≠ ∞)
    (hT : T ⊆ Ω) {s b m : ℝ} (hs : 1 ≤ s) (hb : 0 ≤ b)
    (hm : m ≤ max (volume.real Ω) 1) :
    (b*m)*(volume.real T)^(1/s) ≤ b*(max (volume.real Ω) 1)^2 := by
  have hs0 : 0 < s := by linarith
  have hvol : volume.real T ≤ volume.real Ω :=
    ENNReal.toReal_mono hΩfin (measure_mono hT)
  have hpow : (volume.real T)^(1/s) ≤ max (volume.real Ω) 1 :=
    (fractional_power_le_max ENNReal.toReal_nonneg (by positivity)
      ((div_le_one hs0).mpr hs)).trans (max_le_max hvol le_rfl)
  have hM : 0 ≤ max (volume.real Ω) 1 := le_trans zero_le_one (le_max_right _ _)
  calc
    _ ≤ (b*max (volume.real Ω) 1)*max (volume.real Ω) 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm hb) hpow
        (Real.rpow_nonneg ENNReal.toReal_nonneg _) (mul_nonneg hb hM)
    _ = _ := by ring

end PlanarPDE.CommonConcentration
