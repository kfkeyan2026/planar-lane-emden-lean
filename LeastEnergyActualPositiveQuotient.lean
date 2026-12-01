import GreenQuotientOriginalStatement
import PDEEnergyActualBounds
import PdeEnergyClassicalEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal InnerProductSpace
namespace PlanarPDE.LeastEnergy.Actual
open GreenQuotient EnergyGrowth
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The original energy of an actual positive classical solution. -/
def solutionEnergy {D : Domain} {p q : ℝ} (u : Solution D p q) : ℝ :=
  ∫ x in D.region, ⟪DeGiorgi.smoothGradField u.u x,DeGiorgi.smoothGradField u.v x⟫_ℝ

theorem positive_power_realLpNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {a r : ℝ} (hr : 0 < r) (hf : AEStronglyMeasurable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) :
    (eLpNorm (fun x => (f x)^a) (ENNReal.ofReal r) μ).toReal =
      (∫ x, (f x)^(a*r) ∂μ)^(1/r) := by
  have hpow := (hf.aemeasurable.pow_const a).aestronglyMeasurable
  rw [toReal_eLpNorm hpow,lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top hpow,
    ENNReal.toReal_ofReal hr.le,one_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf0] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _),← Real.rpow_mul hx]

/-- The same complete-space Green quotient is tested with the genuine
nonlinear source of an arbitrary original positive solution. -/
theorem positive_solution_quotient (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (u : Solution D p q) :
    0 < solutionEnergy u ∧
      domainGreenQuotient D hg p q hp hq ≤
        (solutionEnergy u)^(1-(1/(p+1)+1/(q+1))) := by
  let hb : Bornology.IsBounded D.region := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  have hp0 : 0 < p := by linarith
  have hpp : 0 < p+1 := by linarith
  have hqp : 0 < q+1 := by linarith
  have hvM : AEStronglyMeasurable u.v (volume.restrict D.region) :=
    (u.continuous_v.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have huM : AEStronglyMeasurable u.u (volume.restrict D.region) :=
    (u.continuous_u.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hv0 : 0 ≤ᵐ[volume.restrict D.region] u.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (u.positive_v x hx).le
  have hu0 : 0 ≤ᵐ[volume.restrict D.region] u.u := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (u.positive_u x hx).le
  have hvB : ∀ᵐ x ∂volume.restrict D.region, u.v x ≤ peak D u.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D u.continuous_v (subset_closure hx)
  have hf : MemLp (fun x => (u.v x)^p) ∞ (volume.restrict D.region) :=
    bounded_power_source_memLp hvM hv0 hvB hp0.le ∞
  let f := hf.toLp (fun x => (u.v x)^p)
  obtain ⟨heF,heRep⟩ := bounded_trial_representatives D.isOpen hb hg
    (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1)) hf
  have hP := RadialPower.TubeUniqueness.classical_positive_pair_isH01Poisson
    D.isOpen hb hg (by linarith : 1 < p) (by linarith : 1 < q)
    (fun x hx => (u.smooth_u x hx).contDiffWithinAt)
    (fun x hx => (u.smooth_v x hx).contDiffWithinAt)
    u.continuous_u u.continuous_v u.boundary_u u.boundary_v
    (fun x hx => ⟨u.positive_u x hx,u.positive_v x hx⟩)
    (fun x hx => ⟨u.equation_u x hx,u.equation_v x hx⟩)
  have hrep := boundedDirichletRep_eq_of_poisson D.isOpen hb hg _ hf u.continuous_u hP.1
  have heU : (boundedGreenToLp D.isOpen hb hg (ENNReal.ofReal (q+1)) f : Plane → ℝ)
      =ᵐ[volume.restrict D.region] u.u := by
    filter_upwards [heRep,ae_restrict_mem D.isOpen.measurableSet] with x hx hxΩ
    exact hx.trans (hrep (subset_closure hxΩ))
  obtain ⟨_hV,_hU,_hG,hEV,hVU⟩ := classical_solution_energy_identity D hg
    (by linarith : 1 < p) (by linarith : 1 < q) u
  have hE : 0 < solutionEnergy u := by
    change 0 < ∫ x in D.region, ⟪DeGiorgi.smoothGradField u.u x,DeGiorgi.smoothGradField u.v x⟫_ℝ
    rw [hEV]
    exact positive_domain_power_integral D hpp u.continuous_v u.positive_v
  have hnF : ‖linftyInclusion (volume.restrict D.region) (ENNReal.ofReal ((p+1)/p)) f‖ =
      (solutionEnergy u)^(p/(p+1)) := by
    rw [Lp.norm_def,eLpNorm_congr_ae heF,
      positive_power_realLpNorm (div_pos hpp hp0) hvM hv0]
    have he : p*((p+1)/p) = p+1 := by field_simp
    have hi : 1/((p+1)/p) = p/(p+1) := by field_simp
    rw [he,hi,← hEV]
    rfl
  have hnU : ‖boundedGreenToLp D.isOpen hb hg (ENNReal.ofReal (q+1)) f‖ =
      (solutionEnergy u)^(1/(q+1)) := by
    rw [Lp.norm_def,eLpNorm_congr_ae heU]
    have hh := positive_power_realLpNorm (a := 1) hqp huM hu0
    simp only [Real.rpow_one,one_mul] at hh
    rw [hh,← hVU,← hEV]
    rfl
  have hfne : linftyInclusion (volume.restrict D.region) (ENNReal.ofReal ((p+1)/p)) f ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hnF]
    exact Real.rpow_pos_of_pos hE _
  let L := diam (closure D.region)+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hdiam : ∀x∈closure D.region, ∀y∈D.region, ‖x-y‖ < L := by
    intro x hx y hy
    have hd := dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)
    rw [← dist_eq_norm]
    dsimp [L]
    linarith
  obtain ⟨hr,hs,hh,hrs,hhs,hexp⟩ := original_young_exponents hp hq
  have hbound : ∃C : ℝ, ∀g : Lp ℝ ∞ (volume.restrict D.region),
      ‖boundedGreenToLp D.isOpen hb hg (ENNReal.ofReal (q+1)) g‖ ≤
        C*‖linftyInclusion (volume.restrict D.region) (ENNReal.ofReal ((p+1)/p)) g‖ := by
    refine ⟨_,fun g => boundedGreenToLp_sharp_norm_bound D.isOpen hb hg hL
      (zero_lt_one.trans_le hr) hh hs hrs hhs hexp hdiam g⟩
  have htrial := greenQuotient_le_bounded_trial D.isOpen hb hg
    (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1)) ENNReal.ofReal_ne_top hbound f hfne
  rw [hnF,hnU,← Real.rpow_sub hE] at htrial
  have he : p/(p+1)-1/(q+1) = 1-(1/(p+1)+1/(q+1)) := by field_simp; ring
  rw [he] at htrial
  exact ⟨hE,htrial⟩

/-- Every positive solution lies above the actual variational energy value.
No minimizer or least-energy existence is assumed here. -/
theorem positive_solution_energy_lower (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (u : Solution D p q) :
    (domainGreenQuotient D hg p q hp hq)^(1/(1-(1/(p+1)+1/(q+1)))) ≤
      solutionEnergy u := by
  obtain ⟨hE,he⟩ := positive_solution_quotient D hg hp hq u
  obtain ⟨_hσ,hσu⟩ := exponent_sigma_bounds hp hq
  have hd : 0 < 1-(1/(p+1)+1/(q+1)) := by linarith
  obtain ⟨_C,_hC,hqnt,_⟩ := original_green_quotient_quantitative D hg
  have hS := (hqnt p q hp hq).1
  have hh := Real.rpow_le_rpow hS.le he (by positivity : 0 ≤ 1/(1-(1/(p+1)+1/(q+1))))
  rw [← Real.rpow_mul hE.le] at hh
  simpa only [mul_one_div_cancel hd.ne',Real.rpow_one] using hh

end PlanarPDE.LeastEnergy.Actual
