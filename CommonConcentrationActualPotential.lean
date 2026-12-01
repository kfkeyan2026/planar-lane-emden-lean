import CommonConcentrationNormalizedSource
import GreenQuotientExponentGeometry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarPDE.CommonConcentration
open GreenQuotient EnergyGrowth LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The same domain radius works for every actual normalized nonlinear
source and output. The potential bound is derived from the original PDE,
and exact Young domination supplies the lower side of near equality. -/
theorem actual_normalized_source_potential (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ closure D.region, ∀ y ∈ closure D.region, ‖x-y‖ < R) ∧
      ∀ {p q : ℝ}, 2 ≤ p → 2 ≤ q → ∀ S : Solution D p q,
      let E := solutionEnergy S
      let c := E^(p/(p+1))
      let f := D.region.indicator (fun x => (S.v x)^p/c)
      let U := fun x => S.u x/c
      (∀ x ∈ D.region,
        IntegrableOn (fun y => f y*logKernel R (x-y)) D.region ∧
          |U x| ≤ ∫ y in D.region,f y*logKernel R (x-y)) ∧
      E^(-(1-(1/(p+1)+1/(q+1)))) ≤
        lpNorm (logKernel R) (ENNReal.ofReal (1/(1/(p+1)+1/(q+1)))) volume := by
  obtain ⟨R,hR,hdiam,hpotential⟩ := actual_solution_logarithmic_potential_bound D hg
  refine ⟨R,hR,hdiam,?_⟩
  intro p q hp hq S
  dsimp only
  let E := solutionEnergy S
  let c := E^(p/(p+1))
  let f := D.region.indicator (fun x => (S.v x)^p/c)
  let U := fun x => S.u x/c
  obtain ⟨hE,hfm,hf0,_hfi,hfr,hfnorm,hUL,hnU,_hfpower⟩ :=
    actual_normalized_energy_source D hg hp hq S
  have hc : 0 < c := Real.rpow_pos_of_pos hE _
  have hfnonneg (y : Plane) : 0 ≤ f y := hf0 y
  have hraw (x : Plane) (hx : x ∈ D.region) :
      IntegrableOn (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*|f y|) D.region ∧
      |U x| ≤ ∫ y in D.region,(Real.log (R/‖x-y‖)/(2*Real.pi))*|f y| := by
    have ht := (hpotential (by linarith : 1 < p) (by linarith : 1 < q) S x (subset_closure hx)).1
    have heq : EqOn (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*|f y|)
        (fun y => ((Real.log (R/‖x-y‖)/(2*Real.pi))*(S.v y)^p)/c) D.region := by
      intro y hy
      dsimp only
      rw [abs_of_nonneg (hfnonneg y)]
      change _ * (D.region.indicator _ y) = _
      rw [indicator_of_mem hy]
      ring
    have hi : IntegrableOn (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*|f y|) D.region :=
      (ht.1.div_const c).congr (by
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
        exact (heq hy).symm)
    refine ⟨hi,?_⟩
    rw [setIntegral_congr_fun D.isOpen.measurableSet heq,integral_div]
    change |S.u x/c| ≤ _
    rw [abs_of_pos (div_pos (S.positive_u x hx) hc)]
    exact div_le_div_of_nonneg_right ht.2 hc.le
  have hk (x : Plane) (hx : x ∈ D.region) :
      EqOn (fun y => f y*logKernel R (x-y))
        (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*|f y|) D.region := by
    intro y hy
    dsimp only
    rw [logKernel,indicator_of_mem (mem_ball_zero_iff.mpr
      (hdiam x (subset_closure hx) y (subset_closure hy))),abs_of_nonneg (hfnonneg y),mul_comm]
  refine ⟨?_,?_⟩
  · intro x hx
    have ht := hraw x hx
    exact ⟨ht.1.congr (by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
      exact (hk x hx hy).symm),
      by rw [setIntegral_congr_fun D.isOpen.measurableSet (hk x hx)]; exact ht.2⟩
  · obtain ⟨hr,hs,hh,hrs,hhs,he⟩ := original_young_exponents hp hq
    have ht := logarithmic_potential_norm_bound D.isOpen.measurableSet hR
      (zero_lt_one.trans_le hr) hh hs hrs hhs he
      (fun x hx y hy => hdiam x (subset_closure hx) y (subset_closure hy))
      hfm hfr hUL.aestronglyMeasurable (fun x hx => (hraw x hx).2)
    rw [hfnorm,mul_one,hnU] at ht
    rw [logKernel_lpNorm hR hh]
    exact ht.2

end PlanarPDE.CommonConcentration
