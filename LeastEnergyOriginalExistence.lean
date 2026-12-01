import LeastEnergyActualEuler
import LeastEnergyEulerContinuousPair
import LeastEnergyWeakEulerSolution

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.LeastEnergy
open GreenQuotient Actual
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Actual least-energy existence for every original exponent pair.
Compactness, norm attainment, positivity, full-space variation, regularity
and scaling are supplied by proofs, with no minimizer or Euler premise. -/
theorem actual_least_solution_exists (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ w : Solution D p q,
      solutionEnergy w = quotientEnergy D hg p q hp hq ∧ IsLeastEnergy w ∧
      ∀ z : Solution D p q, IsLeastEnergy z →
        solutionEnergy z = quotientEnergy D hg p q hp hq := by
  let hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  let : Fact (1 ≤ ENNReal.ofReal ((q+1)/q)) := ⟨quotient_source_exponent hq⟩
  let : Fact (1 ≤ ENNReal.ofReal (p+1)) := ⟨quotient_target_exponent hp⟩
  obtain ⟨f,hnorm,hfnorm,hS,hfn,hun⟩ := actual_nonnegative_normalized_minimizer D hg p q hp hq
  obtain ⟨g,hgpow,heuler⟩ := actual_normalized_minimizer_euler D hg p q hp hq f
    hnorm hfnorm hfn hun
  let L := diam (closure D.region)+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hdiam : ∀ x ∈ closure D.region, ∀ y ∈ D.region, ‖x-y‖ < L := by
    intro x hx y hy
    rw [←dist_eq_norm]
    exact (dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)).trans_lt
      (by dsimp [L]; linarith)
  obtain ⟨U,V,hUc,hVc,hUn,hVn,hPU,hPV,hI⟩ :=
    euler_identity_supplies_continuous_weak_pair D.isOpen hb hg hL hp hq hS hdiam
      f g hfn hun hnorm hgpow heuler
  obtain ⟨w,_hscale,_hwU,_hwV,he,hmin,hall⟩ :=
    weak_euler_pair_supplies_least_solution D hg hconn hp hq hUc hVc hUn hVn hPU hPV hI
  exact ⟨w,he,hmin,hall⟩

theorem actual_least_energy_eq_quotient (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (w : Solution D p q) (hw : IsLeastEnergy w) :
    solutionEnergy w = quotientEnergy D hg p q hp hq := by
  obtain ⟨_u,_he,_hmin,hall⟩ := actual_least_solution_exists D hg hconn p q hp hq
  exact hall w hw

end PlanarPDE.LeastEnergy
