import LeastEnergyActualAttainment
import LeastEnergyLpPositive
import GreenQuotientOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.LeastEnergy
open GreenQuotient RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual full-source quotient has a nonnegative normalized minimizer
for every original exponent pair. Domain geometry, a genuine nonzero ball
source, compact attainment and positivity are all supplied internally. -/
theorem actual_nonnegative_normalized_minimizer (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    letI : IsFiniteMeasure (volume.restrict D.region) :=
      isFiniteMeasure_restrict.mpr
        (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
    letI : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
    let T := greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg
      (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1))
    ∃ f : Lp ℝ (ENNReal.ofReal ((p+1)/p)) (volume.restrict D.region),
      ‖T f‖ = 1 ∧ ‖f‖ = domainGreenQuotient D hg p q hp hq ∧
      0 < domainGreenQuotient D hg p q hp hq ∧
      (∀ᵐ x ∂volume.restrict D.region, 0 ≤ f x) ∧
      ∀ᵐ x ∂volume.restrict D.region, 0 ≤ T f x := by
  let hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  dsimp only
  have hp0 : 0 < p := by linarith
  have hr : 1 < (p+1)/p := (lt_div_iff₀ hp0).mpr (by linarith)
  have hrs := (original_young_exponents hp hq).2.2.2.1
  let L := diam (closure D.region)+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hdiam : ∀x∈closure D.region, ∀y∈D.region, ‖x-y‖ < L := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)).trans_lt
      (by dsimp [L]; linarith)
  obtain ⟨c,hc⟩ := D.nonempty
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp D.isOpen c hc
  let R := ε/8
  have hR : 0 < R := by dsimp [R]; positivity
  have hinside : closedBall c (4*R) ⊆ D.region :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
  have hbound := boundedGreenToLp_has_norm_bound D.isOpen hb hg hL hr hrs hdiam
  have hσ := (exponent_sigma_bounds hp hq).1
  obtain ⟨hne,_hupp⟩ := greenQuotient_actual_trial_upper D.isOpen hb hg hR hr.le
    (by linarith : 1 ≤ q+1) hσ (quotient_sigma_identity hp hq) hinside hbound
  obtain ⟨f,hTf,hfnorm,hS⟩ := greenQuotient_attained D.isOpen hb hg hL hr hrs hdiam hne
  obtain ⟨hgnorm,hTg,hgn,hTgn⟩ :=
    actual_normalized_green_minimizer_abs D hg hr hrs f hS hfnorm hTf
  exact ⟨lpAbs f,hTg,hgnorm,hS,hgn,hTgn⟩

end PlanarPDE.LeastEnergy
