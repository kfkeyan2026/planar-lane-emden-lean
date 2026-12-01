import CommonConcentrationScaledMeasures
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- Integrating the actual finite power measure is exactly integration of
the original source density on the domain. No continuity of the test is required. -/
theorem domain_power_integral (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ψ : Plane → E) :
    (∫ y : closure D.region, ψ y
      ∂(domainPowerClosureFinite D w hw b hb : Measure (closure D.region))) =
      ∫ y in D.region, (w y)^b • ψ y := by
  change (∫ y : closure D.region, ψ y ∂Measure.comap Subtype.val
    ((volume.restrict D.region).withDensity (fun y => ENNReal.ofReal ((w y)^b)))) = _
  rw [integral_subtype_comap isClosed_closure.measurableSet,
    restrict_withDensity isClosed_closure.measurableSet,
    Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_right.mpr subset_closure]
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (domain_positive_power_integrable D hw hb).aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
  rw [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (hpos y hy) b).le]

theorem scaled_domain_power_integral (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ψ : Plane → E) :
    (∫ y : closure D.region, ψ y
      ∂(Real.toNNReal t • domainPowerClosureFinite D w hw b hb : Measure (closure D.region))) =
      t • ∫ y in D.region, (w y)^b • ψ y := by
  rw [integral_smul_nnreal_measure,domain_power_integral D hw hpos hb ψ]
  rw [NNReal.smul_def,Real.coe_toNNReal _ ht]

end PlanarArxiv.Concentration
