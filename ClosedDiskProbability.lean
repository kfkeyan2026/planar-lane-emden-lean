import ProbabilityConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace PlanarPDE

/-- The closed unit disk with its actual subspace topology and Borel sigma algebra. -/
abbrev ClosedDisk := ↥(Metric.closedBall (0 : Plane) 1)

def closedDiskOrigin : ClosedDisk := ⟨0, by simp⟩

/-- Continuous radial retraction of the plane onto the closed unit disk. -/
def closedDiskRetraction (x : Plane) : ClosedDisk :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have hp : 0 < max 1 ‖x‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)]
    rw [inv_mul_eq_div]
    exact (div_le_one hp).mpr (le_max_right _ _)⟩

lemma continuous_closedDiskRetraction : Continuous closedDiskRetraction := by
  apply Continuous.subtype_mk
  have hc : Continuous (fun x : Plane => (max 1 ‖x‖)⁻¹) := by
    apply Continuous.inv₀ (continuous_const.max continuous_norm)
    intro x
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left 1 ‖x‖))
  convert! hc.smul continuous_id using 1

lemma closedDiskRetraction_eq {x : Plane} (hx : x ∈ Metric.closedBall (0 : Plane) 1) :
    (closedDiskRetraction x : Plane) = x := by
  have hn : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  simp only [closedDiskRetraction, max_eq_left hn, inv_one, one_smul]

lemma closedDiskRetraction_subtype (x : ClosedDisk) : closedDiskRetraction x = x := by
  apply Subtype.ext
  exact closedDiskRetraction_eq x.property

lemma closedDiskRetraction_zero : closedDiskRetraction 0 = closedDiskOrigin := by
  apply Subtype.ext
  simp [closedDiskRetraction, closedDiskOrigin]

/-- The same normalized Lebesgue density regarded as a measure on the closed disk. -/
def closedDiskDensityProbability (f : Plane → ℝ)
    (hi : IntegrableOn f (Metric.ball 0 1)) : ProbabilityMeasure ClosedDisk :=
  (diskDensityProbability f hi).map continuous_closedDiskRetraction.measurable.aemeasurable

lemma diskDensityProbability_ae_mem_ball (f : Plane → ℝ)
    (hi : IntegrableOn f (Metric.ball 0 1))
    (hn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f x)
    (hm : 0 < ∫ x in Metric.ball 0 1, f x) :
    ∀ᵐ x ∂(diskDensityProbability f hi : Measure Plane), x ∈ Metric.ball 0 1 := by
  rw [ae_iff]
  change (diskDensityProbability f hi : Measure Plane) (Metric.ball 0 1)ᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [diskDensityProbability_real_tail f hi hn hm 1]
  simp

lemma closedDiskDensityProbability_real_apply (f : Plane → ℝ)
    (hi : IntegrableOn f (Metric.ball 0 1))
    (hn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f x)
    (hm : 0 < ∫ x in Metric.ball 0 1, f x)
    {S : Set ClosedDisk} (hS : MeasurableSet S) :
    (closedDiskDensityProbability f hi : Measure ClosedDisk).real S =
      (∫ x in closedDiskRetraction ⁻¹' S, f x ∂volume.restrict (Metric.ball 0 1)) /
        (∫ x in Metric.ball 0 1, f x) := by
  change (((diskDensityProbability f hi).map
    continuous_closedDiskRetraction.measurable.aemeasurable : Measure ClosedDisk) S).toReal = _
  rw [ProbabilityMeasure.map_apply' _ _ hS]
  exact diskDensityProbability_real_apply f hi hn hm
    (continuous_closedDiskRetraction.measurable hS)

/-- Pushing forward by inclusion recovers the original plane measure exactly;
this verifies that retraction has not changed the normalized disk density. -/
theorem closedDiskDensityProbability_map_inclusion (f : Plane → ℝ)
    (hi : IntegrableOn f (Metric.ball 0 1))
    (hn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f x)
    (hm : 0 < ∫ x in Metric.ball 0 1, f x) :
    (closedDiskDensityProbability f hi).map
      (continuous_subtype_val.measurable.aemeasurable (μ :=
        (closedDiskDensityProbability f hi : Measure ClosedDisk))) =
      diskDensityProbability f hi := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((diskDensityProbability f hi : Measure Plane).map closedDiskRetraction).map
    Subtype.val = (diskDensityProbability f hi : Measure Plane)
  rw [Measure.map_map measurable_subtype_coe continuous_closedDiskRetraction.measurable]
  have heq : (fun x : Plane => (closedDiskRetraction x : Plane)) =ᵐ[
      (diskDensityProbability f hi : Measure Plane)] id := by
    filter_upwards [diskDensityProbability_ae_mem_ball f hi hn hm] with x hx
    exact closedDiskRetraction_eq (Metric.ball_subset_closedBall hx)
  calc
    _ = (diskDensityProbability f hi : Measure Plane).map id := by
      apply Measure.map_congr
      convert! heq using 1
    _ = _ := Measure.map_id

lemma closedDiskRetraction_map_dirac :
    (diracProba (0 : Plane)).map continuous_closedDiskRetraction.measurable.aemeasurable =
      diracProba closedDiskOrigin := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.dirac (0 : Plane)).map closedDiskRetraction = Measure.dirac closedDiskOrigin
  rw [Measure.map_dirac' continuous_closedDiskRetraction.measurable, closedDiskRetraction_zero]

/-- Genuine weak convergence in ProbabilityMeasure ClosedDisk, transferred
continuously from weak convergence of the same measures on the plane. -/
theorem closedDiskDensityProbability_tendsto_dirac
    (f : ℕ → Plane → ℝ) (hi : ∀ n, IntegrableOn (f n) (Metric.ball 0 1))
    (h : Tendsto (fun n => diskDensityProbability (f n) (hi n))
      atTop (𝓝 (diracProba (0 : Plane)))) :
    Tendsto (fun n => closedDiskDensityProbability (f n) (hi n))
      atTop (𝓝 (diracProba closedDiskOrigin)) := by
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => diskDensityProbability (f n) (hi n)) (diracProba (0 : Plane)) h
    continuous_closedDiskRetraction
  rw [closedDiskRetraction_map_dirac] at hh
  exact hh

#print axioms continuous_closedDiskRetraction
#print axioms closedDiskDensityProbability_real_apply
#print axioms closedDiskDensityProbability_map_inclusion
#print axioms closedDiskDensityProbability_tendsto_dirac
end PlanarPDE

