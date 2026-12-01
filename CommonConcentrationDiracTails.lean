import CommonConcentrationProbabilityCompact

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.CommonConcentration
open NormalizedBoundary

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Vanishing mass outside every ball characterizes actual weak Dirac
convergence, at an arbitrary point of the original compact closure. -/
theorem probability_tendsto_dirac_of_compl_ball
    (μ : ℕ → ProbabilityMeasure X) (a : X)
    (htail : ∀ r > 0, Tendsto (fun n => (μ n : Measure X) (ball a r)ᶜ)
      atTop (𝓝 0)) : Tendsto μ atTop (𝓝 (diracProba a)) := by
  apply MeasureTheory.tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  by_cases ha : a ∈ F
  · rw [diracProba_toMeasure_apply_of_mem ha]
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => prob_le_one)
  · obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hF.isOpen_compl.mem_nhds ha)
    have hsub : F ⊆ (ball a r)ᶜ := fun x hx hxr => hball hxr hx
    have ht : Tendsto (fun n => (μ n : Measure X) F) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail r hr)
        (fun _ => bot_le) (fun _ => measure_mono hsub)
    rw [ht.limsup_eq]
    exact bot_le

theorem probability_tendsto_dirac_of_real_compl_ball
    (μ : ℕ → ProbabilityMeasure X) (a : X)
    (htail : ∀ r > 0, Tendsto (fun n => (μ n : Measure X).real (ball a r)ᶜ)
      atTop (𝓝 0)) : Tendsto μ atTop (𝓝 (diracProba a)) := by
  apply probability_tendsto_dirac_of_compl_ball μ a
  intro r hr
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htail r hr)
  simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_zero,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

/-- Conversely, every positive-radius tail tends to zero under true weak
convergence to a Dirac mass. -/
theorem probability_real_compl_ball_tendsto_zero
    {μ : ℕ → ProbabilityMeasure X} {a : X}
    (hweak : Tendsto μ atTop (𝓝 (diracProba a))) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (μ n : Measure X).real (ball a r)ᶜ) atTop (𝓝 0) := by
  have ha : a ∉ frontier (ball a r)ᶜ := by
    rw [frontier_compl]
    exact (mem_interior_iff_notMem_frontier (mem_ball_self hr)).mp
      (by simpa only [isOpen_ball.interior_eq] using mem_ball_self hr)
  have hz : (diracProba a : Measure X) (frontier (ball a r)ᶜ) = 0 :=
    by simp only [diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_apply,
      indicator_of_notMem ha]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hz
  have hzero : (diracProba a : Measure X) (ball a r)ᶜ = 0 :=
    by simp [diracProba,Measure.dirac_apply,mem_ball_self hr]
  rw [hzero] at ht
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simpa only [Function.comp_def,ENNReal.toReal_zero,measureReal_def] using h

theorem domain_power_closure_probability_real_ball (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) (a : closure D.region) (r : ℝ) :
    (domainPowerClosureProbability D w hw hpos b hb : Measure (closure D.region)).real (ball a r) =
      (∫x in ball (a : Plane) r ∩ D.region,(w x)^b)/(∫x in D.region,(w x)^b) := by
  rw [domainPowerClosureProbability_real_apply D hw hpos hb measurableSet_ball]
  have heq : (Subtype.val '' ball a r) ∩ D.region = ball (a : Plane) r ∩ D.region := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hx⟩
      exact ⟨hy,hx⟩
    · rintro ⟨hxa,hx⟩
      exact ⟨⟨⟨x,subset_closure hx⟩,hxa,rfl⟩,hx⟩
  rw [heq]

theorem domain_power_closure_probability_real_closedBall (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) (a : closure D.region) (r : ℝ) :
    (domainPowerClosureProbability D w hw hpos b hb : Measure (closure D.region)).real (closedBall a r) =
      (∫x in closedBall (a : Plane) r ∩ D.region,(w x)^b)/(∫x in D.region,(w x)^b) := by
  rw [domainPowerClosureProbability_real_apply D hw hpos hb measurableSet_closedBall]
  have heq : (Subtype.val '' closedBall a r) ∩ D.region = closedBall (a : Plane) r ∩ D.region := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hx⟩
      exact ⟨hy,hx⟩
    · rintro ⟨hxa,hx⟩
      exact ⟨⟨⟨x,subset_closure hx⟩,hxa,rfl⟩,hx⟩
  rw [heq]

theorem domain_power_closure_probability_real_compl_ball (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) (a : closure D.region) (r : ℝ) :
    (domainPowerClosureProbability D w hw hpos b hb : Measure (closure D.region)).real (ball a r)ᶜ =
      (∫x in D.region \ ball (a : Plane) r,(w x)^b)/(∫x in D.region,(w x)^b) := by
  rw [domainPowerClosureProbability_real_apply D hw hpos hb measurableSet_ball.compl]
  have heq : (Subtype.val '' (ball a r)ᶜ) ∩ D.region = D.region \ ball (a : Plane) r := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hx⟩
      exact ⟨hx,hy⟩
    · rintro ⟨hx,hxa⟩
      exact ⟨⟨⟨x,subset_closure hx⟩,hxa,rfl⟩,hx⟩
  rw [heq]

end PlanarPDE.CommonConcentration
