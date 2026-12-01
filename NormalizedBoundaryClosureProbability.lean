import NormalizedBoundaryWeakLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary

theorem domainPowerProbability_closure_mass (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀x∈D.region,0<w x)
    {b : ℝ} (hb : 0<b) :
    ((domainPowerProbability D w b (domain_positive_power_integrable D hw hb)) : Measure Plane)
      (closure D.region)=1 := by
  have h := domainPowerProbability_real_apply D hw hpos hb
    (S := closure D.region) isClosed_closure.measurableSet
  rw [inter_eq_right.mpr subset_closure,
    div_self (domain_positive_power_integral_pos D hw hpos hb).ne'] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    (by simpa only [ENNReal.toReal_one,measureReal_def] using h)

/-- The actual normalized power measure on the manuscript's compact closure,
obtained by the measurable inclusion, whose full mass is proved internally. -/
def domainPowerClosureProbability (D : Domain) (w : Plane → ℝ)
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀x∈D.region,0<w x)
    (b : ℝ) (hb : 0<b) : ProbabilityMeasure (closure D.region) :=
  ⟨(domainPowerProbability D w b (domain_positive_power_integrable D hw hb) : Measure Plane).comap
    (Subtype.val : closure D.region → Plane),⟨by
      rw [comap_subtype_coe_apply isClosed_closure.measurableSet,image_univ,Subtype.range_coe]
      exact domainPowerProbability_closure_mass D hw hpos hb⟩⟩

theorem domainPowerClosureProbability_real_apply (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀x∈D.region,0<w x)
    {b : ℝ} (hb : 0<b) {S : Set (closure D.region)} (hS : MeasurableSet S) :
    ((domainPowerClosureProbability D w hw hpos b hb) : Measure (closure D.region)).real S =
      (∫x in (Subtype.val '' S)∩D.region,(w x)^b)/(∫x in D.region,(w x)^b) := by
  have hSm : MeasurableSet (Subtype.val '' S : Set Plane) :=
    (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).measurableSet_image' hS
  change ((Measure.comap (Subtype.val : closure D.region → Plane)
    (domainPowerProbability D w b (domain_positive_power_integrable D hw hb) : Measure Plane)) S).toReal=_
  rw [comap_subtype_coe_apply isClosed_closure.measurableSet]
  exact domainPowerProbability_real_apply D hw hpos hb hSm

theorem domainPowerClosureProbability_real_boundary_strip (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀x∈D.region,0<w x)
    {b : ℝ} (hb : 0<b) (t : ℝ) :
    ((domainPowerClosureProbability D w hw hpos b hb) : Measure (closure D.region)).real
      {x | infDist (x : Plane) (frontier D.region)<t} =
      (∫x in interiorBoundaryLayer D.region t,(w x)^b)/(∫x in D.region,(w x)^b) := by
  have hc : Continuous (fun x : closure D.region => infDist (x : Plane) (frontier D.region)) :=
    (continuous_infDist_pt _).comp continuous_subtype_val
  rw [domainPowerClosureProbability_real_apply D hw hpos hb
    (isOpen_lt hc continuous_const).measurableSet]
  have hset : (Subtype.val '' {x : closure D.region | infDist (x : Plane) (frontier D.region)<t})∩D.region =
      interiorBoundaryLayer D.region t := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hx⟩
      exact ⟨hx,hy⟩
    · intro hx
      exact ⟨⟨⟨x,subset_closure hx.1⟩,hx.2,rfl⟩,hx.1⟩
  rw [hset]

/-- Arbitrary varying solutions and positive real powers have no boundary
mass in an actual weak limit on the compact closure, once the genuine
uniform strip estimate is supplied. -/
theorem domainPowerClosureProbability_weak_boundary_zero (D : Domain)
    (w : ℕ → Plane → ℝ)
    (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x)
    (b : ℕ → ℝ) (hb : ∀n,0<b n)
    {μ : ProbabilityMeasure (closure D.region)}
    (hweak : Tendsto (fun n=>domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n))
      atTop (𝓝 μ))
    {C δ : ℝ} (hC : 0≤C) (hδ : 0<δ)
    (hbound : ∀n t,0<t → t<δ →
      (∫x in interiorBoundaryLayer D.region t,(w n x)^(b n))/(∫x in D.region,(w n x)^(b n))≤C*t) :
    (μ : Measure (closure D.region)) {x | (x : Plane)∈frontier D.region}=0 := by
  have hφ : Continuous (fun x : closure D.region=>infDist (x : Plane) (frontier D.region)) :=
    (continuous_infDist_pt _).comp continuous_subtype_val
  have hz := probability_weak_limit_zero_level hφ hweak hC hδ (fun n t ht htd=>by
    rw [domainPowerClosureProbability_real_boundary_strip D (hw n) (hpos n) (hb n)]
    exact hbound n t ht htd)
  apply le_antisymm _ bot_le
  calc
    (μ : Measure (closure D.region)) {x | (x : Plane)∈frontier D.region} ≤
        (μ : Measure (closure D.region)) {x | infDist (x : Plane) (frontier D.region)=0} := by
      apply measure_mono
      intro x hx
      exact infDist_zero_of_mem hx
    _ = 0 := hz

end PlanarPDE.NormalizedBoundary
