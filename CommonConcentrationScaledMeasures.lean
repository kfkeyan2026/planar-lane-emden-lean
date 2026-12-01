import CommonConcentrationDiracTails

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.CommonConcentration
open NormalizedBoundary

/-- The genuine unnormalized power density, restricted to the original
domain and then pulled back to its compact closure. -/
def domainPowerClosureFinite (D : Domain) (w : Plane → ℝ)
    (hw : ContinuousOn w (closure D.region)) (b : ℝ) (hb : 0 < b) :
    FiniteMeasure (closure D.region) :=
  (domainPowerFinite D w b (domain_positive_power_integrable D hw hb)).comap Subtype.val

theorem domainPowerClosureFinite_real_apply (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) {S : Set (closure D.region)} (hS : MeasurableSet S) :
    (domainPowerClosureFinite D w hw b hb : Measure (closure D.region)).real S =
      ∫x in (Subtype.val '' S) ∩ D.region,(w x)^b := by
  have hSm : MeasurableSet (Subtype.val '' S : Set Plane) :=
    (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).measurableSet_image' hS
  change ((Measure.comap (Subtype.val : closure D.region → Plane)
    (domainPowerFinite D w b (domain_positive_power_integrable D hw hb) : Measure Plane)) S).toReal = _
  rw [comap_subtype_coe_apply isClosed_closure.measurableSet]
  have hn : ∀ᵐ x ∂volume.restrict D.region, 0 ≤ (w x)^b :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
      (Real.rpow_pos_of_pos (hpos x hx) b).le
  have h := domainDensityFinite_real_apply D (fun x => (w x)^b)
    (domain_positive_power_integrable D hw hb) hn hSm
  rw [Measure.restrict_restrict hSm] at h
  exact h

/-- Exact normalization identity for the actual closure measure. -/
theorem domainPowerClosureFinite_eq_mass_smul (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) :
    domainPowerClosureFinite D w hw b hb =
      Real.toNNReal (∫x in D.region,(w x)^b) •
        (domainPowerClosureProbability D w hw hpos b hb).toFiniteMeasure := by
  apply FiniteMeasure.eq_of_forall_apply_eq
  intro S hS
  apply NNReal.coe_injective
  have hE := domain_positive_power_integral_pos D hw hpos hb
  have hF := domainPowerClosureFinite_real_apply D hw hpos hb hS
  have hP := domainPowerClosureProbability_real_apply D hw hpos hb hS
  calc
    ((domainPowerClosureFinite D w hw b hb) S : ℝ) =
        ∫x in (Subtype.val '' S) ∩ D.region,(w x)^b := hF
    _ = (∫x in D.region,(w x)^b) *
        ((∫x in (Subtype.val '' S) ∩ D.region,(w x)^b)/(∫x in D.region,(w x)^b)) := by
      field_simp
    _ = ↑((Real.toNNReal (∫x in D.region,(w x)^b) •
        (domainPowerClosureProbability D w hw hpos b hb).toFiniteMeasure) S) := by
      rw [FiniteMeasure.smul_apply,smul_eq_mul,NNReal.coe_mul,Real.coe_toNNReal _ hE.le]
      change _ = (∫x in D.region,(w x)^b) *
        (domainPowerClosureProbability D w hw hpos b hb : Measure (closure D.region)).real S
      rw [hP]

/-- Weak Dirac convergence of normalized powers and convergence of their
actual scaled masses imply the original unnormalized finite-measure limit. -/
theorem scaled_domain_powers_tendsto_dirac (D : Domain)
    (w : ℕ → Plane → ℝ)
    (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n, ∀ x ∈ D.region, 0 < w n x)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (P : ℕ → ℝ) (hP : ∀ n, 0 ≤ P n) {L : ℝ}
    (hmass : Tendsto (fun n => P n*(∫x in D.region,(w n x)^(b n))) atTop (𝓝 L))
    {a : closure D.region}
    (hweak : Tendsto (fun n => domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n))
      atTop (𝓝 (diracProba a))) :
    Tendsto (fun n => Real.toNNReal (P n) • domainPowerClosureFinite D (w n) (hw n) (b n) (hb n))
      atTop (𝓝 (Real.toNNReal L • (diracProba a).toFiniteMeasure)) := by
  have hs := continuous_real_toNNReal.continuousAt.tendsto.comp hmass
  have hf := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hweak
  have ht := hs.smul hf
  convert ht using 1
  funext n
  dsimp only [Function.comp_def]
  rw [domainPowerClosureFinite_eq_mass_smul D (hw n) (hpos n) (hb n),smul_smul,
    Real.toNNReal_mul (hP n)]

end PlanarPDE.CommonConcentration
