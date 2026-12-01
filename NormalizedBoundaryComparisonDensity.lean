import NormalizedBoundaryLayerMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary

/-- Only the geometric comparison set supplied by moving planes is retained;
no power-density estimate is part of this input. -/
def ComparisonSetAt (Ω : Set Plane) (w : Plane → ℝ) (γ : ℝ) (x : Plane) : Prop :=
  ∃ I : Set Plane, MeasurableSet I ∧ I ⊆ Ω ∧ γ ≤ volume.real I ∧
    ∀ y ∈ I, w x ≤ w y

theorem domain_positive_power_integrable (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x => (w x)^b) D.region :=
  ((hw.rpow_const (fun _ _ => Or.inr hb.le)).integrableOn_compact D.compact).mono_set
    subset_closure

theorem domain_positive_power_integral_pos (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region))
    (hpos : ∀x∈D.region, 0 < w x) {b : ℝ} (hb : 0 < b) :
    0 < ∫x in D.region, (w x)^b := by
  have hn : ∀ᵐ x ∂volume.restrict D.region, 0 ≤ (w x)^b :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
      (Real.rpow_pos_of_pos (hpos x hx) b).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn
    (domain_positive_power_integrable D hw hb)).mpr
  have heq : Function.support (fun x => (w x)^b) ∩ D.region = D.region := by
    apply inter_eq_right.mpr
    intro x hx
    exact (Real.rpow_pos_of_pos (hpos x hx) b).ne'
  rw [heq]
  exact D.isOpen.measure_pos volume D.nonempty

/-- The measurable comparison set gives the literal normalized power bound,
for every positive real power, with the same geometric constant. -/
theorem comparison_set_normalized_power_bound (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region))
    (hpos : ∀x∈D.region, 0 < w x) {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    {x : Plane} (hx : x ∈ D.region) (hc : ComparisonSetAt D.region w γ x) :
    (w x)^b / (∫y in D.region, (w y)^b) ≤ γ⁻¹ := by
  obtain ⟨I,hI,hsub,hvol,hcmp⟩ := hc
  have hfin : volume I ≠ ∞ := ne_top_of_le_ne_top
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne (measure_mono hsub)
  have hi := domain_positive_power_integrable D hw hb
  have hlow : γ*(w x)^b ≤ ∫y in D.region, (w y)^b := by
    calc
      γ*(w x)^b ≤ volume.real I*(w x)^b :=
        mul_le_mul_of_nonneg_right hvol (Real.rpow_nonneg (hpos x hx).le b)
      _ = ∫_y in I, (w x)^b := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫y in I, (w y)^b :=
        setIntegral_mono_on (integrableOn_const hfin) (hi.mono_set hsub) hI
          (fun y hy => Real.rpow_le_rpow (hpos x hx).le (hcmp y hy) hb.le)
      _ ≤ ∫y in D.region, (w y)^b := setIntegral_mono_set hi
        ((ae_restrict_mem D.isOpen.measurableSet).mono fun y hy =>
          Real.rpow_nonneg (hpos y hy).le b) (Filter.Eventually.of_forall hsub)
  rw [inv_eq_one_div,div_le_div_iff₀ (domain_positive_power_integral_pos D hw hpos hb) hγ]
  nlinarith

/-- Pointwise normalized density integrates over the actual interior layer.
The right side is its genuine area, not an assumed target tightness bound. -/
theorem normalized_power_layer_mass_le_area (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region))
    (hpos : ∀x∈D.region, 0 < w x) {b γ t : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hc : ∀x∈interiorBoundaryLayer D.region t, ComparisonSetAt D.region w γ x) :
    (∫x in interiorBoundaryLayer D.region t, (w x)^b) /
      (∫x in D.region, (w x)^b) ≤ volume.real (interiorBoundaryLayer D.region t) / γ := by
  let L := interiorBoundaryLayer D.region t
  let J := ∫x in D.region, (w x)^b
  have hJ : 0 < J := domain_positive_power_integral_pos D hw hpos hb
  have hLm : MeasurableSet L := (isOpen_interiorBoundaryLayer D.isOpen t).measurableSet
  have hLf : volume L ≠ ∞ := ne_top_of_le_ne_top
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
    (measure_mono (interiorBoundaryLayer_subset D.region t))
  have hpow := (domain_positive_power_integrable D hw hb).mono_set
    (interiorBoundaryLayer_subset D.region t)
  have hbd : (∫x in L, (w x)^b / J) ≤ volume.real L / γ := by
    calc
      (∫x in L, (w x)^b / J) ≤ ∫_x in L, γ⁻¹ :=
        setIntegral_mono_on (hpow.div_const J) (integrableOn_const hLf) hLm
          (fun x hx => comparison_set_normalized_power_bound D hw hpos hb hγ hx.1 (hc x hx))
      _ = volume.real L / γ := by rw [setIntegral_const,smul_eq_mul,div_eq_mul_inv]
  simpa only [integral_div] using hbd

end PlanarPDE.NormalizedBoundary
