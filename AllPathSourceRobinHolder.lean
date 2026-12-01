import CommonConcentrationLocalNormIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open EnergyGrowth NormalizedBoundary

/-- Actual Holder on any physical observation set, retaining the correct
local energy power. The volume constant depends only on the original domain. -/
theorem domain_power_local_holder (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) {A : Set Plane} (hA : MeasurableSet A)
    (hsub : A ⊆ D.region) :
    (∫ x in A, (w x)^b) ≤ (max (volume.real D.region) 1)^(1/(b+1))*
      (∫ x in A, (w x)^(b+1))^(b/(b+1)) := by
  have hfin : volume D.region ≠ ∞ :=
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top hfin (measure_mono hsub))
  have hwM : AEStronglyMeasurable w (volume.restrict A) :=
    (hw.mono (hsub.trans subset_closure)).aestronglyMeasurable hA
  have hw0 : 0 ≤ᵐ[volume.restrict A] w := by
    filter_upwards [ae_restrict_mem hA] with x hx
    exact (hpos x (hsub hx)).le
  have hwB : ∀ᵐ x ∂volume.restrict A, w x ≤ peak D w := by
    filter_upwards [ae_restrict_mem hA] with x hx
    exact le_peak D hw (subset_closure (hsub hx))
  have hh := source_mass_le_energy hb hwM hw0 hwB
  simp only [Measure.real,Measure.restrict_apply_univ] at hh
  have hvol : volume.real A ≤ max (volume.real D.region) 1 :=
    (ENNReal.toReal_mono hfin (measure_mono hsub)).trans (le_max_left _ _)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol (by positivity))
    (Real.rpow_nonneg (integral_nonneg_of_ae
      (hw0.mono fun x hx => Real.rpow_nonneg hx _)) _))

/-- The normalized source tail is bounded by the corresponding normalized
energy tail. Every integral and positivity assertion comes from the same
continuous positive physical function, rather than an assumed probability. -/
theorem domain_power_source_tail_holder (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) {A : Set Plane} (hA : MeasurableSet A)
    (hsub : A ⊆ D.region) :
    let E := ∫ x in D.region, (w x)^(b+1)
    let α := ∫ x in D.region, (w x)^b
    (∫ x in A, (w x)^b)/α ≤
      ((max (volume.real D.region) 1)^(1/(b+1))*E^(b/(b+1))/α)*
        ((∫ x in A, (w x)^(b+1))/E)^(b/(b+1)) := by
  dsimp only
  have hE : 0 < ∫ x in D.region, (w x)^(b+1) :=
    positive_domain_power_integral D (by linarith) hw hpos
  have hα : 0 < ∫ x in D.region, (w x)^b := positive_domain_power_integral D hb hw hpos
  have hI : 0 ≤ ∫ x in A, (w x)^(b+1) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    exact Real.rpow_nonneg (hpos x (hsub hx)).le _
  have hh := div_le_div_of_nonneg_right (domain_power_local_holder D hw hpos hb hA hsub) hα.le
  convert! hh using 1
  rw [Real.div_rpow hI hE.le]
  have he : (∫ x in D.region,(w x)^(b+1))^(b/(b+1)) ≠ 0 :=
    (Real.rpow_pos_of_pos hE _).ne'
  field_simp

end PlanarPDE.AllPathSourceRobin
