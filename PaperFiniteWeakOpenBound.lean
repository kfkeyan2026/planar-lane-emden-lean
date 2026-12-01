import PaperSourceSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- The open-set part of finite-measure Portmanteau, in the form needed
for a uniform local mass bound. No positivity of the limiting mass is required. -/
theorem finite_weak_open_real_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μn : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hw : Tendsto μn atTop (𝓝 μ)) {G : Set X} (hG : IsOpen G) {C : ℝ}
    (hC : ∀ᶠ n in atTop, (μn n : Measure X).real G ≤ C) :
    (μ : Measure X).real G ≤ C := by
  have ht : Tendsto (fun n => (μn n : Measure X).real univ) atTop
      (𝓝 ((μ : Measure X).real univ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hw.mass
  have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.sub_const C)
  simp only [Function.comp_def] at hc
  have hb : ∀ᶠ n in atTop, ENNReal.ofReal ((μn n : Measure X).real univ-C) ≤
      (μn n : Measure X) Gᶜ := by
    filter_upwards [hC] with n hn
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    change (μn n : Measure X).real univ-C ≤ (μn n : Measure X).real Gᶜ
    rw [measureReal_compl hG.measurableSet]
    linarith
  have hs := (limsup_le_limsup hb).trans
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto hw hG.isClosed_compl)
  rw [hc.limsup_eq] at hs
  have hrs := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hs
  change (μ : Measure X).real univ-C ≤ (μ : Measure X).real Gᶜ at hrs
  rw [measureReal_compl hG.measurableSet] at hrs
  linarith

end PlanarArxiv.Concentration
