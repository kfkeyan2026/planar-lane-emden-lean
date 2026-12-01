import PaperSourceIntegrals
import PaperCommonConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Total mass means the literal integral of the original positive source. -/
theorem domain_power_total_mass (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) :
    (domainPowerClosureFinite D w hw b hb : Measure (closure D.region)).real univ =
      ∫ x in D.region, (w x)^b := by
  simpa only [integral_const,smul_eq_mul,mul_one] using
    (domain_power_integral D hw hpos hb (fun _ => (1 : ℝ)))

theorem scaled_domain_power_total_mass (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    ((Real.toNNReal s • domainPowerClosureFinite D w hw b hb :
      FiniteMeasure (closure D.region)) : Measure (closure D.region)).real univ =
      s*(∫ x in D.region, (w x)^b) := by
  simpa only [FiniteMeasure.toMeasure_smul,integral_const,smul_eq_mul,mul_one] using
    (scaled_domain_power_integral D hw hpos hb hs (fun _ => (1 : ℝ)))

theorem solution_source_integrals_pos (D : Domain) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (Z : Solution D p q) :
    0 < (∫ x in D.region, (Z.v x)^p) ∧ 0 < (∫ x in D.region, (Z.u x)^q) :=
  ⟨domain_positive_power_integral_pos D Z.continuous_v Z.positive_v hp,
    domain_positive_power_integral_pos D Z.continuous_u Z.positive_u hq⟩

/-- Weak convergence of the actual scaled finite sources gives convergence
of their actual scaled integrals, without any support assumption. -/
theorem scaled_source_total_mass_tendsto (D : Domain)
    (w : ℕ → Plane → ℝ) (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n, ∀ x ∈ D.region, 0 < w n x)
    (b s : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : ∀ n, 0 ≤ s n)
    {μ : FiniteMeasure (closure D.region)}
    (hweak : Tendsto (fun n => Real.toNNReal (s n) •
      domainPowerClosureFinite D (w n) (hw n) (b n) (hb n)) atTop (𝓝 μ)) :
    Tendsto (fun n => s n*(∫ x in D.region, (w n x)^(b n))) atTop
      (𝓝 ((μ : Measure (closure D.region)).real univ)) := by
  have ht : Tendsto (fun n => ((Real.toNNReal (s n) •
      domainPowerClosureFinite D (w n) (hw n) (b n) (hb n) :
        FiniteMeasure (closure D.region)) : Measure (closure D.region)).real univ)
      atTop (𝓝 ((μ : Measure (closure D.region)).real univ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hweak.mass
  simpa only [scaled_domain_power_total_mass D (hw _) (hpos _) (hb _) (hs _)] using ht

theorem finite_singleton_atomic_eq {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : FiniteMeasure X) (a : X)
    (hμ : (μ : Measure X)=ENNReal.ofReal ((μ : Measure X).real {a}) • Measure.dirac a) :
    μ=Real.toNNReal ((μ : Measure X).real {a}) • (diracProba a).toFiniteMeasure := by
  apply FiniteMeasure.toMeasure_injective
  exact hμ

theorem finite_singleton_atomic_total {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : FiniteMeasure X) (a : X)
    (hμ : (μ : Measure X)=ENNReal.ofReal ((μ : Measure X).real {a}) • Measure.dirac a) :
    (μ : Measure X).real univ=(μ : Measure X).real {a} := by
  conv_lhs => rw [measureReal_def,hμ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ a),smul_eq_mul,
    mul_one,ENNReal.toReal_ofReal measureReal_nonneg]

/-- A singleton source limit identifies the scaling limit with its literal
atom coefficient. This is shared by the product limits and own-mass Green normalization. -/
theorem scaled_source_singleton_mass_tendsto (D : Domain)
    (w : ℕ → Plane → ℝ) (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n, ∀ x ∈ D.region, 0 < w n x)
    (b s : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : ∀ n, 0 ≤ s n)
    {μ : FiniteMeasure (closure D.region)}
    (hweak : Tendsto (fun n => Real.toNNReal (s n) •
      domainPowerClosureFinite D (w n) (hw n) (b n) (hb n)) atTop (𝓝 μ))
    (a : closure D.region)
    (hμ : (μ : Measure (closure D.region))=
      ENNReal.ofReal ((μ : Measure (closure D.region)).real {a}) • Measure.dirac a) :
    Tendsto (fun n => s n*(∫ x in D.region, (w n x)^(b n))) atTop
      (𝓝 ((μ : Measure (closure D.region)).real {a})) := by
  simpa only [finite_singleton_atomic_total μ a hμ] using
    scaled_source_total_mass_tendsto D w hw hpos b s hb hs hweak

end PlanarArxiv.Concentration
