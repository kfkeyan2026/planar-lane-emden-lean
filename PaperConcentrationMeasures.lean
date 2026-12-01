import PaperConcentrationSupport
import PaperAtomicSupport
import CommonConcentrationScaledMeasures
import LeastEnergyMaximumFromEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual PlanarPDE.EnergyGrowth
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration

theorem scaled_domain_powers_tendsto (D : Domain)
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x) (b : ℕ→ℝ) (hb : ∀n,0<b n)
    (P : ℕ→ℝ) (hP : ∀n,0≤P n) {L : ℝ}
    (hmass : Tendsto (fun n=>P n*(∫x in D.region,(w n x)^(b n))) atTop (𝓝 L))
    {ν : ProbabilityMeasure (closure D.region)}
    (hweak : Tendsto (fun n=>domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n))
      atTop (𝓝 ν)) :
    Tendsto (fun n=>Real.toNNReal (P n) • domainPowerClosureFinite D (w n) (hw n) (b n) (hb n))
      atTop (𝓝 (Real.toNNReal L • ν.toFiniteMeasure)) := by
  have hs := continuous_real_toNNReal.continuousAt.tendsto.comp hmass
  have hf := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hweak
  have ht := hs.smul hf
  convert ht using 1
  funext n
  dsimp only [Function.comp_def]
  rw [domainPowerClosureFinite_eq_mass_smul D (hw n) (hpos n) (hb n),smul_smul,
    Real.toNNReal_mul (hP n)]

theorem scaled_probability_atomic {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (F : Finset X) {L : ℝ} (hL : 0≤L)
    (hν : (ν : Measure X)=∑a∈F,(ν : Measure X) {a} • Measure.dirac a) :
    ((Real.toNNReal L • ν.toFiniteMeasure : FiniteMeasure X) : Measure X)=
      ∑a∈F,ENNReal.ofReal (L*(ν : Measure X).real {a}) • Measure.dirac a := by
  classical
  change ENNReal.ofReal L • (ν : Measure X)=_
  conv_lhs => rw [hν]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_smul,ENNReal.ofReal_mul hL,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Both actual power probabilities have a common finite support, with each
of their separate atom masses at least the sharp threshold. -/
theorem actual_common_atomic_probabilities (D : Domain)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {L : ℝ} (hL : 0<L)
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n)) atTop (𝓝 L))
    {νv νu : ProbabilityMeasure (closure D.region)}
    (hv : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n])) atTop (𝓝 νv))
    (hu : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n])) atTop (𝓝 νu)) :
    ∃ F : Finset (closure D.region), F.Nonempty ∧
      (νu : Measure (closure D.region)).support=(F : Set (closure D.region)) ∧
      (νv : Measure (closure D.region)).support=(F : Set (closure D.region)) ∧
      (∀a∈F,8*Real.pi*Real.exp 1/L≤(νu : Measure (closure D.region)).real {a} ∧
        8*Real.pi*Real.exp 1/L≤(νv : Measure (closure D.region)).real {a}) ∧
      (νu : Measure (closure D.region))=∑a∈F,(νu : Measure (closure D.region)) {a} • Measure.dirac a ∧
      (νv : Measure (closure D.region))=∑a∈F,(νv : Measure (closure D.region)) {a} • Measure.dirac a ∧
      (∑a∈F,(νu : Measure (closure D.region)).real {a})=1 ∧
      (∑a∈F,(νv : Measure (closure D.region)).real {a})=1 ∧
      (F.card : ℝ)*(8*Real.pi*Real.exp 1/L)≤1 := by
  have hEt' : Tendsto (fun n=>(2*q n*p n/(q n+p n))*solutionEnergy (Z n).exchange)
      atTop (𝓝 L) := by
    convert hEt using 1
    funext n
    rw [LeastEnergy.solutionEnergy_exchange]
    congr 1; ring
  exact common_atomic_support νu νv (by positivity)
    (fun a ha=>subthreshold_not_in_output_support D p q hp hq hpt hqt Z hL hEt hv hu a ha)
    (fun a ha=>subthreshold_not_in_output_support D q p hq hp hqt hpt
      (fun n=>(Z n).exchange) hL hEt' hu hv a ha)

end PlanarArxiv.Concentration
