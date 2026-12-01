import LinearHigherWitnessOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem graphW12Witness_atExponent {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} {p : ℝ≥0∞} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : WitnessAtExponent p w) :
    WitnessAtExponent p (graphW12Witness hΩ hχ hc w) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hm := euclideanGraphLift_restrict_measurePreserving hχ1 hΩ.measurableSet
  obtain ⟨K,hK⟩ := graph_deriv_bounded hχ hc
  have hdχ : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  have hcoef : Continuous (fun x : E => deriv χ (x 0)) :=
    hdχ.continuous.comp (by fun_prop)
  refine ⟨hw.1.comp_measurePreserving hm,?_⟩
  intro i
  have hg0 := (hw.2 0).comp_measurePreserving hm
  have hg1 := (hw.2 1).comp_measurePreserving hm
  have hmul := bounded_multiplier_memLp_any hcoef.aestronglyMeasurable
    (Eventually.of_forall fun x => hK (x 0)) hg1
  fin_cases i
  · change MemLp (fun x => w.weakGrad (euclideanGraphLift χ x) 0 +
      deriv χ (x 0)*w.weakGrad (euclideanGraphLift χ x) 1) p
      (volume.restrict (euclideanGraphLift χ ⁻¹' Ω))
    exact hg0.add hmul
  · exact hg1

/-- The genuine finite-C2 graph pullback preserves higher integrability
of both weak derivative orders by its explicit H2 chain rule. -/
theorem graphW12Witness_secondAtExponent {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} {p : ℝ≥0∞} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : SecondWitnessAtExponent p w) :
    SecondWitnessAtExponent p (graphW12Witness hΩ hχ hc w) := by
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ).continuous
  obtain ⟨wd0,hd0⟩ := hw.2 0
  obtain ⟨wd1,hd1⟩ := hw.2 1
  let v0 := graphW12Witness hΩ hχ hc wd0
  let v1 := graphW12Witness hΩ hχ hc wd1
  have hv0 : WitnessAtExponent p v0 := graphW12Witness_atExponent hΩ hχ hc wd0 hd0
  have hv1 : WitnessAtExponent p v1 := graphW12Witness_atExponent hΩ hχ hc wd1 hd1
  refine ⟨graphW12Witness_atExponent hΩ hχ hc w hw.1,?_⟩
  intro i
  fin_cases i
  · let vm := coordinateCompactC1MultiplyWitness hS v1 hχ.deriv' hc.deriv 0
    exact ⟨v0.add vm,witnessAtExponent_add v0 vm hv0
      (coordinateCompactC1MultiplyWitness_atExponent hS v1 hv1 hχ.deriv' hc.deriv 0)⟩
  · exact ⟨v1,hv1⟩

theorem memWkp_two_graph_pullback {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hw : SecondWitnessAtExponent p w) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 p
      (u ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω) :=
  secondWitnessAtExponent_memWkp hp
    (hΩ.preimage (euclideanGraphLift_contDiff hχ).continuous)
    (graphW12Witness hΩ hχ hc w) (graphW12Witness_secondAtExponent hΩ hχ hc w hw)

end RadialPower.ProjectedLinear
