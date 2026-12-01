import LinearRigidHigherExponent
import LinearHigherWitnessRestriction
import SignedGreenClassicalWitness
import ProjectionClassicalUniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem continuousOn_closure_memLp_any {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : E → ℝ}
    (hf : ContinuousOn f (closure Ω)) (p : ℝ≥0∞) : MemLp f p (volume.restrict Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩ.measurableSet) C
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => hC x (subset_closure hx))

/-- Actual compact-closure C1 regularity gives all finite first-order
integrability for any specified weak witness, not just a chosen gradient. -/
theorem witnessAtExponent_of_closedC1 {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hunique : UniqueDiffOn ℝ (closure Ω))
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u (closure Ω))
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (p : ℝ≥0∞) : WitnessAtExponent p w := by
  let v := SignedGreen.closedClassicalWitness hΩ hb hunique hu
  apply witnessAtExponent_of_same_function hΩ w v
  refine ⟨continuousOn_closure_memLp_any hΩ hb hu.continuousOn p,?_⟩
  intro i
  have hi := continuousOn_closure_memLp_any hΩ hb
    ((hu.continuousOn_fderivWithin hunique (by norm_num)).clm_apply
      (continuousOn_const : ContinuousOn (fun _ : E => EuclideanSpace.single i (1:ℝ)) (closure Ω))) p
  apply hi.ae_eq
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  change fderivWithin ℝ u (closure Ω) x (EuclideanSpace.single i 1) =
    fderiv ℝ u x (EuclideanSpace.single i 1)
  rw [fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]

theorem witnessAtExponent_of_finite_C4_closedC1 {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u (closure Ω))
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (p : ℝ≥0∞) : WitnessAtExponent p w :=
  witnessAtExponent_of_closedC1 hΩ hb (finite_C4_uniqueDiffOn_closure hΩ hb hgraph) hu w p

/-- The actual graph pullback witness in a localized PDE inherits higher
first integrability from the original closed C1 solution, by weak uniqueness. -/
theorem graphWitness_atExponent_of_closedC1 {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hunique : UniqueDiffOn ℝ (closure Ω))
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u (closure Ω))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wu : DeGiorgi.MemW1pWitness 2 (u ∘ euclideanGraphLift χ) (euclideanGraphLift χ ⁻¹' Ω))
    (p : ℝ≥0∞) : WitnessAtExponent p wu := by
  apply witnessAtExponent_of_same_function
    (hΩ.preimage (euclideanGraphLift_contDiff hχ).continuous) wu (graphW12Witness hΩ hχ hc w)
  exact graphW12Witness_atExponent hΩ hχ hc w (witnessAtExponent_of_closedC1 hΩ hb hunique hu w p)

/-- The same assertion for the actual rigid plus graph coordinates used by
the finite C4 boundary atlas. No regularity of a substituted solution is assumed. -/
theorem orientedGraphWitness_atExponent_of_closedC1
    (e : E ≃ₗᵢ[ℝ] E) (a : E) {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hunique : UniqueDiffOn ℝ (closure Ω))
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u (closure Ω))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wu : DeGiorgi.MemW1pWitness 2
      (u ∘ orientedGraphChart e a (hχ.of_le (by norm_num)))
      (orientedGraphChart e a (hχ.of_le (by norm_num)) ⁻¹' Ω))
    (p : ℝ≥0∞) : WitnessAtExponent p wu := by
  let hS := hΩ.preimage (Rigid.chart e a).continuous
  let wr := Rigid.pullbackWitness e a w
  have hr : WitnessAtExponent p wr :=
    rigidPullbackWitness_atExponent e a w (witnessAtExponent_of_closedC1 hΩ hb hunique hu w p)
  apply witnessAtExponent_of_same_function
    (hΩ.preimage (orientedGraphChart e a (hχ.of_le (by norm_num))).continuous) wu
    (graphW12Witness hS hχ hc wr)
  exact graphW12Witness_atExponent hS hχ hc wr hr

end RadialPower.ProjectedLinear
