import LinearDirichletC1Stability
import SharpEquationBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction BigOperators

namespace RadialPower.SharpSchauder
open ProjectedLinear SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Supremum-continuous source families have pointwise continuous genuine
first jets of the same weak Dirichlet solutions, including boundary points. -/
theorem closed_poisson_first_jet_continuous {X : Type*} [TopologicalSpace X]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (F : X → closure Ω →ᵇ ℝ) (u : X → E → ℝ)
    (hF : Continuous F)
    (hP : ∀ t, IsH01Poisson Ω (closedDatumExtension (F t)) (u t))
    (hu : ∀ t, ContinuousOn (u t) (closure Ω))
    {x : E} (hx : x ∈ closure Ω) :
    Continuous (fun t => iteratedFDerivWithin ℝ 1 (u t) (closure Ω) x) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  obtain ⟨_, hbound⟩ := closed_dirichlet_family_C1_continuousAt hΩ hb hgraph F u hP hu
    (hF.continuousAt (x := t₀))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hbound ε hε] with t ht
  rw [dist_iteratedFDerivWithin_one (u t) (u t₀)
    (finite_C4_uniqueDiffOn_closure hΩ hb hgraph x hx)
    (finite_C4_uniqueDiffOn_closure hΩ hb hgraph x hx), dist_eq_norm]
  exact (le_add_of_nonneg_left (abs_nonneg (u t x - u t₀ x))).trans_lt (ht x hx)

/-- For the actual coupled equation, all coefficient terms in the Poisson
source depend continuously on the closed data and solution. -/
theorem closed_coupled_first_jets_continuous {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Fintype ι] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (a b : E → ℝ) (q : ι → E → ℝ)
    (ha : ContinuousOn a (closure Ω)) (hbc : ContinuousOn b (closure Ω))
    (hq : ∀ i, ContinuousOn (q i) (closure Ω))
    (F U : X → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (c r : X → ι → ℝ) (hF : Continuous F) (hU : Continuous U) (hc : Continuous c)
    (hs : ∀ t, ContinuousPrescribedCoupledSolution Ω a b q
      (closedDatumExtension (F t).1) (closedDatumExtension (F t).2)
      (closedDatumExtension (U t).1) (closedDatumExtension (U t).2) (c t) (r t))
    {x : E} (hx : x ∈ closure Ω) :
    Continuous (fun t => iteratedFDerivWithin ℝ 1
      (closedDatumExtension (U t).1) (closure Ω) x) ∧
    Continuous (fun t => iteratedFDerivWithin ℝ 1
      (closedDatumExtension (U t).2) (closure Ω) x) := by
  let A := closedContinuousDatum hb a ha
  let B := closedContinuousDatum hb b hbc
  let Q := finiteClosedSource (fun i => closedContinuousDatum hb (q i) (hq i))
  let D₁ := fun t => A * (U t).2 + ((F t).1 + Q (c t))
  let D₂ := fun t => B * (U t).1 + ((F t).2 + Q (c t))
  have hD₁ : Continuous D₁ := by
    exact (continuous_const.mul hU.snd).add (hF.fst.add (Q.continuous.comp hc))
  have hD₂ : Continuous D₂ := by
    exact (continuous_const.mul hU.fst).add (hF.snd.add (Q.continuous.comp hc))
  have hP₁ (t : X) : IsH01Poisson Ω (closedDatumExtension (D₁ t))
      (closedDatumExtension (U t).1) := by
    apply isH01Poisson_source_congr hΩ (hs t).hPu
    intro y hy
    simp only [closedDatumExtension_apply _ y (subset_closure hy), D₁,
      BoundedContinuousFunction.add_apply, BoundedContinuousFunction.mul_apply,
      A, closedContinuousDatum_apply, Q, finiteClosedSource_apply,
      BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
  have hP₂ (t : X) : IsH01Poisson Ω (closedDatumExtension (D₂ t))
      (closedDatumExtension (U t).2) := by
    apply isH01Poisson_source_congr hΩ (hs t).hPv
    intro y hy
    simp only [closedDatumExtension_apply _ y (subset_closure hy), D₂,
      BoundedContinuousFunction.add_apply, BoundedContinuousFunction.mul_apply,
      B, closedContinuousDatum_apply, Q, finiteClosedSource_apply,
      BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
  exact ⟨closed_poisson_first_jet_continuous hΩ hb hgraph D₁ _ hD₁ hP₁
      (fun t => (hs t).hu) hx,
    closed_poisson_first_jet_continuous hΩ hb hgraph D₂ _ hD₂ hP₂
      (fun t => (hs t).hv) hx⟩

end RadialPower.SharpSchauder
