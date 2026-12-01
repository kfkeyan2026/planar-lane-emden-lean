import PaperActualLinearBackground

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators ENNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
namespace ActualLinearBackground
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}

def sourceU (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ → ℝ) (f v : E → ℝ) (c : Fin N × Fin 2 → ℝ) : E → ℝ :=
  fun x => d.potentialU x * v x + (f x + ∑ i, c i * d.testingWeight χ i x)

def sourceV (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ → ℝ) (g u : E → ℝ) (c : Fin N × Fin 2 → ℝ) : E → ℝ :=
  fun x => d.potentialV x * u x + (g x + ∑ i, c i * d.testingWeight χ i x)

/-- The full two actual right-hand sides are continuous, including the exact
same projected potentials, unknowns and multipliers. -/
theorem solution_sources_continuous
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    {f g u v : E → ℝ} {c : Fin N × Fin 2 → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hs : d.Solution χ f g u v c) :
    ContinuousOn (d.sourceU χ f v c) (closure Ω) ∧
      ContinuousOn (d.sourceV χ g u c) (closure Ω) := by
  have hcU : ContinuousOn (fun x => ∑ j, matchedProjectionU hΩ hb hgraph
      d.p d.κ d.hp d.hq d.ξ d.z d.RU j x) (closure Ω) :=
    continuousOn_finsetSum _ (fun j _ => (d.hspec j).2.2.1.continuousOn)
  have hcV : ContinuousOn (fun x => ∑ j, matchedProjectionV hΩ hb hgraph
      d.p d.κ d.hp d.hq d.ξ d.z d.RV j x) (closure Ω) :=
    continuousOn_finsetSum _ (fun j _ => (d.hspec j).2.2.2.1.continuousOn)
  have ha : ContinuousOn d.potentialU (closure Ω) :=
    (hcV.rpow_const (fun _ _ => Or.inr (by linarith [d.hp]))).const_mul d.p
  have hb' : ContinuousOn d.potentialV (closure Ω) :=
    (hcU.rpow_const (fun _ _ => Or.inr (by linarith [d.hq]))).const_mul (d.κ * d.p)
  have hQ : ContinuousOn (fun x => ∑ i, c i * d.testingWeight χ i x) (closure Ω) := by
    apply continuousOn_finsetSum
    intro i _
    exact ((translationTestingWeight_contDiff hχ hnear _ _ _).continuous.continuousOn).const_mul (c i)
  exact ⟨(ha.mul hs.hv).add (hf.add hQ), (hb'.mul hs.hu).add (hg.add hQ)⟩

/-- Compactness of the actual original closure gives genuine Lp membership
of both full PDE sources for every finite exponent. -/
theorem solution_sources_memLp
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    {f g u v : E → ℝ} {c : Fin N × Fin 2 → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hs : d.Solution χ f g u v c) (q : ℝ≥0∞) :
    MemLp (d.sourceU χ f v c) q (volume.restrict Ω) ∧
      MemLp (d.sourceV χ g u c) q (volume.restrict Ω) := by
  obtain ⟨hF, hG⟩ := d.solution_sources_continuous hχ hnear hf hg hs
  have hLp {F : E → ℝ} (hF : ContinuousOn F (closure Ω)) :
      MemLp F q (volume.restrict Ω) := by
    let : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.mpr (hb.measure_lt_top.ne)
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hF
    apply MemLp.of_bound ((hF.aestronglyMeasurable_of_isCompact hb.isCompact_closure
      isClosed_closure.measurableSet).mono_measure
        (Measure.restrict_mono_set volume subset_closure)) C
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact hC x (subset_closure hx)
  exact ⟨hLp hF, hLp hG⟩

end ActualLinearBackground
end PlanarArxiv.Construction
