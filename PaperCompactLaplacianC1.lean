import PaperC2HarmonicLiftC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.BoundaryRegularity
local notation "E" => PlanarPDE.Plane
local notation "Δ" => Laplacian.laplacian

/-- The source of a classical function harmonic off an interior compact set
has a genuinely continuous zero extension to the original closed domain. -/
theorem compact_laplacian_source_continuous (D : PlanarPDE.Domain)
    {u : E → ℝ} (hi : ∀ x ∈ D.region, ContDiffAt ℝ 2 u x)
    {K : Set E} (hK : IsCompact K) (hKD : K ⊆ D.region)
    (hh : ∀ x ∈ D.region, x ∉ K → Δ u x = 0) :
    ContinuousOn (D.region.indicator (fun x => -Δ u x)) (closure D.region) := by
  intro x hx
  by_cases hxi : x ∈ D.region
  · have he : D.region.indicator (fun x => -Δ u x) =ᶠ[𝓝 x] (fun x => -Δ u x) := by
      filter_upwards [D.isOpen.mem_nhds hxi] with y hy
      exact indicator_of_mem hy _
    exact ((hi x hxi).continuousAt_laplacian.neg.congr_of_eventuallyEq he).continuousWithinAt
  · have hxK : x ∉ K := fun h => hxi (hKD h)
    have he : D.region.indicator (fun x => -Δ u x) =ᶠ[𝓝 x] (0 : E → ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hyD : y ∈ D.region
      · simp only [indicator_of_mem hyD, hh y hyD hy, neg_zero, Pi.zero_apply]
      · exact indicator_of_notMem hyD _
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt

/-- A zero-trace classical function harmonic away from an interior compact
set is C1 on the literal closure of the original C2 domain. Finite energy
and the weak equation are conclusions, not additional hypotheses. -/
theorem compact_laplacian_closed_C1 (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {u : E → ℝ} (hc : ContinuousOn u (closure D.region))
    (hz : EqOn u 0 (frontier D.region))
    (hi : ∀ x ∈ D.region, ContDiffAt ℝ 2 u x)
    {K : Set E} (hK : IsCompact K) (hKD : K ⊆ D.region)
    (hh : ∀ x ∈ D.region, x ∉ K → Δ u x = 0) :
    ContDiffOn ℝ 1 u (closure D.region) := by
  let f : E → ℝ := D.region.indicator (fun x => -Δ u x)
  have hf : ContinuousOn f (closure D.region) :=
    compact_laplacian_source_continuous D hi hK hKD hh
  have hw := signed_C2_isH01Poisson D hg hc hz hi hf
    (fun x hx => (indicator_of_mem hx (fun x => -Δ u x)).symm)
  exact rough_poisson_closed_C1 D.isOpen hg
    (ClassicalH01.continuous_closed_memLp D hf 2)
    (ClassicalH01.continuous_closed_memLp D hf 4) hw hc hi

end PlanarArxiv.BoundaryRegularity
