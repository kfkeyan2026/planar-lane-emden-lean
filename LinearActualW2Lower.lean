import LinearInteriorRoughH2
import LinearSobolevCompactCover
import LinearSecondWeakExponent
import LinearActualSourceLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory Function
open scoped Topology BigOperators ENNReal
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionBoundaryGeometry ProjectionBoundaryRegularity
  ProjectionBoundaryRegularity.ClassicalBridge
  DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine global H2 is derived from the original weak Dirichlet problem:
actual interior/boundary Hessians return to physical coordinates and glue. -/
theorem finite_C4_poisson_global_H2 {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hu : ProjectionWeak.IsH01Poisson Ω f u) : MemW2 u Ω := by
  apply MemW2.of_local_on_compact_closure hΩ hb.isCompact_closure
  intro x hx
  obtain ⟨U, hU, hxU, hreg⟩ := finite_C4_physical_H2_patch_at hΩ hgraph hx
  exact ⟨U, hU, hxU, hreg f u hf hu⟩

/-- Same actual weak solution, with genuine second weak derivatives at all
exponents from one through two; no Hessian integrability is input. -/
theorem finite_C4_poisson_global_W2_lower {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hu : ProjectionWeak.IsH01Poisson Ω f u)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq2 : q ≤ 2) : MemWkp 2 q u Ω := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨w, hw⟩ := finite_C4_poisson_global_H2 hΩ hb hgraph hf hu
  exact second_weak_derivatives_lower_exponent hΩ w hw hq hq2

namespace ActualLinearBackground
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}

/-- Both members of the same actual projected coupled solution have their
true physical Hessians in L2, obtained from their full literal PDE sources. -/
theorem solution_memW2
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    {f g u v : E → ℝ} {c : Fin N × Fin 2 → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hs : d.Solution χ f g u v c) : MemW2 u Ω ∧ MemW2 v Ω := by
  obtain ⟨hF, hG⟩ := d.solution_sources_memLp hχ hnear hf hg hs 2
  exact ⟨finite_C4_poisson_global_H2 hΩ hb hgraph hF hs.hPu,
    finite_C4_poisson_global_H2 hΩ hb hgraph hG hs.hPv⟩

/-- Actual continuous forcing yields W2,r for every 1<r≤2 for the identical
u/v/c already returned by the uniform bounded inverse. -/
theorem solution_memWkp_lower_exponent
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    {f g u v : E → ℝ} {c : Fin N × Fin 2 → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hs : d.Solution χ f g u v c) {r : ℝ} (hr : 1 < r) (hr2 : r ≤ 2) :
    MemWkp 2 (ENNReal.ofReal r) u Ω ∧ MemWkp 2 (ENNReal.ofReal r) v Ω := by
  obtain ⟨hF, hG⟩ := d.solution_sources_memLp hχ hnear hf hg hs 2
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa using ENNReal.ofReal_le_ofReal hr.le
  have hq2 : ENNReal.ofReal r ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hr2
  exact ⟨finite_C4_poisson_global_W2_lower hΩ hb hgraph hF hs.hPu hq hq2,
    finite_C4_poisson_global_W2_lower hΩ hb hgraph hG hs.hPv hq hq2⟩

end ActualLinearBackground
end RadialPower.LinearInverse
