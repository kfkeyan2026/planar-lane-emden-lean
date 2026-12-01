import PaperActualKernelRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual projected system with C1 additive forcing has the genuine
interior C2 equations needed for rescaling. The unknowns are only continuous
weak solutions in the assumptions, and all potentials are literal ones. -/
theorem actual_projected_C1_data_classical {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ:ℝ) (hp:1<p) (hq:1<κ*p) (hp2:2<p) (hq2:2<κ*p)
    (ξ:Fin N→E) (z:Fin N→ℝ×ℝ) (RU RV:Fin N→E→ℝ)
    (hspec:ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠr in 𝓝 (0:ℝ),χ r=1)
    (c:Fin N×Fin 2→ℝ) {u v f g:E→ℝ}
    (hf:ContDiffOn ℝ 1 f Ω) (hg:ContDiffOn ℝ 1 g Ω)
    (hfc:ContinuousOn f (closure Ω)) (hgc:ContinuousOn g (closure Ω))
    (hu:IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
      (f x+matchedMultiplierSource χ p κ ξ z c x)) u)
    (hv:IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
      (g x+matchedMultiplierSource χ p κ ξ z c x)) v)
    (huc:ContinuousOn u (closure Ω)) (hvc:ContinuousOn v (closure Ω)) :
    ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 2 v Ω ∧
    ∀x∈Ω,-Laplacian.laplacian u x=projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
      (f x+matchedMultiplierSource χ p κ ξ z c x) ∧
      -Laplacian.laplacian v x=projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
      (g x+matchedMultiplierSource χ p κ ξ z c x) := by
  have h := actual_projected_system_classical hΩ hb hgraph p κ hp hq hp2 hq2
    ξ z RU RV hspec hχ hnear c hfc hgc hf hg hu hv huc hvc
  exact h.2.2.2.2

end PlanarArxiv.Construction
