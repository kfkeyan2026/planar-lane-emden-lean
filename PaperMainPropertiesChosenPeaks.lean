import MainPropertiesChosenPeaks
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import IndividualPeaksOriginalStatement
import PaperIndividualPeaksActualPhysicalPeaks
import PaperRefinedCoreBounds
import PaperUniqueReducedZeroOriginalFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge IndividualPeaks
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Every center of any given actual family has the two genuine physical
peaks, with the same original scale, position errors and full Hessian estimates.
No correction family or center is reselected. -/
theorem main_properties_chosen_peaks {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η C₀ Cforce:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hC₀:0 < C₀) :
    ∃ρs P C Ch:ℝ,0<ρs ∧ρs≤ρ/2 ∧0<P ∧0<C ∧0<Ch ∧∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η C₀ Cforce p χ K,
      ∀κ:Icc k₀ k₁,∀ξ:K,ActualIndividualPeakBounds (A.d (κ,ξ)) (A.a (κ,ξ)) ρs C Ch := by
  obtain ⟨ρs,P,C,Ch,hρs,hρsρ,hP,hC,hCh,hPeaks⟩:=actual_physical_individual_peaks
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀
  refine ⟨ρs,P,C,Ch,hρs,hρsρ,hP,hC,hCh,?_⟩
  intro p hp A κ ξ
  exact hPeaks (A.d (κ,ξ)) (by simpa only [A.hdp] using hp) (A.a (κ,ξ))

end PlanarArxiv.Construction
