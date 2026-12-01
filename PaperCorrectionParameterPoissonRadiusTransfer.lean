import CorrectionParameterPoissonRadiusTransfer
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperCorrectionBackgroundIdentityTransfer
import PaperCorrectionActualFamilyParameterPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual ordinary parameter Poisson system is unchanged when the
background is identified on the closed domain. All derivative functions
are retained literally; neither a new derivative nor a larger-radius
error estimate is postulated. -/
theorem ordinary_parameter_poisson_transfer_background {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ m ρ₁ H₁ Cg₁ Cr₁ ρ₂ H₂ Cg₂ Cr₂ η C : ℝ}
    {K₁ K₂ : Set (Fin N → E)} {χ : ℝ → ℝ}
    (d₁ : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ₁ H₁ Cg₁ Cr₁ m K₁)
    (d₂ : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ₂ H₂ Cg₂ Cr₂ m K₂)
    (hp : d₁.p=d₂.p) (hk : d₁.κ=d₂.κ) (hx : d₁.ξ=d₂.ξ) (hz : d₁.z=d₂.z)
    (hU : EqOn d₁.sumU d₂.sumU (closure Ω)) (hV : EqOn d₁.sumV d₂.sumV (closure Ω))
    (a₁ : ActualNonlinearCorrection d₁ χ η C) (a₂ : ActualNonlinearCorrection d₂ χ η C)
    (hφ : a₁.φ=a₂.φ) (hψ : a₁.ψ=a₂.ψ) (hc : a₁.c=a₂.c)
    (du dv dU dV dsU dsV : E → ℝ) (DQ : Fin N × Fin 2 → E → ℝ)
    (dc : Fin N × Fin 2 → ℝ)
    (hPu : IsH01Poisson Ω
      (fun x => d₁.p*(max (d₁.sumV x+a₁.ψ x) 0)^(d₁.p-1)*(dv x+dV x)+
        ∑ i,dc i*d₁.testingWeight χ i x+∑ i,a₁.c i*DQ i x-dsU x) du)
    (hPv : IsH01Poisson Ω
      (fun x => (d₁.κ*d₁.p)*(max (d₁.sumU x+a₁.φ x) 0)^(d₁.κ*d₁.p-1)*(du x+dU x)+
        ∑ i,dc i*d₁.testingWeight χ i x+∑ i,a₁.c i*DQ i x-dsV x) dv) :
    IsH01Poisson Ω
      (fun x => d₂.p*(max (d₂.sumV x+a₂.ψ x) 0)^(d₂.p-1)*(dv x+dV x)+
        ∑ i,dc i*d₂.testingWeight χ i x+∑ i,a₂.c i*DQ i x-dsU x) du ∧
    IsH01Poisson Ω
      (fun x => (d₂.κ*d₂.p)*(max (d₂.sumU x+a₂.φ x) 0)^(d₂.κ*d₂.p-1)*(du x+dU x)+
        ∑ i,dc i*d₂.testingWeight χ i x+∑ i,a₂.c i*DQ i x-dsV x) dv := by
  have hQ (i : Fin N × Fin 2) (x : E) :
      d₁.testingWeight χ i x=d₂.testingWeight χ i x :=
    testingWeight_transfer_background hp hk hx hz χ i x
  constructor
  · apply isH01Poisson_source_congr hΩ hPu
    intro x hxΩ
    dsimp only
    rw [hp,hV (subset_closure hxΩ),hψ,hc]
    simp only [hQ]
  · apply isH01Poisson_source_congr hΩ hPv
    intro x hxΩ
    dsimp only
    rw [hp,hk,hU (subset_closure hxΩ),hφ,hc]
    simp only [hQ]

end PlanarArxiv.Construction
