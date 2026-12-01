import RefinedActualWeightedForceComparison
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import RefinedActualForceFluxComparison
import PaperRefinedWeightedCircleBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ProjectionCell ReducedC1
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For the same actual matched coefficients, the true scaled nonlinear
force and the true weighted Green stress have separate value and full
Frechet-derivative errors. All leading coefficient and Green jet bounds
are supplied internally before the actual fields are chosen. -/
theorem uniform_actual_weighted_force_C0_C1_comparison {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm : 2 < m) (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P B:ℝ,1<P ∧ 0<B ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
    ∀z:(Fin N→E)→Fin N→ℝ×ℝ,∀ξ∈K,
    (∀ᶠ y in 𝓝 ξ,‖z y-leadingConfiguration κ (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) y‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) y (z y)=0) →
    ∀U V:(Fin N→E)→E→ℝ,∀i:Fin N,∀δ₀ δ₁:ℝ,
      0≤δ₀→0≤δ₁→δ₀≤1→δ₁≤1→
    let α:=fun y j=>exactOuterAlpha p κ (z y j).1 (z y j).2 hp hq
    let β:=fun y j=>exactOuterBeta p κ (z y j).1 (z y j).2 hp hq
    let F:=fun w:(Fin N→E)×ℝ=>actualForceCircleJet (fun y:Fin N→E=>y i) (3*ρ) U V w.1 w.2
    let L:=fun w:(Fin N→E)×ℝ=>weightedForceCircleJet hΩ hb hg ρ α β i w.1 w.2
    (∀θ,ContDiffAt ℝ 1 F (ξ,θ)) →
    (∀θ,‖p • F (ξ,θ)-L (ξ,θ)‖≤δ₀ ∧
      ‖p • movingParameterDerivative F (ξ,θ)-movingParameterDerivative L (ξ,θ)‖≤δ₁) →
    let Q:=fun y=>nonlinearForce p (κ*p) (U y) (V y) (y i) (3*ρ)
    let S:=fun y=>circleStressFlux (y i) (3*ρ)
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg y (α y)))
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg y (β y)))
    ContDiffAt ℝ 1 Q ξ ∧ ContDiffAt ℝ 1 S ξ ∧
      ‖p^2 • Q ξ-S ξ‖≤12*Real.pi*(3*ρ)*(B+2)*δ₀+
        2*Real.pi*(3*ρ)*(Real.exp (-(p*concentrationRate κ)))^(m-2) ∧
      ‖p^2 • fderiv ℝ Q ξ-fderiv ℝ S ξ‖≤24*Real.pi*(3*ρ)*(B+2)*(δ₀+δ₁)+
        2*Real.pi*(3*ρ)*(Real.exp (-(p*concentrationRate κ)))^(m-2) := by
  obtain ⟨P₀,B,hP₀,hB,hleading⟩ := uniform_actual_weighted_circle_first_jet
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hρ hK hsub hinside hsep
  obtain ⟨P₁,_hP₁,hcompare⟩ := actual_force_flux_C0_C1_comparison
    (X:=Fin N→E) (k₁:=k₁) (a:=m-2) hk₀ hB.le (by linarith)
  refine ⟨max P₀ P₁,B,hP₀.trans_le (le_max_left _ _),hB,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear U V i δ₀ δ₁ hδ₀ hδ₁ hδ₀1 hδ₁1 α β F L hF herr Q S
  have hp₀:P₀≤p := (le_max_left _ _).trans hpP
  have hp₁:P₁≤p := (le_max_right _ _).trans hpP
  have hlead θ := hleading p κ hp₀ hκ hp hq z ξ hξ hnear i θ
  have hbound θ : ‖L (ξ,θ)‖≤B ∧ ‖movingParameterDerivative L (ξ,θ)‖≤B := by
    have hh : ‖L (ξ,θ)‖+‖movingParameterDerivative L (ξ,θ)‖≤B := (hlead θ).2
    constructor <;> linarith [norm_nonneg (L (ξ,θ)),norm_nonneg (movingParameterDerivative L (ξ,θ))]
  exact hcompare p κ hp₁ hκ (3*ρ) δ₀ δ₁ (by positivity) hδ₀ hδ₁ hδ₀1 hδ₁1
    (fun y:Fin N→E=>y i) U V L ξ hF (fun θ=>(hlead θ).1) hbound herr

end PlanarArxiv.Construction
