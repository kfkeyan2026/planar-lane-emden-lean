import ReducedActualBackgroundOperatorErrorIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedActualBackgroundCurveErrorIntegrated
import ReducedCurveErrorOperator
import PaperReducedCanonicalLeadingForceJetIntegrated
import PaperReducedCanonicalBackgroundForceErrorIntegrated
import PaperReducedProjectionSpecIdentity
import PaperTransportProjectionFamilySupply

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectionCell LinearInverse ReducedC1
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual given projection family inherits the normalized circle
error from genuine harmonic representatives by Dirichlet uniqueness on
the whole closed domain and a real parameter/spatial circle germ. The
given representatives need no assumed harmonic-tail trace. -/
theorem actual_background_force_operator_error {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
    ∀z:(Fin N→E)→Fin N→ℝ×ℝ,∀ξ∈K,DifferentiableAt ℝ z ξ→
    (∀ᶠβ in 𝓝 ξ,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β)=0)→
    ∀RU RV:(Fin N→E)→Fin N→E→ℝ,
    (∀ᶠβ in 𝓝 ξ,ActualProjectionSpec hΩ hb hgraph p κ hp hq β (z β) (RU β) (RV β))→
    ∀i:Fin N,∀θ:ℝ,
    let B:(Fin N→E)×ℝ→ForceCircleJet:=fun w=>actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ)
      (fun β y=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq β (z β) (RU β) j y)
      (fun β y=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq β (z β) (RV β) j y) w.1 w.2
    let L:(Fin N→E)×ℝ→ForceCircleJet:=fun w=>canonicalLeadingForceCircleJet hΩ hb hgraph ρ
      (canonicalOuterCoefficientU κ) (canonicalOuterCoefficientV κ) i w.1 w.2
    let δ:=C*((1+Real.log p)/p+(Real.exp (-(p*concentrationRate κ)))^(m-2))
    ContDiffAt ℝ 1 B (ξ,θ) →
      ‖p • B (ξ,θ)-L (ξ,θ)‖≤δ ∧
      ‖p • movingParameterDerivative B (ξ,θ)-movingParameterDerivative L (ξ,θ)‖≤δ := by
  classical
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P,C,hP,hC,herror⟩ := actual_background_force_curve_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hsub hinside hsep
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hz hnear RU RV hspec i θ B L δ hB
  have hδ:0≤δ := by
    dsimp [δ]
    have hl:0≤Real.log p:=Real.log_nonneg hp.le
    positivity
  have hL:ContDiffAt ℝ 1 L (ξ,θ) :=
    (canonicalLeadingForceCircleJet_parameter_jets hΩ hb hgraph hholder hα₀ hα₀1 hρ
      (canonicalOuterCoefficientU κ) (canonicalOuterCoefficientV κ) hinside hsep i).1 ξ hξ θ
  have hcurves (v:Fin N→E) (hv:‖v‖≤1) :
      let H:=fun t:ℝ=>p • B (ξ+t • v,θ)-L (ξ+t • v,θ)
      HasDerivAt H (deriv H 0) 0 ∧ ‖H 0‖+‖deriv H 0‖≤δ :=
    herror p κ hpP hκ hp hq z ξ hξ hz hnear RU RV hspec v hv i θ
  constructor
  · have hh:=(hcurves 0 (by simp)).2
    have hn:=norm_nonneg (deriv (fun t:ℝ=>p • B (ξ+t • (0:Fin N→E),θ)-L (ξ+t • (0:Fin N→E),θ)) 0)
    simp only [zero_smul,add_zero] at hh
    linarith only [hh,hn]
  · apply moving_operator_error_of_unit_curves B L ξ θ p δ hδ hB hL
    intro v hv
    have hh:=hcurves v hv
    refine ⟨_,hh.1,?_⟩
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh.2

end PlanarArxiv.Construction
