import ReducedC1ForceConfigurationEndpointIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedC1ActualForceDifferentialErrorIntegrated
import ReducedC1FullJetErrorSupply
import ReducedC1UniformJetBudget
import ReducedC1NormalizedConfigurationRate
import PaperReducedCanonicalLeadingForceBoundsIntegrated

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Metric
open scoped ContDiff Topology
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The complete configuration C1 error follows from genuine full circle
jets and the previously established C0 estimate for the same force. All
canonical leading bounds, normalization, and rate absorption are internal.
The remaining circle-jet inputs are explicit PDE estimates, not assumptions
about derivatives of the reduced force. -/
theorem nonlinearForce_configuration_C1_from_full_jets {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ k₀ k₁ m η C₀ A:ℝ}
    (hρ:0<ρ) (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hη:0<η)
    (hC₀:0≤C₀) (hA:0≤A) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
    ∀u v:(Fin N→E)→E→ℝ,
    (∀ξ∈K,∀i:Fin N,∀θ:ℝ,ContDiffAt ℝ 1
      (fun z:(Fin N→E)×ℝ=>actualForceCircleJet (fun β=>β i) (3*ρ) u v z.1 z.2) (ξ,θ)) →
    (∀ξ∈K,∀i:Fin N,∀θ:ℝ,
      let F:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>
        actualForceCircleJet (fun β=>β i) (3*ρ) u v z.1 z.2
      let L:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>canonicalLeadingForceCircleJet hΩ hb hg ρ
        (canonicalOuterCoefficientU κ) (canonicalOuterCoefficientV κ) i z.1 z.2
      ‖p • F (ξ,θ)-L (ξ,θ)‖≤A*circleApproximationRate p κ m η ∧
      ‖p • movingParameterDerivative F (ξ,θ)-movingParameterDerivative L (ξ,θ)‖≤
        A*circleApproximationRate p κ m η) →
    (∀ξ∈K,∀i:Fin N,
      ‖(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
        (p^2 • nonlinearForce p (κ*p) (u ξ) (v ξ) (ξ i) (3*ρ))-
        canonicalInteractionGradient hΩ hb hg ξ i‖≤C₀*Real.log p/p) →
    let Fn:=fun ξ i=>(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
      (p^2 • nonlinearForce p (κ*p) (u ξ) (v ξ) (ξ i) (3*ρ))
    (∀ξ∈K,ContDiffAt ℝ 1 Fn ξ) ∧ ContDiffOn ℝ 1 Fn K ∧
      configurationC1Error K Fn (fun ξ i=>canonicalInteractionGradient hΩ hb hg ξ i)≤
        C*Real.log p/p := by
  let : CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨B,hB,hleading⟩:=canonicalLeadingForceCircleJet_uniform_kappa hΩ hb hg hholder hα₀ hα₀1 hρ hk₀ hk
    hK hinside hsep
  obtain ⟨Pr,Cr,D,hPr,_hCr,hD,hbudget⟩:=circleApproximationRate_uniform_budget
    hk₀ hk hm hη hB.le hA
  obtain ⟨Pf,hPf,hforce⟩:=actual_circle_force_differential_error (N:=N) hk₀ hD
  obtain ⟨Pn,C,hPn,hC,hconfig⟩:=normalized_configuration_uniform_C1_log_of_C0
    (X:=Fin N→E) (Y:=E) (ι:=Fin N) hk₀ hk hm hη hC₀
    (A:=24*Real.pi*(3*ρ)*D*A) (D:=2*Real.pi*(3*ρ)) (by positivity) (by positivity)
  refine ⟨max Pf (max Pr Pn),C,hPf.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hp hκ u v hjet he hzero
  have hpf:Pf≤p:=(le_max_left _ _).trans hp
  have hpr:Pr≤p:=(le_max_left Pr Pn).trans ((le_max_right Pf _).trans hp)
  have hpn:Pn≤p:=(le_max_right Pr Pn).trans ((le_max_right Pf _).trans hp)
  have hp0:=hPf.trans_le hpf
  obtain ⟨hδ,_hδlog,hBD⟩:=hbudget p κ hpr hκ
  let cu:=canonicalOuterCoefficientU κ
  let cv:=canonicalOuterCoefficientV κ
  let F0:=fun ξ i=>nonlinearForce p (κ*p) (u ξ) (v ξ) (ξ i) (3*ρ)
  let G0:(Fin N→E)→Fin N→E:=fun ξ i=>canonicalInteractionGradient hΩ hb hg ξ i
  have hpoint (ξ:Fin N→E) (hξ:ξ∈K) (i:Fin N) :
      ContDiffAt ℝ 1 (fun β=>F0 β i) ξ ∧ ContDiffAt ℝ 1 (fun β=>G0 β i) ξ ∧
      ‖p^2 • fderiv ℝ (fun β=>F0 β i) ξ-(cu*cv) • fderiv ℝ (fun β=>G0 β i) ξ‖≤
        (24*Real.pi*(3*ρ)*D*A)*circleApproximationRate p κ m η+2*Real.pi*(3*ρ)/p := by
    let F:=actualForceCircleJet (fun β=>β i) (3*ρ) u v
    let DF:=fun β θ=>movingParameterDerivative (fun z:(Fin N→E)×ℝ=>F z.1 z.2) (β,θ)
    let L:=canonicalLeadingForceCircleJet hΩ hb hg ρ cu cv i
    let DL:=fun β θ=>movingParameterDerivative (fun z:(Fin N→E)×ℝ=>L z.1 z.2) (β,θ)
    let G:=canonicalCircleGradientPair hΩ hb hg ρ cu cv i
    let DG:=fun β θ=>movingParameterDerivative (fun z:(Fin N→E)×ℝ=>G z.1 z.2) (β,θ)
    have hLsnd (θ:ℝ) : (L ξ θ).2=G ξ θ:=rfl
    have hDLsnd (θ:ℝ) (w:Fin N→E) : (DL ξ θ w).2=DG ξ θ w := by
      have hh:=congrArg (fun T:(Fin N→E)→L[ℝ]E×E=>T w)
        (canonicalLeadingForceCircleJet_derivative_snd hΩ hb hg hholder hα₀ hα₀1 hρ cu cv hinside hsep i ξ hξ θ)
      exact hh
    have hs (θ:ℝ) := full_circle_jet_error_supply hp0 hB.le hδ hBD
      (F ξ θ) (L ξ θ) (DF ξ θ) (DL ξ θ)
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hleading κ hκ i ξ hξ θ))
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hleading κ hκ i ξ hξ θ))
      (he ξ hξ i θ).1 (he ξ hξ i θ).2
    have hh:=hforce p hpf κ hκ.1 Ω hΩ hb hg hholder hα₀ hα₀1 ρ hρ ξ (hinside ξ hξ) (hsep ξ hξ) i u v
      D (A*circleApproximationRate p κ m η) hD.le hδ (hjet ξ hξ i)
      (fun θ=>by simpa only [hLsnd] using (hs θ).1)
      (fun w hw θ=>by simpa only [hDLsnd] using (hs θ).2.1 w hw)
      (fun θ=>by simpa only [hLsnd] using (hs θ).2.2.1)
      (fun w hw θ=>by simpa only [hDLsnd] using (hs θ).2.2.2.1 w hw)
      (fun θ=>(hs θ).2.2.2.2.1)
      (fun w hw θ=>(hs θ).2.2.2.2.2 w hw)
    refine ⟨hh.1,hh.2.1,?_⟩
    convert hh.2.2.2.1 using 1
    ring
  exact hconfig p κ hpn hκ K F0 G0 (fun ξ hξ i=>(hpoint ξ hξ i).1)
    (fun ξ hξ i=>(hpoint ξ hξ i).2.1) hzero (fun ξ hξ i=>(hpoint ξ hξ i).2.2)

end PlanarArxiv.Construction
