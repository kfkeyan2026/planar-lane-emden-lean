import SharpClosedDataTransfer
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import PaperSharpEquationBridge
import ProjectionPoissonAETransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

theorem sharpSolution_to_closed
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) {χ:ℝ→ℝ}
    {f g u v:E→ℝ} {c r:Fin N×Fin 2→ℝ}
    (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω))
    (hs:d.SharpSolution z χ f g u v c r) :
    d.SharpSolution z χ
      (closedDatumExtension (closedContinuousDatum hb f hf))
      (closedDatumExtension (closedContinuousDatum hb g hg))
      (closedDatumExtension (closedContinuousDatum hb u hs.hu))
      (closedDatumExtension (closedContinuousDatum hb v hs.hv)) c r :=
  hs.congr hΩ (closedDatumExtension_datum_eqOn hb f hf).symm
    (closedDatumExtension_datum_eqOn hb g hg).symm
    (closedDatumExtension_datum_eqOn hb u hs.hu).symm
    (closedDatumExtension_datum_eqOn hb v hs.hv).symm

/-- Closed-space uniqueness gives literal uniqueness of every continuous
weak solution, including arbitrary representatives and the same multipliers. -/
theorem sharp_closed_uniqueness_transfer
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z f u:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (χ:ℝ→ℝ)
    (c r:Fin N×Fin 2→ℝ)
    (hunique:∀u':(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c',
      d.SharpSolution z χ (closedDatumExtension f.1) (closedDatumExtension f.2)
        (closedDatumExtension u'.1) (closedDatumExtension u'.2) c' r→u'=u ∧ c'=c) :
    ∀u' v' c',d.SharpSolution z χ (closedDatumExtension f.1) (closedDatumExtension f.2)
      u' v' c' r→
      EqOn u' (closedDatumExtension u.1) (closure Ω) ∧
      EqOn v' (closedDatumExtension u.2) (closure Ω) ∧ c'=c := by
  intro u' v' c' hs
  let uc:=(closedContinuousDatum hb u' hs.hu,closedContinuousDatum hb v' hs.hv)
  have ht:d.SharpSolution z χ (closedDatumExtension f.1) (closedDatumExtension f.2)
      (closedDatumExtension uc.1) (closedDatumExtension uc.2) c' r:=
    hs.congr hΩ (fun _ _=>rfl) (fun _ _=>rfl)
      (closedDatumExtension_datum_eqOn hb u' hs.hu).symm
      (closedDatumExtension_datum_eqOn hb v' hs.hv).symm
  obtain ⟨he,hc⟩:=hunique uc c' ht
  refine ⟨?_,?_,hc⟩
  · intro x hx
    have hh:=congrArg (fun t:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)=>t.1 ⟨x,hx⟩) he
    simpa only [uc,closedContinuousDatum_apply,closedDatumExtension_apply _ x hx] using hh
  · intro x hx
    have hh:=congrArg (fun t:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)=>t.2 ⟨x,hx⟩) he
    simpa only [uc,closedContinuousDatum_apply,closedDatumExtension_apply _ x hx] using hh

end PlanarArxiv.Construction.ActualLinearBackground
