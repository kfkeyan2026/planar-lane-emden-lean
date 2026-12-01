import FirstCorrectionActualFirstEndpoint
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperFirstCorrectionActualFamily
import PaperFirstCorrectionCanonicalTaylor
import PaperCenterFirstInteractionRegularity
import CenterFirstUniformLocatedInverse
import UniqueReducedZeroC1Stability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ReducedEquations ReducedC1
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual Green/Robin Taylor theorem and true configuration remainder
give the first correction for any already located zero of the same family. -/
theorem actual_family_first_order_location {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hconv:Convex ℝ K)
    (hsub:K⊆admissibleConfigurations N Ω)
    {ξstar:Fin N→E} (hstar:ξstar∈K)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0)
    {k₀ k₁ ρ H Cg m η Ccorr C B b D:ℝ} {χ:ℝ→ℝ}
    (hk₀:0<k₀) (hC:0<C) (hD:0<D) :
    ∃P Cf:ℝ,1<P ∧ 0<Cf ∧
      ∀p≥P,∀A:ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ K,
      ∀κ:Icc k₀ k₁,∀ξ:K,A.F κ ξ=0 → ‖ξ.val-ξstar‖≤D/p →
        ‖ξ.val-ξstar-(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
          L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar)‖≤Cf/p^2 := by
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨r,T,hr,hT,hTaylor⟩:=canonicalInteractionGradient_local_quadratic hΩ hb hg hholder hα₀ hα₀1 (hsub hstar)
  obtain ⟨Ls,hLs,_hSbound,hSlip⟩:=
    canonicalRefinedInteractionVector_compact_lipschitz hΩ hb hg hholder hα₀ hα₀1 hK hconv hsub
  obtain ⟨P,Cf,hP,hCf,hbound⟩:=uniform_located_zero_first_correction
    (canonicalInteractionGradient hΩ hb hg) (canonicalRefinedInteractionTerm hΩ hb hg)
    L hstar hcrit hHess.fderiv hk₀ hr hT.le hLs.le hD.le hC.le hTaylor hSlip
  refine ⟨P,Cf,hP,hCf,?_⟩
  intro p hp A κ ξ hz hd
  apply hbound p hp κ κ.property.1 (A.F κ) ξ.val ξ.property hz hd
  have hh:=(configurationC1Error_pointwise (G:=0) hK
    (A.remainder_C1 κ) (fun _ _=>contDiffAt_const) ξ.property).1
  have hbnd:=hh.trans (A.remainder_bound κ)
  have he:(fun i=>A.F κ ξ.val i-canonicalInteractionGradient hΩ hb hg ξ.val i+
      (4*Real.pi*(1+(κ:ℝ)⁻¹)/p) • canonicalRefinedInteractionTerm hΩ hb hg ξ.val i)=
      A.F κ ξ.val-canonicalInteractionGradient hΩ hb hg ξ.val+
        (4*Real.pi*(1+(κ:ℝ)⁻¹)/p) • canonicalRefinedInteractionTerm hΩ hb hg ξ.val:=by
    ext i
    rfl
  simpa only [Pi.zero_apply,sub_zero,one_div,he] using hbnd

end PlanarArxiv.Construction
