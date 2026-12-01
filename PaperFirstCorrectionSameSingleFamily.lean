import FirstCorrectionSameSingleFamily
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperFirstCorrectionActualFamily
import PaperFirstCorrectionSingleThreshold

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
open Matching MatchingGreen ProjectionCell ReducedEquations ReducedC1
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The sharp single-center estimate applies to the same given actual
family and its already selected zero; it does not select a second zero. -/
theorem same_actual_family_single_center_estimate {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0)
    {k₀ k₁ ρ H Cg m η Ccorr C B b D:ℝ} {χ:ℝ→ℝ}
    (hk₀:0<k₀) (hC:0<C) (hηm:η ≤ m-2) :
    ∃P Cs:ℝ,1<P ∧ 0<Cs ∧
      (N=1 → ∀i:Fin N,DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξstar i)=0) ∧
      ∀p≥P,∀A:ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ K,
      ∀κ:Icc k₀ k₁,∀ξ:K,A.F κ ξ=0 → ‖ξ.val-ξstar‖≤D/p → N=1 →
        let ε:=Real.exp (-(p*concentrationRate κ))
        (‖ξ.val-ξstar‖≤Cs*(ε^(m-2)+p*ε^η) ∧
          ∀i:Fin N,‖ξ.val i-ξstar i‖≤Cs*(ε^(m-2)+p*ε^η)) ∧
        (‖ξ.val-ξstar‖≤Cs*p*ε^η ∧ ∀i:Fin N,‖ξ.val i-ξstar i‖≤Cs*p*ε^η) := by
  classical
  by_cases hN:N=1
  · subst N
    obtain ⟨P,Cs,hP,hCs,hcritical,hbound⟩:=actual_single_center_exponential_location
      (Cnear:=D) hΩ hb hg hK hsub ha L hcrit hHess hC hηm
    refine ⟨P,Cs,hP,hCs,?_,?_⟩
    · intro _h i
      have hi:i=(0:Fin 1):=Subsingleton.elim _ _
      simpa only [hi] using hcritical
    · intro p hp A κ ξ hz hd _h
      have hErr:∀y∈K,ContDiffAt ℝ 1
          (fun z i=>actualNormalizedForceConfiguration hΩ hb hg p κ ρ
            (A.hp κ) (A.hq κ) (A.Zm κ) (A.uf κ) (A.vf κ) z i-
            actualWeightedReducedConfiguration hΩ hb hg p κ (A.hp κ) (A.hq κ) (A.Zm κ) z i) y:=by
        rw [←A.normalized_eq κ]
        exact A.error_C1 κ
      have hsup:=A.error_C0 κ
      rw [A.normalized_eq κ] at hsup
      have hz':actualNormalizedForceConfiguration hΩ hb hg p κ ρ
          (A.hp κ) (A.hq κ) (A.Zm κ) (A.uf κ) (A.vf κ) ξ=0:=by
        rw [←A.normalized_eq κ]
        exact hz
      have hh:=hbound p κ ρ hp (A.hp κ) (A.hq κ) (hk₀.trans_le κ.property.1)
        (A.Zm κ) (A.uf κ) (A.vf κ) hErr hsup ξ.val ξ.property hd hz'
      refine ⟨⟨hh.1.1,?_⟩,⟨hh.2.1,?_⟩⟩
      · intro i
        simpa only [Subsingleton.elim i (0:Fin 1)] using hh.1.2
      · intro i
        simpa only [Subsingleton.elim i (0:Fin 1)] using hh.2.2
  · refine ⟨2,1,by norm_num,by norm_num,?_,?_⟩
    · exact fun h=>False.elim (hN h)
    · intro p hp A κ ξ hz hd h
      exact False.elim (hN h)

end PlanarArxiv.Construction
