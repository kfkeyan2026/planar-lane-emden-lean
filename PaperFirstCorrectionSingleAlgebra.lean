import FirstCorrectionSingleAlgebra
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedInteractionKernels
import PaperRefinedNormalizedConfigurationEndpoint

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem single_center_offdiagonal_empty (i:Fin 1) :
    (Finset.univ:Finset (Fin 1)).erase i=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  exact (Finset.mem_erase.mp hj).1 (Subsingleton.elim _ _)

/-- In the literal one-center weighted field there are no interaction terms,
regardless of the values of the weights. -/
theorem canonicalWeightedReducedField_single {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin 1→E) (a b:Fin 1→ℝ) (i:Fin 1) :
    canonicalWeightedReducedField hΩ hb hg ξ a b i=
      DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξ i) := by
  simp only [canonicalWeightedReducedField,single_center_offdiagonal_empty,Finset.sum_empty,sub_zero]

theorem canonicalInteractionGradient_single {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ξ:Fin 1→E} (hξ:ξ∈admissibleConfigurations 1 Ω) (i:Fin 1) :
    canonicalInteractionGradient hΩ hb hg ξ i=
      DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξ i) := by
  rw [canonical_interaction_gradient_explicit hΩ hb hg hξ i,
    single_center_offdiagonal_empty,Finset.sum_empty,sub_zero]

/-- The manuscript's second exponential inequality uses the actual positive
concentration rate and eta below m-2, with no asymptotic rate premise. -/
theorem single_center_exponential_rate_bound {p κ m η:ℝ}
    (hp:1≤p) (hκ:0<κ) (hηm:η ≤ m-2) :
    let ε:=Real.exp (-(p*concentrationRate κ))
    ε^(m-2)+p*ε^η≤2*p*ε^η := by
  intro ε
  have hrate:0<concentrationRate κ:=by unfold concentrationRate; positivity
  have hepos:0<ε:=Real.exp_pos _
  have heone:ε≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hp) hrate.le))
  have hpow:ε^(m-2)≤ε^η:=Real.rpow_le_rpow_of_exponent_ge hepos heone hηm
  have hscale:ε^η≤p*ε^η:=by nlinarith [Real.rpow_nonneg hepos.le η]
  linarith

end PlanarArxiv.Construction


