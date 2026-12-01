import ReducedCenterLocalInverse
import PaperReducedFamilyForceData
import PaperReducedInteractionDifferentiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The invertible derivative is that of the genuine gradient of the canonical
interaction energy. The actual force, actual normalization and actual family
are retained. No gradient lower bound or displacement estimate is assumed. -/
theorem actual_reduced_center_zero_rate {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ξstar:Fin N→E} (L:(Fin N→E) ≃L[ℝ] (Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hgraph)
      L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hgraph ξstar=0) :
    ∃ r B c:ℝ, 0<r ∧ 0<B ∧ 0<c ∧
      (∀ξ∈ball ξstar r,
        c*‖ξ-ξstar‖ ≤ ‖canonicalInteractionGradient hΩ hb hgraph ξ‖) ∧
      ∀ (k₀ k₁ ρ H Cg m η M Cc p D:ℝ) (χ:ℝ→ℝ) (K:Set (Fin N→E)),
        0 ≤ D → 1 ≤ p →
        ∀a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
        ∀t:Icc k₀ k₁ × K, (t.2:Fin N→E)∈ball ξstar r →
        (∀i,a.force t i=0) →
        (∀i,‖a.normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph (t.2:Fin N→E) i‖
          ≤ D*Real.log p/p) →
        ‖(t.2:Fin N→E)-ξstar‖ ≤ (B*D)*Real.log p/p := by
  obtain ⟨r,B,c,hr,hB,hc,hlocal⟩:=invertible_derivative_local_lower_bound L hHess hcrit
  refine ⟨r,B,c,hr,hB,hc,fun ξ hξ=>(hlocal ξ hξ).2,?_⟩
  intro k₀ k₁ ρ H Cg m η M Cc p D χ K hD hp a t ht hzero herr
  have hlog:0 ≤ Real.log p:=Real.log_nonneg hp
  have hp0:0 < p:=lt_of_lt_of_le zero_lt_one hp
  have hbound:0 ≤ D*Real.log p/p:=by positivity
  have hg:‖canonicalInteractionGradient hΩ hb hgraph (t.2:Fin N→E)‖ ≤ D*Real.log p/p:=by
    refine (pi_norm_le_iff_of_nonneg hbound).mpr fun i=>?_ 
    have hz:a.normalizedForce t i=0:=by
      simp only [ActualReducedFamily.normalizedForce,hzero i,smul_zero]
    simpa only [hz,zero_sub,norm_neg] using herr i
  calc
    ‖(t.2:Fin N→E)-ξstar‖ ≤ B*‖canonicalInteractionGradient hΩ hb hgraph (t.2:Fin N→E)‖:=
      (hlocal t.2 ht).1
    _ ≤ B*(D*Real.log p/p):=mul_le_mul_of_nonneg_left hg hB.le
    _ = (B*D)*Real.log p/p:=by ring

end PlanarArxiv.Construction
