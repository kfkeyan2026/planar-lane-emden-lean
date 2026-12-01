import RefinedActualWeightedExpansion
import ReducedC1ConfigurationNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open Matching MatchingGreen ReducedC1 ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal whole-configuration error in the first refined expansion. -/
def canonicalWeightedExpansionError {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ:ℝ) (hp:1<p) (hq:1<κ*p) (z:(Fin N→E)→Fin N→ℝ×ℝ)
    (ξ:Fin N→E) (i:Fin N) : E :=
  canonicalWeightedReducedField hΩ hb hg ξ
    (fun j=>exactOuterAlpha p κ (z ξ j).1 (z ξ j).2 hp hq)
    (fun j=>exactOuterBeta p κ (z ξ j).1 (z ξ j).2 hp hq) i-
  canonicalInteractionGradient hΩ hb hg ξ i+
    (4*Real.pi*(1+1/κ)/p) • canonicalRefinedInteractionTerm hΩ hb hg ξ i

/-- Native configuration norms and both actual suprema are controlled by
one common p^-2 constant. Compact-set boundary points use the ambient
matching germ; no interior assumption on K is imposed. -/
theorem uniform_actual_weighted_configuration_expansion {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
      ∀z:(Fin N→E)→Fin N→ℝ×ℝ,
      (∀ξ∈K,∀ᶠ β in 𝓝 ξ,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) β‖≤1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hg)
          (fun x q=>canonicalGreen hΩ hb hg (x,q)) β (z β)=0)→
      let H:=canonicalWeightedExpansionError hΩ hb hg p κ hp hq z
      (∀ξ∈K,ContDiffAt ℝ 1 H ξ) ∧ configurationC1Error K H 0≤C/p^2 := by
  obtain ⟨P,C,hP,hC,he⟩:=uniform_actual_weighted_reduced_expansion hΩ hb hg hJ hk₀ hk hK hsub
  refine ⟨P,2*C,hP,by positivity,?_⟩
  intro p κ hpP hκ hp hq z hnear H
  have hc (ξ) (hξ:ξ∈K) (i:Fin N) :
      ContDiffAt ℝ 1 (fun y=>H y i) ξ ∧
        ‖H ξ i‖+‖fderiv ℝ (fun y=>H y i) ξ‖≤C/p^2 :=
    he p κ hpP hκ hp hq z ξ hξ (hnear ξ hξ) i
  refine ⟨fun ξ hξ=>contDiffAt_pi.mpr (fun i=>(hc ξ hξ i).1),?_⟩
  have hnon:0≤C/p^2:=div_nonneg hC.le (sq_nonneg p)
  have hh:=configurationC1Error_bound_of_components (F:=H) (G:=0) hnon hnon
    (fun ξ hξ i=>(hc ξ hξ i).1.differentiableAt (by norm_num))
    (fun _ _ _=>differentiableAt_const 0)
    (fun ξ hξ i=>by
      simpa only [Pi.zero_apply,sub_zero] using
        (le_add_of_nonneg_right (norm_nonneg _)).trans (hc ξ hξ i).2)
    (fun ξ hξ i=>by
      simpa only [Pi.zero_apply,fderiv_const_apply,sub_zero] using
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hc ξ hξ i).2)
  exact hh.trans_eq (by ring)

end RadialPower.ReducedEquations
