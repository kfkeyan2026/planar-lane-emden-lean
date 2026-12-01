import FirstCorrectionSingleThreshold
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperFirstCorrectionActualSingleEndpoint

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
local notation "Config" => Fin 1 → E

/-- The previously constructed O(1/p) zero lies in the fixed inverse
neighborhood for a common threshold. The resulting stronger exponential
estimate concerns exactly the same literal normalized force and zero. -/
theorem actual_single_center_exponential_location {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {K : Set Config} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations 1 Ω)
    {ξstar : Config} (hstar : ξstar∈admissibleConfigurations 1 Ω)
    (H : Config ≃L[ℝ] Config)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0)
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg)
      H.toContinuousLinearMap ξstar)
    {CE Cnear m η : ℝ} (hCE : 0 < CE) (hηm : η ≤ m-2) :
    ∃P C : ℝ,1 < P ∧ 0 < C ∧
      DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξstar 0)=0 ∧
      ∀p κ ρ : ℝ,P ≤ p → ∀hp : 1 < p,∀hq : 1 < κ*p,0 < κ →
      ∀z : Config→Fin 1→ℝ×ℝ,∀U V : Config→E→ℝ,
      let Fn := actualNormalizedForceConfiguration hΩ hb hg p κ ρ hp hq z U V
      let G := actualWeightedReducedConfiguration hΩ hb hg p κ hp hq z
      let Err := fun ξ i=>Fn ξ i-G ξ i
      let ε := Real.exp (-(p*concentrationRate κ))
      (∀ξ∈K,ContDiffAt ℝ 1 Err ξ) →
      sSup (insert 0 ((fun ξ=>‖Err ξ‖) '' K)) ≤ CE*(ε^(m-2)+p*ε^η) →
      ∀ξ∈K,‖ξ-ξstar‖ ≤ Cnear/p → Fn ξ=0 →
        (‖ξ-ξstar‖ ≤ C*(ε^(m-2)+p*ε^η) ∧
         ‖ξ 0-ξstar 0‖ ≤ C*(ε^(m-2)+p*ε^η)) ∧
        (‖ξ-ξstar‖ ≤ C*p*ε^η ∧ ‖ξ 0-ξstar 0‖ ≤ C*p*ε^η) := by
  obtain ⟨r,C,hr,hC,hcritical,hlocal⟩ := actual_single_center_location_from_force_sup
    hΩ hb hg hK hsub hstar H hcrit hHess hCE hηm
  let P := max 2 (2*Cnear/r)
  have hP : 1 < P := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)
  refine ⟨P,C,hP,hC,hcritical,?_⟩
  intro p κ ρ hpP hp hq hκ z U V Fn G Err ε hErr hsup ξ hξ hnear hzero
  have hratio : 2*Cnear/r ≤ p := (le_max_right _ _).trans hpP
  have hnum : 2*Cnear ≤ p*r := (div_le_iff₀ hr).mp hratio
  have hsmall : Cnear/p ≤ r/2 := (div_le_iff₀ (zero_lt_one.trans hp)).mpr (by nlinarith)
  have hin : ξ∈ball ξstar r := by
    rw [mem_ball,dist_eq_norm]
    exact lt_of_le_of_lt (hnear.trans hsmall) (by linarith)
  exact hlocal p κ ρ hp hq hκ z U V hErr hsup ξ hξ hin hzero

end PlanarArxiv.Construction

