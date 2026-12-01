import FirstCorrectionActualSingleEndpoint
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import FirstCorrectionGradientLower
import PaperFirstCorrectionSingleAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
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

/-- A zero of the literal force is a zero of the exact normalized force. -/
theorem actual_normalized_force_zero_of_literal_zero {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ ρ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (z : (Fin N→E)→Fin N→ℝ×ℝ) (U V : (Fin N→E)→E→ℝ)
    (ξ : Fin N→E)
    (hz : ∀i,nonlinearForce p (κ*p) (U ξ) (V ξ) (ξ i) (3*ρ)=0) :
    actualNormalizedForceConfiguration hΩ hb hg p κ ρ hp hq z U V ξ=0 := by
  funext i
  simp only [actualNormalizedForceConfiguration,hz i,smul_zero,Pi.zero_apply]

/-- The genuine C0 supremum delivered by Proposition 5.6 controls every
one-center zero near the nondegenerate critical point. The radius and constant
precede all finite-exponent weights, fields, and zeros. No exponential location
bound, gradient lower bound, or extra circle-jet premise is assumed. -/
theorem actual_single_center_location_from_force_sup {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {K : Set Config} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations 1 Ω)
    {ξstar : Config} (hstar : ξstar∈admissibleConfigurations 1 Ω)
    (H : Config ≃L[ℝ] Config)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0)
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg)
      H.toContinuousLinearMap ξstar)
    {CE m η : ℝ} (hCE : 0 < CE) (hηm : η ≤ m-2) :
    ∃r C : ℝ,0 < r ∧ 0 < C ∧
      DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξstar 0)=0 ∧
      ∀p κ ρ : ℝ,∀hp : 1 < p,∀hq : 1 < κ*p,0 < κ →
      ∀z : Config→Fin 1→ℝ×ℝ,∀U V : Config→E→ℝ,
      let Fn := actualNormalizedForceConfiguration hΩ hb hg p κ ρ hp hq z U V
      let G := actualWeightedReducedConfiguration hΩ hb hg p κ hp hq z
      let Err := fun ξ i=>Fn ξ i-G ξ i
      let ε := Real.exp (-(p*concentrationRate κ))
      (∀ξ∈K,ContDiffAt ℝ 1 Err ξ) →
      sSup (insert 0 ((fun ξ=>‖Err ξ‖) '' K)) ≤ CE*(ε^(m-2)+p*ε^η) →
      ∀ξ∈K,ξ∈ball ξstar r → Fn ξ=0 →
        (‖ξ-ξstar‖ ≤ C*(ε^(m-2)+p*ε^η) ∧
         ‖ξ 0-ξstar 0‖ ≤ C*(ε^(m-2)+p*ε^η)) ∧
        (‖ξ-ξstar‖ ≤ C*p*ε^η ∧ ‖ξ 0-ξstar 0‖ ≤ C*p*ε^η) := by
  obtain ⟨r,D,hr,hD,hlower⟩ := nondegenerate_zero_local_inverse_bound H hcrit hHess
  have hcritical : DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξstar 0)=0 := by
    rw [←canonicalInteractionGradient_single hΩ hb hg hstar (0:Fin 1),hcrit]
    rfl
  refine ⟨r,2*D*CE,hr,by positivity,hcritical,?_⟩
  intro p κ ρ hp hq hκ z U V Fn G Err ε hErr hsup ξ hξ hnear hzero
  have hc : ContinuousOn (fun x=>‖Err x‖) K := by
    intro x hx
    exact (hErr x hx).continuousAt.norm.continuousWithinAt
  have hbErr := (hK.bddAbove_image hc).insert 0
  have hpoint : ‖Err ξ‖ ≤ CE*(ε^(m-2)+p*ε^η) :=
    (le_csSup hbErr (mem_insert_of_mem 0 (mem_image_of_mem (fun x=>‖Err x‖) hξ))).trans hsup
  have hG : G ξ=canonicalInteractionGradient hΩ hb hg ξ := by
    funext i
    exact (canonicalWeightedReducedField_single hΩ hb hg ξ _ _ i).trans
      (canonicalInteractionGradient_single hΩ hb hg (hsub hξ) i).symm
  have heq : Err ξ= -canonicalInteractionGradient hΩ hb hg ξ := by
    change Fn ξ-G ξ= -canonicalInteractionGradient hΩ hb hg ξ
    rw [hzero,hG,zero_sub]
  rw [heq,norm_neg] at hpoint
  have hraw : ‖ξ-ξstar‖ ≤ D*CE*(ε^(m-2)+p*ε^η) := by
    exact (hlower ξ hnear).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpoint hD.le)
  have hrate := single_center_exponential_rate_bound hp.le hκ hηm
  have hrpos : 0 ≤ ε^(m-2)+p*ε^η := by
    dsimp only [ε]
    positivity
  have hbig : ‖ξ-ξstar‖ ≤ (2*D*CE)*(ε^(m-2)+p*ε^η) := by
    nlinarith [mul_nonneg (mul_nonneg hD.le hCE.le) hrpos]
  have hexp : ‖ξ-ξstar‖ ≤ (2*D*CE)*p*ε^η := by
    calc
      _ ≤ D*CE*(ε^(m-2)+p*ε^η) := hraw
      _ ≤ D*CE*(2*p*ε^η) := mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = _ := by ring
  have hcoord : ‖ξ 0-ξstar 0‖ ≤ ‖ξ-ξstar‖ := norm_le_pi_norm (ξ-ξstar) (0:Fin 1)
  exact ⟨⟨hbig,hcoord.trans hbig⟩,⟨hexp,hcoord.trans hexp⟩⟩

end PlanarArxiv.Construction
