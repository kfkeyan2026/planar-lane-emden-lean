import RefinedWeightedGreenStress
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedWeightedGreenPole
import RefinedWeightedStressAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def canonicalWeightedReducedField {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin N→E) (α β:Fin N→ℝ) (i:Fin N) : E :=
  DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξ i) -
    ∑j∈Finset.univ.erase i,(α j/α i+β j/β i) •
      DeGiorgi.smoothGradField (fun x=>canonicalGreen hΩ hb hg (x,ξ j)) (ξ i)

/-- Independent weights at every pole are retained in the actual fixed-circle stress. -/
theorem canonical_weighted_green_stress_at_radius {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ρ R:ℝ} (hρ:0<ρ) (hR:0<R) (hRρ:R<4*ρ) (ξ:Fin N→E)
    (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (α β:Fin N→ℝ) (i:Fin N) :
    circleStressFlux (ξ i) R
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg ξ α))
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg ξ β)) =
      (α i*β i) • DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξ i) -
        ∑j∈Finset.univ.erase i,(α i*β j+β i*α j) •
          DeGiorgi.smoothGradField (fun x=>canonicalGreen hΩ hb hg (x,ξ j)) (ξ i) := by
  have hξ j : ξ j∈Ω := hinside j (mem_ball_self (by positivity))
  have hinj : Function.Injective ξ := by
    intro j k he
    by_contra hne
    exact Set.disjoint_left.mp (hsep j k hne) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  have hα := canonicalWeightedLocalRegularPart_harmonic hΩ hb hg hρ ξ hinside hsep α i
  have hβ := canonicalWeightedLocalRegularPart_harmonic hΩ hb hg hρ ξ hinside hsep β i
  rw [canonicalWeightedGreenSum_eq_logPole hΩ hb hg ξ α i,
    canonicalWeightedGreenSum_eq_logPole hΩ hb hg ξ β i]
  rw [actual_log_pole_stress_fixed_radius hR hRρ hα.contDiffOn hβ.contDiffOn
    (fun x hx=>(hα x hx).2.eq_of_nhds) (fun x hx=>(hβ x hx).2.eq_of_nhds),
    canonicalWeightedLocalRegularPart_gradient hΩ hb hg ξ hξ hinj β i,
    canonicalWeightedLocalRegularPart_gradient hΩ hb hg ξ hξ hinj α i,
    canonicalRobin_smoothGrad_eq_twice_regular hΩ hb hg (hξ i)]
  exact weighted_pole_stress_algebra (Finset.univ.erase i) (α i) (β i) α β _ _

theorem canonical_weighted_green_normalized_stress {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ρ R:ℝ} (hρ:0<ρ) (hR:0<R) (hRρ:R<4*ρ) (ξ:Fin N→E)
    (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (α β:Fin N→ℝ) (i:Fin N) (hα:α i≠0) (hβ:β i≠0) :
    (α i*β i)⁻¹ • circleStressFlux (ξ i) R
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg ξ α))
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg ξ β)) =
      canonicalWeightedReducedField hΩ hb hg ξ α β i := by
  rw [canonical_weighted_green_stress_at_radius hΩ hb hg hρ hR hRρ ξ hinside hsep α β i]
  exact weighted_stress_normalize (Finset.univ.erase i) hα hβ α β _ _

theorem canonical_weighted_green_normalized_fixed_circle {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ρ:ℝ} (hρ:0<ρ) (ξ:Fin N→E)
    (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (α β:Fin N→ℝ) (i:Fin N) (hα:α i≠0) (hβ:β i≠0) :
    (α i*β i)⁻¹ • circleStressFlux (ξ i) (3*ρ)
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg ξ α))
      (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg ξ β)) =
      canonicalWeightedReducedField hΩ hb hg ξ α β i :=
  canonical_weighted_green_normalized_stress hΩ hb hg hρ (by positivity) (by linarith)
    ξ hinside hsep α β i hα hβ

end PlanarArxiv.Construction
