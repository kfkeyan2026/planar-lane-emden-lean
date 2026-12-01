import PaperProposition212
import PaperKSUniformPeaks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual
namespace PlanarArxiv.BoundaryFlux

/-- The final comparable-exponent clause of Proposition 2.12, for all
positive solutions and with no prior energy bound. -/
theorem original_simply_connected_comparable_energy_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hsimple : IsSimplyConnected D.region) {K:ℝ} (hK:1≤K) :
    ∃C>0,∀p q:ℝ,2≤p→2≤q→p≤K*q→q≤K*p→∀Z:Solution D p q,
      P p q*solutionEnergy Z≤C := by
  obtain ⟨A,hA,henergy⟩ := original_conformal_energy_bound D hg hsimple
  obtain ⟨B,hB,hpeaks⟩ := KS.original_comparable_peak_bound D hg
    hsimple.isPathConnected.isConnected.isPreconnected hK
  refine ⟨A*B*B,by positivity,?_⟩
  intro p q hp hq hpq hqp Z
  have hpeak := hpeaks p q hp hq hpq hqp Z
  exact (henergy p q hp hq Z).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hpeak.1 hA.le) hpeak.2
      (peak_pos D Z.continuous_v Z.positive_v).le (mul_nonneg hA.le hB.le))

/-- Both clauses of Proposition 2.12 under exactly the original geometric assumptions. -/
theorem proposition_2_12 (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hsimple : IsSimplyConnected D.region) :
    (∃C>0,∀p q:ℝ,2≤p→2≤q→∀Z:Solution D p q,
      P p q*solutionEnergy Z≤C*peak D Z.u*peak D Z.v) ∧
    (∀K:ℝ,1≤K→∃C>0,∀p q:ℝ,2≤p→2≤q→p≤K*q→q≤K*p→∀Z:Solution D p q,
      P p q*solutionEnergy Z≤C) :=
  ⟨original_conformal_energy_bound D hg hsimple,
    fun _ hK=>original_simply_connected_comparable_energy_bound D hg hsimple hK⟩

end PlanarArxiv.BoundaryFlux
