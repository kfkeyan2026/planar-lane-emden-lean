import AllPathSourceRobinGreenBoundaryTranslation
import AllPathSourceRobinActualStressLimit
import AllPathSourceRobinStressCenter

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open CommonConcentration NormalizedBoundary LeastEnergy.Actual
open RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual common concentration point is critical for the canonical
Robin function. Both radial identities come from the same original PDE
sequence and the same actually constructed domain Gauss functional. -/
theorem actual_common_concentration_robin_critical (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n])) atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n])) atTop (𝓝 (diracProba a)))
    (ha : (a:Plane)∈D.region) :
    DeGiorgi.smoothGradField (canonicalRobin D.isOpen
      (D.compact.isBounded.subset subset_closure) hg) a=0 := by
  obtain ⟨Γ⟩ := exists_actual_boundary_gauss_functional D hg
  let L := fun x=>canonicalSpatialDerivative D.isOpen
    (D.compact.isBounded.subset subset_closure) hg (x,a)
  have hL : ContinuousOn L (frontier D.region) := by
    apply (actual_green_closed_derivative_continuous D hg ha).mono
    intro x hx
    refine ⟨frontier_subset_closure hx,?_⟩
    intro he
    have hnot : x∉D.region := by
      rw [frontier,D.isOpen.interior_eq] at hx
      exact hx.2
    exact hnot (he ▸ ha)
  ext i
  rw [PiLp.zero_apply,←actual_green_boundary_translation D hg Γ ha i]
  change Γ.flux (fun x=>covectorStress (L x) (L x) (EuclideanSpace.single i 1))=0
  rw [boundary_stress_center_difference D Γ L L hL hL a (EuclideanSpace.single i 1)]
  have h₀ := actual_normalized_radial_stress_limit D Γ hg p q hp hq hpt hqt Z hEt a hV hU ha a
  have h₁ := actual_normalized_radial_stress_limit D Γ hg p q hp hq hpt hqt Z hEt a hV hU ha
    ((a:Plane)+EuclideanSpace.single i (1:ℝ))
  have he := tendsto_nhds_unique h₀ h₁
  change Γ.flux (fun x=>covectorStress (L x) (L x) (x-a))=
    Γ.flux (fun x=>covectorStress (L x) (L x) (x-((a:Plane)+EuclideanSpace.single i (1:ℝ)))) at he
  exact sub_eq_zero.mpr he

end PlanarPDE.AllPathSourceRobin
