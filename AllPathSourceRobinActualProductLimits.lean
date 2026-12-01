import AllPathSourceRobinGreenBoundaryRadial
import AllPathSourceRobinActualStressLimit
import AllPathSourceRobinPeakProduct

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

/-- Both exact source-product constants and the peak-product lower limit
are derived from the actual original-domain Green Pohozaev stress. -/
theorem actual_source_product_limits (D : Domain)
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
    Tendsto (fun n=>((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
      ((1/(p n+1)+1/(q n+1))*solutionEnergy (Z n))) atTop (𝓝 (4*Real.pi)) ∧
    Tendsto (fun n=>((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
      (solutionEnergy (Z n))^2) atTop (𝓝 ((Real.exp 1)⁻¹)) ∧
    ((Real.exp 1:ℝ):EReal)≤liminf (fun n=>((peak D (Z n).u*peak D (Z n).v:ℝ):EReal)) atTop := by
  obtain ⟨Γ⟩ := exists_actual_boundary_gauss_functional D hg
  have hfl := actual_normalized_radial_stress_limit D Γ hg p q hp hq hpt hqt Z hEt a hV hU ha a
  rw [actual_green_boundary_radial D hg Γ ha] at hfl
  let E := fun n=>solutionEnergy (Z n)
  let σ := fun n=>1/(p n+1)+1/(q n+1)
  let α := fun n=>∫x in D.region,((Z n).v x)^(p n)
  let β := fun n=>∫x in D.region,((Z n).u x)^(q n)
  have hE (n : ℕ) : 0<E n := (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  have hσ (n : ℕ) : 0<σ n := (GreenQuotient.exponent_sigma_bounds (hp n) (hq n)).1
  have hratio : Tendsto (fun n=>α n*β n/(σ n*E n)) atTop (𝓝 (4*Real.pi)) := by
    have ht := (hfl.inv₀ (inv_ne_zero (by positivity : 2*Real.pi≠0))).const_mul 2
    have hlimit : 2*((2*Real.pi)⁻¹)⁻¹=4*Real.pi := by rw [inv_inv]; ring
    rw [hlimit] at ht
    apply ht.congr
    intro n
    change 2*(2*(σ n*E n)/(α n*β n))⁻¹=α n*β n/(σ n*E n)
    rw [inv_div]
    field_simp
  have hEs := energy_sigma_ratio_limit hp hq hpt hqt hEt
  have hprod : Tendsto (fun n=>α n*β n/(E n)^2) atTop (𝓝 ((Real.exp 1)⁻¹)) := by
    have ht := hratio.div hEs (by positivity : 4*Real.pi*Real.exp 1≠0)
    have hlimit : (4*Real.pi)/(4*Real.pi*Real.exp 1)=(Real.exp 1)⁻¹ := by field_simp
    rw [hlimit] at ht
    apply ht.congr
    intro n
    change (α n*β n/(σ n*E n))/(E n/σ n)=α n*β n/(E n)^2
    field_simp [(hE n).ne',(hσ n).ne']
  exact ⟨hratio,hprod,actual_peak_product_liminf_of_source_product_limit D hg p q hp hq Z hprod⟩

end PlanarPDE.AllPathSourceRobin
