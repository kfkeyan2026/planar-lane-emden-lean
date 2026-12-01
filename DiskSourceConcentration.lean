import DiskConcentration
import ClosedDiskProbability

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

/-- Proposition 6.5, including all four actual normalized densities in the
closed disk's genuine weak topology and both exact source tail estimates.
Only positivity of the exponents is needed, weaker than the manuscript's
superlinear positive-solution setting. No exponent ratio restriction is used. -/
theorem disk_source_concentration {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpTop : Tendsto p atTop atTop) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v) :
    Tendsto (fun n => closedDiskDensityProbability (fun x => ((s n).u x)^(q n))
      ((s n).disk_power_integrable_u (hq n))) atTop (𝓝 (diracProba closedDiskOrigin)) ∧
    Tendsto (fun n => closedDiskDensityProbability (fun x => ((s n).v x)^(p n))
      ((s n).exchange.disk_power_integrable_u (hp n))) atTop (𝓝 (diracProba closedDiskOrigin)) ∧
    Tendsto (fun n => closedDiskDensityProbability (fun x => ((s n).u x)^(q n+1))
      ((s n).disk_power_integrable_u (by linarith [hq n]))) atTop (𝓝 (diracProba closedDiskOrigin)) ∧
    Tendsto (fun n => closedDiskDensityProbability (fun x => ((s n).v x)^(p n+1))
      ((s n).exchange.disk_power_integrable_u (by linarith [hp n]))) atTop (𝓝 (diracProba closedDiskOrigin)) ∧
    (∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
      (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, ((s n).u x)^(q n)) /
        (∫ x in Metric.ball (0:Plane) 1, ((s n).u x)^(q n)) ≤
          4/ε^2*(diskTailRatio ε)^(q n)) ∧
    (∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
      (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 ε, ((s n).v x)^(p n)) /
        (∫ x in Metric.ball (0:Plane) 1, ((s n).v x)^(p n)) ≤
          4/ε^2*(diskTailRatio ε)^(p n)) := by
  obtain ⟨hu,hv,hue,hve⟩ := disk_source_and_energy_concentration_plane s hp hq hpTop hqTop hru hrv
  refine ⟨closedDiskDensityProbability_tendsto_dirac _ _ hu,
    closedDiskDensityProbability_tendsto_dirac _ _ hv,
    closedDiskDensityProbability_tendsto_dirac _ _ hue,
    closedDiskDensityProbability_tendsto_dirac _ _ hve, ?_, ?_⟩
  · intro n ε hε hε1
    exact ((s n).disk_power_tail_u (hp n).le (hq n) hε hε1 (hru n) (hrv n)).2
  · intro n ε hε hε1
    exact ((s n).disk_power_tail_v (hq n).le (hp n) hε hε1 (hru n) (hrv n)).2

end PlanarPDE

#print axioms PlanarPDE.disk_source_concentration
