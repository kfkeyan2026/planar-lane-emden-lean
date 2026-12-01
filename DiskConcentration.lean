import DiskTailLimit
import ProbabilityConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

lemma Solution.disk_power_integrable_u {p q a : ℝ} (s : Solution unitDisk p q)
    (ha : 0 < a) : IntegrableOn (fun x => (s.u x)^a) (Metric.ball (0:Plane) 1) :=
  disk_power_integrable ha (by simpa only [unitDisk_closure] using s.continuous_u)

lemma Solution.disk_power_nonnegative_u {p q a : ℝ} (s : Solution unitDisk p q) :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0:Plane) 1), 0 ≤ (s.u x)^a := by
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact Real.rpow_nonneg (s.positive_u x hx).le _

lemma Solution.disk_power_mass_positive_u {p q a : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (ha : 0 < a) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) :
    0 < ∫ x in Metric.ball (0:Plane) 1, (s.u x)^a :=
  (s.disk_power_tail_u hp ha (show (0:ℝ)<1/2 by norm_num) (by norm_num) hru hrv).1

/-- Actual normalized Lebesgue powers of the first PDE component converge weakly.
The density power is arbitrary and can be either a source or an energy exponent. -/
theorem disk_power_probability_tendsto_u {p q a : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (ha : ∀ n, 0 < a n) (haTop : Tendsto a atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v) :
    Tendsto (fun n => diskDensityProbability (fun x => ((s n).u x)^(a n))
      ((s n).disk_power_integrable_u (ha n))) atTop (𝓝 (diracProba (0:Plane))) := by
  apply diskDensityProbability_tendsto_dirac
  · exact fun n => (s n).disk_power_nonnegative_u
  · exact fun n => (s n).disk_power_mass_positive_u (hp n) (ha n) (hru n) (hrv n)
  · intro ε hε
    exact disk_normalized_power_tail_tendsto_u s hp ha haTop hru hrv hε

theorem disk_power_probability_tendsto_v {p q a : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hq : ∀ n, 0 ≤ q n) (ha : ∀ n, 0 < a n) (haTop : Tendsto a atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v) :
    Tendsto (fun n => diskDensityProbability (fun x => ((s n).v x)^(a n))
      ((s n).exchange.disk_power_integrable_u (ha n))) atTop (𝓝 (diracProba (0:Plane))) :=
  disk_power_probability_tendsto_u (fun n => (s n).exchange) hq ha haTop hrv hru

/-- All four normalized source and energy densities in Proposition 6.5, in the
ambient-plane weak topology. The closed-disk topology is handled separately. -/
theorem disk_source_and_energy_concentration_plane {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpTop : Tendsto p atTop atTop) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v) :
    Tendsto (fun n => diskDensityProbability (fun x => ((s n).u x)^(q n))
      ((s n).disk_power_integrable_u (hq n))) atTop (𝓝 (diracProba (0:Plane))) ∧
    Tendsto (fun n => diskDensityProbability (fun x => ((s n).v x)^(p n))
      ((s n).exchange.disk_power_integrable_u (hp n))) atTop (𝓝 (diracProba (0:Plane))) ∧
    Tendsto (fun n => diskDensityProbability (fun x => ((s n).u x)^(q n+1))
      ((s n).disk_power_integrable_u (by linarith [hq n]))) atTop (𝓝 (diracProba (0:Plane))) ∧
    Tendsto (fun n => diskDensityProbability (fun x => ((s n).v x)^(p n+1))
      ((s n).exchange.disk_power_integrable_u (by linarith [hp n]))) atTop (𝓝 (diracProba (0:Plane))) := by
  refine ⟨disk_power_probability_tendsto_u s (fun n => (hp n).le) hq hqTop hru hrv,
    disk_power_probability_tendsto_v s (fun n => (hq n).le) hp hpTop hru hrv, ?_, ?_⟩
  · exact disk_power_probability_tendsto_u s (fun n => (hp n).le)
      (fun n => by linarith [hq n]) (hqTop.atTop_add tendsto_const_nhds) hru hrv
  · exact disk_power_probability_tendsto_v s (fun n => (hq n).le)
      (fun n => by linarith [hp n]) (hpTop.atTop_add tendsto_const_nhds) hru hrv

end PlanarPDE

#print axioms PlanarPDE.disk_power_probability_tendsto_u
#print axioms PlanarPDE.disk_power_probability_tendsto_v
#print axioms PlanarPDE.disk_source_and_energy_concentration_plane
