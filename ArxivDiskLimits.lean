import ArxivDisk
import DiskOuterFields
import DiskSourceConcentration

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory PlanarPDE PlanarPDE.DiskAllPath
open PlanarRadial (RadialOnDisk rayProfile radialMass)
open scoped Topology
namespace PlanarArxiv

def ExteriorGreen (w : ℕ → ℝ → ℝ) (ρ : ℝ) : Prop :=
  TendstoUniformlyOn w (fun r => Real.log (1/r)) atTop (Icc ρ 1) ∧
  TendstoUniformlyOn (fun n r => derivWithin (w n) (Icc ρ 1) r)
    (fun r => -1/r) atTop (Icc ρ 1)

/-- Corollary C.2, normalized sources and C¹ exterior limits. The tail starts
    after the exponents exceed 1, where both density probabilities are defined. -/
theorem disk_sources_and_outer (p q : ℕ → ℝ) (hp : Tendsto p atTop atTop)
    (hq : Tendsto q atTop atTop) (S : ∀ n, Solution unitDisk (p n) (q n)) :
    ∃ N : ℕ, ∃ hp' : ∀ n:ℕ, 0<p (n+N), ∃ hq' : ∀ n:ℕ, 0<q (n+N),
      Tendsto (fun n => closedDiskDensityProbability (fun x => ((S (n+N)).u x)^(q (n+N)))
        ((S (n+N)).disk_power_integrable_u (hq' n))) atTop (𝓝 (diracProba closedDiskOrigin)) ∧
      Tendsto (fun n => closedDiskDensityProbability (fun x => ((S (n+N)).v x)^(p (n+N)))
        ((S (n+N)).exchange.disk_power_integrable_u (hp' n))) atTop (𝓝 (diracProba closedDiskOrigin)) ∧
      ∀ (e:Plane), ‖e‖=1 → ∀ ρ:ℝ, 0<ρ → ρ<1 →
        ExteriorGreen (fun n r => rayProfile (S (n+N)).u e r /
          radialMass (fun t => (rayProfile (S (n+N)).v e t)^(p (n+N))) 1) ρ ∧
        ExteriorGreen (fun n r => rayProfile (S (n+N)).v e r /
          radialMass (fun t => (rayProfile (S (n+N)).u e t)^(q (n+N))) 1) ρ := by
  obtain ⟨N,hN⟩ := CommonConcentration.eventual_exponents_above_two hp hq
  have hj : StrictMono (fun n:ℕ => n+N) := fun _ _ h => Nat.add_lt_add_right h N
  have hpn (n:ℕ) : 1<p (n+N) := by linarith [(hN _ (Nat.le_add_left N n)).1]
  have hqn (n:ℕ) : 1<q (n+N) := by linarith [(hN _ (Nat.le_add_left N n)).2]
  have hpp n := zero_lt_one.trans (hpn n)
  have hqq n := zero_lt_one.trans (hqn n)
  have hr n := DiskAllPositive.actual_disk_radial (S (n+N)) (hpn n) (hqn n)
  have hpt := hp.comp hj.tendsto_atTop
  have hqt := hq.comp hj.tendsto_atTop
  have hprob := disk_source_concentration (fun n => S (n+N)) hpp hqq hpt hqt
    (fun n => (hr n).1) (fun n => (hr n).2)
  refine ⟨N,hpp,hqq,hprob.1,hprob.2.1,?_⟩
  intro e he ρ hρ hρ1
  exact ⟨disk_outer_fields_C1_uniform_u _ hpp (fun n => (hqq n).le) hpt
    (fun n => (hr n).1) (fun n => (hr n).2) he hρ hρ1,
    disk_outer_fields_C1_uniform_v _ (fun n => (hpp n).le) hqq hqt
    (fun n => (hr n).1) (fun n => (hr n).2) he hρ hρ1⟩

/-- The endpoint in C.2 with the radial rather than planar source integrals. -/
theorem disk_radial_endpoint_flux (p q : ℕ → ℝ) (hp : Tendsto p atTop atTop)
    (hq : Tendsto q atTop atTop) (S : ∀ n, Solution unitDisk (p n) (q n))
    (hr : Tendsto (fun n => q n/p n) atTop atTop) (e : Plane) (he : ‖e‖=1) :
    Tendsto (fun n => p n*radialMass (fun r => (rayProfile (S n).v e r)^(p n)) 1)
      atTop (𝓝 2) ∧
    Tendsto (fun n => p n*radialMass (fun r => (rayProfile (S n).u e r)^(q n)) 1)
      atTop (𝓝 (2*Real.exp 1)) ∧
    Tendsto (fun n => p n*LeastEnergy.Actual.solutionEnergy (S n)) atTop (𝓝 (4*Real.pi*Real.exp 1)) ∧
    Tendsto (fun n => (S n).u 0) atTop (𝓝 1) := by
  have hc := GeneralEndpointSource.original_general_domain_endpoint_source_coefficients
    unitDisk disk_C4_graph p q hp hq S (actual_disk_energy_limit p q hp hq S)
    diskOrigin (actual_disk_energy_concentration_germ p q hp hq S)
    (by change dist (0:Plane) 0 < 1; simp) hr
  have conv {w : ℕ → Plane → ℝ} {m : ℕ → ℝ} {L : ℝ}
      (h : Tendsto (fun n => p n*∫ x in unitDisk.region,(w n x)^(m n))
        atTop (𝓝 (2*Real.pi*L))) (hrad : ∀ᶠ n in atTop, RadialOnDisk (w n)) :
      Tendsto (fun n => p n*radialMass (fun r => (rayProfile (w n) e r)^(m n)) 1) atTop (𝓝 L) := by
    have hπ : 2*Real.pi ≠ 0 := by positivity
    have h' := h.div_const (2*Real.pi)
    rw [mul_comm (2*Real.pi),mul_div_cancel_right₀ _ hπ] at h'
    apply h'.congr'
    filter_upwards [hrad] with n hn
    rw [show unitDisk.region=Metric.ball (0:Plane) 1 from rfl,
      disk_integral_radial hn he (fun t => t^(m n)) (by norm_num) le_rfl]
    field_simp
  have hrad : ∀ᶠ n in atTop, RadialOnDisk (S n).u ∧ RadialOnDisk (S n).v := by
    filter_upwards [hp.eventually (eventually_gt_atTop 1), hq.eventually (eventually_gt_atTop 1)]
      with n hn hn'
    exact DiskAllPositive.actual_disk_radial (S n) hn hn'
  refine ⟨conv ?_ (hrad.mono fun _ h => h.2),conv ?_ (hrad.mono fun _ h => h.1),
    actual_disk_endpoint_energy_limit p q hp hq S hr,(disk_endpoint p q hp hq hr S).1⟩
  · rw [show 2*Real.pi*2=4*Real.pi by ring]
    exact hc.masses.first_source
  · rw [show 2*Real.pi*(2*Real.exp 1)=4*Real.pi*Real.exp 1 by ring]
    exact hc.masses.second_source
end PlanarArxiv
