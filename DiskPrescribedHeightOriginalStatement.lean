import DiskPrescribedHeightActualRate
import DiskAllPathMassOriginalStatement
import DiskAllPathEnergyOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.DiskPrescribedHeight
open DiskAllPath LeastEnergy.Actual

/-- All limits are on the original exact-height path. The physical Green
errors contain the actual full within derivatives, including the boundary. -/
structure PrescribedHeightPathConclusions (H : ℝ) (p q : ℕ → ℝ)
    (S : ∀n,Solution unitDisk (p n) (q n)) : Prop where
  second_exponent : Tendsto q atTop atTop
  ratio : Tendsto (fun n => q n/p n) atTop atTop
  first_peak : Tendsto (fun n => (S n).u 0) atTop (𝓝 1)
  logarithmic_rate : Tendsto (fun n => Real.log (q n)/p n) atTop (𝓝 (H/Real.exp 1-Real.log H))
  energy : Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (S n))
    atTop (𝓝 (8*Real.pi*Real.exp 1))
  endpoint_energy : Tendsto (fun n => p n*solutionEnergy (S n)) atTop (𝓝 (4*Real.pi*Real.exp 1))
  energy_tests : ∀ψ:Plane→ℝ,ContinuousOn ψ (closure unitDisk.region) →
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).u x^(q n+1)))
      atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0)) ∧
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).v x^(p n+1)))
      atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0))
  source_masses :
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,(S n).v x^(p n))-
      8*Real.pi*Real.exp (1/(1+q n/p n))) atTop (𝓝 0) ∧
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,(S n).u x^(q n))-
      8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))) atTop (𝓝 0)
  source_tests : ∀ψ:Plane→ℝ,ContinuousOn ψ (closure unitDisk.region) →
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).v x^(p n))-
      (8*Real.pi*Real.exp (1/(1+q n/p n)))*ψ 0) atTop (𝓝 0) ∧
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).u x^(q n))-
      (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n)))*ψ 0) atTop (𝓝 0)
  closed_regular : ∀ᶠn in atTop,ContDiffOn ℝ 1 (S n).u (closure unitDisk.region) ∧
    ContDiffOn ℝ 1 (S n).v (closure unitDisk.region)
  exterior : ∀ρ:ℝ,0 < ρ → ρ < 1 → ∀ε>0,∀ᶠn in atTop,
    ∀x:Plane,ρ ≤ ‖x‖ → ‖x‖ ≤ 1 →
      diskGreenC1Error (2*p n*q n/(p n+q n))
        (8*Real.pi*Real.exp (1/(1+q n/p n)))
        (8*Real.pi*Real.exp ((q n/p n)/(1+q n/p n))) (S n).u (S n).v x < ε

/-- The complete exactly-prescribed-height theorem. The real-exponent
existence cutoff precedes p, and every exact-height path has all three
rates and the genuine all-path energy, source and exterior conclusions.
No continuity of a height selection is required. -/
theorem original_disk_prescribed_height {H : ℝ} (hH : Real.exp 1 ≤ H) :
    ∃P:ℝ,2 ≤ P ∧
      (∀p:ℝ,P ≤ p → ∃q∈Icc p (Real.exp (p^2)),∀S:Solution unitDisk p q,S.v 0=H) ∧
      (∀p q:ℕ→ℝ,Tendsto p atTop atTop → ∀S:∀n,Solution unitDisk (p n) (q n),
        (∀ᶠn in atTop,p n ≤ q n) → (∀ᶠn in atTop,(S n).v 0=H) →
          PrescribedHeightPathConclusions H p q S) := by
  obtain ⟨P,hP,hex⟩ := actual_prescribed_height_exists hH
  refine ⟨P,hP,hex,?_⟩
  intro p q hp S horder hheight
  have hq : Tendsto q atTop atTop := tendsto_atTop_mono' atTop horder hp
  have hr := actual_exact_height_ratio_tendsto hH p q hp S horder hheight
  have hm := original_disk_all_path_masses.1 p q hp hq S
  exact ⟨hq,hr,actual_exact_height_first_peak hH p q hp S horder hheight,
    actual_exact_height_log_rate hH p q hp S horder hheight,
    actual_disk_energy_limit p q hp hq S,actual_disk_endpoint_energy_limit p q hp hq S hr,
    actual_disk_scaled_energy_tests p q hp hq S,hm.1,hm.2.2.2,hm.2.1,hm.2.2.1⟩

end PlanarPDE.DiskPrescribedHeight
