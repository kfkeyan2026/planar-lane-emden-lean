import DiskAllPathEnergyMeasures

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarPDE.DiskAllPath
open LeastEnergy.Actual

/-- Full original arbitrary-path disk energy proposition, including both
endpoint scalings and the two literal weak energy-measure limits. The stronger
uniform quantitative bound from the proof is retained as well. -/
theorem original_disk_all_path_energy :
    (∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q →
      ∀ S : Solution unitDisk p q,
      (min p q)*solutionEnergy S ≤ C ∧
        |(2*p*q/(p+q))*solutionEnergy S-8*Real.pi*Real.exp 1| ≤
          C*Real.log (min p q)/(min p q)) ∧
    (∀ p q : ℕ → ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ S : ∀ n, Solution unitDisk (p n) (q n),
      Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (S n))
        atTop (𝓝 (8*Real.pi*Real.exp 1)) ∧
      (Tendsto (fun n => q n/p n) atTop atTop →
        Tendsto (fun n => p n*solutionEnergy (S n)) atTop (𝓝 (4*Real.pi*Real.exp 1))) ∧
      (Tendsto (fun n => p n/q n) atTop atTop →
        Tendsto (fun n => q n*solutionEnergy (S n)) atTop (𝓝 (4*Real.pi*Real.exp 1))) ∧
      (∀ ψ : Plane → ℝ, ContinuousOn ψ (closure unitDisk.region) →
        Tendsto (fun n => (2*p n*q n/(p n+q n))*
          (∫ x in unitDisk.region, ψ x*((S n).u x)^(q n+1)))
            atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0)) ∧
        Tendsto (fun n => (2*p n*q n/(p n+q n))*
          (∫ x in unitDisk.region, ψ x*((S n).v x)^(p n+1)))
            atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0)))) := by
  refine ⟨actual_disk_energy_quantitative,?_⟩
  intro p q hp hq S
  exact ⟨actual_disk_energy_limit p q hp hq S,
    actual_disk_endpoint_energy_limit p q hp hq S,
    actual_disk_opposite_endpoint_energy_limit p q hp hq S,
    actual_disk_scaled_energy_tests p q hp hq S⟩

end PlanarPDE.DiskAllPath
