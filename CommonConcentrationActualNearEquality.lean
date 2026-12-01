import CommonConcentrationNearEquality
import CommonConcentrationActualPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.CommonConcentration
open GreenQuotient LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- One domain radius yields actual Young near equality along every
asymptotically least-energy exponent path. Neither near equality nor
divergence of the kernel norm is an input. -/
theorem actual_energy_kernel_near_equality (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x) :
    ∃ R : ℝ, 0<R ∧
      (∀x∈closure D.region,∀y∈closure D.region,‖x-y‖<R) ∧
      ∀p q : ℕ→ℝ, ∀_hp : ∀n,2≤p n, ∀_hq : ∀n,2≤q n,
      Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀S : ∀n,Solution D (p n) (q n),
      Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (S n))
        atTop (𝓝 (8*Real.pi*Real.exp 1)) →
      let σ := fun n=>1/(p n+1)+1/(q n+1)
      let E := fun n=>solutionEnergy (S n)
      let C := fun n=>lpNorm (logKernel R) (ENNReal.ofReal (1/σ n)) volume
      Tendsto (fun n=>(E n)^(-(1-σ n))/C n) atTop (𝓝 1) ∧
        Tendsto C atTop atTop ∧
        Tendsto (fun n=>4*Real.pi*Real.exp 1*σ n*C n) atTop (𝓝 1) := by
  obtain ⟨R,hR,hdiam,hpot⟩ := actual_normalized_source_potential D hg
  refine ⟨R,hR,hdiam,?_⟩
  intro p q hp hq hpt hqt S hEt
  dsimp only
  let σ := fun n=>1/(p n+1)+1/(q n+1)
  let E := fun n=>solutionEnergy (S n)
  let C := fun n=>lpNorm (logKernel R) (ENNReal.ofReal (1/σ n)) volume
  let A := fun n=>(E n)^(-(1-σ n))
  have hσ (n : ℕ) : 0<σ n := (exponent_sigma_bounds (hp n) (hq n)).1
  have hσu (n : ℕ) : σ n≤(2:ℝ)/3 := (exponent_sigma_bounds (hp n) (hq n)).2
  have hE (n : ℕ) : 0<E n := (actual_normalized_energy_source D hg (hp n) (hq n) (S n)).1
  have hA (n : ℕ) : 0<A n := Real.rpow_pos_of_pos (hE n) _
  have hAC (n : ℕ) : A n≤C n := (hpot (hp n) (hq n) (S n)).2
  have hC (n : ℕ) : 0<C n := (hA n).trans_le (hAC n)
  have hσt : Tendsto σ atTop (𝓝 0) := exponent_sigma_tendsto_zero hpt hqt
  have hratio := energy_sigma_ratio_limit hp hq hpt hqt hEt
  have hAt := (scaled_energy_power_limit
    (by positivity : 0<4*Real.pi*Real.exp 1) hσ hE hσt hratio).2
  have hbounds := norm_ratio_from_scaled_bounds
    (by positivity : 0<4*Real.pi*Real.exp 1) hσ hC hAC
    (fun n=>scaled_kernel_upper hR (hσ n) (hσu n)) hAt
    (scaled_kernel_upper_limit R hσ hσt)
  exact ⟨hbounds.2,norm_tendsto_infinity_of_scaled_limit
    (by positivity : 0<4*Real.pi*Real.exp 1) hσ hσt hbounds.1,hbounds.1⟩

end PlanarPDE.CommonConcentration
