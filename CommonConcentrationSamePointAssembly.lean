import CommonConcentrationOutputDirac
import CommonConcentrationScaledMeasures
import CommonConcentrationInteriorCompact

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.CommonConcentration
open NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Literal normalized and unnormalized energy measures on the closure,
all converging to the same point. -/
def CommonEnergyConcentrates {D : Domain} {p q : ℕ→ℝ}
    (Z : ∀n,Solution D (p n) (q n))
    (hp : ∀n,2≤p n) (hq : ∀n,2≤q n) (a : closure D.region) : Prop :=
  Tendsto (fun n=>domainPowerClosureProbability D (Z n).v (Z n).continuous_v
    (Z n).positive_v (p n+1) (by linarith [hp n])) atTop (𝓝 (diracProba a)) ∧
  Tendsto (fun n=>domainPowerClosureProbability D (Z n).u (Z n).continuous_u
    (Z n).positive_u (q n+1) (by linarith [hq n])) atTop (𝓝 (diracProba a)) ∧
  Tendsto (fun n=>Real.toNNReal (2*p n*q n/(p n+q n)) •
    domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
    atTop (𝓝 (Real.toNNReal (8*Real.pi*Real.exp 1) • (diracProba a).toFiniteMeasure)) ∧
  Tendsto (fun n=>Real.toNNReal (2*p n*q n/(p n+q n)) •
    domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
    atTop (𝓝 (Real.toNNReal (8*Real.pi*Real.exp 1) • (diracProba a).toFiniteMeasure))

theorem actual_common_energy_concentrates_of_input (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hinput : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v (Z n).continuous_v
      (Z n).positive_v (p n+1) (by linarith [hp n])) atTop (𝓝 (diracProba a))) :
    CommonEnergyConcentrates Z hp hq a := by
  have houtput := actual_output_concentrates_at_input_dirac D hg p q hp hq hpt hqt Z hEt a hinput
  have henergy (n : ℕ) := EnergyGrowth.classical_solution_energy_identity D hg
    (by linarith [hp n] : 1<p n) (by linarith [hq n] : 1<q n) (Z n)
  have hV : Tendsto (fun n=>(2*p n*q n/(p n+q n))*
      (∫x in D.region,((Z n).v x)^(p n+1))) atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    apply hEt.congr
    intro n
    rw [solutionEnergy,(henergy n).2.2.2.1]
  have hU : Tendsto (fun n=>(2*p n*q n/(p n+q n))*
      (∫x in D.region,((Z n).u x)^(q n+1))) atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    apply hEt.congr
    intro n
    rw [solutionEnergy,(henergy n).2.2.2.1,(henergy n).2.2.2.2]
  have hP (n : ℕ) : 0≤2*p n*q n/(p n+q n) :=
    (LeastEnergy.harmonic_exponent_normalization (hp n) (hq n)).1.le
  exact ⟨hinput,houtput,
    scaled_domain_powers_tendsto_dirac D (fun n=>(Z n).v) (fun n=>(Z n).continuous_v)
      (fun n=>(Z n).positive_v) (fun n=>p n+1) (fun n=>by linarith [hp n])
      (fun n=>2*p n*q n/(p n+q n)) hP hV hinput,
    scaled_domain_powers_tendsto_dirac D (fun n=>(Z n).u) (fun n=>(Z n).continuous_u)
      (fun n=>(Z n).positive_u) (fun n=>q n+1) (fun n=>by linarith [hq n])
      (fun n=>2*p n*q n/(p n+q n)) hP hU houtput⟩

end PlanarPDE.CommonConcentration
