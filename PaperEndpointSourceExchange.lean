import PaperEndpointSourceCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open RadialPower.ProjectedLinear RadialPower.ReducedEquations
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The opposite endpoint follows by exchanging the actual two equations,
their common atomic energy data, and their actual source measures. -/
theorem actual_endpoint_source_coefficients_opposite (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {K : Set Plane} {L : ℝ} (A : AtomicEnergyData D K L)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B)
    (hμ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 A.measureV))
    (hν : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 A.measureU))
    (hKD : K ⊆ D.region)
    (α β : FiniteMeasure (closure D.region))
    (hα : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n) (hp n)) atTop (𝓝 α))
    (hβ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n) (hq n)) atTop (𝓝 β))
    (hαa : (α : Measure (closure D.region))=
      ∑ a ∈ A.points, ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a)
    (hβa : (β : Measure (closure D.region))=
      ∑ a ∈ A.points, ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a)

    (hratio : Tendsto (fun n => p n/q n) atTop atTop) :
    ∀ a ∈ A.points,
      (α : Measure (closure D.region)).real {a}=A.weightU a ∧
      (β : Measure (closure D.region)).real {a}=8*Real.pi := by
  let A' : AtomicEnergyData D K L := {
    points := A.points
    nonempty := A.nonempty
    centers := A.centers
    weightU := A.weightV
    weightV := A.weightU
    lowerU := A.lowerV
    lowerV := A.lowerU
    sumU := A.sumV
    sumV := A.sumU
    cardinal := A.cardinal
    measureU := A.measureV
    measureV := A.measureU
    atomicU := A.atomicV
    atomicV := A.atomicU }
  have hP (n : ℕ) : P (q n) (p n)=P (p n) (q n) := by
    unfold P
    ring
  have hB' (n : ℕ) : P (q n) (p n)*solutionEnergy (Z n).exchange ≤ B := by
    rw [hP n,LeastEnergy.solutionEnergy_exchange]
    exact hB n
  have h := actual_endpoint_source_coefficients D hg A' q p hq hp hqt hpt
    (fun n => (Z n).exchange) hB'
    (by simpa only [hP,Solution.exchange] using hν)
    (by simpa only [hP,Solution.exchange] using hμ) hKD β α
    (by simpa only [hP,Solution.exchange] using hβ)
    (by simpa only [hP,Solution.exchange] using hα) hβa hαa hratio
  intro a ha
  have he := actual_atomic_energy_equality D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa a ha
  exact ⟨(h a ha).2.trans he.symm,(h a ha).1⟩

end PlanarArxiv.Concentration
