import PaperRadialFluxConvergence
import PaperScalarPoleMass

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

/-- The two literal source coefficients have the exact product at every original energy atom. -/
theorem actual_atomic_source_mass_product (D : Domain)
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


    {a : closure D.region} (ha : a ∈ A.points) :
    (α : Measure (closure D.region)).real {a}*(β : Measure (closure D.region)).real {a}=
      8*Real.pi*A.weightU a := by
  classical
  apply finite_green_mass_product_of_local_flux D hg A.points Subtype.val
    (fun b => (α : Measure (closure D.region)).real {b})
    (fun b => (β : Measure (closure D.region)).real {b}) ha
    (fun b hb => hKD (A.centers b hb))
    (fun b hb he => (Finset.mem_erase.mp hb).1 (Subtype.ext he.symm))
  intro r hr hball hsep
  have h := actual_fixed_circle_radial_mass D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa ha hr hball (fun b hb hba => hsep b (Finset.mem_erase.mpr ⟨hba,hb⟩))
  exact h

end PlanarArxiv.Concentration
