import PaperActualVectorStress
import PaperVectorStressZero
import PaperActualCircleNonlinear
import PaperPerronVectorStress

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

/-- The limiting actual Green pair has zero translation stress on every
fixed atom-free interior circle: both limits come from the same real solutions. -/
theorem actual_green_pair_circleStress_zero (D : Domain)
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

    {a : Plane} {r : ℝ} (hr : 0 < r) (hball : closedBall a r ⊆ D.region)
    (hSF : ∀ z ∈ A.points, (z : Plane) ∉ sphere a r) :
    circleStressFlux a r
      (DeGiorgi.smoothGradField (fun x => ∑ b ∈ A.points,
        (α : Measure (closure D.region)).real {b}*Perron.green D hg x b))
      (DeGiorgi.smoothGradField (fun x => ∑ b ∈ A.points,
        (β : Measure (closure D.region)).real {b}*Perron.green D hg x b))=0 := by
  exact tendsto_nhds_unique
    (actual_green_pair_circleStress_tendsto D hg A p q hp hq hpt hqt Z hB hμ hν hKD
      α β hα hβ hαa hβa hr hball hSF)
    (solution_scaled_circleStress_tendsto_zero D p q (fun n => P (p n) (q n)) hp hq Z hr hball
      (actual_circle_scaled_nonlinearEnergy_vanish D hg A p q hp hq hpt hqt Z hB hμ hν hKD
        α β hα hβ hαa hβa hr hball hSF))

/-- Original-assumption weighted Robin balance at every actual source atom.
The radius and all stress premises are derived, not assumed. -/
theorem actual_weighted_robin_balance (D : Domain)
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

    {i : closure D.region} (hi : i ∈ A.points) :
    ((α : Measure (closure D.region)).real {i}*(β : Measure (closure D.region)).real {i}) •
        DeGiorgi.smoothGradField (Perron.robinValue D hg) i =
      ∑ j ∈ A.points.erase i,
        ((α : Measure (closure D.region)).real {i}*(β : Measure (closure D.region)).real {j}+
         (β : Measure (closure D.region)).real {i}*(α : Measure (closure D.region)).real {j}) •
          DeGiorgi.smoothGradField (fun x => Perron.green D hg x j) i := by
  classical
  have hFD : ∀ b ∈ A.points, (b : Plane) ∈ D.region := fun b hb => hKD (A.centers b hb)
  have hsep : ∀ j ∈ A.points.erase i, (i : Plane) ≠ (j : Plane) := by
    intro j hj he
    exact (Finset.mem_erase.mp hj).1 (Subtype.ext he.symm)
  obtain ⟨R,hR,hball,hother,hstress⟩ := Perron.finite_green_pair_local_circle_stress D hg
    A.points Subtype.val (fun b => (α : Measure (closure D.region)).real {b})
    (fun b => (β : Measure (closure D.region)).real {b}) hi hFD hsep
  have hhalf : 0 < R/2 := half_pos hR
  have hballhalf : closedBall (i : Plane) (R/2) ⊆ D.region :=
    (closedBall_subset_closedBall (half_le_self hR.le)).trans hball
  have hSF : ∀ j ∈ A.points, (j : Plane) ∉ sphere (i : Plane) (R/2) := by
    intro j hj hs
    by_cases he : j=i
    · subst j
      have hh := mem_sphere.mp hs
      simp only [dist_self] at hh
      linarith
    · exact hother j (Finset.mem_erase.mpr ⟨he,hj⟩)
        ((closedBall_subset_closedBall (half_le_self hR.le)) (sphere_subset_closedBall hs))
  have hz := actual_green_pair_circleStress_zero D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa hhalf hballhalf hSF
  exact sub_eq_zero.mp ((hstress (R/2) hhalf (half_lt_self hR)).symm.trans hz)

end PlanarArxiv.Concentration
