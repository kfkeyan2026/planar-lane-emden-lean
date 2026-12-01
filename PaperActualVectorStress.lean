import PaperVectorCircleLimit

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

/-- The actual scaled positive solutions converge in true stress flux to the
actual atomic Perron Green pair on each fixed interior circle avoiding poles. -/
theorem actual_green_pair_circleStress_tendsto (D : Domain)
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
    Tendsto (fun n => circleStressFlux a r
      (DeGiorgi.smoothGradField (fun x => P (p n) (q n)*(Z n).u x))
      (DeGiorgi.smoothGradField (fun x => P (p n) (q n)*(Z n).v x))) atTop
      (𝓝 (circleStressFlux a r
        (DeGiorgi.smoothGradField (fun x => ∑ b ∈ A.points,
          (α : Measure (closure D.region)).real {b}*Perron.green D hg x b))
        (DeGiorgi.smoothGradField (fun x => ∑ b ∈ A.points,
          (β : Measure (closure D.region)).real {b}*Perron.green D hg x b)))) := by
  have hS : sphere a r ⊆ D.region := sphere_subset_closedBall.trans hball
  have hFD : ∀ b ∈ A.points, (b : Plane) ∈ D.region := fun b hb => hKD (A.centers b hb)
  have hreg (c : closure D.region → ℝ) (x : Plane) (hx : x ∈ sphere a r) :
      ContDiffAt ℝ 1 (fun z => ∑ b ∈ A.points, c b*Perron.green D hg z b) x :=
    (Perron.finite_green_harmonic_field D hg A.points Subtype.val c (hS hx)
      (fun b hb => ⟨hFD b hb,fun he => hSF b hb (he ▸ hx)⟩)).1.of_le (by norm_num)
  exact circleStressFlux_tendsto_of_uniform_derivative hr _ _ _ _
    (fun n x hx => contDiffAt_const.mul (((Z n).smooth_u x (hS hx)).of_le (by norm_num)))
    (fun n x hx => contDiffAt_const.mul (((Z n).smooth_v x (hS hx)).of_le (by norm_num)))
    (hreg _) (hreg _)
    (actual_green_pair_interior_gradient D hg A p q hp hq hpt hqt Z hB hμ hν hKD
      α β hα hβ hαa hβa (isCompact_sphere a r) hS hSF)

end PlanarArxiv.Concentration
