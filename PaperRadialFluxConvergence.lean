import PaperScaledRadialIdentity
import PaperActualCircleNonlinear
import PaperAtomicEnergyEquality
import PaperPohozaevMassLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open RadialPower.ProjectedLinear RadialPower.ReducedEquations RadialPower.ReversePohozaev
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The actual scaled pair has the finite Green pair's scalar cross-flux
as its limit on every fixed isolated interior circle. -/
theorem actual_scaled_pair_cross_flux_limit (D : Domain)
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
    Tendsto (fun n => actualCrossFlux (fun z => P (p n) (q n)*(Z n).u z)
      (fun z => P (p n) (q n)*(Z n).v z) a r) atTop
      (𝓝 (actualCrossFlux
        (fun z => ∑ b ∈ A.points, (α : Measure (closure D.region)).real {b}*Perron.green D hg z b)
        (fun z => ∑ b ∈ A.points, (β : Measure (closure D.region)).real {b}*Perron.green D hg z b) a r)) := by
  have hS : sphere a r ⊆ D.region := sphere_subset_closedBall.trans hball
  have hFD : ∀ b ∈ A.points, (b : Plane) ∈ D.region := fun b hb => hKD (A.centers b hb)
  have hreg (c : closure D.region → ℝ) (x : Plane) (hx : x ∈ sphere a r) :
      ContDiffAt ℝ 1 (fun z => ∑ b ∈ A.points, c b*Perron.green D hg z b) x :=
    (Perron.finite_green_harmonic_field D hg A.points Subtype.val c (hS hx)
      (fun b hb => ⟨hFD b hb,fun he => hSF b hb (he ▸ hx)⟩)).1.of_le (by norm_num)
  have hd := actual_green_pair_interior_gradient D hg A p q hp hq hpt hqt Z hB hμ hν hKD α β hα hβ hαa hβa
    (isCompact_sphere a r) hS hSF
  exact fixed_circle_cross_flux_limit hr _ _ _ _
    (fun n x hx => contDiffAt_const.mul (((Z n).smooth_u x (hS hx)).of_le (by norm_num)))
    (fun n x hx => contDiffAt_const.mul (((Z n).smooth_v x (hS hx)).of_le (by norm_num)))
    (hreg _) (hreg _)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).1)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).2)

/-- The true fixed-radius radial Pohozaev limit equals four times the
common energy atom, with no convergence assumption on the exponent ratio. -/
theorem actual_fixed_circle_radial_mass (D : Domain)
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

    {a : closure D.region} (ha : a ∈ A.points) {r : ℝ}
    (hr : 0 < r) (hball : closedBall (a : Plane) r ⊆ D.region)
    (hsep : ∀ z ∈ A.points, z ≠ a → r < dist z a) :
    actualCrossFlux
      (fun z => ∑ b ∈ A.points, (α : Measure (closure D.region)).real {b}*Perron.green D hg z b)
      (fun z => ∑ b ∈ A.points, (β : Measure (closure D.region)).real {b}*Perron.green D hg z b)
      a r=4*A.weightU a := by
  have hP (n : ℕ) : 0 ≤ P (p n) (q n) := by
    unfold P
    exact (div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))).le
  have hmass : 0 < atomMass := by unfold atomMass; positivity
  have heq := actual_atomic_energy_equality D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa a ha
  have hSF : ∀ z ∈ A.points, (z : Plane) ∉ sphere (a : Plane) r := by
    intro z hz hzs
    have he := mem_sphere.mp hzs
    by_cases hza : z=a
    · subst z
      simp only [dist_self] at he
      linarith
    · have hd := hsep z hz hza
      change r < dist (z : Plane) (a : Plane) at hd
      linarith
  have hU := scaled_power_closedBall_limit D (fun n => (Z n).u)
    (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u)
    (fun n => q n+1) (fun n => P (p n) (q n)) (fun n => by linarith [hq n])
    hP hν A.points A.weightU A.atomicU ha
    (hmass.le.trans (A.lowerU a ha)) hr hball hsep
  have hV := scaled_power_closedBall_limit D (fun n => (Z n).v)
    (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v)
    (fun n => p n+1) (fun n => P (p n) (q n)) (fun n => by linarith [hp n])
    hP hμ A.points A.weightV A.atomicV ha
    (hmass.le.trans (A.lowerV a ha)) hr hball hsep
  rw [←heq] at hV
  have hbulk := solution_pohozaev_bulk_limit D p q hp hq hpt hqt Z hball hU hV
  have hcross := actual_scaled_pair_cross_flux_limit D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa hr hball hSF
  have henergy := actual_circle_scaled_nonlinearEnergy_vanish D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa hr hball hSF
  have hzero := circle_integral_zero_of_uniform_zero (r^2)
    (fun n θ => P (p n) (q n)^2*nonlinearEnergy (p n) (q n) (Z n).u (Z n).v
      (physicalCircle a r θ)) henergy
  have hsum := hcross.add hzero
  simp only [add_zero] at hsum
  have hactual := hsum.congr' (Eventually.of_forall (fun n =>
    solution_scaled_radial_identity D (hp n) (hq n) (Z n) (P (p n) (q n)) hr hball))
  exact tendsto_nhds_unique hactual hbulk

end PlanarArxiv.Concentration
