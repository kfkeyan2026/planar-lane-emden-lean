import PaperActualCircleBounds
import PaperPowerBallLimit
import PaperScaledEnergyFlux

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

/-- At each original energy atom, both energy weights coincide. The proof
uses a fixed isolating interior disk, actual weak limits of the two power
densities, and the genuine vanishing scaled boundary flux. No exponent-ratio
assumption or pre-assumed equality of the two atomic masses is introduced. -/
theorem actual_atomic_energy_equality (D : Domain)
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

    : ∀ a ∈ A.points, A.weightU a=A.weightV a := by
  classical
  have hP (n : ℕ) : 0 < P (p n) (q n) := by
    unfold P
    exact div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))
  have hPt : Tendsto (fun n => P (p n) (q n)) atTop atTop :=
    PlanarPDE.EnergyBoundary.harmonic_parameter_tendsto hpt hqt
  have hmass : 0 < atomMass := by unfold atomMass; positivity
  intro a ha
  obtain ⟨r,hr,hball,hsep₀⟩ := finite_interior_isolating_radius D.isOpen
    (A.points.image Subtype.val) (hKD (A.centers a ha))
  have hsep : ∀ z ∈ A.points, z ≠ a → r < dist z a := by
    intro z hz hza
    exact hsep₀ z (Finset.mem_image.mpr ⟨z,hz,rfl⟩) (fun he => hza (Subtype.ext he))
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
  have hbound := actual_scaled_circle_C1_eventually_bounded D hg A p q hp hq hpt hqt
    Z hB hμ hν hKD α β hα hβ hαa hβa hr hball hSF
  have hzero := solution_scaled_energy_difference_tendsto_zero D p q hp hq Z
    (fun n => P (p n) (q n)) hP hPt hr hball hbound
  have hU := scaled_power_closedBall_limit D (fun n => (Z n).u)
    (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u)
    (fun n => q n+1) (fun n => P (p n) (q n)) (fun n => by linarith [hq n])
    (fun n => (hP n).le) hν A.points A.weightU A.atomicU ha
    (hmass.le.trans (A.lowerU a ha)) hr hball hsep
  have hV := scaled_power_closedBall_limit D (fun n => (Z n).v)
    (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v)
    (fun n => p n+1) (fun n => P (p n) (q n)) (fun n => by linarith [hp n])
    (fun n => (hP n).le) hμ A.points A.weightV A.atomicV ha
    (hmass.le.trans (A.lowerV a ha)) hr hball hsep
  have hdiff : Tendsto (fun n => P (p n) (q n)*
      ((∫ x in closedBall (a : Plane) r, (Z n).u x^(q n+1))-
        (∫ x in closedBall (a : Plane) r, (Z n).v x^(p n+1))))
      atTop (𝓝 (A.weightU a-A.weightV a)) := by
    convert hU.sub hV using 1
    funext n
    ring
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)

end PlanarArxiv.Concentration
