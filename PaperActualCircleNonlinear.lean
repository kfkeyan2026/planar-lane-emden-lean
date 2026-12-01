import PaperCircleNonlinearVanishing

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

/-- The original energy weak limits and actual Green bounds force the
scaled nonlinear energy uniformly to zero on a fixed atom-free circle. -/
theorem actual_circle_scaled_nonlinearEnergy_vanish (D : Domain)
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
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ,
      |P (p n) (q n)^2*nonlinearEnergy (p n) (q n) (Z n).u (Z n).v (physicalCircle a r θ)| < ε := by
  have hx (θ : ℝ) : physicalCircle a r θ ∈ sphere a r := by
    rw [mem_sphere,dist_eq_norm,physicalCircle_radius a hr.le]
  have hS : sphere a r ⊆ D.region := sphere_subset_closedBall.trans hball
  have hP (n : ℕ) : 0 ≤ P (p n) (q n) := by
    unfold P
    exact (div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))).le
  obtain ⟨M,hM,hb⟩ := actual_scaled_circle_C1_eventually_bounded D hg A p q hp hq hpt hqt
    Z hB hμ hν hKD α β hα hβ hαa hβa hr hball hSF
  have hsrc := compact_sources_vanish D p q hp hq hpt hqt Z hB hμ hν
    (isCompact_sphere a r) (fun x hx => subset_closure (hS hx)) (by
      intro b hb hbc
      have hn : (⟨b,hbc⟩ : closure D.region) ∉ A.points := fun h => hSF _ h hb
      rw [A.atomicV,A.atomicU]
      exact ⟨finite_dirac_sum_singleton_zero A.points _ hn,
        finite_dirac_sum_singleton_zero A.points _ hn⟩)
  have hh := scaled_nonlinearEnergy_uniform_vanish p q (fun n => P (p n) (q n))
    (fun n => (Z n).u) (fun n => (Z n).v) (range (physicalCircle a r)) hp hq hP
    (by rintro n x ⟨θ,rfl⟩; exact (Z n).positive_u _ (hS (hx θ)))
    (by rintro n x ⟨θ,rfl⟩; exact (Z n).positive_v _ (hS (hx θ)))
    (by
      refine ⟨M,hM,?_⟩
      filter_upwards [hb] with n hn
      rintro x ⟨θ,rfl⟩
      exact ⟨(hn θ).1,(hn θ).2.1⟩) (by
      intro ε hε
      filter_upwards [hsrc ε hε] with n hn
      rintro x ⟨θ,rfl⟩
      exact ⟨(hn _ ⟨hS (hx θ),hx θ⟩).2,(hn _ ⟨hS (hx θ),hx θ⟩).1⟩)
  intro ε hε
  filter_upwards [hh ε hε] with n hn θ
  exact hn _ ⟨θ,rfl⟩

end PlanarArxiv.Concentration
