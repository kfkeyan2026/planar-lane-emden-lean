import PaperAtomicCircleBounds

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

/-- On a fixed interior circle avoiding the actual atomic centers, the actual
scaled solutions and their coordinate derivatives are eventually uniformly
bounded. The bound is derived from the genuine paired Green convergence. -/
theorem actual_scaled_circle_C1_eventually_bounded (D : Domain)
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
    ∃ M > 0, ∀ᶠ n in atTop, ∀ θ : ℝ,
      |P (p n) (q n)*(Z n).u (physicalCircle a r θ)| ≤ M ∧
      |P (p n) (q n)*(Z n).v (physicalCircle a r θ)| ≤ M ∧
      ∀ j : Fin 2,
        |P (p n) (q n)*coordinatePartial (Z n).u j (physicalCircle a r θ)| ≤ M ∧
        |P (p n) (q n)*coordinatePartial (Z n).v j (physicalCircle a r θ)| ≤ M := by
  have hS : sphere a r ⊆ D.region := sphere_subset_closedBall.trans hball
  have hFD : ∀ b ∈ A.points, (b : Plane) ∈ D.region := fun b hb => hKD (A.centers b hb)
  have hreg (c : closure D.region → ℝ) (x : Plane) (hx : x ∈ sphere a r) :
      ContDiffAt ℝ 1 (fun z => ∑ b ∈ A.points, c b*Perron.green D hg z b) x :=
    (Perron.finite_green_harmonic_field D hg A.points Subtype.val c (hS hx)
      (fun b hb => ⟨hFD b hb,fun he => hSF b hb (he ▸ hx)⟩)).1.of_le (by norm_num)
  have hv := actual_green_pair_C0 D hg A p q hp hq hpt hqt Z hB hμ hν hKD α β hα hβ hαa hβa
    (isCompact_sphere a r) (fun _ hx => subset_closure (hS hx)) hSF
  have hd := actual_green_pair_interior_gradient D hg A p q hp hq hpt hqt Z hB hμ hν hKD α β hα hβ hαa hβa
    (isCompact_sphere a r) hS hSF
  obtain ⟨Mu,hMu,hUb⟩ := compact_scaled_C1_eventually_bounded (isCompact_sphere a r)
    (fun n => (Z n).u) (fun n => P (p n) (q n))
    (fun z => ∑ b ∈ A.points, (α : Measure (closure D.region)).real {b}*Perron.green D hg z b)
    (fun n x hx => ((Z n).smooth_u x (hS hx)).differentiableAt (by norm_num)) (hreg _)
    (by intro ε hε; filter_upwards [hv ε hε] with n hn x hx; exact (hn x hx).1)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).1)
  obtain ⟨Mv,hMv,hVb⟩ := compact_scaled_C1_eventually_bounded (isCompact_sphere a r)
    (fun n => (Z n).v) (fun n => P (p n) (q n))
    (fun z => ∑ b ∈ A.points, (β : Measure (closure D.region)).real {b}*Perron.green D hg z b)
    (fun n x hx => ((Z n).smooth_v x (hS hx)).differentiableAt (by norm_num)) (hreg _)
    (by intro ε hε; filter_upwards [hv ε hε] with n hn x hx; exact (hn x hx).2)
    (by intro ε hε; filter_upwards [hd ε hε] with n hn x hx; exact (hn x hx).2)
  refine ⟨Mu+Mv,add_pos hMu hMv,?_⟩
  filter_upwards [hUb,hVb] with n hn hm θ
  have hx : physicalCircle a r θ ∈ sphere a r := by
    rw [mem_sphere,dist_eq_norm,physicalCircle_radius a hr.le]
  have hu := hn _ hx
  have hv := hm _ hx
  exact ⟨hu.1.trans (le_add_of_nonneg_right hMv.le),
    hv.1.trans (le_add_of_nonneg_left hMu.le),fun j =>
      ⟨(hu.2 j).trans (le_add_of_nonneg_right hMv.le),
        (hv.2 j).trans (le_add_of_nonneg_left hMu.le)⟩⟩

end PlanarArxiv.Concentration
