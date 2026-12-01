import AllPathSourceRobinCutoff
import AllPathSourceRobinActualMass
import LinearPoissonScaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open EnergyGrowth NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The literal same solution divided by any constant retains its genuine
all-H01 Poisson equation and its actual closed C1 representative. In
particular this applies to the positive source masses and the energy. -/
theorem actual_solution_rescaled_poisson (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (Z : Solution D p q) (a b : ℝ) :
    IsH01Poisson D.region (fun x => (Z.v x)^p/a) (fun x => Z.u x/a) ∧
    IsH01Poisson D.region (fun x => (Z.u x)^q/b) (fun x => Z.v x/b) ∧
    ContDiffOn ℝ 1 (fun x => Z.u x/a) (closure D.region) ∧
    ContDiffOn ℝ 1 (fun x => Z.v x/b) (closure D.region) ∧
    EqOn (fun x => Z.u x/a) (fun _ => 0) (frontier D.region) ∧
    EqOn (fun x => Z.v x/b) (fun _ => 0) (frontier D.region) := by
  have hP := RadialPower.TubeUniqueness.classical_positive_pair_isH01Poisson D.isOpen
    (D.compact.isBounded.subset subset_closure) hg
    (by linarith : 1 < p) (by linarith : 1 < q)
    (fun x hx => (Z.smooth_u x hx).contDiffWithinAt)
    (fun x hx => (Z.smooth_v x hx).contDiffWithinAt)
    Z.continuous_u Z.continuous_v Z.boundary_u Z.boundary_v
    (fun x hx => ⟨Z.positive_u x hx,Z.positive_v x hx⟩)
    (fun x hx => ⟨Z.equation_u x hx,Z.equation_v x hx⟩)
  refine ⟨?_,?_,hP.2.2.1.div_const a,hP.2.2.2.div_const b,?_,?_⟩
  · simpa only [div_eq_mul_inv,mul_comm] using hP.1.const_mul D.isOpen a⁻¹
  · simpa only [div_eq_mul_inv,mul_comm] using hP.2.1.const_mul D.isOpen b⁻¹
  · intro x hx
    simp only [Z.boundary_u x hx,zero_div]
  · intro x hx
    simp only [Z.boundary_v x hx,zero_div]

/-- The exact conversion between source-mass and energy normalization.
The factor m/E is retained; a domain-only energy-normalized bound does not
hold for arbitrary solutions without an additional energy-path budget. -/
theorem cutoff_remainder_energy_bound {χ w : Plane → ℝ} {b m E G : ℝ}
    (hm : 0 < m) (hE : 0 < E) {x : Plane}
    (hbound : |(1-χ x)*((w x)^b/m)| ≤ G) :
    |(1-χ x)*((w x)^b/E)| ≤ G*(m/E) := by
  have he : (1-χ x)*((w x)^b/E) = (m/E)*((1-χ x)*((w x)^b/m)) := by
    field_simp
  rw [he,abs_mul,abs_of_pos (div_pos hm hE)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbound (div_pos hm hE).le

/-- A bounded positive mass/energy ratio gives the corresponding fixed
boundary remainder budget. This elementary conversion is used only after
the actual path budget has been proved. -/
theorem cutoff_remainder_energy_bound_of_mass_le {χ w : Plane → ℝ}
    {b m E G K : ℝ} (hm : 0 < m) (hE : 0 < E) (hG : 0 ≤ G)
    {x : Plane} (hbound : |(1-χ x)*((w x)^b/m)| ≤ G) (hmE : m ≤ K*E) :
    |(1-χ x)*((w x)^b/E)| ≤ G*K :=
  (cutoff_remainder_energy_bound hm hE hbound).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hE).mpr hmE) hG)

end PlanarPDE.AllPathSourceRobin
