import TorsionBounds
import ComponentComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter InnerProductSpace DifferentialGeometry.Analysis
open scoped Topology

namespace PlanarPDE

/-- Nonnegativity follows from the torsion equation and zero boundary
values by comparing the zero function with the torsion solution. -/
theorem Torsion.nonneg_on_closure {D : Domain} (t : Torsion D) :
    ∀ x ∈ closure D.region, 0 ≤ t.τ x := by
  have h := torsion_comparison t (a := fun _ => 0) (C := 1)
    continuousOn_const (fun _ _ => contDiffAt_const) (fun _ _ => rfl)
    (by intro x hx; simp)
  intro x hx
  simpa only [one_mul] using h x hx

/-- Strict positivity in the domain uses the sign of the actual Laplacian
at a local minimum, after nonnegativity has been proved. -/
theorem Torsion.positive {D : Domain} (t : Torsion D) :
    ∀ x ∈ D.region, 0 < t.τ x := by
  intro x hx
  by_contra hn
  have hzero : t.τ x = 0 := le_antisymm (le_of_not_gt hn)
    (t.nonneg_on_closure x (subset_closure hx))
  have hmin : IsLocalMin t.τ x := by
    change ∀ᶠ y in 𝓝 x, t.τ x ≤ t.τ y
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [hzero]
    exact t.nonneg_on_closure y (subset_closure hy)
  have hΔ := laplacian_nonneg_of_localMin (t.smooth x hx) hmin
  have heq := t.equation x hx
  linarith

/-- The torsion infinity norm equals its actual positive peak. -/
theorem Torsion.uniformNorm_eq_peak {D : Domain} (t : Torsion D) :
    uniformNorm D t.τ = peak D t.τ :=
  uniformNorm_eq_peak_of_nonneg t.nonneg_on_closure

theorem Torsion.peak_pos {D : Domain} (t : Torsion D) :
    0 < peak D t.τ := PlanarPDE.peak_pos D t.continuous t.positive

theorem Torsion.uniformNorm_pos {D : Domain} (t : Torsion D) :
    0 < uniformNorm D t.τ := by
  rw [t.uniformNorm_eq_peak]
  exact t.peak_pos

/-- The manuscript's torsion lower bounds stated using its infinity norms,
with each norm defined as the supremum of the absolute value on the closure. -/
theorem Solution.torsion_norm_lower_bounds {D : Domain} {p q : ℝ}
    (s : Solution D p q) (t : Torsion D) (hp : 1 < p) (hq : 1 < q) :
    (uniformNorm D t.τ) ^ (-(p + 1) / (p * q - 1)) ≤ uniformNorm D s.u ∧
    (uniformNorm D t.τ) ^ (-(q + 1) / (p * q - 1)) ≤ uniformNorm D s.v := by
  simpa only [t.uniformNorm_eq_peak, s.uniformNorm_u, s.uniformNorm_v] using
    s.torsion_peak_lower_bounds t hp hq

end PlanarPDE

#print axioms PlanarPDE.Torsion.nonneg_on_closure
#print axioms PlanarPDE.Torsion.positive
#print axioms PlanarPDE.Torsion.uniformNorm_eq_peak
#print axioms PlanarPDE.Torsion.peak_pos
#print axioms PlanarPDE.Torsion.uniformNorm_pos
#print axioms PlanarPDE.Solution.torsion_norm_lower_bounds
