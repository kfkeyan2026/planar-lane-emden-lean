import ProjectionBoundaryAnnulus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RadialPower.ProjectionSpatial

def centreBump (ξ : Plane) (d : ℝ) (hd : 0 < d) : ContDiffBump ξ where
  rIn := d / 4
  rOut := d / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def exteriorCutoff (ξ : Plane) (d : ℝ) (hd : 0 < d) (x : Plane) : ℝ :=
  1 - centreBump ξ d hd x

theorem exteriorCutoff_mem_Icc (ξ : Plane) (d : ℝ) (hd : 0 < d)
    (x : Plane) :
    exteriorCutoff ξ d hd x ∈ Icc (0 : ℝ) 1 := by
  have h₀ := (centreBump ξ d hd).nonneg (x := x)
  have h₁ := (centreBump ξ d hd).le_one (x := x)
  change 0 ≤ 1 - centreBump ξ d hd x ∧
    1 - centreBump ξ d hd x ≤ 1
  constructor <;> linarith

theorem exteriorCutoff_eq_one {ξ x : Plane} {d : ℝ} (hd : 0 < d)
    (hx : d / 2 ≤ ‖x - ξ‖) :
    exteriorCutoff ξ d hd x = 1 := by
  have hdist : (centreBump ξ d hd).rOut ≤ dist x ξ := by
    change d / 2 ≤ dist x ξ
    simpa only [dist_eq_norm] using hx
  unfold exteriorCutoff
  rw [(centreBump ξ d hd).zero_of_le_dist hdist]
  simp

theorem exterior_product_contDiff {ξ : Plane} {d : ℝ} (hd : 0 < d)
    {n : ℕ∞} {f : Plane → ℝ}
    (hf : ∀ x : Plane, x ≠ ξ → ContDiffAt ℝ n f x) :
    ContDiff ℝ n (fun x => exteriorCutoff ξ d hd x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = ξ
  · subst x
    have hball : ξ ∈ Metric.ball ξ (centreBump ξ d hd).rIn := by
      simp only [Metric.mem_ball, dist_self]
      exact (centreBump ξ d hd).rIn_pos
    have hone := (centreBump ξ d hd).eventuallyEq_one_of_mem_ball hball
    have hzero : ContDiffAt ℝ n (fun _ : Plane => (0 : ℝ)) ξ :=
      contDiffAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [hone] with y hy
    change centreBump ξ d hd y = 1 at hy
    simp [exteriorCutoff, hy]
  · have hbump : ContDiffAt ℝ n (fun y => centreBump ξ d hd y) x :=
      (centreBump ξ d hd).contDiffAt
    have hone : ContDiffAt ℝ n (fun _ : Plane => (1 : ℝ)) x :=
      contDiffAt_const
    change ContDiffAt ℝ n
      (fun y => (1 - centreBump ξ d hd y) * f y) x
    exact (hone.sub hbump).mul (hf x hx)

theorem exterior_product_eq_on_boundary {Ω : Set Plane} (hΩ : IsOpen Ω)
    {ξ : Plane} {d : ℝ} (hd : 0 < d)
    (hball : Metric.ball ξ d ⊆ Ω) (f : Plane → ℝ) :
    EqOn (fun x => exteriorCutoff ξ d hd x * f x) f (frontier Ω) := by
  intro x hx
  have hdist : d ≤ ‖x - ξ‖ :=
    boundary_distance_of_interior_ball hΩ hball hx
  have hhalf : d / 2 ≤ ‖x - ξ‖ := by
    linarith
  change exteriorCutoff ξ d hd x * f x = f x
  rw [exteriorCutoff_eq_one hd hhalf, one_mul]

end RadialPower.ProjectionSpatial

#print axioms RadialPower.ProjectionSpatial.exteriorCutoff_mem_Icc
#print axioms RadialPower.ProjectionSpatial.exteriorCutoff_eq_one
#print axioms RadialPower.ProjectionSpatial.exterior_product_contDiff
#print axioms RadialPower.ProjectionSpatial.exterior_product_eq_on_boundary
