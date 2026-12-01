import ProjectionPhysicalHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionSpatial

/-- A bounded domain has one outer radius for all centres and all closure points. -/
theorem bounded_domain_uniform_radius {Ω : Set Plane} (hΩ : Bornology.IsBounded Ω) :
    ∃ R : ℝ, 0 < R ∧ ∀ ξ ∈ Ω, ∀ x ∈ closure Ω, ‖x-ξ‖ ≤ R := by
  obtain ⟨r,hr,hball⟩ := hΩ.closure.subset_closedBall_lt 0 (0 : Plane)
  refine ⟨2*r,by positivity,?_⟩
  intro ξ hξ x hx
  have hxnorm : ‖x‖ ≤ r := by simpa using hball hx
  have hξnorm : ‖ξ‖ ≤ r := by simpa using hball (subset_closure hξ)
  exact (norm_sub_le x ξ).trans (by linarith)

/-- An interior ball forces every actual boundary point to lie outside that ball. -/
theorem boundary_distance_of_interior_ball {Ω : Set Plane} (hΩ : IsOpen Ω)
    {ξ x : Plane} {d : ℝ} (hball : Metric.ball ξ d ⊆ Ω) (hx : x ∈ frontier Ω) :
    d ≤ ‖x-ξ‖ := by
  have hxnot : x ∉ Ω := (hΩ.frontier_eq ▸ hx).2
  by_contra h
  apply hxnot
  apply hball
  simpa [Metric.mem_ball, dist_eq_norm] using (lt_of_not_ge h)

end RadialPower.ProjectionSpatial

namespace RadialPower.ProjectionCell
open ProjectionSpatial

/-- The actual physical remainder restricted to the entire boundary has common
ambient derivative and Hessian Holder bounds. This does not assert a boundary
chart norm, a harmonic extension, or global Schauder regularity. -/
theorem actual_boundary_remainder_holder {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    {k₀ k₁ m l u d E α : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ ξ ∈ Ω, Metric.ball ξ d ⊆ Ω →
      (∀ x ∈ frontier Ω,
        ContDiffAt ℝ 3 (physicalRemainderU a ell ξ) x ∧
        ContDiffAt ℝ 3 (physicalRemainderV a ell ξ) x ∧
        ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x‖+
          ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x‖ ≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
      ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
        ‖iteratedFDeriv ℝ 2 (physicalRemainderU a ell ξ) y-
          iteratedFDeriv ℝ 2 (physicalRemainderU a ell ξ) x‖+
        ‖iteratedFDeriv ℝ 2 (physicalRemainderV a ell ξ) y-
          iteratedFDeriv ℝ 2 (physicalRemainderV a ell ξ) x‖ ≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p*‖y-x‖^α := by
  obtain ⟨R,hR,hradius⟩ := bounded_domain_uniform_radius hΩbdd
  obtain ⟨P,C,hP,hC,hest⟩ := actual_physical_remainder_holder
    (R := R) hJ hk₀ hk hm hd hE hα hα1
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp1,hq1,hstart,ha⟩ := hest p κ s ell hp hκ hs hell
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a ξ hξ hball
  obtain ⟨hjets,hholder⟩ := ha a ξ
  have hlow (x : Plane) (hx : x ∈ frontier Ω) : d ≤ ‖x-ξ‖ :=
    boundary_distance_of_interior_ball hΩ hball hx
  have hhigh (x : Plane) (hx : x ∈ frontier Ω) : ‖x-ξ‖ ≤ R :=
    hradius ξ hξ x (frontier_subset_closure hx)
  exact ⟨fun x hx => hjets x (hlow x hx) (hhigh x hx),
    fun x hx y hy => hholder x y (hlow x hx) (hhigh x hx) (hlow y hy) (hhigh y hy)⟩

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionSpatial.bounded_domain_uniform_radius
#print axioms RadialPower.ProjectionSpatial.boundary_distance_of_interior_ball
#print axioms RadialPower.ProjectionCell.actual_boundary_remainder_holder
