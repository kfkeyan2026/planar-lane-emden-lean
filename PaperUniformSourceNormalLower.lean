import PaperSourceInteriorLower
import PaperTangentBallHopf
import PaperC2RollingBalls

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

/-- The interior half-disks of every fixed-radius rolling ball lie in
one compact core of the original domain. -/
theorem uniform_inner_half_ball_core (D : Domain) {r : ℝ} (hr : 0<r) :
    ∃S : Set E,IsCompact S ∧ S⊆D.region ∧
      ∀a : E,ball a r⊆D.region → closedBall a (r/2)⊆S := by
  let S := closure D.region∩{x:E | r/2 ≤ infDist x D.regionᶜ}
  have hS : IsCompact S := D.compact.inter_right
    (isClosed_le continuous_const (continuous_infDist_pt D.regionᶜ))
  have hSD : S⊆D.region := by
    intro x hx
    by_contra hn
    have hh : r/2 ≤ infDist x D.regionᶜ := hx.2
    rw [infDist_zero_of_mem hn] at hh
    linarith
  obtain ⟨b,hb⟩ := domain_frontier_nonempty D
  have hcomp : D.regionᶜ.Nonempty := ⟨b,by
    intro hbD
    exact hb.2 (D.isOpen.interior_eq.symm ▸ hbD)⟩
  refine ⟨S,hS,hSD,?_⟩
  intro a hball z hz
  have hzD : z∈D.region := hball (lt_of_le_of_lt hz (half_lt_self hr))
  refine ⟨subset_closure hzD,(le_infDist hcomp).mpr ?_⟩
  intro y hy
  have hya : r ≤ dist y a := le_of_not_gt (fun hh=>hy (hball hh))
  have htri := dist_triangle y z a
  rw [dist_comm y z] at htri
  change dist z a ≤ r/2 at hz
  linarith

/-- A domain-dependent positive source-to-normal-derivative estimate for
every actual solution. All bounds are uniform in p,q>=2 and the solution.
The derivative is the true closed-domain within derivative. -/
theorem actual_uniform_source_normal_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃r>0,∃c>0,
      (∀x∈frontier D.region,∃n:E,‖n‖=1 ∧
        ball (x-r•n) r⊆D.region ∧ ball (x+r•n) r⊆D.regionᶜ) ∧
      ∀x∈frontier D.region,∀n:E,‖n‖=1 → ball (x-r•n) r⊆D.region →
      ∀p q : ℝ,2 ≤ p → 2 ≤ q → ∀Z : Solution D p q,
        c*(∫y in D.region,(Z.v y)^p) ≤ -fderivWithin ℝ Z.u (closure D.region) x n ∧
        c*(∫y in D.region,(Z.u y)^q) ≤ -fderivWithin ℝ Z.v (closure D.region) x n := by
  obtain ⟨r,hr,hroll⟩ := Conformal.original_C2_uniform_rolling_balls hg D.isOpen
    (D.compact.isBounded.subset subset_closure)
  obtain ⟨S,hS,hSD,hcore⟩ := uniform_inner_half_ball_core D hr
  obtain ⟨k,hk,hinside⟩ := actual_solution_interior_source_lower D hg hconn hS hSD
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨r,hr,k/(r*Real.log 2),div_pos hk (mul_pos hr hlog),hroll,?_⟩
  intro x hx n hn hball p q hp hq Z
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  obtain ⟨hu,hv⟩ := BoundaryRegularity.solution_closed_C1 D hg hp0 hq0 Z
  have hUi := fun y hy => (hinside p q hp hq Z y (hcore _ hball hy)).1
  have hVi := fun y hy => (hinside p q hp hq Z y (hcore _ hball hy)).2
  have hU := interior_tangent_ball_normal_lower Z.continuous_u Z.smooth_u
    (fun y hy=>PlanarPDE.nonneg_on_closure D Z.positive_u Z.boundary_u hy)
    (fun y hy=>by
      have he := Z.equation_u y hy
      have hn := Real.rpow_nonneg (Z.positive_v y hy).le p
      linarith)
    hr hn hball hUi (Z.boundary_u x hx)
    (hu.differentiableOn one_ne_zero x (frontier_subset_closure hx))
  have hV := interior_tangent_ball_normal_lower Z.continuous_v Z.smooth_v
    (fun y hy=>PlanarPDE.nonneg_on_closure D Z.positive_v Z.boundary_v hy)
    (fun y hy=>by
      have he := Z.equation_v y hy
      have hn := Real.rpow_nonneg (Z.positive_u y hy).le q
      linarith)
    hr hn hball hVi (Z.boundary_v x hx)
    (hv.differentiableOn one_ne_zero x (frontier_subset_closure hx))
  constructor
  · convert hU using 1
    ring
  · convert hV using 1
    ring

end PlanarArxiv.BoundaryFlux
