import NormalizedBoundaryActualInversion
import NormalizedBoundaryGeometricTravel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PlanarPDE.NormalizedBoundary

/-- Actual C2 domain geometry supplies a common full reflection interval for
an open cone of directions, together with a genuine interior reflected point.
All choices precede any PDE or exponent. -/
theorem actual_centered_reflection_travel {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) {x : Plane}
    (hx : x∈closure Ω) (hg : C2GraphBoundaryAt Ω x) :
    ∃ D : CenteredInvertedBoundaryData Ω x,
      ∃ δ ε : ℝ,0<δ ∧ δ≤D.radius/4 ∧ 0<ε ∧
      (-D.radius < -D.radius+δ ∧ -D.radius+δ<0) ∧
      (∀e : Plane,‖e‖=1 → dist e ((-D.radius⁻¹) • (x-D.center))<ε →
        reflectionCap (centeredKelvinDomain Ω D.center D.radius) e (-D.radius)=∅ ∧
        ∀s∈Icc (-D.radius) (-D.radius+δ),
          MapsTo (planeReflection e s)
            (reflectionCap (centeredKelvinDomain Ω D.center D.radius) e s)
            (centeredKelvinDomain Ω D.center D.radius)) ∧
      planeReflection ((-D.radius⁻¹) • (x-D.center)) (-D.radius+δ/2) (x-D.center)
        ∈ centeredKelvinDomain Ω D.center D.radius := by
  obtain ⟨D⟩ := hg.centered_inverted_data hΩ hK hx
  obtain ⟨δ,hδ,hδR,ε,hε,htravel,hpoint⟩ :=
    compact_contact_actual_reflection_travel D.compact_closure D.radius_pos
      D.containing_ball D.strict_contact D.direction_unit D.direction_contact
      (D.smooth_at.of_le (by norm_num)) D.zero D.direction_positive D.domain_germ
  refine ⟨D,δ,ε,hδ,hδR,hε,⟨by linarith,by linarith [D.radius_pos]⟩,?_,hpoint⟩
  intro e he hnear
  refine ⟨?_,htravel e he hnear⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hyball := D.containing_ball (subset_closure hy.1)
  have hnorm : ‖y‖≤D.radius := by simpa only [mem_closedBall,dist_zero_right] using hyball
  have hi := (abs_le.mp (abs_real_inner_le_norm e y)).1
  rw [he,one_mul] at hi
  have hlt : ⟪e,y⟫_ℝ < -D.radius := hy.2
  linarith

end PlanarPDE.NormalizedBoundary
