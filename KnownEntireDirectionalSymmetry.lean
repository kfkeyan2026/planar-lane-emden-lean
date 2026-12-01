import KnownEntireActualContinuation
import KnownEntireCriticalPlane
import KnownEntireCommonCenter

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary

/-- Every direction has a common critical reflection plane, with strict
comparison at every preceding plane. No symmetry assumption is used. -/
theorem actual_finite_mass_entire_pair_directional_symmetry {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀ x, -Laplacian.laplacian u x = Real.exp (v x))
    (hpv : ∀ x, -Laplacian.laplacian v x = Real.exp (u x))
    (hiu : Integrable (fun x => Real.exp (u x)))
    (hiv : Integrable (fun x => Real.exp (v x))) :
    ∀ e : Plane, ‖e‖ = 1 → ∃ s : ℝ,
      (∀ x, u (planeReflection e s x) = u x ∧ v (planeReflection e s x) = v x) ∧
      (∀ t < s, ∀ x, ⟪e,x⟫_ℝ < t →
        u x < u (planeReflection e t x) ∧ v x < v (planeReflection e t x)) := by
  obtain ⟨R,_,hstart⟩ := actual_entire_initial_planes hu hv hpu hpv hiu hiv
  obtain ⟨hinf,_,⟨x₀,hmax⟩,_⟩ :=
    actual_entire_pair_negative_infinity_and_maximum hu hv hpu hpv hiu hiv
  intro e he
  exact critical_reflection_plane_exists hu hv hpu hpv hinf hmax he
    ⟨-R,fun t ht => hstart e he t ht⟩
    (fun _ hs => actual_strict_reflection_continuation hu hv hpu hpv hiu hiv he hs)

/-- Arbitrary finite-mass entire pairs have one common radial center and
both components decrease strictly along every outward ray. -/
theorem actual_finite_mass_entire_pair_common_center {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀ x, -Laplacian.laplacian u x = Real.exp (v x))
    (hpv : ∀ x, -Laplacian.laplacian v x = Real.exp (u x))
    (hiu : Integrable (fun x => Real.exp (u x)))
    (hiv : Integrable (fun x => Real.exp (v x))) :
    ∃ c : Plane,
      (∀ x y : Plane, ‖x-c‖ = ‖y-c‖ → u x = u y ∧ v x = v y) ∧
      (∀ e : Plane, ‖e‖ = 1 → ∀ r s : ℝ, 0 ≤ r → r < s →
        u (c+s • e) < u (c+r • e) ∧ v (c+s • e) < v (c+r • e)) := by
  obtain ⟨_,_,⟨c,hmax⟩,_⟩ :=
    actual_entire_pair_negative_infinity_and_maximum hu hv hpu hpv hiu hiv
  exact ⟨c,common_center_of_directional_reflections u v c hmax
    (actual_finite_mass_entire_pair_directional_symmetry hu hv hpu hpv hiu hiv)⟩

end PlanarPDE.KnownEntire
