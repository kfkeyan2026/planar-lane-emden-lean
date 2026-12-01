import PaperMulticoreRegularOscillation
import PaperPerronPoleExpansion
import PaperInteriorGradientDecay

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Uniform observation derivatives of the actual regular part, even as
the source approaches the boundary. The uniform value bound comes from
Perron symmetry and compact pole data, before interior harmonic estimates. -/
theorem regularValue_observation_ball_C1_bound (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a : Plane} {r : ℝ} (hr : 0 < r)
    (hball : closedBall a (4*r) ⊆ D.region) :
    ∃ C > 0, ∀ z ∈ D.region,
      (∀ x ∈ closedBall a (3*r),
        |Perron.regularValue D hg x z| +
          ‖fderiv ℝ (fun w => Perron.regularValue D hg w z) x‖ ≤ C) ∧
      (∀ x ∈ closedBall a (3*r), ∀ y ∈ closedBall a (3*r),
        |Perron.regularValue D hg x z-Perron.regularValue D hg y z| ≤ C*‖x-y‖) := by
  obtain ⟨B,hB,hval⟩ := regularValue_compact_observation_bound D hg
    (isCompact_closedBall a (4*r)) hball
  obtain ⟨K,hK,hgrad⟩ := interior_gradient_bound_from_values (r := r/4) (by positivity)
  have hsub : closedBall a (3*r) ⊆ closedBall a (4*r) :=
    closedBall_subset_closedBall (by linarith)
  refine ⟨B+K*B,by positivity,?_⟩
  intro z hz
  have hC2 : ContDiffOn ℝ 2 (fun x => Perron.regularValue D hg x z) (ball a (4*r)) :=
    fun x hx => (Perron.regularValue_harmonic_field D hg (hball (ball_subset_closedBall hx)) hz).1.contDiffWithinAt
  have hd : ∀x∈closedBall a (3*r),
      ‖fderiv ℝ (fun w => Perron.regularValue D hg w z) x‖ ≤ K*B := by
    apply hgrad (ball a (4*r)) (closedBall a (3*r))
    · intro x hx y hy
      have ht := dist_triangle y x a
      have hx' := mem_closedBall.mp hx
      have hy' := mem_ball.mp hy
      exact mem_ball.mpr (by linarith)
    · exact hC2
    · exact hB.le
    · exact fun y hy => hval y (ball_subset_closedBall hy) z hz
    · intro y hy
      rw [(Perron.regularValue_harmonic_field D hg (hball (ball_subset_closedBall hy)) hz).2,abs_zero]
      exact hB.le
  constructor
  · intro x hx
    exact add_le_add (hval x (hsub hx) z hz) (hd x hx)
  · intro x hx y hy
    have hl := (convex_closedBall a (3*r)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (Perron.regularValue_harmonic_field D hg (hball (hsub hw)) hz).1.differentiableAt (by norm_num))
      hd hy hx
    have hl' : |Perron.regularValue D hg x z-Perron.regularValue D hg y z| ≤ K*B*‖x-y‖ := by
      simpa only [Real.norm_eq_abs] using hl
    exact hl'.trans
      (mul_le_mul_of_nonneg_right (by linarith : K*B ≤ B+K*B) (norm_nonneg _))

end PlanarArxiv.Multicore
