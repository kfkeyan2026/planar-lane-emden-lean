import NormalizedBoundaryKelvinLaplacian
import NormalizedBoundaryReflection
import NormalizedBoundaryWeightedComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.NormalizedBoundary

def kelvinWeight (c : Plane) (R : ℝ) (x : Plane) : ℝ := (R / dist x c) ^ 4

theorem kelvinWeight_nonneg (c : Plane) (R : ℝ) (x : Plane) :
    0 ≤ kelvinWeight c R x := by
  unfold kelvinWeight
  positivity

theorem kelvinWeight_pos {c : Plane} {R : ℝ} (hR : 0 < R) {x : Plane} (hx : x ≠ c) :
    0 < kelvinWeight c R x := by
  exact pow_pos (div_pos hR (dist_pos.mpr hx)) _

theorem Solution.kelvin_equations {Ω : Domain} {p q : ℝ} (S : Solution Ω p q)
    (c : Plane) (R : ℝ) {x : Plane} (hx : x ≠ c)
    (hi : EuclideanGeometry.inversion c R x ∈ Ω.region) :
    ContDiffAt ℝ 2 (fun y => S.u (EuclideanGeometry.inversion c R y)) x ∧
      ContDiffAt ℝ 2 (fun y => S.v (EuclideanGeometry.inversion c R y)) x ∧
      0 < S.u (EuclideanGeometry.inversion c R x) ∧
      0 < S.v (EuclideanGeometry.inversion c R x) ∧
      -Laplacian.laplacian (fun y => S.u (EuclideanGeometry.inversion c R y)) x =
        kelvinWeight c R x * (S.v (EuclideanGeometry.inversion c R x)) ^ p ∧
      -Laplacian.laplacian (fun y => S.v (EuclideanGeometry.inversion c R y)) x =
        kelvinWeight c R x * (S.u (EuclideanGeometry.inversion c R x)) ^ q := by
  have hI : ContDiffAt ℝ 2 (EuclideanGeometry.inversion c R) x :=
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx
  refine ⟨(S.smooth_u _ hi).comp x hI, (S.smooth_v _ hi).comp x hI,
    S.positive_u _ hi, S.positive_v _ hi, ?_, ?_⟩
  · rw [laplacian_comp_planar_inversion c R hx (S.smooth_u _ hi)]
    dsimp [kelvinWeight]
    rw [← mul_neg, S.equation_u _ hi]
  · rw [laplacian_comp_planar_inversion c R hx (S.smooth_v _ hi)]
    dsimp [kelvinWeight]
    rw [← mul_neg, S.equation_v _ hi]

theorem planeReflection_norm_sq {e : Plane} (he : ‖e‖ = 1) (s : ℝ) (x : Plane) :
    ‖planeReflection e s x‖ ^ 2 = ‖x‖ ^ 2 + 4 * s * (s - ⟪e, x⟫_ℝ) := by
  rw [planeReflection_formula he, norm_add_sq_real]
  simp only [inner_smul_right, real_inner_comm x e, norm_smul, Real.norm_eq_abs,
    he, mul_one, sq_abs]
  ring

/-- Reflection toward the inversion center increases the Kelvin source weight.
The hypothesis that the reflected point is not the center is geometric. -/
theorem kelvinWeight_reflection_mono {e : Plane} (he : ‖e‖ = 1)
    {s R : ℝ} (hs : s ≤ 0) (hR : 0 ≤ R) {x : Plane}
    (hxcap : ⟪e, x⟫_ℝ ≤ s) (hrx : planeReflection e s x ≠ 0) :
    kelvinWeight 0 R x ≤ kelvinWeight 0 R (planeReflection e s x) := by
  have hsq : ‖planeReflection e s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [planeReflection_norm_sq he]
    have hm := mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hxcap)
    nlinarith
  have hn : ‖planeReflection e s x‖ ≤ ‖x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  unfold kelvinWeight
  simp only [dist_zero_right]
  exact pow_le_pow_left₀ (div_nonneg hR (norm_nonneg _))
    (div_le_div_of_nonneg_left hR (norm_pos_iff.mpr hrx) hn) 4

end PlanarPDE.NormalizedBoundary
