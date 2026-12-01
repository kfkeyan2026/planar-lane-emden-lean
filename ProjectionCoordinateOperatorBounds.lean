import ProjectionClassicalHalfBallBounds
import ProjectionWithinSecondChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped Topology
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem plane_eq_coordinate_pair (x : E) :
    x = x 0 • EuclideanSpace.single 0 1+x 1 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

theorem plane_linear_norm_le_coordinate_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {N : ℝ} (hN : 0 ≤ N) (hb : ∀ i : Fin 2,‖L (EuclideanSpace.single i 1)‖ ≤ N) :
    ‖L‖ ≤ 2*N := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have h0 : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  calc
    ‖L x‖ = ‖x 0 • L (EuclideanSpace.single 0 1)+x 1 • L (EuclideanSpace.single 1 1)‖ := by
      conv_lhs => rw [plane_eq_coordinate_pair x]
      simp
    _ ≤ |x 0| * ‖L (EuclideanSpace.single 0 1)‖+|x 1| * ‖L (EuclideanSpace.single 1 1)‖ := by
      simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le
        (x 0 • L (EuclideanSpace.single 0 1)) (x 1 • L (EuclideanSpace.single 1 1))
    _ ≤ |x 0| * N+|x 1| * N := add_le_add
      (mul_le_mul_of_nonneg_left (hb 0) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hb 1) (abs_nonneg _))
    _ ≤ 2*N*‖x‖ := by nlinarith

theorem plane_bilinear_norm_le_coordinate_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] E →L[ℝ] F)
    {N : ℝ} (hN : 0 ≤ N)
    (hb : ∀ i j : Fin 2,‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ N) :
    ‖B‖ ≤ 4*N := by
  have h := plane_linear_norm_le_coordinate_bound B (show 0 ≤ 2*N by positivity)
    (fun i => plane_linear_norm_le_coordinate_bound _ hN (hb i))
  linarith

theorem plane_multilinear_two_norm_le_coordinate_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E [×2]→L[ℝ] F)
    {N : ℝ} (hN : 0 ≤ N)
    (hb : ∀ i j : Fin 2,‖B ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]‖ ≤ N) :
    ‖B‖ ≤ 4*N := by
  have hc (i : Fin 2) : ‖B.curryLeft (EuclideanSpace.single i 1)‖ ≤ 2*N := by
    rw [← (continuousMultilinearCurryFin1 ℝ E F).norm_map]
    apply plane_linear_norm_le_coordinate_bound _ hN
    intro j
    change ‖B (Fin.cons (EuclideanSpace.single i 1) (Fin.snoc 0 (EuclideanSpace.single j 1)))‖ ≤ N
    have he : Fin.cons (EuclideanSpace.single i (1 : ℝ)) (Fin.snoc 0 (EuclideanSpace.single j (1 : ℝ))) =
        ![EuclideanSpace.single i (1 : ℝ),EuclideanSpace.single j (1 : ℝ)] := by
      ext k
      fin_cases k <;> rfl
    rw [he]
    exact hb i j
  have h := plane_linear_norm_le_coordinate_bound B.curryLeft (show 0 ≤ 2*N by positivity) hc
  rw [ContinuousMultilinearMap.curryLeft_norm] at h
  linarith

theorem ClassicalHalfBallC2Bound.operator_bounds {q r N : ℝ} {c : E} {v : E → ℝ}
    (hb : ClassicalHalfBallC2Bound q c r v N) (hN : 0 ≤ N) :
    let S := Metric.closedBall c r ∩ {x : E | 0 ≤ x 1}
    (∀ x ∈ S,‖fderivWithin ℝ v S x‖ ≤ 2*N) ∧
    (∀ x ∈ S,‖iteratedFDerivWithin ℝ 2 v S x‖ ≤ 4*N) ∧
    (∀ x ∈ S,∀ y ∈ S,‖fderivWithin ℝ v S x-fderivWithin ℝ v S y‖ ≤
      (2*N)*dist x y^(1-2/q)) ∧
    (∀ x ∈ S,∀ y ∈ S,‖iteratedFDerivWithin ℝ 2 v S x-iteratedFDerivWithin ℝ 2 v S y‖ ≤
      (4*N)*dist x y^(1-2/q)) := by
  obtain ⟨_hreg,_hval,hgrad,hHess,_hVH,hGH,hHH⟩ := hb
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    exact plane_linear_norm_le_coordinate_bound _ hN
      (fun i => by simpa only [Real.norm_eq_abs] using hgrad i x hx)
  · intro x hx
    exact plane_multilinear_two_norm_le_coordinate_bound _ hN
      (fun i j => by simpa only [Real.norm_eq_abs] using hHess i j x hx)
  · intro x hx y hy
    have hd : 0 ≤ N*dist x y^(1-2/q) := mul_nonneg hN (Real.rpow_nonneg dist_nonneg _)
    have h := plane_linear_norm_le_coordinate_bound
      (fderivWithin ℝ v _ x-fderivWithin ℝ v _ y) hd
      (fun i => by simpa only [sub_apply,Real.norm_eq_abs] using hGH i x hx y hy)
    simpa only [mul_assoc] using h
  · intro x hx y hy
    have hd : 0 ≤ N*dist x y^(1-2/q) := mul_nonneg hN (Real.rpow_nonneg dist_nonneg _)
    have h := plane_multilinear_two_norm_le_coordinate_bound
      (iteratedFDerivWithin ℝ 2 v _ x-iteratedFDerivWithin ℝ 2 v _ y) hd
      (fun i j => by simpa only [sub_apply,Real.norm_eq_abs] using hHH i j x hx y hy)
    simpa only [mul_assoc] using h

end RadialPower.ProjectionBoundaryRegularity
