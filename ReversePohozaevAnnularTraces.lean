import ReversePohozaevLogTraces

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter Metric
open scoped Topology

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem bridge_coordinate_abs_le_norm (z : Plane) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  calc
    |z i| = |inner ℝ z (EuclideanSpace.single i 1)| := by
      simp [EuclideanSpace.inner_single_right]
    _ ≤ ‖z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
      abs_real_inner_le_norm z (EuclideanSpace.single i 1)
    _ = ‖z‖ := by simp

private theorem bridge_projection_bound
    {p q s t ε : ℝ} (hε : 0 ≤ ε)
    (hp : |p| ≤ ε) (hq : |q| ≤ ε)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |p * s + q * t| ≤ 2 * ε := by
  have hps : |p| * |s| ≤ ε := by
    simpa only [mul_one] using mul_le_mul hp hs (abs_nonneg s) hε
  have hqt : |q| * |t| ≤ ε := by
    simpa only [mul_one] using mul_le_mul hq ht (abs_nonneg t) hε
  calc
    |p * s + q * t| ≤ |p * s| + |q * t| := abs_add_le _ _
    _ = |p| * |s| + |q| * |t| := by rw [abs_mul, abs_mul]
    _ ≤ 2 * ε := by linarith

theorem circle_trace_different_points_bound
    {U V : Plane → ℝ} {x y : Plane} {θ ε : ℝ}
    (hε : 0 ≤ ε)
    (hg :
      ‖DeGiorgi.smoothGradField U x - DeGiorgi.smoothGradField V y‖ ≤ ε) :
    |circleNormalDerivative U x θ - circleNormalDerivative V y θ| ≤ 2 * ε ∧
    |circleTangentDerivative U x θ - circleTangentDerivative V y θ| ≤ 2 * ε := by
  have hc (i : Fin 2) :
      |coordinatePartial U i x - coordinatePartial V i y| ≤ ε := by
    have hi := (bridge_coordinate_abs_le_norm
      (DeGiorgi.smoothGradField U x - DeGiorgi.smoothGradField V y) i).trans hg
    simpa only [PiLp.sub_apply, smoothGradField_coordinate] using hi
  constructor
  · have hb := bridge_projection_bound hε (hc 0) (hc 1)
      (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
    have he :
        circleNormalDerivative U x θ - circleNormalDerivative V y θ =
          (coordinatePartial U 0 x - coordinatePartial V 0 y) * Real.cos θ +
            (coordinatePartial U 1 x - coordinatePartial V 1 y) * Real.sin θ := by
      unfold circleNormalDerivative
      ring
    rw [he]
    exact hb
  · have hn :
        |-(coordinatePartial U 0 x - coordinatePartial V 0 y)| ≤ ε := by
      simpa only [abs_neg] using hc 0
    have hb := bridge_projection_bound hε hn (hc 1)
      (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)
    have he :
        circleTangentDerivative U x θ - circleTangentDerivative V y θ =
          (-(coordinatePartial U 0 x - coordinatePartial V 0 y)) * Real.sin θ +
            (coordinatePartial U 1 x - coordinatePartial V 1 y) * Real.cos θ := by
      unfold circleTangentDerivative
      ring
    rw [he]
    exact hb

theorem annular_gradient_implies_circle_traces
    {r : ℝ} (hr : 0 < r)
    (W : ℕ → Plane → ℝ) (ξ : ℕ → Plane) (L : Plane → ℝ)
    (hgrad : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Plane,
      r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
      ‖DeGiorgi.smoothGradField (W n) (ξ n + x) -
        DeGiorgi.smoothGradField L x‖ < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ,
      |circleNormalDerivative (W n) (physicalCircle (ξ n) r θ) θ -
        circleNormalDerivative L (physicalCircle 0 r θ) θ| < ε ∧
      |circleTangentDerivative (W n) (physicalCircle (ξ n) r θ) θ -
        circleTangentDerivative L (physicalCircle 0 r θ) θ| < ε := by
  intro ε hε
  have hquarter : 0 < ε / 4 := by linarith
  filter_upwards [hgrad (ε / 4) hquarter] with n hn
  intro θ
  have hinner : inner ℝ (circleNormal θ) (circleNormal θ) = 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, circleNormal_zero, circleNormal_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hnormal : ‖circleNormal θ‖ = 1 := by
    have hs : ‖circleNormal θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hinner
    nlinarith [norm_nonneg (circleNormal θ)]
  have hxnorm : ‖physicalCircle (0 : Plane) r θ‖ = r := by
    rw [physicalCircle_eq_circle, zero_add, norm_smul, hnormal]
    simp only [Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hxlower : r / 2 ≤ ‖physicalCircle (0 : Plane) r θ‖ := by
    rw [hxnorm]
    linarith
  have hxupper : ‖physicalCircle (0 : Plane) r θ‖ ≤ r := by
    rw [hxnorm]
  have htranslate :
      physicalCircle (ξ n) r θ =
        ξ n + physicalCircle (0 : Plane) r θ := by
    simp only [physicalCircle_eq_circle, zero_add]
  have hg :
      ‖DeGiorgi.smoothGradField (W n) (physicalCircle (ξ n) r θ) -
        DeGiorgi.smoothGradField L (physicalCircle 0 r θ)‖ < ε / 4 := by
    rw [htranslate]
    exact hn (physicalCircle 0 r θ) hxlower hxupper
  have hb := circle_trace_different_points_bound
    (θ := θ) (le_of_lt hquarter) (le_of_lt hg)
  have hsmall : 2 * (ε / 4) < ε := by linarith
  exact ⟨lt_of_le_of_lt hb.1 hsmall, lt_of_le_of_lt hb.2 hsmall⟩

end RadialPower.ReversePohozaev
