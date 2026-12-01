import NonlinearScaledGradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Metric
namespace RadialPower.NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine local Poisson estimate yields an annular gradient bound.
The forcing bound and the distance-squared weight bound are explicit inputs;
no gradient bound, scale-dependent constant or derivative field is supplied. -/
theorem weighted_annular_gradient_bound :
    ∃C:ℝ,0 < C ∧ ∀{Ω:Set E} {ρ M L W:ℝ} (ξ:E) (u w:E→ℝ),
      0 < ρ → 0 ≤ M → 0 ≤ L → 0 ≤ W → ball ξ (4*ρ)⊆Ω →
      ContDiffOn ℝ 2 u Ω → (∀y∈Ω,|u y| ≤ M) →
      (∀y∈ball ξ (3*ρ),0 ≤ w y) →
      (∀y∈ball ξ (3*ρ),‖y-ξ‖^2*w y ≤ W) →
      (∀y∈Ω,|Laplacian.laplacian u y| ≤ L*w y) →
      ∀x:E,0 < ‖x-ξ‖ → ‖x-ξ‖ ≤ ρ →
        ‖x-ξ‖*‖fderiv ℝ u x‖ ≤ C*(M+L*W) := by
  obtain ⟨C,hC,hLocal⟩:=actual_scaled_interior_gradient_bound
  refine ⟨4*C,by positivity,?_⟩
  intro Ω ρ M L W ξ u w hρ hM hL hW hinside hu hub hwn hwb hlap x hx0 hxρ
  let r:=‖x-ξ‖
  let s:=r/4
  have hs:0 < s:=by dsimp [s,r]; positivity
  have hsub:ball x (2*s)⊆ball ξ (3*ρ):=by
    intro y hy
    have hxy:‖y-x‖ < 2*s:=by simpa only [mem_ball,dist_eq_norm] using hy
    have hd:‖y-ξ‖ ≤ ‖y-x‖+‖x-ξ‖:=norm_sub_le_norm_sub_add_norm_sub y x ξ
    apply mem_ball.mpr
    rw [dist_eq_norm]
    dsimp [s,r] at hxy
    linarith
  have hsubΩ:ball x (2*s)⊆Ω:=fun y hy=>hinside (ball_subset_ball (by linarith) (hsub hy))
  have hsv:ball x s⊆ball x (2*s):=ball_subset_ball (by linarith)
  have hv:∀y∈ball x s,|u y| ≤ M+L*W:=fun y hy=>
    (hub y (hsubΩ (hsv hy))).trans (le_add_of_nonneg_right (mul_nonneg hL hW))
  have hf:∀y∈ball x s,s^2*|Laplacian.laplacian u y| ≤ M+L*W:=by
    intro y hy
    have hycore:=hsub (hsv hy)
    have hdist:‖x-ξ‖ ≤ ‖x-y‖+‖y-ξ‖:=norm_sub_le_norm_sub_add_norm_sub x y ξ
    have hxy:‖x-y‖ < s:=by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy
    have hsle:s ≤ ‖y-ξ‖:=by dsimp [s,r] at *; linarith
    have hs2:s^2 ≤ ‖y-ξ‖^2:=sq_le_sq₀ hs.le (norm_nonneg _) |>.mpr hsle
    have h1:=mul_le_mul_of_nonneg_left (hlap y (hsubΩ (hsv hy))) (sq_nonneg s)
    have h2:=mul_le_mul_of_nonneg_right hs2 (mul_nonneg hL (hwn y hycore))
    have h3:=mul_le_mul_of_nonneg_left (hwb y hycore) hL
    nlinarith
  have hh:=hLocal u x s (M+L*W) hs (by positivity) (hu.mono hsubΩ) hv hf
  dsimp only [s,r] at hh
  nlinarith [abs_nonneg (u x)]

end RadialPower.NonlinearFixedPoint
