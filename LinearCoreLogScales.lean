import ResidualRescaledDecay
import LinearPhysicalScaleBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
namespace RadialPower.ProjectedLinear
open Residual ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem abs_log_ratio_le {r δ:ℝ} (hδ:0<δ) :
    |Real.log (r/δ)|≤|Real.log r|+|Real.log δ| := by
  by_cases hr:r=0
  · simp [hr]
  · rw [Real.log_div hr hδ.ne']
    exact abs_sub _ _

theorem actual_scale_abs_log_bound {p κ ell H:ℝ}
    (hp:1≤p) (hκ:0<κ) (hell:|ell|≤H) :
    |Real.log (Real.exp (-(p*concentrationRate κ+ell)))|≤(1/2+H)*p := by
  have hH:0≤H := (abs_nonneg _).trans hell
  have hlam:0≤concentrationRate κ := by dsimp [concentrationRate]; positivity
  have hlam1:concentrationRate κ≤1/2 := (concentrationRate_compact_bounds hκ (show κ∈Icc κ κ by simp)).2.2
  rw [Real.log_exp,abs_neg]
  have hh:=abs_add_le (p*concentrationRate κ) ell
  rw [abs_of_nonneg (mul_nonneg (by linarith) hlam)] at hh
  nlinarith [mul_le_mul_of_nonneg_left hlam1 (show 0≤p by linarith),
    mul_le_mul_of_nonneg_left hp hH]

theorem other_core_distance {ξ η x:E} {ρ:ℝ} (hρ:0<ρ)
    (hsep:Disjoint (ball ξ (4*ρ)) (ball η (4*ρ))) (hx:x∈ball ξ (3*ρ)) :
    ρ≤‖x-η‖ := by
  by_contra hn
  have hxξ:x∈ball ξ (4*ρ) := ball_subset_ball (by linarith) hx
  have hxη:x∈ball η (4*ρ) := by
    rw [mem_ball,dist_eq_norm]
    push Not at hn
    linarith
  exact Set.disjoint_left.mp hsep hxξ hxη

theorem scaled_weight_away_bound {δ ρ σ:ℝ} (hδ:0<δ) (hρ:0<ρ)
    (hσ:0≤σ) (ξ x:E) (hd:ρ≤‖x-ξ‖) :
    scaledBubbleWeight σ δ ξ x≤ρ^(-(2+σ))*δ^σ := by
  have hb:=rescaled_tail δ ρ ‖x-ξ‖ (2+σ) hδ hρ hd (by linarith)
  have he:scaledBubbleWeight σ δ ξ x=(1/δ^2)*(1+‖x-ξ‖/δ)^(-(2+σ)) := by
    rw [Real.rpow_neg (by positivity : 0≤1+‖x-ξ‖/δ)]
    dsimp [scaledBubbleWeight]
    ring
  rw [he]
  simpa only [show 2+σ-2=σ by ring] using hb

theorem actual_other_weight_bound {p κ ell H ρ σ:ℝ}
    (hp:0≤p) (hκ:0<κ) (hell:|ell|≤H) (hρ:0<ρ) (hσ:0≤σ)
    (ξ x:E) (hd:ρ≤‖x-ξ‖) :
    scaledBubbleWeight σ (Real.exp (-(p*concentrationRate κ+ell))) ξ x≤
      ρ^(-(2+σ))*Real.exp (H*σ) := by
  have hlam:0≤concentrationRate κ := by dsimp [concentrationRate]; positivity
  have he: (Real.exp (-(p*concentrationRate κ+ell)))^σ≤Real.exp (H*σ) := by
    rw [←Real.exp_mul]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hσ
    have hh: -H≤ell := (abs_le.mp hell).1
    linarith [mul_nonneg hp hlam]
  exact (scaled_weight_away_bound (Real.exp_pos _) hρ hσ ξ x hd).trans
    (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hρ.le _))

end RadialPower.ProjectedLinear
