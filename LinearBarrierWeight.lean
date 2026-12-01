import LinearBarrierConstruction
import ResidualWeightFacts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace RadialPower.LinearBarrier

theorem scaled_weight_le_homogeneous {σ δ r : ℝ} (hσ : 0≤σ)
    (hδ : 0<δ) (hr : 0<r) :
    1/(δ^2*(1+r/δ)^(2+σ))≤δ^σ*r^(-2-σ) := by
  have hbase : 0<r/δ := div_pos hr hδ
  have hp := Real.rpow_le_rpow_of_nonpos hbase
    (show r/δ≤1+r/δ by linarith) (show -(2+σ)≤0 by linarith)
  have hm := mul_le_mul_of_nonneg_left hp (show 0≤1/δ^2 by positivity)
  have hleft : (1/δ^2)*(1+r/δ)^(-(2+σ))=1/(δ^2*(1+r/δ)^(2+σ)) := by
    rw [Real.rpow_neg (by positivity : 0≤1+r/δ)]
    field_simp
  have hright : (1/δ^2)*(r/δ)^(-(2+σ))=δ^σ*r^(-2-σ) := by
    rw [Real.div_rpow hr.le hδ.le,Real.rpow_neg hδ.le,
      Real.rpow_add hδ,Real.rpow_two]
    rw [show -(2+σ) = -2-σ by ring]
    field_simp
  rwa [hleft,hright] at hm

theorem radial_weight_domination {n : ℕ} {σ R : ℝ}
    {δ : Fin n→ℝ} {ξ : Fin n→Plane} {x : Plane}
    (hσ : 0<σ) (hR : 1≤R) (hδ : ∀i,0<δ i) (hx : ∀i,x≠ξ i) :
    min 1 (σ^2)*Residual.residualWeight σ δ ξ x ≤
      1+∑i,σ^2*(R*δ i)^σ*‖x-ξ i‖^(-2-σ) := by
  have hh (i : Fin n) : min 1 (σ^2)*Residual.scaledBubbleWeight σ (δ i) (ξ i) x ≤
      σ^2*(R*δ i)^σ*‖x-ξ i‖^(-2-σ) := by
    have hr : 0<‖x-ξ i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))
    have hw := scaled_weight_le_homogeneous hσ.le (hδ i) hr
    change Residual.scaledBubbleWeight σ (δ i) (ξ i) x≤_ at hw
    have hd : (δ i)^σ≤(R*δ i)^σ := Real.rpow_le_rpow (hδ i).le
      (by nlinarith [hδ i]) hσ.le
    calc
      _ ≤ σ^2*Residual.scaledBubbleWeight σ (δ i) (ξ i) x :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Residual.scaledBubbleWeight_pos σ (hδ i) _ _).le
      _ ≤ σ^2*((δ i)^σ*‖x-ξ i‖^(-2-σ)) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ ≤ σ^2*((R*δ i)^σ*‖x-ξ i‖^(-2-σ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hr.le _)) (sq_nonneg _)
      _ = _ := by ring
  dsimp [Residual.residualWeight]
  rw [mul_add,mul_one,Finset.mul_sum]
  exact add_le_add (min_le_left _ _) (Finset.sum_le_sum (fun i _=>hh i))

end RadialPower.LinearBarrier
