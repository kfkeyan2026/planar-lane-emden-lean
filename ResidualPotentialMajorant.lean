import ResidualWeightedRadius

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.Residual

/-- The truncated first-moment term is dominated by an integrable tail with
a slightly smaller exponent. No finite untruncated first moment is used. -/
theorem core_decay_gain {δ ε r R D m η : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrR : r ≤ R/δ)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2)
    (hD : 0 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδε : δ ≤ D*ε) :
    (δ*r+ε^(m-2))*(1+r)^(-m) ≤
      (((R+1)*D^η+1)*ε^η)*(1+r)^(-(m-η)) := by
  have hw := residual_weighted_radius_sum hδ hδ1 hr hR hrR hη hη1
    (a:=η) le_rfl hηm hD hε hε1 hδε
  rw [←add_div] at hw
  have ht : 0 < 1+r := by linarith
  have ht0 : 0 ≤ (1+r)^(-(m-η)) := Real.rpow_nonneg ht.le _
  have he : ((δ*r+ε^(m-2))/(1+r)^η)*(1+r)^(-(m-η)) =
      (δ*r+ε^(m-2))*(1+r)^(-m) := by
    rw [div_eq_mul_inv,←Real.rpow_neg ht.le,mul_assoc,←Real.rpow_add ht]
    congr 2
    ring
  rw [←he]
  exact mul_le_mul_of_nonneg_right hw ht0

theorem core_scaled_potential_majorant {δ ε r R D m η C F : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrR : r ≤ R/δ)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2)
    (hD : 0 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδε : δ ≤ D*ε)
    (hC : 0 ≤ C) (hF : δ^2*F ≤ C*(δ*r+ε^(m-2))*(1+r)^(-m)) :
    F ≤ (C*((R+1)*D^η+1)*ε^η)*((1/δ^2)*(1+r)^(-(m-η))) := by
  have hb := core_decay_gain hδ hδ1 hr hR hrR hη hη1 hηm hD hε hε1 hδε
  have hbound : δ^2*F ≤ C*((((R+1)*D^η+1)*ε^η)*(1+r)^(-(m-η))) := by
    calc
      _ ≤ C*(δ*r+ε^(m-2))*(1+r)^(-m) := hF
      _ = C*((δ*r+ε^(m-2))*(1+r)^(-m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hC
  have hd : δ^2 ≠ 0 := pow_ne_zero 2 hδ.ne'
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hδ)).mp
  calc
    _ = δ^2*F := by ring
    _ ≤ C*((((R+1)*D^η+1)*ε^η)*(1+r)^(-(m-η))) := hbound
    _ = _ := by field_simp

end RadialPower.Residual
