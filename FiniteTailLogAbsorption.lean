import RadialDecayKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
noncomputable section

namespace RadialPower

/-- An arbitrary fixed logarithmic polynomial is absorbed by any strict
loss of power decay. This is a pointwise estimate on the whole far field. -/
theorem polynomial_log_exponential_decay (M j : ℕ) {K A b m α : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hgap : m < α*b) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 1, ∀ z : ℝ,
      |z| ≤ K*radialLogWeight r → z ≤ A-b*Real.log r →
      (1+|z|^M)*Real.exp (α*z)*radialLogWeight r^j ≤ C*r^(-m) := by
  let k := M+j
  let d := (α*b-m)/((k:ℝ)+1)
  let L := 1+Real.log 3+1/d
  have hd : 0 < d := div_pos (sub_pos.mpr hgap) (by positivity)
  have hL : 0 < L := by
    have hh := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
    dsimp [L]
    positivity
  let C := (1+K^M)*L^k*Real.exp (α*A)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro r hr z hz hzt
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hW : 1 ≤ radialLogWeight r := radialLogWeight_ge_one hr0.le
  have hW0 : 0 ≤ radialLogWeight r := zero_le_one.trans hW
  have hp : 1+|z|^M ≤ (1+K^M)*radialLogWeight r^M := by
    have hzM := pow_le_pow_left₀ (abs_nonneg z) hz M
    rw [mul_pow] at hzM
    have hone : (1:ℝ) ≤ radialLogWeight r^M := one_le_pow₀ hW
    nlinarith
  have he : Real.exp (α*z) ≤ Real.exp (α*A)*r^(-α*b) := by
    calc
      _ ≤ Real.exp (α*(A-b*Real.log r)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzt hα)
      _ = _ := by
        rw [Real.rpow_def_of_pos hr0,←Real.exp_add]
        congr 1
        ring
  have hpoly : radialLogWeight r^k ≤ L^k*r^(d*(k:ℝ)) := by
    have hh := pow_le_pow_left₀ hW0 (radial_weights_power_bound hr hd).2 k
    change radialLogWeight r^k ≤ (L*r^d)^k at hh
    rw [mul_pow,←Real.rpow_natCast (r^d) k,←Real.rpow_mul hr0.le] at hh
    exact hh
  have hdk : d*(k:ℝ)-α*b ≤ -m := by
    have hid : d*((k:ℝ)+1)=α*b-m := div_mul_cancel₀ _ (by positivity)
    nlinarith [hd.le]
  calc
    _ ≤ ((1+K^M)*radialLogWeight r^M)*
        (Real.exp (α*A)*r^(-α*b))*radialLogWeight r^j := by
      gcongr
    _ = (1+K^M)*Real.exp (α*A)*radialLogWeight r^k*r^(-α*b) := by
      dsimp [k]
      rw [pow_add]
      ring
    _ ≤ (1+K^M)*Real.exp (α*A)*(L^k*r^(d*(k:ℝ)))*r^(-α*b) := by
      gcongr
    _ = C*r^(d*(k:ℝ)-α*b) := by
      dsimp [C]
      rw [sub_eq_add_neg,Real.rpow_add hr0]
      ring
    _ ≤ C*r^(-m) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr hdk) hC.le

end RadialPower

#print axioms RadialPower.polynomial_log_exponential_decay
