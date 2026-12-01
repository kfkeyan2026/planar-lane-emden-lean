import LargeRatioCorrectorProfileCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- Pointwise exponential and energy errors from an actual logarithmic
tail error. The constants are uniform in the tail exponent in [2,4]. -/
theorem logarithmic_tail_exponential_errors {r b d v D K : ℝ}
    (hr : 1 ≤ r) (hb : 2 ≤ b) (hb4 : b ≤ 4)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hd : |d| ≤ D)
    (he : |v+b*Real.log r-d| ≤ K/r^2) :
    |Real.exp v-Real.exp d*r^(-b)| ≤
      (Real.exp (D+K)*K)*r^(-b-2) ∧
    |Real.exp v*v-Real.exp d*r^(-b)*(d-b*Real.log r)| ≤
      (Real.exp (D+K)*K)*(D+5)*(1+Real.log r)*r^(-b-2) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hl : 0 ≤ Real.log r := Real.log_nonneg hr
  let L := d-b*Real.log r
  let Q := r^(-b)
  let A := Real.exp (D+K)
  have hQ : 0 < Q := Real.rpow_pos_of_pos hr0 _
  have hA : 0 < A := Real.exp_pos _
  have he' : |v-L| ≤ K/r^2 := by convert! he using 1;congr 1;dsimp [L];ring
  have hKdiv : K/r^2 ≤ K := by
    apply (div_le_iff₀ (sq_pos_of_pos hr0)).mpr
    nlinarith [mul_nonneg hK (show 0 ≤ r^2-1 by nlinarith)]
  have hvL : v ≤ L+K := by linarith [le_abs_self (v-L)]
  have hexp : Real.exp (L+K)=Real.exp (d+K)*Q := by
    dsimp [L,Q]
    rw [Real.rpow_def_of_pos hr0,←Real.exp_add]
    congr 1
    ring
  have hexpL : Real.exp L=Real.exp d*Q := by
    dsimp [L,Q]
    rw [Real.rpow_def_of_pos hr0,←Real.exp_add]
    congr 1
    ring
  have hco : Real.exp (d+K) ≤ A := Real.exp_le_exp.mpr (by linarith [le_abs_self d])
  have hvexp : Real.exp v ≤ A*Q := by
    apply (Real.exp_le_exp.mpr hvL).trans
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hco hQ.le
  have hdiff : |Real.exp v-Real.exp L| ≤ (A*Q)*(K/r^2) := by
    have hh := exp_difference_le hvL (by linarith : L ≤ L+K)
    apply hh.trans
    rw [hexp]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hco hQ.le) he'
      (abs_nonneg _) (mul_nonneg hA.le hQ.le)
  have hp : Q/r^2=r^(-b-2) := by
    dsimp [Q]
    rw [Real.rpow_sub hr0,Real.rpow_two]
  have hL : |L| ≤ D+4*Real.log r := by
    have hh := abs_sub d (b*Real.log r)
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ b),abs_of_nonneg hl] at hh
    dsimp [L]
    linarith [mul_le_mul_of_nonneg_right hb4 hl]
  constructor
  · rw [←hexpL]
    convert! hdiff using 1
    rw [←hp]
    ring
  · rw [←hexpL]
    have hid : Real.exp v*v-Real.exp L*L =
        Real.exp v*(v-L)+(Real.exp v-Real.exp L)*L := by ring
    change |Real.exp v*v-Real.exp L*L| ≤ _
    rw [hid]
    have h₁ : |Real.exp v*(v-L)| ≤ (A*Q)*(K/r^2) := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hvexp he' (abs_nonneg _) (mul_nonneg hA.le hQ.le)
    have h₂ : |(Real.exp v-Real.exp L)*L| ≤
        ((A*Q)*(K/r^2))*(D+4*Real.log r) := by
      rw [abs_mul]
      exact mul_le_mul hdiff hL (abs_nonneg _) (by positivity)
    have htri := (abs_add_le (Real.exp v*(v-L)) ((Real.exp v-Real.exp L)*L)).trans
      (add_le_add h₁ h₂)
    apply htri.trans
    rw [←hp]
    change (A*Q)*(K/r^2)+((A*Q)*(K/r^2))*(D+4*Real.log r) ≤
      (A*K)*(D+5)*(1+Real.log r)*(Q/r^2)
    have hh : 1+D+4*Real.log r ≤ (D+5)*(1+Real.log r) := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ (A*Q)*(K/r^2) by positivity)
    convert! hm using 1 <;> ring

end RadialShooting.LargeRatioCorrector
