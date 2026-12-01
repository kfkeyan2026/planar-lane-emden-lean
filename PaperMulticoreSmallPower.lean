import PaperMulticoreActualScale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Multicore

/-- A uniform small-exponent bound, including bases below one. -/
theorem inverse_small_power_error {κ t L : ℝ} (hκ : 0<κ) (ht : 1≤t)
    (hL : 0≤L) (hlog : |Real.log κ|≤L) :
    |κ^(-1/t)-1|≤(Real.exp L*L)/t := by
  have ht0 : 0<t := zero_lt_one.trans_le ht
  let x := Real.log κ*(-1/t)
  have hx : |x|≤L/t := by
    dsimp only [x]
    rw [abs_mul,abs_div,abs_neg,abs_one,abs_of_pos ht0]
    have hh := mul_le_mul_of_nonneg_right hlog (one_div_nonneg.mpr ht0.le)
    simpa only [mul_one_div] using hh
  have hxt : |x|≤L := hx.trans (div_le_self hL ht)
  have hf (s : ℝ) (_hs : s∈Icc (-L) L) := Real.differentiableAt_exp (x:=s)
  have hb (s : ℝ) (hs : s∈Icc (-L) L) : ‖deriv Real.exp s‖≤Real.exp L := by
    rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hs.2
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le hf hb (convex_Icc (-L) L)
    (show (0:ℝ)∈Icc (-L) L by constructor <;> linarith) (abs_le.mp hxt)
  have hh' : |Real.exp x-1|≤Real.exp L*|x| := by
    simpa only [Real.norm_eq_abs,Real.exp_zero,sub_zero] using hh
  rw [Real.rpow_def_of_pos hκ]
  calc
    _ ≤ Real.exp L*|x| := hh'
    _ ≤ Real.exp L*(L/t) := mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    _ = _ := by ring

theorem compact_ratio_log_bound {k₀ k₁ κ : ℝ} (hk₀ : 0<k₀) (hκ : κ∈Icc k₀ k₁) :
    |Real.log κ|≤|Real.log k₀|+|Real.log k₁| := by
  have hκp := hk₀.trans_le hκ.1
  have hl := Real.log_le_log hk₀ hκ.1
  have hu := Real.log_le_log hκp hκ.2
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log k₀),abs_nonneg (Real.log k₁)],
    by linarith [le_abs_self (Real.log k₁),abs_nonneg (Real.log k₀)]⟩

theorem min_one_le_small_positive_power {κ t : ℝ} (hκ : 0<κ) (ht : 0≤t) (ht1 : t≤1) :
    min 1 κ≤κ^t := by
  by_cases hκ1 : κ≤1
  · rw [min_eq_right hκ1]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hκ hκ1 ht1
  · rw [min_eq_left (not_le.mp hκ1).le]
    exact Real.one_le_rpow (not_le.mp hκ1).le ht

/-- A uniform strictly positive amplitude floor follows from a peak
floor and compact exponent ratios, before any limit profile is known. -/
theorem normalization_amplitude_lower {p q N k₀ k₁ : ℝ}
    (hp : 0<p) (hq : 0<q) (hN : (1:ℝ)/2≤N)
    (hk₀ : 0<k₀) (hratio : q/p∈Icc k₀ k₁) :
    min 1 k₀*((1:ℝ)/2)^(max 1 k₀⁻¹)≤
      (q/p)^(1/(q+1))*N^((p+1)/(q+1)) := by
  have hκ := div_pos hq hp
  have hq1 : 0<q+1 := by linarith
  have he : (p+1)/(q+1) ≤ max 1 k₀⁻¹ := by
    apply (div_le_iff₀ hq1).mpr
    have hlo := (le_div_iff₀ hp).mp hratio.1
    have hinv := mul_le_mul_of_nonneg_left hlo (inv_pos.mpr hk₀).le
    have hid : k₀⁻¹*(k₀*p)=p := by field_simp [hk₀.ne']
    rw [hid] at hinv
    have hqB := mul_le_mul_of_nonneg_right (le_max_right 1 k₀⁻¹) hq.le
    nlinarith [le_max_left (1:ℝ) k₀⁻¹]
  have hc : min 1 k₀≤(q/p)^(1/(q+1)) :=
    (min_le_min_left 1 hratio.1).trans (min_one_le_small_positive_power hκ
      (by positivity) ((div_le_one hq1).mpr (by linarith)))
  have hn : ((1:ℝ)/2)^(max 1 k₀⁻¹)≤N^((p+1)/(q+1)) := by
    calc
      _ ≤ ((1:ℝ)/2)^((p+1)/(q+1)) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hN (by positivity)
  exact mul_le_mul hc hn (by positivity) (by positivity)

end PlanarArxiv.Multicore
