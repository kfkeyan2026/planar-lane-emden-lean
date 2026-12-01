import LinearMatchingParameterLimits
import LinearActualAmplitudeLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear

theorem actual_translation_coefficients_tendsto {p κ ell : ℕ → ℝ} {κ₀ k₀ k₁ E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E)
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop (𝓝 κ₀))
    (hκI : ∀ n, κ n ∈ Icc k₀ k₁) (hell : ∀ n, |ell n| ≤ E) (hκ₀ : 0 < κ₀) :
    Tendsto (fun n => amplitudeU (p n) (κ n*p n)
      (p n*concentrationRate (κ n)+ell n)/κ n) atTop (𝓝 (translationCoefficientU κ₀)) ∧
    Tendsto (fun n => amplitudeV (p n) (κ n*p n)
      (p n*concentrationRate (κ n)+ell n)) atTop (𝓝 (translationCoefficientV κ₀)) := by
  let a : ℕ → ℝ := fun n => amplitudeU (p n) (κ n*p n)
    (p n*concentrationRate (κ n)+ell n)/κ n-translationCoefficientU (κ n)
  let b : ℕ → ℝ := fun n => amplitudeV (p n) (κ n*p n)
    (p n*concentrationRate (κ n)+ell n)-translationCoefficientV (κ n)
  have hab : Tendsto (fun n => |a n|+|b n|) atTop (𝓝 (0:ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨P,_,hb⟩ := actual_translation_coefficients_uniform_limit hk₀ hk hE (ε/2) (half_pos hε)
    filter_upwards [hp.eventually (eventually_ge_atTop P)] with n hn
    have hh := (hb (p n) (κ n) (ell n) hn (hκI n) (hell n)).2.2
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact (show |a n|+|b n| ≤ ε/2 from hh).trans_lt (half_lt_self hε)
  have ha : Tendsto a atTop (𝓝 (0:ℝ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      simpa only [Real.norm_eq_abs] using le_add_of_nonneg_right (abs_nonneg (b n))) hab
  have hb : Tendsto b atTop (𝓝 (0:ℝ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      simpa only [Real.norm_eq_abs] using le_add_of_nonneg_left (abs_nonneg (a n))) hab
  have hd : 1+κ₀ ≠ 0 := by positivity
  have hu : Tendsto (fun n => translationCoefficientU (κ n)) atTop (𝓝 (translationCoefficientU κ₀)) := by
    exact (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.div (tendsto_const_nhds.add hκ) hd)).div hκ hκ₀.ne'
  have hv : Tendsto (fun n => translationCoefficientV (κ n)) atTop (𝓝 (translationCoefficientV κ₀)) := by
    exact Real.continuous_exp.continuousAt.tendsto.comp (hκ.div (tendsto_const_nhds.add hκ) hd)
  constructor
  · simpa only [a,sub_add_cancel,zero_add] using ha.add hu
  · simpa only [b,sub_add_cancel,zero_add] using hb.add hv

end RadialPower.LinearInverse
