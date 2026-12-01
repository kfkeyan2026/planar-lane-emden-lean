import LinearPhysicalGramDomain
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell

theorem bounded_shift_div_large_tendsto {p t : ℕ → ℝ} {E : ℝ}
    (hp : Tendsto p atTop atTop) (ht : ∀ n, |t n| ≤ E) :
    Tendsto (fun n => t n/p n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1/p n) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hp
  have hh : Tendsto (fun n => |t n/p n|) atTop (𝓝 (0:ℝ)) := by
    apply squeeze_zero' (g := fun n => E*(1/p n))
      (Eventually.of_forall (fun n => abs_nonneg _)) _
      (by simpa using hi.const_mul E)
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
    rw [abs_div,abs_of_pos hn]
    simpa only [div_eq_mul_inv,one_div,one_mul] using div_le_div_of_nonneg_right (ht n) hn.le
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hh)

theorem matching_central_parameter_tendsto {p κ t : ℕ → ℝ} {κ₀ E : ℝ}
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop (𝓝 κ₀))
    (hk : 0 < κ₀) (ht : ∀ n, |t n| ≤ E) :
    Tendsto (fun n => massRatioParameter globalSolution (κ n)+t n/p n) atTop
      (𝓝 (massRatioParameter globalSolution κ₀)) := by
  simpa using ((massRatioParameter_continuousAt globalSolution hk).tendsto.comp hκ).add
    (bounded_shift_div_large_tendsto hp ht)

theorem matching_scale_tendsto {p κ ell : ℕ → ℝ} {κ₀ E : ℝ}
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop (𝓝 κ₀))
    (hk : 0 < κ₀) (hell : ∀ n, |ell n| ≤ E) :
    Tendsto (fun n => Real.exp (-(p n*concentrationRate (κ n)+ell n))) atTop (𝓝 0) := by
  have hd : 2*(1+κ₀) ≠ 0 := by positivity
  have hc : Tendsto (fun n => concentrationRate (κ n)) atTop (𝓝 (concentrationRate κ₀)) :=
    hκ.div (tendsto_const_nhds.mul (tendsto_const_nhds.add hκ)) hd
  have hpos : 0 < concentrationRate κ₀ := by unfold concentrationRate; positivity
  have hh : Tendsto (fun n => p n*concentrationRate (κ n)) atTop atTop :=
    hp.atTop_mul_pos hpos hc
  have hl : Tendsto (fun n => p n*concentrationRate (κ n)+ell n) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-E) hh)
    exact Eventually.of_forall (fun n => add_le_add le_rfl (neg_le_of_abs_le (hell n)))
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)

end RadialPower.LinearInverse
