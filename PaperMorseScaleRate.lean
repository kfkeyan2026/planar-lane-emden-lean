import PaperMorseSharpPotentialMass
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Construction
open RadialPower.ProjectionCell

/-- The bounded original matching shift does not change exponential
smallness of a positive fractional scale moment after multiplication by p. -/
theorem matching_scale_power_times_p_zero {k₀ k₁ γ H:ℝ}
    (hk₀:0<k₀) (hk:k₀≤k₁) (hγ:0<γ)
    (p κ ell:ℕ→ℝ) (hp:Tendsto p atTop atTop)
    (hκ:∀n,κ n∈Icc k₀ k₁) (hell:∀n,|ell n|≤H) :
    Tendsto (fun n=>p n*(Real.exp (-(p n*concentrationRate (κ n)+ell n)))^γ)
      atTop (𝓝 0) := by
  have hbase:=concentration_error_times_p_tendsto hk₀ hk hγ p κ hp hκ
  apply squeeze_zero' (g:=fun n=>(Real.exp H)^γ*
    (p n*(Real.exp (-(p n*concentrationRate (κ n))))^γ))
  · filter_upwards [hp.eventually_ge_atTop 0] with n hn
    exact mul_nonneg hn (Real.rpow_nonneg (Real.exp_nonneg _) _)
  · filter_upwards [hp.eventually_ge_atTop 0] with n hn
    have hshift:Real.exp (-(p n*concentrationRate (κ n)+ell n))≤
        Real.exp H*Real.exp (-(p n*concentrationRate (κ n))):=by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [(abs_le.mp (hell n)).1]
    have hh:=Real.rpow_le_rpow (Real.exp_nonneg _) hshift hγ.le
    rw [Real.mul_rpow (Real.exp_nonneg _) (Real.exp_nonneg _)] at hh
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hh hn
  · simpa only [mul_zero] using hbase.const_mul ((Real.exp H)^γ)

end PlanarArxiv.Construction
