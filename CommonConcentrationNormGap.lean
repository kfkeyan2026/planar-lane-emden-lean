import CommonConcentrationNearEquality

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.CommonConcentration

/-- A fixed subunit local source mass contradicts actual asymptotic
Young near equality, including the genuine finite-cover and far-field terms. -/
theorem no_fixed_mass_gap {ι : Type*} {l : Filter ι} [NeBot l]
    {r s C A : ι→ℝ} {J B α : ℝ} (hJ : 0<J) (hα : 0<α) (hα1 : α<1)
    (hr : Tendsto r l (𝓝 1)) (hs : Tendsto s l atTop)
    (hC : Tendsto C l atTop) (hAC : Tendsto (fun n=>A n/C n) l (𝓝 1))
    (hgap : ∀ᶠ n in l,A n≤J^(1/s n)*(C n*α^(1/r n)+B)) : False := by
  have hsinv : Tendsto (fun n=>1/s n) l (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have hrinv : Tendsto (fun n=>1/r n) l (𝓝 1) := by
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).div hr one_ne_zero
    change Tendsto (fun n=>1/r n) l (𝓝 (1/1)) at ht
    simpa only [one_div_one] using ht
  have hJlim : Tendsto (fun n=>J^(1/s n)) l (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x:=J)).rpow hsinv (Or.inl hJ.ne')
  have hαlim : Tendsto (fun n=>α^(1/r n)) l (𝓝 α) := by
    simpa only [Real.rpow_one] using
      (tendsto_const_nhds (x:=α)).rpow hrinv (Or.inl hα.ne')
  have hB : Tendsto (fun n=>B/C n) l (𝓝 0) := hC.const_div_atTop B
  have hright : Tendsto (fun n=>J^(1/s n)*(α^(1/r n)+B/C n)) l (𝓝 α) := by
    simpa only [add_zero,one_mul] using hJlim.mul (hαlim.add hB)
  have hle : ∀ᶠ n in l,A n/C n≤J^(1/s n)*(α^(1/r n)+B/C n) := by
    filter_upwards [hgap,hC.eventually (eventually_gt_atTop 0)] with n hn hc
    have hd := div_le_div_of_nonneg_right hn hc.le
    have heq : (J^(1/s n)*(C n*α^(1/r n)+B))/C n =
        J^(1/s n)*(α^(1/r n)+B/C n) := by field_simp
    rwa [heq] at hd
  exact (not_le_of_gt hα1) (le_of_tendsto_of_tendsto hAC hright hle)

/-- Vanishing nonnegative ratios stay vanishing when raised to arbitrary
real powers at least one; no boundedness of those exponents is needed. -/
theorem variable_power_tendsto_zero {ι : Type*} {l : Filter ι}
    {t s : ι→ℝ} (ht : Tendsto t l (𝓝 0))
    (ht0 : ∀ᶠ n in l, 0 ≤ t n) (hs : ∀ᶠ n in l, 1 ≤ s n) :
    Tendsto (fun n=>(t n)^(s n)) l (𝓝 0) := by
  apply squeeze_zero' _ _ ht
  · filter_upwards [ht0] with n hn using Real.rpow_nonneg hn _
  · filter_upwards [ht0,hs,ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with n hn hs' hu
    exact Real.rpow_le_self_of_le_one hn hu.le hs'

end PlanarPDE.CommonConcentration
