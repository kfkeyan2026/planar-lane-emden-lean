import LargeRatioCorrectorEnergyMoments
import LargeRatioCorrectorProfileOrder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem negative_exp_times_abs {x a : ℝ} (hx : x ≤ 0) (ha : 0 < a) :
    |x| * Real.exp x ≤ (1/a)*Real.exp ((1-a)*x) := by
  have hh := Real.add_one_le_exp (-a*x)
  have hm := mul_le_mul_of_nonneg_right (show -a*x ≤ Real.exp (-a*x) by linarith)
    (Real.exp_pos x).le
  rw [←Real.exp_add] at hm
  rw [abs_of_nonpos hx]
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ ha).mpr
  convert! hm using 1 <;> ring

theorem prescribed_ratio_u_energy_tail {κ r : ℝ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) :
    let sol := globalSolution (massRatioParameter globalSolution κ)
    |r*(Real.exp (sol.u r)*sol.u r)| ≤
      (4*Real.exp ((3/2)*Real.log 8))/r^2 := by
  let sol := globalSolution (massRatioParameter globalSolution κ)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hu0 : sol.u r ≤ 0 :=
    (sol.decrease_and_tendsto.2.2.1 r hr0.le).1.trans (prescribed_ratio_profile_order hκ hr0.le).1
  have hh := negative_exp_times_abs hu0 (by norm_num : (0:ℝ)<1/4)
  norm_num at hh
  have hu := (prescribed_ratio_log_profile_bounds hκ (Real.log_nonneg hr)).1
  rw [Real.exp_log hr0] at hu
  have he : Real.exp ((3/4)*sol.u r) ≤ Real.exp ((3/2)*Real.log 8)/r^3 := by
    have hm := Real.exp_le_exp.mpr (show (3/4)*sol.u r ≤ (3/2)*Real.log 8-3*Real.log r by linarith)
    rw [Real.exp_sub,show (3:ℝ)*Real.log r=(3:ℕ)*Real.log r by norm_num,
      Real.exp_nat_mul,Real.exp_log hr0] at hm
    exact hm
  change |r*(Real.exp (sol.u r)*sol.u r)| ≤ _
  rw [abs_mul,abs_of_pos hr0,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hb := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left he (by norm_num))) hr0.le
  convert! hb using 1
  · ring
  · field_simp

/-- A single bound for the actual U energy moment for every prescribed
ratio κ≥1; the proof uses U≤W and a fixed integrable inverse-square tail. -/
theorem prescribed_ratio_u_energy_moment_bound :
    ∃C:ℝ,0<C ∧ ∀κ:ℝ,1 ≤ κ →
      let sol := globalSolution (massRatioParameter globalSolution κ)
      |∫r in Ioi (0:ℝ),r*(Real.exp (sol.u r)*sol.u r)| ≤ C := by
  let B := 4*Real.exp ((3/2)*Real.log 8)
  have hB : 0 < B := by dsimp [B];positivity
  refine ⟨1+B,by positivity,?_⟩
  intro κ hκ sol
  let f := fun r:ℝ => r*(Real.exp (sol.u r)*sol.u r)
  have hm : FiniteMass sol := (massRatioParameter_spec globalSolution (by linarith : 0<κ)).1
  have hi : IntegrableOn f (Ioi 0) := (actual_profile_energy_moments_integrable sol hm).1
  have hit : IntegrableOn f (Ioi 1) := hi.mono_set (Ioi_subset_Ioi (by norm_num))
  have hsmall : |∫r in (0:ℝ)..1,f r| ≤ 1 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) (a:=(0:ℝ)) (b:=1)
      (f:=f) (fun r hr => ?_)
    · simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using hh
    · have hr' : r∈Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1)] using hr
      have hu0 : sol.u r ≤ 0 := (sol.decrease_and_tendsto.2.2.1 r hr'.1.le).1.trans
        (prescribed_ratio_profile_order hκ hr'.1.le).1
      have he := negative_exp_times_abs hu0 (by norm_num : (0:ℝ)<1)
      norm_num at he
      rw [Real.norm_eq_abs]
      dsimp only [f]
      rw [abs_mul,abs_of_pos hr'.1,abs_mul,abs_of_pos (Real.exp_pos _)]
      calc
        r*(Real.exp (sol.u r)*|sol.u r|)=r*(|sol.u r| * Real.exp (sol.u r)) := by ring
        _ ≤ r*1 := mul_le_mul_of_nonneg_left he hr'.1.le
        _ ≤ 1 := by simpa only [mul_one] using hr'.2
  have hpowi : IntegrableOn (fun r:ℝ => r^(-2:ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hpow : (∫r in Ioi (1:ℝ),r^(-2:ℝ))=1 := by
    convert integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one using 1
    norm_num
  have htail : |∫r in Ioi (1:ℝ),f r| ≤ B := by
    apply (abs_integral_le_integral_abs).trans
    calc
      (∫r in Ioi (1:ℝ),|f r|) ≤ ∫r in Ioi (1:ℝ),B*r^(-2:ℝ) := by
        apply integral_mono_ae hit.abs (hpowi.const_mul B)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := zero_lt_one.trans hr
        have hh := prescribed_ratio_u_energy_tail hκ hr.le
        change |f r| ≤ B/r^2 at hh
        rw [show r^(-2:ℝ)=(r^2)⁻¹ by
          rw [show (-2:ℝ)=-(2:ℝ) by norm_num,Real.rpow_neg hr0.le,Real.rpow_two]]
        exact hh
      _=B := by rw [integral_const_mul,hpow,mul_one]
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi hit
  change |∫r in Ioi (0:ℝ),f r| ≤ 1+B
  rw [←hsplit]
  exact (abs_add_le _ _).trans (add_le_add hsmall htail)

end RadialShooting.LargeRatioCorrector
