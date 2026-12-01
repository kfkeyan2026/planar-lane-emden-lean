import FinitePowerLocalSources
import ResidualPhysicalPower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear

/-- The true first source derivative differs from the actual source by O(1/p)
uniformly on bounded arguments, with positive base established explicitly. -/
theorem finite_source_derivative_error {p z A:ℝ} (hp:1<p) (hA:0≤A)
    (hz:|z|≤A) (hsmall:1/p≤1/(2*(A+1))) :
    |deriv (powerSource p) z-powerSource p z|≤(2*Real.exp A*A)*(1/p) := by
  have hp0:0<p := by linarith
  have hhalf:|z/p|≤1/2 := by
    rw [abs_div,abs_of_pos hp0]
    calc
      _ ≤ A/p := div_le_div_of_nonneg_right hz hp0.le
      _ = A*(1/p) := by ring
      _ ≤ A*(1/(2*(A+1))) := mul_le_mul_of_nonneg_left hsmall hA
      _ ≤ 1/2 := by
        have hd:0<2*(A+1) := by positivity
        rw [mul_one_div]
        apply (div_le_iff₀ hd).mpr
        nlinarith
  have hb:1/2≤1+z/p := by linarith [neg_le_of_abs_le hhalf]
  have hb0:0<1+z/p := by linarith
  have hder:deriv (powerSource p) z=powerSource p z/(1+z/p) := by
    rw [Residual.deriv_powerSource hp,powerSource,max_eq_left hb0.le]
    exact Real.rpow_sub_one hb0.ne' _
  have he:deriv (powerSource p) z-powerSource p z=
      -(powerSource p z)*(z/p)/(1+z/p) := by
    rw [hder]
    apply (eq_div_iff hb0.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ hb0.ne']
    ring
  rw [he,abs_div,abs_mul,abs_neg,abs_of_nonneg (powerSource_nonneg p z),abs_of_pos hb0]
  have hpow:powerSource p z≤Real.exp A :=
    (powerSource_le_exp hp0 z).trans (Real.exp_le_exp.mpr ((le_abs_self z).trans hz))
  have hab:|z/p|≤A*(1/p) := by
    rw [abs_div,abs_of_pos hp0]
    simpa only [div_eq_mul_inv,one_mul] using div_le_div_of_nonneg_right hz hp0.le
  apply (div_le_iff₀ hb0).mpr
  have hnum:=mul_le_mul hpow hab (abs_nonneg (z/p)) (Real.exp_pos A).le
  have hc:0≤Real.exp A*A*(1/p) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb hc]

/-- Actual finite profile potentials converge on every fixed radial interval,
uniformly in bounded central data and in all genuine initial-value solutions. -/
theorem finite_potential_local_entire_bound (S R:ℝ) (hS:0≤S) (hR:0≤R) :
    ∃δ K:ℝ,0<δ ∧ 0<K ∧ ∀p q s:ℝ,
      1<p→1<q→1/p≤δ→1/q≤δ→|s|≤S→
      ∀a:PowerSolution p q s,∀b:RadialShooting.Solution s,∀r∈Icc 0 R,
      |deriv (powerSource p) (a.v r)-Real.exp (b.v r)|+
      |deriv (powerSource q) (a.u r)-Real.exp (b.u r)|≤K*(1/p+1/q) := by
  obtain ⟨δ₀,K₀,hδ₀,hK₀,hsrc⟩:=finite_power_local_source_bound S R hS hR
  let A:=S+(1+Real.exp S)*R^2
  have hA:0≤A := by dsimp [A]; positivity
  refine ⟨min δ₀ (1/(2*(A+1))),K₀+2*Real.exp A*A,
    lt_min hδ₀ (by positivity),by positivity,?_⟩
  intro p q s hp hq hpd hqd hs a b r hr
  have hp0:0<p := by linarith
  have hq0:0<q := by linarith
  have hab:=a.compact_argument_bounds hp0 hq0 hs hr
  have hv:=finite_source_derivative_error hp hA hab.2 (hpd.trans (min_le_right _ _))
  have hu:=finite_source_derivative_error hq hA hab.1 (hqd.trans (min_le_right _ _))
  have hh:=hsrc p q s hp0 hq0 (hpd.trans (min_le_left _ _))
    (hqd.trans (min_le_left _ _)) hs a b r hr
  have hv':=abs_sub_le (deriv (powerSource p) (a.v r)) (powerSource p (a.v r)) (Real.exp (b.v r))
  have hu':=abs_sub_le (deriv (powerSource q) (a.u r)) (powerSource q (a.u r)) (Real.exp (b.u r))
  nlinarith

end RadialPower.ProjectedLinear
