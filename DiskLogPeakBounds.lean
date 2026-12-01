import DiskFluxLower
import DiskMomentGrowth
import Mathlib.Order.Filter.ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

/-- The sharp peak bound, with thresholds derived from p,q → ∞. -/
theorem disk_peak_log_eventually_v {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (hpTop : Tendsto p atTop atTop) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) {c : ℝ} (hc : c < Real.exp 1) :
    ∀ᶠ n in atTop, c ≤ p n*(s n).v 0/Real.log (q n) := by
  have hd : 2*c/Real.exp 1 < 2 := (div_lt_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  obtain ⟨α,hαlow,hα2⟩ := exists_between (max_lt (by norm_num : (0:ℝ)<2) hd)
  have hα : 0 < α := (le_max_left _ _).trans_lt hαlow
  have hclim : c < Real.exp 1*α*(1/2) := by
    have h := (div_lt_iff₀ (Real.exp_pos 1)).mp ((le_max_right _ _).trans_lt hαlow)
    nlinarith
  have hL : Tendsto (fun n => Real.exp 1*α*Real.exp (2*Real.log (2-α)/p n))
      atTop (𝓝 (Real.exp 1*α)) := by
    have h := ((Real.continuous_exp.tendsto 0).comp
      (hpTop.const_div_atTop (2*Real.log (2-α)))).const_mul (Real.exp 1*α)
    simpa only [Real.exp_zero,mul_one,Function.comp_def] using h
  have hm := disk_moment_growth_u (fun n => (s n).exchange) hqTop hp hrv hru he
  have hprod := hL.mul hm.1
  filter_upwards [hprod.eventually_const_lt hclim,
    hm.1.eventually_const_lt (by norm_num : (0:ℝ)<1/2),hm.2,
    hpTop.eventually_gt_atTop 1,hqTop.eventually_gt_atTop 1] with n hn hC hmoment hpn hqn
  have hp0 : 0 < p n := by linarith
  have hq0 : 0 < q n := by linarith
  have hlog : 0 < Real.log (q n) := Real.log_pos hqn
  have hb := (s n).disk_radial_power_mass_positive_u hq0 he
  have hflux := (s n).disk_flux_lower_fixed hpn hqn (hru n) (hrv n) he hα hα2
  simp only [Solution.exchange] at hmoment
  have hbase := (le_div_iff₀ hb).mp hmoment
  have hbasep := mul_le_mul_of_nonneg_left hbase hp0.le
  have hmid : diskMomentCoefficient (q n)*
      (p n*radialMass (fun t => (rayProfile (s n).u e t)^(q n)) 1) ≤
      p n*(s n).v 0/Real.log (q n) := by
    apply (le_div_iff₀ hlog).mpr
    nlinarith only [hbasep]
  have hmult := mul_le_mul_of_nonneg_right hflux hC.le
  apply hn.le.trans
  apply le_trans _ hmid
  simpa only [mul_comm] using hmult

theorem disk_peak_log_eventually_u {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hq : ∀ n, 0 ≤ q n) (hpTop : Tendsto p atTop atTop) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) {c : ℝ} (hc : c < Real.exp 1) :
    ∀ᶠ n in atTop, c ≤ q n*(s n).u 0/Real.log (p n) :=
  disk_peak_log_eventually_v (fun n => (s n).exchange) hq hqTop hpTop hrv hru he hc

/-- Extended lower limits allow the peak quotient to grow without bound. -/
lemma ofReal_le_liminf_of_eventual_lower {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ c < a, ∀ᶠ n in atTop, c ≤ f n) :
    ENNReal.ofReal a ≤ liminf (fun n => ENNReal.ofReal (f n)) atTop := by
  apply (le_liminf_iff').mpr
  intro b hb
  have hbtop : b ≠ ⊤ := ne_top_of_lt (hb.trans (ENNReal.ofReal_lt_top))
  have hbreal : b.toReal < a := by
    have h' := (ENNReal.toReal_lt_toReal hbtop ENNReal.ofReal_ne_top).mpr hb
    simpa only [ENNReal.toReal_ofReal ha] using h'
  filter_upwards [h b.toReal hbreal] with n hn
  rw [←ENNReal.ofReal_toReal hbtop]
  exact ENNReal.ofReal_le_ofReal hn

theorem disk_peak_log_liminf {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    (hpTop : Tendsto p atTop atTop) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) :
    (ENNReal.ofReal (Real.exp 1) ≤ liminf (fun n => ENNReal.ofReal
      (p n*(s n).v 0/Real.log (q n))) atTop) ∧
    (ENNReal.ofReal (Real.exp 1) ≤ liminf (fun n => ENNReal.ofReal
      (q n*(s n).u 0/Real.log (p n))) atTop) := by
  exact ⟨ofReal_le_liminf_of_eventual_lower (Real.exp_pos 1).le
      (fun _ hc => disk_peak_log_eventually_v s hp hpTop hqTop hru hrv he hc),
    ofReal_le_liminf_of_eventual_lower (Real.exp_pos 1).le
      (fun _ hc => disk_peak_log_eventually_u s hq hpTop hqTop hru hrv he hc)⟩

theorem disk_bounded_v_log_bigO {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (hpTop : Tendsto p atTop atTop) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) (hN : BddAbove (range (fun n => (s n).v 0))) :
    (fun n => Real.log (q n)) =O[atTop] p := by
  obtain ⟨K,hK⟩ := hN
  apply Asymptotics.IsBigO.of_bound K
  have hc : (1:ℝ) < Real.exp 1 := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by norm_num : (0:ℝ)<1)
  filter_upwards [disk_peak_log_eventually_v s hp hpTop hqTop hru hrv he hc,
    hqTop.eventually_gt_atTop 1] with n hn hqn
  have hlog := Real.log_pos hqn
  have hineq := (le_div_iff₀ hlog).mp hn
  have hbound := mul_le_mul_of_nonneg_left (hK (mem_range_self n)) (hp n)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hlog,abs_of_nonneg (hp n)]
  nlinarith

theorem disk_bounded_u_log_bigO {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hq : ∀ n, 0 ≤ q n) (hpTop : Tendsto p atTop atTop) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) (hM : BddAbove (range (fun n => (s n).u 0))) :
    (fun n => Real.log (p n)) =O[atTop] q :=
  disk_bounded_v_log_bigO (fun n => (s n).exchange) hq hqTop hpTop hrv hru he hM

end PlanarPDE

#print axioms PlanarPDE.disk_peak_log_liminf
#print axioms PlanarPDE.disk_bounded_v_log_bigO
#print axioms PlanarPDE.disk_bounded_u_log_bigO
