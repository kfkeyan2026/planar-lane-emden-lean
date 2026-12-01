import PowerParameterCompactLipschitz
import RadialShootingUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.LocalDefects

/-- Uniform local profile convergence and diverging exponents yield the
actual ordinary-power source limit, with no ratio comparability assumption. -/
theorem local_ordinary_power_source_convergence {X : Type*} {K : Set X}
    {p : ℕ → ℝ} {z : ℕ → X → ℝ} {V : X → ℝ} {A : ℝ}
    (hA : 0≤A) (hV : ∀ x∈K,|V x|≤A) (hp : Tendsto p atTop atTop)
    (hbase : ∀ᶠ n in atTop,∀ x∈K,0≤1+z n x/p n)
    (hz : ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,∀ x∈K,|z n x-V x|<ε) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,∀ x∈K,
      |(1+z n x/p n)^(p n)-Real.exp (V x)|<ε := by
  obtain ⟨δ,C,hδ,hC,hsource⟩ := parameterPower_compact_zero_error (A+1) (by linarith)
  have hpinv : Tendsto (fun n => 1/p n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  intro ε hε
  have hη : 0<ε/(2*Real.exp (A+1)) := by positivity
  have hsmall : ∀ᶠ n in atTop,C*(1/p n)<ε/2 := by
    have ht : Tendsto (fun n => C*(1/p n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpinv.const_mul C
    exact ht.eventually (eventually_lt_nhds (half_pos hε))
  filter_upwards [hp.eventually (eventually_gt_atTop 0),
    hpinv.eventually (eventually_lt_nhds hδ),hsmall,hbase,
    hz 1 (by norm_num),hz (ε/(2*Real.exp (A+1))) hη]
    with n hpn hdn hcn hbn hzn hzen
  intro x hx
  have hzx : |z n x|≤A+1 := by
    have ht := abs_add_le (z n x-V x) (V x)
    rw [sub_add_cancel] at ht
    linarith [hzn x hx,hV x hx]
  have hs : |(1+z n x/p n)^(p n)-Real.exp (z n x)|≤C*(1/p n) := by
    have hh := hsource (1/p n) (z n x) ⟨(one_div_pos.mpr hpn).le,hdn.le⟩ (abs_le.mp hzx)
    rw [parameterPower_eq_source (one_div_pos.mpr hpn)] at hh
    simpa only [one_div_one_div,powerSource,max_eq_left (hbn x hx)] using hh
  have he := exp_difference_le ((le_abs_self (z n x)).trans hzx)
    ((le_abs_self (V x)).trans ((hV x hx).trans (by linarith : A≤A+1)))
  have heb : Real.exp (A+1)*|z n x-V x|<ε/2 := by
    have hh := mul_lt_mul_of_pos_left (hzen x hx) (Real.exp_pos (A+1))
    have hid : Real.exp (A+1)*(ε/(2*Real.exp (A+1)))=ε/2 := by
      field_simp
    rwa [hid] at hh
  have ht := abs_sub_le ((1+z n x/p n)^(p n)) (Real.exp (z n x)) (Real.exp (V x))
  linarith

end RadialPower.LocalDefects
