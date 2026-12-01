import GreenQuotientLogBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.GreenQuotient

theorem sigma_log_tendsto_zero {ι : Type*} {l : Filter ι} {σ : ι → ℝ}
    (hσ : ∀ᶠ n in l, 0 < σ n) (ht : Tendsto σ l (𝓝 0)) :
    Tendsto (fun n => σ n * Real.log (Real.exp 1 / σ n)) l (𝓝 0) := by
  have hm := (Real.continuous_mul_log.tendsto 0).comp ht
  have hb : Tendsto (fun n => σ n - σ n * Real.log (σ n)) l (𝓝 0) := by
    simpa using ht.sub hm
  apply hb.congr'
  filter_upwards [hσ] with n hn
  rw [Real.log_div (Real.exp_pos 1).ne' hn.ne', Real.log_exp]
  ring

/-- A genuine uniform logarithmic error estimate implies the normalized
Green quotient limit along every positive exponent path. -/
theorem normalized_quotient_tendsto {ι : Type*} {l : Filter ι}
    {σ S : ι → ℝ} {C : ℝ} (hσ : ∀ᶠ n in l, 0 < σ n)
    (hS : ∀ᶠ n in l, 0 < S n) (ht : Tendsto σ l (𝓝 0))
    (he : ∀ᶠ n in l,
      |Real.log (S n / (4 * Real.pi * Real.exp 1 * σ n))| ≤
        C * σ n * Real.log (Real.exp 1 / σ n)) :
    Tendsto (fun n => S n / σ n) l (𝓝 (4 * Real.pi * Real.exp 1)) := by
  have hr := sigma_log_tendsto_zero hσ ht
  have hmajor : Tendsto (fun n => C * σ n * Real.log (Real.exp 1 / σ n))
      l (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using tendsto_const_nhds.mul hr
  have hlog : Tendsto (fun n => Real.log (S n / (4 * Real.pi * Real.exp 1 * σ n)))
      l (𝓝 0) := by
    apply squeeze_zero_norm' _ hmajor
    simpa only [Real.norm_eq_abs] using he
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  have hratio : Tendsto (fun n => S n / (4 * Real.pi * Real.exp 1 * σ n))
      l (𝓝 1) := by
    have heq : (fun n => Real.exp (Real.log
        (S n / (4 * Real.pi * Real.exp 1 * σ n)))) =ᶠ[l]
        (fun n => S n / (4 * Real.pi * Real.exp 1 * σ n)) := by
      filter_upwards [hσ,hS] with n hn hs
      exact Real.exp_log (by positivity)
    have hexp' : Tendsto (fun n => Real.exp (Real.log
        (S n / (4 * Real.pi * Real.exp 1 * σ n)))) l (𝓝 1) := by
      simpa only [Real.exp_zero, Function.comp_def] using hexp
    exact hexp'.congr' heq
  have hscaled := hratio.mul_const (4 * Real.pi * Real.exp 1)
  have hscaled' : Tendsto (fun n =>
      (S n / (4 * Real.pi * Real.exp 1 * σ n)) * (4 * Real.pi * Real.exp 1))
      l (𝓝 (4 * Real.pi * Real.exp 1)) := by
    simpa only [one_mul] using hscaled
  apply hscaled'.congr'
  filter_upwards [hσ] with n hn
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have he1 : Real.exp (1:ℝ) ≠ 0 := (Real.exp_pos 1).ne'
  field_simp

theorem exponent_sigma_bounds {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    0 < 1/(p+1)+1/(q+1) ∧ 1/(p+1)+1/(q+1) ≤ (2:ℝ)/3 := by
  have hp1 : 0 < p+1 := by linarith
  have hq1 : 0 < q+1 := by linarith
  constructor
  · positivity
  · have hp3 : 1/(p+1) ≤ (1:ℝ)/3 :=
      (div_le_div_iff₀ hp1 (by norm_num)).mpr (by linarith)
    have hq3 : 1/(q+1) ≤ (1:ℝ)/3 :=
      (div_le_div_iff₀ hq1 (by norm_num)).mpr (by linarith)
    linarith

theorem exponent_sigma_tendsto_zero {ι : Type*} {l : Filter ι} {p q : ι → ℝ}
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun n => 1/(p n+1)+1/(q n+1)) l (𝓝 0) := by
  have hp1 := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right l 1 hp)
  have hq1 := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right l 1 hq)
  simpa only [Function.comp_def, one_div, zero_add] using hp1.add hq1

end PlanarPDE.GreenQuotient
