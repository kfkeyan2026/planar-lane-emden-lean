import PeakEndpointLimits
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter
open scoped Topology

namespace PlanarPDE

/-- The double logarithmic height bound in Corollary 5.4 follows directly
from the proved PDE comparisons. -/
theorem Solution.endpoint_logheight_bounds {D : Domain} {p q K : ℝ}
    (s : Solution D p q) (t : Torsion D) (hp : 1 < p) (hpq : p ≤ q)
    (hN : uniformNorm D s.v ≤ K) :
    (-(p + 1) / (p * q - 1)) * Real.log (uniformNorm D t.τ) ≤
      Real.log (uniformNorm D s.u) ∧
    Real.log (uniformNorm D s.u) ≤
      ((p + 1) * Real.log K + Real.log ((q + 1) / (p + 1))) / (q + 1) :=
  ⟨s.endpoint_log_lower t hp (hp.trans_le hpq), s.endpoint_log_upper hp hpq hN⟩

/-- A genuine derivative bridge, using the continuous extension of the
exponential divided difference at zero. It also handles infinitely many
indices at which the logarithm is exactly zero. -/
theorem scaled_height_tendsto_of_scaled_log {p M : ℕ → ℝ} {L : ℝ}
    (hM : ∀ n, 0 < M n)
    (hlog : Tendsto (fun n => Real.log (M n)) atTop (𝓝 0))
    (hscaled : Tendsto (fun n => p n * Real.log (M n)) atTop (𝓝 L)) :
    Tendsto (fun n => p n * (M n - 1)) atTop (𝓝 L) := by
  have hd : ContinuousAt (dslope Real.exp 0) 0 :=
    continuousAt_dslope_same.mpr (Real.differentiable_exp 0)
  have hslope : Tendsto (fun n => dslope Real.exp 0 (Real.log (M n))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, dslope_same, Real.deriv_exp, Real.exp_zero] using
      hd.tendsto.comp hlog
  have h := hscaled.mul hslope
  simp only [mul_one] at h
  apply h.congr
  intro n
  have he : Real.log (M n) * dslope Real.exp 0 (Real.log (M n)) = M n - 1 := by
    simpa only [sub_zero, smul_eq_mul, Real.exp_zero, Real.exp_log (hM n)] using
      sub_smul_dslope Real.exp 0 (Real.log (M n))
  rw [mul_assoc, he]

lemma log_tendsto_zero_of_scaled_log {p M : ℕ → ℝ} {L : ℝ}
    (hp : Tendsto p atTop atTop)
    (hscaled : Tendsto (fun n => p n * Real.log (M n)) atTop (𝓝 L)) :
    Tendsto (fun n => Real.log (M n)) atTop (𝓝 0) := by
  apply (hscaled.div_atTop hp).congr'
  filter_upwards [hp.eventually_gt_atTop 0] with n hpn
  exact mul_div_cancel_left₀ _ hpn.ne'

lemma weighted_log_tendsto_zero_of_quadratic_lower
    {p q : ℕ → ℝ} {c : ℝ} (hp : Tendsto p atTop atTop)
    (hq : Tendsto q atTop atTop) (hc : 0 < c)
    (hquad : ∀ᶠ n in atTop, c * (p n) ^ 2 ≤ q n) :
    Tendsto (fun n => p n * Real.log (q n + 1) / (q n + 1)) atTop (𝓝 0) := by
  have hqshift : Tendsto (fun n => q n + 1) atTop atTop := hq.atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun n => Real.log (q n + 1) / Real.sqrt (q n + 1)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hqshift
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using h
  have hupper : Tendsto (fun n => (1 / Real.sqrt c) *
      (Real.log (q n + 1) / Real.sqrt (q n + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 1 / Real.sqrt c)).mul hlog
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1] with n hpn hqn
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by linarith)
  · filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1, hquad] with n hpn hqn hquadn
    have hQ : 0 < q n + 1 := by linarith
    have hlogQ : 0 ≤ Real.log (q n + 1) := Real.log_nonneg (by linarith)
    have hsquare : (p n) ^ 2 ≤ (q n + 1) / c := (le_div_iff₀ hc).mpr (by nlinarith)
    have hpsqrt := Real.le_sqrt_of_sq_le hsquare
    rw [Real.sqrt_div hQ.le] at hpsqrt
    calc
      p n * Real.log (q n + 1) / (q n + 1) ≤
          (Real.sqrt (q n + 1) / Real.sqrt c) * Real.log (q n + 1) / (q n + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpsqrt hlogQ) hQ.le
      _ = (1 / Real.sqrt c) * Real.log (q n + 1) *
          (Real.sqrt (q n + 1) / (q n + 1)) := by ring
      _ = (1 / Real.sqrt c) * (Real.log (q n + 1) / Real.sqrt (q n + 1)) := by
        rw [Real.sqrt_div_self']
        ring

lemma shifted_quadratic_ratio_tendsto {p q : ℕ → ℝ} {γ : ℝ}
    (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop (𝓝 γ)) :
    Tendsto (fun n => (q n + 1) / (p n) ^ 2) atTop (𝓝 γ) := by
  have hi := hp.const_div_atTop 1
  have h := hr.add (hi.pow 2)
  simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero, add_div, div_pow, one_pow] using h

lemma shifted_quadratic_ratio_atTop {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop atTop) :
    Tendsto (fun n => (q n + 1) / (p n) ^ 2) atTop atTop := by
  have h := hr.atTop_add ((hp.const_div_atTop 1).pow 2)
  simpa only [add_div, div_pow, one_pow] using h

lemma one_add_inv_tendsto_one {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n => 1 + 1 / p n) atTop (𝓝 1) := by
  simpa only [add_zero] using tendsto_const_nhds.add (hp.const_div_atTop 1)

lemma scaled_peak_coefficient_eq {p q : ℝ} (hp : p ≠ 0) (hq : q + 1 ≠ 0) :
    (1 + 1 / p) / ((q + 1) / p ^ 2) = p * (p + 1) / (q + 1) := by
  field_simp

lemma scaled_peak_coefficient_tendsto_zero {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop atTop) :
    Tendsto (fun n => p n * (p n + 1) / (q n + 1)) atTop (𝓝 0) := by
  apply ((one_add_inv_tendsto_one hp).div_atTop (shifted_quadratic_ratio_atTop hp hr)).congr'
  filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1] with n hpn hqn
  exact scaled_peak_coefficient_eq (by linarith) (by linarith)

lemma scaled_peak_coefficient_tendsto {p q : ℕ → ℝ} {γ : ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) (hγ : 0 < γ)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop (𝓝 γ)) :
    Tendsto (fun n => p n * (p n + 1) / (q n + 1)) atTop (𝓝 (1 / γ)) := by
  apply ((one_add_inv_tendsto_one hp).div (shifted_quadratic_ratio_tendsto hp hr) hγ.ne').congr'
  filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1] with n hpn hqn
  exact scaled_peak_coefficient_eq (by linarith) (by linarith)

/-- The scaled logarithmic error still comes from the actual ordered PDE
comparison. Its smallness is not a hypothesis. -/
theorem Solution.scaled_log_balance_error_bound {D : Domain} {p q : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hpq : p ≤ q) :
    0 ≤ p * Real.log (uniformNorm D s.u) -
      (p * (p + 1) / (q + 1)) * Real.log (uniformNorm D s.v) ∧
    p * Real.log (uniformNorm D s.u) -
      (p * (p + 1) / (q + 1)) * Real.log (uniformNorm D s.v) ≤
        p * Real.log (q + 1) / (q + 1) := by
  have hp0 : 0 ≤ p := by linarith
  have hQ : 0 < q + 1 := by linarith
  have hbal := s.pde_log_balance_ordered hp hpq
  rw [← s.uniformNorm_u, ← s.uniformNorm_v] at hbal
  have hlogratio : Real.log ((q + 1) / (p + 1)) ≤ Real.log (q + 1) := by
    rw [Real.log_div hQ.ne' (by linarith : p + 1 ≠ 0)]
    have hlogp : 0 ≤ Real.log (p + 1) := Real.log_nonneg (by linarith)
    linarith
  have heq : p * Real.log (uniformNorm D s.u) -
      (p * (p + 1) / (q + 1)) * Real.log (uniformNorm D s.v) =
      p * ((q + 1) * Real.log (uniformNorm D s.u) -
        (p + 1) * Real.log (uniformNorm D s.v)) / (q + 1) := by
    field_simp
  rw [heq]
  exact ⟨div_nonneg (mul_nonneg hp0 hbal.1) hQ.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbal.2.trans hlogratio) hp0) hQ.le⟩

theorem Solution.scaled_log_upper {D : Domain} {p q K : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hpq : p ≤ q)
    (hN : uniformNorm D s.v ≤ K) :
    p * Real.log (uniformNorm D s.u) ≤
      (p * (p + 1) / (q + 1)) * Real.log K + p * Real.log (q + 1) / (q + 1) := by
  have hNpos : 0 < uniformNorm D s.v := by
    rw [s.uniformNorm_v]
    exact peak_pos D s.continuous_v s.positive_v
  have hc : 0 ≤ p * (p + 1) / (q + 1) := by
    apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hlogN := mul_le_mul_of_nonneg_left (Real.log_le_log hNpos hN) hc
  have hb := (s.scaled_log_balance_error_bound hp hpq).2
  linarith

theorem Solution.scaled_log_lower {D : Domain} {p q : ℝ}
    (s : Solution D p q) (t : Torsion D) (hp : 1 < p) (hq : 1 < q) :
    -(p * (p + 1) / (p * q - 1)) * Real.log (uniformNorm D t.τ) ≤
      p * Real.log (uniformNorm D s.u) := by
  have h := mul_le_mul_of_nonneg_left (s.endpoint_log_lower t hp hq) (by linarith : 0 ≤ p)
  have heq : -(p * (p + 1) / (p * q - 1)) * Real.log (uniformNorm D t.τ) =
      p * ((-(p + 1) / (p * q - 1)) * Real.log (uniformNorm D t.τ)) := by ring
  rw [heq]
  exact h

lemma superquadratic_ratio_atTop {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop atTop) :
    Tendsto (fun n => q n / p n) atTop atTop := by
  apply (hr.atTop_mul_atTop₀ hp).congr'
  filter_upwards [hp.eventually_gt_atTop 0] with n hpn
  field_simp

lemma scaled_torsion_exponent_tendsto_zero {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hInv : Tendsto (fun n => p n / q n) atTop (𝓝 0)) :
    Tendsto (fun n => p n * (p n + 1) / (p n * q n - 1)) atTop (𝓝 0) := by
  have hip := hp.const_div_atTop 1
  have hiq := hq.const_div_atTop 1
  have h := (hInv.add hiq).div (tendsto_const_nhds.sub (hip.mul hiq))
    (by norm_num : (1 : ℝ) - 0 * 0 ≠ 0)
  simp only [zero_add, zero_mul, sub_zero, zero_div] at h
  apply h.congr'
  filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1] with n hpn hqn
  have hp0 : p n ≠ 0 := by linarith
  have hq0 : q n ≠ 0 := by linarith
  have hd : p n * q n - 1 ≠ 0 := by nlinarith
  have he : 1 - 1 / p n * (1 / q n) = (p n * q n - 1) / (p n * q n) := by field_simp
  have hi : 1 - 1 / p n * (1 / q n) ≠ 0 := he ▸ div_ne_zero hd (mul_ne_zero hp0 hq0)
  change (p n / q n + 1 / q n) / (1 - 1 / p n * (1 / q n)) = _
  field_simp

lemma eventual_quadratic_lower_of_atTop {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop atTop) :
    ∀ᶠ n in atTop, (1 : ℝ) * (p n) ^ 2 ≤ q n := by
  filter_upwards [hp.eventually_gt_atTop 1, hr.eventually_ge_atTop 1] with n hpn hrn
  exact (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < p n))).mp hrn

lemma eventual_quadratic_lower_of_pos_limit {p q : ℕ → ℝ} {γ : ℝ}
    (hp : Tendsto p atTop atTop) (hγ : 0 < γ)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop (𝓝 γ)) :
    ∀ᶠ n in atTop, (γ / 2) * (p n) ^ 2 ≤ q n := by
  filter_upwards [hp.eventually_gt_atTop 1,
    hr.eventually (Ioi_mem_nhds (show γ / 2 < γ by linarith))] with n hpn hrn
  exact (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < p n))).mp hrn.le

/-- The superquadratic logarithmic rate is squeezed between actual PDE
bounds, using torsion for the lower estimate. -/
theorem endpoint_superquadratic_log_rate {D : Domain} (t : Torsion D)
    {p q : ℕ → ℝ} {K : ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hpq : ∀ n, p n ≤ q n)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop atTop)
    (hN : ∀ n, uniformNorm D (s n).v ≤ K) :
    Tendsto (fun n => p n * Real.log (uniformNorm D (s n).u)) atTop (𝓝 0) := by
  have hq : Tendsto q atTop atTop := tendsto_atTop_mono hpq hp
  have hRatio := superquadratic_ratio_atTop hp hr
  have hInv := inverse_ratio_tendsto_zero_of_ratio_atTop hRatio
  have htor := scaled_torsion_exponent_tendsto_zero hp hq hInv
  have hlower : Tendsto (fun n => -(p n * (p n + 1) / (p n * q n - 1)) *
      Real.log (uniformNorm D t.τ)) atTop (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using htor.neg.mul
      (tendsto_const_nhds (x := Real.log (uniformNorm D t.τ)))
  have hlog := weighted_log_tendsto_zero_of_quadratic_lower hp hq zero_lt_one
    (eventual_quadratic_lower_of_atTop hp hr)
  have hcoeff := scaled_peak_coefficient_tendsto_zero hp hq hr
  have hupper : Tendsto (fun n => (p n * (p n + 1) / (q n + 1)) * Real.log K +
      p n * Real.log (q n + 1) / (q n + 1)) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using
      (hcoeff.mul (tendsto_const_nhds (x := Real.log K))).add hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1] with n hpn hqn
    exact (s n).scaled_log_lower t hpn hqn
  · filter_upwards [hp.eventually_gt_atTop 1] with n hpn
    exact (s n).scaled_log_upper hpn (hpq n) (hN n)

/-- Corollary 5.4: q_n/p_n² → infinity forces p_n(M_n-1) → zero. -/
theorem endpoint_superquadratic_height_rate {D : Domain} (t : Torsion D)
    {p q : ℕ → ℝ} {K : ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hpq : ∀ n, p n ≤ q n)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop atTop)
    (hN : ∀ n, uniformNorm D (s n).v ≤ K) :
    Tendsto (fun n => p n * (uniformNorm D (s n).u - 1)) atTop (𝓝 0) := by
  have hscaled := endpoint_superquadratic_log_rate t s hp hpq hr hN
  apply scaled_height_tendsto_of_scaled_log ?_ (log_tendsto_zero_of_scaled_log hp hscaled) hscaled
  intro n
  rw [(s n).uniformNorm_u]
  exact peak_pos D (s n).continuous_u (s n).positive_u

/-- The error in the scaled logarithmic balance tends to zero whenever
q_n ≥ c p_n² eventually, for fixed c>0. -/
theorem endpoint_scaled_log_balance_error_tendsto_zero {D : Domain}
    {p q : ℕ → ℝ} {c : ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hpq : ∀ n, p n ≤ q n) (hc : 0 < c)
    (hquad : ∀ᶠ n in atTop, c * (p n) ^ 2 ≤ q n) :
    Tendsto (fun n => p n * Real.log (uniformNorm D (s n).u) -
      (p n * (p n + 1) / (q n + 1)) * Real.log (uniformNorm D (s n).v)) atTop (𝓝 0) := by
  have hq : Tendsto q atTop atTop := tendsto_atTop_mono hpq hp
  have hlim := weighted_log_tendsto_zero_of_quadratic_lower hp hq hc hquad
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hp.eventually_gt_atTop 1] with n hpn
    exact ((s n).scaled_log_balance_error_bound hpn (hpq n)).1
  · filter_upwards [hp.eventually_gt_atTop 1] with n hpn
    exact ((s n).scaled_log_balance_error_bound hpn (hpq n)).2

/-- The finite quadratic-scale logarithmic rate. Boundedness of the second
peak follows from its positive finite limit and is not needed separately. -/
theorem endpoint_quadratic_log_rate {D : Domain}
    {p q : ℕ → ℝ} {γ N : ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hpq : ∀ n, p n ≤ q n) (hγ : 0 < γ)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop (𝓝 γ))
    (hN : 1 < N) (hNlim : Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 N)) :
    Tendsto (fun n => p n * Real.log (uniformNorm D (s n).u)) atTop (𝓝 (Real.log N / γ)) := by
  have hq : Tendsto q atTop atTop := tendsto_atTop_mono hpq hp
  have herr := endpoint_scaled_log_balance_error_tendsto_zero s hp hpq (half_pos hγ)
    (eventual_quadratic_lower_of_pos_limit hp hγ hr)
  have hc := scaled_peak_coefficient_tendsto hp hq hγ hr
  have hlogN : Tendsto (fun n => Real.log (uniformNorm D (s n).v)) atTop (𝓝 (Real.log N)) :=
    (Real.continuousAt_log (by linarith : N ≠ 0)).tendsto.comp hNlim
  have h := herr.add (hc.mul hlogN)
  have hconst : 0 + (1 / γ) * Real.log N = Real.log N / γ := by ring
  rw [hconst] at h
  apply h.congr
  intro n
  ring

/-- Corollary 5.4: a positive finite quadratic exponent scale selects the
first peak's first-order height, with the exponential derivative proved above. -/
theorem endpoint_quadratic_height_rate {D : Domain}
    {p q : ℕ → ℝ} {γ N : ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hpq : ∀ n, p n ≤ q n) (hγ : 0 < γ)
    (hr : Tendsto (fun n => q n / (p n) ^ 2) atTop (𝓝 γ))
    (hN : 1 < N) (hNlim : Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 N)) :
    Tendsto (fun n => p n * (uniformNorm D (s n).u - 1)) atTop (𝓝 (Real.log N / γ)) := by
  have hscaled := endpoint_quadratic_log_rate s hp hpq hγ hr hN hNlim
  apply scaled_height_tendsto_of_scaled_log ?_ (log_tendsto_zero_of_scaled_log hp hscaled) hscaled
  intro n
  rw [(s n).uniformNorm_u]
  exact peak_pos D (s n).continuous_u (s n).positive_u

/-- All three assertions of Corollary 5.4 for actual positive classical
solutions. The proof uses no assumed height-rate or Taylor-limit conclusion. -/
theorem pde_endpoint_peak_rate {D : Domain} (t : Torsion D)
    {p q : ℕ → ℝ} {K : ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp1 : ∀ n, 1 < p n) (hp : Tendsto p atTop atTop)
    (hpq : ∀ n, p n ≤ q n) (hN : ∀ n, uniformNorm D (s n).v ≤ K) :
    (∀ n, (-(p n + 1) / (p n * q n - 1)) * Real.log (uniformNorm D t.τ) ≤
        Real.log (uniformNorm D (s n).u) ∧
      Real.log (uniformNorm D (s n).u) ≤
        ((p n + 1) * Real.log K + Real.log ((q n + 1) / (p n + 1))) / (q n + 1)) ∧
    (Tendsto (fun n => q n / (p n) ^ 2) atTop atTop →
      Tendsto (fun n => p n * (uniformNorm D (s n).u - 1)) atTop (𝓝 0)) ∧
    (∀ γ N : ℝ, 0 < γ → 1 < N →
      Tendsto (fun n => q n / (p n) ^ 2) atTop (𝓝 γ) →
      Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 N) →
      Tendsto (fun n => p n * (uniformNorm D (s n).u - 1)) atTop (𝓝 (Real.log N / γ))) := by
  refine ⟨fun n => (s n).endpoint_logheight_bounds t (hp1 n) (hpq n) (hN n),
    fun hr => endpoint_superquadratic_height_rate t s hp hpq hr hN, ?_⟩
  intro γ N hγ hNpos hr hNlim
  exact endpoint_quadratic_height_rate s hp hpq hγ hr hNpos hNlim

end PlanarPDE

#print axioms PlanarPDE.scaled_height_tendsto_of_scaled_log
#print axioms PlanarPDE.weighted_log_tendsto_zero_of_quadratic_lower


#print axioms PlanarPDE.Solution.endpoint_logheight_bounds
#print axioms PlanarPDE.endpoint_superquadratic_height_rate
#print axioms PlanarPDE.endpoint_quadratic_height_rate



#print axioms PlanarPDE.pde_endpoint_peak_rate

