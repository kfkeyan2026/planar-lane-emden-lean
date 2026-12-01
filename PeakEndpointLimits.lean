import PeakLimitSelection
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter
open scoped Topology

namespace PlanarPDE

/-- The sharp upper logarithmic bound in the manuscript, obtained from
the actual ordered PDE comparison and a bound on the second peak. -/
theorem Solution.endpoint_log_upper {D : Domain} {p q K : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hpq : p ≤ q)
    (hN : uniformNorm D s.v ≤ K) :
    Real.log (uniformNorm D s.u) ≤
      ((p + 1) * Real.log K + Real.log ((q + 1) / (p + 1))) / (q + 1) := by
  have hNpos : 0 < uniformNorm D s.v := by
    rw [s.uniformNorm_v]
    exact peak_pos D s.continuous_v s.positive_v
  have hlogN := Real.log_le_log hNpos hN
  have hbal := (s.pde_log_balance_ordered hp hpq).2
  rw [← s.uniformNorm_u, ← s.uniformNorm_v] at hbal
  have hmul := mul_le_mul_of_nonneg_left hlogN (by linarith : 0 ≤ p + 1)
  apply (le_div_iff₀ (by linarith : 0 < q + 1)).mpr
  nlinarith

/-- The logarithmic lower bound is a consequence of the genuine torsion
comparison and strict positivity of its infinity norm. -/
theorem Solution.endpoint_log_lower {D : Domain} {p q : ℝ}
    (s : Solution D p q) (t : Torsion D) (hp : 1 < p) (hq : 1 < q) :
    (-(p + 1) / (p * q - 1)) * Real.log (uniformNorm D t.τ) ≤
      Real.log (uniformNorm D s.u) := by
  have h := Real.log_le_log
    (Real.rpow_pos_of_pos t.uniformNorm_pos (-(p + 1) / (p * q - 1)))
    (s.torsion_norm_lower_bounds t hp hq).1
  rwa [Real.log_rpow t.uniformNorm_pos] at h

lemma inverse_ratio_tendsto_zero_of_ratio_atTop {p q : ℕ → ℝ}
    (hr : Tendsto (fun n => q n / p n) atTop atTop) :
    Tendsto (fun n => p n / q n) atTop (𝓝 0) := by
  simpa only [one_div_div] using hr.const_div_atTop 1

lemma shifted_inverse_ratio_tendsto_zero {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n / p n) atTop atTop) :
    Tendsto (fun n => (p n + 1) / (q n + 1)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => p n / q n + 1 / q n) atTop (𝓝 0) := by
    simpa only [zero_add] using
      (inverse_ratio_tendsto_zero_of_ratio_atTop hr).add (hq.const_div_atTop 1)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1] with n hpn hqn
    exact div_nonneg (by linarith) (by linarith)
  · filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1] with n hpn hqn
    calc
      (p n + 1) / (q n + 1) ≤ (p n + 1) / q n :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      _ = p n / q n + 1 / q n := add_div _ _ _

/-- If q_n/p_n tends to infinity and the second peak is uniformly bounded,
then the logarithm of the first peak tends to zero. No peak limit is assumed. -/
theorem endpoint_log_peak_tendsto_zero {D : Domain} (t : Torsion D)
    {p q : ℕ → ℝ} {K : ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n / p n) atTop atTop)
    (hN : ∀ n, uniformNorm D (s n).v ≤ K) :
    Tendsto (fun n => Real.log (uniformNorm D (s n).u)) atTop (𝓝 0) := by
  have hlower : Tendsto (fun n => (-(p n + 1) / (p n * q n - 1)) *
      Real.log (uniformNorm D t.τ)) atTop (𝓝 0) := by
    simpa only [neg_div, neg_zero, zero_mul] using
      (torsion_exponent_tendsto_zero hp hq).neg.mul
        (tendsto_const_nhds (x := Real.log (uniformNorm D t.τ)))
  have hshift := shifted_inverse_ratio_tendsto_zero hp hq hr
  have hqshift : Tendsto (fun n => q n + 1) atTop atTop :=
    hq.atTop_add tendsto_const_nhds
  have hlogq : Tendsto (fun n => Real.log (q n + 1) / (q n + 1)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hqshift
    simpa [Function.comp_def] using h
  have hupper : Tendsto (fun n => (p n + 1) / (q n + 1) * Real.log K +
      Real.log (q n + 1) / (q n + 1)) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using
      (hshift.mul (tendsto_const_nhds (x := Real.log K))).add hlogq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1] with n hpn hqn
    exact (s n).endpoint_log_lower t hpn hqn
  · filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1,
      hr.eventually_ge_atTop 1] with n hpn hqn hrn
    have hpn0 : 0 < p n := by linarith
    have hpq : p n ≤ q n := (one_le_div hpn0).mp hrn
    have hsharp := (s n).endpoint_log_upper hpn hpq (hN n)
    have hlogp : 0 ≤ Real.log (p n + 1) := Real.log_nonneg (by linarith)
    have hlogratio : Real.log ((q n + 1) / (p n + 1)) ≤ Real.log (q n + 1) := by
      rw [Real.log_div (by linarith : q n + 1 ≠ 0) (by linarith : p n + 1 ≠ 0)]
      linarith
    calc
      Real.log (uniformNorm D (s n).u) ≤
        ((p n + 1) * Real.log K + Real.log ((q n + 1) / (p n + 1))) / (q n + 1) := hsharp
      _ ≤ ((p n + 1) * Real.log K + Real.log (q n + 1)) / (q n + 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = (p n + 1) / (q n + 1) * Real.log K + Real.log (q n + 1) / (q n + 1) := by ring

/-- The endpoint assertion of Theorem 5.3: the first peak tends to one
when q_n/p_n tends to infinity and the second peak is uniformly bounded. -/
theorem endpoint_peak_tendsto_one_of_ratio_atTop {D : Domain} (t : Torsion D)
    {p q : ℕ → ℝ} {K : ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n / p n) atTop atTop)
    (hN : ∀ n, uniformNorm D (s n).v ≤ K) :
    Tendsto (fun n => uniformNorm D (s n).u) atTop (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (endpoint_log_peak_tendsto_zero t s hp hq hr hN)
  simp only [Real.exp_zero] at h
  apply h.congr
  intro n
  have hMpos : 0 < uniformNorm D (s n).u := by
    rw [(s n).uniformNorm_u]
    exact peak_pos D (s n).continuous_u (s n).positive_u
  exact Real.exp_log hMpos

/-- Positivity of the exponents converts a zero ratio limit into an
infinite reciprocal-ratio limit. -/
lemma inverse_ratio_tendsto_atTop_of_ratio_zero {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n / p n) atTop (𝓝 0)) :
    Tendsto (fun n => p n / q n) atTop atTop := by
  have hright : Tendsto (fun n => q n / p n) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hr, ?_⟩
    filter_upwards [hp.eventually_gt_atTop 0, hq.eventually_gt_atTop 0] with n hpn hqn
    exact div_pos hqn hpn
  have hi := hright.inv_tendsto_nhdsGT_zero
  apply hi.congr
  intro n
  change (q n / p n)⁻¹ = p n / q n
  exact inv_div _ _

/-- The exchanged endpoint assertion: if q_n/p_n tends to zero and the
first peak is bounded, the second peak tends to one. -/
theorem endpoint_peak_tendsto_one_of_ratio_zero {D : Domain} (t : Torsion D)
    {p q : ℕ → ℝ} {K : ℝ} (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n / p n) atTop (𝓝 0))
    (hM : ∀ n, uniformNorm D (s n).u ≤ K) :
    Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 1) := by
  exact endpoint_peak_tendsto_one_of_ratio_atTop t (fun n => (s n).exchange) hq hp
    (inverse_ratio_tendsto_atTop_of_ratio_zero hp hq hr) hM

end PlanarPDE

#print axioms PlanarPDE.Solution.endpoint_log_upper
#print axioms PlanarPDE.Solution.endpoint_log_lower
#print axioms PlanarPDE.endpoint_log_peak_tendsto_zero
#print axioms PlanarPDE.endpoint_peak_tendsto_one_of_ratio_atTop
#print axioms PlanarPDE.endpoint_peak_tendsto_one_of_ratio_zero

