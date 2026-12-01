import PeakLimitSelection

set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace PlanarPDE

theorem peak_limits_ge_one {D : Domain} (t : Torsion D) {p q : ℕ → ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) {M N : ℝ}
    (hM : Tendsto (fun n => uniformNorm D (s n).u) atTop (𝓝 M))
    (hN : Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 N)) :
    1 ≤ M ∧ 1 ≤ N := by
  constructor
  · apply le_of_tendsto_of_tendsto (torsion_lower_bound_tendsto_one t hp hq) hM
    filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
    exact ((s n).torsion_norm_lower_bounds t hpn hqn).1
  · apply le_of_tendsto_of_tendsto (torsion_lower_bound_tendsto_one t hq hp) hN
    filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
    exact ((s n).exchange.torsion_norm_lower_bounds t hqn hpn).1

theorem peak_normalized_parameter_limit {D : Domain} (t : Torsion D) {p q : ℕ → ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) {M N : ℝ}
    (hM : Tendsto (fun n => uniformNorm D (s n).u) atTop (𝓝 M))
    (hN : Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 N)) (hprod : 1 < M*N) :
    Tendsto (fun n => (q n+1)/(p n+q n+2)) atTop
      (𝓝 (Real.log N/(Real.log M+Real.log N))) := by
  have hge := peak_limits_ge_one t s hp hq hM hN
  have hMp : 0 < M := by linarith [hge.1]
  have hNp : 0 < N := by linarith [hge.2]
  have hx := (Real.continuousAt_log hMp.ne').tendsto.comp hM
  have hy := (Real.continuousAt_log hNp.ne').tendsto.comp hN
  have hsumpos : 0 < Real.log M+Real.log N := by
    rw [← Real.log_mul hMp.ne' hNp.ne']
    exact Real.log_pos hprod
  have hsum := hx.add hy
  have hnz := hsum.eventually (eventually_ne_nhds hsumpos.ne')
  have hquot := ((normalized_log_balance_tendsto s hp hq).add hy).div hsum hsumpos.ne'
  simp only [zero_add] at hquot
  apply hquot.congr'
  filter_upwards [hnz] with n hn
  change _ / (Real.log (uniformNorm D (s n).u)+Real.log (uniformNorm D (s n).v)) = _
  apply (div_eq_iff hn).2
  simp only [Function.comp_apply]
  ring

lemma shifted_ratio_of_normalized_parameter {p q : ℕ → ℝ} {θ : ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hθ : Tendsto (fun n => (q n+1)/(p n+q n+2)) atTop (𝓝 θ)) (hθ1 : θ ≠ 1) :
    Tendsto (fun n => q n/p n) atTop (𝓝 (θ/(1-θ))) := by
  have hdiv := hθ.div (tendsto_const_nhds.sub hθ) (by simpa using sub_ne_zero.mpr (Ne.symm hθ1))
  have hip := hp.const_div_atTop 1
  have h := (hdiv.mul ((tendsto_const_nhds (x := (1:ℝ))).add hip)).sub hip
  simp only [add_zero,mul_one,sub_zero] at h
  apply h.congr'
  filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
  have hp0 : p n ≠ 0 := by linarith
  have hpp : p n+1 ≠ 0 := by linarith
  have hs : p n+q n+2 ≠ 0 := by linarith
  have hid : 1-(q n+1)/(p n+q n+2) = (p n+1)/(p n+q n+2) := by
    field_simp
    ring
  change ((q n+1)/(p n+q n+2)/(1-(q n+1)/(p n+q n+2)))*(1+1/p n)-1/p n = q n/p n
  rw [hid]
  field_simp
  ring

theorem exponent_ratio_limit_of_left_peak_gt_one {D : Domain} (t : Torsion D) {p q : ℕ → ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) {M N : ℝ}
    (hM : Tendsto (fun n => uniformNorm D (s n).u) atTop (𝓝 M))
    (hN : Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 N)) (hM1 : 1 < M) :
    Tendsto (fun n => q n/p n) atTop (𝓝 (Real.log N/Real.log M)) := by
  have hge := peak_limits_ge_one t s hp hq hM hN
  have hMp : 0 < M := by linarith
  have hNp : 0 < N := by linarith [hge.2]
  have hprod : 1 < M*N := by nlinarith [hge.2]
  have hA : 0 < Real.log M := Real.log_pos hM1
  have hB : 0 ≤ Real.log N := Real.log_nonneg hge.2
  have hS : Real.log M+Real.log N ≠ 0 := by linarith
  have hθ1 : Real.log N/(Real.log M+Real.log N) ≠ 1 := by
    intro he
    have he' := (div_eq_iff hS).1 he
    linarith
  have h := shifted_ratio_of_normalized_parameter hp hq
    (peak_normalized_parameter_limit t s hp hq hM hN hprod) hθ1
  have hid : (Real.log N/(Real.log M+Real.log N))/(1-Real.log N/(Real.log M+Real.log N)) =
      Real.log N/Real.log M := by
    field_simp
    simp [hA.ne']
  rwa [hid] at h

theorem exponent_ratio_limit_infinity_of_unit_left_peak {D : Domain} (t : Torsion D) {p q : ℕ → ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) {N : ℝ}
    (hM : Tendsto (fun n => uniformNorm D (s n).u) atTop (𝓝 1))
    (hN : Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 N)) (hN1 : 1 < N) :
    Tendsto (fun n => q n/p n) atTop atTop := by
  have hzero : Tendsto (fun n => p n/q n) atTop (𝓝 0) := by
    simpa only [Solution.exchange,Real.log_one,zero_div] using
      exponent_ratio_limit_of_left_peak_gt_one t (fun n => (s n).exchange) hq hp hN hM hN1
  have hpos : ∀ᶠ n in atTop, p n/q n ∈ Ioi (0:ℝ) := by
    filter_upwards [hp.eventually_gt_atTop 0,hq.eventually_gt_atTop 0] with n hpn hqn
    exact div_pos hpn hqn
  have hwithin : Tendsto (fun n => p n/q n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero,hpos⟩
  simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp hwithin

/-- All three alternatives of Theorem 5.3 for finite maximum-value limits.
The product condition and the proved lower bounds make these exhaustive. -/
theorem maximum_limits_select_exponent_ratio {D : Domain} (t : Torsion D) {p q : ℕ → ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) {M N : ℝ}
    (hM : Tendsto (fun n => uniformNorm D (s n).u) atTop (𝓝 M))
    (hN : Tendsto (fun n => uniformNorm D (s n).v) atTop (𝓝 N)) (hprod : 1 < M*N) :
    (1 ≤ M ∧ 1 ≤ N) ∧
    (1 < M → 1 < N → Tendsto (fun n => q n/p n) atTop (𝓝 (Real.log N/Real.log M))) ∧
    (M = 1 → 1 < N → Tendsto (fun n => q n/p n) atTop atTop) ∧
    (1 < M → N = 1 → Tendsto (fun n => q n/p n) atTop (𝓝 0)) ∧
    (1 < M ∧ 1 < N ∨ M = 1 ∧ 1 < N ∨ 1 < M ∧ N = 1) := by
  have hge := peak_limits_ge_one t s hp hq hM hN
  refine ⟨hge,fun hm _ => exponent_ratio_limit_of_left_peak_gt_one t s hp hq hM hN hm,?_,?_,?_⟩
  · intro hm hn
    subst M
    exact exponent_ratio_limit_infinity_of_unit_left_peak t s hp hq hM hN hn
  · intro hm hn
    subst N
    simpa only [Real.log_one,zero_div] using
      exponent_ratio_limit_of_left_peak_gt_one t s hp hq hM hN hm
  · rcases lt_or_eq_of_le hge.1 with hm | hm
    · rcases lt_or_eq_of_le hge.2 with hn | hn
      · exact Or.inl ⟨hm,hn⟩
      · exact Or.inr (Or.inr ⟨hm,hn.symm⟩)
    · right; left
      refine ⟨hm.symm,?_⟩
      rw [← hm,one_mul] at hprod
      exact hprod

end PlanarPDE

#print axioms PlanarPDE.peak_normalized_parameter_limit
#print axioms PlanarPDE.exponent_ratio_limit_of_left_peak_gt_one
#print axioms PlanarPDE.maximum_limits_select_exponent_ratio
