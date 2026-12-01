import PeakLemma
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace PlanarPDE

lemma log_ratio_le_log_sum {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    |Real.log ((q+1)/(p+1))| ≤ Real.log (p+q+2) := by
  have hp1 : 0 < p+1 := by linarith
  have hq1 : 0 < q+1 := by linarith
  rw [Real.log_div hq1.ne' hp1.ne']
  have hp0 : 0 ≤ Real.log (p+1) := Real.log_nonneg (by linarith)
  have hq0 : 0 ≤ Real.log (q+1) := Real.log_nonneg (by linarith)
  have hpb := Real.log_le_log hp1 (by linarith : p+1 ≤ p+q+2)
  have hqb := Real.log_le_log hq1 (by linarith : q+1 ≤ p+q+2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Solution.normalized_log_balance_bound {D : Domain} {p q : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hq : 1 < q) :
    |((q+1)/(p+q+2))*Real.log (uniformNorm D s.u)-
      (1-(q+1)/(p+q+2))*Real.log (uniformNorm D s.v)| ≤
      Real.log (p+q+2)/(p+q+2) := by
  have hsum : 0 < p+q+2 := by linarith
  have hid : ((q+1)/(p+q+2))*Real.log (uniformNorm D s.u)-
      (1-(q+1)/(p+q+2))*Real.log (uniformNorm D s.v) =
      ((q+1)*Real.log (uniformNorm D s.u)-(p+1)*Real.log (uniformNorm D s.v))/(p+q+2) := by
    field_simp
    ring
  rw [hid,abs_div,abs_of_pos hsum]
  apply div_le_div_of_nonneg_right _ hsum.le
  exact (s.pde_log_balance_general hp hq).1.trans (log_ratio_le_log_sum hp hq)

theorem normalized_log_balance_tendsto {D : Domain} {p q : ℕ → ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => ((q n+1)/(p n+q n+2))*Real.log (uniformNorm D (s n).u)-
      (1-(q n+1)/(p n+q n+2))*Real.log (uniformNorm D (s n).v)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => p n+q n+2) atTop atTop :=
    (hp.atTop_add_atTop hq).atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun n => Real.log (p n+q n+2)/(p n+q n+2)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hsum
    simpa [Function.comp_def] using h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ hlog
  filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
  exact (s n).normalized_log_balance_bound hpn hqn

lemma torsion_exponent_tendsto_zero {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => (p n+1)/(p n*q n-1)) atTop (𝓝 0) := by
  have hip : Tendsto (fun n => 1/p n) atTop (𝓝 0) := hp.const_div_atTop 1
  have hiq : Tendsto (fun n => 1/q n) atTop (𝓝 0) := hq.const_div_atTop 1
  have h := (hiq.add (hip.mul hiq)).div (tendsto_const_nhds.sub (hip.mul hiq)) (by norm_num : (1:ℝ)-0*0 ≠ 0)
  simp only [zero_mul,zero_add,sub_zero,zero_div] at h
  apply h.congr'
  filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
  have hp0 : p n ≠ 0 := by linarith
  have hq0 : q n ≠ 0 := by linarith
  have hd : p n*q n-1 ≠ 0 := by nlinarith
  have he : 1-1/p n*(1/q n) = (p n*q n-1)/(p n*q n) := by
    field_simp
  have hi : 1-1/p n*(1/q n) ≠ 0 := he ▸ div_ne_zero hd (mul_ne_zero hp0 hq0)
  change (1/q n+1/p n*(1/q n))/(1-1/p n*(1/q n)) = (p n+1)/(p n*q n-1)
  field_simp

theorem torsion_lower_bound_tendsto_one {D : Domain} (t : Torsion D) {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => (uniformNorm D t.τ)^(-(p n+1)/(p n*q n-1))) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds.rpow (torsion_exponent_tendsto_zero hp hq).neg
    (Or.inl t.uniformNorm_pos.ne'))
  simpa only [neg_div,neg_zero,Real.rpow_zero] using h

/-- The lower limit uses extended nonnegative reals, so divergent peaks are
included and no artificial boundedness assumption is introduced. -/
theorem solution_peaks_liminf_ge_one {D : Domain} (t : Torsion D) {p q : ℕ → ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    1 ≤ liminf (fun n => ENNReal.ofReal (uniformNorm D (s n).u)) atTop ∧
    1 ≤ liminf (fun n => ENNReal.ofReal (uniformNorm D (s n).v)) atTop := by
  have hu : Tendsto (fun n => ENNReal.ofReal ((uniformNorm D t.τ)^(-(p n+1)/(p n*q n-1)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (torsion_lower_bound_tendsto_one t hp hq)
  have hv : Tendsto (fun n => ENNReal.ofReal ((uniformNorm D t.τ)^(-(q n+1)/(q n*p n-1)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (torsion_lower_bound_tendsto_one t hq hp)
  have heu : ∀ᶠ n in atTop, ENNReal.ofReal ((uniformNorm D t.τ)^(-(p n+1)/(p n*q n-1))) ≤
      ENNReal.ofReal (uniformNorm D (s n).u) := by
    filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
    exact ENNReal.ofReal_le_ofReal ((s n).torsion_norm_lower_bounds t hpn hqn).1
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal ((uniformNorm D t.τ)^(-(q n+1)/(q n*p n-1))) ≤
      ENNReal.ofReal (uniformNorm D (s n).v) := by
    filter_upwards [hp.eventually_gt_atTop 1,hq.eventually_gt_atTop 1] with n hpn hqn
    exact ENNReal.ofReal_le_ofReal ((s n).exchange.torsion_norm_lower_bounds t hqn hpn).1
  constructor
  · have h := liminf_le_liminf heu
    rwa [hu.liminf_eq] at h
  · have h := liminf_le_liminf hev
    rwa [hv.liminf_eq] at h

end PlanarPDE

#print axioms PlanarPDE.normalized_log_balance_tendsto
#print axioms PlanarPDE.solution_peaks_liminf_ge_one
