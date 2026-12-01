import ReducedScalarCircleEnergy
import NonlinearPhysicalSecondDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.ReducedEquations

/-- The exact parameter derivative of the original positive-part energy,
including at zeros of either field. The exponents are fixed parameters. -/
theorem scalar_circle_energy_hasDerivAt {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : ℝ → ℝ} {du dv t : ℝ} (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => (max (u s) 0)^(q+1)/(q+1)+(max (v s) 0)^(p+1)/(p+1))
      ((max (u t) 0)^q*du+(max (v t) 0)^p*dv) t := by
  have hq1 : q+1 ≠ 0 := ne_of_gt (by linarith)
  have hp1 : p+1 ≠ 0 := ne_of_gt (by linarith)
  have hdu := ((Residual.positive_part_power_hasDerivAt (show 1 < q+1 by linarith) (u t)).comp t hu).div_const (q+1)
  have hdv := ((Residual.positive_part_power_hasDerivAt (show 1 < p+1 by linarith) (v t)).comp t hv).div_const (p+1)
  have heq : (q+1)*(max (u t) 0)^(q+1-1)*du/(q+1)=(max (u t) 0)^q*du := by
    rw [add_sub_cancel_right]
    field_simp [hq1]
  have hep : (p+1)*(max (v t) 0)^(p+1-1)*dv/(p+1)=(max (v t) 0)^p*dv := by
    rw [add_sub_cancel_right]
    field_simp [hp1]
  have hs := hdu.add hdv
  rw [heq,hep] at hs
  exact hs

/-- Uniform decay of the parameter derivative of the boundary energy.
The inputs concern only the actual field and velocity values; the
derivative estimate is obtained from their positive powers. -/
theorem scalar_circle_energy_derivative_uniform_decay {k₀ D : ℝ} (hk : 0 < k₀) (hD : 0 < D) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ u v du dv : ℝ, P ≤ p → k₀ ≤ κ →
      |u| ≤ D/p → |v| ≤ D/p → |du| ≤ D/p → |dv| ≤ D/p →
      p^2*|(max u 0)^(κ*p)*du+(max v 0)^p*dv| ≤ 1/p := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he (x : ℝ) : x^(2:ℝ)=x^(2:ℕ) := by norm_cast
  have hlim₁ : Tendsto (fun p : ℝ => p^2*Real.exp (-Real.log 2*p)) atTop (𝓝 0) := by
    have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (Real.log 2) hlog
    simp_rw [he] at hh
    exact hh
  have hlim₂ : Tendsto (fun p : ℝ => p^2*Real.exp (-(Real.log 2*k₀)*p)) atTop (𝓝 0) := by
    have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (Real.log 2*k₀) (mul_pos hlog hk)
    simp_rw [he] at hh
    exact hh
  have hlim : Tendsto (fun p : ℝ => D*p^2*(Real.exp (-(Real.log 2*k₀)*p)+
      Real.exp (-Real.log 2*p))) atTop (𝓝 0) := by
    simpa only [← mul_add,add_zero,mul_zero,mul_assoc] using (hlim₂.add hlim₁).const_mul D
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine ⟨max 1 (max (2*D) T),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro p κ u v du dv hP hκ hu hv hdu hdv
  have hp1 : 1 ≤ p := (le_max_left _ _).trans hP
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hκp : 0 ≤ κ*p := mul_nonneg (hk.le.trans hκ) hp.le
  have hpD : 2*D ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hP)
  have hpT : T ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hP)
  have hDp : D/p ≤ (1:ℝ)/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hhalf (x : ℝ) (hx : |x| ≤ D/p) : max x 0 ≤ (1:ℝ)/2 :=
    max_le ((le_abs_self x).trans (hx.trans hDp)) (by norm_num)
  have hpow (x t a : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ (1:ℝ)/2) (ht : 0 ≤ t) (hat : a ≤ t) :
      x^t ≤ Real.exp (-Real.log 2*a) := by
    have hhalfLog : Real.log ((1:ℝ)/2) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]
      ring
    calc
      _ ≤ ((1:ℝ)/2)^t := Real.rpow_le_rpow hx hx2 ht
      _ = Real.exp (-Real.log 2*t) := by rw [Real.rpow_def_of_pos (by norm_num),hhalfLog]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hat (neg_nonpos.mpr hlog.le))
  have huPow : (max u 0)^(κ*p) ≤ Real.exp (-(Real.log 2*k₀)*p) := by
    have hh := hpow (max u 0) (κ*p) (k₀*p) (le_max_right _ _) (hhalf u hu) hκp
      (mul_le_mul_of_nonneg_right hκ hp.le)
    simpa only [neg_mul,mul_assoc] using hh
  have hvPow : (max v 0)^p ≤ Real.exp (-Real.log 2*p) :=
    hpow (max v 0) p p (le_max_right _ _) (hhalf v hv) hp.le le_rfl
  have huTerm : |(max u 0)^(κ*p)*du| ≤ Real.exp (-(Real.log 2*k₀)*p)*(D/p) := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact mul_le_mul huPow hdu (abs_nonneg _) (Real.exp_pos _).le
  have hvTerm : |(max v 0)^p*dv| ≤ Real.exp (-Real.log 2*p)*(D/p) := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact mul_le_mul hvPow hdv (abs_nonneg _) (Real.exp_pos _).le
  have hsum := (abs_add_le ((max u 0)^(κ*p)*du) ((max v 0)^p*dv)).trans
    (add_le_add huTerm hvTerm)
  have hdecay : D*p^2*(Real.exp (-(Real.log 2*k₀)*p)+Real.exp (-Real.log 2*p)) ≤ 1 :=
    (hT p hpT).le
  apply (le_div_iff₀ hp).mpr
  calc
    p^2*|(max u 0)^(κ*p)*du+(max v 0)^p*dv| *p ≤
        p^2*(Real.exp (-(Real.log 2*k₀)*p)*(D/p)+Real.exp (-Real.log 2*p)*(D/p))*p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg p)) hp.le
    _ = D*p^2*(Real.exp (-(Real.log 2*k₀)*p)+Real.exp (-Real.log 2*p)) := by
      field_simp
    _ ≤ 1 := hdecay

end RadialPower.ReducedEquations
