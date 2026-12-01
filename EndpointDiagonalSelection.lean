import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
noncomputable section
namespace EndpointExhaustion

/-- Exponents can be selected after arbitrary positive ratios and arbitrary
lower bounds, while remaining inside one actual expanding ratio window. -/
theorem prescribed_ratio_exponents (growth:ℝ→ℝ)
    (hg:Tendsto growth atTop atTop) (P:ℝ) (κ lowerP lowerQ:ℕ→ℝ)
    (hκ:∀n,0<κ n) :
    ∃p:ℕ→ℝ,
      (∀n,P≤p n ∧ 0<p n ∧ lowerP n≤p n ∧ lowerQ n≤κ n*p n ∧
        (n:ℝ)+1≤p n ∧ (n:ℝ)+1≤κ n*p n ∧
        1≤growth (p n) ∧ 1/growth (p n)≤κ n ∧ κ n≤growth (p n)) ∧
      Tendsto p atTop atTop ∧ Tendsto (fun n=>κ n*p n) atTop atTop := by
  classical
  have hthreshold (n:ℕ) : ∃Q:ℝ,∀p:ℝ,Q≤p→
      max 1 (max (κ n) (1/κ n))≤growth p := by
    exact eventually_atTop.mp (hg.eventually
      (eventually_ge_atTop (max 1 (max (κ n) (1/κ n)))))
  choose Q hQ using hthreshold
  let p:=fun n:ℕ=>max (Q n) (max P (max (lowerP n)
    (max ((n:ℝ)+1) (max (lowerQ n/κ n) (((n:ℝ)+1)/κ n)))))
  have hP (n:ℕ):P≤p n:=(le_max_left _ _).trans (le_max_right _ _)
  have hLP (n:ℕ):lowerP n≤p n:=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hn (n:ℕ):(n:ℝ)+1≤p n:=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hLQ (n:ℕ):lowerQ n/κ n≤p n:=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hnQ (n:ℕ):((n:ℝ)+1)/κ n≤p n:=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hnq (n:ℕ):(n:ℝ)+1≤κ n*p n:=by
    simpa only [mul_comm (p n) (κ n)] using (div_le_iff₀ (hκ n)).mp (hnQ n)
  refine ⟨p,?_,?_,?_⟩
  · intro n
    have hwindow:=hQ n (p n) (le_max_left _ _)
    have hG:1≤growth (p n):=(le_max_left _ _).trans hwindow
    have hkG:κ n≤growth (p n):=(le_max_left _ _).trans ((le_max_right _ _).trans hwindow)
    have hinvG:1/κ n≤growth (p n):=(le_max_right _ _).trans ((le_max_right _ _).trans hwindow)
    have hGP:0<growth (p n):=lt_of_lt_of_le zero_lt_one hG
    have hleft:1/growth (p n)≤κ n:=by
      apply (div_le_iff₀ hGP).mpr
      have hmul:1≤growth (p n)*κ n:=(div_le_iff₀ (hκ n)).mp hinvG
      simpa only [mul_comm] using hmul
    refine ⟨hP n,by positivity, hLP n,?_,hn n,hnq n,hG,hleft,hkG⟩
    simpa only [mul_comm (p n) (κ n)] using (div_le_iff₀ (hκ n)).mp (hLQ n)
  · exact tendsto_atTop_mono (fun n=>by linarith [hn n]) tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono (fun n=>by linarith [hnq n]) tendsto_natCast_atTop_atTop

theorem harmonic_exponent_lower_bound {p q L:ℝ}
    (hp:0<p) (hq:0<q) (hLp:L≤p) (hLq:L≤q) :
    L≤2*p*q/(p+q) := by
  apply (le_div_iff₀ (by positivity : 0<p+q)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hLp hq.le,
    mul_le_mul_of_nonneg_right hLq hp.le]

theorem reference_amplitudes_ratio_atTop {κ:ℕ→ℝ}
    (hk:Tendsto κ atTop atTop) :
    Tendsto (fun n=>Real.exp (1/(1+κ n))) atTop (𝓝 1) ∧
      Tendsto (fun n=>Real.exp (κ n/(1+κ n))) atTop (𝓝 (Real.exp 1)) := by
  have hd:Tendsto (fun n=>1+κ n) atTop atTop:=tendsto_atTop_add_const_left _ _ hk
  have hU:Tendsto (fun n=>1/(1+κ n)) atTop (𝓝 (0:ℝ)):=tendsto_const_nhds.div_atTop hd
  have hV:Tendsto (fun n=>κ n/(1+κ n)) atTop (𝓝 (1:ℝ)):=by
    have hh:Tendsto (fun n=>1-1/(1+κ n)) atTop (𝓝 (1:ℝ)):=by
      simpa using tendsto_const_nhds.sub hU
    apply hh.congr'
    filter_upwards [hk.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    have hd0:1+κ n≠0:=by positivity
    field_simp
    ring
  exact ⟨by simpa only [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hU,
    Real.continuous_exp.continuousAt.tendsto.comp hV⟩

theorem reference_amplitudes_ratio_zero {κ:ℕ→ℝ}
    (hk:Tendsto κ atTop (𝓝 0)) :
    Tendsto (fun n=>Real.exp (1/(1+κ n))) atTop (𝓝 (Real.exp 1)) ∧
      Tendsto (fun n=>Real.exp (κ n/(1+κ n))) atTop (𝓝 1) := by
  have hd:Tendsto (fun n=>1+κ n) atTop (𝓝 (1:ℝ)):=by simpa using hk.const_add 1
  have hU:Tendsto (fun n=>1/(1+κ n)) atTop (𝓝 (1:ℝ)):=by
    have hh := (tendsto_const_nhds : Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1)).div hd one_ne_zero
    change Tendsto (fun n => 1/(1+κ n)) atTop (𝓝 (1/1)) at hh
    simpa only [div_one] using hh
  have hV:Tendsto (fun n=>κ n/(1+κ n)) atTop (𝓝 (0:ℝ)):=by
    have hh := hk.div hd one_ne_zero
    change Tendsto (fun n => κ n/(1+κ n)) atTop (𝓝 (0/1)) at hh
    simpa only [zero_div] using hh
  exact ⟨Real.continuous_exp.continuousAt.tendsto.comp hU,
    by simpa only [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hV⟩

end EndpointExhaustion
