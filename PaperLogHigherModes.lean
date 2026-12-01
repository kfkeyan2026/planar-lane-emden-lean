import LinearActualHigherModes
import PaperLogFirstModeClassification
import PaperSubpowerEulerDecay
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set Filter RadialShooting RadialPower.LinearInverse
open scoped Topology

noncomputable section

namespace PlanarArxiv.LogInverse

private theorem log_weight_subpower {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r →
      M * (1 + Real.log (1 + r)) ≤ ε * r ^ a := by
  have hlog : Tendsto (fun r : ℝ => Real.log r / r ^ a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hconst : Tendsto (fun r : ℝ => (1 + Real.log 2) / r ^ a) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop ha).const_mul (1 + Real.log 2)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.rpow_neg hr.le, div_eq_mul_inv]
  have ht : Tendsto
      (fun r : ℝ => M * ((1 + Real.log 2) / r ^ a + Real.log r / r ^ a))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hconst.add hlog).const_mul M
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually (Iio_mem_nhds hε))
  refine ⟨R, fun r hrR hr => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp : 0 < r ^ a := Real.rpow_pos_of_pos hr0 _
  have hlogle : Real.log (1 + r) ≤ Real.log 2 + Real.log r := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hratio : M * ((1 + Real.log 2) / r ^ a + Real.log r / r ^ a) < ε :=
    hR r hrR
  apply (div_le_iff₀ hp).mp
  calc
    M * (1 + Real.log (1 + r)) / r ^ a ≤
        M * (1 + Real.log 2 + Real.log r) / r ^ a :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hM) hp.le
    _ = M * ((1 + Real.log 2) / r ^ a + Real.log r / r ^ a) := by
      rw [mul_div_assoc, add_div]
    _ ≤ ε := hratio.le

private theorem log_weight_le_power {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 1 ≤ r →
      1 + Real.log (1 + r) ≤ D * r ^ a := by
  obtain ⟨R, hR⟩ := log_weight_subpower ha (zero_le_one : (0 : ℝ) ≤ 1)
    1 (zero_lt_one : (0 : ℝ) < 1)
  let T := max 1 R
  let D := 1 + Real.log (1 + T)
  have hT : 1 ≤ T := le_max_left _ _
  have hD : 1 ≤ D := by
    dsimp [D]
    linarith [Real.log_nonneg (show 1 ≤ 1 + T by linarith)]
  refine ⟨D, zero_lt_one.trans_le hD, fun r hr => ?_⟩
  by_cases ht : T ≤ r
  · have htail := hR r ((le_max_right 1 R).trans ht) hr
    simpa only [one_mul] using htail.trans
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg (zero_le_one.trans hr) a))
  · have hsmall : r ≤ T := le_of_lt (lt_of_not_ge ht)
    have hlog := Real.log_le_log (show 0 < 1 + r by linarith)
      (add_le_add le_rfl hsmall)
    have hp : 1 ≤ r ^ a := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_le hr ha.le)
    calc
      1 + Real.log (1 + r) ≤ D := add_le_add le_rfl hlog
      _ ≤ D * r ^ a := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hD))

theorem log_C2_higher_mode_vanishes {s lam : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {phi psi : ℝ → ℝ}
    (hphi : ContDiff ℝ 2 phi) (hpsi : ContDiff ℝ 2 psi)
    (hphi0 : phi 0 = 0) (hpsi0 : psi 0 = 0)
    (hm : EntireAngularMode sol lam phi psi) (hlam : 4 ≤ lam)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 1 ≤ r →
      |phi r| ≤ M * (1 + Real.log (1 + r)) ∧
      |psi r| ≤ M * (1 + Real.log (1 + r))) :
    ∀ r ≥ 0, phi r = 0 ∧ psi r = 0 := by
  obtain ⟨M, hM, hMb⟩ := hb
  obtain ⟨d, C, hd, hC, hsource⟩ := entire_source_superquadratic_decay sol hfin
  let beta := min (d / 2) (1 / 2)
  have hbeta : 0 < beta := lt_min (by linarith) (by norm_num)
  have hbetad : beta ≤ d / 2 := min_le_left _ _
  have hbetaup : beta ≤ 1 / 2 := min_le_right _ _
  have hbetal : beta ^ 2 < lam := by
    nlinarith [mul_nonneg hbeta.le (sub_nonneg.mpr hbetaup)]
  obtain ⟨D, hD, hDb⟩ := log_weight_le_power (show 0 < d - beta by linarith)
  have hforce (r a z : ℝ) (hr : 1 < r) (ha : 0 ≤ a)
      (has : a ≤ C * r ^ (-2 - d))
      (hz : |z| ≤ M * (1 + Real.log (1 + r))) :
      a * |z| ≤ (C * M * D) * r ^ (-beta - 2) := by
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hzb : |z| ≤ (M * D) * r ^ (d - beta) := by
      exact hz.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hDb r hr.le) hM)
    calc
      a * |z| ≤ (C * r ^ (-2 - d)) * ((M * D) * r ^ (d - beta)) :=
        mul_le_mul has hzb (abs_nonneg _)
          (mul_nonneg hC.le (Real.rpow_nonneg hr0.le _))
      _ = (C * M * D) * r ^ (-beta - 2) := by
        rw [show -beta - 2 = (-2 - d) + (d - beta) by ring, Real.rpow_add hr0]
        ring
  have hODEphi : ∀ r : ℝ, 1 < r →
      |deriv (deriv phi) r + deriv phi r / r - lam * phi r / r ^ 2| ≤
        (C * M * D) * r ^ (-beta - 2) := by
    intro r hr
    have he := hm.equation_phi r (zero_lt_one.trans hr)
    have hz : deriv (deriv phi) r + deriv phi r / r - lam * phi r / r ^ 2 =
        -(Real.exp (sol.v r) * psi r) := by linarith
    rw [hz, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact hforce r _ _ hr (Real.exp_pos _).le
      (by linarith [hsource r hr.le, Real.exp_pos (sol.u r)]) (hMb r hr.le).2
  have hODEpsi : ∀ r : ℝ, 1 < r →
      |deriv (deriv psi) r + deriv psi r / r - lam * psi r / r ^ 2| ≤
        (C * M * D) * r ^ (-beta - 2) := by
    intro r hr
    have he := hm.equation_psi r (zero_lt_one.trans hr)
    have hz : deriv (deriv psi) r + deriv psi r / r - lam * psi r / r ^ 2 =
        -(Real.exp (sol.u r) * phi r) := by linarith
    rw [hz, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact hforce r _ _ hr (Real.exp_pos _).le
      (by linarith [hsource r hr.le, Real.exp_pos (sol.v r)]) (hMb r hr.le).1
  have decay (p : ℝ → ℝ) (hp : ContDiff ℝ 2 p)
      (hpb : ∀ r : ℝ, 1 ≤ r → |p r| ≤ M * (1 + Real.log (1 + r)))
      (hODE : ∀ r : ℝ, 1 < r →
        |deriv (deriv p) r + deriv p r / r - lam * p r / r ^ 2| ≤
          (C * M * D) * r ^ (-beta - 2)) :
      ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r → |p r| ≤ A * r ^ (-beta) := by
    refine subpower_euler_power_decay hbeta hbetal
      (mul_nonneg (mul_nonneg hC.le hM) hD.le)
      (mul_nonneg hM (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + 1 by norm_num)]))
      (fun _ _ => hp.contDiffAt) (hpb 1 le_rfl) ?_ hODE
    intro ε hε
    obtain ⟨R, hR⟩ := log_weight_subpower hbeta hM ε hε
    exact ⟨R, fun r hrR hr => (hpb r hr).trans (hR r hrR hr)⟩
  obtain ⟨A, hA, hAb⟩ := decay phi hphi (fun r hr => (hMb r hr).1) hODEphi
  obtain ⟨B, hB, hBb⟩ := decay psi hpsi (fun r hr => (hMb r hr).2) hODEpsi
  refine bounded_C2_higher_mode_vanishes sol hfin hphi hpsi hphi0 hpsi0 hm hlam
    ⟨max A B, fun r hr => ?_⟩
  have hp : r ^ (-beta) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_le hr (neg_nonpos.mpr hbeta.le))
  exact ⟨(hAb r hr).trans ((mul_le_of_le_one_right hA.le hp).trans (le_max_left _ _)),
    (hBb r hr).trans ((mul_le_of_le_one_right hB.le hp).trans (le_max_right _ _))⟩

theorem actual_log_higher_angular_vanishes {s : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp (sol.v ‖z‖) * g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp (sol.u ‖z‖) * f z)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ,
      |f z| ≤ M * (1 + Real.log (1 + ‖z‖)) ∧
      |g z| ≤ M * (1 + Real.log (1 + ‖z‖)))
    (k : ℤ) (hk : 4 ≤ (k : ℝ) ^ 2) :
    ∀ r ≥ 0, angularRealProfile f k r = 0 ∧ angularRealProfile g k r = 0 ∧
      angularImagProfile f k r = 0 ∧ angularImagProfile g k r = 0 := by
  obtain ⟨M, hM, hMb⟩ := hbound
  have circle_bound (p : ℂ → ℝ) (hp : Continuous p)
      (hpb : ∀ z : ℂ, |p z| ≤ M * (1 + Real.log (1 + ‖z‖)))
      (r : ℝ) (hr : 1 ≤ r) :
      |angularRealProfile p k r| ≤ M * (1 + Real.log (1 + r)) ∧
      |angularImagProfile p k r| ≤ M * (1 + Real.log (1 + r)) := by
    apply actual_angular_profiles_circle_bound hp k r
    intro z hz
    simpa only [hz, abs_of_nonneg (zero_le_one.trans hr)] using hpb z
  have hfb := circle_bound f hf.continuous (fun z => (hMb z).1)
  have hgb := circle_bound g hg.continuous (fun z => (hMb z).2)
  have hk0 : k ≠ 0 := by
    intro he
    subst k
    norm_num at hk
  have hf0 := actual_angular_profiles_zero (f := f) hk0
  have hg0 := actual_angular_profiles_zero (f := g) hk0
  have hfc := actual_angular_profiles_C2 hf k
  have hgc := actual_angular_profiles_C2 hg k
  have hr := log_C2_higher_mode_vanishes sol hfin hfc.1 hgc.1 hf0.1 hg0.1
    (entire_PDE_real_angular_mode sol hf hg hPDEf hPDEg k) hk
    ⟨M, hM, fun r hrr => ⟨(hfb r hrr).1, (hgb r hrr).1⟩⟩
  have hi := log_C2_higher_mode_vanishes sol hfin hfc.2 hgc.2 hf0.2 hg0.2
    (entire_PDE_imag_angular_mode sol hf hg hPDEf hPDEg k) hk
    ⟨M, hM, fun r hrr => ⟨(hfb r hrr).2, (hgb r hrr).2⟩⟩
  exact fun r hrr => ⟨(hr r hrr).1, (hr r hrr).2, (hi r hrr).1, (hi r hrr).2⟩

end PlanarArxiv.LogInverse
