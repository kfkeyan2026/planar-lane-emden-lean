
import LinearActualFirstMode
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set Filter MeasureTheory RadialShooting RadialPower.LinearInverse
open scoped Topology

noncomputable section

namespace PlanarArxiv.LogInverse

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem sublinear_C2_first_mode_classification {s : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {phi psi : ℝ → ℝ}
    (hphi : ContDiff ℝ 2 phi) (hpsi : ContDiff ℝ 2 psi)
    (hphi0 : phi 0 = 0) (hpsi0 : psi 0 = 0)
    (hmode : EntireAngularMode sol 1 phi psi)
    (hlim : Tendsto (fun r => phi r / r) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ r > 0, phi r = c * entireTranslationU sol r ∧
      psi r = c * entireTranslationV sol r := by
  obtain ⟨hF, hG⟩ := C2_first_mode_regular_reduction sol hphi hpsi hphi0 hpsi0 hmode
  have hlimF : Tendsto (modeQuotientExtension phi) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (modeQuotientExtension_eq_div hphi hphi0 hr.ne').symm
  obtain ⟨c, hc⟩ := regular_reduced_first_mode_classification sol hfin hF hG hlimF
  refine ⟨c, fun r hr => ?_⟩
  obtain ⟨hu, hv⟩ := hc r hr.le
  rw [modeQuotientExtension_eq_div hphi hphi0 hr.ne',
    (reduced_translation_values sol).2.2 r hr |>.1] at hu
  rw [modeQuotientExtension_eq_div hpsi hpsi0 hr.ne',
    (reduced_translation_values sol).2.2 r hr |>.2] at hv
  exact ⟨(div_left_inj' hr.ne').mp (by simpa only [mul_div_assoc] using hu),
    (div_left_inj' hr.ne').mp (by simpa only [mul_div_assoc] using hv)⟩

theorem actual_angular_profiles_circle_bound {f : ℂ → ℝ} (_hf : Continuous f)
    {M : ℝ} (k : ℤ) (r : ℝ) (hbound : ∀ z : ℂ, ‖z‖ = |r| → |f z| ≤ M) :
    |angularRealProfile f k r| ≤ M ∧ |angularImagProfile f k r| ≤ M := by
  have hcircle (a : AddCircle (1 : ℝ)) :
      ‖r • (fourier (T := 1) 1 a : ℂ)‖ = |r| := by
    rw [norm_smul, Real.norm_eq_abs, show ‖fourier (T := 1) 1 a‖ = 1 from Circle.norm_coe _, mul_one]
  have hweight (a : AddCircle (1 : ℝ)) :
      ‖fourier (T := 1) (-k) a‖ = 1 := Circle.norm_coe _
  have htest (w : AddCircle (1 : ℝ) → ℝ) (hw : ∀ a, |w a| ≤ 1) :
      |rayAngularAverage (AddCircle.haarAddCircle (T := 1)) f
        (fourier (T := 1) 1) w r| ≤ M := by
    have hprod (a : AddCircle (1 : ℝ)) :
        ‖w a * f (r • (fourier (T := 1) 1 a : ℂ))‖ ≤ M := by
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |w a| * |f (r • (fourier (T := 1) 1 a : ℂ))| ≤
            1 * |f (r • (fourier (T := 1) 1 a : ℂ))| :=
          mul_le_mul_of_nonneg_right (hw a) (abs_nonneg _)
        _ ≤ M := by simpa only [one_mul] using hbound _ (hcircle a)
    unfold rayAngularAverage
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ _a : AddCircle (1 : ℝ), M ∂AddCircle.haarAddCircle := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
          (integrable_const M) (Eventually.of_forall (fun a => ?_))
        first
        | exact hprod a
        | simpa only [mul_comm] using hprod a
      _ = M := by simp
  constructor
  · exact htest _ (fun a => (Complex.abs_re_le_norm _).trans_eq (hweight a))
  · exact htest _ (fun a => (Complex.abs_im_le_norm _).trans_eq (hweight a))

private theorem log_growth_div_tendsto_zero (M : ℝ) :
    Tendsto (fun r : ℝ => M * (1 + Real.log (1 + r)) / r) atTop (𝓝 0) := by
  have hshift : Tendsto (fun r : ℝ => 1 + r) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b - 1)] with r hr
    linarith
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hratio : Tendsto (fun r : ℝ => (1 + r) / r) atTop (𝓝 1) := by
    have ht := hinv.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [add_div, div_self hr.ne']
  have hlog' : Tendsto (fun r : ℝ => Real.log (1 + r) / r) atTop (𝓝 0) := by
    have ht := (hlog.comp hshift).mul hratio
    rw [zero_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hn : (1 : ℝ) + r ≠ 0 := by positivity
    change Real.log (1 + r) / (1 + r) * ((1 + r) / r) = Real.log (1 + r) / r
    field_simp [hn, hr.ne']
  simpa only [add_div, mul_div_assoc, add_zero, mul_zero] using
    (hinv.add hlog').const_mul M

private theorem profile_div_tendsto_zero_of_log_bound {p : ℝ → ℝ} {M : ℝ}
    (hp : ∀ r > 0, |p r| ≤ M * (1 + Real.log (1 + r))) :
    Tendsto (fun r => p r / r) atTop (𝓝 0) := by
  have ht := log_growth_div_tendsto_zero M
  have hlo : Tendsto (fun r : ℝ => -(M * (1 + Real.log (1 + r)) / r)) atTop (𝓝 0) := by
    simpa only [neg_zero] using ht.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp (hp r hr)).1 hr.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_le_div_of_nonneg_right (abs_le.mp (hp r hr)).2 hr.le

theorem log_first_angular_classification {s : ℝ} (sol : Solution s) (hfin : FiniteMass sol)
    {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp (sol.v ‖z‖) * g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp (sol.u ‖z‖) * f z)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, |f z| ≤ M * (1 + Real.log (1 + ‖z‖))) :
    ∃ c d : ℝ, ∀ r > 0,
      angularRealProfile f 1 r = c * entireTranslationU sol r ∧
      angularRealProfile g 1 r = c * entireTranslationV sol r ∧
      angularImagProfile f 1 r = d * entireTranslationU sol r ∧
      angularImagProfile g 1 r = d * entireTranslationV sol r := by
  obtain ⟨M, _, hM⟩ := hbound
  have hb (r : ℝ) (hr : 0 < r) :
      |angularRealProfile f 1 r| ≤ M * (1 + Real.log (1 + r)) ∧
      |angularImagProfile f 1 r| ≤ M * (1 + Real.log (1 + r)) := by
    apply actual_angular_profiles_circle_bound hf.continuous
    intro z hz
    simpa only [hz, abs_of_pos hr] using hM z
  have hf0 := actual_angular_profiles_zero (f := f) (by norm_num : (1 : ℤ) ≠ 0)
  have hg0 := actual_angular_profiles_zero (f := g) (by norm_num : (1 : ℤ) ≠ 0)
  have hmR : EntireAngularMode sol 1 (angularRealProfile f 1) (angularRealProfile g 1) := by
    simpa using entire_PDE_real_angular_mode sol hf hg hPDEf hPDEg 1
  have hmI : EntireAngularMode sol 1 (angularImagProfile f 1) (angularImagProfile g 1) := by
    simpa using entire_PDE_imag_angular_mode sol hf hg hPDEf hPDEg 1
  obtain ⟨c, hc⟩ := sublinear_C2_first_mode_classification sol hfin
    (actual_angular_profiles_C2 hf 1).1 (actual_angular_profiles_C2 hg 1).1
    hf0.1 hg0.1 hmR (profile_div_tendsto_zero_of_log_bound (fun r hr => (hb r hr).1))
  obtain ⟨d, hd⟩ := sublinear_C2_first_mode_classification sol hfin
    (actual_angular_profiles_C2 hf 1).2 (actual_angular_profiles_C2 hg 1).2
    hf0.2 hg0.2 hmI (profile_div_tendsto_zero_of_log_bound (fun r hr => (hb r hr).2))
  exact ⟨c, d, fun r hr => ⟨(hc r hr).1, (hc r hr).2, (hd r hr).1, (hd r hr).2⟩⟩

end PlanarArxiv.LogInverse
