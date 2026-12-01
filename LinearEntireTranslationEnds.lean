import LinearEntireTranslationMode
import RadialShootingPlanar
import ProjectionActualRadialRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.LinearInverse

theorem entire_profile_slope_contDiffOn {s : ℝ} (sol : Solution s) (n : ℕ) :
    ContDiffOn ℝ n sol.u (Ioi 0) ∧ ContDiffOn ℝ n sol.v (Ioi 0) ∧
    ContDiffOn ℝ n sol.du (Ioi 0) ∧ ContDiffOn ℝ n sol.dv (Ioi 0) := by
  induction n with
  | zero =>
    exact ⟨contDiffOn_zero.mpr (sol.equation_u.continuous.mono Ioi_subset_Ici_self),
      contDiffOn_zero.mpr (sol.equation_v.continuous.mono Ioi_subset_Ici_self),
      contDiffOn_zero.mpr (sol.equation_u.continuous_slope.mono Ioi_subset_Ici_self),
      contDiffOn_zero.mpr (sol.equation_v.continuous_slope.mono Ioi_subset_Ici_self)⟩
  | succ n ih =>
    exact ⟨ProjectionTail.regularEquation_profile_contDiffOn_succ sol.equation_u n ih.2.2.1,
      ProjectionTail.regularEquation_profile_contDiffOn_succ sol.equation_v n ih.2.2.2,
      ProjectionTail.regularEquation_slope_contDiffOn_succ sol.equation_u n
        ih.2.1.exp.neg ih.2.2.1,
      ProjectionTail.regularEquation_slope_contDiffOn_succ sol.equation_v n
        ih.1.exp.neg ih.2.2.2⟩

theorem entire_translation_contDiffAt {s r : ℝ} (sol : Solution s) (n : ℕ)
    (hr : 0 < r) :
    ContDiffAt ℝ n (entireTranslationU sol) r ∧
    ContDiffAt ℝ n (entireTranslationV sol) r :=
  ⟨((entire_profile_slope_contDiffOn sol n).2.2.1.neg).contDiffAt (Ioi_mem_nhds hr),
    ((entire_profile_slope_contDiffOn sol n).2.2.2.neg).contDiffAt (Ioi_mem_nhds hr)⟩

theorem entire_translation_center_limits {s : ℝ} (sol : Solution s) :
    Tendsto (fun r => entireTranslationU sol r / r) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) ∧
    Tendsto (fun r => entireTranslationV sol r / r) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp s / 2)) := by
  have hu := (massAverage_hasDerivAt_zero sol.equation_u.continuous_source
    sol.planar_source_remainders.1).continuousAt.neg
  have hv := (massAverage_hasDerivAt_zero sol.equation_v.continuous_source
    sol.planar_source_remainders.2).continuousAt.neg
  have heu {r : ℝ} (hr : 0 < r) :
      entireTranslationU sol r / r = -massAverage (fun t => -Real.exp (sol.v t)) r := by
    rw [massAverage_pos hr, ← sol.equation_u.flux hr.le]
    dsimp [entireTranslationU]
    field_simp
  have hev {r : ℝ} (hr : 0 < r) :
      entireTranslationV sol r / r = -massAverage (fun t => -Real.exp (sol.u t)) r := by
    rw [massAverage_pos hr, ← sol.equation_v.flux hr.le]
    dsimp [entireTranslationV]
    field_simp
  constructor
  · have ht := hu.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [Pi.neg_apply, massAverage_zero, sol.initial_v, Real.exp_zero, neg_div, neg_neg] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (heu hr).symm
  · have ht := hv.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [Pi.neg_apply, massAverage_zero, sol.initial_u, neg_div, neg_neg] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hev hr).symm

/-- The ratio comparison's endpoint data are reduced to genuine Fourier-mode
vanishing rates. This does not assert that arbitrary bounded modes have them. -/
theorem entire_translation_ratio_ends {s : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {phi psi : ℝ → ℝ}
    (hphi0 : Tendsto (fun r => phi r / r) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hpsi0 : Tendsto (fun r => psi r / r) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hphiInf : Tendsto (fun r => r * phi r) atTop (𝓝 0))
    (hpsiInf : Tendsto (fun r => r * psi r) atTop (𝓝 0)) :
    Tendsto (fun r => phi r / entireTranslationU sol r) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun r => psi r / entireTranslationV sol r) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun r => phi r / entireTranslationU sol r) atTop (𝓝 0) ∧
    Tendsto (fun r => psi r / entireTranslationV sol r) atTop (𝓝 0) := by
  have hc := entire_translation_center_limits sol
  have ht := entire_translation_mass_limits sol hfin
  have hcU := hphi0.div hc.1 (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hcV := hpsi0.div hc.2 (ne_of_gt (div_pos (Real.exp_pos s) (by norm_num)))
  have htU := hphiInf.div ht.1 (ne_of_gt (lt_trans (by norm_num) ht.2.2.1))
  have htV := hpsiInf.div ht.2.1 (ne_of_gt (lt_trans (by norm_num) ht.2.2.2))
  simp only [zero_div] at hcU hcV htU htV
  refine ⟨hcU.congr' ?_, hcV.congr' ?_, htU.congr' ?_, htV.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_div_div_cancel_right₀ (ne_of_gt (show 0 < r from hr)) _ _
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_div_div_cancel_right₀ (ne_of_gt (show 0 < r from hr)) _ _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_div_mul_left _ _ hr.ne'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_div_mul_left _ _ hr.ne'

end RadialPower.LinearInverse
