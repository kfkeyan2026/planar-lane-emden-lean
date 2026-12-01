import LinearEntireReducedGroundState
import LinearEntireFourUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

private theorem four_competitive_initial_zero {D E dD dE a b : ℝ → ℝ}
    (hD : FourRadialEquation D dD (fun r => -a r * E r))
    (hE : FourRadialEquation E dE (fun r => -b r * D r))
    (ha : ∀ r > 0, 0 < a r) (hb : ∀ r > 0, 0 < b r)
    (hE0 : E 0 = 0) (hlim : Tendsto D atTop (𝓝 0)) : D 0 = 0 := by
  have hexclude {F G dF dG A B : ℝ → ℝ}
      (hF : FourRadialEquation F dF (fun r => -A r * G r))
      (hG : FourRadialEquation G dG (fun r => -B r * F r))
      (hA : ∀ r > 0, 0 < A r) (hB : ∀ r > 0, 0 < B r)
      (hG0 : G 0 = 0) (hFlim : Tendsto F atTop (𝓝 0)) : ¬ 0 < F 0 := by
    intro hF0
    have hs := four_cooperative_strict hF hG.neg hF0 (by simpa using hG0)
      (fun r hr he => by
        have hneg : G r < 0 := by simpa only [Pi.neg_apply, neg_pos] using he
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hA r hr)) hneg)
      (fun r hr hd => by
        change 0 < -(-B r * F r)
        nlinarith [mul_pos (hB r hr) hd])
    have hev := hFlim.eventually (eventually_lt_nhds hF0)
    obtain ⟨r,hr,hlt⟩ := ((eventually_gt_atTop (0:ℝ)).and hev).exists
    exact (hs.2.2 r hr).1.not_gt hlt
  have hle : D 0 ≤ 0 := le_of_not_gt (hexclude hD hE ha hb hE0 hlim)
  have hDn : FourRadialEquation (-D) (-dD) (fun r => -a r * (-E) r) := by
    convert! hD.neg using 1
    ext r
    simp only [Pi.neg_apply]
    ring
  have hEn : FourRadialEquation (-E) (-dE) (fun r => -b r * (-D) r) := by
    convert! hE.neg using 1
    ext r
    simp only [Pi.neg_apply]
    ring
  have hge := hexclude hDn hEn ha hb (by simpa using hE0)
    (by convert! hlim.neg using 1; simp only [neg_zero])
  simp only [Pi.neg_apply, neg_pos, not_lt] at hge
  exact le_antisymm hle hge

theorem reduced_translation_tendsto_zero {s : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) :
    Tendsto (reducedTranslationU sol) atTop (𝓝 0) ∧
    Tendsto (reducedTranslationV sol) atTop (𝓝 0) := by
  have ht := entire_translation_mass_limits sol hfin
  have hp : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hu := ht.1.div_atTop hp
  have hv := ht.2.1.div_atTop hp
  constructor
  · apply hu.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [(reduced_translation_values sol).2.2 r hr |>.1]
    field_simp
  · apply hv.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [(reduced_translation_values sol).2.2 r hr |>.2]
    field_simp

/-- Classification of genuinely regular reduced frequency-one modes.
The infinity hypothesis is decay of the reduced first component, which follows
from boundedness of the unreduced angular coefficient. The regular centre
equations are explicit inputs here; constructing them from Fourier coefficients
is a separate obligation. -/
theorem regular_reduced_first_mode_classification {s : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {F G dF dG : ℝ → ℝ}
    (hF : FourRadialEquation F dF (fun r => -Real.exp (sol.v r) * G r))
    (hG : FourRadialEquation G dG (fun r => -Real.exp (sol.u r) * F r))
    (hlim : Tendsto F atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ r ≥ 0, F r = c * reducedTranslationU sol r ∧
      G r = c * reducedTranslationV sol r := by
  let c : ℝ := G 0 / (Real.exp s / 2)
  let D := fun r => F r - c * reducedTranslationU sol r
  let E := fun r => G r - c * reducedTranslationV sol r
  let dD := fun r => dF r - c * reducedTranslationDU sol r
  let dE := fun r => dG r - c * reducedTranslationDV sol r
  have hg := reduced_translation_four_equations sol
  have hD : FourRadialEquation D dD (fun r => -Real.exp (sol.v r) * E r) := by
    convert! hF.sub (hg.1.const_mul c) using 1
    ext r
    dsimp [E]
    ring
  have hE : FourRadialEquation E dE (fun r => -Real.exp (sol.u r) * D r) := by
    convert! hG.sub (hg.2.const_mul c) using 1
    ext r
    dsimp [D]
    ring
  have hE0 : E 0 = 0 := by
    dsimp [E, c]
    rw [(reduced_translation_values sol).2.1]
    have hn : Real.exp s / 2 ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hn, sub_self]
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have hh := hlim.sub ((reduced_translation_tendsto_zero sol hfin).1.const_mul c)
    simpa only [mul_zero, sub_zero] using hh
  have hD0 := four_competitive_initial_zero hD hE
    (fun r _ => Real.exp_pos (sol.v r)) (fun r _ => Real.exp_pos (sol.u r)) hE0 hDlim
  have hz := four_pair_zero_initial hD hE (C := 1 + Real.exp s) (by positivity) hD0 hE0
    (fun r hr => ?_)
  · refine ⟨c,fun r hr => ?_⟩
    exact ⟨sub_eq_zero.mp (hz r hr).1, sub_eq_zero.mp (hz r hr).2⟩
  · have hupper := sol.decrease_and_tendsto.2.2.1 r hr
    have hu := Real.exp_le_exp.mpr hupper.1
    have hv := Real.exp_le_exp.mpr hupper.2
    rw [Real.exp_zero] at hv
    simp only [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (D r)),
      mul_le_mul_of_nonneg_right hv (abs_nonneg (E r)),
      mul_nonneg (Real.exp_pos s).le (abs_nonneg (E r)), abs_nonneg (D r)]

/-- Boundedness of the actual unreduced first angular coefficient supplies
the infinity condition, rather than assuming decay of the reduced mode. -/
theorem regular_reduced_first_mode_of_bounded_lift {s : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {F G dF dG : ℝ → ℝ}
    (hF : FourRadialEquation F dF (fun r => -Real.exp (sol.v r) * G r))
    (hG : FourRadialEquation G dG (fun r => -Real.exp (sol.u r) * F r))
    (hbound : ∃ M : ℝ, ∀ r > 0, |r * F r| ≤ M) :
    ∃ c : ℝ, ∀ r ≥ 0, F r = c * reducedTranslationU sol r ∧
      G r = c * reducedTranslationV sol r := by
  obtain ⟨M,hM⟩ := hbound
  have hlo : ∀ᶠ r : ℝ in atTop, -M ≤ r * F r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (abs_le.mp (hM r hr)).1
  have hhi : ∀ᶠ r : ℝ in atTop, r * F r ≤ M := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (abs_le.mp (hM r hr)).2
  have ht := tendsto_bdd_div_atTop_nhds_zero hlo hhi tendsto_id
  apply regular_reduced_first_mode_classification sol hfin hF hG
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact mul_div_cancel_left₀ (F r) hr.ne'

end RadialPower.LinearInverse
