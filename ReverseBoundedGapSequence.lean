import ReverseBoundedGapArchon
import ProjectionAmplitudes

set_option autoImplicit false
set_option warningAsError true

open Filter
open scoped Topology

namespace RadialPower.ReverseBoundedGap

theorem exact_prefactor_gap_identity {p q δ A B : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ)
    (hA : 0 < A) (hB : 0 < B)
    (hU : δ ^ 2 * q * B ^ p / A = 1)
    (hV : δ ^ 2 * p * A ^ q / B = 1) :
    (q - p) * Real.log A +
      (p + 1) * (Real.log A - Real.log B) = Real.log (q / p) := by
  have hlogU := congrArg Real.log hU
  have hlogV := congrArg Real.log hV
  rw [RadialPower.ProjectionCell.log_prefactor hδ hq hB hA,
    Real.log_one] at hlogU
  rw [RadialPower.ProjectionCell.log_prefactor hδ hp hA hB,
    Real.log_one] at hlogV
  rw [Real.log_div hq.ne' hp.ne']
  nlinarith [hlogU, hlogV]

private lemma eventual_common_height_bounds
    (p q A B : ℕ → ℝ)
    (hp : Tendsto p atTop atTop)
    (hA : Tendsto A atTop (𝓝 (Real.exp (1 / 2))))
    (hB : Tendsto B atTop (𝓝 (Real.exp (1 / 2))))
    (hr : Tendsto (fun n => q n / p n) atTop (𝓝 1)) :
    ∀ᶠ n in atTop,
      1 ≤ p n ∧
      Real.exp (1 / 2) / 2 ≤ A n ∧
      Real.exp (1 / 2) / 2 ≤ B n ∧
      A n ≤ Real.exp (1 / 2) + 1 ∧
      B n ≤ Real.exp (1 / 2) + 1 ∧
      (1 / 4 : ℝ) ≤ Real.log (A n) ∧
      |Real.log (A n)| ≤ 1 ∧
      |Real.log (q n / p n)| ≤ 1 := by
  have he : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hlogA :
      Tendsto (fun n => Real.log (A n)) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [Function.comp_def, Real.log_exp] using
      (Real.continuousAt_log he.ne').tendsto.comp hA
  have hlogr :
      Tendsto (fun n => Real.log (q n / p n)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hr
  have hp' : ∀ᶠ n in atTop, (1 : ℝ) ≤ p n :=
    hp.eventually (eventually_ge_atTop 1)
  have hAl : ∀ᶠ n in atTop, Real.exp (1 / 2) / 2 < A n :=
    (tendsto_order.1 hA).1 _ (by linarith)
  have hBl : ∀ᶠ n in atTop, Real.exp (1 / 2) / 2 < B n :=
    (tendsto_order.1 hB).1 _ (by linarith)
  have hAu : ∀ᶠ n in atTop, A n < Real.exp (1 / 2) + 1 :=
    (tendsto_order.1 hA).2 _ (by linarith)
  have hBu : ∀ᶠ n in atTop, B n < Real.exp (1 / 2) + 1 :=
    (tendsto_order.1 hB).2 _ (by linarith)
  have hLl : ∀ᶠ n in atTop, (1 / 4 : ℝ) < Real.log (A n) :=
    (tendsto_order.1 hlogA).1 _ (by norm_num)
  have hLu : ∀ᶠ n in atTop, Real.log (A n) < 1 :=
    (tendsto_order.1 hlogA).2 _ (by norm_num)
  have hrl : ∀ᶠ n in atTop, (-1 : ℝ) < Real.log (q n / p n) :=
    (tendsto_order.1 hlogr).1 _ (by norm_num)
  have hru : ∀ᶠ n in atTop, Real.log (q n / p n) < 1 :=
    (tendsto_order.1 hlogr).2 _ (by norm_num)
  filter_upwards [hp', hAl, hBl, hAu, hBu, hLl, hLu, hrl, hru] with
    n hpn hAn hBn hAM hBM hlogl hlogu hrlower hrupper
  refine ⟨hpn, hAn.le, hBn.le, hAM.le, hBM.le, hlogl.le, ?_, ?_⟩
  · exact abs_le.mpr ⟨by linarith, hlogu.le⟩
  · exact abs_le.mpr ⟨hrlower.le, hrupper.le⟩

theorem bounded_gap_of_common_height
    (p q A B : ℕ → ℝ)
    (hp : Tendsto p atTop atTop)
    (hA : Tendsto A atTop (𝓝 (Real.exp (1 / 2))))
    (hB : Tendsto B atTop (𝓝 (Real.exp (1 / 2))))
    (hr : Tendsto (fun n => q n / p n) atTop (𝓝 1))
    (hid : ∀ᶠ n in atTop,
      (q n - p n) * Real.log (A n) +
        (p n + 1) * (Real.log (A n) - Real.log (B n)) =
          Real.log (q n / p n))
    (hb : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in atTop, p n * |A n - B n| ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, |q n - p n| ≤ D := by
  obtain ⟨C, hC, hheight⟩ := hb
  have ha : 0 < Real.exp (1 / 2 : ℝ) / 2 := by positivity
  refine ⟨(1 + 2 * C / (Real.exp (1 / 2) / 2)) / (1 / 4), ?_, ?_⟩
  · positivity
  · filter_upwards [eventual_common_height_bounds p q A B hp hA hB hr,
      hid, hheight] with n hbounds hidentity hbound
    obtain ⟨hpn, hAn, hBn, _hAM, _hBM, hlog, _hlogabs, hratio⟩ := hbounds
    exact gap_bound_of_height_bound hpn ha hAn hBn
      (by norm_num : (0 : ℝ) < 1 / 4) hlog hC.le
      (by norm_num : (0 : ℝ) ≤ 1) hbound hratio hidentity

theorem common_height_of_bounded_gap
    (p q A B : ℕ → ℝ)
    (hp : Tendsto p atTop atTop)
    (hA : Tendsto A atTop (𝓝 (Real.exp (1 / 2))))
    (hB : Tendsto B atTop (𝓝 (Real.exp (1 / 2))))
    (hr : Tendsto (fun n => q n / p n) atTop (𝓝 1))
    (hid : ∀ᶠ n in atTop,
      (q n - p n) * Real.log (A n) +
        (p n + 1) * (Real.log (A n) - Real.log (B n)) =
          Real.log (q n / p n))
    (hb : ∃ D : ℝ, 0 < D ∧
      ∀ᶠ n in atTop, |q n - p n| ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, p n * |A n - B n| ≤ C := by
  obtain ⟨D, hD, hgap⟩ := hb
  have ha : 0 < Real.exp (1 / 2 : ℝ) / 2 := by positivity
  refine ⟨(Real.exp (1 / 2) + 1) * (1 + D * 1), ?_, ?_⟩
  · positivity
  · filter_upwards [eventual_common_height_bounds p q A B hp hA hB hr,
      hid, hgap] with n hbounds hidentity hbound
    obtain ⟨hpn, hAn, hBn, hAM, hBM, _hlog, hlogabs, hratio⟩ := hbounds
    exact height_bound_of_gap_bound hpn
      (lt_of_lt_of_le ha hAn) (lt_of_lt_of_le ha hBn)
      hAM hBM hD.le
      (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1)
      hbound hlogabs hratio hidentity

end RadialPower.ReverseBoundedGap
