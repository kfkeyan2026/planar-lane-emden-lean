import ProjectionActualSourceSecond
import ProjectionRadialFourthTail
import ProjectionActualRadialTail
import ProjectionActualRadialRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff

noncomputable section

namespace RadialPower.ProjectionTail

theorem powerSolution_contDiffOn_four {p q s : ℝ}
    (a : PowerSolution p q s) (hp : 2 < p) (hq : 2 < q) :
    ContDiffOn ℝ 4 a.u (Ioi 0) ∧
      ContDiffOn ℝ 4 a.v (Ioi 0) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := by linarith
  obtain ⟨hu3, hv3⟩ := powerSolution_contDiffOn_three a hp1 hq1
  have hu2 : ContDiffOn ℝ 2 a.u (Ioi 0) :=
    hu3.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 a.v (Ioi 0) :=
    hv3.of_le (by norm_num)
  have hfu2 : ContDiffOn ℝ 2
      (fun r => -powerSource p (a.v r)) (Ioi 0) :=
    ((powerSource_argument_contDiff 2 hp0
      (by simpa using hp)).comp_contDiffOn hv2).neg
  have hfv2 : ContDiffOn ℝ 2
      (fun r => -powerSource q (a.u r)) (Ioi 0) :=
    ((powerSource_argument_contDiff 2 hq0
      (by simpa using hq)).comp_contDiffOn hu2).neg
  have hdu0 : ContDiffOn ℝ 0 a.du (Ioi 0) :=
    contDiffOn_zero.mpr
      (a.equation_u.continuous_slope.mono Ioi_subset_Ici_self)
  have hdv0 : ContDiffOn ℝ 0 a.dv (Ioi 0) :=
    contDiffOn_zero.mpr
      (a.equation_v.continuous_slope.mono Ioi_subset_Ici_self)
  have hdu1 := regularEquation_slope_contDiffOn_succ a.equation_u 0
    (hfu2.of_le (by norm_num)) hdu0
  have hdv1 := regularEquation_slope_contDiffOn_succ a.equation_v 0
    (hfv2.of_le (by norm_num)) hdv0
  have hdu2 := regularEquation_slope_contDiffOn_succ a.equation_u 1
    (hfu2.of_le (by norm_num)) hdu1
  have hdv2 := regularEquation_slope_contDiffOn_succ a.equation_v 1
    (hfv2.of_le (by norm_num)) hdv1
  have hdu3 := regularEquation_slope_contDiffOn_succ a.equation_u 2
    hfu2 hdu2
  have hdv3 := regularEquation_slope_contDiffOn_succ a.equation_v 2
    hfv2 hdv2
  exact ⟨regularEquation_profile_contDiffOn_succ a.equation_u 3 hdu3,
    regularEquation_profile_contDiffOn_succ a.equation_v 3 hdv3⟩

theorem powerSolution_contDiffAt_four {p q s r : ℝ}
    (a : PowerSolution p q s) (hp : 2 < p) (hq : 2 < q)
    (hr : 0 < r) :
    ContDiffAt ℝ 4 a.u r ∧ ContDiffAt ℝ 4 a.v r := by
  obtain ⟨hu, hv⟩ := powerSolution_contDiffOn_four a hp hq
  exact ⟨hu.contDiffAt (Ioi_mem_nhds hr),
    hv.contDiffAt (Ioi_mem_nhds hr)⟩

theorem uniform_actual_fourth_radial_tail {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      2 < p ∧ 2 < κ*p ∧ -(κ*p) < s ∧
      ∀ a : PowerSolution p (κ*p) s, ∀ r ≥ 1,
        |deriv (deriv (deriv (deriv a.u))) r - 6*massA a/r^4| +
          |deriv (deriv (deriv (deriv a.v))) r - 6*massB a/r^4| ≤
            C*r^(-m-2) := by
  obtain ⟨P₀, D, hP₀, hD, hsource⟩ :=
    uniform_actual_source_radial_bounds hJ hk₀ hm
  obtain ⟨P₁, F, _hP₁, hF, hsecond⟩ :=
    uniform_actual_source_second_radial_bounds hJ hk₀ hm
  obtain ⟨P₂, E, _hP₂, hE, htail⟩ :=
    uniform_actual_radial_tail_through_three hJ hk₀ hm
  let C : ℝ := 2*(F+4*D+6*E)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨max (max P₀ P₁) P₂, C,
    hP₀.trans_le ((le_max_left P₀ P₁).trans
      (le_max_left (max P₀ P₁) P₂)), hC, ?_⟩
  intro p κ s hp hκ hs
  have hp₀ : P₀ ≤ p :=
    ((le_max_left P₀ P₁).trans
      (le_max_left (max P₀ P₁) P₂)).trans hp
  have hp₁ : P₁ ≤ p :=
    ((le_max_right P₀ P₁).trans
      (le_max_left (max P₀ P₁) P₂)).trans hp
  have hp₂ : P₂ ≤ p :=
    (le_max_right (max P₀ P₁) P₂).trans hp
  obtain ⟨_hp1, _hq1, _hstart, ha⟩ :=
    hsource p κ s hp₀ hκ hs
  obtain ⟨hp2, hq2, hstart, hb⟩ :=
    hsecond p κ s hp₁ hκ hs
  obtain ⟨_hp1', _hq1', _hstart', hc⟩ :=
    htail p κ s hp₂ hκ hs
  refine ⟨hp2, hq2, hstart, ?_⟩
  intro a r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨_hslopes, hzero, _hdV, _hdU, hone⟩ :=
    (ha a).2.2.2 r hr
  obtain ⟨hregular, hsecondBound⟩ := hb a
  have htwo := hsecondBound r hr
  have hfirst := (hc a r hr).2.1
  have hFU : |deriv a.u r + massA a/r| ≤ E*r^(1-m) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hfirst
  have hFV : |deriv a.v r + massB a/r| ≤ E*r^(1-m) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hfirst
  have hSU : |powerSource p (a.v r)| ≤ D*r^(-m) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hzero
  have hSV : |powerSource (κ*p) (a.u r)| ≤ D*r^(-m) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hzero
  have hDU : |deriv (fun t => powerSource p (a.v t)) r| ≤
      D*r^(-m-1) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hone
  have hDV : |deriv (fun t => powerSource (κ*p) (a.u t)) r| ≤
      D*r^(-m-1) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hone
  have hDDU :
      |deriv (deriv (fun t => powerSource p (a.v t))) r| ≤
        F*r^(-m-2) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans htwo
  have hDDV :
      |deriv (deriv (fun t => powerSource (κ*p) (a.u t))) r| ≤
        F*r^(-m-2) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans htwo
  have hu := radial_fourth_tail_bound hr0
    (fun t ht => (powerSolution_second_order a ht).1)
    (fun t ht => (hregular t ht).1)
    (hregular r hr0).2.2.1
    hFU hSU hDU hDDU
  have hv := radial_fourth_tail_bound hr0
    (fun t ht => (powerSolution_second_order a ht).2)
    (fun t ht => (hregular t ht).2.1)
    (hregular r hr0).2.2.2
    hFV hSV hDV hDDV
  calc
    _ ≤ (F+D+3*D+6*E)*r^(-m-2) +
        (F+D+3*D+6*E)*r^(-m-2) := add_le_add hu hv
    _ = C*r^(-m-2) := by
      dsimp [C]
      ring

end RadialPower.ProjectionTail
