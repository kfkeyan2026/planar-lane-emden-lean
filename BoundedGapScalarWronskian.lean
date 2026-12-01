import RadialEntireMassZero
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter RadialShooting
open scoped Topology

namespace RadialPower.BoundedGap

def scalarDilation (r : ℝ) : ℝ := (8-r^2)/(8+r^2)

def scalarDilationSlope (r : ℝ) : ℝ := -32*r/(8+r^2)^2

def scalarCorrectionPrimitive (r : ℝ) : ℝ :=
  let t := 1+r^2/8
  8*((Real.log t^2+2*Real.log t+2)/t-
    (Real.log t^2+Real.log t+1/2)/t^2)

private theorem dilation_derivative (r : ℝ) :
    HasDerivAt scalarDilation (scalarDilationSlope r) r := by
  have hn : 8 + r^2 ≠ 0 := ne_of_gt (by positivity)
  have hq := (hasDerivAt_id r).pow 2
  have hh := (hq.const_sub 8).div (hq.const_add 8) hn
  convert! hh using 1
  dsimp [scalarDilation, scalarDilationSlope]
  field_simp [hn]
  ring

private theorem dilation_slope_derivative (r : ℝ) :
    HasDerivAt scalarDilationSlope
      (-32 * (8 - 3*r^2)/(8+r^2)^3) r := by
  have hn : 8 + r^2 ≠ 0 := ne_of_gt (by positivity)
  have hq := ((hasDerivAt_id r).pow 2).const_add 8
  have hh := ((hasDerivAt_id r).const_mul (-32)).div
    (hq.pow 2) (pow_ne_zero 2 hn)
  convert! hh using 1
  dsimp [scalarDilationSlope]
  field_simp [hn]
  ring

private theorem primitive_derivative (r : ℝ) :
    HasDerivAt scalarCorrectionPrimitive
      (r * Real.exp (equalProfile r) *
        (equalProfile r)^2 / 2 * scalarDilation r) r := by
  have ht : 0 < 1 + r^2/8 := by positivity
  have hn : 8 + r^2 ≠ 0 := ne_of_gt (by positivity)
  have h := (((hasDerivAt_id r).pow 2).div_const 8).const_add 1
  have hl := h.log ht.ne'
  have ha := ((hl.pow 2).add (hl.const_mul 2)).add_const 2
  have hb := ((hl.pow 2).add hl).add_const (1/2 : ℝ)
  have hh := ((ha.div h ht.ne').sub
    (hb.div (h.pow 2) (pow_ne_zero 2 ht.ne'))).const_mul 8
  convert! hh using 1
  rw [equalProfile_exp]
  dsimp [scalarCorrectionPrimitive, scalarDilation, equalProfile]
  field_simp [ht.ne', hn]
  ring

private theorem dilation_continuous : Continuous scalarDilation :=
  continuous_iff_continuousAt.mpr
    (fun r => (dilation_derivative r).continuousAt)

private theorem dilation_slope_continuous : Continuous scalarDilationSlope :=
  continuous_iff_continuousAt.mpr
    (fun r => (dilation_slope_derivative r).continuousAt)

private theorem primitive_continuous : Continuous scalarCorrectionPrimitive :=
  continuous_iff_continuousAt.mpr
    (fun r => (primitive_derivative r).continuousAt)

private theorem wronskian_derivative {w dw : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r)
    (hw : HasDerivAt w (dw r) r)
    (hdw : HasDerivAt dw
      (Real.exp (equalProfile r)*((equalProfile r)^2/2-w r)-dw r/r) r) :
    HasDerivAt
      (fun x => x*(dw x*scalarDilation x-w x*scalarDilationSlope x))
      (r * Real.exp (equalProfile r) *
        (equalProfile r)^2 / 2 * scalarDilation r) r := by
  have hn : 8 + r^2 ≠ 0 := ne_of_gt (by positivity)
  have hh := (hasDerivAt_id r).mul
    ((hdw.mul (dilation_derivative r)).sub
      (hw.mul (dilation_slope_derivative r)))
  convert! hh using 1
  rw [equalProfile_exp]
  dsimp [scalarDilation, scalarDilationSlope]
  field_simp [hr.ne', hn]
  ring

theorem scalar_corrector_wronskian_identity {w dw : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0))
    (hdw : ContinuousOn dw (Ici 0))
    (hw' : ∀ r > 0, HasDerivAt w (dw r) r)
    (hdw' : ∀ r > 0, HasDerivAt dw
      (Real.exp (equalProfile r)*(equalProfile r^2/2-w r)-dw r/r) r) :
    ∀ r ≥ 0, r*(dw r*scalarDilation r-w r*scalarDilationSlope r)=
      scalarCorrectionPrimitive r-12 := by
  let f : ℝ → ℝ := fun r =>
    r*(dw r*scalarDilation r-w r*scalarDilationSlope r) -
      (scalarCorrectionPrimitive r-12)
  have hc : ContinuousOn f (Ici 0) := by
    exact (continuousOn_id.mul
      ((hdw.mul dilation_continuous.continuousOn).sub
        (hw.mul dilation_slope_continuous.continuousOn))).sub
      (primitive_continuous.continuousOn.sub continuousOn_const)
  have hf : ∀ r > 0, HasDerivAt f 0 r := by
    intro r hr
    have hh := (wronskian_derivative hr (hw' r hr) (hdw' r hr)).sub
      ((primitive_derivative r).sub_const 12)
    convert! hh using 1
    all_goals simp only [sub_self]
  have hconst : ∀ x > 0, ∀ y > 0, f x = f y := by
    intro x hx y hy
    exact isOpen_Ioi.is_const_of_deriv_eq_zero
      (convex_Ioi (0 : ℝ)).isPreconnected
      (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hf z hz).deriv) hx hy
  have hzero : f 0 = 0 := by
    norm_num [f, scalarCorrectionPrimitive]
  intro r hr
  rcases hr.eq_or_lt with h | h
  · subst r
    norm_num [scalarCorrectionPrimitive]
  · have hc0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hc 0 (by simp)).mono Ioi_subset_Ici_self
    have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), (fun _ : ℝ => f r) x = f x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hconst r h x hx
    have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f r)) :=
      tendsto_const_nhds.congr' he
    have hfr : f r = 0 := (tendsto_nhds_unique ht hc0).trans hzero
    exact sub_eq_zero.mp hfr

end RadialPower.BoundedGap
