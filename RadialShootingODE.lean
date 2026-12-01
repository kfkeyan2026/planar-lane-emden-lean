import RadialGreenMoment
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- A regular radial differential equation on the half-line. The slope is
identified by `HasDerivAt`; the second equation is w'' = f - w'/r.
Neither an integral identity nor a sign conclusion is included as data. -/
structure RegularEquation (w slope f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn w (Ici 0)
  continuous_slope : ContinuousOn slope (Ici 0)
  continuous_source : ContinuousOn f (Ici 0)
  derivative : ∀ r ≥ 0, HasDerivAt w (slope r) r
  equation : ∀ r > 0, HasDerivAt slope (f r - slope r/r) r

namespace RegularEquation

variable {w slope f : ℝ → ℝ} (h : RegularEquation w slope f)
include h

lemma slope_eq_deriv {r : ℝ} (hr : 0 ≤ r) : slope r = deriv w r :=
  (h.derivative r hr).deriv.symm

lemma flux_derivative {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t*slope t) (r*f r) r := by
  convert! (hasDerivAt_id r).mul (h.equation r hr) using 1
  simp only [id_eq, one_mul]
  field_simp
  ring

/-- The center regularity removes the flux integration constant. -/
theorem flux {r : ℝ} (hr : 0 ≤ r) : r*slope r = radialMass f r := by
  have hc : ContinuousOn (fun t => t*slope t) (Icc 0 r) :=
    continuousOn_id.mul (h.continuous_slope.mono (fun _ ht => ht.1))
  have hd : ∀ t ∈ Ioo 0 r, HasDerivAt (fun t => t*slope t) (t*f t) t :=
    fun t ht => h.flux_derivative ht.1
  have hi : IntervalIntegrable (fun t => t*f t) volume 0 r := (continuousOn_id.mul
    (h.continuous_source.mono (fun t (ht : t ∈ Icc 0 r) => ht.1))).intervalIntegrable_of_Icc hr
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc hd hi
  simpa only [zero_mul, sub_zero, radialMass] using hh.symm

lemma slope_pos {r : ℝ} (hr : 0 < r) (hf : ∀ t ∈ Ioo 0 r, 0 < f t) : 0 < slope r := by
  have hi : IntervalIntegrable (fun t => t*f t) volume 0 r := (continuousOn_id.mul
    (h.continuous_source.mono (fun t (ht : t ∈ Icc 0 r) => ht.1))).intervalIntegrable_of_Icc hr.le
  have hm : 0 < radialMass f r :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun t ht => mul_pos ht.1 (hf t ht)) hr
  rw [← h.flux hr.le] at hm
  exact pos_of_mul_pos_right hm hr.le

lemma strictMonoOn_Icc {R : ℝ} (hf : ∀ t ∈ Ioo 0 R, 0 < f t) :
    StrictMonoOn w (Icc 0 R) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.continuous.mono (fun _ ht => ht.1))
  intro r hr
  rw [interior_Icc] at hr
  rw [← h.slope_eq_deriv hr.1.le]
  exact h.slope_pos hr.1 (fun t ht => hf t ⟨ht.1, ht.2.trans hr.2⟩)

lemma sub {v dv g : ℝ → ℝ} (hv : RegularEquation v dv g) :
    RegularEquation (fun r => w r-v r) (fun r => slope r-dv r) (fun r => f r-g r) where
  continuous := h.continuous.sub hv.continuous
  continuous_slope := h.continuous_slope.sub hv.continuous_slope
  continuous_source := h.continuous_source.sub hv.continuous_source
  derivative := fun r hr => (h.derivative r hr).sub (hv.derivative r hr)
  equation := by
    intro r hr
    convert! (h.equation r hr).sub (hv.equation r hr) using 1
    ring

lemma mass_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialMass f) (r*f r) r := by
  have hc : ContinuousOn (fun t => t*f t) (Ici 0) := continuousOn_id.mul h.continuous_source
  have hi : IntervalIntegrable (fun t => t*f t) volume 0 r :=
    (hc.mono (fun t (ht : t ∈ Icc 0 r) => ht.1)).intervalIntegrable_of_Icc hr.le
  exact intervalIntegral.integral_hasDerivAt_right hi
    ⟨Ici 0, Ici_mem_nhds hr, hc.aestronglyMeasurable measurableSet_Ici⟩
    (hc.continuousAt (Ici_mem_nhds hr))

/-- The true logarithmic Volterra formula, including the regular center. -/
theorem volterra {r : ℝ} (hr : 0 < r) :
    w r = w 0 + ∫ t in 0..r, t*Real.log (r/t)*f t := by
  let H := fun t => w t-radialMass f t*Real.log t
  have hml : ContinuousOn (fun t => radialMass f t*Real.log t) (Icc 0 r) := by
    have hh := (h.continuous_slope.mono (fun t (ht : t ∈ Icc 0 r) => ht.1)).mul
      Real.continuous_mul_log.continuousOn
    apply hh.congr
    intro t ht
    change radialMass f t*Real.log t = slope t*(t*Real.log t)
    rw [← h.flux ht.1]
    ring
  have hHc : ContinuousOn H (Icc 0 r) :=
    (h.continuous.mono (fun _ ht => ht.1)).sub hml
  have hHd : ∀ t ∈ Ioo 0 r, HasDerivAt H (-(t*Real.log t*f t)) t := by
    intro t ht
    have hh := (h.derivative t ht.1.le).sub
      ((h.mass_hasDerivAt ht.1).mul (Real.hasDerivAt_log ht.1.ne'))
    convert! hh using 1
    rw [← h.flux ht.1.le]
    field_simp [ht.1.ne']
    ring
  have hci : ContinuousOn (fun t => t*Real.log t*f t) (Icc 0 r) :=
    Real.continuous_mul_log.continuousOn.mul (h.continuous_source.mono (fun _ ht => ht.1))
  have hi : IntervalIntegrable (fun t => t*Real.log t*f t) volume 0 r :=
    hci.intervalIntegrable_of_Icc hr.le
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hHc hHd hi.neg
  simp only [H, radialMass, intervalIntegral.integral_same, zero_mul, sub_zero,
    intervalIntegral.integral_neg] at hh
  have hcj : IntervalIntegrable (fun t => t*f t*Real.log r) volume 0 r :=
    ((continuousOn_id.mul (h.continuous_source.mono
      (fun t (ht : t ∈ Icc 0 r) => ht.1))).mul continuousOn_const).intervalIntegrable_of_Icc hr.le
  have hid : (∫ t in 0..r, t*Real.log (r/t)*f t) =
      radialMass f r*Real.log r - ∫ t in 0..r, t*Real.log t*f t := by
    dsimp only [radialMass]
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hcj hi]
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro t ht
    dsimp only
    rw [Real.log_div hr.ne' ht.1.ne']
    ring
  rw [hid]
  dsimp [radialMass]
  linarith

end RegularEquation

/-- The regular radial Liouville system from the manuscript, with genuine
first and second radial derivatives and the prescribed initial values. -/
structure Solution (s : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  equation_u : RegularEquation u du (fun r => -Real.exp (v r))
  equation_v : RegularEquation v dv (fun r => -Real.exp (u r))
  initial_u : u 0 = s
  initial_v : v 0 = 0
  initial_du : du 0 = 0
  initial_dv : dv 0 = 0

end RadialShooting

#print axioms RadialShooting.RegularEquation.flux
#print axioms RadialShooting.RegularEquation.volterra
