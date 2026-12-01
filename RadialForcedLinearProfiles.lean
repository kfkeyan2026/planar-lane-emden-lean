import RadialComplexRealProfiles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def weightedProfileReal (d : ComplexPotentialData) (y : LogProfileSpace) (r : ℝ) : ℝ :=
  globalLogWeight d.B r*(profileExtend y r).re

theorem weightedProfileReal_continuous (d : ComplexPotentialData) (y : LogProfileSpace) :
    ContinuousOn (weightedProfileReal d y) (Ici 0) :=
  (globalLogWeight_continuousOn d.B_continuous).mul
    (Complex.continuous_re.comp_continuousOn (profileExtend_continuous y).continuousOn)

theorem weightedProfileReal_bound (d : ComplexPotentialData) (y : LogProfileSpace)
    {r : ℝ} (hr : 0 ≤ r) :
    |weightedProfileReal d y r| ≤ globalLogWeight d.B r*‖y‖ := by
  rw [weightedProfileReal,abs_mul,abs_of_pos (globalLogWeight_pos d.B hr)]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (profileExtend_norm y r))
    (globalLogWeight_pos d.B hr).le

theorem complexEvenPotential_re (f : ℝ → ℂ) (r : ℝ) :
    (complexEvenPotential f r).re=evenPotential (fun t => (f t).re) r := by
  simp [complexEvenPotential]

theorem ComplexPotentialData.linear_zero_real (d : ComplexPotentialData)
    (y : LogProfileSpace) (r : Ici (0:ℝ)) :
    ((d.derivativeCandidate 0 y) r).re =
      evenPotential (fun t => Real.exp (d.base t)*weightedProfileReal d y t) r /
        globalLogWeight d.B r := by
  rw [d.derivativeCandidate_apply (by simpa only [norm_zero] using d.radius_pos),
    Complex.div_ofReal_re,complexEvenPotential_re]
  congr 1
  congr 1
  funext t
  simp [complexLinearSource,ComplexPotentialData.source,profileExtend,
    weightedProfileReal,mul_assoc,← Complex.ofReal_exp]

theorem complexPotentialBCF_real (B f : ℝ → ℝ)
    (hB : ContinuousOn B (Ici 0)) (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hBi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0))
    (hf : ContinuousOn f (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (r : Ici (0:ℝ)) :
    (complexPotentialBCF B (fun t => (f t:ℂ)) hB hB0 hBi
      (Complex.continuous_ofReal.comp_continuousOn hf)
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hfi) r).re =
      evenPotential f r/globalLogWeight B r := by
  change (complexEvenPotential (fun t => (f t:ℂ)) r/(globalLogWeight B r:ℂ)).re = _
  rw [complexEvenPotential_ofReal,Complex.div_ofReal_re,Complex.ofReal_re]

theorem RegularEquation.replace_source {w dw f g : ℝ → ℝ}
    (h : RegularEquation w dw f) (hg : ContinuousOn g (Ici 0))
    (he : ∀ r ≥ 0, f r=g r) : RegularEquation w dw g where
  continuous := h.continuous
  continuous_slope := h.continuous_slope
  continuous_source := hg
  derivative := h.derivative
  equation := by
    intro r hr
    rw [← he r hr.le]
    exact h.equation r hr

theorem evenPotential_initial (f : ℝ → ℝ) : evenPotential f 0=0 := by
  simp [evenPotential,radialPotential]

theorem evenPotentialSlope_initial (f : ℝ → ℝ) : evenPotentialSlope f 0=0 := by
  simp [evenPotentialSlope]

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.linear_zero_real
#print axioms RadialShooting.complexPotentialBCF_real
