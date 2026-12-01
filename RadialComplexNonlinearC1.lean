import RadialComplexNonlinearRemainder
import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem source_difference_bound (d : ComplexPotentialData) (y z : LogProfileSpace)
    (hsmall : ‖y‖+‖z-y‖ ≤ d.radius) {r : ℝ} (hr : 0 ≤ r) :
    ‖d.source z r-d.source y r‖ ≤
      (globalLogWeight d.B r*Real.exp (d.base r+d.radius*globalLogWeight d.B r))*‖z-y‖ := by
  let w := globalLogWeight d.B r
  have hw : 0 ≤ w := (globalLogWeight_pos d.B hr).le
  let q := (w:ℂ)*profileExtend (z-y) r
  let p := (d.base r:ℂ)+(w:ℂ)*profileExtend y r
  have hq : ‖q‖ ≤ w*‖z-y‖ := by
    dsimp [q]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (profileExtend_norm (z-y) r) hw
  have hp : p.re+‖q‖ ≤ d.base r+d.radius*w := by
    have hre := (Complex.re_le_norm (profileExtend y r)).trans (profileExtend_norm y r)
    dsimp [p]
    simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left hre hw,mul_le_mul_of_nonneg_left hsmall hw]
  have he : d.source z r-d.source y r = Complex.exp (p+q)-Complex.exp p := by
    have hex : profileExtend (z-y) r = profileExtend z r-profileExtend y r := rfl
    dsimp [source,p,q]
    rw [hex]
    congr 2
    ring
  rw [he]
  have hh := complex_exp_increment_bound p q
  have hm := mul_le_mul (Real.exp_le_exp.mpr hp) hq (norm_nonneg _) (Real.exp_pos _).le
  exact hh.trans (by convert! hm using 1; dsimp [w]; ring)

def derivativeSourceDifference (d : ComplexPotentialData) (y z h : LogProfileSpace) (r : ℝ) : ℂ :=
  complexLinearSource d.B (d.source z) h r-complexLinearSource d.B (d.source y) h r

theorem derivativeSourceDifference_continuous (d : ComplexPotentialData) (y z h : LogProfileSpace) :
    ContinuousOn (d.derivativeSourceDifference y z h) (Ici 0) :=
  (complexLinearSource_continuous d.B_continuous (d.source_continuous z) h).sub
    (complexLinearSource_continuous d.B_continuous (d.source_continuous y) h)

theorem derivativeSourceDifference_bound (d : ComplexPotentialData) (y z h : LogProfileSpace)
    (hsmall : ‖y‖+‖z-y‖ ≤ d.radius) {r : ℝ} (hr : 0 ≤ r) :
    ‖d.derivativeSourceDifference y z h r‖ ≤
      ((globalLogWeight d.B r)^2*Real.exp (d.base r+d.radius*globalLogWeight d.B r))*
        (‖z-y‖*‖h‖) := by
  have he : d.derivativeSourceDifference y z h r =
      (d.source z r-d.source y r)*(globalLogWeight d.B r:ℂ)*profileExtend h r := by
    dsimp [derivativeSourceDifference,complexLinearSource]
    ring
  rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (globalLogWeight_pos d.B hr)]
  have hb := mul_le_mul_of_nonneg_right (d.source_difference_bound y z hsmall hr)
    (globalLogWeight_pos d.B hr).le
  have hh := mul_le_mul hb (profileExtend_norm h r) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (globalLogWeight_pos d.B hr).le (Real.exp_pos _).le)
      (norm_nonneg _)) (globalLogWeight_pos d.B hr).le)
  convert! hh using 1
  ring

theorem derivativeSourceDifference_integrable (d : ComplexPotentialData) (y z h : LogProfileSpace)
    (hsmall : ‖y‖+‖z-y‖ ≤ d.radius) :
    IntegrableOn (fun r => radialSourceWeight r*‖d.derivativeSourceDifference y z h r‖) (Ioi 0) := by
  have hc : ContinuousOn (fun r => radialSourceWeight r*‖d.derivativeSourceDifference y z h r‖)
      (Ioi 0) :=
    (radialSourceWeight_continuous.continuousOn.mul
      (d.derivativeSourceDifference_continuous y z h).norm).mono Ioi_subset_Ici_self
  apply ((d.moments 2).mul_const (‖z-y‖*‖h‖)).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (radialSourceWeight_nonneg hr.le) (norm_nonneg _))]
  have hh := mul_le_mul_of_nonneg_left (d.derivativeSourceDifference_bound y z h hsmall hr.le)
    (radialSourceWeight_nonneg hr.le)
  convert! hh using 1
  ring

theorem derivativeCandidate_difference_bound (d : ComplexPotentialData) (y z : LogProfileSpace)
    (hsmall : ‖y‖+‖z-y‖ < d.radius) :
    ‖d.derivativeCandidate z-d.derivativeCandidate y‖ ≤
      (∫ r in Ioi 0,radialSourceWeight r*(globalLogWeight d.B r)^2*
        Real.exp (d.base r+d.radius*globalLogWeight d.B r))*‖z-y‖ := by
  let C := ∫ r in Ioi 0,radialSourceWeight r*(globalLogWeight d.B r)^2*
    Real.exp (d.base r+d.radius*globalLogWeight d.B r)
  have hy : ‖y‖ < d.radius := (le_add_of_nonneg_right (norm_nonneg (z-y))).trans_lt hsmall
  have hz : ‖z‖ < d.radius := by
    have hh := norm_add_le y (z-y)
    rw [show y+(z-y)=z by abel] at hh
    exact hh.trans_lt hsmall
  have hC : 0 ≤ C := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (radialSourceWeight_nonneg hr.le) (sq_nonneg _)) (Real.exp_pos _).le)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg (z-y)))
  intro h
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (mul_nonneg hC (norm_nonneg (z-y))) (norm_nonneg h))).mpr
  intro r
  change ‖d.derivativeCandidate z h r-d.derivativeCandidate y h r‖ ≤ _
  rw [d.derivativeCandidate_apply hz,d.derivativeCandidate_apply hy]
  have he : complexEvenPotential (d.derivativeSourceDifference y z h) r =
      complexEvenPotential (complexLinearSource d.B (d.source z) h) r-
        complexEvenPotential (complexLinearSource d.B (d.source y) h) r :=
    complexEvenPotential_sub (complexLinearSource_continuous d.B_continuous (d.source_continuous z) h)
      (complexLinearSource_continuous d.B_continuous (d.source_continuous y) h) r.property
  rw [←sub_div,←he,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (globalLogWeight_pos d.B r.property)]
  apply (div_le_iff₀ (globalLogWeight_pos d.B r.property)).mpr
  have hRi := d.derivativeSourceDifference_integrable y z h hsmall.le
  have hm : (∫ t in Ioi 0,radialSourceWeight t*‖d.derivativeSourceDifference y z h t‖) ≤
      C*(‖z-y‖*‖h‖) := by
    rw [←integral_mul_const]
    apply integral_mono_ae hRi ((d.moments 2).mul_const (‖z-y‖*‖h‖))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := mul_le_mul_of_nonneg_left (d.derivativeSourceDifference_bound y z h hsmall.le ht.le)
      (radialSourceWeight_nonneg ht.le)
    convert! hh using 1
    ring
  have hp := complexEvenPotential_log_bound (d.derivativeSourceDifference_continuous y z h) hRi r.property
  have hh := hp.trans ((mul_le_mul_of_nonneg_left hm (radialLogWeight_pos r.property).le).trans
    (mul_le_mul_of_nonneg_right (globalLogWeight_comparable d.B_nonneg d.B_integrable r.property).1
      (mul_nonneg hC (mul_nonneg (norm_nonneg (z-y)) (norm_nonneg h)))))
  convert! hh using 1
  dsimp [C]
  ring

theorem derivativeCandidate_continuousAt (d : ComplexPotentialData) {y : LogProfileSpace}
    (hy : ‖y‖ < d.radius) : ContinuousAt d.derivativeCandidate y := by
  let C := ∫ r in Ioi 0,radialSourceWeight r*(globalLogWeight d.B r)^2*
    Real.exp (d.base r+d.radius*globalLogWeight d.B r)
  have hC : 0 ≤ C := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (radialSourceWeight_nonneg hr.le) (sq_nonneg _)) (Real.exp_pos _).le)
  rw [Metric.continuousAt_iff]
  intro e he
  refine ⟨min ((d.radius-‖y‖)/2) (e/(C+1)),lt_min (by linarith) (div_pos he (by linarith)),?_⟩
  intro z hz
  rw [dist_eq_norm] at hz ⊢
  have h1 := hz.trans_le (min_le_left _ _)
  have h2 := hz.trans_le (min_le_right _ _)
  have hsmall : ‖y‖+‖z-y‖ < d.radius := by linarith
  have hb := d.derivativeCandidate_difference_bound y z hsmall
  apply hb.trans_lt
  change C*‖z-y‖ < e
  have hh := (lt_div_iff₀ (show 0 < C+1 by linarith)).mp h2
  nlinarith [norm_nonneg (z-y)]

/-- The actual nonlinear potential has the C1 regularity required by the
complex Banach-space implicit function theorem. -/
theorem potential_contDiffAt_one (d : ComplexPotentialData) {y : LogProfileSpace}
    (hy : ‖y‖ < d.radius) : ContDiffAt ℂ 1 d.potential y := by
  apply contDiffAt_one_iff.mpr
  refine ⟨d.derivativeCandidate,{z | ‖z‖ < d.radius},?_,?_,?_⟩
  · exact (isOpen_lt continuous_norm continuous_const).mem_nhds hy
  · intro z hz
    exact (d.derivativeCandidate_continuousAt hz).continuousWithinAt
  · intro z hz
    exact d.potential_hasFDerivAt hz

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.source_difference_bound
#print axioms RadialShooting.ComplexPotentialData.derivativeSourceDifference_integrable
#print axioms RadialShooting.ComplexPotentialData.derivativeCandidate_continuousAt
#print axioms RadialShooting.ComplexPotentialData.potential_contDiffAt_one
