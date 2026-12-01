import RadialComplexNonlinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem complexEvenPotential_sub {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {r : ℝ} (hr : 0 ≤ r) :
    complexEvenPotential (fun t => f t-g t) r =
      complexEvenPotential f r-complexEvenPotential g r := by
  have he : (fun t => f t-g t) = fun t => f t+(-1:ℂ)*g t := by funext t; ring
  rw [he,complexEvenPotential_add (g := fun t => (-1:ℂ)*g t) hf (continuousOn_const.mul hg) hr,
    complexEvenPotential_smul hg (-1) hr]
  ring

namespace ComplexPotentialData

def sourceRemainder (d : ComplexPotentialData) (y h : LogProfileSpace) (r : ℝ) : ℂ :=
  d.source (y+h) r-d.source y r-complexLinearSource d.B (d.source y) h r

theorem sourceRemainder_continuous (d : ComplexPotentialData) (y h : LogProfileSpace) :
    ContinuousOn (d.sourceRemainder y h) (Ici 0) :=
  ((d.source_continuous (y+h)).sub (d.source_continuous y)).sub
    (complexLinearSource_continuous d.B_continuous (d.source_continuous y) h)

theorem sourceRemainder_bound (d : ComplexPotentialData) (y h : LogProfileSpace)
    (hsmall : ‖y‖+‖h‖ ≤ d.radius) {r : ℝ} (hr : 0 ≤ r) :
    ‖d.sourceRemainder y h r‖ ≤
      ((globalLogWeight d.B r)^2*Real.exp (d.base r+d.radius*globalLogWeight d.B r))*‖h‖^2 := by
  have hh := weighted_complex_exp_remainder y h ⟨r,hr⟩
    (u := d.base r) (globalLogWeight_pos d.B hr).le
  have he : d.sourceRemainder y h r =
      Complex.exp ((d.base r:ℂ)+(globalLogWeight d.B r:ℂ)*(y ⟨r,hr⟩+h ⟨r,hr⟩))-
        Complex.exp ((d.base r:ℂ)+(globalLogWeight d.B r:ℂ)*y ⟨r,hr⟩)-
        Complex.exp ((d.base r:ℂ)+(globalLogWeight d.B r:ℂ)*y ⟨r,hr⟩)*
          ((globalLogWeight d.B r:ℂ)*h ⟨r,hr⟩) := by
    simp only [sourceRemainder,source,complexLinearSource,profileExtend_apply _ hr,
      BoundedContinuousFunction.add_apply]
    ring
  rw [he]
  have hexp : Real.exp (d.base r+globalLogWeight d.B r*(‖y‖+‖h‖)) ≤
      Real.exp (d.base r+d.radius*globalLogWeight d.B r) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsmall (globalLogWeight_pos d.B hr).le]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hexp (sq_nonneg (globalLogWeight d.B r))) (sq_nonneg ‖h‖)
  exact hh.trans (by convert! hm using 1; ring)

theorem sourceRemainder_integrable (d : ComplexPotentialData) (y h : LogProfileSpace)
    (hsmall : ‖y‖+‖h‖ ≤ d.radius) :
    IntegrableOn (fun r => radialSourceWeight r*‖d.sourceRemainder y h r‖) (Ioi 0) := by
  have hc : ContinuousOn (fun r => radialSourceWeight r*‖d.sourceRemainder y h r‖) (Ioi 0) :=
    (radialSourceWeight_continuous.continuousOn.mul (d.sourceRemainder_continuous y h).norm).mono
      Ioi_subset_Ici_self
  apply ((d.moments 2).mul_const (‖h‖^2)).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (radialSourceWeight_nonneg hr.le) (norm_nonneg _))]
  have hh := mul_le_mul_of_nonneg_left (d.sourceRemainder_bound y h hsmall hr.le)
    (radialSourceWeight_nonneg hr.le)
  convert! hh using 1
  ring

/-- A uniform quadratic Taylor bound in the actual Banach norm, obtained
by integrating the global pointwise exponential remainder. -/
theorem potential_quadratic_remainder (d : ComplexPotentialData) (y h : LogProfileSpace)
    (hsmall : ‖y‖+‖h‖ < d.radius) :
    ‖d.potential (y+h)-d.potential y-d.derivativeCandidate y h‖ ≤
      (∫ r in Ioi 0,radialSourceWeight r*(globalLogWeight d.B r)^2*
        Real.exp (d.base r+d.radius*globalLogWeight d.B r))*‖h‖^2 := by
  let C := ∫ r in Ioi 0,radialSourceWeight r*(globalLogWeight d.B r)^2*
    Real.exp (d.base r+d.radius*globalLogWeight d.B r)
  have hy : ‖y‖ < d.radius := (le_add_of_nonneg_right (norm_nonneg h)).trans_lt hsmall
  have hyh : ‖y+h‖ < d.radius := (norm_add_le y h).trans_lt hsmall
  have hC : 0 ≤ C := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (radialSourceWeight_nonneg hr.le) (sq_nonneg _)) (Real.exp_pos _).le)
  have hRi := d.sourceRemainder_integrable y h hsmall.le
  have hm : (∫ r in Ioi 0,radialSourceWeight r*‖d.sourceRemainder y h r‖) ≤ C*‖h‖^2 := by
    rw [←integral_mul_const]
    apply integral_mono_ae hRi ((d.moments 2).mul_const (‖h‖^2))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hh := mul_le_mul_of_nonneg_left (d.sourceRemainder_bound y h hsmall.le hr.le)
      (radialSourceWeight_nonneg hr.le)
    convert! hh using 1
    ring
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (sq_nonneg ‖h‖))).mpr
  intro r
  change ‖(d.potential (y+h) r-d.potential y r)-d.derivativeCandidate y h r‖ ≤ _
  rw [d.potential_apply hyh,d.potential_apply hy,d.derivativeCandidate_apply hy]
  have he : complexEvenPotential (d.sourceRemainder y h) r =
      complexEvenPotential (d.source (y+h)) r-complexEvenPotential (d.source y) r-
        complexEvenPotential (complexLinearSource d.B (d.source y) h) r := by
    unfold sourceRemainder
    rw [complexEvenPotential_sub (f := fun t => d.source (y+h) t-d.source y t)
      ((d.source_continuous (y+h)).sub (d.source_continuous y))
      (complexLinearSource_continuous d.B_continuous (d.source_continuous y) h) r.property,
      complexEvenPotential_sub (d.source_continuous (y+h)) (d.source_continuous y) r.property]
  rw [←sub_div,←sub_div,←he,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (globalLogWeight_pos d.B r.property)]
  apply (div_le_iff₀ (globalLogWeight_pos d.B r.property)).mpr
  have hp := complexEvenPotential_log_bound (d.sourceRemainder_continuous y h) hRi r.property
  have hh := hp.trans ((mul_le_mul_of_nonneg_left hm (radialLogWeight_pos r.property).le).trans
    (mul_le_mul_of_nonneg_right (globalLogWeight_comparable d.B_nonneg d.B_integrable r.property).1
      (mul_nonneg hC (sq_nonneg ‖h‖))))
  simpa only [mul_comm (globalLogWeight d.B r)] using hh

/-- The nonlinear potential is genuinely complex Fréchet differentiable
at every point of its open ball. The derivative follows from the proved
Banach-norm remainder estimate, rather than being supplied as a premise. -/
theorem potential_hasFDerivAt (d : ComplexPotentialData) {y : LogProfileSpace}
    (hy : ‖y‖ < d.radius) : HasFDerivAt d.potential (d.derivativeCandidate y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  let C := ∫ r in Ioi 0,radialSourceWeight r*(globalLogWeight d.B r)^2*
    Real.exp (d.base r+d.radius*globalLogWeight d.B r)
  have hlim : Tendsto (fun h : LogProfileSpace => C*‖h‖) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun h : LogProfileSpace => C*‖h‖) := continuous_const.mul continuous_norm
    simpa only [norm_zero,mul_zero] using hc.tendsto (0:LogProfileSpace)
  have hsum : Tendsto (fun h : LogProfileSpace => ‖y‖+‖h‖) (𝓝 0) (𝓝 ‖y‖) := by
    have hc : Continuous (fun h : LogProfileSpace => ‖y‖+‖h‖) := continuous_const.add continuous_norm
    simpa only [norm_zero,add_zero] using hc.tendsto (0:LogProfileSpace)
  filter_upwards [hlim.eventually (Iio_mem_nhds hc),hsum.eventually (Iio_mem_nhds hy)] with h hh hsmall
  apply (d.potential_quadratic_remainder y h hsmall).trans
  change C*‖h‖^2 ≤ c*‖h‖
  calc
    _ = (C*‖h‖)*‖h‖ := by ring
    _ ≤ c*‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

end ComplexPotentialData
end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.sourceRemainder_integrable
#print axioms RadialShooting.ComplexPotentialData.potential_quadratic_remainder
#print axioms RadialShooting.ComplexPotentialData.potential_hasFDerivAt
