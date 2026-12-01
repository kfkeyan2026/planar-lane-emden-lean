import FiniteExpansionBanachPotential
import FiniteExpansionSquaredSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

abbrev SquaredProfileParameter := ℝ × LogProfileSpace

def powerArgument (d : ComplexPotentialData) (y : LogProfileSpace) (r : ℝ) : ℝ :=
  d.base r+globalLogWeight d.B r*(profileExtend y r).re

def squaredSource (d : ComplexPotentialData) (p : SquaredProfileParameter) (r : ℝ) : ℝ :=
  RadialPower.parameterPower (p.1^2) (d.powerArgument p.2 r)

def squaredPotential (d : ComplexPotentialData) (p : SquaredProfileParameter) : LogProfileSpace :=
  d.banachPotential (fun r => (d.squaredSource p r:ℂ))

theorem powerArgument_continuousOn (d : ComplexPotentialData) (y : LogProfileSpace) :
    ContinuousOn (d.powerArgument y) (Ici 0) :=
  d.base_continuous.add ((globalLogWeight_continuousOn d.B_continuous).mul
    (Complex.continuous_re.comp (profileExtend_continuous y)).continuousOn)

theorem squaredSource_continuousOn (d : ComplexPotentialData) (p : SquaredProfileParameter) :
    ContinuousOn (d.squaredSource p) (Ici 0) := by
  have hc : Continuous (fun z : ℝ => RadialPower.parameterPower (p.1^2) z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (RadialPower.parameterPower_contDiffAt_nonnegative_composition 0
      contDiffAt_const contDiffAt_id (fun _ => sq_nonneg p.1) (by norm_num)).continuousAt
  exact hc.comp_continuousOn (d.powerArgument_continuousOn p.2)

theorem squaredSource_parameter_contDiffAt (d : ComplexPotentialData) (N : ℕ) (r : ℝ)
    {p : SquaredProfileParameter} (hp : (N:ℝ)*p.1^2 < 1) :
    ContDiffAt ℝ N (fun q => d.squaredSource q r) p := by
  let ev : LogProfileSpace →L[ℝ] ℝ := Complex.reCLM.comp
    (BoundedContinuousFunction.evalCLM ℝ ⟨max r 0,le_max_right r 0⟩)
  have he : ContDiffAt ℝ N (fun q : SquaredProfileParameter => (profileExtend q.2 r).re) p :=
    (ev.comp (ContinuousLinearMap.snd ℝ ℝ LogProfileSpace)).contDiff.contDiffAt
  exact RadialPower.parameterPower_square_contDiffAt N contDiffAt_fst
    (contDiffAt_const.add (contDiffAt_const.mul he)) hp

theorem squaredSource_bound (d : ComplexPotentialData) {p : SquaredProfileParameter}
    (hp : ‖p.2‖ ≤ d.radius) {r : ℝ} (hr : 0 ≤ r) :
    |d.squaredSource p r| ≤ Real.exp (d.base r+d.radius*globalLogWeight d.B r) := by
  unfold squaredSource
  rw [abs_of_nonneg (RadialPower.parameterPower_nonneg _ _)]
  apply (RadialPower.parameterPower_le_exp (sq_nonneg p.1) _).trans
  apply Real.exp_le_exp.mpr
  have hh := ((Complex.re_le_norm (profileExtend p.2 r)).trans
    (profileExtend_norm p.2 r)).trans hp
  dsimp [powerArgument]
  nlinarith [mul_le_mul_of_nonneg_left hh (globalLogWeight_pos d.B hr).le]

theorem squaredSource_integrable (d : ComplexPotentialData) {p : SquaredProfileParameter}
    (hp : ‖p.2‖ ≤ d.radius) :
    IntegrableOn (fun r => radialSourceWeight r*‖(d.squaredSource p r:ℂ)‖) (Ioi 0) := by
  have hc : ContinuousOn (fun r => radialSourceWeight r*‖(d.squaredSource p r:ℂ)‖) (Ioi 0) :=
    (radialSourceWeight_continuous.continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (d.squaredSource_continuousOn p)).norm).mono
        Ioi_subset_Ici_self
  have hi : IntegrableOn (fun r => radialSourceWeight r*
      Real.exp (d.base r+d.radius*globalLogWeight d.B r)) (Ioi 0) := by
    simpa only [pow_zero,mul_one] using d.moments 0
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (radialSourceWeight_nonneg hr.le) (norm_nonneg _)),
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (d.squaredSource_bound hp hr.le) (radialSourceWeight_nonneg hr.le)

theorem squaredPotential_apply (d : ComplexPotentialData) {p : SquaredProfileParameter}
    (hp : ‖p.2‖ ≤ d.radius) (r : Ici (0:ℝ)) :
    d.squaredPotential p r=complexEvenPotential (fun t => (d.squaredSource p t:ℂ)) r/
      (globalLogWeight d.B r:ℂ) :=
  d.banachPotential_apply
    (Complex.continuous_ofReal.comp_continuousOn (d.squaredSource_continuousOn p))
    (d.squaredSource_integrable hp) r

theorem squaredPotential_even (d : ComplexPotentialData) (p : SquaredProfileParameter) :
    d.squaredPotential (-p.1,p.2)=d.squaredPotential p := by
  unfold squaredPotential
  congr 1
  funext r
  simp only [squaredSource,neg_sq]

theorem squaredPotential_continuousAt (d : ComplexPotentialData) {p : SquaredProfileParameter}
    (hp : ‖p.2‖ < d.radius) : ContinuousAt d.squaredPotential p := by
  let F : SquaredProfileParameter → Ioi (0:ℝ) → LogProfileSpace :=
    fun q t => (d.squaredSource q t:ℂ) • d.positiveKernel t
  let G : Ioi (0:ℝ) → ℝ := fun t => radialSourceWeight t*
    Real.exp (d.base t+d.radius*globalLogWeight d.B t)
  have hG : Integrable G positiveRadiusMeasure := by
    have hGi : IntegrableOn (fun t => radialSourceWeight t*
        Real.exp (d.base t+d.radius*globalLogWeight d.B t)) (Ioi 0) := by
      simpa only [pow_zero,mul_one] using d.moments 0
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hGi
  have hF : ∀ q, AEStronglyMeasurable (F q) positiveRadiusMeasure := by
    intro q
    apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp
      ((d.squaredSource_continuousOn q).comp_continuous continuous_subtype_val
        (fun t => (show 0 < (t:ℝ) from t.property).le))).smul d.positiveKernel_continuous
  have hnear : ∀ᶠ q : SquaredProfileParameter in 𝓝 p, ‖q.2‖ < d.radius :=
    (continuous_snd.norm.continuousAt).eventually (Iio_mem_nhds hp)
  have hb : ∀ᶠ q in 𝓝 p, ∀ᵐ t ∂positiveRadiusMeasure, ‖F q t‖ ≤ G t := by
    filter_upwards [hnear] with q hq
    apply Eventually.of_forall
    intro t
    change ‖(d.squaredSource q t:ℂ) • d.positiveKernel t‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have hh := mul_le_mul (d.squaredSource_bound hq.le t.property.le)
      (d.positiveKernel_norm t) (norm_nonneg _) (Real.exp_pos _).le
    simpa only [G,mul_comm] using hh
  apply continuousAt_of_dominated (Eventually.of_forall hF) hb hG
  apply Eventually.of_forall
  intro t
  have hc := (d.squaredSource_parameter_contDiffAt 0 t (p := p) (by norm_num)).continuousAt
  exact (Complex.continuous_ofReal.continuousAt.comp hc).smul continuousAt_const

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredSource_parameter_contDiffAt
#print axioms RadialShooting.ComplexPotentialData.squaredSource_integrable
#print axioms RadialShooting.ComplexPotentialData.squaredPotential_apply
#print axioms RadialShooting.ComplexPotentialData.squaredPotential_continuousAt
