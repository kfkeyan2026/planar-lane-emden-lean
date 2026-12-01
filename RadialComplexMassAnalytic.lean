import RadialComplexBranchIdentification
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem complex_radial_integrable {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*‖f r‖) (Ioi 0)) :
    IntegrableOn (fun r : ℝ => (r:ℂ)*f r) (Ioi 0) := by
  have hc : ContinuousOn (fun r : ℝ => (r:ℂ)*f r) (Ioi 0) :=
    ((Complex.continuous_ofReal.comp_continuousOn continuousOn_id).mul hf).mono Ioi_subset_Ici_self
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg (r*Real.log r))) (norm_nonneg _)

def ComplexPotentialData.mass (d : ComplexPotentialData) (y : LogProfileSpace) : ℂ :=
  ∫ r : ℝ in Ioi 0,(r:ℂ)*d.source y r

theorem ComplexPotentialData.mass_integrable (d : ComplexPotentialData) {y : LogProfileSpace}
    (hy : ‖y‖≤d.radius) : IntegrableOn (fun r : ℝ => (r:ℂ)*d.source y r) (Ioi 0) :=
  complex_radial_integrable (d.source_continuous y) (d.source_integrable hy)

theorem ComplexPotentialData.mass_integrand_hasDerivAt (d : ComplexPotentialData)
    {φ : ℂ → LogProfileSpace} {z : ℂ} (hφ : DifferentiableAt ℂ φ z) (r : ℝ) :
    HasDerivAt (fun x => (r:ℂ)*d.source (φ x) r)
      ((r:ℂ)*d.source (φ z) r*(globalLogWeight d.B r:ℂ)*profileExtend (deriv φ z) r) z := by
  have he := (BoundedContinuousFunction.evalCLM ℂ ⟨max r 0,le_max_right r 0⟩).hasFDerivAt.comp_hasDerivAt
    z hφ.hasDerivAt
  have hd := (((he.const_mul (globalLogWeight d.B r:ℂ)).const_add (d.base r:ℂ)).cexp).const_mul (r:ℂ)
  convert! hd using 1
  dsimp [source,profileExtend,BoundedContinuousFunction.evalCLM]
  ring

theorem ComplexPotentialData.mass_derivative_density_bound (d : ComplexPotentialData)
    {y h : LogProfileSpace} (hy : ‖y‖≤d.radius) {D : ℝ} (hD : ‖h‖≤D)
    {r : ℝ} (hr : 0≤r) :
    ‖(r:ℂ)*d.source y r*(globalLogWeight d.B r:ℂ)*profileExtend h r‖ ≤
      (radialSourceWeight r*globalLogWeight d.B r*Real.exp (d.base r+d.radius*globalLogWeight d.B r))*D := by
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,
    abs_of_pos (globalLogWeight_pos d.B hr)]
  have hw : r≤radialSourceWeight r := le_add_of_nonneg_right (abs_nonneg _)
  have hh := (profileExtend_norm h r).trans hD
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul hw (d.source_norm_bound hy hr) (norm_nonneg _) (radialSourceWeight_nonneg hr))
      (globalLogWeight_pos d.B hr).le) hh (norm_nonneg _)
      (mul_nonneg (mul_nonneg (radialSourceWeight_nonneg hr) (Real.exp_pos _).le)
        (globalLogWeight_pos d.B hr).le)
  convert! h1 using 1
  ring

/-- The genuine radial integral of the complex exponential is analytic
along every local analytic profile branch through zero. Integrability and
the differentiated majorant follow from the actual weighted moments. -/
theorem ComplexPotentialData.mass_analytic_along (d : ComplexPotentialData)
    {φ : ℂ → LogProfileSpace} (hφ : AnalyticAt ℂ φ 0) (hzero : φ 0=0) :
    AnalyticAt ℂ (fun z => d.mass (φ z)) 0 := by
  let D : ℝ := ‖deriv φ 0‖+1
  have hdcont : ContinuousAt (deriv φ) 0 :=
    ((hφ.contDiffAt (n := 2)).derivWithin (m := 0) (by norm_num)).continuousAt
  have hsize : ∀ᶠ z in 𝓝 (0:ℂ), ‖φ z‖<d.radius := by
    have hh := hφ.continuousAt.norm.eventually (Iio_mem_nhds
      (show ‖φ 0‖<d.radius by simpa only [hzero,norm_zero] using d.radius_pos))
    exact hh
  have hdsize : ∀ᶠ z in 𝓝 (0:ℂ), ‖deriv φ z‖<D :=
    hdcont.norm.eventually (Iio_mem_nhds (by dsimp [D]; linarith))
  obtain ⟨U,hU,hUo,h0U⟩ := eventually_nhds_iff.mp ((hφ.eventually_analyticAt.and hsize).and hdsize)
  have hdiff : DifferentiableOn ℂ (fun z => d.mass (φ z)) U := by
    intro z hz
    have hcalc := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0:ℝ)))
      (F := fun x r => (r:ℂ)*d.source (φ x) r)
      (F' := fun x r => (r:ℂ)*d.source (φ x) r*(globalLogWeight d.B r:ℂ)*profileExtend (deriv φ x) r)
      (bound := fun r => (radialSourceWeight r*globalLogWeight d.B r*
        Real.exp (d.base r+d.radius*globalLogWeight d.B r))*D)
      (hUo.mem_nhds hz) ?_ (d.mass_integrable (hU z hz).1.2.le) ?_ ?_ ?_ ?_
    · exact hcalc.2.differentiableAt.differentiableWithinAt
    · apply Filter.Eventually.of_forall
      intro x
      exact (((Complex.continuous_ofReal.comp_continuousOn continuousOn_id).mul
        (d.source_continuous (φ x))).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · have hc : ContinuousOn
          (fun r : ℝ => (r:ℂ)*d.source (φ z) r*(globalLogWeight d.B r:ℂ)*profileExtend (deriv φ z) r) (Ici 0) :=
        (((Complex.continuous_ofReal.comp_continuousOn continuousOn_id).mul
          (d.source_continuous (φ z))).mul
          (Complex.continuous_ofReal.comp_continuousOn (globalLogWeight_continuousOn d.B_continuous))).mul
          (profileExtend_continuous (deriv φ z)).continuousOn
      exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro x hx
      exact d.mass_derivative_density_bound (hU x hx).1.2.le (hU x hx).2.le hr.le
    · simpa only [pow_one] using (d.moments 1).mul_const D
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      intro x hx
      exact d.mass_integrand_hasDerivAt (hU x hx).1.1.differentiableAt r
  exact hdiff.analyticAt (hUo.mem_nhds h0U)

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.mass_analytic_along
