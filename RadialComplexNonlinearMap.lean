import RadialActualComplexWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- Analytic estimates for an actual base profile. No differentiability
of the nonlinear operator or of a shooting family is included as data. -/
structure ComplexPotentialData where
  B : ℝ → ℝ
  base : ℝ → ℝ
  radius : ℝ
  B_continuous : ContinuousOn B (Ici 0)
  B_nonneg : ∀ r ≥ 0, 0 ≤ B r
  B_integrable : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0)
  base_continuous : ContinuousOn base (Ici 0)
  radius_pos : 0 < radius
  moments : ∀ n : ℕ, IntegrableOn (fun r => radialSourceWeight r*(globalLogWeight B r)^n*
    Real.exp (base r+radius*globalLogWeight B r)) (Ioi 0)

def Solution.complexPotentialDataU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ComplexPotentialData where
  B := sol.sourceMajorant
  base := sol.u
  radius := (sol.global_weight_exponential_moments hs).choose
  B_continuous := sol.sourceMajorant_continuous
  B_nonneg := fun r _ => sol.sourceMajorant_nonneg r
  B_integrable := sol.sourceMajorant_integrable hs
  base_continuous := sol.equation_u.continuous
  radius_pos := (sol.global_weight_exponential_moments hs).choose_spec.1
  moments := fun n => ((sol.global_weight_exponential_moments hs).choose_spec.2 n).1

def Solution.complexPotentialDataV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ComplexPotentialData where
  B := sol.sourceMajorant
  base := sol.v
  radius := (sol.global_weight_exponential_moments hs).choose
  B_continuous := sol.sourceMajorant_continuous
  B_nonneg := fun r _ => sol.sourceMajorant_nonneg r
  B_integrable := sol.sourceMajorant_integrable hs
  base_continuous := sol.equation_v.continuous
  radius_pos := (sol.global_weight_exponential_moments hs).choose_spec.1
  moments := fun n => ((sol.global_weight_exponential_moments hs).choose_spec.2 n).2

namespace ComplexPotentialData

def source (d : ComplexPotentialData) (y : LogProfileSpace) (r : ℝ) : ℂ :=
  Complex.exp ((d.base r : ℂ)+(globalLogWeight d.B r : ℂ)*profileExtend y r)

theorem source_continuous (d : ComplexPotentialData) (y : LogProfileSpace) :
    ContinuousOn (d.source y) (Ici 0) :=
  Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn d.base_continuous).add
      ((Complex.continuous_ofReal.comp_continuousOn (globalLogWeight_continuousOn d.B_continuous)).mul
        (profileExtend_continuous y).continuousOn))

theorem source_norm_bound (d : ComplexPotentialData) {y : LogProfileSpace} (hy : ‖y‖ ≤ d.radius)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖d.source y r‖ ≤ Real.exp (d.base r+d.radius*globalLogWeight d.B r) := by
  rw [source,Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hp := ((Complex.re_le_norm (profileExtend y r)).trans (profileExtend_norm y r)).trans hy
  nlinarith [mul_le_mul_of_nonneg_left hp (globalLogWeight_pos d.B hr).le]

theorem source_moment_integrable (d : ComplexPotentialData) {y : LogProfileSpace}
    (hy : ‖y‖ ≤ d.radius) (n : ℕ) :
    IntegrableOn (fun r => radialSourceWeight r*(globalLogWeight d.B r)^n*‖d.source y r‖) (Ioi 0) := by
  have hc : ContinuousOn
      (fun r => radialSourceWeight r*(globalLogWeight d.B r)^n*‖d.source y r‖) (Ioi 0) :=
    ((radialSourceWeight_continuous.continuousOn.mul ((globalLogWeight_continuousOn d.B_continuous).pow n)).mul
      (d.source_continuous y).norm).mono Ioi_subset_Ici_self
  apply (d.moments n).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp := mul_nonneg (radialSourceWeight_nonneg hr.le)
    (pow_nonneg (globalLogWeight_pos d.B hr.le).le n)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (d.source_norm_bound hy hr.le) hp

theorem source_integrable (d : ComplexPotentialData) {y : LogProfileSpace} (hy : ‖y‖ ≤ d.radius) :
    IntegrableOn (fun r => radialSourceWeight r*‖d.source y r‖) (Ioi 0) := by
  simpa only [pow_zero,mul_one] using d.source_moment_integrable hy 0

theorem source_linear_integrable (d : ComplexPotentialData) {y : LogProfileSpace} (hy : ‖y‖ ≤ d.radius) :
    IntegrableOn (fun r => radialSourceWeight r*‖d.source y r‖*globalLogWeight d.B r) (Ioi 0) := by
  apply (d.source_moment_integrable hy 1).congr_fun _ measurableSet_Ioi
  intro r _
  simp only [pow_one]
  ring

/-- An actual map on the ambient Banach space, agreeing with the nonlinear
Volterra operator throughout the open ball around the zero profile. -/
def potential (d : ComplexPotentialData) (y : LogProfileSpace) : LogProfileSpace :=
  if hy : ‖y‖ < d.radius then
    complexPotentialBCF d.B (d.source y) d.B_continuous d.B_nonneg d.B_integrable
      (d.source_continuous y) (d.source_integrable hy.le)
  else 0

/-- The continuous linear candidate is built from the actual exponential
coefficient; its equality to the derivative is proved separately. -/
def derivativeCandidate (d : ComplexPotentialData) (y : LogProfileSpace) :
    LogProfileSpace →L[ℂ] LogProfileSpace :=
  if hy : ‖y‖ < d.radius then
    complexVolterraCLM d.B (d.source y) d.B_continuous d.B_nonneg d.B_integrable
      (d.source_continuous y) (d.source_linear_integrable hy.le)
  else 0

theorem potential_apply (d : ComplexPotentialData) {y : LogProfileSpace}
    (hy : ‖y‖ < d.radius) (r : Ici (0:ℝ)) :
    d.potential y r = complexEvenPotential (d.source y) r/(globalLogWeight d.B r : ℂ) := by
  simp only [potential,dif_pos hy]
  rfl

theorem derivativeCandidate_apply (d : ComplexPotentialData) {y : LogProfileSpace}
    (hy : ‖y‖ < d.radius) (h : LogProfileSpace) (r : Ici (0:ℝ)) :
    d.derivativeCandidate y h r =
      complexEvenPotential (complexLinearSource d.B (d.source y) h) r/(globalLogWeight d.B r : ℂ) := by
  simp only [derivativeCandidate,dif_pos hy,complexVolterraCLM_apply]

end ComplexPotentialData
end RadialShooting

#print axioms RadialShooting.Solution.complexPotentialDataU
#print axioms RadialShooting.Solution.complexPotentialDataV
#print axioms RadialShooting.ComplexPotentialData.source_moment_integrable
#print axioms RadialShooting.ComplexPotentialData.potential
#print axioms RadialShooting.ComplexPotentialData.derivativeCandidate
