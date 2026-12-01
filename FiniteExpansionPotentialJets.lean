import FiniteExpansionProfileJets
import FiniteExpansionSquaredEnvelope
import FiniteExpansionWeakMultilinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

def squaredPotentialIntegrand (d : ComplexPotentialData) (p : SquaredProfileParameter)
    (r : Ioi (0:ℝ)) : LogProfileSpace := d.squaredSource p r • d.positiveKernel r

def squaredPotentialIntegrandJet (d : ComplexPotentialData) (n : ℕ)
    (p : SquaredProfileParameter) (r : Ioi (0:ℝ)) :
    SquaredProfileParameter [×n]→L[ℝ] LogProfileSpace :=
  (iteratedFDeriv ℝ n (fun q => d.squaredSource q r) p).smulRight (d.positiveKernel r)

theorem squaredPotentialIntegrandJet_eq (d : ComplexPotentialData) (n : ℕ)
    {p : SquaredProfileParameter} (hp : (n:ℝ)*p.1^2 < 1) (r : Ioi (0:ℝ)) :
    iteratedFDeriv ℝ n (fun q => d.squaredPotentialIntegrand q r) p =
      d.squaredPotentialIntegrandJet n p r := by
  change iteratedFDeriv ℝ n (fun q => d.squaredSource q r • d.positiveKernel r) p = _
  rw [iteratedFDeriv_smul_const_apply
    (d.squaredSource_parameter_contDiffAt n r hp)]
  ext h
  rfl

theorem squaredPotentialIntegrandJet_norm (d : ComplexPotentialData) (n : ℕ)
    {p : SquaredProfileParameter} (hp : (n:ℝ)*p.1^2 < 1) (r : Ioi (0:ℝ)) :
    ‖d.squaredPotentialIntegrandJet n p r‖ ≤ radialSourceWeight r *
      (‖iteratedFDeriv ℝ n RadialPower.squaredParameterSource (p.1,d.powerArgument p.2 r)‖*
        (globalLogWeight d.B r)^n) := by
  rw [squaredPotentialIntegrandJet,ContinuousMultilinearMap.norm_smulRight]
  have h := mul_le_mul (d.squaredSource_iteratedFDeriv_norm n r.property.le hp)
    (d.positiveKernel_norm r) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (pow_nonneg (globalLogWeight_pos d.B r.property.le).le n))
  simpa only [mul_comm] using h

theorem squaredPotentialIntegrandJet_direction_continuous (d : ComplexPotentialData) (n : ℕ)
    {p : SquaredProfileParameter} (hp : (n:ℝ)*p.1^2 < 1)
    (h : Fin n → SquaredProfileParameter) :
    Continuous (fun r : Ioi (0:ℝ) => d.squaredPotentialIntegrandJet n p r h) := by
  exact ((d.squaredSource_directionalJet_continuousOn n hp h).comp_continuous
    continuous_subtype_val (fun r => (show 0 < (r:ℝ) from r.property).le)).smul d.positiveKernel_continuous

theorem squaredPotentialIntegrandJet_direction_integrable (d : ComplexPotentialData) (n : ℕ)
    {p : SquaredProfileParameter} (hp : (n:ℝ)*p.1^2 < 1)
    {G : ℝ → ℝ} (hG : IntegrableOn (fun r => radialSourceWeight r*G r) (Ioi 0))
    (hb : ∀ r > 0,
      ‖iteratedFDeriv ℝ n RadialPower.squaredParameterSource (p.1,d.powerArgument p.2 r)‖*
        (globalLogWeight d.B r)^n ≤ G r) (h : Fin n → SquaredProfileParameter) :
    Integrable (fun r : Ioi (0:ℝ) => d.squaredPotentialIntegrandJet n p r h)
      positiveRadiusMeasure := by
  have hi : Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r*G r)
      positiveRadiusMeasure := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hG
  apply (hi.mul_const (∏ i, ‖h i‖)).mono'
    (d.squaredPotentialIntegrandJet_direction_continuous n hp h).aestronglyMeasurable
  apply Eventually.of_forall
  intro r
  exact (d.squaredPotentialIntegrandJet n p r).le_opNorm h |>.trans
    (mul_le_mul_of_nonneg_right ((d.squaredPotentialIntegrandJet_norm n hp r).trans
      (mul_le_mul_of_nonneg_left (hb r r.property) (radialSourceWeight_nonneg r.property.le)))
        (Finset.prod_nonneg (fun i _ => norm_nonneg (h i))))

theorem squaredPotential_integral_real (d : ComplexPotentialData) (p : SquaredProfileParameter) :
    d.squaredPotential p = ∫ r, d.squaredPotentialIntegrand p r ∂positiveRadiusMeasure := by
  unfold squaredPotential banachPotential squaredPotentialIntegrand
  congr 1

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredPotentialIntegrandJet_eq
#print axioms RadialShooting.ComplexPotentialData.squaredPotentialIntegrandJet_direction_integrable
#print axioms RadialShooting.ComplexPotentialData.squaredPotential_integral_real
