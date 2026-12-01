import FiniteExpansionObservableSmooth
import FiniteExpansionFinitePotential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

def squaredMass (d : ComplexPotentialData) (p : SquaredProfileParameter) : ℝ :=
  d.squaredObservable (fun r => (r:ℝ)) p

def squaredLogMoment (d : ComplexPotentialData) (p : SquaredProfileParameter) : ℝ :=
  d.squaredObservable (fun r => (r:ℝ)*Real.log r) p

theorem squaredMass_eq_integral (d : ComplexPotentialData) (p : SquaredProfileParameter) :
    d.squaredMass p=∫ r in Ioi 0, r*d.squaredSource p r := by
  unfold squaredMass squaredObservable positiveRadiusMeasure
  simpa only [smul_eq_mul,mul_comm] using
    (integral_subtype_comap (μ := volume) measurableSet_Ioi
      (fun r : ℝ => r*d.squaredSource p r))

theorem squaredLogMoment_eq_integral (d : ComplexPotentialData) (p : SquaredProfileParameter) :
    d.squaredLogMoment p=∫ r in Ioi 0, r*Real.log r*d.squaredSource p r := by
  unfold squaredLogMoment squaredObservable positiveRadiusMeasure
  simpa only [smul_eq_mul,mul_comm] using
    (integral_subtype_comap (μ := volume) measurableSet_Ioi
      (fun r : ℝ => r*Real.log r*d.squaredSource p r))

theorem squaredMoments_contDiffAt_zero (d : ComplexPotentialData) (N : ℕ)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀) :
    ContDiffAt ℝ N d.squaredMass 0 ∧ ContDiffAt ℝ N d.squaredLogMoment 0 := by
  constructor
  · apply d.squaredObservable_contDiffAt_zero N _ continuous_subtype_val _ hK hbase hη₀ hupper
    intro r
    rw [Real.norm_eq_abs,abs_of_pos r.property]
    exact radialSourceWeight_ge_self
  · apply d.squaredObservable_contDiffAt_zero N _ _ _ hK hbase hη₀ hupper
    · exact continuous_subtype_val.mul (continuous_subtype_val.log (fun r => r.property.ne'))
    · intro r
      rw [Real.norm_eq_abs]
      exact le_add_of_nonneg_left r.property.le

theorem squaredMoments_of_power_profile (d : ComplexPotentialData)
    {p t : ℝ} (hp : 0 < p) (ht : t^2=1/p)
    (f : ℝ → ℝ) (y : LogProfileSpace)
    (hy : ∀ r : Ici (0:ℝ), y r=((f r-d.base r:ℝ):ℂ)/(globalLogWeight d.B r:ℂ)) :
    d.squaredMass (t,y)=∫ r in Ioi 0, r*RadialPower.powerSource p (f r) ∧
    d.squaredLogMoment (t,y)=∫ r in Ioi 0, r*Real.log r*RadialPower.powerSource p (f r) := by
  have he (r : ℝ) (hr : 0 < r) : d.squaredSource (t,y) r=RadialPower.powerSource p (f r) := by
    rw [squaredSource,ht,d.powerArgument_of_weighted_difference f y hy hr.le,
      RadialPower.parameterPower_inverse_eq_source hp]
  rw [d.squaredMass_eq_integral,d.squaredLogMoment_eq_integral]
  constructor
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [he r hr]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [he r hr]

end RadialShooting.ComplexPotentialData

namespace RadialShooting

theorem Solution.actual_squaredMoments_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) :
    ContDiffAt ℝ N (sol.complexPotentialDataU hs).squaredMass 0 ∧
    ContDiffAt ℝ N (sol.complexPotentialDataU hs).squaredLogMoment 0 ∧
    ContDiffAt ℝ N (sol.complexPotentialDataV hs).squaredMass 0 ∧
    ContDiffAt ℝ N (sol.complexPotentialDataV hs).squaredLogMoment 0 := by
  obtain ⟨K,η₀,C₀,hK,hη₀,hU,hV,hupperU,hupperV⟩ := sol.actual_squaredPotential_jet_envelope_data hs
  have hu := (sol.complexPotentialDataU hs).squaredMoments_contDiffAt_zero N hK hU hη₀ hupperU
  have hv := (sol.complexPotentialDataV hs).squaredMoments_contDiffAt_zero N hK hV hη₀ hupperV
  exact ⟨hu.1,hu.2,hv.1,hv.2⟩

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.squaredMoments_contDiffAt_zero
#print axioms RadialShooting.ComplexPotentialData.squaredMoments_of_power_profile
#print axioms RadialShooting.Solution.actual_squaredMoments_contDiffAt
