import FiniteExpansionObservableCurveJets
import FiniteExpansionMomentTaylor
import FiniteExpansionCoefficientIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem squaredObservable_half_second_deriv (d : ComplexPotentialData)
    (k : Ioi (0:ℝ) → E) (hk : Continuous k)
    (hknorm : ∀ r, ‖k r‖ ≤ radialSourceWeight r)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {γ : ℝ → SquaredProfileParameter} (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0=0)
    {Z : ℝ → ℝ}
    (hZ : ∀ r > 0, (1/2:ℝ)*iteratedDeriv 2 (fun t => d.squaredSource (γ t) r) 0=Z r) :
    Integrable (fun r : Ioi (0:ℝ) => Z r • k r) positiveRadiusMeasure ∧
    (1/2:ℝ) • iteratedDeriv 2 (fun t => d.squaredObservable k (γ t)) 0=
      ∫ r : Ioi (0:ℝ), Z r • k r ∂positiveRadiusMeasure := by
  have hh := d.squaredObservable_curve_iteratedDeriv 2 k hk hknorm hK hbase hη₀ hupper hγ hγ0 (n := 2) le_rfl
  have he (r : Ioi (0:ℝ)) :
      (1/2:ℝ) • iteratedDeriv 2 (fun t => d.squaredSource (γ t) r • k r) 0=Z r • k r := by
    have hc : ContDiffAt ℝ 2 (fun t => d.squaredSource (γ t) r) 0 := by
      have hs : ContDiffAt ℝ 2 (fun p => d.squaredSource p r) (γ 0) := by
        rw [hγ0]
        exact d.squaredSource_parameter_contDiffAt 2 r (by norm_num)
      exact hs.comp 0 hγ
    rw [iteratedDeriv_smul_const hc,←mul_smul,hZ r r.property]
  constructor
  · exact (hh.1.smul (1/2:ℝ)).congr (Eventually.of_forall he)
  · rw [hh.2,←integral_smul]
    exact integral_congr_ae (Eventually.of_forall he)

theorem squaredMoments_half_second_deriv (d : ComplexPotentialData)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {γ : ℝ → SquaredProfileParameter} (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0=0)
    {Z : ℝ → ℝ}
    (hZ : ∀ r > 0, (1/2:ℝ)*iteratedDeriv 2 (fun t => d.squaredSource (γ t) r) 0=Z r) :
    (1/2:ℝ)*iteratedDeriv 2 (fun t => d.squaredMass (γ t)) 0=∫ r in Ioi 0,r*Z r ∧
    (1/2:ℝ)*iteratedDeriv 2 (fun t => d.squaredLogMoment (γ t)) 0=∫ r in Ioi 0,r*Real.log r*Z r := by
  have hm := d.squaredObservable_half_second_deriv (fun r => (r:ℝ)) continuous_subtype_val
    (fun r => by rw [Real.norm_eq_abs,abs_of_pos r.property]; exact radialSourceWeight_ge_self)
    hK hbase hη₀ hupper hγ hγ0 hZ
  have hl := d.squaredObservable_half_second_deriv (fun r => (r:ℝ)*Real.log r)
    (continuous_subtype_val.mul (continuous_subtype_val.log (fun r => r.property.ne')))
    (fun r => by rw [Real.norm_eq_abs]; exact le_add_of_nonneg_left r.property.le)
    hK hbase hη₀ hupper hγ hγ0 hZ
  constructor
  · change (1/2:ℝ) • iteratedDeriv 2 (fun t => d.squaredObservable (fun r => (r:ℝ)) (γ t)) 0=_
    rw [hm.2]
    unfold positiveRadiusMeasure
    simpa only [smul_eq_mul,mul_comm] using
      (integral_subtype_comap (μ := volume) measurableSet_Ioi (fun r : ℝ => r*Z r))
  · change (1/2:ℝ) • iteratedDeriv 2 (fun t => d.squaredObservable (fun r => (r:ℝ)*Real.log r) (γ t)) 0=_
    rw [hl.2]
    unfold positiveRadiusMeasure
    simpa only [smul_eq_mul,mul_comm] using
      (integral_subtype_comap (μ := volume) measurableSet_Ioi (fun r : ℝ => r*Real.log r*Z r))

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredObservable_half_second_deriv
#print axioms RadialShooting.ComplexPotentialData.squaredMoments_half_second_deriv
