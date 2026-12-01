import RadialForcedLinearProfiles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem ComplexPotentialData.base_moment_integrable (d : ComplexPotentialData) (n : ℕ) :
    IntegrableOn (fun r => radialSourceWeight r*(globalLogWeight d.B r)^n*
      Real.exp (d.base r)) (Ioi 0) := by
  have hi := d.source_moment_integrable (y := 0) (by
    simpa only [norm_zero] using d.radius_pos.le) n
  simpa [ComplexPotentialData.source,profileExtend,Complex.norm_exp] using hi

theorem evenPotential_log_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    {r : ℝ} (hr : 0 ≤ r) :
    |evenPotential f r| ≤ radialLogWeight r*(∫ t in Ioi 0,radialSourceWeight t*|f t|) := by
  have hc := Complex.continuous_ofReal.comp_continuousOn hf
  have hci : IntegrableOn (fun r => radialSourceWeight r*‖(f r:ℂ)‖) (Ioi 0) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hi
  have hh := complexEvenPotential_log_bound (f := fun t => (f t:ℂ)) hc hci hr
  simpa only [complexEvenPotential_ofReal,Complex.norm_real,Real.norm_eq_abs] using hh

theorem Solution.profile_logarithmic_bound {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 0, |sol.u r|+|sol.v r|≤C*radialLogWeight r := by
  have hUi : IntegrableOn (fun r => radialSourceWeight r*|Real.exp (sol.u r)|) (Ioi 0) := by
    simpa only [pow_zero,mul_one,abs_of_pos (Real.exp_pos _),Solution.complexPotentialDataU] using
      (sol.complexPotentialDataU hs).base_moment_integrable 0
  have hVi : IntegrableOn (fun r => radialSourceWeight r*|Real.exp (sol.v r)|) (Ioi 0) := by
    simpa only [pow_zero,mul_one,abs_of_pos (Real.exp_pos _),Solution.complexPotentialDataV] using
      (sol.complexPotentialDataV hs).base_moment_integrable 0
  let IU := ∫ r in Ioi 0,radialSourceWeight r*|Real.exp (sol.u r)|
  let IV := ∫ r in Ioi 0,radialSourceWeight r*|Real.exp (sol.v r)|
  have hIU : 0 ≤ IU := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (radialSourceWeight_nonneg hr.le) (abs_nonneg _))
  have hIV : 0 ≤ IV := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (radialSourceWeight_nonneg hr.le) (abs_nonneg _))
  refine ⟨1+|s|+IU+IV,by positivity,?_⟩
  intro r hr
  have hU := evenPotential_log_bound
    (Real.continuous_exp.comp_continuousOn sol.equation_u.continuous) hUi hr
  have hV := evenPotential_log_bound
    (Real.continuous_exp.comp_continuousOn sol.equation_v.continuous) hVi hr
  have hu : sol.u r=s-evenPotential (fun t => Real.exp (sol.v t)) r := by
    linarith [(sol.potential_identity hr).1]
  have hv : sol.v r= -evenPotential (fun t => Real.exp (sol.u t)) r := by
    linarith [(sol.potential_identity hr).2]
  rw [hu,hv,abs_neg]
  have hb := abs_sub s (evenPotential (fun t => Real.exp (sol.v t)) r)
  have hw := radialLogWeight_ge_one hr
  change |evenPotential (fun t => Real.exp (sol.u t)) r|≤radialLogWeight r*IU at hU
  change |evenPotential (fun t => Real.exp (sol.v t)) r|≤radialLogWeight r*IV at hV
  nlinarith [abs_nonneg s]

theorem ComplexPotentialData.polynomial_source_integrable (d : ComplexPotentialData)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ r ≥ 0, |d.base r|≤C*radialLogWeight r) (n : ℕ) :
    IntegrableOn (fun r => radialSourceWeight r*Real.exp (d.base r)*|d.base r|^n) (Ioi 0) := by
  have hc : ContinuousOn (fun r => radialSourceWeight r*Real.exp (d.base r)*|d.base r|^n)
      (Ioi 0) := ((radialSourceWeight_continuous.continuousOn.mul
        (Real.continuous_exp.comp_continuousOn d.base_continuous)).mul
      (d.base_continuous.abs.pow n)).mono Ioi_subset_Ici_self
  apply ((d.base_moment_integrable n).const_mul (C^n)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hw := (globalLogWeight_comparable d.B_nonneg d.B_integrable hr.le).1
  have hpow := pow_le_pow_left₀ (abs_nonneg (d.base r))
    ((hb r hr.le).trans (mul_le_mul_of_nonneg_left hw hC)) n
  have hrw := radialSourceWeight_nonneg hr.le
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (radialSourceWeight_nonneg hr.le) (Real.exp_pos (d.base r)).le)
  exact hh.trans_eq (by rw [mul_pow]; ring)

theorem Solution.corrector_forcing_integrable {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (kappa : ℝ) :
    IntegrableOn (fun r => radialSourceWeight r*|Real.exp (sol.v r)*sol.v r^2/2|) (Ioi 0) ∧
    IntegrableOn (fun r => radialSourceWeight r*|Real.exp (sol.u r)*sol.u r^2/(2*kappa)|) (Ioi 0) := by
  obtain ⟨C,hC,hb⟩ := sol.profile_logarithmic_bound hs
  have hu := (sol.complexPotentialDataU hs).polynomial_source_integrable hC.le
    (fun r hr => (le_add_of_nonneg_right (abs_nonneg (sol.v r))).trans (hb r hr)) 2
  have hv := (sol.complexPotentialDataV hs).polynomial_source_integrable hC.le
    (fun r hr => (le_add_of_nonneg_left (abs_nonneg (sol.u r))).trans (hb r hr)) 2
  change IntegrableOn (fun r => radialSourceWeight r*Real.exp (sol.u r)*|sol.u r|^2) (Ioi 0) at hu
  change IntegrableOn (fun r => radialSourceWeight r*Real.exp (sol.v r)*|sol.v r|^2) (Ioi 0) at hv
  constructor
  · have hv' : IntegrableOn (fun r => (radialSourceWeight r*Real.exp (sol.v r)*|sol.v r|^2)/2)
        (Ioi 0) := hv.div_const 2
    apply hv'.congr_fun _ measurableSet_Ioi
    intro r _
    dsimp only
    rw [abs_div,abs_of_nonneg (mul_nonneg (Real.exp_pos (sol.v r)).le (sq_nonneg (sol.v r))),sq_abs]
    norm_num
    ring
  · have hu' : IntegrableOn (fun r => (radialSourceWeight r*Real.exp (sol.u r)*|sol.u r|^2)/|2*kappa|)
        (Ioi 0) := hu.div_const |2*kappa|
    apply hu'.congr_fun _ measurableSet_Ioi
    intro r _
    dsimp only
    rw [abs_div,abs_of_nonneg (mul_nonneg (Real.exp_pos (sol.u r)).le (sq_nonneg (sol.u r))),sq_abs]
    ring

end RadialShooting

#print axioms RadialShooting.Solution.profile_logarithmic_bound
#print axioms RadialShooting.Solution.corrector_forcing_integrable
