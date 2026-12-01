import RadialComplexVolterra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def profileExtend (y : LogProfileSpace) (r : ℝ) : ℂ :=
  y ⟨max r 0,le_max_right r 0⟩

theorem profileExtend_continuous (y : LogProfileSpace) : Continuous (profileExtend y) :=
  y.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)

theorem profileExtend_norm (y : LogProfileSpace) (r : ℝ) : ‖profileExtend y r‖ ≤ ‖y‖ :=
  y.norm_coe_le_norm _

theorem profileExtend_apply (y : LogProfileSpace) {r : ℝ} (hr : 0 ≤ r) :
    profileExtend y r = y ⟨r,hr⟩ := by simp only [profileExtend,max_eq_left hr]

def complexLinearSource (B : ℝ → ℝ) (c : ℝ → ℂ) (y : LogProfileSpace) (r : ℝ) : ℂ :=
  c r*(globalLogWeight B r : ℂ)*profileExtend y r

theorem complexLinearSource_continuous {B : ℝ → ℝ} {c : ℝ → ℂ}
    (hB : ContinuousOn B (Ici 0)) (hc : ContinuousOn c (Ici 0)) (y : LogProfileSpace) :
    ContinuousOn (complexLinearSource B c y) (Ici 0) :=
  (hc.mul (Complex.continuous_ofReal.comp_continuousOn (globalLogWeight_continuousOn hB))).mul
    (profileExtend_continuous y).continuousOn

theorem complexLinearSource_pointwise {B : ℝ → ℝ} {c : ℝ → ℂ}
    (y : LogProfileSpace) {r : ℝ} (hr : 0 ≤ r) :
    radialSourceWeight r*‖complexLinearSource B c y r‖ ≤
      (radialSourceWeight r*‖c r‖*globalLogWeight B r)*‖y‖ := by
  dsimp [complexLinearSource]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (globalLogWeight_pos B hr)]
  have hh := mul_le_mul_of_nonneg_left (profileExtend_norm y r)
    (mul_nonneg (mul_nonneg (radialSourceWeight_nonneg hr) (norm_nonneg (c r)))
      (globalLogWeight_pos B hr).le)
  convert! hh using 1
  ring

theorem complexLinearSource_integrable {B : ℝ → ℝ} {c : ℝ → ℂ}
    (hB : ContinuousOn B (Ici 0)) (hc : ContinuousOn c (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*‖c r‖*globalLogWeight B r) (Ioi 0))
    (y : LogProfileSpace) :
    IntegrableOn (fun r => radialSourceWeight r*‖complexLinearSource B c y r‖) (Ioi 0) := by
  have hfc := complexLinearSource_continuous hB hc y
  have hsc : ContinuousOn (fun r => radialSourceWeight r*‖complexLinearSource B c y r‖) (Ioi 0) :=
    (radialSourceWeight_continuous.continuousOn.mul hfc.norm).mono Ioi_subset_Ici_self
  apply (hi.mul_const ‖y‖).mono' (hsc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (radialSourceWeight_nonneg hr.le) (norm_nonneg _))]
  exact complexLinearSource_pointwise y hr.le

def complexLinearPotential (B : ℝ → ℝ) (c : ℝ → ℂ)
    (hB : ContinuousOn B (Ici 0)) (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hBi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0))
    (hc : ContinuousOn c (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*‖c r‖*globalLogWeight B r) (Ioi 0))
    (y : LogProfileSpace) : LogProfileSpace :=
  complexPotentialBCF B (complexLinearSource B c y) hB hB0 hBi
    (complexLinearSource_continuous hB hc y) (complexLinearSource_integrable hB hc hi y)

theorem complexLinearPotential_apply (B : ℝ → ℝ) (c : ℝ → ℂ)
    (hB : ContinuousOn B (Ici 0)) (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hBi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0))
    (hc : ContinuousOn c (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*‖c r‖*globalLogWeight B r) (Ioi 0))
    (y : LogProfileSpace) (r : Ici (0:ℝ)) :
    complexLinearPotential B c hB hB0 hBi hc hi y r =
      complexEvenPotential (complexLinearSource B c y) r/(globalLogWeight B r : ℂ) := rfl

theorem complexLinearPotential_norm (B : ℝ → ℝ) (c : ℝ → ℂ)
    (hB : ContinuousOn B (Ici 0)) (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hBi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0))
    (hc : ContinuousOn c (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*‖c r‖*globalLogWeight B r) (Ioi 0))
    (y : LogProfileSpace) :
    ‖complexLinearPotential B c hB hB0 hBi hc hi y‖ ≤
      (∫ r in Ioi 0,radialSourceWeight r*‖c r‖*globalLogWeight B r)*‖y‖ := by
  let C := ∫ r in Ioi 0,radialSourceWeight r*‖c r‖*globalLogWeight B r
  have hC : 0 ≤ C := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (radialSourceWeight_nonneg hr.le) (norm_nonneg _))
      (globalLogWeight_pos B hr.le).le)
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg y))).mpr
  intro r
  rw [complexLinearPotential_apply,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (globalLogWeight_pos B r.property)]
  apply (div_le_iff₀ (globalLogWeight_pos B r.property)).mpr
  have hfi := complexLinearSource_integrable hB hc hi y
  have hp := complexEvenPotential_log_bound (complexLinearSource_continuous hB hc y) hfi r.property
  have hm : (∫ t in Ioi 0,radialSourceWeight t*‖complexLinearSource B c y t‖) ≤ C*‖y‖ := by
    rw [←integral_mul_const]
    apply integral_mono_ae hfi (hi.mul_const ‖y‖)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact complexLinearSource_pointwise y ht.le
  have hm0 : 0 ≤ C*‖y‖ := mul_nonneg hC (norm_nonneg y)
  have hh := hp.trans ((mul_le_mul_of_nonneg_left hm (radialLogWeight_pos r.property).le).trans
    (mul_le_mul_of_nonneg_right (globalLogWeight_comparable hB0 hBi r.property).1 hm0))
  simpa only [mul_comm (globalLogWeight B r)] using hh

/-- The linearized weighted Volterra operator is constructed as an actual
complex continuous linear map. -/
def complexVolterraCLM (B : ℝ → ℝ) (c : ℝ → ℂ)
    (hB : ContinuousOn B (Ici 0)) (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hBi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0))
    (hc : ContinuousOn c (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*‖c r‖*globalLogWeight B r) (Ioi 0)) :
    LogProfileSpace →L[ℂ] LogProfileSpace := by
  let P := complexLinearPotential B c hB hB0 hBi hc hi
  let A : LogProfileSpace →ₗ[ℂ] LogProfileSpace := {
    toFun := P
    map_add' := by
      intro y z
      apply BoundedContinuousFunction.ext
      intro r
      change complexEvenPotential (complexLinearSource B c (y+z)) r/(globalLogWeight B r : ℂ) =
        complexEvenPotential (complexLinearSource B c y) r/(globalLogWeight B r : ℂ)+
        complexEvenPotential (complexLinearSource B c z) r/(globalLogWeight B r : ℂ)
      have he : complexLinearSource B c (y+z) =
          fun t => complexLinearSource B c y t+complexLinearSource B c z t := by
        funext t
        simp only [complexLinearSource,profileExtend,BoundedContinuousFunction.add_apply]
        ring
      rw [he,complexEvenPotential_add (complexLinearSource_continuous hB hc y)
        (complexLinearSource_continuous hB hc z) r.property,add_div]
    map_smul' := by
      intro a y
      apply BoundedContinuousFunction.ext
      intro r
      change complexEvenPotential (complexLinearSource B c (a • y)) r/(globalLogWeight B r : ℂ) =
        a*(complexEvenPotential (complexLinearSource B c y) r/(globalLogWeight B r : ℂ))
      have he : complexLinearSource B c (a • y) =
          fun t => a*complexLinearSource B c y t := by
        funext t
        simp only [complexLinearSource,profileExtend,BoundedContinuousFunction.smul_apply,smul_eq_mul]
        ring
      rw [he,complexEvenPotential_smul (complexLinearSource_continuous hB hc y) a r.property]
      ring }
  exact A.mkContinuous (∫ r in Ioi 0,radialSourceWeight r*‖c r‖*globalLogWeight B r)
    (complexLinearPotential_norm B c hB hB0 hBi hc hi)

theorem complexVolterraCLM_apply (B : ℝ → ℝ) (c : ℝ → ℂ)
    (hB : ContinuousOn B (Ici 0)) (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hBi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0))
    (hc : ContinuousOn c (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*‖c r‖*globalLogWeight B r) (Ioi 0))
    (y : LogProfileSpace) (r : Ici (0:ℝ)) :
    complexVolterraCLM B c hB hB0 hBi hc hi y r =
      complexEvenPotential (complexLinearSource B c y) r/(globalLogWeight B r : ℂ) := rfl

/-- The coefficient bound gives the strict contraction norm needed to
invert the actual derivative of the nonlinear implicit equation. -/
theorem complexVolterraCLM_norm_half (B : ℝ → ℝ) (c : ℝ → ℂ)
    (hB : ContinuousOn B (Ici 0)) (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hBi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0))
    (hc : ContinuousOn c (Ici 0))
    (hi : IntegrableOn (fun r => radialSourceWeight r*‖c r‖*globalLogWeight B r) (Ioi 0))
    (hb : ∀ r ≥ 0, ‖c r‖ ≤ B r) :
    ‖complexVolterraCLM B c hB hB0 hBi hc hi‖ ≤ (1/2:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (by norm_num) (norm_nonneg y))).mpr
  intro r
  rw [complexVolterraCLM_apply]
  have hh := complexEvenPotential_global_bound r.property (norm_nonneg y)
    (complexLinearSource_continuous hB hc y) hB (fun t ht => ?_)
  · simpa only [div_eq_mul_inv,mul_comm (‖y‖),one_mul] using hh
  · dsimp [complexLinearSource]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (globalLogWeight_pos B ht)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (hb t ht) (globalLogWeight_pos B ht).le)
      (profileExtend_norm y t) (norm_nonneg _)
      (mul_nonneg (hB0 t ht) (globalLogWeight_pos B ht).le)

end RadialShooting

#print axioms RadialShooting.complexLinearSource_integrable
#print axioms RadialShooting.complexLinearPotential_norm
#print axioms RadialShooting.complexVolterraCLM
#print axioms RadialShooting.complexVolterraCLM_norm_half
