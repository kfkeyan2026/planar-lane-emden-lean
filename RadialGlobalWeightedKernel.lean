import RadialAllLogMoments
import RadialLogParameterContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

lemma integral_exp_primitive {k : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hk : ContinuousOn k (Icc 0 R)) :
    (∫ t in 0..R, k t*Real.exp (2*(∫ x in 0..t,k x))) =
      (Real.exp (2*(∫ x in 0..R,k x))-1)/2 := by
  let H := fun t => ∫ x in 0..t,k x
  have hHc : ContinuousOn H (Icc 0 R) := by
    convert! intervalIntegral.continuousOn_primitive_interval
      (a := (0:ℝ)) (b := R) (μ := volume)
      (by simpa only [uIcc_of_le hR] using hk.integrableOn_Icc) using 1
    simp only [uIcc_of_le hR]
  have hHd (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt H (k t) t := by
    have hi : IntervalIntegrable k volume 0 t :=
      (hk.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    exact intervalIntegral.integral_hasDerivAt_right hi
      ⟨Icc 0 R,Icc_mem_nhds ht.1 ht.2,hk.aestronglyMeasurable measurableSet_Icc⟩
      (hk.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt (fun t => Real.exp (2*H t)/2) (k t*Real.exp (2*H t)) t := by
    convert! ((hHd t ht).const_mul 2).exp.div_const 2 using 1
    ring
  have hc : ContinuousOn (fun t => Real.exp (2*H t)/2) (Icc 0 R) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hHc)).div_const 2
  have hi : IntervalIntegrable (fun t => k t*Real.exp (2*H t)) volume 0 R :=
    (hk.mul (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul hHc))).intervalIntegrable_of_Icc hR
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hc hd hi
  simpa only [H,intervalIntegral.integral_same,mul_zero,Real.exp_zero,sub_div] using hh

/-- The global logarithmic weight with an integrating factor. Its
exponential factor is bounded whenever the coefficient moment is finite. -/
def globalLogWeight (B : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialLogWeight r*Real.exp (2*(∫ t in 0..r,radialSourceWeight t*radialLogWeight t*B t))

theorem globalLogWeight_pos (B : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 < globalLogWeight B r :=
  mul_pos (radialLogWeight_pos hr) (Real.exp_pos _)

theorem globalLogWeight_continuousOn {B : ℝ → ℝ} (hB : ContinuousOn B (Ici 0)) :
    ContinuousOn (globalLogWeight B) (Ici 0) := by
  apply radialLogWeight_continuousOn.mul
  apply Real.continuous_exp.comp_continuousOn
  apply continuousOn_const.mul
  intro r hr
  change 0 ≤ r at hr
  let k := fun t => radialSourceWeight t*radialLogWeight t*B t
  have hk : ContinuousOn k (Icc 0 (r+1)) :=
    ((radialSourceWeight_continuous.continuousOn.mul radialLogWeight_continuousOn).mul hB).mono
      (fun t ht => ht.1)
  have hR : (0:ℝ) ≤ r+1 := by linarith
  have hc : ContinuousOn (fun x => ∫ t in 0..x,k t) (Icc 0 (r+1)) := by
    convert! intervalIntegral.continuousOn_primitive_interval
      (a := (0:ℝ)) (b := r+1) (μ := volume)
      (by simpa only [uIcc_of_le hR] using hk.integrableOn_Icc) using 1
    simp only [uIcc_of_le hR]
  apply (hc r ⟨hr,by linarith⟩).mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : r < r+1)))

theorem globalLogWeight_comparable {B : ℝ → ℝ}
    (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hBi : IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*B t) (Ioi 0))
    {r : ℝ} (hr : 0 ≤ r) :
    radialLogWeight r ≤ globalLogWeight B r ∧
    globalLogWeight B r ≤
      Real.exp (2*(∫ t in Ioi 0,radialSourceWeight t*radialLogWeight t*B t))*radialLogWeight r := by
  let k := fun t => radialSourceWeight t*radialLogWeight t*B t
  have hk (t : ℝ) (ht : 0 ≤ t) : 0 ≤ k t :=
    mul_nonneg (mul_nonneg (radialSourceWeight_nonneg ht) (radialLogWeight_pos ht).le) (hB0 t ht)
  have hki : (∫ t in 0..r,k t) ≤ ∫ t in Ioi 0,k t := by
    rw [intervalIntegral.integral_of_le hr]
    exact setIntegral_mono_set hBi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hk t ht.le) (Filter.Eventually.of_forall (fun t ht => ht.1))
  have hi0 : 0 ≤ ∫ t in 0..r,k t := intervalIntegral.integral_nonneg hr (fun t ht => hk t ht.1)
  constructor
  · change _ ≤ radialLogWeight r*Real.exp (2*(∫ t in 0..r,k t))
    exact le_mul_of_one_le_right (radialLogWeight_pos hr).le (Real.one_le_exp_iff.mpr (by positivity))
  · change radialLogWeight r*Real.exp (2*(∫ t in 0..r,k t)) ≤
      Real.exp (2*(∫ t in Ioi 0,k t))*radialLogWeight r
    have hh := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hki (by norm_num : (0:ℝ) ≤ 2)))
      (radialLogWeight_pos hr).le
    simpa only [mul_comm (radialLogWeight r)] using hh

/-- The genuine Volterra kernel is bounded by one half in the global
weighted norm. There is no finite-radius smallness condition. This
estimate also applies to complex- or Banach-valued source perturbations. -/
theorem global_weighted_volterra_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {B : ℝ → ℝ} {D R : ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hf : ContinuousOn f (Ici 0))
    (hB : ContinuousOn B (Ici 0))
    (hbound : ∀ t ∈ Icc 0 R, ‖f t‖ ≤ B t*globalLogWeight B t*D) :
    ‖∫ t in 0..R, (t*Real.log (R/t)) • f t‖ ≤ (1/2:ℝ)*D*globalLogWeight B R := by
  by_cases hzero : R=0
  · subst R
    simp only [intervalIntegral.integral_same,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hD) (globalLogWeight_pos B le_rfl).le
  have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
  let k := fun t => radialSourceWeight t*radialLogWeight t*B t
  let H := fun t => ∫ x in 0..t,k x
  have hkc : ContinuousOn k (Icc 0 R) :=
    ((radialSourceWeight_continuous.continuousOn.mul radialLogWeight_continuousOn).mul hB).mono
      (fun t ht => ht.1)
  have hHc : ContinuousOn H (Icc 0 R) := by
    convert! intervalIntegral.continuousOn_primitive_interval
      (a := (0:ℝ)) (b := R) (μ := volume)
      (by simpa only [uIcc_of_le hR] using hkc.integrableOn_Icc) using 1
    simp only [uIcc_of_le hR]
  have hker := (radial_log_kernel_continuous hRp).continuousOn (s := Icc 0 R)
  have hfi : IntervalIntegrable (fun t => (t*Real.log (R/t))*‖f t‖) volume 0 R :=
    (hker.mul (hf.norm.mono (fun t ht => ht.1))).intervalIntegrable_of_Icc hR
  have hgi : IntervalIntegrable
      (fun t => radialLogWeight R*D*(k t*Real.exp (2*H t))) volume 0 R :=
    (continuousOn_const.mul (hkc.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hHc)))).intervalIntegrable_of_Icc hR
  have hnorm : ‖∫ t in 0..R, (t*Real.log (R/t)) • f t‖ ≤
      ∫ t in 0..R, (t*Real.log (R/t))*‖f t‖ := by
    have hh := intervalIntegral.norm_integral_le_integral_norm (a := (0:ℝ)) (b := R)
      (f := fun t => (t*Real.log (R/t)) • f t) (μ := volume) hR
    apply hh.trans_eq
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hR] at ht
    dsimp only
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (radial_log_kernel_bound hRp ht).1]
  have hdom := intervalIntegral.integral_mono_on hR hfi hgi (fun t ht => ?_)
  · rw [intervalIntegral.integral_const_mul,integral_exp_primitive hR hkc] at hdom
    have hnn := mul_nonneg (radialLogWeight_pos hR).le hD
    have hh := hnorm.trans hdom
    change _ ≤ (1/2:ℝ)*D*(radialLogWeight R*Real.exp (2*H R))
    nlinarith
  · have hk := radial_log_kernel_bound hRp ht
    have hw : t*Real.log (R/t) ≤ radialSourceWeight t*radialLogWeight R := by
      apply (div_le_iff₀ (radialLogWeight_pos hR)).mp
      simpa only [radialSourceWeight_eq ht.1] using hk.2
    have hh := mul_le_mul hw (hbound t ht) (norm_nonneg _) (by
      exact mul_nonneg (radialSourceWeight_nonneg ht.1) (radialLogWeight_pos hR).le)
    convert! hh using 1
    dsimp [k,H,globalLogWeight]
    ring

end RadialShooting

#print axioms RadialShooting.integral_exp_primitive
#print axioms RadialShooting.global_weighted_volterra_bound
