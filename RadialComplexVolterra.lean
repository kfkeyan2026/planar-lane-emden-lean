import RadialGlobalWeightedKernel
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- Complexification of the genuine even radial Volterra potential. -/
def complexEvenPotential (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (evenPotential (fun t => (f t).re) r : ℂ)+
    Complex.I*(evenPotential (fun t => (f t).im) r : ℂ)

theorem complexEvenPotential_continuousOn {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) : ContinuousOn (complexEvenPotential f) (Ici 0) := by
  have hr := (regularEquation_evenPotential (Complex.continuous_re.comp_continuousOn hf)).continuous
  have hi := (regularEquation_evenPotential (Complex.continuous_im.comp_continuousOn hf)).continuous
  exact (Complex.continuous_ofReal.comp_continuousOn hr).add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hi))

theorem complexEvenPotential_volterra {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    {r : ℝ} (hr : 0 ≤ r) :
    complexEvenPotential f r = ∫ t in 0..r, (t*Real.log (r/t)) • f t := by
  by_cases hz : r=0
  · simp [hz,complexEvenPotential,evenPotential,radialPotential]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hc : ContinuousOn (fun t => (t*Real.log (r/t)) • f t) (Icc 0 r) :=
    (radial_log_kernel_continuous hrp).continuousOn.smul (hf.mono (fun t ht => ht.1))
  have hi : IntervalIntegrable (fun t => (t*Real.log (r/t)) • f t) volume 0 r :=
    hc.intervalIntegrable_of_Icc hr
  have hre := intervalIntegral.intervalIntegral_re hi
  have him := intervalIntegral.intervalIntegral_im hi
  have hfr : ContinuousOn (fun t => (f t).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn hf
  have hfi : ContinuousOn (fun t => (f t).im) (Ici 0) :=
    Complex.continuous_im.comp_continuousOn hf
  dsimp [complexEvenPotential,evenPotential]
  rw [abs_of_nonneg hr,potential_volterra hfr hrp,potential_volterra hfi hrp]
  apply Complex.ext
  · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero,
      RCLike.re_to_complex,Complex.smul_re,smul_eq_mul,Complex.real_smul] using hre
  · simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,add_zero,
      RCLike.im_to_complex,Complex.smul_im,smul_eq_mul,Complex.real_smul] using him

theorem complexEvenPotential_add {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {r : ℝ} (hr : 0 ≤ r) :
    complexEvenPotential (fun t => f t+g t) r =
      complexEvenPotential f r+complexEvenPotential g r := by
  by_cases hz : r=0
  · simp [hz,complexEvenPotential,evenPotential,radialPotential]
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  rw [complexEvenPotential_volterra (f := fun t => f t+g t) (hf.add hg) hr,complexEvenPotential_volterra hf hr,
    complexEvenPotential_volterra hg hr]
  simp_rw [smul_add]
  exact intervalIntegral.integral_add
    (((radial_log_kernel_continuous hp).continuousOn.smul
      (hf.mono (fun t ht => ht.1))).intervalIntegrable_of_Icc hr)
    (((radial_log_kernel_continuous hp).continuousOn.smul
      (hg.mono (fun t ht => ht.1))).intervalIntegrable_of_Icc hr)

theorem complexEvenPotential_smul {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    complexEvenPotential (fun t => c*f t) r = c*complexEvenPotential f r := by
  rw [complexEvenPotential_volterra (f := fun t => c*f t) (continuousOn_const.mul hf) hr,
    complexEvenPotential_volterra hf hr]
  simpa only [smul_eq_mul,Algebra.smul_def,mul_comm,mul_left_comm,mul_assoc] using
    (intervalIntegral.integral_const_mul c (fun t => (t*Real.log (r/t)) • f t))

theorem complexEvenPotential_global_bound {f : ℝ → ℂ} {B : ℝ → ℝ} {D r : ℝ}
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hf : ContinuousOn f (Ici 0))
    (hB : ContinuousOn B (Ici 0))
    (hbound : ∀ t ≥ 0, ‖f t‖ ≤ B t*globalLogWeight B t*D) :
    ‖complexEvenPotential f r/globalLogWeight B r‖ ≤ D/2 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (globalLogWeight_pos B hr)]
  apply (div_le_iff₀ (globalLogWeight_pos B hr)).mpr
  rw [complexEvenPotential_volterra hf hr]
  have hh := global_weighted_volterra_bound hr hD hf hB (fun t ht => hbound t ht.1)
  convert! hh using 1
  ring

theorem complexEvenPotential_log_bound {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    (hi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0))
    {r : ℝ} (hr : 0 ≤ r) :
    ‖complexEvenPotential f r‖ ≤
      radialLogWeight r*(∫ t in Ioi 0,radialSourceWeight t*‖f t‖) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t => radialSourceWeight t*‖f t‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (radialSourceWeight_nonneg ht.le) (norm_nonneg _)
  have hmass0 : 0 ≤ ∫ t in Ioi 0,radialSourceWeight t*‖f t‖ := integral_nonneg_of_ae hnonneg
  by_cases hz : r=0
  · simp only [hz,complexEvenPotential,evenPotential,abs_zero,radialPotential,
      intervalIntegral.integral_same,mul_zero,sub_self,Complex.ofReal_zero,add_zero,norm_zero]
    exact mul_nonneg (radialLogWeight_pos le_rfl).le hmass0
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  rw [complexEvenPotential_volterra hf hr]
  have hn : ‖∫ t in 0..r, (t*Real.log (r/t)) • f t‖ ≤
      ∫ t in 0..r, (t*Real.log (r/t))*‖f t‖ := by
    apply (intervalIntegral.norm_integral_le_integral_norm hr).trans_eq
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    simp only
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (radial_log_kernel_bound hp ht).1]
  have hfi : IntervalIntegrable (fun t => (t*Real.log (r/t))*‖f t‖) volume 0 r :=
    ((radial_log_kernel_continuous hp).continuousOn.mul
      (hf.norm.mono (fun t ht => ht.1))).intervalIntegrable_of_Icc hr
  have hgi : IntervalIntegrable (fun t => radialLogWeight r*(radialSourceWeight t*‖f t‖)) volume 0 r :=
    (continuousOn_const.mul ((radialSourceWeight_continuous.continuousOn.mul hf.norm).mono
      (fun t ht => ht.1))).intervalIntegrable_of_Icc hr
  have hcomp := intervalIntegral.integral_mono_on hr hfi hgi (fun t ht => ?_)
  · rw [intervalIntegral.integral_const_mul] at hcomp
    have hsub : (∫ t in 0..r,radialSourceWeight t*‖f t‖) ≤
        ∫ t in Ioi 0,radialSourceWeight t*‖f t‖ := by
      rw [intervalIntegral.integral_of_le hr]
      exact setIntegral_mono_set hi hnonneg (Eventually.of_forall (fun t ht => ht.1))
    exact (hn.trans hcomp).trans (mul_le_mul_of_nonneg_left hsub (radialLogWeight_pos hr).le)
  · have hw : t*Real.log (r/t) ≤ radialSourceWeight t*radialLogWeight r := by
      apply (div_le_iff₀ (radialLogWeight_pos hr)).mp
      simpa only [radialSourceWeight_eq ht.1] using (radial_log_kernel_bound hp ht).2
    convert! mul_le_mul_of_nonneg_right hw (norm_nonneg (f t)) using 1
    ring

abbrev LogProfileSpace := BoundedContinuousFunction (Ici (0:ℝ)) ℂ

/-- The weighted complex potential is a genuine element of the complete
bounded-continuous-function space. Integrability is proved before this
constructor is used; no pointwise measurability shortcut is involved. -/
def complexPotentialBCF (B : ℝ → ℝ) (f : ℝ → ℂ)
    (hB : ContinuousOn B (Ici 0)) (hB0 : ∀ r ≥ 0, 0 ≤ B r)
    (hBi : IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*B t) (Ioi 0))
    (hf : ContinuousOn f (Ici 0))
    (hi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0)) : LogProfileSpace := by
  let C := ∫ t in Ioi 0,radialSourceWeight t*‖f t‖
  have hC : 0 ≤ C := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (radialSourceWeight_nonneg ht.le) (norm_nonneg _))
  refine BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r : Ici (0:ℝ) => complexEvenPotential f r/(globalLogWeight B r : ℂ)) ?_ C ?_
  · apply Continuous.div
    · exact (complexEvenPotential_continuousOn hf).comp_continuous continuous_subtype_val
        (fun r => r.property)
    · exact Complex.continuous_ofReal.comp
        ((globalLogWeight_continuousOn hB).comp_continuous continuous_subtype_val (fun r => r.property))
    · intro r
      exact Complex.ofReal_ne_zero.mpr (globalLogWeight_pos B r.property).ne'
  · intro r
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (globalLogWeight_pos B r.property)]
    apply (div_le_iff₀ (globalLogWeight_pos B r.property)).mpr
    have hh := (complexEvenPotential_log_bound hf hi r.property).trans
      (mul_le_mul_of_nonneg_right (globalLogWeight_comparable hB0 hBi r.property).1 hC)
    change _ ≤ C*globalLogWeight B r
    simpa only [mul_comm (globalLogWeight B r)] using hh

end RadialShooting

#print axioms RadialShooting.complexEvenPotential_volterra
#print axioms RadialShooting.complexEvenPotential_global_bound
#print axioms RadialShooting.complexEvenPotential_log_bound
#print axioms RadialShooting.complexPotentialBCF
