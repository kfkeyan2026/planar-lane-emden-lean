import RadialShootingParameterVolterra
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def radialPotential (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.log r*(∫ t in 0..r, t*f t)-∫ t in 0..r, (t*Real.log t)*f t

def evenPotential (f : ℝ → ℝ) (r : ℝ) : ℝ := radialPotential f |r|

def evenPotentialSlope (f : ℝ → ℝ) (r : ℝ) : ℝ := (∫ t in 0..|r|, t*f t)/r

lemma mass_derivative_halfline {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => ∫ t in 0..r, t*f t) (r*f r) r := by
  have hc : ContinuousOn (fun t => t*f t) (Ici 0) := continuousOn_id.mul hf
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (fun t (ht : t ∈ Icc 0 r) => ht.1)).intervalIntegrable_of_Icc hr.le)
    ⟨Ici 0,Ici_mem_nhds hr,hc.aestronglyMeasurable measurableSet_Ici⟩
    (hc.continuousAt (Ici_mem_nhds hr))

lemma potential_derivative_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialPotential f) ((∫ t in 0..r, t*f t)/r) r := by
  have hc : ContinuousOn (fun t => (t*Real.log t)*f t) (Ici 0) :=
    Real.continuous_mul_log.continuousOn.mul hf
  have hm := intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (fun t (ht : t ∈ Icc 0 r) => ht.1)).intervalIntegrable_of_Icc hr.le)
    ⟨Ici 0,Ici_mem_nhds hr,hc.aestronglyMeasurable measurableSet_Ici⟩
    (hc.continuousAt (Ici_mem_nhds hr))
  convert! ((Real.hasDerivAt_log hr.ne').mul (mass_derivative_halfline hf hr)).sub hm using 1
  ring

lemma potential_volterra {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {r : ℝ} (hr : 0 < r) :
    radialPotential f r = ∫ t in 0..r, (t*Real.log (r/t))*f t := by
  have hi : IntervalIntegrable (fun t => t*f t) volume 0 r :=
    ((continuousOn_id.mul hf).mono (fun t (ht : t ∈ Icc 0 r) => ht.1)).intervalIntegrable_of_Icc hr.le
  have hj : IntervalIntegrable (fun t => (t*Real.log t)*f t) volume 0 r :=
    ((Real.continuous_mul_log.continuousOn.mul hf).mono
      (fun t (ht : t ∈ Icc 0 r) => ht.1)).intervalIntegrable_of_Icc hr.le
  rw [radialPotential,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi.const_mul _) hj]
  apply intervalIntegral.integral_congr_Ioo_of_le hr.le
  intro t ht
  dsimp only
  rw [Real.log_div hr.ne' ht.1.ne']
  ring

lemma potential_quadratic_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M r : ℝ} (hr : r ∈ Icc 0 1) (hb : ∀ t ∈ Icc 0 1, |f t| ≤ M) :
    |radialPotential f r| ≤ M*r^2 := by
  by_cases hz : r=0
  · simp [hz,radialPotential]
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
  rw [potential_volterra hf hrp]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := r) (C := r*M) (f := fun t => (t*Real.log (r/t))*f t) (fun t ht => ?_)
  · rw [Real.norm_eq_abs] at hi
    simpa only [sub_zero,abs_of_pos hrp,show r*M*r=M*r^2 by ring] using hi
  · rw [uIoc_of_le hr.1] at ht
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (radial_log_kernel_bound hrp ⟨ht.1.le,ht.2⟩).1]
    exact mul_le_mul (radial_kernel_le_radius hrp ⟨ht.1.le,ht.2⟩)
      (hb t ⟨ht.1.le,ht.2.trans hr.2⟩) (abs_nonneg _) hr.1

lemma evenPotential_derivative_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    HasDerivAt (evenPotential f) 0 0 := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun t ht => ht.1))
  apply hasDerivAt_of_quadratic_remainder (C := M)
  intro h hh
  have hb := potential_quadratic_bound hf ⟨abs_nonneg h,hh⟩ (by simpa only [Real.norm_eq_abs] using hM)
  simpa [evenPotential,radialPotential, sq_abs] using hb

lemma evenPotential_derivative_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (evenPotential f) (evenPotentialSlope f r) r := by
  by_cases hz : r=0
  · subst r
    simpa [evenPotentialSlope] using evenPotential_derivative_zero hf
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have he : evenPotential f =ᶠ[𝓝 r] radialPotential f := by
    filter_upwards [Ioi_mem_nhds hrp] with t ht
    simp only [evenPotential,abs_of_pos (show 0 < t from ht)]
  simpa only [evenPotentialSlope,abs_of_nonneg hr] using
    (potential_derivative_pos hf hrp).congr_of_eventuallyEq he

lemma evenPotentialSlope_derivative_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (evenPotentialSlope f) (f r-evenPotentialSlope f r/r) r := by
  have hd := (mass_derivative_halfline hf hr).div (hasDerivAt_id r) hr.ne'
  have he : evenPotentialSlope f =ᶠ[𝓝 r] (fun r => (∫ t in 0..r, t*f t)/r) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simp only [evenPotentialSlope,abs_of_pos (show 0 < t from ht)]
  convert! hd.congr_of_eventuallyEq he using 1
  simp only [evenPotentialSlope,abs_of_pos hr,mul_one,id_eq]
  field_simp

lemma mass_quadratic_bound {f : ℝ → ℝ} {M r : ℝ} (hr : r ∈ Icc 0 1)
    (hb : ∀ t ∈ Icc 0 1, |f t| ≤ M) :
    |∫ t in 0..r, t*f t| ≤ M*r^2 := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := r) (C := r*M) (f := fun t => t*f t) (fun t ht => ?_)
  · rw [Real.norm_eq_abs] at hi
    simpa only [sub_zero,abs_of_nonneg hr.1,show r*M*r=M*r^2 by ring] using hi
  · rw [uIoc_of_le hr.1] at ht
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1.le]
    exact mul_le_mul ht.2 (hb t ⟨ht.1.le,ht.2.trans hr.2⟩) (abs_nonneg _) hr.1

lemma evenPotentialSlope_continuous_halfline {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (evenPotentialSlope f) (Ici 0) := by
  intro r hr
  by_cases hz : r=0
  · subst r
    change Tendsto (evenPotentialSlope f) (𝓝[Ici 0] 0) (𝓝 (evenPotentialSlope f 0))
    simp only [evenPotentialSlope,abs_zero,intervalIntegral.integral_same,zero_div]
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun t ht => ht.1))
    have hlim : Tendsto (fun r : ℝ => M*r) (𝓝[Ici 0] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0:ℝ)).mono_left
        (show 𝓝[Ici 0] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul M
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    have hsmall : ∀ᶠ r : ℝ in 𝓝[Ici 0] 0, r ∈ Icc 0 1 :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num)))
    filter_upwards [hsmall] with r hr
    rw [Real.norm_eq_abs,evenPotentialSlope,abs_div,abs_of_nonneg hr.1]
    by_cases hz : r=0
    · simp [hz]
    have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
    apply (div_le_iff₀ hrp).mpr
    convert! mass_quadratic_bound hr (by simpa only [Real.norm_eq_abs] using hM) using 1
    ring
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    exact (evenPotentialSlope_derivative_pos hf hrp).continuousAt.continuousWithinAt

/-- Actual differentiation of the logarithmic Volterra potential, including
the regular center. The even extension supplies a true two-sided derivative
at zero and never assumes behavior of unrelated solutions on negative radii. -/
theorem regularEquation_evenPotential {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    RegularEquation (evenPotential f) (evenPotentialSlope f) f where
  continuous := fun _r hr => (evenPotential_derivative_nonneg hf hr).continuousAt.continuousWithinAt
  continuous_slope := evenPotentialSlope_continuous_halfline hf
  continuous_source := hf
  derivative := fun _r hr => evenPotential_derivative_nonneg hf hr
  equation := fun _r hr => evenPotentialSlope_derivative_pos hf hr

end RadialShooting

#print axioms RadialShooting.evenPotential_derivative_zero
#print axioms RadialShooting.evenPotentialSlope_continuous_halfline
#print axioms RadialShooting.regularEquation_evenPotential
