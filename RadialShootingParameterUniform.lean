import RadialShootingParameterExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology Uniformity
noncomputable section

namespace RadialShooting

def shootingErrorConstant (s R : ℝ) : ℝ :=
  R^2*(1+Real.exp (s+1))*Real.exp ((1+Real.exp (s+1))*R^2)^2*
    Real.exp ((1+Real.exp (s+1))*R^2)

lemma shootingErrorConstant_nonneg (s R : ℝ) : 0 ≤ shootingErrorConstant s R := by
  dsimp [shootingErrorConstant]
  positivity

lemma shootingErrorConstant_mono {s t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    shootingErrorConstant s t ≤ shootingErrorConstant s R := by
  dsimp [shootingErrorConstant]
  gcongr

lemma eventually_small_displacement :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ |h| ≤ 1 := by
  have hnb : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ∈ Ioo (-1) 1 :=
    (show ∀ᶠ h : ℝ in 𝓝 0, h ∈ Ioo (-1) 1 from
      Ioo_mem_nhds (by norm_num) (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hnb] with h hn ht
  exact ⟨by simpa using hn,abs_le.mpr ⟨ht.1.le,ht.2.le⟩⟩

theorem quotient_parameter_error (family : ∀ s : ℝ, Solution s)
    {s h r : ℝ} (hh0 : h ≠ 0) (hh : |h| ≤ 1) (hr : 0 ≤ r) :
    |quotientU family s h r-parameterP family s r|+
      |quotientV family s h r-parameterQ family s r| ≤ shootingErrorConstant s r*|h| := by
  have hlim := quotient_tendsto_parameter_derivatives (family := family) (s := s) hr
  have hleft : Tendsto (fun k => |quotientU family s h r-quotientU family s k r|+
      |quotientV family s h r-quotientV family s k r|) (𝓝[≠] 0)
      (𝓝 (|quotientU family s h r-parameterP family s r|+
        |quotientV family s h r-parameterQ family s r|)) :=
    (tendsto_const_nhds.sub hlim.1).abs.add (tendsto_const_nhds.sub hlim.2).abs
  have hright : Tendsto (fun k => shootingErrorConstant s r*(|h|+|k|))
      (𝓝[≠] 0) (𝓝 (shootingErrorConstant s r*|h|)) := by
    have ha : Tendsto (fun k : ℝ => |k|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.add ha).const_mul (shootingErrorConstant s r)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [eventually_small_displacement] with k hk
  exact difference_quotients_cauchy_bound family hh0 hk.1 hh hk.2 hr

theorem quotient_uniform_parameter_derivatives (family : ∀ s : ℝ, Solution s)
    (s : ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    TendstoUniformlyOn (fun h r => quotientU family s h r) (parameterP family s)
      (𝓝[≠] 0) (Icc 0 R) ∧
    TendstoUniformlyOn (fun h r => quotientV family s h r) (parameterQ family s)
      (𝓝[≠] 0) (Icc 0 R) := by
  have hlim : Tendsto (fun h : ℝ => shootingErrorConstant s R*|h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).const_mul
      (shootingErrorConstant s R)
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ∀ r ∈ Icc 0 R,
        |quotientU family s h r-parameterP family s r|+
          |quotientV family s h r-parameterQ family s r| < ε := by
    filter_upwards [eventually_small_displacement,hlim.eventually (gt_mem_nhds hε)] with h hh hb
    intro r hr
    have he := quotient_parameter_error family (s := s) hh.1 hh.2 hr.1
    have hc := mul_le_mul_of_nonneg_right (shootingErrorConstant_mono (s := s) hr.1 hr.2) (abs_nonneg h)
    exact (he.trans hc).trans_lt hb
  constructor <;> apply Metric.tendstoUniformlyOn_iff.mpr <;> intro ε hε
  · filter_upwards [hsmall ε hε] with h hh
    intro r hr
    rw [Real.dist_eq,abs_sub_comm]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) (hh r hr)
  · filter_upwards [hsmall ε hε] with h hh
    intro r hr
    rw [Real.dist_eq,abs_sub_comm]
    exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) (hh r hr)

theorem parameter_derivatives_continuous (family : ∀ s : ℝ, Solution s) (s : ℝ) :
    ContinuousOn (parameterP family s) (Ici 0) ∧
      ContinuousOn (parameterQ family s) (Ici 0) := by
  have hcont (R : ℝ) (hR : 0 ≤ R) :
      ContinuousOn (parameterP family s) (Icc 0 R) ∧
        ContinuousOn (parameterQ family s) (Icc 0 R) := by
    have huni := quotient_uniform_parameter_derivatives family s hR
    constructor
    · apply huni.1.continuousOn
      apply (Eventually.of_forall (fun h : ℝ => ?_)).frequently
      exact (((family (s+h)).equation_u.continuous.sub (family s).equation_u.continuous).div_const h).mono
        (fun t ht => ht.1)
    · apply huni.2.continuousOn
      apply (Eventually.of_forall (fun h : ℝ => ?_)).frequently
      exact (((family s).equation_v.continuous.sub (family (s+h)).equation_v.continuous).div_const h).mono
        (fun t ht => ht.1)
  have hmem (r : ℝ) : Icc (0:ℝ) (r+1) ∈ 𝓝[Ici 0] r := by
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
  constructor <;> intro r hr
  · exact ((hcont (r+1) (by change 0 ≤ r at hr; linarith)).1 r ⟨hr,by linarith⟩).mono_of_mem_nhdsWithin (hmem r)
  · exact ((hcont (r+1) (by change 0 ≤ r at hr; linarith)).2 r ⟨hr,by linarith⟩).mono_of_mem_nhdsWithin (hmem r)

end RadialShooting

#print axioms RadialShooting.quotient_parameter_error
#print axioms RadialShooting.quotient_uniform_parameter_derivatives
#print axioms RadialShooting.parameter_derivatives_continuous
