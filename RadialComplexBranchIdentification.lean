import RadialComplexRealProfiles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- The branch constructed by the complex Banach implicit-function theorem
equals the actual shooting family on a real parameter neighbourhood,
simultaneously at every nonnegative radius. -/
theorem complexBranch_matches_family (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    ∀ᶠ t in 𝓝 s, ∀ r : Ici (0:ℝ),
      ((family s).complexBranch hs ((t-s:ℝ):ℂ)).1 r=
        (((family t).u r-(family s).u r:ℝ):ℂ)/(globalLogWeight (family s).sourceMajorant r:ℂ) ∧
      ((family s).complexBranch hs ((t-s:ℝ):ℂ)).2 r=
        (((family t).v r-(family s).v r:ℝ):ℂ)/(globalLogWeight (family s).sourceMajorant r:ℂ) := by
  obtain ⟨lo,hi,hlo,hhi,hloJ,hhiJ⟩ := finite_mass_neighbors family hs
  obtain ⟨C,hC,hbound⟩ := parameter_profiles_uniform_log_lipschitz family hloJ hhiJ
  obtain ⟨ε,hε,hunique⟩ := Metric.mem_nhds_iff.mp ((family s).complexBranch_local_unique hs)
  have hlim : Tendsto (fun t : ℝ => |t-s|) (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => |t-s|) :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    simpa only [sub_self,abs_zero] using hc.tendsto s
  have hClim : Tendsto (fun t : ℝ => C*|t-s|) (𝓝 s) (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  have hrU := (family s).complexPotentialDataU hs |>.radius_pos
  have hrV := (family s).complexPotentialDataV hs |>.radius_pos
  filter_upwards [Icc_mem_nhds hlo hhi,hlim.eventually (Iio_mem_nhds hε),
    hClim.eventually (Iio_mem_nhds hε),hClim.eventually (Iio_mem_nhds hrU),
    hClim.eventually (Iio_mem_nhds hrV)] with t ht htε hCε htU htV
  have hCt : 0≤C*|t-s| := mul_nonneg hC.le (abs_nonneg _)
  have hu (r : ℝ) (hr : 0≤r) := (hbound s ⟨hlo.le,hhi.le⟩ t ht r hr).1
  have hv (r : ℝ) (hr : 0≤r) := (hbound s ⟨hlo.le,hhi.le⟩ t ht r hr).2
  let yu := weightedRealProfile ((family s).complexPotentialDataU hs)
    (fun r => (family t).u r-(family s).u r)
    ((family t).equation_u.continuous.sub (family s).equation_u.continuous) (C*|t-s|) hCt hu
  let yv := weightedRealProfile ((family s).complexPotentialDataV hs)
    (fun r => (family t).v r-(family s).v r)
    ((family t).equation_v.continuous.sub (family s).equation_v.continuous) (C*|t-s|) hCt hv
  have hnu : ‖yu‖≤C*|t-s| := weightedRealProfile_norm _ _ _ _ _ _
  have hnv : ‖yv‖≤C*|t-s| := weightedRealProfile_norm _ _ _ _ _ _
  have heu (r : Ici (0:ℝ)) : yu r=
      (((family t).u r-(family s).u r:ℝ):ℂ)/(globalLogWeight (family s).sourceMajorant r:ℂ) := rfl
  have hev (r : Ici (0:ℝ)) : yv r=
      (((family t).v r-(family s).v r:ℝ):ℂ)/(globalLogWeight (family s).sourceMajorant r:ℂ) := rfl
  have hF := (family s).implicitEquation_of_real_profiles (family t) hs (yu,yv)
    (hnu.trans_lt htU) (hnv.trans_lt htV) heu hev
  have hz : (((t-s:ℝ):ℂ),(yu,yv)) ∈ Metric.ball (0:ℂ × ComplexProfilePair) ε := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,
      Complex.norm_real,Real.norm_eq_abs]
    exact max_lt htε (max_lt (hnu.trans_lt hCε) (hnv.trans_lt hCε))
  have heq := (hunique hz).mp hF
  intro r
  rw [heq]
  exact ⟨heu r,hev r⟩

end RadialShooting

#print axioms RadialShooting.complexBranch_matches_family
