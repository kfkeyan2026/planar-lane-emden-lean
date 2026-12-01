import ProfileEndpointsTailMass
import LargeRatioCorrectorActualAsymptotics

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.ProfileEndpoints
open LargeRatioCorrector

def actualLogMoment (κ:ℝ) : ℝ :=
  ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u r)

theorem actual_exp_log_moment_tendsto :
    Tendsto (fun κ:ℝ=>Real.exp (actualLogMoment κ)) atTop (𝓝 (4:ℝ)) := by
  obtain ⟨D,C,_hD,_hC,hbound⟩ := prescribed_ratio_source_moment_asymptotics
  have hz : Tendsto (fun κ:ℝ=>C/κ) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop tendsto_id
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1:ℝ),hz.eventually (gt_mem_nhds hε)] with κ hκ hεκ
  simpa only [Real.dist_eq,actualLogMoment] using ((hbound κ hκ).2.1.trans_lt hεκ)

theorem actual_tail_coefficient_tendsto :
    Tendsto (fun κ:ℝ=>Real.exp (actualLogMoment κ)/((2/κ)*(2*(1+κ)))) atTop (𝓝 (1:ℝ)) := by
  have hi : Tendsto (fun κ:ℝ=>1/κ) atTop (𝓝 (0:ℝ)) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hd : Tendsto (fun κ:ℝ=>4*(1+1/κ)) atTop (𝓝 (4:ℝ)) := by
    convert! (hi.const_add 1).const_mul 4 using 1
    norm_num
  have ht := actual_exp_log_moment_tendsto.div hd (by norm_num : (4:ℝ)≠0)
  have ht' : Tendsto (fun κ:ℝ=>Real.exp (actualLogMoment κ)/(4*(1+1/κ))) atTop (𝓝 (1:ℝ)) := by
    convert! ht using 1
    norm_num
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with κ hκ
  congr 1
  field_simp
  ring

/-- The actual mass escapes on exactly the exponential radial scale
stated in the manuscript. The denominator is the literal total source
mass of this same prescribed-ratio profile. -/
theorem actual_exponential_tail_fraction {x:ℝ} (hx:0 < x) :
    Tendsto (fun κ:ℝ=>
      (∫r in Ioi (Real.exp (x/(2/κ))),r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))/
      (∫r in Ioi (0:ℝ),r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r)))
      atTop (𝓝 (Real.exp (-x))) := by
  obtain ⟨C,hC,hbound⟩ := actual_prescribed_ratio_tail_mass
  let f := fun κ:ℝ=>(∫r in Ioi (Real.exp (x/(2/κ))),
    r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))/(2*(1+κ))
  let g := fun κ:ℝ=>(Real.exp (actualLogMoment κ)/((2/κ)*(2*(1+κ))))*Real.exp (-x)
  have hg : Tendsto g atTop (𝓝 (Real.exp (-x))) := by
    simpa only [one_mul] using actual_tail_coefficient_tendsto.mul_const (Real.exp (-x))
  have ha : Tendsto (fun κ:ℝ=>2*(1+κ)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop (by norm_num)
  have hz : Tendsto (fun κ:ℝ=>C/(2*(1+κ))) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop ha
  have hfg : Tendsto (fun κ=>f κ-g κ) atTop (𝓝 (0:ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop (1:ℝ),hz.eventually (gt_mem_nhds hε)] with κ hκ hεκ
    have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
    have hm : 0 < 2/κ := by positivity
    have hR : 1 ≤ Real.exp (x/(2/κ)) := Real.one_le_exp_iff.mpr (by positivity)
    have hh := hbound κ hκ (Real.exp (x/(2/κ))) hR
    have hpow : (Real.exp (x/(2/κ)))^(-(2/κ))=Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      congr 1
      field_simp
    have hpow1 : (Real.exp (x/(2/κ)))^(-2-2/κ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
    have herr : |f κ-g κ| ≤ C/(2*(1+κ)) := by
      have hden : 0 < 2*(1+κ) := by positivity
      have heq : f κ-g κ =
          ((∫r in Ioi (Real.exp (x/(2/κ))),r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))-
            Real.exp (actualLogMoment κ)/(2/κ)*Real.exp (-x))/(2*(1+κ)) := by
        dsimp only [f,g]
        field_simp
      rw [heq,abs_div,abs_of_pos hden]
      apply div_le_div_of_nonneg_right _ hden.le
      rw [hpow] at hh
      exact hh.trans (by nlinarith [hC])
    simpa only [Real.dist_eq,sub_zero] using herr.trans_lt hεκ
  have hf : Tendsto f atTop (𝓝 (Real.exp (-x))) := by
    simpa only [sub_add_cancel,zero_add] using hfg.add hg
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with κ hκ
  have hmass := (massRatioParameter_masses globalSolution (zero_lt_one.trans_le hκ)).1
  change (∫r in Ioi (0:ℝ),r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))=2*(1+κ) at hmass
  dsimp only [f]
  rw [hmass]

end RadialShooting.ProfileEndpoints
