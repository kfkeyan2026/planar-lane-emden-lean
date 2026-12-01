import ProfileEndpointsMassDistribution

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.EndpointRadius
open ProfileEndpoints

def tailFraction (κ R : ℝ) : ℝ :=
  (∫r in Ioi R,r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))/
    (∫r in Ioi (0:ℝ),r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))

def tailCoordinate (κ R : ℝ) : ℝ := (2/κ)*Real.log R

/-- Actual normalized source tails satisfy a uniform error bound before both
the ratio and the cutoff are chosen. -/
theorem actual_tail_fraction_error_bound :
    ∃C : ℝ,0<C ∧ ∀κ≥1,∀R≥1,
      |tailFraction κ R-Real.exp (-tailCoordinate κ R)| ≤ C/(2*(1+κ))+
        |Real.exp (actualLogMoment κ)/((2/κ)*(2*(1+κ)))-1| := by
  obtain ⟨C,hC,hb⟩ := actual_prescribed_ratio_tail_mass
  refine ⟨C,hC,?_⟩
  intro κ hκ R hR
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hm : 0 < 2/κ := by positivity
  have ha : 0 < 2*(1+κ) := by positivity
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hmass := (massRatioParameter_masses globalSolution hκ0).1
  change (∫r in Ioi (0:ℝ),r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))=2*(1+κ) at hmass
  have he : R^(-(2/κ))=Real.exp (-tailCoordinate κ R) := by
    rw [Real.rpow_def_of_pos hR0,tailCoordinate]
    congr 1
    ring
  have hpow : R^(-2-2/κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  let A := Real.exp (actualLogMoment κ)/((2/κ)*(2*(1+κ)))
  let E := Real.exp (-tailCoordinate κ R)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by
    dsimp only [tailCoordinate]
    exact neg_nonpos.mpr (mul_nonneg hm.le (Real.log_nonneg hR)))
  have herr : |tailFraction κ R-A*E| ≤ C/(2*(1+κ)) := by
    have hh := hb κ hκ R hR
    rw [he] at hh
    unfold tailFraction
    rw [hmass]
    have hsub : (∫r in Ioi R,r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))/(2*(1+κ))-A*E =
        ((∫r in Ioi R,r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v r))-
          Real.exp (actualLogMoment κ)/(2/κ)*E)/(2*(1+κ)) := by
      dsimp only [A]
      field_simp
    rw [hsub,abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right (hh.trans (by nlinarith [hC])) ha.le
  have hc : |A*E-E| ≤ |A-1| := by
    rw [←sub_one_mul,abs_mul,abs_of_nonneg hE0]
    exact mul_le_of_le_one_right (abs_nonneg _) hE1
  exact (abs_sub_le (tailFraction κ R) (A*E) E).trans (add_le_add herr hc)

theorem actual_tail_fraction_error_tendsto (κ R : ℕ → ℝ)
    (hκ : Tendsto κ atTop atTop) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => tailFraction (κ n) (R n)-Real.exp (-tailCoordinate (κ n) (R n))) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hb⟩ := actual_tail_fraction_error_bound
  have ha : Tendsto (fun n => 2*(1+κ n)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop 1 hκ).const_mul_atTop (by norm_num)
  have h1 : Tendsto (fun n => C/(2*(1+κ n))) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop ha
  have h2 : Tendsto (fun n => |Real.exp (actualLogMoment (κ n))/((2/κ n)*(2*(1+κ n)))-1|) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,sub_self,abs_zero] using ((actual_tail_coefficient_tendsto.comp hκ).sub_const 1).abs
  have ht := h1.add h2
  simp only [add_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hκ.eventually_ge_atTop 1,hR.eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds hε)] with n hκn hRn hn
  simpa only [Real.dist_eq,sub_zero] using (hb (κ n) hκn (R n) hRn).trans_lt hn

theorem actual_tail_fraction_finite_coordinate (κ R : ℕ → ℝ)
    (hκ : Tendsto κ atTop atTop) (hR : Tendsto R atTop atTop)
    {x : ℝ} (hx : Tendsto (fun n => tailCoordinate (κ n) (R n)) atTop (𝓝 x)) :
    0 ≤ x ∧ Tendsto (fun n => tailFraction (κ n) (R n)) atTop (𝓝 (Real.exp (-x))) := by
  have hx0 : 0 ≤ x := ge_of_tendsto hx (by
    filter_upwards [hκ.eventually_gt_atTop 0,hR.eventually_ge_atTop 1] with n hκn hRn
    exact mul_nonneg (div_nonneg (by norm_num) hκn.le) (Real.log_nonneg hRn))
  refine ⟨hx0,?_⟩
  have he := Real.continuous_exp.continuousAt.tendsto.comp hx.neg
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using (actual_tail_fraction_error_tendsto κ R hκ hR).add he

theorem actual_tail_fraction_infinite_coordinate (κ R : ℕ → ℝ)
    (hκ : Tendsto κ atTop atTop) (hR : Tendsto R atTop atTop)
    (hx : Tendsto (fun n => tailCoordinate (κ n) (R n)) atTop atTop) :
    Tendsto (fun n => tailFraction (κ n) (R n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => Real.exp (-tailCoordinate (κ n) (R n))) atTop (𝓝 (0:ℝ)) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)
  simpa only [sub_add_cancel,add_zero] using (actual_tail_fraction_error_tendsto κ R hκ hR).add he

theorem actual_tail_fraction_zero_iff (κ R : ℕ → ℝ)
    (hκ : Tendsto κ atTop atTop) (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => tailFraction (κ n) (R n)) atTop (𝓝 0) ↔
      Tendsto (fun n => tailCoordinate (κ n) (R n)) atTop atTop := by
  constructor
  · intro ht
    have he : Tendsto (fun n => Real.exp (-tailCoordinate (κ n) (R n))) atTop (𝓝 (0:ℝ)) := by
      simpa only [sub_sub_cancel,sub_zero] using ht.sub (actual_tail_fraction_error_tendsto κ R hκ hR)
    apply tendsto_atTop.2
    intro b
    filter_upwards [he.eventually (gt_mem_nhds (Real.exp_pos (-b)))] with n hn
    have hh := Real.exp_lt_exp.mp hn
    linarith
  · exact actual_tail_fraction_infinite_coordinate κ R hκ hR

end RadialShooting.EndpointRadius
