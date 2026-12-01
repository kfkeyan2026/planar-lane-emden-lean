import LargeRatioCorrectorActualLambda

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector
open RadialPower RadialPower.Matching

private theorem bounded_div_atTop_zero {f : ℝ → ℝ} {C : ℝ}
    (h : ∀κ : ℝ, 1 ≤ κ → |f κ| ≤ C) :
    Tendsto (fun κ => f κ / κ) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun κ : ℝ => C / κ) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le hκ)]
  exact div_le_div_of_nonneg_right (h κ hκ) (by linarith)

theorem actual_radialB_large_ratio_limit :
    Tendsto radialB atTop (𝓝 2) := by
  have hh : Tendsto (fun κ : ℝ => 2*(1+1/κ)) atTop (𝓝 2) := by
    convert! tendsto_const_nhds.mul (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun κ : ℝ => 1/κ) atTop (𝓝 0))) using 1
    norm_num
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  exact (massRatioParameter_masses globalSolution (zero_lt_one.trans_le hκ)).2.symm

theorem actual_normalized_radialLambda_limit :
    Tendsto (fun κ => radialLambda κ/κ) atTop (𝓝 (1/2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := actual_radialLambda_large_ratio_bound
  have hh := (bounded_div_atTop_zero h).add_const (1/2 : ℝ)
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  have hn : κ ≠ 0 := ne_of_gt (zero_lt_one.trans_le hκ)
  field_simp
  ring

theorem actual_radialJv_large_ratio_bound :
    ∃C : ℝ, 0 < C ∧ ∀κ : ℝ, 1 ≤ κ → |radialJv κ| ≤ C := by
  obtain ⟨D,CE,hD,hCE,hd⟩ := prescribed_ratio_source_moment_asymptotics
  obtain ⟨B,hB,hb⟩ := prescribed_ratio_second_mass_correction_bound
  refine ⟨D+B,by positivity,?_⟩
  intro κ hκ
  have hk : 0 < κ := zero_lt_one.trans_le hκ
  have hBe : radialB κ=2*(1+1/κ) := (massRatioParameter_masses globalSolution hk).2
  have hBn : 1 ≤ radialB κ := by
    rw [hBe]
    have hi : 0 ≤ 1/κ := by positivity
    linarith
  have hBp : 0 < radialB κ := zero_lt_one.trans_le hBn
  have hd' : |(entireCoefficientMap globalSolution
      (massRatioParameter globalSolution κ)).2.2| ≤ D := by
    simpa only [entireCoefficientMap_eq_integrals] using (hd κ hκ).1
  have hb' : |(correctorMomentFamily globalSolution κ
      (massRatioParameter globalSolution κ)).1.2/radialB κ| ≤ B := by
    rw [abs_div,abs_of_pos hBp]
    exact (div_le_iff₀ hBp).mpr ((hb κ hκ).trans
      (le_mul_of_one_le_right hB.le hBn))
  exact (abs_sub _ _).trans (add_le_add hd' hb')

theorem actual_normalized_radialJv_limit :
    Tendsto (fun κ => radialJv κ/κ) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := actual_radialJv_large_ratio_bound
  exact bounded_div_atTop_zero h

end RadialShooting.LargeRatioCorrector
