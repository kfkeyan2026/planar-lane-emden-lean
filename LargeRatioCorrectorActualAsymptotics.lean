import LargeRatioCorrectorActualTailMoments
import LargeRatioCorrectorCoefficientBudget
import LargeRatioCorrectorMassBound
import LargeRatioCorrectorMassIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem prescribed_ratio_source_moment_asymptotics :
    ∃D C:ℝ,0<D ∧ 0<C ∧ ∀κ:ℝ,1≤κ →
      let sol := globalSolution (massRatioParameter globalSolution κ)
      let d := ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.u r)
      let c := ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.v r)
      let EV := ∫r in Ioi (0:ℝ),r*(Real.exp (sol.v r)*sol.v r)
      |d|≤D ∧ |Real.exp d-4|≤C/κ ∧ |c-κ^2|≤C*κ ∧ |EV+2*κ^2|≤C*κ := by
  obtain ⟨D,A,hD,hA,h⟩ := prescribed_ratio_actual_tail_moments
  obtain ⟨C,hC,hb⟩ := tail_moment_coefficient_budget hD.le hA.le
  refine ⟨D,C,hD,hC,?_⟩
  intro κ hκ sol d c EV
  have hh := h κ hκ
  exact ⟨hh.1,hb κ d (Real.exp d) c EV hκ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2⟩

/-- The actual first mass correction has its cubic leading term. All
source moments and the exact linearized Pohozaev identity are internal. -/
theorem prescribed_ratio_first_mass_correction_asymptotic :
    ∃C:ℝ,0<C ∧ ∀κ:ℝ,1≤κ →
      |(correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.1+
        2*κ^3|≤C*κ^2 := by
  obtain ⟨D,CE,hD,hCE,hsource⟩ := prescribed_ratio_source_moment_asymptotics
  obtain ⟨CU,hCU,hU⟩ := prescribed_ratio_u_energy_moment_bound
  obtain ⟨CB,hCB,hB⟩ := prescribed_ratio_second_mass_correction_bound
  refine ⟨CE+CU+CB+8,by positivity,?_⟩
  intro κ hκ
  have hκ0 : 0<κ := zero_lt_one.trans_le hκ
  have hκ2 : 1≤κ^2 := by nlinarith
  have hi : 0≤1/κ := by positivity
  have hi1 : 1/κ≤1 := (div_le_one hκ0).mpr hκ
  let sol := globalSolution (massRatioParameter globalSolution κ)
  let EV := ∫r in Ioi (0:ℝ),r*(Real.exp (sol.v r)*sol.v r)
  let EU := ∫r in Ioi (0:ℝ),r*(Real.exp (sol.u r)*sol.u r)
  let a1 := (correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.1
  let b1 := (correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.2
  have hEV : |EV+2*κ^2|≤CE*κ := (hsource κ hκ).2.2.2
  have hEU : |EU|≤CU := hU κ hκ
  have hb1 : |b1|≤CB := hB κ hκ
  have hid : a1+2*κ^3 = κ*(EV+2*κ^2)-2*κ*(1+κ)+
      (EU-2*(1+1/κ))-κ^2*b1 := by
    have hh := prescribed_ratio_first_corrector_mass_identity hκ
    change a1+κ^2*b1=κ*(EV-2*(1+κ))+(EU-2*(1+1/κ)) at hh
    linarith
  have h₁ : |κ*(EV+2*κ^2)|≤CE*κ^2 := by
    rw [abs_mul,abs_of_pos hκ0]
    convert! mul_le_mul_of_nonneg_left hEV hκ0.le using 1
    ring
  have h₂ : |2*κ*(1+κ)|≤4*κ^2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have h₃ : |EU-2*(1+1/κ)|≤(CU+4)*κ^2 := by
    have hh := abs_sub EU (2*(1+1/κ))
    rw [abs_of_nonneg (by positivity : 0≤2*(1+1/κ))] at hh
    have hb : |EU-2*(1+1/κ)|≤CU+4 := by linarith
    exact hb.trans (le_mul_of_one_le_right (by positivity) hκ2)
  have h₄ : |κ^2*b1|≤CB*κ^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    convert! mul_le_mul_of_nonneg_left hb1 (sq_nonneg κ) using 1
    ring
  change |a1+2*κ^3|≤(CE+CU+CB+8)*κ^2
  rw [hid]
  have ht₁ := abs_sub (κ*(EV+2*κ^2)) (2*κ*(1+κ))
  have ht₂ := abs_add_le (κ*(EV+2*κ^2)-2*κ*(1+κ)) (EU-2*(1+1/κ))
  have ht₃ := abs_sub (κ*(EV+2*κ^2)-2*κ*(1+κ)+(EU-2*(1+1/κ))) (κ^2*b1)
  nlinarith

end RadialShooting.LargeRatioCorrector
