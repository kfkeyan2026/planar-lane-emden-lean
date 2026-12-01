import LargeRatioCorrectorActualProfileTail
import LargeRatioCorrectorExponentialTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.ProfileEndpoints
open LargeRatioCorrector

theorem power_tail_integral {m R:ℝ} (hm:0 < m) (hR:0 < R) :
    IntegrableOn (fun r:ℝ=>r^(-1-m)) (Ioi R) ∧
      (∫r in Ioi R,r^(-1-m))=R^(-m)/m := by
  refine ⟨integrableOn_Ioi_rpow_of_lt (by linarith) hR,?_⟩
  rw [integral_Ioi_rpow_of_lt (by linarith : -1-m < -1) hR]
  rw [show -1-m+1 = -m by ring]
  field_simp

/-- Integrating the genuine logarithmic tail preserves its uniform
inverse-power remainder at every lower cutoff, not only at one. -/
theorem logarithmic_tail_mass_error {D K:ℝ} (hD:0 ≤ D) (hK:0 ≤ K) :
    ∃C:ℝ,0 < C ∧ ∀(w:ℝ→ℝ) (b d:ℝ),2 < b → b ≤ 4 → |d| ≤ D →
      IntegrableOn (fun r=>r*Real.exp (w r)) (Ioi 0) →
      (∀r≥1,|w r+b*Real.log r-d| ≤ K/r^2) → ∀R≥1,
      |(∫r in Ioi R,r*Real.exp (w r))-Real.exp d/(b-2)*R^(2-b)| ≤ C*R^(-b) := by
  let B := Real.exp (D+K)*K
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B+1,by positivity,?_⟩
  intro w b d hb hb4 hd hi ht R hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hb0 : 0 < b := by linarith
  have hm : 0 < b-2 := by linarith
  have hfi : IntegrableOn (fun r=>r*Real.exp (w r)) (Ioi R) := hi.mono_set (Ioi_subset_Ioi hR0.le)
  have hmod : IntegrableOn (fun r:ℝ=>Real.exp d*r^(1-b)) (Ioi R) := by
    change Integrable (fun r:ℝ=>Real.exp d*r^(1-b)) (volume.restrict (Ioi R))
    have hi0 : Integrable (fun r:ℝ=>r^(-1-(b-2))) (volume.restrict (Ioi R)) :=
      (power_tail_integral hm hR0).1
    have hh := hi0.const_mul (Real.exp d)
    rw [show -1-(b-2)=1-b by ring] at hh
    exact hh
  have hmodel : (∫r in Ioi R,Real.exp d*r^(1-b))=Real.exp d/(b-2)*R^(2-b) := by
    rw [integral_const_mul]
    have hh := (power_tail_integral hm hR0).2
    rw [show -1-(b-2)=1-b by ring,show -(b-2)=2-b by ring] at hh
    rw [hh]
    ring
  have hpoint (r:ℝ) (hr:r∈Ioi R) :
      |r*Real.exp (w r)-Real.exp d*r^(1-b)| ≤ B*r^(-1-b) := by
    have hr1 : 1 ≤ r := hR.trans hr.le
    have hr0 : 0 < r := hR0.trans hr
    have he := (logarithmic_tail_exponential_errors hr1 hb.le hb4 hD hK hd (ht r hr1)).1
    have hm' : r*(Real.exp d*r^(-b))=Real.exp d*r^(1-b) := by
      rw [show 1-b=(1:ℝ)+(-b) by ring,Real.rpow_add hr0,Real.rpow_one]
      ring
    rw [←hm',←mul_sub,abs_mul,abs_of_pos hr0]
    calc
      r*|Real.exp (w r)-Real.exp d*r^(-b)| ≤ r*(B*r^(-b-2)) :=
        mul_le_mul_of_nonneg_left he hr0.le
      _=B*r^(-1-b) := by
        rw [show -1-b=(1:ℝ)+(-b-2) by ring,Real.rpow_add hr0,Real.rpow_one]
        ring
  have hdif := hfi.sub hmod
  have hpow := power_tail_integral hb0 hR0
  have herr : |(∫r in Ioi R,r*Real.exp (w r))-Real.exp d/(b-2)*R^(2-b)| ≤
      B*(R^(-b)/b) := by
    rw [←hmodel,←integral_sub hfi hmod]
    apply abs_integral_le_integral_abs.trans
    calc
      (∫r in Ioi R,|(fun t=>t*Real.exp (w t)-Real.exp d*t^(1-b)) r|) ≤
          ∫r in Ioi R,B*r^(-1-b) := by
        apply integral_mono_ae hdif.abs (hpow.1.const_mul B)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact hpoint r hr
      _=B*(R^(-b)/b) := by rw [integral_const_mul,hpow.2]
  apply herr.trans
  have hpow0 : 0 ≤ R^(-b) := Real.rpow_nonneg hR0.le _
  calc
    B*(R^(-b)/b) ≤ B*R^(-b) := mul_le_mul_of_nonneg_left (div_le_self hpow0 (by linarith)) hB
    _≤(B+1)*R^(-b) := mul_le_mul_of_nonneg_right (by linarith) hpow0

/-- The literal prescribed-ratio source has the true tail-mass formula,
with a common constant before both kappa and the physical cutoff. -/
theorem actual_prescribed_ratio_tail_mass :
    ∃C:ℝ,0 < C ∧ ∀κ:ℝ,1 ≤ κ →
      let sol := globalSolution (massRatioParameter globalSolution κ)
      let d := ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.u r)
      ∀R≥1,|(∫r in Ioi R,r*Real.exp (sol.v r))-
        Real.exp d/(2/κ)*R^(-(2/κ))| ≤ C*R^(-2-2/κ) := by
  obtain ⟨D,hD,htail⟩ := prescribed_ratio_v_uniform_log_tail
  obtain ⟨C,hC,hbound⟩ := logarithmic_tail_mass_error hD.le (by norm_num : (0:ℝ)≤64)
  refine ⟨C,hC,?_⟩
  intro κ hκ sol d R hR
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hb : 2 < 2*(1+1/κ) := by
    have hi : 0 < 1/κ := by positivity
    linarith
  have hb4 : 2*(1+1/κ) ≤ 4 := by
    have hi := (div_le_one hκ0).mpr hκ
    linarith
  have hi := (massRatioParameter_spec globalSolution hκ0).1.2
  have hh := hbound sol.v (2*(1+1/κ)) d hb hb4 (htail κ hκ).1 hi (htail κ hκ).2 R hR
  simpa only [show 2*(1+1/κ)-2=2/κ by ring,
    show 2-2*(1+1/κ)=-(2/κ) by ring,show -(2*(1+1/κ)) = -2-2/κ by ring] using hh

end RadialShooting.ProfileEndpoints
