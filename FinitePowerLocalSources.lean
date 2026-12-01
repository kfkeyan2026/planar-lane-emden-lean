import FinitePowerLocalLimit
import RadialMassAverageBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialPower

theorem finite_power_local_source_bound (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → |s| ≤ S →
      ∀ a : PowerSolution p q s, ∀ b : RadialShooting.Solution s,
      ∀ r ∈ Icc 0 R,
      |powerSource p (a.v r)-Real.exp (b.v r)|+
        |powerSource q (a.u r)-Real.exp (b.u r)| ≤ K*(1/p+1/q) := by
  obtain ⟨δ₁,K₁,hδ₁,hK₁,hval⟩ := finite_power_local_entire_bound S R hS hR
  let A := S+(1+Real.exp S)*R^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨δ₂,K₂,hδ₂,hK₂,hsrc⟩ := parameterPower_compact_zero_error A hA
  let L := 1+Real.exp S
  let K := K₂+L*K₁
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min δ₁ δ₂,K,lt_min hδ₁ hδ₂,hK,?_⟩
  intro p q s hp hq hpd hqd hs a b r hr
  have hP := (one_div_pos.mpr hp).le
  have hQ := (one_div_pos.mpr hq).le
  have hvalue := hval p q s hp hq (hpd.trans (min_le_left _ _))
    (hqd.trans (min_le_left _ _)) hs a b r hr
  have hab := a.compact_argument_bounds hp hq hs hr
  have hfa : |powerSource p (a.v r)-Real.exp (a.v r)| ≤ K₂*(1/p) := by
    rw [← parameterPower_inverse_eq_source hp]
    exact hsrc (1/p) (a.v r) ⟨hP,hpd.trans (min_le_right _ _)⟩ (abs_le.mp hab.2)
  have hga : |powerSource q (a.u r)-Real.exp (a.u r)| ≤ K₂*(1/q) := by
    rw [← parameterPower_inverse_eq_source hq]
    exact hsrc (1/q) (a.u r) ⟨hQ,hqd.trans (min_le_right _ _)⟩ (abs_le.mp hab.1)
  have hU := exp_difference_le
    ((a.central_bounds r hr.1).1.trans ((le_abs_self s).trans hs))
    ((b.decrease_and_tendsto.2.2.1 r hr.1).1.trans ((le_abs_self s).trans hs))
  have hV := exp_difference_le (a.central_bounds r hr.1).2
    (b.decrease_and_tendsto.2.2.1 r hr.1).2
  rw [Real.exp_zero,one_mul] at hV
  have hfv := abs_sub_le (powerSource p (a.v r)) (Real.exp (a.v r)) (Real.exp (b.v r))
  have hgu := abs_sub_le (powerSource q (a.u r)) (Real.exp (a.u r)) (Real.exp (b.u r))
  have hpre : |powerSource p (a.v r)-Real.exp (b.v r)|+
      |powerSource q (a.u r)-Real.exp (b.u r)| ≤
      K₂*(1/p+1/q)+L*(|a.u r-b.u r|+|a.v r-b.v r|) := by
    dsimp [L]
    nlinarith [abs_nonneg (a.u r-b.u r),
      mul_nonneg (Real.exp_pos S).le (abs_nonneg (a.v r-b.v r))]
  calc
    _ ≤ K₂*(1/p+1/q)+L*(|a.u r-b.u r|+|a.v r-b.v r|) := hpre
    _ ≤ K₂*(1/p+1/q)+L*(K₁*(1/p+1/q)) := by gcongr
    _ = K*(1/p+1/q) := by dsimp [K]; ring

theorem finite_power_local_flux_bound (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → |s| ≤ S →
      ∀ a : PowerSolution p q s, ∀ b : RadialShooting.Solution s,
      ∀ r ∈ Icc 0 R,
      |(-r*a.du r)-(-r*b.du r)| ≤ K*(1/p+1/q) ∧
      |(-r*a.dv r)-(-r*b.dv r)| ≤ K*(1/p+1/q) := by
  obtain ⟨δ,C,hδ,hC,hsrc⟩ := finite_power_local_source_bound S R hS hR
  let K := C*(1+R^2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨δ,K,hδ,hK,?_⟩
  intro p q s hp hq hpd hqd hs a b r hr
  have hSbound := hsrc p q s hp hq hpd hqd hs a b
  have hH : 0 ≤ C*(1/p+1/q) := by positivity
  have hsq : r^2 ≤ R^2 := by nlinarith [hr.1,hr.2]
  have hu := radialMass_difference_bound
    (powerSource_continuous hp |>.comp_continuousOn a.equation_v.continuous)
    (Real.continuous_exp.comp_continuousOn b.equation_v.continuous)
    hr.1 (H := C*(1/p+1/q)) (fun t ht => by
      simp only [Function.comp_apply]
      have hh := hSbound t ⟨ht.1,ht.2.trans hr.2⟩
      linarith [abs_nonneg (powerSource q (a.u t)-Real.exp (b.u t))])
  have hv := radialMass_difference_bound
    (powerSource_continuous hq |>.comp_continuousOn a.equation_u.continuous)
    (Real.continuous_exp.comp_continuousOn b.equation_u.continuous)
    hr.1 (H := C*(1/p+1/q)) (fun t ht => by
      simp only [Function.comp_apply]
      have hh := hSbound t ⟨ht.1,ht.2.trans hr.2⟩
      linarith [abs_nonneg (powerSource p (a.v t)-Real.exp (b.v t))])
  have hau := a.equation_u.neg.flux hr.1
  have hav := a.equation_v.neg.flux hr.1
  have hbu := b.negative_equation_u.flux hr.1
  have hbv := b.negative_equation_v.flux hr.1
  simp only [neg_neg] at hau hav
  have hau' : -r*a.du r=radialMass (powerSource p ∘ a.v) r := by
    simpa only [neg_mul,mul_neg,radialMass,Function.comp_apply] using hau
  have hav' : -r*a.dv r=radialMass (powerSource q ∘ a.u) r := by
    simpa only [neg_mul,mul_neg,radialMass,Function.comp_apply] using hav
  have hbu' : -r*b.du r=radialMass (Real.exp ∘ b.v) r := by
    simpa only [neg_mul,mul_neg,radialMass,Function.comp_apply] using hbu
  have hbv' : -r*b.dv r=radialMass (Real.exp ∘ b.u) r := by
    simpa only [neg_mul,mul_neg,radialMass,Function.comp_apply] using hbv
  have hcoef : C*(1/p+1/q)*r^2/2 ≤ K*(1/p+1/q) := by
    dsimp [K]
    have hh := mul_le_mul_of_nonneg_left (show r^2/2 ≤ 1+R^2 by nlinarith) hH
    nlinarith
  constructor
  · rw [hau',hbu']; exact hu.trans hcoef
  · rw [hav',hbv']; exact hv.trans hcoef

end RadialPower

#print axioms RadialPower.finite_power_local_source_bound
#print axioms RadialPower.finite_power_local_flux_bound
