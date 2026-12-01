import FinitePowerQuadraticBounds
import PowerParameterCompactLipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialPower

theorem parameterPower_inverse_eq_source {p : ℝ} (hp : 0 < p) (z : ℝ) :
    parameterPower (1/p) z=powerSource p z := by
  simpa only [one_div_one_div] using parameterPower_eq_source (one_div_pos.mpr hp) z

/-- Actual finite-power solutions converge uniformly on each fixed radial
interval, uniformly in bounded central data. The quantitative rate is
1/p+1/q, with no assumed parameter continuity of the solution family. -/
theorem finite_power_local_entire_bound (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → |s| ≤ S →
      ∀ a : PowerSolution p q s, ∀ b : RadialShooting.Solution s,
      ∀ r ∈ Icc 0 R, |a.u r-b.u r|+|a.v r-b.v r| ≤ K*(1/p+1/q) := by
  let A := S+(1+Real.exp S)*R^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨δ,C,hδ,hC,hsource⟩ := parameterPower_compact_zero_error A hA
  let L := 1+Real.exp S
  let K := (1+R^2)*C*Real.exp (L*R^2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨δ,K,hδ,hK,?_⟩
  intro p q s hp hq hpd hqd hs a b r hr
  have hP : 0 ≤ 1/p := (one_div_pos.mpr hp).le
  have hQ : 0 ≤ 1/q := (one_div_pos.mpr hq).le
  have hb := pair_forcing_bound (a.equation_u.sub b.equation_u)
    (a.equation_v.sub b.equation_v) (C := L) (H := C*(1/p+1/q))
    hL (by positivity) hr.1 (fun t ht => ?_)
  · simp only [a.initial_u,b.initial_u,a.initial_v,b.initial_v,sub_self,abs_zero,
      add_zero,zero_add] at hb
    refine hb.trans ?_
    have hsq : r^2 ≤ R^2 := by nlinarith [hr.1,hr.2]
    have hex : Real.exp (L*r^2) ≤ Real.exp (L*R^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hL)
    calc
      r^2*(C*(1/p+1/q))*Real.exp (L*r^2)
          ≤ (1+R^2)*(C*(1/p+1/q))*Real.exp (L*R^2) := by gcongr; linarith
      _ = K*(1/p+1/q) := by dsimp [K]; ring
  · have htR : t ∈ Icc 0 R := ⟨ht.1,ht.2.trans hr.2⟩
    have hab := a.compact_argument_bounds hp hq hs htR
    have hfa : |powerSource p (a.v t)-Real.exp (a.v t)| ≤ C*(1/p) := by
      rw [← parameterPower_inverse_eq_source hp]
      exact hsource (1/p) (a.v t) ⟨hP,hpd⟩ (abs_le.mp hab.2)
    have hga : |powerSource q (a.u t)-Real.exp (a.u t)| ≤ C*(1/q) := by
      rw [← parameterPower_inverse_eq_source hq]
      exact hsource (1/q) (a.u t) ⟨hQ,hqd⟩ (abs_le.mp hab.1)
    have haU : a.u t ≤ S := (a.central_bounds t ht.1).1.trans ((le_abs_self s).trans hs)
    have hbU : b.u t ≤ S := (b.decrease_and_tendsto.2.2.1 t ht.1).1.trans ((le_abs_self s).trans hs)
    have hU := exp_difference_le haU hbU
    have hV := exp_difference_le (a.central_bounds t ht.1).2
      (b.decrease_and_tendsto.2.2.1 t ht.1).2
    rw [Real.exp_zero,one_mul] at hV
    have hfv := abs_sub_le (powerSource p (a.v t)) (Real.exp (a.v t)) (Real.exp (b.v t))
    have hgu := abs_sub_le (powerSource q (a.u t)) (Real.exp (a.u t)) (Real.exp (b.u t))
    simp only [neg_sub_neg,abs_sub_comm (Real.exp (b.v t)),abs_sub_comm (Real.exp (b.u t))]
    dsimp [L]
    nlinarith [abs_nonneg (a.u t-b.u t),
      mul_nonneg (Real.exp_pos S).le (abs_nonneg (a.v t-b.v t))]

end RadialPower

#print axioms RadialPower.parameterPower_inverse_eq_source
#print axioms RadialPower.finite_power_local_entire_bound
