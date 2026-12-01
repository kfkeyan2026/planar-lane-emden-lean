import DiskEndpointInnerPowerIVP
import FinitePowerLocalLimit
import EndpointRadialParameter

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

theorem PowerSolution.compact_argument_bounds {p q τ T R r : ℝ}
    (a : PowerSolution p q τ) (hp : 0 < p) (hq : 0 < q)
    (hτ : 0 ≤ τ) (hT : τ ≤ T) (hr : r ∈ Icc 0 R) :
    |a.z r| ≤ (1+T)*R^2 ∧ |a.w r| ≤ (1+T)*R^2 := by
  have hh := a.quadratic_bounds hp hq hτ hr.1
  have hsq : r^2 ≤ R^2 := by nlinarith [hr.1,hr.2]
  have ht0 := hτ.trans hT
  have htR := mul_le_mul hT hsq (sq_nonneg r) ht0
  rw [abs_of_nonpos hh.2.1,abs_of_nonpos hh.2.2.2]
  constructor <;> nlinarith [sq_nonneg R,mul_nonneg ht0 (sq_nonneg R)]

/-- Actual local convergence to the endpoint IVP, uniformly for bounded
nonnegative tau, including its degenerate endpoint tau=0. -/
theorem local_value_bound (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀p q τ : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → 0 ≤ τ → τ ≤ T →
      ∀a : PowerSolution p q τ, ∀b : EndpointRadial.Solution τ,
      ∀r∈Icc 0 R,|a.z r-b.z r|+|a.w r-b.w r| ≤ K*(1/p+1/q) := by
  let A := (1+T)*R^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨δ,C,hδ,hC,hsource⟩ := parameterPower_compact_zero_error A hA
  let L := 1+T
  let D := L*C
  let K := (1+R^2)*D*Real.exp (L*R^2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := mul_pos hL hC
  refine ⟨δ,K,hδ,by dsimp [K]; positivity,?_⟩
  intro p q τ hp hq hpd hqd hτ hτT a b r hr
  have hP : 0 ≤ 1/p := (one_div_pos.mpr hp).le
  have hQ : 0 ≤ 1/q := (one_div_pos.mpr hq).le
  have hh := pair_forcing_bound (a.equation_z.sub b.equation_z)
    (a.equation_w.sub b.equation_w) (C:=L) (H:=D*(1/p+1/q))
    hL.le (by positivity) hr.1 (fun t ht => ?_)
  · simp only [a.initial_z,b.initial_z,a.initial_w,b.initial_w,sub_self,abs_zero,add_zero,zero_add] at hh
    refine hh.trans ?_
    have hsq : r^2 ≤ R^2 := by nlinarith [hr.1,hr.2]
    have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hL.le)
    calc
      r^2*(D*(1/p+1/q))*Real.exp (L*r^2) ≤ (1+R^2)*(D*(1/p+1/q))*Real.exp (L*R^2) := by
        gcongr
        linarith
      _ = K*(1/p+1/q) := by dsimp [K]; ring
  · have htR : t ∈ Icc 0 R := ⟨ht.1,ht.2.trans hr.2⟩
    have hab := a.compact_argument_bounds hp hq hτ hτT htR
    have hfa : |powerSource p (a.w t)-Real.exp (a.w t)| ≤ C*(1/p) := by
      rw [←parameterPower_inverse_eq_source hp]
      exact hsource (1/p) (a.w t) ⟨hP,hpd⟩ (abs_le.mp hab.2)
    have hga : |powerSource q (a.z t)-Real.exp (a.z t)| ≤ C*(1/q) := by
      rw [←parameterPower_inverse_eq_source hq]
      exact hsource (1/q) (a.z t) ⟨hQ,hqd⟩ (abs_le.mp hab.1)
    have hz := exp_difference_le (a.central_bounds hτ t ht.1).1 (b.central_bounds hτ t ht.1).1
    have hw := exp_difference_le (a.central_bounds hτ t ht.1).2 (b.central_bounds hτ t ht.1).2
    rw [Real.exp_zero,one_mul] at hz hw
    have hfw := (abs_sub_le (powerSource p (a.w t)) (Real.exp (a.w t)) (Real.exp (b.w t))).trans (add_le_add hfa hw)
    have hfz := (abs_sub_le (powerSource q (a.z t)) (Real.exp (a.z t)) (Real.exp (b.z t))).trans (add_le_add hga hz)
    simp only [neg_sub_neg,abs_sub_comm (Real.exp (b.w t)),
      ←mul_sub,abs_mul,abs_of_nonneg hτ,abs_sub_comm (Real.exp (b.z t))]
    have hτmul := mul_le_mul_of_nonneg_left hfz hτ
    have hTmul := mul_le_mul_of_nonneg_right hτT (add_nonneg (mul_nonneg hC.le hQ) (abs_nonneg (a.z t-b.z t)))
    have hTp := mul_nonneg hT (mul_nonneg hC.le hP)
    have hqw := mul_nonneg hT (abs_nonneg (a.w t-b.w t))
    dsimp [D,L]
    nlinarith [abs_nonneg (a.z t-b.z t),mul_nonneg hC.le hQ]

end DiskEndpointInner
