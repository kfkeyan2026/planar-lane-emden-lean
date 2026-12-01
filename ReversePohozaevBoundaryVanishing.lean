import ReversePohozaevMassThreshold
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_boundary_primitive_exists_small_radius
    {F : Plane → ℝ} (hFc : Continuous F)
    (hFn : ∀ x, 0 ≤ F x) (hFi : Integrable F)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ r : ℝ, A ≤ r ∧
      r ^ 2 * (∫ θ in -Real.pi..Real.pi,
        F (physicalCircle (0 : Plane) r θ)) < ε := by
  let J : ℝ → ℝ := fun r =>
    ∫ θ in -Real.pi..Real.pi, F (physicalCircle (0 : Plane) r θ)
  let g : ℝ → ℝ := fun r => r * J r
  let M : ℝ := ∫ x, F x
  have hM : 0 ≤ M := integral_nonneg hFn
  have hgc : Continuous g :=
    continuous_id.mul (actual_angular_integral_continuous hFc)
  by_contra h
  have hlower : ∀ r : ℝ, A ≤ r → ε ≤ r ^ 2 * J r := by
    intro r hr
    exact le_of_not_gt (fun hs => h ⟨r, hr, hs⟩)
  let T : ℝ := A * Real.exp (M / ε + 1)
  have hexp : 1 ≤ Real.exp (M / ε + 1) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hAT : A ≤ T := by
    dsimp [T]
    nlinarith
  have hT : 0 < T := hA.trans_le hAT
  have hki : IntervalIntegrable (fun r : ℝ => ε / r) volume A T := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div continuousOn_id
    intro r hr
    have hrA : A ≤ r := (uIcc_of_le hAT ▸ hr).1
    change r ≠ 0
    linarith
  have hlo :
      (∫ r in A..T, ε / r) ≤ ∫ r in A..T, g r := by
    apply intervalIntegral.integral_mono_on hAT hki
      (hgc.intervalIntegrable A T)
    intro r hr
    have hrpos : 0 < r := hA.trans_le hr.1
    apply (div_le_iff₀ hrpos).2
    have hh := hlower r hr.1
    dsimp [g]
    nlinarith [hh]
  have hlog :
      (∫ r in A..T, ε / r) =
        ε * (Real.log T - Real.log A) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hA hT,
      Real.log_div (ne_of_gt hT) (ne_of_gt hA)]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hgc.intervalIntegrable 0 A)
    (hgc.intervalIntegrable A T)
  have hball (t : ℝ) (ht : 0 ≤ t) :
      (∫ r in 0..t, g r) =
        ∫ x in closedBall (0 : Plane) t, F x := by
    exact (actual_disk_polar_integral hFc ht).symm
  rw [hball A hA.le, hball T hT.le] at hadd
  have hb :
      (∫ x in closedBall (0 : Plane) T, F x) ≤ M :=
    setIntegral_le_integral hFi (Eventually.of_forall hFn)
  have hbA : 0 ≤ ∫ x in closedBall (0 : Plane) A, F x :=
    integral_nonneg hFn
  have hlogT : Real.log T - Real.log A = M / ε + 1 := by
    dsimp [T]
    rw [Real.log_mul (ne_of_gt hA) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp]
    ring
  rw [hlog, hlogT] at hlo
  have hcancel : ε * (M / ε + 1) = M + ε := by
    field_simp
  rw [hcancel] at hlo
  linarith

theorem actual_nonradial_boundary_primitive_vanishing
    {F : Plane → ℝ} (hFc : Continuous F)
    (hFn : ∀ x, 0 ≤ F x) (hFi : Integrable F) :
    ∃ R : ℕ → ℝ,
      (∀ n, 1 ≤ R n) ∧
      Tendsto R atTop atTop ∧
      Tendsto
        (fun n => (R n) ^ 2 *
          (∫ θ in -Real.pi..Real.pi,
            F (physicalCircle (0 : Plane) (R n) θ)))
        atTop (nhds 0) := by
  classical
  have hex : ∀ n : ℕ, ∃ r : ℝ,
      (n : ℝ) + 1 ≤ r ∧
      r ^ 2 * (∫ θ in -Real.pi..Real.pi,
        F (physicalCircle (0 : Plane) r θ)) <
        ((n : ℝ) + 1)⁻¹ := by
    intro n
    apply actual_boundary_primitive_exists_small_radius hFc hFn hFi
    · positivity
    · positivity
  choose R hR using hex
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with n hnN
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    linarith
  have hRt : Tendsto R atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.tendsto_atTop.1 hn b] with n hnb
    exact hnb.trans (hR n).1
  have hu :
      Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hn
  have hθ : -Real.pi ≤ Real.pi := by
    linarith [Real.pi_pos]
  refine ⟨R, ?_, hRt, ?_⟩
  · intro n
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith [(hR n).1]
  · apply squeeze_zero
      (fun n => mul_nonneg (sq_nonneg (R n)) ?_)
      (fun n => (hR n).2.le) hu
    exact intervalIntegral.integral_nonneg hθ (fun θ _ => hFn _)

end RadialPower.ReversePohozaev
