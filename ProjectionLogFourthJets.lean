import ProjectionActualFourthTail
import ProjectionActualRemainderJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RadialPower.ProjectionTail

theorem log_fourth_derivative {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv (deriv Real.log))) r = -6 / r ^ 4 := by
  have he :
      deriv (deriv (deriv Real.log)) =ᶠ[𝓝 r]
        (fun t : ℝ => 2 / t ^ 3) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (log_derivative_jets ht).2.2
  have hpow :
      HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
    convert! (hasDerivAt_pow 3 r) using 1
  have hquot :
      HasDerivAt (fun t : ℝ => 2 / t ^ 3) (-6 / r ^ 4) r := by
    convert!
      (hasDerivAt_const r (2 : ℝ)).div hpow
        (pow_ne_zero 3 hr.ne') using 1
    field_simp [hr.ne']
    all_goals ring
  have hfourth := hquot.congr_of_eventuallyEq he
  exact hfourth.deriv

theorem logTailRemainder_fourth_jet_identity
    {w : ℝ → ℝ} {a c r : ℝ}
    (hr : 0 < r) (hw : ContDiffAt ℝ 4 w r) :
    ContDiffAt ℝ 4 (logTailRemainder w a c) r ∧
      iteratedDeriv 4 (logTailRemainder w a c) r =
        deriv (deriv (deriv (deriv w))) r - 6 * a / r ^ 4 := by
  have hl : ContDiffAt ℝ 4 Real.log r :=
    Real.contDiffAt_log.mpr hr.ne'
  have hmul : ContDiffAt ℝ 4 (fun t => a * Real.log t) r :=
    contDiffAt_const.mul hl
  have he :
      iteratedDeriv 4 (logTailRemainder w a c) r =
        iteratedDeriv 4 w r +
          a * iteratedDeriv 4 Real.log r -
          iteratedDeriv 4 (fun _ : ℝ => c) r := by
    unfold logTailRemainder
    rw [iteratedDeriv_fun_sub (hw.add hmul) contDiffAt_const]
    rw [iteratedDeriv_fun_add hw hmul]
    rw [iteratedDeriv_const_mul a hl]
  refine ⟨(hw.add hmul).sub contDiffAt_const, ?_⟩
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at he
  rw [log_fourth_derivative hr] at he
  simpa [iteratedDeriv_succ, iteratedDeriv_zero,
    div_eq_mul_inv, sub_eq_add_neg,
    mul_assoc, mul_comm, mul_left_comm] using he

theorem uniform_actual_log_remainder_four_jets
    {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      2 < p ∧ 2 < κ * p ∧ -(κ * p) < s ∧
      ∀ a : PowerSolution p (κ * p) s, ∀ r ≥ 1,
        ContDiffAt ℝ 4
          (logTailRemainder a.u (massA a) (tailC a)) r ∧
        ContDiffAt ℝ 4
          (logTailRemainder a.v (massB a) (tailD a)) r ∧
        ∀ n ≤ 4,
          |iteratedDeriv n
            (logTailRemainder a.u (massA a) (tailC a)) r| +
          |iteratedDeriv n
            (logTailRemainder a.v (massB a) (tailD a)) r| ≤
            C * r ^ (2 - m - (n : ℝ)) := by
  obtain ⟨P₀, D, hP₀, hD, hold⟩ :=
    uniform_actual_log_remainder_jets hJ hk₀ hm
  obtain ⟨P₁, E, _hP₁, hE, hfourth⟩ :=
    uniform_actual_fourth_radial_tail hJ hk₀ hm
  refine ⟨max P₀ P₁, D + E,
    hP₀.trans_le (le_max_left P₀ P₁), by positivity, ?_⟩
  intro p κ s hp hκ hs
  have hp₀ : P₀ ≤ p := (le_max_left P₀ P₁).trans hp
  have hp₁ : P₁ ≤ p := (le_max_right P₀ P₁).trans hp
  obtain ⟨_hpOld, _hqOld, _hstartOld, hjets⟩ :=
    hold p κ s hp₀ hκ hs
  obtain ⟨hp2, hq2, hstart, htail⟩ :=
    hfourth p κ s hp₁ hκ hs
  refine ⟨hp2, hq2, hstart, ?_⟩
  intro a r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨hu, hv⟩ :=
    powerSolution_contDiffAt_four a hp2 hq2 hr0
  obtain ⟨huSmooth, huFourth⟩ :=
    logTailRemainder_fourth_jet_identity
      (a := massA a) (c := tailC a) hr0 hu
  obtain ⟨hvSmooth, hvFourth⟩ :=
    logTailRemainder_fourth_jet_identity
      (a := massB a) (c := tailD a) hr0 hv
  obtain ⟨_huOld, _hvOld, hbound⟩ := hjets a r hr
  refine ⟨huSmooth, hvSmooth, ?_⟩
  intro n hn
  by_cases hn3 : n ≤ 3
  · calc
      _ ≤ D * r ^ (2 - m - (n : ℝ)) := hbound n hn3
      _ ≤ (D + E) * r ^ (2 - m - (n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hE.le)
          (Real.rpow_nonneg hr0.le _)
  · have hn4 : n = 4 := by omega
    subst n
    have hexp : (2 : ℝ) - m - (4 : ℝ) = -m - 2 := by ring
    rw [huFourth, hvFourth]
    change
      |deriv (deriv (deriv (deriv a.u))) r - 6 * massA a / r ^ 4| +
      |deriv (deriv (deriv (deriv a.v))) r - 6 * massB a / r ^ 4| ≤
        (D + E) * r ^ (2 - m - (4 : ℝ))
    rw [hexp]
    calc
      _ ≤ E * r ^ (-m - 2) := htail a r hr
      _ ≤ (D + E) * r ^ (-m - 2) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hD.le)
          (Real.rpow_nonneg hr0.le _)

end RadialPower.ProjectionTail
