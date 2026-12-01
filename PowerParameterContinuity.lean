import PowerNearUniform
import PowerParameterThreshold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- True joint differentiability relative to the physical half-plane,
including the removable parameter boundary and the positive-part threshold. -/
theorem parameterPower_contDiffWithinAt (N : ℕ) {p : ℝ×ℝ}
    (hr : 0 ≤ p.1) (hN : (N:ℝ)*p.1 < 1) :
    ContDiffWithinAt ℝ N (fun q : ℝ×ℝ => parameterPower q.1 q.2)
      {q | 0 ≤ q.1} p := by
  rcases eq_or_lt_of_le hr with h | h
  · have hp : p=(0,p.2) := Prod.ext h.symm rfl
    rw [hp]
    exact (parameterPower_contDiffWithinAt_zero p.2).of_le
      (WithTop.coe_le_coe.mpr (le_top : (N:ℕ∞) ≤ ⊤))
  · exact (parameterPower_contDiffAt_positive N h ((lt_div_iff₀ h).mpr hN)).contDiffWithinAt

/-- Continuity of the actual within-set jets, using the fixed half-plane,
not an artificial derivative chosen separately on each region. -/
theorem parameterPower_jets_continuousWithinAt (N n : ℕ) {p : ℝ×ℝ}
    (hn : n ≤ N) (hr : 0 ≤ p.1) (hN : (N:ℝ)*p.1 < 1) :
    ContinuousWithinAt
      (iteratedFDerivWithin ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2)
        {q | 0 ≤ q.1}) {q | 0 ≤ q.1} p :=
  (parameterPower_contDiffWithinAt N hr hN).continuousWithinAt_iteratedFDerivWithin
    parameter_halfplane_uniqueDiff (by exact_mod_cast hn) hr

theorem parameterPower_jets_continuousOn_strip (N n : ℕ) (ρ₀ C₀ : ℝ)
    (hn : n ≤ N) (hN : (N:ℝ)*ρ₀ < 1) :
    ContinuousOn
      (iteratedFDerivWithin ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2)
        {q | 0 ≤ q.1})
      {p : ℝ×ℝ | 0 ≤ p.1 ∧ p.1 ≤ ρ₀ ∧ p.2 ≤ C₀} := by
  intro p hp
  have hb : (N:ℝ)*p.1 < 1 :=
    (mul_le_mul_of_nonneg_left hp.2.1 (Nat.cast_nonneg N)).trans_lt hN
  exact (parameterPower_jets_continuousWithinAt N n hn hp.1 hb).mono (fun _ h => h.1)

/-- Coordinate mixed jets of the actual Frechet derivative. The first j
directions are rho and the remaining l directions are z. -/
def parameterPowerMixedJet (j l : ℕ) (p : ℝ×ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (j+l) (fun q : ℝ×ℝ => parameterPower q.1 q.2)
    {q | 0 ≤ q.1} p (fun i : Fin (j+l) => if i.val < j then (1,0) else (0,1))

theorem parameterPowerMixedJet_norm_le (j l : ℕ) (p : ℝ×ℝ) :
    |parameterPowerMixedJet j l p| ≤
      ‖iteratedFDerivWithin ℝ (j+l) (fun q : ℝ×ℝ => parameterPower q.1 q.2)
        {q | 0 ≤ q.1} p‖ := by
  unfold parameterPowerMixedJet
  rw [← Real.norm_eq_abs]
  apply ContinuousMultilinearMap.unit_le_opNorm
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  split_ifs <;> simp

theorem parameterPowerMixedJet_continuousOn_strip (N j l : ℕ) (ρ₀ C₀ : ℝ)
    (hjl : j+l ≤ N) (hN : (N:ℝ)*ρ₀ < 1) :
    ContinuousOn (parameterPowerMixedJet j l)
      {p : ℝ×ℝ | 0 ≤ p.1 ∧ p.1 ≤ ρ₀ ∧ p.2 ≤ C₀} := by
  exact (continuous_eval_const
    (fun i : Fin (j+l) => if i.val < j then ((1:ℝ),0) else (0,1))).comp_continuousOn
      (parameterPower_jets_continuousOn_strip N (j+l) ρ₀ C₀ hjl hN)

end RadialPower

#print axioms RadialPower.parameterPower_contDiffWithinAt
#print axioms RadialPower.parameterPower_jets_continuousWithinAt
#print axioms RadialPower.parameterPower_jets_continuousOn_strip
#print axioms RadialPower.parameterPowerMixedJet_norm_le
#print axioms RadialPower.parameterPowerMixedJet_continuousOn_strip
