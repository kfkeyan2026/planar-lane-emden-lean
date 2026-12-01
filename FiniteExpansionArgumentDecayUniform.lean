import FiniteExpansionArgumentDecay
import FiniteExpansionArgumentRegularity
import FiniteExpansionConstructedFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set PlanarRadial RadialShooting
open scoped ContDiff
noncomputable section

namespace RadialPower

theorem ExpansionParameterInterval.uniform_shifted_argument_decay {k₀ k₁ m l u H : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hm : 2 < m) (N : ℕ) (hH : 0 ≤ H) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p k s : ℝ,
      P ≤ p → k ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < k*p ∧ (N:ℝ) < p ∧ (N:ℝ) < k*p ∧
      ContDiff ℝ N (powerSource p) ∧ ContDiff ℝ N (powerSource (k*p)) ∧
      (∀ a : PowerSolution p (k*p) s, ∀ n ≤ N, ∀ r ≥ 0, ∀ x y : ℝ,
        |x| ≤ H → |y| ≤ H →
        |iteratedDeriv n (powerSource p) (a.v r+x)|+
          |iteratedDeriv n (powerSource (k*p)) (a.u r+y)| ≤ C*(1+r)^(-m)) := by
  obtain ⟨δ,C,hδ,hC,hN,hbound⟩ := finite_power_uniform_shifted_argument_decay globalSolution N
    hJ.endpoints.1 hJ.endpoints.2 (show 0 < m by linarith) hH hJ.marginA hJ.marginB
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨P,C,hP,hC,?_⟩
  intro p k s hp hk hs
  obtain ⟨hp1,hq1,hpd,hqd,_hs⟩ := hcut p k s hp hk.1 hs.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < k*p := zero_lt_one.trans hq1
  have hNp : (N:ℝ) < p := by
    apply (div_lt_one hp0).mp
    simpa only [mul_one_div] using
      (mul_le_mul_of_nonneg_left hpd (Nat.cast_nonneg N)).trans_lt hN
  have hNq : (N:ℝ) < k*p := by
    apply (div_lt_one hq0).mp
    simpa only [mul_one_div] using
      (mul_le_mul_of_nonneg_left hqd (Nat.cast_nonneg N)).trans_lt hN
  exact ⟨hp1,hq1,hNp,hNq,powerSource_argument_contDiff N hp0 hNp,
    powerSource_argument_contDiff N hq0 hNq,hbound p (k*p) s hp0 hq0 hpd hqd hs⟩

/-- An unconditional compact-ratio form with an actually constructed
solution, uniqueness, and all the requested bounded-shift derivatives. -/
theorem finite_expansion_constructed_shifted_argument_decay {k₀ k₁ m H : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (N : ℕ) (hH : 0 ≤ H)
    (hmUpper : m < min (2*(1+k₀)) (2*(1+1/k₁))) :
    ∃ l u P C : ℝ, ExpansionParameterInterval k₀ k₁ m l u ∧
      0 < P ∧ 0 < C ∧ ∀ p k s : ℝ,
      P ≤ p → k ∈ Icc k₀ k₁ → s ∈ Icc l u →
      ContDiff ℝ N (powerSource p) ∧ ContDiff ℝ N (powerSource (k*p)) ∧
      ∃ a : PowerSolution p (k*p) s,
        (∀ other : PowerSolution p (k*p) s, ∀ r ≥ 0,
          a.u r=other.u r ∧ a.v r=other.v r) ∧
        (∀ n ≤ N, ∀ r ≥ 0, ∀ x y : ℝ, |x| ≤ H → |y| ≤ H →
          |iteratedDeriv n (powerSource p) (a.v r+x)|+
            |iteratedDeriv n (powerSource (k*p)) (a.u r+y)| ≤ C*(1+r)^(-m)) := by
  obtain ⟨l,u,hJ⟩ := expansion_parameter_interval_exists hk₀ hk hm
    (lt_min_iff.mp hmUpper).1 (lt_min_iff.mp hmUpper).2
  obtain ⟨P,C,hP,hC,hbound⟩ := hJ.uniform_shifted_argument_decay hk₀ hm N hH
  refine ⟨l,u,P,C,hJ,hP,hC,?_⟩
  intro p k s hp hkI hs
  obtain ⟨hp1,hq1,_hNp,_hNq,hcp,hcq,ha⟩ := hbound p k s hp hkI hs
  let a := globalPowerSolution p (k*p) s hp1 hq1
  exact ⟨hcp,hcq,a,fun other => power_solution_unique hp1 hq1 a other,ha a⟩

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.uniform_shifted_argument_decay
#print axioms RadialPower.finite_expansion_constructed_shifted_argument_decay
