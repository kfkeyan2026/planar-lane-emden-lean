import ProjectionActualRadialTail
import ProjectionLogRemainderJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionTail

/-- Genuine derivatives of the logarithmic remainders of the actual
finite IVP, on the original common compact parameter rectangle. -/
theorem uniform_actual_log_remainder_jets {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s, ∀ r ≥ 1,
      ContDiffAt ℝ 3 (logTailRemainder a.u (massA a) (tailC a)) r ∧
      ContDiffAt ℝ 3 (logTailRemainder a.v (massB a) (tailD a)) r ∧
      ∀ n ≤ 3,
      |iteratedDeriv n (logTailRemainder a.u (massA a) (tailC a)) r|+
      |iteratedDeriv n (logTailRemainder a.v (massB a) (tailD a)) r| ≤
        C*r^(2-m-(n:ℝ)) := by
  obtain ⟨P,D,hP,hD,ht⟩ := uniform_actual_radial_tail_through_three hJ hk₀ hm
  refine ⟨P,2*D,hP,by positivity,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hstart,hjets⟩ := ht p κ s hp hκ hs
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨h0,h1,h2,h3⟩ := hjets a r hr
  obtain ⟨hu,hv⟩ := powerSolution_contDiffAt_three a hp1 hq1 hr0
  have huj := logTailRemainder_jets_bound hr0 hu
    ((le_add_of_nonneg_right (abs_nonneg _)).trans h0)
    ((le_add_of_nonneg_right (abs_nonneg _)).trans h1)
    ((le_add_of_nonneg_right (abs_nonneg _)).trans h2)
    ((le_add_of_nonneg_right (abs_nonneg _)).trans h3)
  have hvj := logTailRemainder_jets_bound hr0 hv
    ((le_add_of_nonneg_left (abs_nonneg _)).trans h0)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans h1)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans h2)
    ((le_add_of_nonneg_left (abs_nonneg _)).trans h3)
  refine ⟨huj.1,hvj.1,?_⟩
  intro n hn
  have hh := add_le_add (huj.2 n hn) (hvj.2 n hn)
  nlinarith

end RadialPower.ProjectionTail

#print axioms RadialPower.ProjectionTail.uniform_actual_log_remainder_jets
