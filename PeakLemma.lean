import PeakComparison
import PeakLogBalance
import TorsionNorm

open Set

namespace PlanarPDE

theorem Solution.pde_log_balance_ordered {D : Domain} {p q : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hpq : p ≤ q) :
    0 ≤ (q+1)*Real.log (peak D s.u)-(p+1)*Real.log (peak D s.v) ∧
      (q+1)*Real.log (peak D s.u)-(p+1)*Real.log (peak D s.v) ≤
        Real.log ((q+1)/(p+1)) := by
  have h := s.peak_power_sandwich (by linarith : 0 < p) hpq
  exact peak_log_balance_ordered (peak_pos D s.continuous_u s.positive_u)
    (peak_pos D s.continuous_v s.positive_v) hp hpq h.1 h.2

theorem Solution.pde_log_balance_general {D : Domain} {p q : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hq : 1 < q) :
    |(q+1)*Real.log (uniformNorm D s.u)-(p+1)*Real.log (uniformNorm D s.v)| ≤
      |Real.log ((q+1)/(p+1))| ∧
    (p ≤ q → 0 ≤ (q+1)*Real.log (uniformNorm D s.u)-(p+1)*Real.log (uniformNorm D s.v)) ∧
    (q ≤ p → (q+1)*Real.log (uniformNorm D s.u)-(p+1)*Real.log (uniformNorm D s.v) ≤ 0) := by
  rw [s.uniformNorm_u,s.uniformNorm_v]
  apply peak_log_balance_general (peak_pos D s.continuous_u s.positive_u)
    (peak_pos D s.continuous_v s.positive_v) hp hq
  · intro hpq
    exact s.peak_power_sandwich (by linarith) hpq
  · intro hqp
    exact s.exchange.peak_power_sandwich (by linarith) hqp

/-- The pointwise, maximum-power and ordered logarithmic conclusions of
Lemma 5.1, for actual positive classical Dirichlet solutions. -/
theorem Solution.pointwise_and_maximum_value_comparisons {D : Domain} {p q : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hpq : p ≤ q) :
    (∀ x ∈ closure D.region,
      ((q+1)/(p+1))^(-1/(p+1))*(s.u x)^((q+1)/(p+1)) ≤ s.v x ∧
      s.v x ≤ (uniformNorm D s.u)^((q+1)/(p+1)-1)*s.u x) ∧
    ((uniformNorm D s.v)^(p+1) ≤ (uniformNorm D s.u)^(q+1) ∧
      (uniformNorm D s.u)^(q+1) ≤ ((q+1)/(p+1))*(uniformNorm D s.v)^(p+1)) ∧
    (0 ≤ (q+1)*Real.log (uniformNorm D s.u)-(p+1)*Real.log (uniformNorm D s.v) ∧
      (q+1)*Real.log (uniformNorm D s.u)-(p+1)*Real.log (uniformNorm D s.v) ≤
        Real.log ((q+1)/(p+1))) := by
  rw [s.uniformNorm_u,s.uniformNorm_v]
  exact ⟨s.peak_pointwise_comparison (by linarith) hpq,
    s.peak_power_sandwich (by linarith) hpq,s.pde_log_balance_ordered hp hpq⟩

/-- The arbitrary-exponent and torsion conclusions in the same original
lemma. No comparison estimate is part of the input structures. -/
theorem Solution.arbitrary_exponent_and_torsion_comparisons {D : Domain} {p q : ℝ}
    (s : Solution D p q) (t : Torsion D) (hp : 1 < p) (hq : 1 < q) :
    (|(q+1)*Real.log (uniformNorm D s.u)-(p+1)*Real.log (uniformNorm D s.v)| ≤
      |Real.log ((q+1)/(p+1))| ∧
    (p ≤ q → 0 ≤ (q+1)*Real.log (uniformNorm D s.u)-(p+1)*Real.log (uniformNorm D s.v)) ∧
    (q ≤ p → (q+1)*Real.log (uniformNorm D s.u)-(p+1)*Real.log (uniformNorm D s.v) ≤ 0)) ∧
    (0 < uniformNorm D t.τ ∧
      (uniformNorm D t.τ)^(-(p+1)/(p*q-1)) ≤ uniformNorm D s.u ∧
      (uniformNorm D t.τ)^(-(q+1)/(p*q-1)) ≤ uniformNorm D s.v) := by
  exact ⟨s.pde_log_balance_general hp hq,t.uniformNorm_pos,s.torsion_norm_lower_bounds t hp hq⟩

end PlanarPDE

#print axioms PlanarPDE.Solution.pde_log_balance_ordered
#print axioms PlanarPDE.Solution.pde_log_balance_general
#print axioms PlanarPDE.Solution.pointwise_and_maximum_value_comparisons
#print axioms PlanarPDE.Solution.arbitrary_exponent_and_torsion_comparisons
