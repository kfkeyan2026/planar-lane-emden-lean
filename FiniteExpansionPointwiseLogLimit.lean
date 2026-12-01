import FinitePowerWeightedSourceLimit
import RadialLogParameterContinuity
import RadialMassCoordinateBasic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

/-- Pointwise form of the global logarithmic limit. Derived directly from
the actual Volterra identities, without relying on a totalized supremum. -/
theorem finite_power_pointwise_log_limit (family : ∀ s, RadialShooting.Solution s)
    {l u m : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hm : 2 < m) (hA : m < shootingMassA family u) (hB : m < shootingMassB family l)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → s ∈ Icc l u →
      ∀ a : PowerSolution p q s, ∀ r ≥ 0,
      |a.u r-(family s).u r| ≤ ε*radialLogWeight r ∧
      |a.v r-(family s).v r| ≤ ε*radialLogWeight r := by
  obtain ⟨δ,hδ,hsrc⟩ := finite_power_weighted_source_limit family hl hu hm hA hB hε
  refine ⟨δ,hδ,?_⟩
  intro p q s hp hq hpd hqd hs a r hr
  let E := fun t => |powerSource p (a.v t)-Real.exp ((family s).v t)|+
    |powerSource q (a.u t)-Real.exp ((family s).u t)|
  have hlim := hsrc p q s hp hq hpd hqd hs a
  have hE (t : ℝ) (_ht : 0 < t) : 0 ≤ E t := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hu' := (a.equation_u.sub (family s).equation_u).log_growth_of_majorant hE hlim.1
    (fun t _ => by
      have he : -powerSource p (a.v t)- -Real.exp ((family s).v t) =
          -(powerSource p (a.v t)-Real.exp ((family s).v t)) := by ring
      rw [he,abs_neg]
      exact le_add_of_nonneg_right (abs_nonneg _)) hr
  have hv' := (a.equation_v.sub (family s).equation_v).log_growth_of_majorant hE hlim.1
    (fun t _ => by
      have he : -powerSource q (a.u t)- -Real.exp ((family s).u t) =
          -(powerSource q (a.u t)-Real.exp ((family s).u t)) := by ring
      rw [he,abs_neg]
      exact le_add_of_nonneg_left (abs_nonneg _)) hr
  simp only [a.initial_u,(family s).initial_u,sub_self,abs_zero,zero_add] at hu'
  simp only [a.initial_v,(family s).initial_v,sub_self,abs_zero,zero_add] at hv'
  exact ⟨hu'.trans (mul_le_mul_of_nonneg_right hlim.2 (radialLogWeight_pos hr).le),
    hv'.trans (mul_le_mul_of_nonneg_right hlim.2 (radialLogWeight_pos hr).le)⟩

end RadialPower

#print axioms RadialPower.finite_power_pointwise_log_limit
