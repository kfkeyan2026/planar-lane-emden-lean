import PaperLocalGreenSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.LeastEnergy.Actual
open scoped Topology
namespace PlanarArxiv.Regularity

def orderedSolution {D : Domain} {p q : ℝ} (Z : Solution D p q) :
    Solution D (min p q) (max p q) where
  u := if p ≤ q then Z.u else Z.v
  v := if p ≤ q then Z.v else Z.u
  continuous_u := by split_ifs <;> first | exact Z.continuous_u | exact Z.continuous_v
  continuous_v := by split_ifs <;> first | exact Z.continuous_v | exact Z.continuous_u
  smooth_u := by split_ifs <;> first | exact Z.smooth_u | exact Z.smooth_v
  smooth_v := by split_ifs <;> first | exact Z.smooth_v | exact Z.smooth_u
  positive_u := by split_ifs <;> first | exact Z.positive_u | exact Z.positive_v
  positive_v := by split_ifs <;> first | exact Z.positive_v | exact Z.positive_u
  boundary_u := by split_ifs <;> first | exact Z.boundary_u | exact Z.boundary_v
  boundary_v := by split_ifs <;> first | exact Z.boundary_v | exact Z.boundary_u
  equation_u := by
    by_cases h : p ≤ q
    · simpa only [if_pos h,min_eq_left h] using Z.equation_u
    · simpa only [if_neg h,min_eq_right (le_of_not_ge h)] using Z.equation_v
  equation_v := by
    by_cases h : p ≤ q
    · simpa only [if_pos h,max_eq_right h] using Z.equation_v
    · simpa only [if_neg h,max_eq_left (le_of_not_ge h)] using Z.equation_u

theorem orderedSolution_sum {D : Domain} {p q : ℝ} (Z : Solution D p q) (x : PlanarPDE.Plane) :
    (orderedSolution Z).u x+(orderedSolution Z).v x = Z.u x+Z.v x := by
  by_cases h : p ≤ q
  · simp [orderedSolution,h]
  · simp [orderedSolution,h,add_comm]

theorem orderedSolution_energy {D : Domain} {p q : ℝ} (Z : Solution D p q) :
    solutionEnergy (orderedSolution Z) = solutionEnergy Z := by
  by_cases h : p ≤ q
  · simp [solutionEnergy,orderedSolution,h]
  · simpa only [solutionEnergy,orderedSolution,if_neg h,Solution.exchange] using
      LeastEnergy.solutionEnergy_exchange Z

theorem ordered_harmonic (p q : ℝ) : P (min p q) (max p q) = P p q := by
  rcases le_total p q with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    unfold P
    ring

/-- Simultaneous smallness of both local energy measures removes any
restriction on the exponent ratio or on how often their ordering changes. -/
theorem local_smallness_all_paths (D : Domain) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B r : ℝ, 0 < r → ∃ K : ℝ, 0 < K ∧
      ∀ p q : ℕ → ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ Z : ∀ n, Solution D (p n) (q n),
      (∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B) →
      ∀ a : PlanarPDE.Plane,
      (∀ᶠ n in atTop,
        P (p n) (q n)*(∫ x in D.region∩Metric.ball a (4*r), ((Z n).v x)^(p n+1)) ≤ ε ∧
        P (p n) (q n)*(∫ x in D.region∩Metric.ball a (4*r), ((Z n).u x)^(q n+1)) ≤ ε) →
      ∀ᶠ n in atTop, ∀ x ∈ D.region∩Metric.ball a r,
        (Z n).u x+(Z n).v x ≤ K/min (p n) (q n) := by
  obtain ⟨ε,hε,he⟩ := local_smallness_of_eventual_energy D 1
  refine ⟨ε,hε,?_⟩
  intro B r hr
  obtain ⟨K,hK,hlocal⟩ := he B r hr
  refine ⟨K,hK,?_⟩
  intro p q hpt hqt Z hB a hsmall
  let p' := fun n => min (p n) (q n)
  let q' := fun n => max (p n) (q n)
  have hpt' : Tendsto p' atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hpt.eventually_ge_atTop b,hqt.eventually_ge_atTop b] with n hn hm
    exact le_min hn hm
  have hqt' : Tendsto q' atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hpt.eventually_ge_atTop b] with n hn
    exact hn.trans (le_max_left _ _)
  let W := fun n => orderedSolution (Z n)
  have hB' (n : ℕ) : P (p' n) (q' n)*solutionEnergy (W n) ≤ B := by
    simpa only [p',q',W,ordered_harmonic,orderedSolution_energy] using hB n
  have hratio : ∀ᶠ n in atTop, p' n/P (p' n) (q' n) ≤ 1 := by
    filter_upwards [hpt.eventually_gt_atTop 0,hqt.eventually_gt_atTop 0] with n hp hq
    rw [show P (p' n) (q' n)=P (p n) (q n) from ordered_harmonic _ _]
    have hP : 0 < P (p n) (q n) := by unfold P; positivity
    apply (div_le_iff₀ hP).mpr
    simpa only [one_mul,p',P] using minimum_le_harmonic hp hq
  have hsmall' : ∀ᶠ n in atTop,
      P (p' n) (q' n)*(∫ x in D.region∩Metric.ball a (4*r), ((W n).v x)^(p' n+1)) ≤ ε := by
    filter_upwards [hsmall] with n hn
    rw [show P (p' n) (q' n)=P (p n) (q n) from ordered_harmonic _ _]
    by_cases h : p n ≤ q n
    · simpa [W,p',orderedSolution,h,min_eq_left h] using hn.1
    · simpa [W,p',orderedSolution,h,min_eq_right (le_of_not_ge h)] using hn.2
  have h := hlocal p' q' hpt' hqt' W hB' hratio a hsmall'
  filter_upwards [h] with n hn x hx
  simpa only [W,orderedSolution_sum,p',q',min_eq_left (min_le_max : min (p n) (q n) ≤ max (p n) (q n))] using hn x hx

end PlanarArxiv.Regularity
