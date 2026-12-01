import RadialEntirePohozaev
import Mathlib.Order.Interval.Set.OrdConnected

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace RadialShooting

/-- Integrability, rather than the default value of a real integral, is used
to express finite mass; infinite masses are not silently replaced by zero. -/
def FiniteMass {s : ℝ} (sol : Solution s) : Prop :=
  IntegrableOn (fun r => r*Real.exp (sol.u r)) (Ioi 0) ∧
  IntegrableOn (fun r => r*Real.exp (sol.v r)) (Ioi 0)

def finiteMassParameters (family : ∀ s, Solution s) : Set ℝ :=
  {s | FiniteMass (family s)}

lemma solution_family_order_le (family : ∀ s, Solution s) {s₁ s₂ r : ℝ}
    (hs : s₁ ≤ s₂) (hr : 0 ≤ r) :
    (family s₁).u r ≤ (family s₂).u r ∧ (family s₂).v r ≤ (family s₁).v r := by
  rcases hs.eq_or_lt with hseq | hslt
  · subst s₂
    exact ⟨le_rfl,le_rfl⟩
  by_cases hr0 : r=0
  · subst r
    simpa only [(family s₁).initial_u,(family s₂).initial_u,
      (family s₁).initial_v,(family s₂).initial_v] using And.intro hs le_rfl
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hh := (solution_ordering (family s₁) (family s₂) hslt).1 r hrp
  constructor <;> linarith [hh.1,hh.2]

lemma Solution.finite_mass_between (family : ∀ s, Solution s) {s₁ s s₂ : ℝ}
    (h1 : FiniteMass (family s₁)) (h2 : FiniteMass (family s₂))
    (hs1 : s₁ ≤ s) (hs2 : s ≤ s₂) : FiniteMass (family s) := by
  constructor
  · apply h2.1.mono' ((continuousOn_id.mul
      (Real.continuous_exp.comp_continuousOn (family s).equation_u.continuous)).mono
      Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖r*Real.exp ((family s).u r)‖ ≤ r*Real.exp ((family s₂).u r)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_of_lt hr) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (solution_family_order_le family hs2 (le_of_lt hr)).1) (le_of_lt hr)
  · apply h1.2.mono' ((continuousOn_id.mul
      (Real.continuous_exp.comp_continuousOn (family s).equation_v.continuous)).mono
      Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖r*Real.exp ((family s).v r)‖ ≤ r*Real.exp ((family s₁).v r)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_of_lt hr) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (solution_family_order_le family hs1 (le_of_lt hr)).2) (le_of_lt hr)

theorem finite_mass_parameters_ordConnected (family : ∀ s, Solution s) :
    OrdConnected (finiteMassParameters family) := by
  rw [ordConnected_def]
  intro a ha b hb s hs
  exact Solution.finite_mass_between family ha hb hs.1 hs.2

end RadialShooting

#print axioms RadialShooting.solution_family_order_le
#print axioms RadialShooting.Solution.finite_mass_between
#print axioms RadialShooting.finite_mass_parameters_ordConnected
