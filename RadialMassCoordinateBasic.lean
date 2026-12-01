import RadialFiniteMassIntervalComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ENNReal
noncomputable section

namespace RadialShooting

/-- Real-valued masses are used only on the proved finite-mass domain;
the separate extendedRadialMass records infinite endpoint masses. -/
def shootingMassA (family : ∀ s, Solution s) (s : ℝ) : ℝ :=
  ∫ r in Ioi 0,r*Real.exp ((family s).v r)

def shootingMassB (family : ∀ s, Solution s) (s : ℝ) : ℝ :=
  ∫ r in Ioi 0,r*Real.exp ((family s).u r)

def shootingMassRatio (family : ∀ s, Solution s) (s : ℝ) : ℝ :=
  shootingMassA family s / shootingMassB family s

theorem shooting_masses_identity (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    2 < shootingMassA family s ∧ 2 < shootingMassB family s ∧
    shootingMassA family s*shootingMassB family s =
      2*(shootingMassA family s+shootingMassB family s) :=
  (family s).finite_mass_identity hs.1 hs.2

lemma integral_pos_on_positive_halfline {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioi 0)) (hp : ∀ r > 0, 0 < f r) :
    0 < ∫ r in Ioi 0,f r := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hp r hr).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  have he : Function.support f ∩ Ioi 0 = Ioi 0 := by
    ext r
    constructor
    · exact fun h => h.2
    · intro hr
      exact ⟨(hp r hr).ne',hr⟩
  rw [he]
  simp

lemma integral_strict_mono_positive_halfline {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hlt : ∀ r > 0, f r < g r) :
    (∫ r in Ioi 0,f r) < ∫ r in Ioi 0,g r := by
  have hp := integral_pos_on_positive_halfline (hg.sub hf)
    (fun r hr => sub_pos.mpr (hlt r hr))
  change 0 < ∫ r in Ioi 0,g r-f r at hp
  rw [integral_sub hg hf] at hp
  exact sub_pos.mp hp

/-- The strict monotonicity of the masses is derived directly from the
actual solution ordering and genuine integrable source densities. -/
theorem shooting_masses_strict (family : ∀ s, Solution s) :
    StrictAntiOn (shootingMassA family) (finiteMassParameters family) ∧
    StrictMonoOn (shootingMassB family) (finiteMassParameters family) := by
  constructor
  · intro s₁ h₁ s₂ h₂ hs
    apply integral_strict_mono_positive_halfline h₂.2 h₁.2
    intro r hr
    have hh := (solution_ordering (family s₁) (family s₂) hs).1 r hr
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [hh.2])) hr
  · intro s₁ h₁ s₂ h₂ hs
    apply integral_strict_mono_positive_halfline h₁.1 h₂.1
    intro r hr
    have hh := (solution_ordering (family s₁) (family s₂) hs).1 r hr
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [hh.1])) hr

/-- At each interior parameter, nearby densities have actual integrable
order bounds supplied by two neighboring finite-mass solutions. -/
theorem shooting_masses_continuousAt (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    ContinuousAt (shootingMassA family) s ∧ ContinuousAt (shootingMassB family) s := by
  let S := shootingEndpoint family
  have hJ := (finite_mass_parameters_interval family).2
  have hmem : -S < s ∧ s < S := by
    have hh := hs
    rw [hJ] at hh
    exact hh
  let lo := (s-S)/2
  let hi := (s+S)/2
  have hlo : lo < s := by dsimp [lo]; linarith [hmem.1]
  have hhi : s < hi := by dsimp [hi]; linarith [hmem.2]
  have hloJ : lo ∈ finiteMassParameters family := by
    rw [hJ]
    change -S < lo ∧ lo < S
    dsimp [lo]
    constructor <;> linarith [hmem.1,hmem.2]
  have hhiJ : hi ∈ finiteMassParameters family := by
    rw [hJ]
    change -S < hi ∧ hi < S
    dsimp [hi]
    constructor <;> linarith [hmem.1,hmem.2]
  constructor
  · apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun r => r*Real.exp ((family lo).v r))
    · apply Filter.Eventually.of_forall
      intro t
      exact ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
        (family t).equation_v.continuous)).mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi
    · filter_upwards [Ici_mem_nhds hlo] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (solution_family_order_le family ht hr.le).2) hr.le
    · exact hloJ.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (continuous_const.mul (Real.continuous_exp.comp
        (solution_family_continuous family hr.le).2)).continuousAt
  · apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun r => r*Real.exp ((family hi).u r))
    · apply Filter.Eventually.of_forall
      intro t
      exact ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
        (family t).equation_u.continuous)).mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi
    · filter_upwards [Iic_mem_nhds hhi] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (solution_family_order_le family ht hr.le).1) hr.le
    · exact hhiJ.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (continuous_const.mul (Real.continuous_exp.comp
        (solution_family_continuous family hr.le).1)).continuousAt

theorem shooting_ratio_identity (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    shootingMassRatio family s = (shootingMassA family s-2)/2 := by
  have hm := shooting_masses_identity family hs
  have hb : shootingMassB family s ≠ 0 := ne_of_gt (by linarith [hm.2.1])
  dsimp [shootingMassRatio]
  apply (div_eq_iff hb).mpr
  nlinarith [hm.2.2]

theorem shooting_ratio_strictAnti (family : ∀ s, Solution s) :
    StrictAntiOn (shootingMassRatio family) (finiteMassParameters family) := by
  intro a ha b hb hab
  rw [shooting_ratio_identity family ha,shooting_ratio_identity family hb]
  have hh := (shooting_masses_strict family).1 ha hb hab
  linarith

theorem shooting_ratio_continuousAt (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    ContinuousAt (shootingMassRatio family) s := by
  have hc := shooting_masses_continuousAt family hs
  exact hc.1.div hc.2 (ne_of_gt (by linarith [(shooting_masses_identity family hs).2.1]))

end RadialShooting

#print axioms RadialShooting.shooting_masses_strict
#print axioms RadialShooting.shooting_masses_continuousAt
#print axioms RadialShooting.shooting_ratio_identity
#print axioms RadialShooting.shooting_ratio_strictAnti
#print axioms RadialShooting.shooting_ratio_continuousAt
