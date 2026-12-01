import RadialParameterLogBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ENNReal
noncomputable section

namespace RadialShooting

theorem finite_mass_neighbors (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    ∃ lo hi : ℝ, lo < s ∧ s < hi ∧ lo ∈ finiteMassParameters family ∧ hi ∈ finiteMassParameters family := by
  let S := shootingEndpoint family
  have hJ := (finite_mass_parameters_interval family).2
  have hm : -S < s ∧ s < S := by have hh := hs; rw [hJ] at hh; exact hh
  refine ⟨(s-S)/2,(s+S)/2,by linarith [hm.1],by linarith [hm.2],?_,?_⟩
  · rw [hJ]
    change -S < (s-S)/2 ∧ (s-S)/2 < S
    constructor <;> linarith [hm.1,hm.2]
  · rw [hJ]
    change -S < (s+S)/2 ∧ (s+S)/2 < S
    constructor <;> linarith [hm.1,hm.2]

/-- Neighboring finite-mass solutions supply one integrable majorant for
both genuine parameter derivatives of the source densities. -/
theorem parameter_density_dominated (family : ∀ s, Solution s) {lo hi : ℝ}
    (hlo : lo ∈ finiteMassParameters family) (hhi : hi ∈ finiteMassParameters family) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
      ∀ t ∈ Icc lo hi, ∀ r > 0,
        ‖r*Real.exp ((family t).u r)*(actualLinearizedSolution family t).P r‖ ≤ bound r ∧
        ‖-(r*Real.exp ((family t).v r)*(actualLinearizedSolution family t).Q r)‖ ≤ bound r := by
  let B := fun r => Real.exp ((family hi).u r)+Real.exp ((family lo).v r)
  have hBc : ContinuousOn B (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (family hi).equation_u.continuous).add
      (Real.continuous_exp.comp_continuousOn (family lo).equation_v.continuous)
  have hB0 (r : ℝ) (_ : 0 ≤ r) : 0 ≤ B r := by dsimp [B]; positivity
  have hBi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r*B r) (Ioi 0) := by
    have hh := ((family hi).weighted_sources_integrable hhi).1.add
      ((family lo).weighted_sources_integrable hlo).2
    apply hh.congr_fun _ measurableSet_Ioi
    intro r _
    dsimp [B]
    ring
  let C := Real.exp (∫ r in Ioi 0,radialSourceWeight r*radialLogWeight r*B r)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  refine ⟨fun r => C*(radialSourceWeight r*radialLogWeight r*B r),hBi.const_mul C,?_⟩
  intro t ht r hr
  let L := actualLinearizedSolution family t
  have hb (x : ℝ) (hx : 0 ≤ x) : Real.exp ((family t).u x)+Real.exp ((family t).v x) ≤ B x :=
    add_le_add (Real.exp_le_exp.mpr (solution_family_order_le family ht.2 hx).1)
      (Real.exp_le_exp.mpr (solution_family_order_le family ht.1 hx).2)
  have hlog : L.P r+L.Q r ≤ C*radialLogWeight r := L.log_bound hBc hB0 hb hBi hr.le
  have hn := L.nonneg hr.le
  have hsrc : Real.exp ((family t).v r)*L.Q r+Real.exp ((family t).u r)*L.P r ≤
      B r*(L.P r+L.Q r) := by
    have hh := mul_le_mul_of_nonneg_right (hb r hr.le) (add_nonneg hn.1 hn.2)
    nlinarith [mul_nonneg (Real.exp_pos ((family t).u r)).le hn.2,
      mul_nonneg (Real.exp_pos ((family t).v r)).le hn.1]
  have hmul := mul_le_mul_of_nonneg_left
    (hsrc.trans (mul_le_mul_of_nonneg_left hlog (hB0 r hr.le))) hr.le
  have hweight := mul_le_mul_of_nonneg_right (radialSourceWeight_ge_self (t := r))
    (mul_nonneg (mul_nonneg (hB0 r hr.le) hC) (radialLogWeight_pos hr.le).le)
  have hu0 : 0 ≤ r*Real.exp ((family t).u r)*L.P r :=
    mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le) hn.1
  have hv0 : 0 ≤ r*Real.exp ((family t).v r)*L.Q r :=
    mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le) hn.2
  change ‖r*Real.exp ((family t).u r)*L.P r‖ ≤ _ ∧ ‖-(r*Real.exp ((family t).v r)*L.Q r)‖ ≤ _
  rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg hu0,Real.norm_eq_abs,abs_of_nonneg hv0]
  constructor <;> nlinarith only [hmul,hweight,hu0,hv0]

/-- Differentiation of the actual mass integrals. The dominating function
and all parameter derivatives have been constructed from the nonlinear ODE. -/
theorem shooting_masses_hasDerivAt (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    HasDerivAt (shootingMassA family)
      (-(∫ r in Ioi 0,r*Real.exp ((family s).v r)*(actualLinearizedSolution family s).Q r)) s ∧
    HasDerivAt (shootingMassB family)
      (∫ r in Ioi 0,r*Real.exp ((family s).u r)*(actualLinearizedSolution family s).P r) s ∧
    -(∫ r in Ioi 0,r*Real.exp ((family s).v r)*(actualLinearizedSolution family s).Q r) < 0 ∧
    0 < ∫ r in Ioi 0,r*Real.exp ((family s).u r)*(actualLinearizedSolution family s).P r := by
  obtain ⟨lo,hi,hlo,hhi,hloJ,hhiJ⟩ := finite_mass_neighbors family hs
  obtain ⟨bound,hboundi,hbound⟩ := parameter_density_dominated family hloJ hhiJ
  have hU := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun t r => r*Real.exp ((family t).u r))
    (F' := fun t r => r*Real.exp ((family t).u r)*(actualLinearizedSolution family t).P r)
    (bound := bound) (Icc_mem_nhds hlo hhi) ?_ hs.1 ?_ ?_ hboundi ?_
  · have hV := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0:ℝ)))
      (F := fun t r => r*Real.exp ((family t).v r))
      (F' := fun t r => -(r*Real.exp ((family t).v r)*(actualLinearizedSolution family t).Q r))
      (bound := bound) (Icc_mem_nhds hlo hhi) ?_ hs.2 ?_ ?_ hboundi ?_
    · have hQi : IntegrableOn
          (fun r => r*Real.exp ((family s).v r)*(actualLinearizedSolution family s).Q r) (Ioi 0) := by
        apply hV.1.neg.congr
        filter_upwards [] with r
        simp only [Pi.neg_apply,neg_neg]
      have hQpos := integral_pos_on_positive_halfline hQi (fun r hr =>
        mul_pos (mul_pos hr (Real.exp_pos _)) ((actualLinearizedSolution family s).strict.2.2 r hr).2.1)
      have hPpos := integral_pos_on_positive_halfline hU.1 (fun r hr =>
        mul_pos (mul_pos hr (Real.exp_pos _)) (by
          have hh := ((actualLinearizedSolution family s).strict.2.2 r hr).1
          linarith))
      have hdV := hV.2
      rw [integral_neg] at hdV
      exact ⟨hdV,hU.2,neg_lt_zero.mpr hQpos,hPpos⟩
    · apply Filter.Eventually.of_forall
      intro t
      exact ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
        (family t).equation_v.continuous)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · exact (((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
        (family s).equation_v.continuous)).mul
        (actualLinearizedSolution family s).equation_Q.continuous).neg.mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact fun t ht => (hbound t ht r hr).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      intro t _
      have hd := (parameter_derivative_identification family (actualLinearizedSolution family t) hr.le).2
      convert! hd.exp.const_mul r using 1
      ring
  · apply Filter.Eventually.of_forall
    intro t
    exact ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (family t).equation_u.continuous)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · exact (((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (family s).equation_u.continuous)).mul
      (actualLinearizedSolution family s).equation_P.continuous).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact fun t ht => (hbound t ht r hr).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    intro t _
    have hd := (parameter_derivative_identification family (actualLinearizedSolution family t) hr.le).1
    convert! hd.exp.const_mul r using 1
    ring

/-- The first-order formula and strict signs printed in Proposition 2.6,
expressed using actual derivatives of the mass functions. -/
theorem shooting_mass_derivatives (family : ∀ s, Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) :
    deriv (shootingMassA family) s =
      -(∫ r in Ioi 0,r*Real.exp ((family s).v r)*(actualLinearizedSolution family s).Q r) ∧
    deriv (shootingMassB family) s =
      (∫ r in Ioi 0,r*Real.exp ((family s).u r)*(actualLinearizedSolution family s).P r) ∧
    deriv (shootingMassA family) s < 0 ∧ 0 < deriv (shootingMassB family) s := by
  have hh := shooting_masses_hasDerivAt family hs
  exact ⟨hh.1.deriv,hh.2.1.deriv,hh.1.deriv ▸ hh.2.2.1,hh.2.1.deriv ▸ hh.2.2.2⟩

end RadialShooting

#print axioms RadialShooting.finite_mass_neighbors
#print axioms RadialShooting.parameter_density_dominated
#print axioms RadialShooting.shooting_masses_hasDerivAt
#print axioms RadialShooting.shooting_mass_derivatives
