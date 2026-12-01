import RadialMassDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- One constant controls the actual first variations throughout any
closed parameter interval whose endpoints have finite masses. -/
theorem parameter_variation_uniform_log_bound (family : ∀ s, Solution s) {lo hi : ℝ}
    (hlo : lo ∈ finiteMassParameters family) (hhi : hi ∈ finiteMassParameters family) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc lo hi, ∀ r ≥ 0,
      (actualLinearizedSolution family t).P r+(actualLinearizedSolution family t).Q r ≤
        C*radialLogWeight r := by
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
  refine ⟨Real.exp (∫ r in Ioi 0,radialSourceWeight r*radialLogWeight r*B r),
    Real.exp_pos _,?_⟩
  intro t ht r hr
  apply (actualLinearizedSolution family t).log_bound hBc hB0 _ hBi hr
  intro x hx
  exact add_le_add (Real.exp_le_exp.mpr (solution_family_order_le family ht.2 hx).1)
    (Real.exp_le_exp.mpr (solution_family_order_le family ht.1 hx).2)

/-- Local Lipschitz dependence holds in the global logarithmic supremum
norm, not merely at each fixed radius. This is obtained from the actual
parameter derivatives and their uniform logarithmic bound. -/
theorem parameter_profiles_uniform_log_lipschitz (family : ∀ s, Solution s) {lo hi : ℝ}
    (hlo : lo ∈ finiteMassParameters family) (hhi : hi ∈ finiteMassParameters family) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc lo hi, ∀ b ∈ Icc lo hi, ∀ r ≥ 0,
      |(family b).u r-(family a).u r| ≤ C*|b-a| * radialLogWeight r ∧
      |(family b).v r-(family a).v r| ≤ C*|b-a| * radialLogWeight r := by
  obtain ⟨C,hC,hbound⟩ := parameter_variation_uniform_log_bound family hlo hhi
  refine ⟨C,hC,?_⟩
  intro a ha b hb r hr
  have hDu (t : ℝ) (_ : t ∈ Icc lo hi) :
      HasDerivWithinAt (fun x => (family x).u r)
        ((actualLinearizedSolution family t).P r) (Icc lo hi) t :=
    ((parameter_derivative_identification family (actualLinearizedSolution family t) hr).1).hasDerivWithinAt
  have hDv (t : ℝ) (_ : t ∈ Icc lo hi) :
      HasDerivWithinAt (fun x => (family x).v r)
        (-(actualLinearizedSolution family t).Q r) (Icc lo hi) t :=
    ((parameter_derivative_identification family (actualLinearizedSolution family t) hr).2).hasDerivWithinAt
  have hPu (t : ℝ) (ht : t ∈ Icc lo hi) :
      ‖(actualLinearizedSolution family t).P r‖ ≤ C*radialLogWeight r := by
    have hn := (actualLinearizedSolution family t).nonneg hr
    rw [Real.norm_eq_abs,abs_of_nonneg hn.1]
    linarith [hbound t ht r hr]
  have hQv (t : ℝ) (ht : t ∈ Icc lo hi) :
      ‖-(actualLinearizedSolution family t).Q r‖ ≤ C*radialLogWeight r := by
    have hn := (actualLinearizedSolution family t).nonneg hr
    rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg hn.2]
    linarith [hbound t ht r hr]
  have hu := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le hDu hPu ha hb
  have hv := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le hDv hQv ha hb
  simpa only [Real.norm_eq_abs,mul_right_comm] using And.intro hu hv

end RadialShooting

#print axioms RadialShooting.parameter_variation_uniform_log_bound
#print axioms RadialShooting.parameter_profiles_uniform_log_lipschitz
