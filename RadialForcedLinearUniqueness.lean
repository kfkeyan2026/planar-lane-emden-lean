import RadialForcedLinearExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem forced_linear_solution_unique {s : ℝ} {sol : Solution s} {f g : ℝ → ℝ}
    (L₁ L₂ : ForcedLinearSolution sol f g) :
    ∀ r ≥ 0, L₁.X r=L₂.X r ∧ L₁.Y r=L₂.Y r := by
  intro r hr
  have hh := pair_difference_bound (L₁.equation_X.sub L₂.equation_X)
    (L₁.equation_Y.sub L₂.equation_Y) (C := 1+Real.exp s) (by positivity) hr (fun t ht => ?_)
  · simp only [L₁.initial_X,L₂.initial_X,L₁.initial_Y,L₂.initial_Y,
      sub_self,abs_zero,add_zero,zero_mul] at hh
    have hu : |L₁.X r-L₂.X r|=0 := by linarith [abs_nonneg (L₁.Y r-L₂.Y r),abs_nonneg (L₁.X r-L₂.X r)]
    have hv : |L₁.Y r-L₂.Y r|=0 := by linarith [abs_nonneg (L₁.Y r-L₂.Y r),abs_nonneg (L₁.X r-L₂.X r)]
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hu),sub_eq_zero.mp (abs_eq_zero.mp hv)⟩
  · have hu := Real.exp_le_exp.mpr (sol.decrease_and_tendsto.2.2.1 t ht).1
    have hv := Real.exp_le_exp.mpr (sol.decrease_and_tendsto.2.2.1 t ht).2
    rw [Real.exp_zero] at hv
    have hXu : 0 ≤ |L₁.X t-L₂.X t| := abs_nonneg _
    have hYv : 0 ≤ |L₁.Y t-L₂.Y t| := abs_nonneg _
    have hfx : (f t-Real.exp (sol.v t)*L₁.Y t)-(f t-Real.exp (sol.v t)*L₂.Y t)=
      -(Real.exp (sol.v t)*(L₁.Y t-L₂.Y t)) := by ring
    have hgy : (g t-Real.exp (sol.u t)*L₁.X t)-(g t-Real.exp (sol.u t)*L₂.X t)=
      -(Real.exp (sol.u t)*(L₁.X t-L₂.X t)) := by ring
    rw [hfx,hgy,abs_neg,abs_neg,abs_mul,abs_mul,
      abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
    nlinarith [mul_nonneg (Real.exp_pos s).le hYv]

theorem forced_linear_solution_unique_slopes {s : ℝ} {sol : Solution s} {f g : ℝ → ℝ}
    (L₁ L₂ : ForcedLinearSolution sol f g) :
    ∀ r ≥ 0, L₁.dX r=L₂.dX r ∧ L₁.dY r=L₂.dY r := by
  intro r hr
  by_cases hz : r=0
  · simp [hz,L₁.initial_dX,L₂.initial_dX,L₁.initial_dY,L₂.initial_dY]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hX : L₁.X=ᶠ[𝓝 r] L₂.X := by
    filter_upwards [Ici_mem_nhds hrp] with t ht
    exact (forced_linear_solution_unique L₁ L₂ t ht).1
  have hY : L₁.Y=ᶠ[𝓝 r] L₂.Y := by
    filter_upwards [Ici_mem_nhds hrp] with t ht
    exact (forced_linear_solution_unique L₁ L₂ t ht).2
  rw [L₁.equation_X.slope_eq_deriv hr,L₂.equation_X.slope_eq_deriv hr,
    L₁.equation_Y.slope_eq_deriv hr,L₂.equation_Y.slope_eq_deriv hr]
  exact ⟨hX.deriv_eq,hY.deriv_eq⟩

end RadialShooting

#print axioms RadialShooting.forced_linear_solution_unique
#print axioms RadialShooting.forced_linear_solution_unique_slopes
