import NonlinearSpatialSecondChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.Residual.Spatial

/-- The genuine chain rule needs regularity only near the actual point.
No global extension of a PDE solution is assumed. -/
theorem scalar_composition_second_direction_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ→ℝ} {u : E→ℝ} {x : E}
    (hF : ContDiff ℝ 2 F) (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    iteratedFDeriv ℝ 2 (fun y => F (u y)) x ![v,w] =
      deriv F (u x)*(iteratedFDeriv ℝ 2 u x ![v,w])+
        deriv (deriv F) (u x)*(fderiv ℝ u x v)*(fderiv ℝ u x w) := by
  obtain ⟨s,hs,huc⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨V,hVs,hV,hxV⟩ := mem_nhds_iff.mp hs
  have hchain :=
    RadialPower.ProjectionBoundaryRegularity.ClassicalBridge.iteratedFDerivWithin_two_comp
      hV.uniqueDiffOn uniqueDiffOn_univ (huc.mono hVs) hF.contDiffOn
      (fun _ _ => Set.mem_univ _) hxV v w
  simp only [iteratedFDerivWithin_of_isOpen _ hV hxV,iteratedFDerivWithin_univ,
    fderivWithin_of_isOpen hV hxV,fderivWithin_univ,Function.comp_def] at hchain
  rw [hchain,fderiv_eq_deriv_mul,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,smul_eq_mul,iteratedDeriv_succ,iteratedDeriv_zero]
  ring

end RadialPower.Residual.Spatial
