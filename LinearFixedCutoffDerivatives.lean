import LinearCutoffCommutatorBounds
import LinearTranslationAnnulus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem cutoff_laplacian_translate (χ : Plane→ℝ) (ξ x : Plane) :
    Laplacian.laplacian (fun y=>χ (y-ξ)) x=Laplacian.laplacian χ (x-ξ) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_sub]

/-- Constants on an inner ball and zero values outside a fixed ball force
both actual cutoff derivatives to vanish off the closed intervening annulus. -/
theorem fixed_cutoff_derivatives_zero {χ : Plane→ℝ} {d R : ℝ}
    (hin : ∀y,‖y‖<d→χ y=1) (hout : ∀y,R≤‖y‖→χ y=0)
    (ξ x : Plane) (hx : ‖x-ξ‖<d ∨ R<‖x-ξ‖) :
    fderiv ℝ (fun y=>χ (y-ξ)) x=0 ∧
      Laplacian.laplacian (fun y=>χ (y-ξ)) x=0 := by
  have hc : ContinuousAt (fun y : Plane=>‖y-ξ‖) x := by fun_prop
  rcases hx with hx | hx
  · have he : (fun y=>χ (y-ξ)) =ᶠ[𝓝 x] (fun _=> (1:ℝ)) := by
      filter_upwards [hc.eventually_lt_const hx] with y hy
      exact hin (y-ξ) hy
    exact ⟨by simpa using he.fderiv_eq,by simpa using (laplacian_congr_nhds he).eq_of_nhds⟩
  · have he : (fun y=>χ (y-ξ)) =ᶠ[𝓝 x] (fun _=> (0:ℝ)) := by
      filter_upwards [hc.eventually (lt_mem_nhds hx)] with y hy
      exact hout (y-ξ) hy.le
    exact ⟨by simpa using he.fderiv_eq,by simpa using (laplacian_congr_nhds he).eq_of_nhds⟩

/-- The genuine first derivative and Laplacian of a translated fixed cutoff
have a common bound; the constant is chosen before its centre. -/
theorem fixed_cutoff_derivatives_uniform {χ : Plane→ℝ} (hχ : ContDiff ℝ 2 χ) (R : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ ξ x : Plane, ‖x-ξ‖≤R →
      2*‖fderiv ℝ (fun y=>χ (y-ξ)) x‖+
        |Laplacian.laplacian (fun y=>χ (y-ξ)) x| ≤ K := by
  have hD : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have hL : Continuous (Laplacian.laplacian χ) :=
    continuous_iff_continuousAt.mpr (fun x=>hχ.contDiffAt.continuousAt_laplacian)
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn hL.continuousOn
  refine ⟨2*|A|+|B|+1,by positivity,?_⟩
  intro ξ x hx
  have hx' : x-ξ∈Metric.closedBall (0:Plane) R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have ha := (hA (x-ξ) hx').trans (le_abs_self A)
  have hb := (hB (x-ξ) hx').trans (le_abs_self B)
  rw [fderiv_comp_sub,cutoff_laplacian_translate]
  simpa only [Real.norm_eq_abs] using (show 2*‖fderiv ℝ χ (x-ξ)‖+‖Laplacian.laplacian χ (x-ξ)‖ ≤ 2*|A|+|B|+1 by linarith)

theorem fixed_cutoff_commutator_zero {χ : Plane→ℝ} {d R : ℝ}
    (hin : ∀y,‖y‖<d→χ y=1) (hout : ∀y,R≤‖y‖→χ y=0)
    (ξ x : Plane) (hx : ‖x-ξ‖<d ∨ R<‖x-ξ‖) (T : Plane→ℝ) :
    cutoffCommutator (fun y=>χ (y-ξ)) T x=0 := by
  obtain ⟨hD,hL⟩ := fixed_cutoff_derivatives_zero hin hout ξ x hx
  simp [cutoffCommutator,gradient,hD,hL]

end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.cutoff_laplacian_translate
#print axioms RadialPower.ProjectedLinear.fixed_cutoff_derivatives_zero
#print axioms RadialPower.ProjectedLinear.fixed_cutoff_derivatives_uniform
#print axioms RadialPower.ProjectedLinear.fixed_cutoff_commutator_zero


