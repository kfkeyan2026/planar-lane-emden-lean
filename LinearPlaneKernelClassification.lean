import LinearEntireKernelClassification
import LinearTranslationGramPointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

theorem radial_derivative_isometry_transport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : ℂ ≃ₗᵢ[ℝ] E) {w dw source : ℝ → ℝ}
    (hw : RegularEquation w dw source) (hd0 : dw 0=0) (z v : ℂ) :
    fderiv ℝ (fun y : ℂ => w ‖y‖) z v =
      fderiv ℝ (fun y : E => w ‖y‖) (e z) (e v) := by
  rw [(radial_hasFDerivAt hw.derivative hd0 z).fderiv,
    (radial_hasFDerivAt hw.derivative hd0 (e z)).fderiv]
  simp only [radialDerivative,smul_apply,smul_eq_mul,innerSL_apply_apply,
    e.norm_map,e.inner_map_map]

/-- The actual entire-plane kernel classification in the original Euclidean
coordinates. Its translations are genuine spatial derivatives, including at zero. -/
theorem actual_plane_kernel_classification {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) {f g : GramPlane → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ x, -Laplacian.laplacian f x = Real.exp ((globalSolution s).v ‖x‖)*g x)
    (hPDEg : ∀ x, -Laplacian.laplacian g x = Real.exp ((globalSolution s).u ‖x‖)*f x)
    (hb : ∃ M : ℝ, ∀ x, |f x| ≤ M ∧ |g x| ≤ M) :
    ∃ c : ℝ, ∃ v : GramPlane, ∀ x : GramPlane,
      f x = c*(2+fderiv ℝ (fun y : GramPlane => (globalSolution s).u ‖y‖) x x) +
        fderiv ℝ (fun y : GramPlane => (globalSolution s).u ‖y‖) x v ∧
      g x = c*(2+fderiv ℝ (fun y : GramPlane => (globalSolution s).v ‖y‖) x x) +
        fderiv ℝ (fun y : GramPlane => (globalSolution s).v ‖y‖) x v := by
  let e : ℂ ≃ₗᵢ[ℝ] GramPlane := Complex.orthonormalBasisOneI.repr
  have hfc : ContDiff ℝ 2 (f ∘ e) := hf.comp e.toContinuousLinearEquiv.contDiff
  have hgc : ContDiff ℝ 2 (g ∘ e) := hg.comp e.toContinuousLinearEquiv.contDiff
  have hpf (z : ℂ) : -Laplacian.laplacian (f ∘ e) z =
      Real.exp ((globalSolution s).v ‖z‖)*(g ∘ e) z := by
    rw [e.laplacian_comp]
    simpa only [e.norm_map,Function.comp_apply] using hPDEf (e z)
  have hpg (z : ℂ) : -Laplacian.laplacian (g ∘ e) z =
      Real.exp ((globalSolution s).u ‖z‖)*(f ∘ e) z := by
    rw [e.laplacian_comp]
    simpa only [e.norm_map,Function.comp_apply] using hPDEg (e z)
  obtain ⟨c,v,hc⟩ := actual_entire_kernel_classification hs hfc hgc hpf hpg
    (by obtain ⟨M,hM⟩ := hb; exact ⟨M,fun z => hM (e z)⟩)
  refine ⟨c,e v,fun x => ?_⟩
  have h := hc (e.symm x)
  rw [radial_derivative_isometry_transport e (globalSolution s).equation_u (globalSolution s).initial_du,
    radial_derivative_isometry_transport e (globalSolution s).equation_u (globalSolution s).initial_du,
    radial_derivative_isometry_transport e (globalSolution s).equation_v (globalSolution s).initial_dv,
    radial_derivative_isometry_transport e (globalSolution s).equation_v (globalSolution s).initial_dv] at h
  simpa only [Function.comp_apply,e.apply_symm_apply] using h

end RadialPower.LinearInverse
