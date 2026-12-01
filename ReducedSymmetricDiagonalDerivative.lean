import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option warningAsError true

open Set Filter
open scoped Topology

namespace RadialPower.ReducedEquations

theorem reduced_symmetric_diagonal_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × E → ℝ} {Ω : Set E} {x : E}
    (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 1 F (Ω ×ˢ Ω))
    (hsym : ∀ x ∈ Ω, ∀ y ∈ Ω, F (x, y) = F (y, x))
    (hx : x ∈ Ω) :
    fderiv ℝ (fun y => F (y, y)) x =
      (2 : ℝ) • fderiv ℝ (fun y => F (y, x)) x := by
  have hdiff : DifferentiableAt ℝ F (x, x) :=
    ((hF.differentiableOn (by simp)) (x, x) ⟨hx, hx⟩).differentiableAt
      ((hΩ.prod hΩ).mem_nhds ⟨hx, hx⟩)
  let D : (E × E) →L[ℝ] ℝ := fderiv ℝ F (x, x)
  have hD : HasFDerivAt F D (x, x) := hdiff.hasFDerivAt
  have hleft :
      HasFDerivAt (fun y : E => F (y, x))
        (D.comp (ContinuousLinearMap.inl ℝ E E)) x :=
    hD.comp (g := F) (f := fun y : E => (y, x)) x
      (hasFDerivAt_prodMk_left x x)
  have hright :
      HasFDerivAt (fun y : E => F (x, y))
        (D.comp (ContinuousLinearMap.inr ℝ E E)) x :=
    hD.comp (g := F) (f := fun y : E => (x, y)) x
      (hasFDerivAt_prodMk_right x x)
  have hlocal :
      (fun y : E => F (x, y)) =ᶠ[𝓝 x] (fun y => F (y, x)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hsym x hx y hy
  have hparts :
      D.comp (ContinuousLinearMap.inr ℝ E E) =
        D.comp (ContinuousLinearMap.inl ℝ E E) :=
    hright.unique (hleft.congr_of_eventuallyEq hlocal)
  have hid :
      HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_id x
  have hdiag :
      HasFDerivAt (fun y : E => F (y, y))
        (D.comp ((ContinuousLinearMap.id ℝ E).prod
          (ContinuousLinearMap.id ℝ E))) x :=
    hD.comp (g := F) (f := fun y : E => (y, y)) x
      (hid.prodMk hid)
  rw [hdiag.fderiv, hleft.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change D (v, v) = (2 : ℝ) • D (v, 0)
  have hv : D (0, v) = D (v, 0) := by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply] using
      congrArg (fun L : E →L[ℝ] ℝ => L v) hparts
  calc
    D (v, v) = D (v, 0) + D (0, v) := by
      rw [← map_add]
      congr 1
      simp
    _ = D (v, 0) + D (v, 0) := by rw [hv]
    _ = (2 : ℝ) • D (v, 0) := by
      simp only [smul_eq_mul]
      ring

end RadialPower.ReducedEquations
