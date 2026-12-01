import OAI.Analysis.PDE.Schauder.Boundary.Jet.Lift
import OAI.Analysis.PDE.Schauder.Calculus.Boundary.EvenHolder

/-! Planar normal second-jet lifting from OAI's genuine finite-order construction.
Upstream source: openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6.
The value and full first derivative vanish on the flat boundary, while the
Laplacian equals the original boundary datum. This is not harmonic extension. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace PlanarArxiv.OAIBoundary
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The constant is fixed before the datum and its Hölder bound. The construction
uses the actual coordinate normal in dimension two. -/
theorem planar_boundary_laplacian_lift {α R : ℝ}
    (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → ℝ), Continuous f → ∀ H : ℝ, 0 ≤ H →
      (∀ x, R < ‖x‖ → f x = 0) →
      (∀ x, 0 ≤ x 1 → ∀ y, 0 ≤ y 1 → |f x-f y| ≤ H*‖x-y‖^α) →
      ∃ W : E → ℝ, ContDiff ℝ 2 W ∧ HasCompactSupport W ∧
        (∀ x, x 1=0 → W x=0) ∧
        (∀ x, x 1=0 → fderiv ℝ W x=0) ∧
        (∀ x, x 1=0 → laplacian W x=f x) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ W) x-fderiv ℝ (fderiv ℝ W) y‖ ≤
          (C*H)*‖x-y‖^α) := by
  obtain ⟨C,hC,hlift⟩ :=
    OAI.Analysis.PDE.Schauder.exists_boundary_jet_lift_function (1 : Fin 2) hα hαone hR
  let B : ℝ := 1+(2*R+1)^α
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro f hf H hH hs hh
  let e : E := EuclideanSpace.single 1 1
  have he : ‖e‖=1 := by simp [e]
  have hcoord (x : E) : inner ℝ e x=x 1 := by
    simp [e,EuclideanSpace.inner_single_left]
  obtain ⟨F,hF,hsF,hnF⟩ :=
    OAI.Analysis.PDE.Schauder.exists_halfspace_holder_extension e he f hf hR.le hα.le hH hs
      (by simpa only [hcoord] using hh)
  obtain ⟨W,hw,hc,hz,hfirst,hlap,hholder⟩ := hlift F hsF
  refine ⟨W,hw,hc,hz,hfirst,?_,?_⟩
  · intro x hx
    rw [hlap x hx,hF x (by rw [hcoord,hx])]
  · intro x y
    apply (hholder x y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have hbound := mul_le_mul_of_nonneg_left hnF hC.le
    exact hbound.trans_eq (by dsimp [B]; ring)

end PlanarArxiv.OAIBoundary
