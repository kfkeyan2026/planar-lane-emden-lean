import LinearPlaneFourierDerivatives
import LinearSmoothCompactLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ × ℝ

theorem plane_fderiv_ofReal {u : P → ℝ} (hd : Differentiable ℝ u) (x v : P) :
    fderiv ℝ (fun y => (u y : ℂ)) x v = (fderiv ℝ u x v : ℝ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt).comp x (hd x).hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    using congrArg (fun L : P →L[ℝ] ℂ => L v) h.fderiv

/-- The actual real-valued second directional derivative, before any Lp quotient. -/
def realPlaneSecondDeriv (u : P → ℝ) (v w x : P) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ u y v) x w

def realPlaneNegativeLaplacian (u : P → ℝ) (x : P) : ℝ :=
  -(realPlaneSecondDeriv u (1,0) (1,0) x + realPlaneSecondDeriv u (0,1) (0,1) x)

theorem plane_secondFDeriv_ofReal {u : P → ℝ}
    (hc : ContDiff ℝ ∞ u) (v w x : P) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => (u z : ℂ)) y v) x w =
      (realPlaneSecondDeriv u v w x : ℂ) := by
  have he : (fun y => fderiv ℝ (fun z => (u z : ℂ)) y v) =
      (fun y => (fderiv ℝ u y v : ℂ)) :=
    funext (fun y => plane_fderiv_ofReal (hc.differentiable (by simp)) y v)
  rw [he]
  apply plane_fderiv_ofReal
  exact ((hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)

theorem compactSmooth_realPlaneSecondDeriv {u : P → ℝ}
    (hs : HasCompactSupport u) (hc : ContDiff ℝ ∞ u) (v w : P) :
    HasCompactSupport (realPlaneSecondDeriv u v w) ∧
      ContDiff ℝ ∞ (realPlaneSecondDeriv u v w) := by
  have hd : ContDiff ℝ ∞ (fun y => fderiv ℝ u y v) :=
    (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ⟨(hs.fderiv_apply ℝ v).fderiv_apply ℝ w,
    (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩

theorem compactSmooth_realPlaneNegativeLaplacian {u : P → ℝ}
    (hs : HasCompactSupport u) (hc : ContDiff ℝ ∞ u) :
    HasCompactSupport (realPlaneNegativeLaplacian u) ∧
      ContDiff ℝ ∞ (realPlaneNegativeLaplacian u) := by
  have h0 := compactSmooth_realPlaneSecondDeriv hs hc (1,0) (1,0)
  have h1 := compactSmooth_realPlaneSecondDeriv hs hc (0,1) (0,1)
  exact ⟨(h0.1.add h1.1).neg, (h0.2.add h1.2).neg⟩

theorem actualPlaneFourier_real_secondDeriv {u : P → ℝ}
    (hs : HasCompactSupport u) (hc : ContDiff ℝ ∞ u) (v w ξ : P) :
    actualPlaneFourier (fun x => (realPlaneSecondDeriv u v w x : ℂ)) ξ =
      (-4 * (Real.pi : ℂ)^2 * (v.1*ξ.1+v.2*ξ.2 : ℝ) *
        (w.1*ξ.1+w.2*ξ.2 : ℝ)) * actualPlaneFourier (fun x => (u x : ℂ)) ξ := by
  have hsC : HasCompactSupport (fun x => (u x : ℂ)) := hs.comp_left (g := Complex.ofReal) rfl
  have hcC : ContDiff ℝ ∞ (fun x => (u x : ℂ)) := Complex.ofRealCLM.contDiff.comp hc
  simpa only [plane_secondFDeriv_ofReal hc] using
    actualPlaneFourier_secondFDeriv hsC hcC v w ξ

theorem actualPlaneFourier_real_negativeLaplacian {u : P → ℝ}
    (hs : HasCompactSupport u) (hc : ContDiff ℝ ∞ u) (ξ : P) :
    actualPlaneFourier (fun x => (realPlaneNegativeLaplacian u x : ℂ)) ξ =
      (4 * (Real.pi : ℂ)^2 * (ξ.1^2+ξ.2^2 : ℝ)) *
        actualPlaneFourier (fun x => (u x : ℂ)) ξ := by
  have hsC : HasCompactSupport (fun x => (u x : ℂ)) := hs.comp_left (g := Complex.ofReal) rfl
  have hcC : ContDiff ℝ ∞ (fun x => (u x : ℂ)) := Complex.ofRealCLM.contDiff.comp hc
  have he : planeNegativeLaplacian (fun x => (u x : ℂ)) =
      fun x => (realPlaneNegativeLaplacian u x : ℂ) := by
    funext x
    simp only [planeNegativeLaplacian, plane_secondFDeriv_ofReal hc,
      realPlaneNegativeLaplacian, Complex.ofReal_neg, Complex.ofReal_add]
  rw [← he]
  exact actualPlaneFourier_negativeLaplacian hsC hcC ξ

end RadialPower.ProjectedLinear
