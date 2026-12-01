import NonlinearLocalClassicalH2
import NonlinearCutoffH2Data
import NonlinearSpatialW22Scaling
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal BigOperators ContDiff
namespace RadialPower.Residual.Spatial
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- On a fixed inner ball, actual value, gradient and Laplacian bounds
give a quantitative genuine H2 witness. No second derivative bound is
assumed; it follows from a compact cutoff and the whole-plane estimate. -/
theorem local_ball_w22_uniform {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → ℝ) {a : ℝ},
      ContDiffOn ℝ 2 f (ball 0 (3*R)) → 0 ≤ a →
      (∀x∈ball (0:E) (3*R),|f x| ≤ a ∧ ‖fderiv ℝ f x‖ ≤ a ∧
        |Laplacian.laplacian f x| ≤ a) →
      HasActualW22Bound f (ball 0 R) (C*a) := by
  let η : ContDiffBump (0:E) := ⟨R,2*R,hR,by linarith⟩
  have hη : ContDiff ℝ 2 (η : E → ℝ) := η.contDiff
  have hηs : tsupport (η : E → ℝ) ⊆ ball 0 (3*R) := by
    rw [η.tsupport_eq]
    exact closedBall_subset_ball (by change 2*R < 3*R; linarith)
  obtain ⟨D,hD,hCut⟩ := fixed_cutoff_H2_data_uniform isOpen_ball hη η.hasCompactSupport hηs
  obtain ⟨B,hB,hWhole⟩ := compact_classical_w22_uniform
  let V := (volume (ball (0:E) R)).toReal^(1/2 : ℝ)
  refine ⟨5*V+16*B*D+1,by dsimp [V]; positivity,?_⟩
  intro f a hf ha hb
  obtain ⟨hg,hgc,_,_,_,hn⟩ := hCut f a hf ha hb
  have hG := hWhole hg hgc
  have hG' : HasActualW22Bound (fun x => η x*f x) univ (B*D*a) :=
    hG.mono (by nlinarith only [mul_le_mul_of_nonneg_left hn hB.le])
  have hinside : ball (0:E) R ⊆ ball 0 (3*R) := ball_subset_ball (by linarith)
  have heq : EqOn f (fun x => η x*f x) (ball 0 R) := by
    intro x hx
    have hx' : x∈closedBall (0:E) η.rIn := ball_subset_closedBall hx
    change f x=η x*f x
    rw [η.one_of_mem_closedBall hx',one_mul]
  have hh := local_classical_w22_of_equal_global isOpen_ball isBounded_ball
    (hf.mono hinside) hg heq ha (fun x hx => ⟨(hb x (hinside hx)).1,
      (hb x (hinside hx)).2.1⟩) hG'
  exact hh.mono (by dsimp [V]; nlinarith only [ha])

end RadialPower.Residual.Spatial
