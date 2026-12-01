import LinearUniformTestIntegral
import LinearLocalClassicalDistribution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The limit of genuine local classical equations satisfies the actual
distributional Poisson equation. No derivative convergence or limit PDE is assumed. -/
theorem poisson_local_uniform_limit_distribution
    (u f:ℕ→E→ℝ) {U F:E→ℝ} (hU:Continuous U) (hF:Continuous F)
    (hlu:∀R:ℝ,TendstoUniformlyOn u U atTop (closedBall 0 R))
    (hlf:∀R:ℝ,TendstoUniformlyOn f F atTop (closedBall 0 R))
    (hreg:∀R:ℝ,0<R→∀ᶠn in atTop,
      ContDiffOn ℝ 2 (u n) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (f n) (volume.restrict (ball 0 R)) ∧
      ∀x∈ball (0:E) R,-Laplacian.laplacian (u n) x=f n x) :
    ∀φ:E→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      (∫x,U x*Laplacian.laplacian φ x)=-(∫x,F x*φ x) := by
  intro φ hφ hc
  obtain ⟨R,hR,hs⟩ := hc.isCompact.isBounded.exists_pos_norm_lt
  have hsupport:tsupport φ⊆ball (0:E) R := by
    intro x hx
    simpa only [mem_ball,dist_zero_right] using hs x hx
  have htest:DeGiorgi.IsSmoothTestOn (ball (0:E) R) φ := ⟨hφ,hc,hsupport⟩
  have hL:Continuous (Laplacian.laplacian φ) :=
    continuous_iff_continuousAt.mpr (fun _=>
      (hφ.of_le (by norm_cast : (2:ℕ∞ω)≤∞)).contDiffAt.continuousAt_laplacian)
  have hum:∀ᶠn in atTop,AEStronglyMeasurable (u n) (volume.restrict (ball 0 R)) := by
    filter_upwards [hreg R hR] with n hn
    exact (hn.1.continuousOn.mono (ball_subset_ball (by linarith))).aestronglyMeasurable measurableSet_ball
  have hfm:∀ᶠn in atTop,AEStronglyMeasurable (f n) (volume.restrict (ball 0 R)) :=
    (hreg R hR).mono (fun _ hn=>hn.2.1)
  have hUI:=uniform_ball_test_integral hU.continuousOn hL hum (hlu R)
  have hFI:=uniform_ball_test_integral hF.continuousOn hφ.continuous hfm (hlf R)
  have heq:(fun n=>∫x in ball (0:E) R,u n x*Laplacian.laplacian φ x)=ᶠ[atTop]
      (fun n=>-(∫x in ball (0:E) R,f n x*φ x)) := by
    filter_upwards [hreg R hR] with n hn
    exact local_classical_distribution hR hn.1 hn.2.2 htest
  have hval:=tendsto_nhds_unique hUI (hFI.neg.congr' heq.symm)
  have hzero (x:E) (hx:x∉ball (0:E) R):φ x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hx (hsupport h))
  have hLzero (x:E) (hx:x∉ball (0:E) R):Laplacian.laplacian φ x=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hx
      (hsupport (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx=>by rw [hLzero x hx,mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx=>by rw [hzero x hx,mul_zero])] at hval
  exact hval

end RadialPower.ProjectedLinear
