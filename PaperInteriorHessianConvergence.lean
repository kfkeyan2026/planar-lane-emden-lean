import PaperInteriorHessianFromFirstJets
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem uniform_convergence_of_norm_difference {X F : Type*} [NormedAddCommGroup F]
    {u : ℕ → X → F} {U : X → F} {S : Set X}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, ‖u n x-U x‖ < ε) :
    TendstoUniformlyOn u U atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  simpa only [dist_eq_norm,norm_sub_rev] using hn x hx

/-- Convergence of the actual first jets of the solution and forcing gives
uniform convergence of the actual Hessians on every smaller ball. -/
theorem poisson_hessians_converge_of_first_jets
    (u f : ℕ → Plane → ℝ) {U F : Plane → ℝ}
    (hU : ContDiff ℝ 2 U) (hF : ContDiff ℝ 1 F)
    (hP : ∀ y, -Laplacian.laplacian U y = F y)
    (hdu : ∀ R > 0, TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ U) atTop (closedBall 0 R))
    (hdf : ∀ R > 0, TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ F) atTop (closedBall 0 R))
    (hreg : ∀ R > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ 2 (u n) (ball 0 R) ∧ ContDiffOn ℝ 1 (f n) (ball 0 R) ∧
      ∀ y ∈ ball (0:Plane) R, -Laplacian.laplacian (u n) y = f n y) :
    ∀ R > 0, TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (u n)))
      (fderiv ℝ (fderiv ℝ U)) atTop (closedBall 0 R) := by
  intro R hR
  obtain ⟨C,hC,hest⟩ := interior_hessian_bound_from_first_jets hR
  apply uniform_convergence_of_norm_difference
    (F:=Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (u:=fun n => fderiv ℝ (fderiv ℝ (u n)))
    (U:=fderiv ℝ (fderiv ℝ U))
  intro ε hε
  have he : 0 < ε/(2*C) := by positivity
  have h4 : 0 < 4*R := by positivity
  filter_upwards [hreg (4*R) h4,
    Metric.tendstoUniformlyOn_iff.mp (hdu (4*R) h4) _ he,
    Metric.tendstoUniformlyOn_iff.mp (hdf (4*R) h4) _ he] with n hn hnu hnf x hx
  have huc (y) (hy : y ∈ ball (0:Plane) (4*R)) := hn.1.contDiffAt (isOpen_ball.mem_nhds hy)
  have hfc (y) (hy : y ∈ ball (0:Plane) (4*R)) := hn.2.1.contDiffAt (isOpen_ball.mem_nhds hy)
  have hUd (y) := hU.differentiable (by norm_num) y
  have hFd (y) := hF.differentiable (by norm_num) y
  have hb := hest (fun y => u n y-U y) (fun y => F y-f n y)
    (hn.1.sub hU.contDiffOn) (hF.contDiffOn.sub hn.2.1) (by
      intro y hy
      have heq := (huc y hy).laplacian_sub hU.contDiffAt
      change Laplacian.laplacian (u n-U) y = _
      rw [heq]
      linarith [hn.2.2 y hy,hP y]) (ε/(2*C)) he.le (by
      intro y hy
      have hd := ((huc y hy).differentiableAt (by norm_num)).sub (hUd y)
      change ‖fderiv ℝ (u n-U) y‖ ≤ _
      rw [fderiv_sub ((huc y hy).differentiableAt (by norm_num)) (hUd y)]
      exact le_of_lt (by simpa only [dist_eq_norm,norm_sub_rev] using hnu y (ball_subset_closedBall hy))) (by
      intro y hy
      change ‖fderiv ℝ (F-f n) y‖ ≤ _
      rw [fderiv_sub (hFd y) ((hfc y hy).differentiableAt (by norm_num))]
      exact le_of_lt (by simpa only [dist_eq_norm] using hnf y (ball_subset_closedBall hy))) x hx
  have hx4 : x ∈ ball (0:Plane) (4*R) := (closedBall_subset_ball (by linarith : R<4*R)) hx
  have hne : (fun y => fderiv ℝ (fun z => u n z-U z) y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (u n) y-fderiv ℝ U y) := by
    filter_upwards [isOpen_ball.mem_nhds hx4] with y hy
    exact (((huc y hy).differentiableAt (by norm_num)).hasFDerivAt.sub (hUd y).hasFDerivAt).fderiv
  have hhn : DifferentiableAt ℝ (fderiv ℝ (u n)) x :=
    ((huc x hx4).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hhU : DifferentiableAt ℝ (fderiv ℝ U) x :=
    (hU.contDiffAt.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  rw [hne.fderiv_eq] at hb
  change ‖fderiv ℝ (fderiv ℝ (u n)-fderiv ℝ U) x‖ ≤ _ at hb
  rw [fderiv_sub hhn hhU] at hb
  have hc : C*(ε/(2*C)) = ε/2 := by field_simp
  rw [hc] at hb
  exact hb.trans_lt (by linarith : ε/2<ε)

end PlanarArxiv.Concentration
