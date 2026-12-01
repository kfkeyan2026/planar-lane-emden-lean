import LinearHarmonicJetBound
import SignedGreenLogKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine complex harmonic estimate transported by the plane isometry.
Only a bound for the function itself is an input. -/
theorem plane_harmonic_uniform_two_jet_bound {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → ℝ) (M : ℝ), 0 ≤ M →
      HarmonicOnNhd f (ball 0 R) →
      (∀ x ∈ ball (0:E) R, |f x| ≤ M) →
      ∀ x ∈ closedBall (0:E) (R/4), ContDiffAt ℝ 2 f x ∧
        ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n f x‖ ≤ C*M := by
  obtain ⟨C,hC,hb⟩ := harmonic_uniform_two_jet_bound (R:=R/2) (by positivity)
  refine ⟨C,hC,?_⟩
  intro f M hM hf hm
  let F : ℂ → ℝ := f ∘ planeComplex.symm
  have hc : HarmonicOnNhd F (closedBall (0:ℂ) (R/2)) := by
    intro z hz
    have hzR : ‖z‖ ≤ R/2 := by simpa only [mem_closedBall,dist_zero_right] using hz
    have hin : planeComplex.symm z ∈ ball (0:E) R := by
      simp only [mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map]
      linarith
    refine ⟨(hf _ hin).1.comp z planeComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
    filter_upwards [planeComplex.symm.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hin)] with w hw
    change Laplacian.laplacian F w = 0
    rw [show F=f ∘ planeComplex.symm from rfl,planeComplex.symm.laplacian_comp]
    simpa only [Pi.zero_apply] using (hf _ hw).2.eq_of_nhds
  have hbm : ∀ z ∈ closedBall (0:ℂ) (R/2), |F z| ≤ M := by
    intro z hz
    apply hm
    have hzR : ‖z‖ ≤ R/2 := by simpa only [mem_closedBall,dist_zero_right] using hz
    simp only [mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map]
    linarith
  intro x hx
  have hxR : ‖x‖ ≤ R/4 := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hin : x ∈ ball (0:E) R := by
    simp only [mem_ball,dist_zero_right]
    linarith
  have hz : planeComplex x ∈ closedBall (0:ℂ) (R/2/2) := by
    simp only [mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
    linarith
  refine ⟨(hf x hin).1,?_⟩
  intro n hn
  have hnB := (hb F M hM hc hbm (planeComplex x) hz).2 n hn
  have he := planeComplex.symm.norm_iteratedFDeriv_comp_right f (planeComplex x) n
  simpa only [LinearIsometryEquiv.symm_apply_apply] using he.symm.trans_le hnB

end RadialPower.ProjectedLinear
