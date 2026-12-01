import PaperComplexLogDifferential
import PaperC2UniqueDiff
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PlanarArxiv.Conformal

/-- On the convex disk a continuous extension of the true complex
derivative is the genuine real differential at every boundary point. -/
theorem holomorphic_disk_closed_C1 {f d : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1))
    (hd : ContinuousOn d (closedBall 0 1))
    (he : ∀ x ∈ ball (0 : ℂ) 1, deriv f x=d x) :
    ContDiffOn ℝ 1 f (closedBall 0 1) ∧
      ∀ x ∈ closedBall (0 : ℂ) 1,
        HasFDerivWithinAt f (d x • (1 : ℂ →L[ℝ] ℂ)) (closedBall 0 1) x := by
  have hu : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    rw [interior_closedBall _ (by norm_num : (1 : ℝ)≠0)]
    exact ⟨0,mem_ball_self (by norm_num)⟩
  have hH : ContinuousOn (fun x => d x • (1 : ℂ →L[ℝ] ℂ)) (closedBall 0 1) :=
    hd.smul continuousOn_const
  have hi (x : ℂ) (hx : x ∈ ball (0 : ℂ) 1) :
      HasFDerivAt f (d x • (1 : ℂ →L[ℝ] ℂ)) x := by
    have hh := ((hf x hx).differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    rw [he x hx] at hh
    exact hh.complexToReal_fderiv
  have hclosed (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1) :
      HasFDerivWithinAt f (d x • (1 : ℂ →L[ℝ] ℂ)) (closedBall 0 1) x := by
    have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv (x := x)
      (fun y hy => (hi y hy).differentiableAt.differentiableWithinAt)
      (convex_ball (0 : ℂ) 1) isOpen_ball
      (fun y hy => (hc y (by simpa only [closure_ball _ (by norm_num : (1 : ℝ)≠0)] using hy)).mono
        ball_subset_closedBall) (f' := d x • (1 : ℂ →L[ℝ] ℂ)) ?_
    · simpa only [closure_ball _ (by norm_num : (1 : ℝ)≠0)] using hh
    · apply ((hH x hx).mono ball_subset_closedBall).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hi y hy).fderiv.symm
  refine ⟨?_,hclosed⟩
  rw [show (1 : ℕ∞ω)=0+1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
  exact ⟨by norm_num,(fun x => d x • (1 : ℂ →L[ℝ] ℂ)),
    contDiffOn_zero.mpr hH,hclosed⟩

/-- A closed continuous inverse with a nonzero scalar differential has the
reciprocal differential within its literal target closure. -/
theorem closed_inverse_C1 {Ω : Set ℂ} (hu : UniqueDiffOn ℝ (closure Ω))
    {F G d : ℂ → ℂ} (hG : ContinuousOn G (closure Ω))
    (hmap : MapsTo G (closure Ω) (closedBall 0 1))
    (hleft : ∀ x ∈ closure Ω, F (G x)=x)
    (hd : ContinuousOn d (closedBall 0 1))
    (hn : ∀ z ∈ closedBall (0 : ℂ) 1, d z≠0)
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivWithinAt F (d z • (1 : ℂ →L[ℝ] ℂ)) (closedBall 0 1) z) :
    ContDiffOn ℝ 1 G (closure Ω) ∧
      ∀ x ∈ closure Ω,
        HasFDerivWithinAt G ((d (G x))⁻¹ • (1 : ℂ →L[ℝ] ℂ)) (closure Ω) x := by
  have hH : ContinuousOn (fun x => (d (G x))⁻¹ • (1 : ℂ →L[ℝ] ℂ)) (closure Ω) :=
    ((hd.comp hG hmap).inv₀ (fun x hx => hn _ (hmap hx))).smul continuousOn_const
  have hi (x : ℂ) (hx : x ∈ closure Ω) :
      HasFDerivWithinAt G ((d (G x))⁻¹ • (1 : ℂ →L[ℝ] ℂ)) (closure Ω) x := by
    have ht : Tendsto G (𝓝[closure Ω] x) (𝓝[closedBall 0 1] (G x)) :=
      (hG x hx).tendsto_nhdsWithin hmap
    have hh := (hF _ (hmap hx)).of_comp_of_leftInverse
      (f'symm := (d (G x))⁻¹ • (1 : ℂ →L[ℝ] ℂ)) ht (hasFDerivWithinAt_id x (closure Ω))
      (by filter_upwards [self_mem_nhdsWithin] with y hy; exact hleft y hy)
      (by intro z; simp [hn _ (hmap hx)]) hx
    simpa only [ContinuousLinearMap.comp_id] using hh
  refine ⟨?_,hi⟩
  rw [show (1 : ℕ∞ω)=0+1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
  exact ⟨by norm_num,(fun x => (d (G x))⁻¹ • (1 : ℂ →L[ℝ] ℂ)),
    contDiffOn_zero.mpr hH,hi⟩

end PlanarArxiv.Conformal
