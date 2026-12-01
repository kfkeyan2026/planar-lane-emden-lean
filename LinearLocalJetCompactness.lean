import LinearLocalC1Estimate
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => ℝ × (E →L[ℝ] ℝ)

/-- Compact closure of actual value/derivative pairs of locally bounded
Poisson solutions, in the uniform norm of the full jet pair. -/
theorem local_poisson_jet_precompact {R a M:ℝ}
    (hR:0<R) (ha:0<a) (ha1:a<1) (hM:0≤M)
    (A:Set (closedBall (0:E) (R/4) →ᵇ J))
    (hA:∀g∈A,∃u f:E→ℝ,
      ContDiffOn ℝ 2 u (ball 0 (2*R)) ∧
      AEStronglyMeasurable f (volume.restrict (ball 0 R)) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian u x=f x) ∧
      (∀ᵐx ∂volume.restrict (ball 0 R),|f x|≤M) ∧
      (∀x∈ball (0:E) R,|u x|≤M) ∧
      ∀x:closedBall (0:E) (R/4),g x=(u x,fderiv ℝ u x)) :
    IsCompact (closure A) := by
  let S := closedBall (0:E) (R/4)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) (R/4))
  obtain ⟨C,hC,hbound⟩ := local_poisson_uniform_C1_modulus hR ha ha1
  have hm (g:closedBall (0:E) (R/4) →ᵇ J) (hg:g∈A) :
      (∀x,‖g x‖≤C*M) ∧
      ∀x y,dist (g x) (g y)≤C*M*(dist x y+(dist x y)^a) := by
    obtain ⟨u,f,hu,hf,he,hfb,hub,hgEq⟩ := hA g hg
    have hb := hbound u f hu hf he M hM hfb hub
    have hdu (x:E) (hx:x∈S) : DifferentiableAt ℝ u x := by
      have hi:x∈ball (0:E) (2*R) := by
        have hh:=mem_closedBall.mp hx
        apply mem_ball.mpr
        linarith
      exact ((hu x hi).contDiffAt (isOpen_ball.mem_nhds hi)).differentiableAt (by norm_num)
    have hval (x y:S) : |u x-u y|≤C*M*‖(x:E)-y‖ := by
      have hh := (convex_closedBall (0:E) (R/4)).norm_image_sub_le_of_norm_fderiv_le
        hdu (fun z hz => (le_add_of_nonneg_left (abs_nonneg _)).trans (hb.1 z hz)) y.property x.property
      simpa only [Real.norm_eq_abs] using hh
    constructor
    · intro x
      rw [hgEq x,Prod.norm_def]
      apply max_le
      · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hb.1 x x.property)
      · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hb.1 x x.property)
    · intro x y
      rw [hgEq x,hgEq y,Prod.dist_eq]
      apply max_le
      · have hh:=hval x y
        rw [Real.dist_eq]
        apply hh.trans
        have hz:0≤C*M*‖(x:E)-y‖^a := by positivity
        change C*M*‖(x:E)-y‖≤C*M*(‖(x:E)-y‖+‖(x:E)-y‖^a)
        nlinarith only [hz]
      · simpa only [dist_eq_norm,Subtype.dist_eq] using hb.2 x x.property y y.property
  have hlim : Tendsto (fun t:ℝ=>C*M*(t+t^a)) (𝓝 0) (𝓝 0) := by
    have hh : ContinuousAt (fun t:ℝ=>C*M*(t+t^a)) 0 := by
      apply ContinuousAt.const_mul
      apply continuousAt_id.add
      exact Real.continuousAt_rpow_const _ _ (Or.inr ha.le)
    simpa only [Real.zero_rpow ha.ne',add_zero,mul_zero] using hh.tendsto
  have hequi : Equicontinuous ((↑):A→S→J) :=
    Metric.equicontinuous_of_continuity_modulus (fun t:ℝ=>C*M*(t+t^a)) hlim
      ((↑):A→S→J) (fun x y g=>(hm g g.property).2 x y)
  apply BoundedContinuousFunction.arzela_ascoli (closedBall (0:J) (C*M))
    (isCompact_closedBall (0:J) (C*M)) A ?_ hequi
  intro g x hg
  simpa only [mem_closedBall,dist_zero_right] using (hm g hg).1 x

end RadialPower.ProjectedLinear
