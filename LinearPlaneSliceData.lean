import LinearPlaneHilbertLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
namespace RadialPower.ProjectedLinear

/-- One compact planar datum gives common support, first derivative, and
first absolute moment bounds for all of its one-dimensional slices. -/
theorem compact_plane_slice_uniform_data {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ A K L : ℝ, 0 < A ∧ 0 ≤ K ∧ 0 ≤ L ∧
      (∀ a : ℝ, tsupport (fun t : ℝ => f (a,t)) ⊆ Metric.ball 0 A) ∧
      (∀ a t : ℝ, ‖deriv (fun t : ℝ => f (a,t)) t‖ ≤ K) ∧
      (∀ a : ℝ, (∫ t : ℝ, |t*f (a,t)|) ≤ L) ∧
      (∀ a : ℝ, A ≤ |a| → ∀ t : ℝ, f (a,t) = 0) := by
  obtain ⟨A,hA,hAs⟩ := hfc.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  obtain ⟨K,hK⟩ := (hf.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hfc.fderiv (𝕜 := ℝ))
  obtain ⟨M,hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hnorm (z : ℝ × ℝ) (hz : z ∈ tsupport f) : ‖z‖ < A := by
    simpa only [Metric.mem_ball,dist_zero_right] using hAs hz
  have hs (a : ℝ) : tsupport (fun t : ℝ => f (a,t)) ⊆ Metric.ball 0 A := by
    intro t ht
    have hp : (a,t) ∈ tsupport f :=
      tsupport_comp_subset_preimage (f := fun t : ℝ => (a,t)) f
        (continuous_const.prodMk continuous_id) ht
    have h := (norm_snd_le (a,t)).trans_lt (hnorm (a,t) hp)
    simpa only [Metric.mem_ball,dist_zero_right] using h
  refine ⟨A,K,2*A*(A*M),hA,hK0,by positivity,hs,?_,?_,?_⟩
  · intro a t
    have hc := ((hf.differentiable (by norm_num)) (a,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))
    have hd : deriv (fun t : ℝ => f (a,t)) t = fderiv ℝ f (a,t) (0,1) := hc.deriv
    rw [hd]
    calc
      _ ≤ ‖fderiv ℝ f (a,t)‖*‖((0,1) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K := by simpa using hK (a,t)
  · intro a
    have hcf : Continuous (fun t : ℝ => t*f (a,t)) :=
      continuous_id.mul (hf.continuous.comp (continuous_const.prodMk continuous_id))
    have hif : Integrable (fun t : ℝ => t*f (a,t)) :=
      hcf.integrable_of_hasCompactSupport (compactSupport_real_slice hfc a).mul_left
    let g : ℝ → ℝ := (Icc (-A) A).indicator (fun _ => A*M)
    have hig : Integrable g := (integrable_indicator_iff measurableSet_Icc).2
      continuous_const.integrableOn_Icc
    have hpoint (t : ℝ) : |t*f (a,t)| ≤ g t := by
      by_cases ht : t ∈ Icc (-A) A
      · rw [show g t = A*M from indicator_of_mem ht _]
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ht) (by simpa only [Real.norm_eq_abs] using hM (a,t))
          (abs_nonneg _) hA.le
      · have hz : f (a,t) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro ht'
          have hball := hnorm (a,t) ht'
          have hat : |t| < A := by simpa only [Real.norm_eq_abs] using (norm_snd_le (a,t)).trans_lt hball
          exact ht (abs_le.mp hat.le)
        simp [hz,g,ht]
    have hle := integral_mono_ae hif.norm hig (Eventually.of_forall hpoint)
    have hg : (∫ t : ℝ, g t) = 2*A*(A*M) := by
      dsimp [g]
      rw [integral_indicator measurableSet_Icc]
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
      simp only [smul_eq_mul]
      ring
    simpa only [Real.norm_eq_abs,hg] using hle
  · intro a ha t
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hlt := (norm_fst_le (a,t)).trans_lt (hnorm (a,t) ht)
    have haa : ‖a‖ = |a| := Real.norm_eq_abs a
    rw [haa] at hlt
    exact (not_lt_of_ge ha) hlt

end RadialPower.ProjectedLinear
