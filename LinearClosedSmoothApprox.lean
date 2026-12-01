import LinearDirichletData
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Topology ContDiff BoundedContinuousFunction

namespace RadialPower.ProjectedLinear

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem continuous_compact_smooth_approx {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, |g x - f x| < ε := by
  have huc : UniformContinuousOn f (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with
    ⟨δ, hδ, hfδ⟩
  rcases hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
      (lt_min one_pos hδ) with ⟨g, hgc, hg⟩
  refine ⟨g, hgc, ?_⟩
  intro x hx
  have hdist : dist (g x) (f x) ≤ ε / 2 := by
    apply hg x (ε / 2)
    intro y hy
    rw [mem_ball, lt_min_iff] at hy
    exact (hfδ y (mem_cthickening_of_dist_le _ x _ _ hx hy.1.le) x
      (self_subset_cthickening _ hx) hy.2).le
  simpa only [Real.dist_eq] using hdist.trans_lt (half_lt_self hε)

theorem closed_datum_smooth_approximation {Ω : Set E}
    (hb : Bornology.IsBounded Ω) (f : closure Ω →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x (hx : x ∈ closure Ω), |g x - f ⟨x, hx⟩| < ε := by
  obtain ⟨g, hgc, hg⟩ :=
    continuous_compact_smooth_approx hb.isCompact_closure
      (closedDatumExtension f).continuous hε
  refine ⟨g, hgc, ?_⟩
  intro x hx
  have h := hg x hx
  rw [closedDatumExtension_apply f x hx] at h
  exact h

end RadialPower.ProjectedLinear
