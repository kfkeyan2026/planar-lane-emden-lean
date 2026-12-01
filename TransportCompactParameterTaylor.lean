import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Transport

theorem compact_fiber_first_order_taylor
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set F} (hK : IsCompact K)
    (f : E × F → G) (hf : ContDiff ℝ 1 f) (a : E) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝 a, ∀ x ∈ K,
      ‖f (b, x) - f (a, x) -
          fderiv ℝ (fun c => f (c, x)) a (b - a)‖ ≤
        ε * ‖b - a‖ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hq (c : E) (x : F) :
      HasFDerivAt (fun z : E => (z, x))
        (ContinuousLinearMap.inl ℝ E F) c := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
      add_zero, zero_add] using
      ((ContinuousLinearMap.inl ℝ E F).hasFDerivAt
        (x := c)).add_const ((0 : E), x)
  have hpartial (c : E) (x : F) :
      fderiv ℝ (fun z => f (z, x)) c =
        (fderiv ℝ f (c, x)).comp (ContinuousLinearMap.inl ℝ E F) :=
    ((hfd (c, x)).hasFDerivAt.comp c (hq c x)).fderiv
  let D : E → K → E →L[ℝ] G :=
    fun c x =>
      (fderiv ℝ f (c, (x : F))).comp
        (ContinuousLinearMap.inl ℝ E F)
  have hD : Continuous (fun p : E × K => D p.1 p.2) := by
    have hp : Continuous (fun p : E × K => (p.1, (p.2 : F))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    exact ((hf.continuous_fderiv (by norm_num)).comp hp).clm_comp
      continuous_const
  have hU : TendstoUniformly D (D a) (𝓝 a) :=
    Continuous.tendstoUniformly D hD a
  intro ε hε
  have hbound : ∀ᶠ c in 𝓝 a, ∀ x : K, dist (D a x) (D c x) < ε :=
    (Metric.tendstoUniformly_iff.mp hU) ε hε
  rcases Metric.mem_nhds_iff.mp hbound with ⟨δ, hδ, hball⟩
  filter_upwards [Metric.ball_mem_nhds a hδ] with b hb
  intro x hx
  have hd (c : E) :
      DifferentiableAt ℝ (fun z => f (z, x)) c :=
    ((hfd (c, x)).hasFDerivAt.comp c (hq c x)).differentiableAt
  have hderiv (c : E) (hc : c ∈ Metric.ball a δ) :
      ‖fderiv ℝ (fun z => f (z, x)) c -
          fderiv ℝ (fun z => f (z, x)) a‖ ≤ ε := by
    rw [hpartial c x, hpartial a x]
    simpa only [D, dist_eq_norm, norm_sub_rev] using
      (hball hc ⟨x, hx⟩).le
  exact (convex_ball a δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun c _ => hd c) hderiv
    (Metric.mem_ball_self hδ) hb

end RadialPower.Transport
