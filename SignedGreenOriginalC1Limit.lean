import SignedGreenChartUniformLimit
import SignedGreenSummableUniformLimit
import SignedGreenDomainChart
import ProjectionClassicalUniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem original_domain_C1_uniform_limit {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {f : ℕ → E → ℝ} {g : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) (closure Ω))
    (hfg : ∀ x ∈ closure Ω, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hDG : TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) (closure Ω)) G atTop (closure Ω)) :
    ContDiffOn ℝ 1 g (closure Ω) ∧ ContinuousOn G (closure Ω) ∧
      ∀ x ∈ closure Ω, HasFDerivWithinAt g (G x) (closure Ω) x := by
  have hu := finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph
  have hG := hDG.continuousOn (Eventually.of_forall
    (fun n => (hf n).continuousOn_fderivWithin hu (by norm_num))).frequently
  have hdg (x : E) (hx : x ∈ closure Ω) : HasFDerivWithinAt g (G x) (closure Ω) x := by
    obtain ⟨T,S,hT,hTi,hSc,hS,_hu,hpoint,hsub,hnhds⟩ :=
      closed_domain_compact_convex_chart hΩ hgraph hx isOpen_univ (mem_univ x)
    have hsub' : T '' S ⊆ closure Ω := fun y hy => (hsub hy).1
    have hh := chart_uniform_derivative_limit hSc hS T hT (hTi.differentiable one_ne_zero)
      (fun n y hy => ((hf n).differentiableOn (by norm_num) y (hsub' hy)).hasFDerivWithinAt.mono hsub')
      (fun y hy => hfg y (hsub' hy)) (hDG.mono hsub') (hG.mono hsub') hpoint
    exact hh.mono_of_mem_nhdsWithin hnhds
  refine ⟨?_,hG,hdg⟩
  rw [show (1 : ℕ∞ω) = 0+1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
  exact ⟨by norm_num,G,contDiffOn_zero.mpr hG,hdg⟩

theorem original_domain_summable_C1_limit {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {f : ℕ → E → ℝ} (hf : ∀ n, ContDiffOn ℝ 1 (f n) (closure Ω))
    {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (hv : ∀ n x, x ∈ closure Ω → |f (n+1) x-f n x| ≤ a n)
    (hd : ∀ n x, x ∈ closure Ω →
      ‖fderivWithin ℝ (f (n+1)) (closure Ω) x-fderivWithin ℝ (f n) (closure Ω) x‖ ≤ b n) :
    ∃ g : E → ℝ, ContDiffOn ℝ 1 g (closure Ω) ∧
      TendstoUniformlyOn f g atTop (closure Ω) ∧
      TendstoUniformlyOn (fun n => fderivWithin ℝ (f n) (closure Ω))
        (fderivWithin ℝ g (closure Ω)) atTop (closure Ω) ∧
      (∀ x ∈ closure Ω, |g x-f 0 x| ≤ ∑' n,a n) ∧
      ∀ x ∈ closure Ω, ‖fderivWithin ℝ g (closure Ω) x-
        fderivWithin ℝ (f 0) (closure Ω) x‖ ≤ ∑' n,b n := by
  obtain ⟨g,hg,hgb⟩ := uniform_limit_of_summable_increments (f := f) (s := closure Ω) ha
    (fun n x hx => by simpa only [Real.norm_eq_abs] using hv n x hx)
  obtain ⟨G,hG,hGb⟩ := uniform_limit_of_summable_increments (f := fun n => fderivWithin ℝ (f n) (closure Ω)) (s := closure Ω) hb hd
  obtain ⟨hgc,_hGc,hdg⟩ := original_domain_C1_uniform_limit hΩ hΩb hgraph hf
    (fun x hx => hg.tendsto_at hx) hG
  have he (x : E) (hx : x ∈ closure Ω) : fderivWithin ℝ g (closure Ω) x=G x :=
    (hdg x hx).fderivWithin (finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph x hx)
  refine ⟨g,hgc,hg,hG.congr_right (fun x hx => (he x hx).symm),?_,?_⟩
  · simpa only [Real.norm_eq_abs] using hgb
  · intro x hx
    rw [he x hx]
    exact hGb x hx

end RadialPower.SignedGreen

