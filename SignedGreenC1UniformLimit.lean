import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace RadialPower.SignedGreen

theorem uniform_C1_limit_on_convex_closure
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) (hc : Convex ℝ s)
    (hu : UniqueDiffOn ℝ (closure s))
    {f : ℕ → E → F} {D : ℕ → E → E →L[ℝ] F}
    {g : E → F} {G : E → E →L[ℝ] F}
    (hf : ∀ n, ContinuousOn (f n) (closure s))
    (hD : ∀ n, ContinuousOn (D n) (closure s))
    (hd : ∀ n x, x ∈ s → HasFDerivAt (f n) (D n x) x)
    (hfg : TendstoUniformlyOn f g atTop (closure s))
    (hDG : TendstoUniformlyOn D G atTop (closure s)) :
    ContDiffOn ℝ 1 g (closure s) ∧ ContinuousOn G (closure s) ∧
      ∀ x ∈ closure s, HasFDerivWithinAt g (G x) (closure s) x := by
  have hg : ContinuousOn g (closure s) := hfg.continuousOn (Filter.Eventually.of_forall hf).frequently
  have hG : ContinuousOn G (closure s) := hDG.continuousOn (Filter.Eventually.of_forall hD).frequently
  have hder (x : E) (hx : x ∈ s) : HasFDerivAt g (G x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hs (hDG.mono subset_closure) hd
      (fun y hy => hfg.tendsto_at (subset_closure hy)) hx
  have hclose (x : E) (hx : x ∈ closure s) : HasFDerivWithinAt g (G x) (closure s) x := by
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hder y hy).differentiableAt.differentiableWithinAt) hc hs
      (fun y hy => (hg y hy).mono subset_closure)
    apply ((hG x hx).mono subset_closure).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hder y hy).fderiv.symm
  refine ⟨?_,hG,hclose⟩
  rw [show (1 : ℕ∞ω) = 0+1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
  exact ⟨by norm_num, G, contDiffOn_zero.mpr hG, hclose⟩

end RadialPower.SignedGreen
