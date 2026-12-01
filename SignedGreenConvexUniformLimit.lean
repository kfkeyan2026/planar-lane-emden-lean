import SignedGreenC1UniformLimit
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen

theorem uniform_derivative_limit_on_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : Convex ℝ s)
    {f : ℕ → E → F} {D : ℕ → E → E →L[ℝ] F}
    {g : E → F} {G : E → E →L[ℝ] F}
    (hd : ∀ n x, x ∈ s → HasFDerivWithinAt (f n) (D n x) s x)
    (hfg : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hDG : TendstoUniformlyOn D G atTop s) (hG : ContinuousOn G s)
    {x : E} (hx : x ∈ s) : HasFDerivWithinAt g (G x) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hDb⟩ := Metric.continuousWithinAt_iff.mp (hG x hx) (ε/2) (half_pos hε)
  refine mem_nhdsWithin_iff.mpr ⟨δ,hδ,?_⟩
  intro y hy
  have hxy : y ∈ s ∩ ball x δ := ⟨hy.2,hy.1⟩
  have hxx : x ∈ s ∩ ball x δ := ⟨hx,mem_ball_self hδ⟩
  have hevent := Metric.tendstoUniformlyOn_iff.mp hDG (ε/2) (half_pos hε)
  have hbound : ∀ᶠ n in atTop,
      ‖f n y-f n x-G x (y-x)‖ ≤ ε*‖y-x‖ := by
    filter_upwards [hevent] with n hn
    have hder (z : E) (hz : z ∈ s ∩ ball x δ) :
        HasFDerivWithinAt (fun w => f n w-G x w) (D n z-G x) (s ∩ ball x δ) z := by
      exact ((hd n z hz.1).mono inter_subset_left).sub (G x).hasFDerivAt.hasFDerivWithinAt
    have hb (z : E) (hz : z ∈ s ∩ ball x δ) : ‖D n z-G x‖ ≤ ε := by
      have h1 := hn z hz.1
      have h2 := hDb hz.1 hz.2
      rw [dist_eq_norm, norm_sub_rev] at h1
      rw [dist_eq_norm] at h2
      calc
        _ ≤ ‖D n z-G z‖+‖G z-G x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε := by linarith
    have hh := (hs.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hder hb hxx hxy
    simp only [map_sub]
    convert hh using 1
    congr 1
    abel
  have ht : Tendsto (fun n => ‖f n y-f n x-G x (y-x)‖) atTop
      (𝓝 ‖g y-g x-G x (y-x)‖) := ((hfg y hy.2).sub (hfg x hx)).sub_const _ |>.norm
  exact le_of_tendsto ht hbound

theorem uniform_C1_limit_on_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {f : ℕ → E → F} {D : ℕ → E → E →L[ℝ] F}
    {g : E → F} {G : E → E →L[ℝ] F}
    (hD : ∀ n, ContinuousOn (D n) s)
    (hd : ∀ n x, x ∈ s → HasFDerivWithinAt (f n) (D n x) s x)
    (hfg : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hDG : TendstoUniformlyOn D G atTop s) :
    ContDiffOn ℝ 1 g s ∧ ContinuousOn G s ∧
      ∀ x ∈ s, HasFDerivWithinAt g (G x) s x := by
  have hG := hDG.continuousOn (Eventually.of_forall hD).frequently
  have hdg (x : E) (hx : x ∈ s) : HasFDerivWithinAt g (G x) s x := uniform_derivative_limit_on_convex hs hd hfg hDG hG hx
  refine ⟨?_,hG,hdg⟩
  rw [show (1 : ℕ∞ω) = 0+1 by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
  exact ⟨by norm_num,G,contDiffOn_zero.mpr hG,hdg⟩

end RadialPower.SignedGreen


