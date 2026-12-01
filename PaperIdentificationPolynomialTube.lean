import PaperIdentificationExponentialAlgebra
import PaperNonlinearClosedBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Multicore

theorem ExpSmall.eventually_le_inverse_square {p f:ℕ→ℝ}
    (hp:Tendsto p atTop atTop) (hf:ExpSmall p f) {ε:ℝ} (hε:0<ε) :
    ∀ᶠn in atTop,|f n|≤ε/(p n)^2 := by
  have ht:=((hf.mul_p hp).mul_p hp).tendsto_zero hp
  have ht':Tendsto (fun n=>|p n*(p n*f n)|) atTop (𝓝 0):=by
    simpa only [abs_zero,Function.comp_def] using continuous_abs.continuousAt.tendsto.comp ht
  filter_upwards [hp.eventually_gt_atTop 0,ht'.eventually (gt_mem_nhds hε)] with n hn hsmall
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  rw [abs_mul,abs_mul,abs_of_pos hn] at hsmall
  nlinarith

theorem closed_pair_polynomial_tube {X:Type*} [TopologicalSpace X]
    {p:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    (a b:ℕ→(X→ᵇℝ)×(X→ᵇℝ))
    (he:∃c>0,∃C>0,∀ᶠn in atTop,∀x:X,
      |(a n).1 x-(b n).1 x|+|(a n).2 x-(b n).2 x|≤C*Real.exp (-c*p n))
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠn in atTop,‖(a n).1-(b n).1‖+‖(a n).2-(b n).2‖≤ε/(p n)^2 := by
  obtain ⟨c,hc,C,hC,he⟩:=he
  have hnorm:ExpSmall p (fun n=>‖(a n).1-(b n).1‖+‖(a n).2-(b n).2‖):=by
    refine ⟨c,hc,2*C,by positivity,?_⟩
    filter_upwards [he] with n hn
    have h₁:‖(a n).1-(b n).1‖≤C*Real.exp (-c*p n):=by
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro x
      change |(a n).1 x-(b n).1 x|≤_
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hn x)
    have h₂:‖(a n).2-(b n).2‖≤C*Real.exp (-c*p n):=by
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro x
      change |(a n).2 x-(b n).2 x|≤_
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hn x)
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith
  exact (hnorm.eventually_le_inverse_square hp hε).mono (fun _ hn=>(le_abs_self _).trans hn)

end PlanarArxiv.Multicore
