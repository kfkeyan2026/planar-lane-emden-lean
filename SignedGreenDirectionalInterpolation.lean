import SignedGreenOneSidedTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Metric
open scoped Topology ContDiff

namespace RadialPower.SignedGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine C2 function on a uniquely differentiable set satisfies the
one-sided interpolation estimate in any unit direction whose segment stays
in the set. Both derivatives are the actual within derivatives. -/
theorem directional_holder_interpolation {S : Set E} (hS : UniqueDiffOn ℝ S)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f S) {x v : E}
    {t A H β : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hH : 0 ≤ H) (hβ : 0 ≤ β)
    (hv : ‖v‖ ≤ 1)
    (hseg : ∀ s ∈ Icc (0 : ℝ) (2*t), x+s • v ∈ S)
    (hval : ∀ y ∈ S, |f y| ≤ A)
    (hholder : ∀ y ∈ S, ∀ z ∈ S,
      ‖iteratedFDerivWithin ℝ 2 f S y-iteratedFDerivWithin ℝ 2 f S z‖ ≤ H*dist y z^β) :
    |fderivWithin ℝ f S x v| ≤ 4*A/t+4*H*(2*t)^β*t := by
  let γ : ℝ → E := fun s => x+s • v
  let g : ℝ → ℝ := f ∘ γ
  let g1 : ℝ → ℝ := fun s => fderivWithin ℝ f S (γ s) v
  let g2 : ℝ → ℝ := fun s => fderivWithin ℝ (fderivWithin ℝ f S) S (γ s) v v
  have hγ (s : ℝ) : HasDerivAt γ v s := by
    simpa only [γ,one_smul,id_eq] using ((hasDerivAt_id s).smul_const v).const_add x
  have hγmap : MapsTo γ (Icc (0 : ℝ) (2*t)) S := hseg
  have hx : x ∈ S := by simpa [γ] using hseg 0 ⟨le_rfl,by positivity⟩
  have hD1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (2*t)) :
      HasDerivWithinAt g (g1 s) (Icc 0 (2*t)) s :=
    ((hf.differentiableOn (by norm_num) _ (hγmap hs)).hasFDerivWithinAt).comp_hasDerivWithinAt
      s (hγ s).hasDerivWithinAt hγmap
  have hFD : ContDiffOn ℝ 1 (fderivWithin ℝ f S) S := hf.fderivWithin hS (by norm_num)
  have hD2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (2*t)) :
      HasDerivWithinAt g1 (g2 s) (Icc 0 (2*t)) s := by
    have hh := ((hFD.differentiableOn (by norm_num) _ (hγmap hs)).hasFDerivWithinAt).comp_hasDerivWithinAt
      s (hγ s).hasDerivWithinAt hγmap
    simpa only [g1,g2,ContinuousLinearMap.map_zero,add_zero,Function.comp_apply] using
      hh.clm_apply ((hasDerivAt_const s v).hasDerivWithinAt)
  have h2eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (2*t)) :
      g2 s = iteratedFDerivWithin ℝ 2 f S (γ s) ![v,v] := by
    exact (iteratedFDerivWithin_two_apply f hS (hγmap hs) ![v,v]).symm
  have hhold (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (2*t)) : |g2 s-g2 0| ≤ H*s^β := by
    rw [h2eq s hs,h2eq 0 ⟨le_rfl,by positivity⟩]
    have heval := (iteratedFDerivWithin ℝ 2 f S (γ s)-
      iteratedFDerivWithin ℝ 2 f S (γ 0)).le_opNorm ![v,v]
    have hprod : ∏ i : Fin 2, ‖(![v,v] : Fin 2 → E) i‖ ≤ 1 := by
      simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] using
        mul_le_mul hv hv (norm_nonneg v) (by norm_num : (0 : ℝ) ≤ 1)
    have heval' : |iteratedFDerivWithin ℝ 2 f S (γ s) ![v,v]-
        iteratedFDerivWithin ℝ 2 f S (γ 0) ![v,v]| ≤
        ‖iteratedFDerivWithin ℝ 2 f S (γ s)-iteratedFDerivWithin ℝ 2 f S (γ 0)‖ := by
      have hh := heval.trans
        ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (mul_one _))
      simpa only [sub_apply,Real.norm_eq_abs] using hh
    have hdist : dist (γ s) (γ 0) ≤ s := by
      simp only [γ,zero_smul,add_zero,dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_left hv hs.1).trans_eq (mul_one s)
    exact heval'.trans ((hholder _ (hγmap hs) _ (by simpa [γ] using hx)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hβ) hH))
  have hh := one_sided_holder_derivative_bound g g1 g2 ht hA hH hβ hD1 hD2
    (fun s hs => hval _ (hγmap hs)) hhold
  simpa only [g1,γ,zero_smul,add_zero] using hh

end RadialPower.SignedGreen
