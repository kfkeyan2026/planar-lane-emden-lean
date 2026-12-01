import FiniteExpansionProfileJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology ContDiff

noncomputable section

namespace RadialPower

theorem neg_germ_parameter_jets
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : H → ℝ} {x : H} {N : ℕ}
    (hg : ContDiffAt ℝ N g x)
    (he : f =ᶠ[𝓝 x] (fun y => -g y)) :
    ContDiffAt ℝ N f x ∧ ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n f x‖ = ‖iteratedFDeriv ℝ n g x‖ := by
  refine ⟨hg.neg.congr_of_eventuallyEq he, ?_⟩
  intro n hn
  have hj :
      iteratedFDeriv ℝ n f x =
        iteratedFDeriv ℝ n (fun y => -g y) x :=
    (he.iteratedFDeriv ℝ n).eq_of_nhds
  rw [hj]
  change ‖iteratedFDeriv ℝ n (-g) x‖ =
    ‖iteratedFDeriv ℝ n g x‖
  rw [iteratedFDeriv_neg_apply, norm_neg]

theorem div_germ_parameter_jets
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : H → ℝ} {x : H} {N : ℕ} {r : ℝ}
    (hr : 0 < r)
    (hg : ContDiffAt ℝ N g x)
    (he : f =ᶠ[𝓝 x] (fun y => g y / r)) :
    ContDiffAt ℝ N f x ∧ ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n f x‖ = ‖iteratedFDeriv ℝ n g x‖ / r := by
  have hdiv :
      (fun y => g y / r) = (fun y => r⁻¹ • g y) := by
    funext y
    simp only [smul_eq_mul, div_eq_mul_inv]
    exact mul_comm (g y) r⁻¹
  have he' : f =ᶠ[𝓝 x] (fun y => r⁻¹ • g y) := by
    simpa only [hdiv] using he
  refine ⟨(hg.const_smul r⁻¹).congr_of_eventuallyEq he', ?_⟩
  intro n hn
  have hgn : ContDiffAt ℝ n g x :=
    hg.of_le (by exact_mod_cast hn)
  have hj :
      iteratedFDeriv ℝ n f x =
        iteratedFDeriv ℝ n (fun y => r⁻¹ • g y) x :=
    (he'.iteratedFDeriv ℝ n).eq_of_nhds
  rw [hj, iteratedFDeriv_const_smul_apply' hgn, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_mul_inv]
  exact mul_comm r⁻¹ ‖iteratedFDeriv ℝ n g x‖

end RadialPower

#print axioms RadialPower.neg_germ_parameter_jets
#print axioms RadialPower.div_germ_parameter_jets
