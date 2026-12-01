import FiniteExpansionMixedCoefficient
import FiniteExpansionProfileJets
import FiniteExpansionQuantitativeEvenTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem norm_iteratedFDeriv_secondPartial_le {F : ℝ×ℝ → H} {z : ℝ×ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ (n+1) F z) :
    ‖iteratedFDeriv ℝ n (secondPartial F) z‖ ≤ ‖iteratedFDeriv ℝ (n+1) F z‖ := by
  have he : secondPartial F =ᶠ[𝓝 z] (fun x => fderiv ℝ F x (0,1)) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact secondPartial_eq_fderiv (hx.differentiableAt (by simp))
  rw [he.iteratedFDeriv (𝕜 := ℝ) n |>.eq_of_nhds]
  have hh := norm_iteratedFDeriv_clm_apply_const
    (c := ((0:ℝ),1)) (hf.fderiv_right (m := n) (by simp)) (le_refl (n : ℕ∞ω))
  simpa only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one,
    one_mul,norm_iteratedFDeriv_fderiv] using hh

theorem norm_iteratedDeriv_fst_slice_le {F : ℝ×ℝ → H} (n : ℕ) (t τ : ℝ)
    (hf : ContDiffAt ℝ n F (t,τ)) :
    ‖iteratedDeriv n (fun x => F (x,τ)) t‖ ≤ ‖iteratedFDeriv ℝ n F (t,τ)‖ := by
  let L : ℝ →L[ℝ] ℝ×ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  let g : ℝ×ℝ → H := fun z => F (z+(0,τ))
  have hg : ContDiffAt ℝ n g (L t) := by
    have hh : ContDiffAt ℝ n F (L t+(0,τ)) := by simpa [L] using hf
    exact hh.comp (L t) (contDiffAt_id.add contDiffAt_const)
  have heq : (fun x => F (x,τ))=g ∘ L := by
    funext x
    simp [g,L]
  rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv,heq,iteratedFDeriv_comp_linear_local n L hg]
  have hh := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n g (L t)) (fun _ : Fin n => L)
  simpa [L,g,iteratedFDeriv_comp_add_right,ContinuousLinearMap.norm_inl] using hh

theorem norm_iteratedDeriv_central_le {F : ℝ×ℝ → H} (n : ℕ) (t τ : ℝ)
    (hf : ContDiffAt ℝ (n+1) F (t,τ)) :
    ‖iteratedDeriv n (fun x => deriv (fun y => F (x,y)) τ) t‖ ≤
      ‖iteratedFDeriv ℝ (n+1) F (t,τ)‖ :=
  (norm_iteratedDeriv_fst_slice_le n t τ (secondPartial_contDiffAt n hf)).trans
    (norm_iteratedFDeriv_secondPartial_le n hf)

end RadialPower

#print axioms RadialPower.norm_iteratedFDeriv_secondPartial_le
#print axioms RadialPower.norm_iteratedDeriv_fst_slice_le
#print axioms RadialPower.norm_iteratedDeriv_central_le
