import PowerParameterComplete
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Uniform quantitative continuity of the actual positive-part source
on a compact argument interval, including the zero-parameter limit. -/
theorem parameterPower_compact_lipschitz (A : ℝ) (_hA : 0 ≤ A) :
    ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ ∀ ρ σ z w : ℝ,
      ρ ∈ Icc 0 R → σ ∈ Icc 0 R → z ∈ Icc (-A) A → w ∈ Icc (-A) A →
      |parameterPower ρ z-parameterPower σ w| ≤ K*max |ρ-σ| |z-w| := by
  obtain ⟨R,C,hR,hC,horder,hbound⟩ := parameterPower_full_uniform_bound 1 A (1/2)
    (by norm_num) (by norm_num)
  let K := C*(1+A^4)*Real.exp (A/2)
  have hK : 0 < K := by dsimp [K]; positivity
  let S : Set (ℝ×ℝ) := Icc 0 R ×ˢ Icc (-A) A
  have hS : Convex ℝ S := (convex_Icc 0 R).prod (convex_Icc (-A) A)
  have hd : ∀ x ∈ S, HasFDerivWithinAt (fun q : ℝ×ℝ => parameterPower q.1 q.2)
      (fderivWithin ℝ (fun q : ℝ×ℝ => parameterPower q.1 q.2) {q | 0 ≤ q.1} x) S x := by
    intro x hx
    have hn : (1:ℝ)*x.1 < 1 := by simpa using hx.1.2.trans_lt (by simpa using horder)
    exact ((parameterPower_contDiffWithinAt 1 hx.1.1 (by simpa using hn)).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt.mono (fun _ hy => hy.1.1)
  have hb : ∀ x ∈ S,
      ‖fderivWithin ℝ (fun q : ℝ×ℝ => parameterPower q.1 q.2) {q | 0 ≤ q.1} x‖ ≤ K := by
    intro x hx
    rw [← norm_iteratedFDerivWithin_one _ (parameter_halfplane_uniqueDiff x hx.1.1)]
    have hh := hbound 1 le_rfl x.1 x.2 hx.1.1 hx.1.2 hx.2.2
    have habs : |x.2| ≤ A := abs_le.mpr hx.2
    have he : Real.exp ((1-(1/2:ℝ))*x.2) ≤ Real.exp (A/2) :=
      Real.exp_le_exp.mpr (by linarith [hx.2.2])
    norm_num [parameterPowerPolynomialOrder] at hh
    exact hh.trans (by dsimp [K]; gcongr; linarith [hx.2.2])
  refine ⟨R,K,hR,hK,?_⟩
  intro ρ σ z w hρ hσ hz hw
  have hh := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (show (σ,w) ∈ S from ⟨hσ,hw⟩) (show (ρ,z) ∈ S from ⟨hρ,hz⟩)
  simpa only [Real.norm_eq_abs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub] using hh

theorem parameterPower_compact_zero_error (A : ℝ) (hA : 0 ≤ A) :
    ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ ∀ ρ z : ℝ,
      ρ ∈ Icc 0 R → z ∈ Icc (-A) A →
      |parameterPower ρ z-Real.exp z| ≤ K*ρ := by
  obtain ⟨R,K,hR,hK,hb⟩ := parameterPower_compact_lipschitz A hA
  refine ⟨R,K,hR,hK,?_⟩
  intro ρ z hρ hz
  simpa only [parameterPower_zero,sub_zero,sub_self,abs_zero,abs_of_nonneg hρ.1,
    max_eq_left hρ.1] using hb ρ 0 z z hρ ⟨le_rfl,hR.le⟩ hz hz

end RadialPower

#print axioms RadialPower.parameterPower_compact_lipschitz
#print axioms RadialPower.parameterPower_compact_zero_error
