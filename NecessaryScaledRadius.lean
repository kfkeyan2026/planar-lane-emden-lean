import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.LocalDefects

theorem shrinking_scale_log_and_radius {δ : ℕ → ℝ} {ρ : ℝ}
    (hδ : ∀ n,0<δ n) (hδt : Tendsto δ atTop (𝓝 0)) (hρ : 0<ρ) :
    Tendsto (fun n => Real.log (1/δ n)) atTop atTop ∧
    Tendsto (fun n => ρ/δ n) atTop atTop ∧
    (∀ᶠ n in atTop,1≤ρ/δ n) ∧
    (∀ᶠ n in atTop,Real.log (ρ/δ n)≤2*Real.log (1/δ n)) := by
  have hd : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδt,Eventually.of_forall hδ⟩
  have hi : Tendsto (fun n => 1/δ n) atTop atTop := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hd
  have hL : Tendsto (fun n => Real.log (1/δ n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hi
  have hR : Tendsto (fun n => ρ/δ n) atTop atTop := by
    simpa only [mul_one_div] using hi.const_mul_atTop hρ
  refine ⟨hL,hR,hR.eventually (eventually_ge_atTop 1),?_⟩
  filter_upwards [hL.eventually (eventually_ge_atTop (Real.log ρ))] with n hn
  have he : Real.log (ρ/δ n)=Real.log ρ+Real.log (1/δ n) := by
    rw [Real.log_div hρ.ne' (hδ n).ne']
    simp only [one_div,Real.log_inv,sub_eq_add_neg]
  rw [he]
  linarith

end RadialPower.LocalDefects
