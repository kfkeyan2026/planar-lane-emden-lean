import FiniteExpansionWeakTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iteratedJet_sub_le (n : ℕ) {f : H → E} {s : Set H}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContDiffOn ℝ (n+1) f s)
    {C : ℝ} (hb : ∀ z ∈ s, ‖iteratedFDeriv ℝ (n+1) f z‖ ≤ C)
    {x y : H} (hx : x ∈ s) (hy : y ∈ s) :
    ‖iteratedFDeriv ℝ n f y-iteratedFDeriv ℝ n f x‖ ≤ C*‖y-x‖ := by
  apply hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hx hy
  · intro z hz
    exact ((hf z hz).contDiffAt (hs.mem_nhds hz)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self n)
  · intro z hz
    simpa only [norm_fderiv_iteratedFDeriv] using hb z hz

/-- The actual Taylor remainder of a jet, bounded through the actual jet
two orders higher. The constant is deliberately nonoptimal, avoiding any
extra measurability or scalar Taylor-integral hypotheses. -/
theorem norm_iteratedJet_remainder_le (n : ℕ) {f : H → E} {s : Set H}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContDiffOn ℝ (n+2) f s)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z ∈ s, ‖iteratedFDeriv ℝ (n+2) f z‖ ≤ C)
    {x y : H} (hx : x ∈ s) (hy : y ∈ s) :
    ‖iteratedFDeriv ℝ n f y-iteratedFDeriv ℝ n f x-
      (iteratedFDeriv ℝ (n+1) f x).curryLeft (y-x)‖ ≤ C*‖y-x‖^2 := by
  have hsub := hc.segment_subset hx hy
  have hd : ∀ z ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ n f) z := by
    intro z hz
    exact ((hf z hz).contDiffAt (hs.mem_nhds hz)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (show n < n+2 by omega))
  have hdiff : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ (iteratedFDeriv ℝ n f) z-fderiv ℝ (iteratedFDeriv ℝ n f) x‖ ≤ C*‖y-x‖ := by
    intro z hz
    have hjet := norm_iteratedJet_sub_le (n+1) hs hc hf hb hx (hsub hz)
    have heq : ‖fderiv ℝ (iteratedFDeriv ℝ n f) z-fderiv ℝ (iteratedFDeriv ℝ n f) x‖ =
        ‖iteratedFDeriv ℝ (n+1) f z-iteratedFDeriv ℝ (n+1) f x‖ := by
      change ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => H) E)
        (iteratedFDeriv ℝ (n+1) f z)-
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => H) E)
        (iteratedFDeriv ℝ (n+1) f x)‖ = _
      simpa only [dist_eq_norm] using
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => H) E).dist_map
          (iteratedFDeriv ℝ (n+1) f z) (iteratedFDeriv ℝ (n+1) f x)
    rw [heq]
    exact hjet.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hC)
  have hresult := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z hz => hd z (hsub hz)) hdiff (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  convert hresult using 1 <;> try rfl
  ring

end RadialPower

#print axioms RadialPower.norm_iteratedJet_sub_le
#print axioms RadialPower.norm_iteratedJet_remainder_le
