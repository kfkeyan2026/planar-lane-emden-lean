import PowerNearCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- A logarithmic weight in each inner derivative is cancelled by the
weighted bound on the genuine outer jets. -/
theorem norm_iteratedFDeriv_comp_weighted_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} (n : ℕ)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    {A W C : ℝ} (hW : 0 < W)
    (houter : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖*W^n ≤ A)
    (hinner : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ (W*C)^i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial*A*C^n := by
  have hb := norm_iteratedFDeriv_comp_at_le hf hg
    (C := A/W^n) (D := W*C)
    (fun i hi => (le_div_iff₀ (pow_pos hW n)).mpr (houter i hi)) hinner
  have he : (n.factorial:ℝ)*(A/W^n)*(W*C)^n=n.factorial*A*C^n := by
    rw [mul_pow]
    field_simp
  rwa [he] at hb

end RadialPower

#print axioms RadialPower.norm_iteratedFDeriv_comp_weighted_le
