/- Integration copy: mathematical statements/proofs unchanged from the independently reviewed original transport batch; dedicated namespace avoids an independently defined linear-jet helper in FiniteExpansionSquareJets. Original frozen sources and reviews remain preserved. -/
import FiniteTailOriginalCoordinatesIntegrated
import PowerNearCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.TailOriginalCoordinates

/-- A fixed finite collection of genuine mixed parameter jets transfers
from reciprocal exponent to original exponent with one constant, uniform
for all p≥1 and without losses in the radial exponent. -/
theorem original_parameter_jet_transport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ×(ℝ×ℝ) → E) (z : ℝ×(ℝ×ℝ)),
      1 ≤ z.1 → ContDiffAt ℝ N f (originalToReciprocal z) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ n ≤ N, ‖iteratedFDeriv ℝ n f (originalToReciprocal z)‖ ≤ A) →
      ContDiffAt ℝ N (f ∘ originalToReciprocal) z ∧
      ∀ n ≤ N, ‖iteratedFDeriv ℝ n (f ∘ originalToReciprocal) z‖ ≤ K*A := by
  let B : ℝ := N.factorial
  have hB : 1 ≤ B := by
    dsimp [B]
    exact_mod_cast Nat.factorial_pos N
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨B*B^N,mul_pos hB0 (pow_pos hB0 N),?_⟩
  intro f z hz hf A hA hj
  have hcoord := originalToReciprocal_contDiffAt N (zero_lt_one.trans_le hz)
  refine ⟨hf.comp z hcoord,?_⟩
  intro n hn
  have hfn : ContDiffAt ℝ n f (originalToReciprocal z) := hf.of_le (by exact_mod_cast hn)
  have hcn : ContDiffAt ℝ n originalToReciprocal z := hcoord.of_le (by exact_mod_cast hn)
  have hc : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i originalToReciprocal z‖ ≤ B^i := by
    intro i hi hin
    have hiB : (i.factorial:ℝ) ≤ B := by
      dsimp [B]
      exact_mod_cast Nat.factorial_le (hin.trans hn)
    have hBp : B ≤ B^i := by simpa only [pow_one] using pow_le_pow_right₀ hB hi
    exact (originalToReciprocal_jet_le_factorial hz hi).trans (hiB.trans hBp)
  have hb := norm_iteratedFDeriv_comp_at_le hcn hfn
    (fun i hi => hj i (hi.trans hn)) hc
  have hnB : (n.factorial:ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast Nat.factorial_le hn
  have hpow : B^n ≤ B^N := pow_le_pow_right₀ hB hn
  calc
    _ ≤ (n.factorial:ℝ)*A*B^n := hb
    _ ≤ B*A*B^N := mul_le_mul
      (mul_le_mul_of_nonneg_right hnB hA) hpow (pow_nonneg hB0.le n)
      (mul_nonneg hB0.le hA)
    _ = (B*B^N)*A := by ring

end RadialPower.TailOriginalCoordinates

#print axioms RadialPower.TailOriginalCoordinates.original_parameter_jet_transport
