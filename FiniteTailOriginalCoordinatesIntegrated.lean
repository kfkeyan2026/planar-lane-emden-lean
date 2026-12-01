/- Integration copy: mathematical statements/proofs unchanged from the independently reviewed original transport batch; dedicated namespace avoids an independently defined linear-jet helper in FiniteExpansionSquareJets. Original frozen sources and reviews remain preserved. -/
import FiniteExpansionProfileJets
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.TailOriginalCoordinates

/-- The literal change from the original exponent to its reciprocal. -/
def originalToReciprocal (z : ℝ×(ℝ×ℝ)) : ℝ×(ℝ×ℝ) := (z.1⁻¹,z.2)

theorem norm_iteratedFDeriv_inv_le_factorial (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ‖iteratedFDeriv ℝ n (fun t : ℝ => t⁻¹) p‖ ≤ n.factorial := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow : ‖p^(-1-(n:ℤ))‖ ≤ 1 := by
    rw [show -1-(n:ℤ) = -((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,
      norm_inv,norm_pow,Real.norm_eq_abs,abs_of_pos hp0,←inv_pow]
    exact pow_le_one₀ (inv_nonneg.mpr hp0.le) ((inv_le_one₀ hp0).mpr hp)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate]
  change ‖(deriv^[n] Inv.inv) p‖ ≤ (n.factorial:ℝ)
  rw [iter_deriv_inv,norm_mul,norm_mul]
  simp only [norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_natCast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hpow

theorem norm_iteratedFDeriv_linear_positive_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (x : E) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ n L x‖ ≤ ‖L‖ := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+1 := ⟨n-1,by omega⟩
  rw [←norm_iteratedFDeriv_fderiv]
  have he : fderiv ℝ L = fun _ => L := by
    funext y
    exact L.fderiv
  rw [he]
  cases k with
  | zero => simp
  | succ k => simp [iteratedFDeriv_succ_const]

theorem originalToReciprocal_contDiffAt (N : ℕ) {z : ℝ×(ℝ×ℝ)} (hz : 0 < z.1) :
    ContDiffAt ℝ N originalToReciprocal z :=
  (contDiffAt_fst.inv hz.ne').prodMk contDiffAt_snd

/-- All positive-order jets of the original parameter change are bounded
uniformly on p≥1, without bounding either remaining parameter. -/
theorem originalToReciprocal_jet_le_factorial {z : ℝ×(ℝ×ℝ)} (hz : 1 ≤ z.1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ n originalToReciprocal z‖ ≤ n.factorial := by
  have hz0 : 0 < z.1 := zero_lt_one.trans_le hz
  let L : (ℝ×(ℝ×ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
  have hi : ContDiffAt ℝ n (fun t : ℝ => t⁻¹) (L z) := contDiffAt_id.inv hz0.ne'
  have hb : ‖iteratedFDeriv ℝ n (fun w : ℝ×(ℝ×ℝ) => w.1⁻¹) z‖ ≤ n.factorial := by
    have he := iteratedFDeriv_comp_linear_local n L hi
    change iteratedFDeriv ℝ n (fun w : ℝ×(ℝ×ℝ) => w.1⁻¹) z = _ at he
    rw [he]
    have hh := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ n (fun t : ℝ => t⁻¹) (L z)) (fun _ : Fin n => L)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
    have hLn : ‖L‖^n ≤ 1 := pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_fst_le ..)
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) hLn).trans
      (norm_iteratedFDeriv_inv_le_factorial n hz))
  have hlin := norm_iteratedFDeriv_linear_positive_le
    (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)) z hn
  have hsnd : ‖iteratedFDeriv ℝ n (fun w : ℝ×(ℝ×ℝ) => w.2) z‖ ≤ 1 :=
    hlin.trans (ContinuousLinearMap.norm_snd_le ..)
  change ‖iteratedFDeriv ℝ n (fun w : ℝ×(ℝ×ℝ) => (w.1⁻¹,w.2)) z‖ ≤ _
  rw [iteratedFDeriv_prodMk (f := fun w : ℝ×(ℝ×ℝ) => w.1⁻¹)
    (g := fun w : ℝ×(ℝ×ℝ) => w.2) (contDiffAt_fst.inv hz0.ne' :
    ContDiffAt ℝ n (fun w : ℝ×(ℝ×ℝ) => w.1⁻¹) z) contDiffAt_snd le_rfl,
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le hb (hsnd.trans (by exact_mod_cast Nat.factorial_pos n))

end RadialPower.TailOriginalCoordinates

#print axioms RadialPower.TailOriginalCoordinates.norm_iteratedFDeriv_inv_le_factorial
#print axioms RadialPower.TailOriginalCoordinates.norm_iteratedFDeriv_linear_positive_le
#print axioms RadialPower.TailOriginalCoordinates.originalToReciprocal_contDiffAt
#print axioms RadialPower.TailOriginalCoordinates.originalToReciprocal_jet_le_factorial
