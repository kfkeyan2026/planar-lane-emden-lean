import FiniteExpansionSquaredSource
import PowerNearProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem norm_iteratedFDeriv_linear_positive_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (x : E) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ n L x‖ ≤ ‖L‖ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rcases m with _ | m
  · change ‖iteratedFDeriv ℝ 1 L x‖ ≤ ‖L‖
    rw [norm_iteratedFDeriv_one,L.fderiv]
  · rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
      LinearIsometryEquiv.norm_map]
    rw [show fderiv ℝ (fun x => L x) = (fun _ => L) from funext (fun _ => L.fderiv)]
    rw [iteratedFDeriv_succ_const]
    change ‖(0 : E [×m + 1]→L[ℝ] (E →L[ℝ] F))‖ ≤ ‖L‖
    exact ContinuousMultilinearMap.opNorm_zero.le.trans (norm_nonneg _)

def squareParameterMap (p : ℝ×ℝ) : ℝ×ℝ := (p.1^2,p.2)

theorem squareParameterMap_contDiff (N : ℕ) : ContDiff ℝ N squareParameterMap :=
  (contDiff_fst.pow 2).prodMk contDiff_snd

theorem squareParameterMap_jet_bound {p : ℝ×ℝ} (hp : |p.1| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) : ‖iteratedFDeriv ℝ n squareParameterMap p‖ ≤ 2^n := by
  have hfst : ∀ i, ‖iteratedFDeriv ℝ i (fun q : ℝ×ℝ => q.1) p‖ ≤ 1 := by
    intro i
    exact norm_iteratedFDeriv_linear_le (ContinuousLinearMap.fst ℝ ℝ ℝ) p i zero_le_one hp
      (ContinuousLinearMap.norm_fst_le ..)
  have hsquare : ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => q.1^2) p‖ ≤ 2^n := by
    have hb := norm_iteratedFDeriv_mul_at_le (n := n) (x := p) contDiffAt_fst contDiffAt_fst
    simp only [←sq] at hb
    refine hb.trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*1*1 := by
        gcongr with i hi
        · exact hfst i
        · exact hfst (n-i)
      _ = 2^n := by
        simp only [mul_one]
        rw [←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  have hsnd : ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => q.2) p‖ ≤ 1 :=
    (norm_iteratedFDeriv_linear_positive_le (ContinuousLinearMap.snd ℝ ℝ ℝ) p hn).trans
      (ContinuousLinearMap.norm_snd_le ..)
  unfold squareParameterMap
  rw [iteratedFDeriv_prodMk (contDiffAt_fst.pow 2) contDiffAt_snd (le_refl (n:ℕ∞ω)),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le hsquare (hsnd.trans (one_le_pow₀ (by norm_num)))

/-- All derivatives here are genuine within-half-plane derivatives of F.
The square map's open preimage makes the composite jets ordinary two-sided jets. -/
theorem squaredParameterSource_composition_jet_bound {N n : ℕ} (hn : n ≤ N)
    {p : ℝ×ℝ} (hp : |p.1| ≤ 1) (hN : (N:ℝ)*p.1^2 < 1) {C : ℝ}
    (hC : ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i (fun q : ℝ×ℝ => parameterPower q.1 q.2)
        {q | 0 ≤ q.1} (squareParameterMap p)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n squaredParameterSource p‖ ≤ n.factorial*C*2^n := by
  let O : Set (ℝ×ℝ) := {q | (N:ℝ)*q.1 < 1}
  let T : Set (ℝ×ℝ) := {q | 0 ≤ q.1} ∩ O
  let S : Set (ℝ×ℝ) := {q | (N:ℝ)*q.1^2 < 1}
  have hO : IsOpen O := isOpen_lt (continuous_const.mul continuous_fst) continuous_const
  have hS : IsOpen S := isOpen_lt (continuous_const.mul (continuous_fst.pow 2)) continuous_const
  have hT : UniqueDiffOn ℝ T := parameter_halfplane_uniqueDiff.inter hO
  have hg : ContDiffOn ℝ N (fun q : ℝ×ℝ => parameterPower q.1 q.2) T := by
    intro q hq
    exact (parameterPower_contDiffWithinAt N hq.1 hq.2).mono inter_subset_left
  have hmaps : MapsTo squareParameterMap S T := by
    intro q hq
    change 0 ≤ q.1^2 ∧ (N:ℝ)*q.1^2 < 1
    exact ⟨sq_nonneg _,hq⟩
  have hb := norm_iteratedFDerivWithin_comp_le hg (squareParameterMap_contDiff N).contDiffOn
    (by exact_mod_cast hn : (n:ℕ∞ω) ≤ N) hT hS.uniqueDiffOn hmaps hN
    (fun i hi => by
      change ‖iteratedFDerivWithin ℝ i _ ({q | 0 ≤ q.1} ∩ O) _‖ ≤ C
      rw [iteratedFDerivWithin_inter_open hO hN]
      exact hC i hi)
    (fun i hi _ => by
      rw [iteratedFDerivWithin_of_isOpen i hS hN]
      exact squareParameterMap_jet_bound hp hi)
  rw [iteratedFDerivWithin_of_isOpen n hS hN] at hb
  exact hb

end RadialPower

#print axioms RadialPower.norm_iteratedFDeriv_linear_positive_le
#print axioms RadialPower.squareParameterMap_contDiff
#print axioms RadialPower.squareParameterMap_jet_bound
#print axioms RadialPower.squaredParameterSource_composition_jet_bound
