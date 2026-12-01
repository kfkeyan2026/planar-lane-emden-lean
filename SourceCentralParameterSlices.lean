import SourceCentralLocalCore

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def middleParameterSlice (F : (ℝ×P)×ℝ → H) (p : P) (z : ℝ×ℝ) : H := F ((z.1,p),z.2)

theorem middleParameterSlice_contDiffAt {F : (ℝ×P)×ℝ → H} {p : P} {z : ℝ×ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n F ((z.1,p),z.2)) :
    ContDiffAt ℝ n (middleParameterSlice F p) z :=
  hf.comp z ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)

theorem norm_iteratedFDeriv_middleParameterSlice_le (n : ℕ) {F : (ℝ×P)×ℝ → H}
    (p : P) (z : ℝ×ℝ) (hf : ContDiffAt ℝ n F ((z.1,p),z.2)) :
    ‖iteratedFDeriv ℝ n (middleParameterSlice F p) z‖ ≤
      ‖iteratedFDeriv ℝ n F ((z.1,p),z.2)‖ := by
  let L : ℝ×ℝ →L[ℝ] (ℝ×P)×ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ×ℝ →L[ℝ] P)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((x.1,(0:P)),x.2)‖ ≤ 1*‖x‖
    simp [Prod.norm_def]
  let g : (ℝ×P)×ℝ → H := fun x => F (x+((0,p),0))
  have hpoint : L z+((0,p),0)=((z.1,p),z.2) := by
    ext <;> simp [L]
  have hg : ContDiffAt ℝ n g (L z) := by
    have hh : ContDiffAt ℝ n F (L z+((0,p),0)) := hpoint.symm ▸ hf
    exact hh.comp (L z) (contDiffAt_id.add contDiffAt_const)
  have heq : middleParameterSlice F p = g ∘ L := by
    funext x
    simp [middleParameterSlice,g,L]
  rw [heq,iteratedFDeriv_comp_linear_local n L hg]
  have hh := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n g (L z)) (fun _ : Fin n => L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  have hp : ‖L‖^n ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
  have hb := hh.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hp (norm_nonneg (iteratedFDeriv ℝ n g (L z))))
  simpa only [g,iteratedFDeriv_comp_add_right,hpoint] using hb

end RadialPower

#print axioms RadialPower.middleParameterSlice
#print axioms RadialPower.middleParameterSlice_contDiffAt
#print axioms RadialPower.norm_iteratedFDeriv_middleParameterSlice_le
