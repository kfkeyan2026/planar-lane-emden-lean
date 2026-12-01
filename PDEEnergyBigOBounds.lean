import PDEEnergySequenceCalculus
import Mathlib.Analysis.Asymptotics.Defs

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.EnergyGrowth

/-- An eventual logarithmic big-O budget bounds the entire two-peak
sequence: the finite initial segment is included in the resulting constant. -/
theorem peaks_bounded_of_bigO_budget {M N p l : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hp : ∀ᶠ n in atTop, 0 < p n)
    (hM : ∀ᶠ n in atTop, M n ≤ C)
    (hN : ∀ᶠ n in atTop, N n ≤ C*(1+l n/p n))
    (hO : Asymptotics.IsBigO atTop l p) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, M n ≤ B ∧ N n ≤ B := by
  obtain ⟨A,_hA,hA⟩ := hO.exists_pos
  have he : ∀ᶠ n in atTop, max (M n) (N n) ≤ max C (C*(1+A)) := by
    filter_upwards [hp,hM,hN,hA.bound] with n hpn hmn hnn han
    have hl : l n ≤ A*p n := by
      have hh := (le_abs_self (l n)).trans han
      simpa only [Real.norm_eq_abs,abs_of_pos hpn] using hh
    have hdiv : l n/p n ≤ A := (div_le_iff₀ hpn).mpr hl
    have hn : N n ≤ C*(1+A) := hnn.trans
      (mul_le_mul_of_nonneg_left (by linarith : 1+l n/p n ≤ 1+A) hC)
    exact max_le (hmn.trans (le_max_left _ _)) (hn.trans (le_max_right _ _))
  have hb : atTop.IsBoundedUnder (· ≤ ·) (fun n => max (M n) (N n)) :=
    ⟨max C (C*(1+A)),he⟩
  obtain ⟨B,hB⟩ := hb.bddAbove_range
  refine ⟨max B 0+1,by positivity,?_⟩
  intro n
  have hh : max (M n) (N n) ≤ B := hB (mem_range_self n)
  have hBB : B ≤ max B 0+1 := (le_max_left B 0).trans (by linarith)
  exact ⟨(le_max_left _ _).trans (hh.trans hBB),
    (le_max_right _ _).trans (hh.trans hBB)⟩

end PlanarPDE.EnergyGrowth
