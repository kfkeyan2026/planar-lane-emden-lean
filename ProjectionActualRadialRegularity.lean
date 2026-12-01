import ProjectionActualRadialODE
import FiniteExpansionArgumentRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionTail

theorem regularEquation_profile_contDiffOn_succ {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (n : ℕ)
    (hdw : ContDiffOn ℝ n dw (Ioi 0)) :
    ContDiffOn ℝ (n+1 : ℕ) w (Ioi 0) := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr => (h.derivative r hr.le).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact hdw.congr fun r hr => (h.slope_eq_deriv hr.le).symm

theorem regularEquation_slope_contDiffOn_succ {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (n : ℕ)
    (hf : ContDiffOn ℝ n f (Ioi 0)) (hdw : ContDiffOn ℝ n dw (Ioi 0)) :
    ContDiffOn ℝ (n+1 : ℕ) dw (Ioi 0) := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr => (h.equation r hr).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hc : ContDiffOn ℝ n (fun r => f r-dw r/r) (Ioi 0) :=
    hf.sub (hdw.div contDiffOn_id fun r hr => ne_of_gt hr)
  exact hc.congr fun r hr => (h.equation r hr).deriv

/-- The actual radial profiles are genuinely C3 at every positive radius,
including source thresholds; only p,q>1 is needed. -/
theorem powerSolution_contDiffOn_three {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 1 < p) (hq : 1 < q) :
    ContDiffOn ℝ 3 a.u (Ioi 0) ∧ ContDiffOn ℝ 3 a.v (Ioi 0) := by
  have hdu0 : ContDiffOn ℝ 0 a.du (Ioi 0) :=
    contDiffOn_zero.mpr (a.equation_u.continuous_slope.mono Ioi_subset_Ici_self)
  have hdv0 : ContDiffOn ℝ 0 a.dv (Ioi 0) :=
    contDiffOn_zero.mpr (a.equation_v.continuous_slope.mono Ioi_subset_Ici_self)
  have hu1 : ContDiffOn ℝ 1 a.u (Ioi 0) :=
    regularEquation_profile_contDiffOn_succ a.equation_u 0 hdu0
  have hv1 : ContDiffOn ℝ 1 a.v (Ioi 0) :=
    regularEquation_profile_contDiffOn_succ a.equation_v 0 hdv0
  have hfu1 : ContDiffOn ℝ 1 (fun r => -powerSource p (a.v r)) (Ioi 0) :=
    ((powerSource_argument_contDiff 1 (zero_lt_one.trans hp) (by simpa using hp)).comp_contDiffOn hv1).neg
  have hfv1 : ContDiffOn ℝ 1 (fun r => -powerSource q (a.u r)) (Ioi 0) :=
    ((powerSource_argument_contDiff 1 (zero_lt_one.trans hq) (by simpa using hq)).comp_contDiffOn hu1).neg
  have hdu1 := regularEquation_slope_contDiffOn_succ a.equation_u 0
    (hfu1.of_le (by norm_num)) hdu0
  have hdv1 := regularEquation_slope_contDiffOn_succ a.equation_v 0
    (hfv1.of_le (by norm_num)) hdv0
  have hdu2 := regularEquation_slope_contDiffOn_succ a.equation_u 1 hfu1 hdu1
  have hdv2 := regularEquation_slope_contDiffOn_succ a.equation_v 1 hfv1 hdv1
  exact ⟨regularEquation_profile_contDiffOn_succ a.equation_u 2 hdu2,
    regularEquation_profile_contDiffOn_succ a.equation_v 2 hdv2⟩

theorem powerSolution_contDiffAt_three {p q s r : ℝ} (a : PowerSolution p q s)
    (hp : 1 < p) (hq : 1 < q) (hr : 0 < r) :
    ContDiffAt ℝ 3 a.u r ∧ ContDiffAt ℝ 3 a.v r := by
  obtain ⟨hu,hv⟩ := powerSolution_contDiffOn_three a hp hq
  exact ⟨hu.contDiffAt (Ioi_mem_nhds hr),hv.contDiffAt (Ioi_mem_nhds hr)⟩

end RadialPower.ProjectionTail

#print axioms RadialPower.ProjectionTail.regularEquation_profile_contDiffOn_succ
#print axioms RadialPower.ProjectionTail.regularEquation_slope_contDiffOn_succ
#print axioms RadialPower.ProjectionTail.powerSolution_contDiffOn_three
#print axioms RadialPower.ProjectionTail.powerSolution_contDiffAt_three
