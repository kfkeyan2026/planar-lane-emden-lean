import TransportActualCutoffTailTaylor
import ProjectionFourthRemainderLifting

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionSpatial ProjectionTail

theorem original_value_tail_contDiff_four {p κ:ℝ} (hp:2 < p) (hq:2 < κ*p) (s:ℝ) :
    ContDiffOn ℝ 4 (originalValueTailU (p,(κ,s))) (Ioi 0) ∧
    ContDiffOn ℝ 4 (originalValueTailV (p,(κ,s))) (Ioi 0) := by
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < κ*p := by linarith
  let a:=globalPowerSolution p (κ*p) s hp1 hq1
  have heU : originalValueTailU (p,(κ,s))=(fun r=>a.u r+massA a*Real.log r-tailC a) := by
    funext r
    exact (original_tail_maps_eq_actual p κ s hp1 hq1 r).1
  have heV : originalValueTailV (p,(κ,s))=(fun r=>a.v r+massB a*Real.log r-tailD a) := by
    funext r
    exact (original_tail_maps_eq_actual p κ s hp1 hq1 r).2.1
  rw [heU,heV]
  have hlog (r:ℝ) (hr:0 < r) : ContDiffAt ℝ 4 Real.log r := Real.contDiffAt_log.mpr hr.ne'
  constructor
  · intro r hr
    exact (((powerSolution_contDiffAt_four a hp hq hr).1.add
      (contDiffAt_const.mul (hlog r hr))).sub contDiffAt_const).contDiffWithinAt
  · intro r hr
    exact (((powerSolution_contDiffAt_four a hp hq hr).2.add
      (contDiffAt_const.mul (hlog r hr))).sub contDiffAt_const).contDiffWithinAt

theorem cutoff_original_tail_contDiff_four {p κ:ℝ} (hp:2 < p) (hq:2 < κ*p)
    (s A:ℝ) (ξ:Plane) (d δ η:ℝ) (hd:0 < d) (hδ:0 < δ) :
    ∀h:ℝ,
      ContDiff ℝ 4 (cutoffInitialFamily
        (fun h x=>A*originalValueTailU (p,(κ,s+h)) (‖x-ξ‖/δ)) ξ d hd η h) ∧
      ContDiff ℝ 4 (cutoffInitialFamily
        (fun h x=>A*originalValueTailV (p,(κ,s+h)) (‖x-ξ‖/δ)) ξ d hd η h) := by
  have one (f:ℝ→ℝ) (hf:ContDiffOn ℝ 4 f (Ioi 0)) :
      ContDiff ℝ 4 (fun x:Plane=>exteriorCutoff ξ d hd x*(A*f (‖x-ξ‖/δ))) := by
    apply exterior_product_annular_contDiff hd
    intro x hx
    have hn : ContDiffAt ℝ 4 (fun y:Plane=>‖y-ξ‖/δ) x :=
      ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith : 0 < ‖x-ξ‖))).comp x
        (contDiffAt_id.sub contDiffAt_const)).div_const δ
    have hr : 0 < ‖x-ξ‖/δ := div_pos (by linarith) hδ
    exact contDiffAt_const.mul (((hf _ hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).comp x hn)
  intro h
  unfold cutoffInitialFamily
  by_cases hh:|h|≤η
  · simpa only [if_pos hh] using
      And.intro (one _ (original_value_tail_contDiff_four hp hq (s+h)).1)
        (one _ (original_value_tail_contDiff_four hp hq (s+h)).2)
  · simpa only [if_neg hh,add_zero] using
      And.intro (one _ (original_value_tail_contDiff_four hp hq s).1)
        (one _ (original_value_tail_contDiff_four hp hq s).2)

end RadialPower.Transport
