import ReducedMatchedTailMovingJet
import ReducedMatchedHarmonicMovingJet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open Transport ProjectionSpatial ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem selected_physical_tail_contDiffAt {p κ:ℝ} (hp:2 < p) (hq:2 < κ*p)
    (b:Bool) (s L:ℝ) (ξ x:Plane) (hx:x≠ξ) :
    ContDiffAt ℝ 4 (fun y=>selectedTailAmplitude b p κ L*
      selectedOriginalTail b (p,(κ,s)) (Real.exp L*‖y-ξ‖)) x := by
  have hn:ContDiffAt ℝ 4 (fun y:Plane=>Real.exp L*‖y-ξ‖) x:=
    contDiffAt_const.mul ((contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x
      (contDiffAt_id.sub contDiffAt_const))
  have hr:Real.exp L*‖x-ξ‖∈Ioi (0:ℝ):=mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hf:ContDiffOn ℝ 4 (selectedOriginalTail b (p,(κ,s))) (Ioi 0):=by
    cases b
    · exact (original_value_tail_contDiff_four hp hq s).2
    · exact (original_value_tail_contDiff_four hp hq s).1
  have hfAt:ContDiffAt ℝ 4 (selectedOriginalTail b (p,(κ,s))) (Real.exp L*‖x-ξ‖):=
    hf.contDiffAt (isOpen_Ioi.mem_nhds hr)
  exact contDiffAt_const.mul (ContDiffAt.comp
    (g:=selectedOriginalTail b (p,(κ,s))) (f:=fun y:Plane=>Real.exp L*‖y-ξ‖) x hfAt hn)

/-- Subtraction preserves actual moving first jets and their four-term bound. -/
theorem moving_first_jet_sub
    (F H:ℝ→Plane→ℝ) (X:ℝ→Plane)
    (hF:HasDerivAt (fun t=>F t (X t)) (deriv (fun t=>F t (X t)) 0) 0)
    (hH:HasDerivAt (fun t=>H t (X t)) (deriv (fun t=>H t (X t)) 0) 0)
    (hDF:HasDerivAt (fun t=>fderiv ℝ (F t) (X t)) (deriv (fun t=>fderiv ℝ (F t) (X t)) 0) 0)
    (hDH:HasDerivAt (fun t=>fderiv ℝ (H t) (X t)) (deriv (fun t=>fderiv ℝ (H t) (X t)) 0) 0)
    (hd:∀ᶠt in 𝓝 (0:ℝ),DifferentiableAt ℝ (F t) (X t) ∧ DifferentiableAt ℝ (H t) (X t)) :
    let E:=fun t y=>F t y-H t y
    HasDerivAt (fun t=>E t (X t)) (deriv (fun t=>E t (X t)) 0) 0 ∧
    HasDerivAt (fun t=>fderiv ℝ (E t) (X t)) (deriv (fun t=>fderiv ℝ (E t) (X t)) 0) 0 ∧
    |E 0 (X 0)|+‖fderiv ℝ (E 0) (X 0)‖+
      |deriv (fun t=>E t (X t)) 0|+‖deriv (fun t=>fderiv ℝ (E t) (X t)) 0‖≤
      (|F 0 (X 0)|+‖fderiv ℝ (F 0) (X 0)‖+|deriv (fun t=>F t (X t)) 0|+
        ‖deriv (fun t=>fderiv ℝ (F t) (X t)) 0‖)+
      (|H 0 (X 0)|+‖fderiv ℝ (H 0) (X 0)‖+|deriv (fun t=>H t (X t)) 0|+
        ‖deriv (fun t=>fderiv ℝ (H t) (X t)) 0‖) := by
  intro E
  have he: (fun t=>fderiv ℝ (E t) (X t))=ᶠ[𝓝 (0:ℝ)]
      (fun t=>fderiv ℝ (F t) (X t)-fderiv ℝ (H t) (X t)):=by
    filter_upwards [hd] with t ht
    exact fderiv_sub ht.1 ht.2
  have hv:=hF.sub hH
  change HasDerivAt (fun t=>E t (X t))
    (deriv (fun t=>F t (X t)) 0-deriv (fun t=>H t (X t)) 0) 0 at hv
  have hg:=(hDF.sub hDH).congr_of_eventuallyEq he
  refine ⟨hv.differentiableAt.hasDerivAt,hg.differentiableAt.hasDerivAt,?_⟩
  have he0:fderiv ℝ (E 0) (X 0)=fderiv ℝ (F 0) (X 0)-fderiv ℝ (H 0) (X 0):=he.self_of_nhds
  rw [hv.deriv,hg.deriv,he0]
  exact add_le_add (add_le_add (add_le_add
    (abs_sub _ _) (norm_sub_le _ _)) (abs_sub _ _)) (norm_sub_le _ _) |>.trans_eq (by ring)

end RadialPower.ReducedEquations
