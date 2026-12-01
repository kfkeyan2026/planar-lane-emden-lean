import PositivePowerLogDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace PowerParameter

theorem positivePowerLogDerivative_eq (b : ℕ) (x : ℝ × ℝ) :
    positivePowerLogDerivative b x=
      positivePowerLogDa b x • ContinuousLinearMap.fst ℝ ℝ ℝ+
      positivePowerLog (b+1) x • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro y
  change y.1*positivePowerLogDa b x+y.2*positivePowerLog (b+1) x=
    positivePowerLogDa b x*y.1+positivePowerLog (b+1) x*y.2
  ring

/-- For every prescribed finite order, the literal positive-part power-log
family is jointly smooth across the threshold whenever the exponent has
the required strict margin. The induction uses the proved actual Fréchet
derivative, rather than merely defining formal candidate jets. -/
theorem positivePowerLog_contDiffAt (n b : ℕ) {x : ℝ × ℝ} (hp : (n:ℝ)<x.2) :
    ContDiffAt ℝ n (positivePowerLog b) x := by
  induction n generalizing b x with
  | zero =>
    have hp0 : 0<x.2 := by simpa only [Nat.cast_zero] using hp
    apply contDiffAt_zero.mpr
    exact ⟨{y : ℝ × ℝ | 0<y.2},
      continuous_snd.continuousAt.eventually (Ioi_mem_nhds hp0),
      fun _ hy => (positivePowerLog_continuousAt b hy).continuousWithinAt⟩
  | succ n ih =>
    have hp1 : 1<x.2 := by have hn : (0:ℝ)≤n := Nat.cast_nonneg n; push_cast at hp; linarith
    have hpn : (n:ℝ)<x.2 := by push_cast at hp; linarith
    have hpq : (n:ℝ)<x.2-1 := by push_cast at hp; linarith
    rw [Nat.cast_succ]
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨positivePowerLogDerivative b,⟨{y : ℝ × ℝ | 1<y.2},?_,fun y hy =>
      positivePowerLog_hasFDerivAt b hy⟩,?_⟩
    · exact continuous_snd.continuousAt.eventually (Ioi_mem_nhds hp1)
    · have hc : ContDiffAt ℝ n (fun y : ℝ × ℝ => (y.1,y.2-1)) x :=
        contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
      have hDb : ContDiffAt ℝ n (fun y : ℝ × ℝ => positivePowerLog b (y.1,y.2-1)) x :=
        (ih b hpq).comp x hc
      have hDpred : ContDiffAt ℝ n (fun y : ℝ × ℝ => positivePowerLog (b-1) (y.1,y.2-1)) x :=
        (ih (b-1) hpq).comp x hc
      have hDa : ContDiffAt ℝ n (positivePowerLogDa b) x :=
        (contDiffAt_snd.mul hDb).add (contDiffAt_const.mul hDpred)
      have hDp := ih (b+1) hpn
      have he : positivePowerLogDerivative b=
          fun y => positivePowerLogDa b y • ContinuousLinearMap.fst ℝ ℝ ℝ+
            positivePowerLog (b+1) y • ContinuousLinearMap.snd ℝ ℝ ℝ :=
        funext (positivePowerLogDerivative_eq b)
      rw [he]
      exact (hDa.smul contDiffAt_const).add (hDp.smul contDiffAt_const)

theorem positivePowerLog_contDiffOn (n b : ℕ) :
    ContDiffOn ℝ n (positivePowerLog b) {x : ℝ × ℝ | (n:ℝ)<x.2} :=
  fun _ hx => (positivePowerLog_contDiffAt n b hx).contDiffWithinAt

end PowerParameter

#print axioms PowerParameter.positivePowerLog_contDiffAt
#print axioms PowerParameter.positivePowerLog_contDiffOn
