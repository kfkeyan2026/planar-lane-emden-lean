import NonlinearPhysicalSecondDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.GroundStateIndex
open RadialPower.Residual

def absPowerFirst (r x:ℝ):ℝ:=r*((max x 0)^(r-1)-(max (-x) 0)^(r-1))
def absPowerSecond (r x:ℝ):ℝ:=r*(r-1)*((max x 0)^(r-2)+(max (-x) 0)^(r-2))

theorem abs_power_split {r:ℝ} (hr:0<r) (x:ℝ) :
    |x|^r=(max x 0)^r+(max (-x) 0)^r := by
  by_cases hx:0≤x
  · simp [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),abs_of_nonneg hx,
      Real.zero_rpow hr.ne']
  · have hx0:x≤0:=(lt_of_not_ge hx).le
    simp [max_eq_right hx0,max_eq_left (neg_nonneg.mpr hx0),abs_of_nonpos hx0,
      Real.zero_rpow hr.ne']

theorem hasDerivAt_absPower {r:ℝ} (hr:1<r) (x:ℝ) :
    HasDerivAt (fun y:ℝ=>|y|^r) (absPowerFirst r x) x := by
  have hd:HasDerivAt (fun y:ℝ=>(max y 0)^r+(max (-y) 0)^r)
      (absPowerFirst r x) x:=by
    convert! (positive_part_power_hasDerivAt hr x).add
      ((positive_part_power_hasDerivAt hr (-x)).comp x (hasDerivAt_id x).neg) using 1
    dsimp[absPowerFirst]
    ring
  simpa only [←abs_power_split (zero_lt_one.trans hr)] using hd

theorem hasDerivAt_absPowerFirst {r:ℝ} (hr:2<r) (x:ℝ) :
    HasDerivAt (absPowerFirst r) (absPowerSecond r x) x := by
  have h:1<r-1:=by linarith
  convert! ((positive_part_power_hasDerivAt h x).sub
    ((positive_part_power_hasDerivAt h (-x)).comp x (hasDerivAt_id x).neg)).const_mul r using 1
  simp only[absPowerSecond,show r-1-1=r-2 by ring]
  ring

theorem continuous_absPowerFirst {r:ℝ} (hr:1<r) :Continuous (absPowerFirst r) := by
  unfold absPowerFirst
  apply Continuous.const_mul
  exact ((continuous_id.max continuous_const).rpow_const (fun _=>Or.inr (by linarith))).sub
    ((continuous_id.neg.max continuous_const).rpow_const (fun _=>Or.inr (by linarith)))

theorem continuous_absPowerSecond {r:ℝ} (hr:2<r) :Continuous (absPowerSecond r) := by
  unfold absPowerSecond
  apply Continuous.const_mul
  exact ((continuous_id.max continuous_const).rpow_const (fun _=>Or.inr (by linarith))).add
    ((continuous_id.neg.max continuous_const).rpow_const (fun _=>Or.inr (by linarith)))

theorem absPowerFirst_nonnegative {r x:ℝ} (hr:1<r) (hx:0≤x) :
    absPowerFirst r x=r*x^(r-1) := by
  simp [absPowerFirst,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),
    Real.zero_rpow (by linarith :r-1≠0)]

theorem absPowerSecond_nonnegative {r x:ℝ} (hr:2<r) (hx:0≤x) :
    absPowerSecond r x=r*(r-1)*x^(r-2) := by
  simp [absPowerSecond,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),
    Real.zero_rpow (by linarith :r-2≠0)]

end PlanarArxiv.GroundStateIndex
