import PaperGroundStateL2Multiplier

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE

def rootPower (p x:ℝ):ℝ:=Real.sqrt p*x^((p-1)/2)
def statePower (p x:ℝ):ℝ:=x^((p+1)/2)

theorem rootPower_mul_statePower {p x:ℝ} (hx:0<x):
    rootPower p x*statePower p x=Real.sqrt p*x^p:=by
  unfold rootPower statePower
  rw[mul_assoc,←Real.rpow_add hx]
  congr 2
  ring

theorem statePower_sq {p x:ℝ} (hx:0<x):statePower p x^2=x^(p+1):=by
  unfold statePower
  rw[←Real.rpow_two,←Real.rpow_mul hx.le]
  congr 1
  ring

theorem rootPower_sq {p x:ℝ} (hp:0≤p) (hx:0<x):rootPower p x^2=p*x^(p-1):=by
  unfold rootPower
  rw[mul_pow,Real.sq_sqrt hp,←Real.rpow_two,←Real.rpow_mul hx.le]
  congr 2
  ring

theorem rootPower_mul_self {p x:ℝ} (hx:0<x):
    rootPower p x*x=Real.sqrt p*statePower p x:=by
  unfold rootPower statePower
  calc
    Real.sqrt p*x^((p-1)/2)*x=Real.sqrt p*(x^((p-1)/2)*x^(1:ℝ)):=by rw[Real.rpow_one];ring
    _=Real.sqrt p*x^(((p-1)/2)+1):=by rw[←Real.rpow_add hx]
    _=Real.sqrt p*x^((p+1)/2):=by congr 2;ring

theorem rootPower_memLp (D:Domain) {w:PlanarPDE.Plane→ℝ}
    (hw:ContinuousOn w (closure D.region)) {p:ℝ} (hp:1≤p) (a:ENNReal):
    MemLp (fun x=>rootPower p (w x)) a (volume.restrict D.region):=by
  apply ClassicalH01.continuous_closed_memLp D _ a
  unfold rootPower
  exact (hw.rpow_const fun _ _=>Or.inr (by linarith)).const_mul (Real.sqrt p)

theorem statePower_memLp (D:Domain) {w:PlanarPDE.Plane→ℝ}
    (hw:ContinuousOn w (closure D.region)) {p:ℝ} (hp:-1≤p) (a:ENNReal):
    MemLp (fun x=>statePower p (w x)) a (volume.restrict D.region):=by
  apply ClassicalH01.continuous_closed_memLp D _ a
  unfold statePower
  exact hw.rpow_const fun _ _=>Or.inr (by linarith)

end PlanarArxiv.GroundStateEnergy
