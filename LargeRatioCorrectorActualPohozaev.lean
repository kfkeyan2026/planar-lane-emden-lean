import LargeRatioCorrectorPohozaevCalculus
import LargeRatioCorrectorLogarithmic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

def correctorPohozaevPotential {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ r : ℝ) : ℝ :=
  let L := firstCorrector sol hs κ
  Real.exp (sol.v r)*(L.Y r-(sol.v r)^2/2+sol.v r-1)+
    Real.exp (sol.u r)*(L.X r-(sol.u r)^2/(2*κ)+(sol.u r-1)/κ)

def correctorPohozaevFlux {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ r : ℝ) : ℝ :=
  let L := firstCorrector sol hs κ
  r^2*(sol.du r*L.dY r+sol.dv r*L.dX r+correctorPohozaevPotential sol hs κ r)

/-- The linearized Pohozaev flux is differentiated using all eight actual
radial ODE jets, including the genuine inhomogeneous corrector sources. -/
theorem actual_corrector_pohozaev_log_derivative {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ t : ℝ) :
    HasDerivAt (fun z => correctorPohozaevFlux sol hs κ (Real.exp z))
      (2*Real.exp (2*t)*correctorPohozaevPotential sol hs κ (Real.exp t)) t := by
  let L := firstCorrector sol hs κ
  have hu := regular_equation_logarithmic_derivatives sol.equation_u t
  have hv := regular_equation_logarithmic_derivatives sol.equation_v t
  have hc := actual_first_corrector_logarithmic_equations sol hs κ t
  have hdu : HasDerivAt (fun z => Real.exp z*sol.du (Real.exp z))
      (-Real.exp (sol.v (Real.exp t)+2*t)) t := by
    convert hu.2 using 1
    rw [Real.exp_add]
    ring
  have hdv : HasDerivAt (fun z => Real.exp z*sol.dv (Real.exp z))
      (-Real.exp (sol.u (Real.exp t)+2*t)) t := by
    convert hv.2 using 1
    rw [Real.exp_add]
    ring
  have hdY : HasDerivAt (fun z => Real.exp z*L.dY (Real.exp z))
      (-Real.exp (sol.u (Real.exp t)+2*t)*
        (L.X (Real.exp t)-(1/κ)*(sol.u (Real.exp t))^2/2)) t := by
    convert hc.2.2.2 using 1
    ring
  have hh := logarithmic_corrector_pohozaev_derivative t (1/κ)
    (U:=fun z=>sol.u (Real.exp z)) (V:=fun z=>sol.v (Real.exp z))
    (X:=fun z=>L.X (Real.exp z)) (Y:=fun z=>L.Y (Real.exp z))
    (A:=fun z=>Real.exp z*sol.du (Real.exp z)) (B:=fun z=>Real.exp z*sol.dv (Real.exp z))
    (C:=fun z=>Real.exp z*L.dX (Real.exp z)) (D:=fun z=>Real.exp z*L.dY (Real.exp z))
    hu.1 hv.1 hc.1 hc.2.1 hdu hdv hc.2.2.1 hdY
  convert! hh using 1
  · ext z
    dsimp [correctorPohozaevFlux,correctorPohozaevPotential,L]
    rw [show 2*z=z+z by ring]
    simp only [Real.exp_add]
    ring
  · dsimp [correctorPohozaevPotential,L]
    rw [show 2*t=t+t by ring]
    simp only [Real.exp_add]
    ring

theorem actual_corrector_pohozaev_derivative {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (correctorPohozaevFlux sol hs κ)
      (2*r*correctorPohozaevPotential sol hs κ r) r := by
  have hh := (actual_corrector_pohozaev_log_derivative sol hs κ (Real.log r)).comp r
    (Real.hasDerivAt_log hr.ne')
  have heq : (fun x => correctorPohozaevFlux sol hs κ (Real.exp (Real.log x)))
      =ᶠ[𝓝 r] correctorPohozaevFlux sol hs κ := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [Real.exp_log hx]
  have h := hh.congr_of_eventuallyEq heq.symm
  convert! h using 1
  rw [show 2*Real.log r=Real.log r+Real.log r by ring,Real.exp_add,Real.exp_log hr]
  field_simp

/-- Exact finite-radius first-order Pohozaev identity. The center term is
zero by actual regularity; no endpoint mass relation is an assumption. -/
theorem actual_corrector_pohozaev_identity {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    correctorPohozaevFlux sol hs κ r =
      2*(∫t in 0..r,t*correctorPohozaevPotential sol hs κ t) := by
  let L := firstCorrector sol hs κ
  have hP : ContinuousOn (correctorPohozaevPotential sol hs κ) (Ici 0) := by
    exact ((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mul
      (((L.equation_Y.continuous.sub ((sol.equation_v.continuous.pow 2).div_const 2)).add
        sol.equation_v.continuous).sub continuousOn_const)).add
      ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mul
        ((L.equation_X.continuous.sub ((sol.equation_u.continuous.pow 2).div_const (2*κ))).add
          ((sol.equation_u.continuous.sub continuousOn_const).div_const κ)))
  have hF : ContinuousOn (correctorPohozaevFlux sol hs κ) (Ici 0) :=
    (continuousOn_id.pow 2).mul
      (((sol.equation_u.continuous_slope.mul L.equation_Y.continuous_slope).add
        (sol.equation_v.continuous_slope.mul L.equation_X.continuous_slope)).add hP)
  have hI : IntervalIntegrable (fun t => 2*t*correctorPohozaevPotential sol hs κ t) volume 0 r :=
    (((continuousOn_const.mul continuousOn_id).mul hP).mono
      (fun t (ht:t∈Icc 0 r) => ht.1)).intervalIntegrable_of_Icc hr
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
    (hF.mono (fun t (ht:t∈Icc 0 r) => ht.1))
    (fun t (ht:t∈Ioo 0 r) => actual_corrector_pohozaev_derivative sol hs κ ht.1) hI
  have hz : correctorPohozaevFlux sol hs κ 0=0 := by simp [correctorPohozaevFlux]
  rw [hz,sub_zero] at hh
  rw [←hh,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

end RadialShooting.LargeRatioCorrector
