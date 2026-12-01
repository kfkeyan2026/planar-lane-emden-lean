import DiskPrescribedHeightRatio
import DiskEndpointInnerHeightRemainder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter DiskRadialFamily DiskEndpointInner
open scoped Topology
namespace PlanarPDE.DiskPrescribedHeight

/-- The exact physical height identity converts the actual source mass
limit and a vanishing actual logarithmic-moment remainder into the rate.
This intermediate lemma leaves only the remainder convergence explicit. -/
theorem exact_height_log_rate_of_error (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {H : ℝ} (hheight : ∀ᶠn in atTop,centerN (z n)=H)
    (herror : Tendsto (fun n => heightError (z n)) atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (exponentQ (z n))/exponentP (z n))
      atTop (𝓝 (H/Real.exp 1-Real.log H)) := by
  have hN : Tendsto (fun n => centerN (z n)) atTop (𝓝 H) := by
    apply tendsto_const_nhds.congr'
    exact hheight.mono fun _ hn => hn.symm
  have hlog : Tendsto (fun n => Real.log (centerN (z n))) atTop (𝓝 (Real.log H)) := by
    apply tendsto_const_nhds.congr'
    exact hheight.mono fun _ hn => congrArg Real.log hn.symm
  have hmass := (actual_central_endpoint_inputs z hp hq hr).2.2.1
  have hlimit := (((hN.const_mul 2).div hmass (by positivity : 2*Real.exp 1 ≠ 0)).sub hlog).sub herror
  have he : 2*H/(2*Real.exp 1)-Real.log H-0 = H/Real.exp 1-Real.log H := by ring
  rw [he] at hlimit
  apply hlimit.congr
  intro n
  change 2*centerN (z n)/(exponentP (z n)*physicalMassB (z n))-
    Real.log (centerN (z n))-heightError (z n) =
    Real.log (exponentQ (z n))/exponentP (z n)
  dsimp only [heightError]
  ring

end PlanarPDE.DiskPrescribedHeight
