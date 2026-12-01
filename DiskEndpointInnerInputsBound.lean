import DiskEndpointInnerInputsMass
import DiskEndpointInnerMassLower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

/-- Every real threshold strictly below e is eventually below the actual
second central height. This is extracted from the genuine EReal liminf. -/
theorem actual_centerN_eventually_lower (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {c : ℝ} (hc : c < Real.exp 1) :
    ∀ᶠn in atTop,c < centerN (z n) := by
  have hlim := (actual_central_endpoint_inputs z hp hq hr).2.2.2
  have he : (c:EReal) < liminf (fun n => (centerN (z n):EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr hc).trans_le hlim
  simpa only [EReal.coe_lt_coe_iff] using eventually_lt_of_lt_liminf he

/-- The actual second central source mass has upper limit at most two.
The numerator is the original radial source mass and the denominator is
the same actual peak; no limiting central-profile mass is assumed. -/
theorem actual_central_second_mass_eventually_lt (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {b : ℝ} (hb : 2 < b) :
    ∀ᶠn in atTop,centralTau (z n)*centralJ (z n) < b := by
  let c := Real.exp 1*(2+b)/(2*b)
  have hb0 : 0 < b := by linarith
  have hce : c < Real.exp 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*b)).mpr
    nlinarith [Real.exp_pos 1]
  have hbc : 2*Real.exp 1 < b*c := by
    have heq : b*c = Real.exp 1*(2+b)/2 := by dsimp only [c]; field_simp
    rw [heq]
    nlinarith [Real.exp_pos 1]
  have hmass := (actual_central_endpoint_inputs z hp hq hr).2.2.1
  filter_upwards [actual_centerN_eventually_lower z hp hq hr hce,
    hmass.eventually (eventually_lt_nhds hbc)] with n hN hA
  rw [(actual_central_fluxes (z n)).2]
  apply (div_lt_iff₀ (centers_pos (z n)).2).mpr
  exact hA.trans (mul_lt_mul_of_pos_left hN hb0)

/-- A fixed compact parameter interval for the same actual central
equations follows from the true J lower bound and the endpoint masses. -/
theorem actual_central_tau_eventually_bounded (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    ∀ᶠn in atTop,0 < centralTau (z n) ∧ centralTau (z n) < 8 := by
  filter_upwards [actual_central_second_mass_eventually_lt z hp hq hr
    (by norm_num : (2:ℝ)<3)] with n hn
  refine ⟨centralTau_pos (z n),?_⟩
  have ht := actual_central_tau_mass_bound (z n)
  nlinarith

end DiskEndpointInner
