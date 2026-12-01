import DiskEndpointInnerActualTail
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

theorem gaussian_radial_mass : (∫r : ℝ in Ioi 0,r*Real.exp (-r^2/4))=2 := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => -2*Real.exp (-(1/4:ℝ)*x^2))
      (r*Real.exp (-(1/4:ℝ)*r^2)) r := by
    convert! (((hasDerivAt_pow 2 r).const_mul (-(1/4:ℝ))).exp).const_mul (-2) using 1
    ring
  have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).integrableOn (s:=Ioi 0)
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : -(1/4:ℝ)<0))
  have ht : Tendsto (fun r : ℝ => -2*Real.exp (-(1/4:ℝ)*r^2)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,mul_zero] using he.const_mul (-2)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hd r) hi ht
  have heq : (fun r : ℝ => r*Real.exp (-r^2/4)) =
      (fun r : ℝ => r*Real.exp (-(1/4:ℝ)*r^2)) := by
    funext r
    congr 2
    ring
  rw [heq]
  simpa using hh

theorem actual_tau_tendsto_zero_of_height_infinite (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    (hN : Tendsto (fun n => centerN (z n)) atTop atTop) :
    Tendsto (fun n => centralTau (z n)) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp hN
  have hb := (actual_central_endpoint_inputs z hp hq hr).2.2.1
  have hmass : Tendsto (fun n => centralTau (z n)*centralJ (z n)) atTop (𝓝 (0:ℝ)) := by
    have hh := hb.mul hi
    simp only [mul_zero] at hh
    apply hh.congr
    intro n
    rw [(actual_central_fluxes (z n)).2,div_eq_mul_inv]
    rfl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hmass.const_mul (8/3:ℝ))
    (fun n => (centralTau_pos (z n)).le)
    (fun n => actual_central_tau_mass_bound (z n))

theorem actual_gaussian_mass_limit (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    (hN : Tendsto (fun n => centerN (z n)) atTop atTop) :
    Tendsto (fun n => centralJ (z n)) atTop (𝓝 2) ∧
    Tendsto (fun n => centerN (z n)*centralTau (z n)) atTop (𝓝 (Real.exp 1)) := by
  have ht := actual_tau_tendsto_zero_of_height_infinite z hp hq hr hN
  have hJ := (actual_central_moments_tendsto z hp hq hr (by norm_num) ht EndpointRadial.gaussianSolution).1
  have hmass : (∫r in Ioi 0,r*Real.exp (EndpointRadial.gaussianSolution.z r))=2 := by
    simpa only [EndpointRadial.gaussianSolution,one_mul,neg_div] using gaussian_radial_mass
  rw [hmass] at hJ
  refine ⟨hJ,?_⟩
  have hb := (actual_central_endpoint_inputs z hp hq hr).2.2.1
  have hh := hb.div hJ (by norm_num : (2:ℝ)≠0)
  have hquot : (2*Real.exp 1)/2=Real.exp 1 := by ring
  rw [hquot] at hh
  apply hh.congr
  intro n
  have hf := (actual_central_fluxes (z n)).2
  have hN0 := (centers_pos (z n)).2.ne'
  have hJ0 : centralJ (z n)≠0 := (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8)
    (actual_centralJ_lower (z n))).ne'
  apply (div_eq_iff hJ0).2
  have he := (eq_div_iff hN0).1 hf
  nlinarith only [he]

end DiskEndpointInner
