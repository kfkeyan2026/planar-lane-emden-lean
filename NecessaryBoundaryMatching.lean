import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Filter
open scoped Topology
namespace RadialPower.LocalDefects

/-- Keep the relative boundary average on the left of the exact Green
identity. No prior bound on q/L is required for the limit. -/
theorem exponent_scale_limit_of_boundary_green
    {q U h a L J : ℕ → ℝ} {a₀ U₀ c : ℝ}
    (he : ∀ n,q n+U n=q n*h n+a n*(L n+c)-J n/(2*Real.pi))
    (hL : Tendsto L atTop atTop) (ha : Tendsto a atTop (𝓝 a₀))
    (hU : Tendsto U atTop (𝓝 U₀)) (hh : Tendsto h atTop (𝓝 0))
    (hJ : Tendsto (fun n => J n/L n) atTop (𝓝 0)) :
    Tendsto (fun n => q n/L n) atTop (𝓝 a₀) := by
  let F := fun n => a n+(a n*c)/L n-U n/L n-(J n/L n)/(2*Real.pi)
  have hF : Tendsto F atTop (𝓝 a₀) := by
    have ht := ((ha.add ((ha.mul_const c).div_atTop hL)).sub
      (hU.div_atTop hL)).sub (hJ.div_const (2*Real.pi))
    simpa only [add_zero,sub_zero,zero_div] using ht
  have hd : Tendsto (fun n => 1-h n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hh :
      Tendsto (fun n => 1-h n) atTop (𝓝 (1-0)))
  have hn : ∀ᶠ n in atTop,L n ≠ 0 :=
    (hL.eventually (eventually_gt_atTop 0)).mono (fun _ hn => ne_of_gt hn)
  have hdn : ∀ᶠ n in atTop,1-h n ≠ 0 :=
    hd.eventually (eventually_ne_nhds (by norm_num : (1 : ℝ) ≠ 0))
  have ht := hF.div hd (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [hn,hdn] with n hn hdn
  symm
  apply (eq_div_iff hdn).mpr
  have hid : q n*(1-h n)=a n*L n+a n*c-U n-J n/(2*Real.pi) := by
    nlinarith only [he n]
  calc
    q n/L n*(1-h n) = (q n*(1-h n))/L n := by ring
    _ = (a n*L n+a n*c-U n-J n/(2*Real.pi))/L n := by rw [hid]
    _ = F n := by dsimp [F]; field_simp

end RadialPower.LocalDefects
