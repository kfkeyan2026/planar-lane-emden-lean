import LinearMatchingParameterLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.ProjectedLinear
open ProjectionCell LinearInverse

/-- The actual matching logarithm times an o(1/p) weighted mass tends to
zero. The O(p) logarithm is proved from the actual rate and bounded shift. -/
theorem matching_log_times_small_mass {p κ ell W : ℕ→ℝ} {κ₀ H R : ℝ}
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop (𝓝 κ₀)) (hκ₀ : 0<κ₀)
    (hp0 : ∀n,0<p n) (hell : ∀n,|ell n|≤H)
    (hW : Tendsto (fun n=>p n*W n) atTop (𝓝 0)) :
    Tendsto (fun n=>(Real.log R+p n*concentrationRate (κ n)+ell n)*W n) atTop (𝓝 0) := by
  have hd : 2*(1+κ₀)≠0 := by positivity
  have hrate : Tendsto (fun n=>concentrationRate (κ n)) atTop (𝓝 (concentrationRate κ₀)) :=
    hκ.div (tendsto_const_nhds.mul (tendsto_const_nhds.add hκ)) hd
  have hshift : ∀n,|Real.log R+ell n|≤|Real.log R|+H := fun n=>
    (abs_add_le _ _).trans (add_le_add le_rfl (hell n))
  have hs := bounded_shift_div_large_tendsto hp hshift
  have hlim := (hrate.add hs).mul hW
  simp only [add_zero,mul_zero] at hlim
  apply hlim.congr
  intro n
  field_simp [(hp0 n).ne']
  ring

end RadialPower.ProjectedLinear
