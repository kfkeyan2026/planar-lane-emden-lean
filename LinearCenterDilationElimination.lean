import LinearRescaledDiskCenter
import LinearPhysicalDilationLogMoments
import LinearLogMassCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Local Green representation closes the dilation argument once the
actual inner values, finite-p boundary weights, full-source moments and
weighted small mass have been established. No center identity is assumed. -/
theorem center_green_eliminates_dilation {Ω : Set E} (hΩ : IsOpen Ω)
    {u v F G : ℕ→E→ℝ} {ξ : ℕ→E} {p κ ell su sv b : ℕ→ℝ} {κ₀ γ H R : ℝ}
    (hR : 0<R) (hκ₀ : 0<κ₀) (hp : Tendsto p atTop atTop)
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hp0 : ∀n,0<p n) (hell : ∀n,|ell n|≤H)
    (hu : ∀ᶠn in atTop,ContDiffOn ℝ 2 (u n) Ω)
    (hv : ∀ᶠn in atTop,ContDiffOn ℝ 2 (v n) Ω)
    (hBall : ∀n,Metric.closedBall (ξ n) R⊆Ω)
    (hFu : ∀ᶠn in atTop,∀x,x∈Metric.closedBall (ξ n) R → -Laplacian.laplacian (u n) x=F n x)
    (hGv : ∀ᶠn in atTop,∀x,x∈Metric.closedBall (ξ n) R → -Laplacian.laplacian (v n) x=G n x)
    (hb : Tendsto b atTop (𝓝 0))
    (htrace : ∀n θ,|u n (physicalCircle (ξ n) R θ)|+|v n (physicalCircle (ξ n) R θ)|≤b n)
    (hsu : Tendsto su atTop (𝓝 (-translationCoefficientU κ₀*radialA κ₀)))
    (hsv : Tendsto sv atTop (𝓝 (-translationCoefficientV κ₀*radialB κ₀)))
    (hu0 : Tendsto (fun n=>u n (ξ n)) atTop (𝓝 (2*translationCoefficientU κ₀*γ)))
    (hv0 : Tendsto (fun n=>v n (ξ n)) atTop (𝓝 (2*translationCoefficientV κ₀*γ)))
    (hmass : Tendsto (fun n=>p n*(sv n*(∫x in Metric.ball (ξ n) R,F n x)+
      su n*(∫x in Metric.ball (ξ n) R,G n x))) atTop (𝓝 0))
    (hlogF : Tendsto (fun n=>∫x in Metric.ball (ξ n) R,
      Real.log (‖x-ξ n‖/Real.exp (-(p n*concentrationRate (κ n)+ell n)))*F n x)
      atTop (𝓝 (-(2*Real.pi)*translationCoefficientU κ₀*γ*radialA κ₀)))
    (hlogG : Tendsto (fun n=>∫x in Metric.ball (ξ n) R,
      Real.log (‖x-ξ n‖/Real.exp (-(p n*concentrationRate (κ n)+ell n)))*G n x)
      atTop (𝓝 (-(2*Real.pi)*translationCoefficientV κ₀*γ*radialB κ₀))) : γ=0 := by
  let L := fun n=>p n*concentrationRate (κ n)+ell n
  let W := fun n=>sv n*(∫x in Metric.ball (ξ n) R,F n x)+su n*(∫x in Metric.ball (ξ n) R,G n x)
  let IU := fun n=>∫θ in -Real.pi..Real.pi,u n (physicalCircle (ξ n) R θ)
  let IV := fun n=>∫θ in -Real.pi..Real.pi,v n (physicalCircle (ξ n) R θ)
  let JF := fun n=>∫x in Metric.ball (ξ n) R,Real.log (‖x-ξ n‖/Real.exp (-L n))*F n x
  let JG := fun n=>∫x in Metric.ball (ξ n) R,Real.log (‖x-ξ n‖/Real.exp (-L n))*G n x
  have hIU : Tendsto IU atTop (𝓝 0) := physical_circle_trace_tendsto_zero hb
    (fun n θ=>(le_add_of_nonneg_right (abs_nonneg _)).trans (htrace n θ))
  have hIV : Tendsto IV atTop (𝓝 0) := physical_circle_trace_tendsto_zero hb
    (fun n θ=>(le_add_of_nonneg_left (abs_nonneg _)).trans (htrace n θ))
  have hW : Tendsto (fun n=>(Real.log R+L n)*W n) atTop (𝓝 0) := by
    simpa only [L,W,add_assoc] using matching_log_times_small_mass hp hκ hκ₀ hp0 hell hmass (R:=R)
  have hid : ∀ᶠn in atTop,(2*Real.pi)*(sv n*u n (ξ n)+su n*v n (ξ n))=
      sv n*IU n+su n*IV n+(Real.log R+L n)*W n-(sv n*JF n+su n*JG n) := by
    filter_upwards [hu,hv,hFu,hGv] with n hun hvn hfun hgvn
    have hU := (physical_disk_center_rescaled_formula hΩ hun hR (hBall n) hfun (L n)).2.2
    have hV := (physical_disk_center_rescaled_formula hΩ hvn hR (hBall n) hgvn (L n)).2.2
    have hu' := congrArg (fun a=>sv n*a) hU
    have hv' := congrArg (fun a=>su n*a) hV
    dsimp [W,IU,IV,JF,JG]
    nlinarith only [hu',hv']
  have hLeft := ((hsv.mul hu0).add (hsu.mul hv0)).const_mul (2*Real.pi)
  have hRight := (((hsv.mul hIU).add (hsu.mul hIV)).add hW).sub
    ((hsv.mul hlogF).add (hsu.mul hlogG))
  have he := tendsto_nhds_unique hLeft (hRight.congr' (hid.mono (fun _ hn=>hn.symm)))
  simp only [mul_zero,add_zero,zero_sub] at he
  have hcu : 0<translationCoefficientU κ₀ := div_pos (Real.exp_pos _) hκ₀
  have hcv : 0<translationCoefficientV κ₀ := Real.exp_pos _
  have hfactor : (4*Real.pi*translationCoefficientU κ₀*translationCoefficientV κ₀)*
      (γ*(radialA κ₀*radialB κ₀-radialA κ₀-radialB κ₀))=0 := by
    nlinarith only [he]
  have hpos : 0<4*Real.pi*translationCoefficientU κ₀*translationCoefficientV κ₀ := by positivity
  exact canonical_dilation_coefficient_zero hκ₀ ((mul_eq_zero.mp hfactor).resolve_left hpos.ne')

end RadialPower.LinearInverse
