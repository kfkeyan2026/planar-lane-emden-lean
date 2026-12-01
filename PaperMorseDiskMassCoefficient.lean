import LinearRescaledDiskCenter
import LinearMatchingParameterLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.ProjectedLinear RadialPower.ProjectionCell RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The next signed source mass follows from the actual disk identity.
It is not required as an asymptotic hypothesis. -/
theorem disk_center_source_mass_limit {Ω : Set E} (hΩ : IsOpen Ω)
    {u f : ℕ→E→ℝ} {ξ : ℕ→E} {p L b : ℕ→ℝ} {R a c rate : ℝ}
    (hR : 0<R) (hrate : rate≠0) (hp0 : ∀n,p n≠0)
    (hu : ∀ᶠn in atTop,ContDiffOn ℝ 2 (u n) Ω)
    (hball : ∀n,Metric.closedBall (ξ n) R⊆Ω)
    (hPDE : ∀ᶠn in atTop,∀x∈Metric.closedBall (ξ n) R,
      -Laplacian.laplacian (u n) x=f n x)
    (hscale : Tendsto (fun n=>(Real.log R+L n)/p n) atTop (𝓝 rate))
    (hcenter : Tendsto (fun n=>u n (ξ n)) atTop (𝓝 a))
    (hb : Tendsto b atTop (𝓝 0))
    (htrace : ∀n θ,|u n (physicalCircle (ξ n) R θ)|≤b n)
    (hlog : Tendsto (fun n=>∫x in Metric.ball (ξ n) R,
      Real.log (‖x-ξ n‖/Real.exp (-L n))*f n x) atTop (𝓝 c)) :
    Tendsto (fun n=>p n*(∫x in Metric.ball (ξ n) R,f n x)) atTop
      (𝓝 ((2*Real.pi*a+c)/rate)) := by
  have ht:=physical_circle_trace_tendsto_zero hb htrace
  have hnum:=((hcenter.const_mul (2*Real.pi)).sub ht).add hlog
  simp only [sub_zero] at hnum
  have hh:=hnum.div hscale hrate
  apply hh.congr'
  filter_upwards [hu,hPDE,hscale.eventually (eventually_ne_nhds hrate)] with n hun hpn hn
  have hid:=(physical_disk_center_rescaled_formula hΩ hun hR (hball n) hpn (L n)).2.2
  have he : (2*Real.pi)*u n (ξ n)-
      (∫θ in -Real.pi..Real.pi,u n (physicalCircle (ξ n) R θ))+
      (∫x in Metric.ball (ξ n) R,Real.log (‖x-ξ n‖/Real.exp (-L n))*f n x)=
        (Real.log R+L n)*(∫x in Metric.ball (ξ n) R,f n x) := by linarith only [hid]
  simp only [Pi.div_apply]
  rw [he]
  have hden : Real.log R+L n≠0 := fun h=>hn (by rw [h,zero_div])
  field_simp [hp0 n]

/-- The original scalar matching exponent is one quarter, with no rate
assumption on its bounded matching shift. -/
theorem scalar_matching_log_rate {p ell : ℕ→ℝ} {H R : ℝ}
    (hp : Tendsto p atTop atTop) (hp0 : ∀n,p n≠0) (hell : ∀n,|ell n|≤H) :
    Tendsto (fun n=>(Real.log R+p n*concentrationRate 1+ell n)/p n)
      atTop (𝓝 (1/4:ℝ)) := by
  have hs:=bounded_shift_div_large_tendsto hp
    (fun n=>(abs_add_le (Real.log R) (ell n)).trans (add_le_add le_rfl (hell n)))
  have hh:=tendsto_const_nhds.add hs (a:=(1/4:ℝ))
  simp only [add_zero] at hh
  apply hh.congr
  intro n
  dsimp only [concentrationRate]
  field_simp [hp0 n]
  ring

end PlanarArxiv.GroundStateEnergy
