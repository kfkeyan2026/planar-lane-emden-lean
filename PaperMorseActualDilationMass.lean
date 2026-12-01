import PaperMorseActualKernelLogMass
import PaperMorseDiskMassCoefficient
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionCell
open RadialPower.LinearInverse GroundStateEnergy
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The signed next-order source mass is computed from the actual nonlinear
potential, its real disk equation and a vanishing outer trace. -/
theorem actual_dilation_core_mass_from_outer_trace {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (hκ:Tendsto (fun n=>(d n).κ) atTop (𝓝 (1:ℝ)))
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (i:Fin N) (w:ℕ→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω)) (hwb:∀n,∀x∈closure Ω,|w n x|≤M)
    (b:ℝ) (v:E)
    (hw:∀R,TendstoUniformlyOn (fun n y=>w n ((d n).ξ i+(d n).cellScale i • y))
      (fun y=>b*(2+fderiv ℝ (fun x:E=>equalProfile ‖x‖) y y)+
        fderiv ℝ (fun x:E=>equalProfile ‖x‖) y v) atTop (closedBall 0 R))
    (hκone:∀n,(d n).κ=1)
    (lam trace:ℕ→ℝ) (hlam:Tendsto lam atTop (𝓝 1))
    (hreg:∀n,ContDiffOn ℝ 2 (w n) Ω)
    (hPDE:∀n,∀x∈Ω,-Laplacian.laplacian (w n) x=
      lam n*((d n).sharpPotentialV (z n) x*w n x))
    (htrace:Tendsto trace atTop (𝓝 0))
    (htracebound:∀n θ,|w n (physicalCircle ((d n).ξ i) (3*ρ) θ)|≤trace n) :
    Tendsto (fun n=>(d n).p*(∫x in ball ((d n).ξ i) (3*ρ),
      (d n).sharpPotentialV (z n) x*w n x)) atTop (𝓝 (-16*Real.pi*b)) := by
  have hlog:=actual_sharp_kernel_core_log_mass ho hb hg hholder hα hα1
    hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside hsep d hp hκ z hz i w hM hwc hwb b v hw
  have hpne(n:ℕ):(d n).p≠0:=(zero_lt_one.trans (d n).hp).ne'
  let L:=fun n=>(d n).p*concentrationRate 1+((d n).z i).1
  have hscale:Tendsto (fun n=>(Real.log (3*ρ)+L n)/(d n).p) atTop (𝓝 (1/4:ℝ)):=by
    simpa only [L,add_assoc] using
      scalar_matching_log_rate (R:=3*ρ) hp hpne (fun n=>((d n).hz i).1)
  have hcenter:Tendsto (fun n=>w n ((d n).ξ i)) atTop (𝓝 (2*b)):=by
    have hh:=(hw 1).tendsto_at (mem_closedBall_self (by norm_num : (0:ℝ)≤1))
    simpa only [smul_zero,add_zero,map_zero,scalar_bubble_derivative,inner_zero_left,
      mul_zero,zero_mul,mul_comm] using hh
  have hlogF:Tendsto (fun n=>∫x in ball ((d n).ξ i) (3*ρ),
      Real.log (‖x-(d n).ξ i‖/Real.exp (-L n))*
        (lam n*((d n).sharpPotentialV (z n) x*w n x))) atTop (𝓝 (-8*Real.pi*b)):=by
    have hh:=hlam.mul hlog.2
    simp only [one_mul] at hh
    apply hh.congr
    intro n
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by
      dsimp only [L,ActualLinearBackground.cellScale]
      rw [hκone n]
      ring)
  have hfull:=disk_center_source_mass_limit ho (by positivity : 0<3*ρ)
    (by norm_num : (1/4:ℝ)≠0) hpne (Eventually.of_forall hreg)
    (fun n=>(closedBall_subset_ball (by linarith : 3*ρ<4*ρ)).trans
      (hinside (d n).ξ (d n).hξ i))
    (Eventually.of_forall fun n x hx=>hPDE n x
      ((closedBall_subset_ball (by linarith : 3*ρ<4*ρ)).trans
        (hinside (d n).ξ (d n).hξ i) hx)) hscale hcenter htrace htracebound hlogF
  have hc:((2*Real.pi*(2*b)+(-8*Real.pi*b))/(1/4))= -16*Real.pi*b:=by ring
  rw [hc] at hfull
  have hh:=hfull.div hlam (by norm_num : (1:ℝ)≠0)
  simp only [div_one] at hh
  apply hh.congr'
  filter_upwards [hlam.eventually (eventually_ne_nhds (by norm_num : (1:ℝ)≠0))] with n hn
  simp only [Pi.div_apply,integral_const_mul]
  field_simp

end PlanarArxiv.Construction
