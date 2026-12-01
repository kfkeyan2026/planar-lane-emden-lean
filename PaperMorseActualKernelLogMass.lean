import PaperMorseSharpLogMass
import PaperMorseBubbleLogMoment
import PaperMorseConstantCoreCount
import PaperActualCoreLogMoments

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

/-- The actual nonlinear scalar potential, on its own moving core, has
the exact dilation logarithmic moment. Translation components are retained
and proved to contribute zero. -/
theorem actual_sharp_kernel_core_log_mass {N:ℕ} {Ω:Set E}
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
        fderiv ℝ (fun x:E=>equalProfile ‖x‖) y v) atTop (closedBall 0 R)) :
    (∀ᶠn in atTop,IntegrableOn (fun x=>Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*
      (d n).sharpPotentialV (z n) x*w n x) (ball ((d n).ξ i) (3*ρ))) ∧
    Tendsto (fun n=>∫x in ball ((d n).ξ i) (3*ρ),
      Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*(d n).sharpPotentialV (z n) x*w n x)
      atTop (𝓝 (-8*Real.pi*b)) := by
  let U:E→ℝ:=fun y=>b*(2+fderiv ℝ (fun x:E=>equalProfile ‖x‖) y y)+
    fderiv ℝ (fun x:E=>equalProfile ‖x‖) y v
  have hi(n:ℕ):ball ((d n).ξ i) (3*ρ)⊆Ω:=
    (ball_subset_ball (by linarith)).trans (hinside (d n).ξ (d n).hξ i)
  have hproj:=actual_projected_log_moments_converge ho hb hg hJ hk₀ hk (by linarith)
    (by positivity : 0<3*ρ) hH hCg hCr (fun n=>(d n).p) (fun n=>(d n).κ) hp hκ
    (fun n=>(d n).hκ) zero_lt_one (fun n=>(d n).hp) (fun n=>(d n).hq)
    (fun n=>(d n).ξ) (fun n=>(d n).z) (fun n=>(d n).RU) (fun n=>(d n).RV)
    (fun n=>(d n).hz) (fun n=>(d n).hspec) (fun n=>(d n).hmatch) i hi
    (fun n=>(d n).herr i) (fun n=>(d n).hrem i) w U hM
    (fun n=>(hwc n).mono ((hi n).trans subset_closure))
    (fun n x hx=>hwb n x (subset_closure (hi n hx))) hw
  have hdiff:=actual_sharp_core_log_difference_zero ho hb hg hholder hα hα1
    hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside hsep d hp z hz i false w hM hwc hwb
  let L:=fun n x=>Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)
  have hi₀:∀ᶠn in atTop,IntegrableOn (fun x=>L n x*(d n).potentialV x*w n x)
      (ball ((d n).ξ i) (3*ρ)):=hproj.1.mono (fun _ hn=>hn.2)
  have hit(n:ℕ):IntegrableOn (fun x=>L n x*((d n).sharpPotentialV (z n) x-(d n).potentialV x)*w n x)
      (ball ((d n).ξ i) (3*ρ)):=by
    convert! hdiff.1 n using 1
    funext x
    change _=L n x*(((d n).sharpPotentialV (z n) x-(d n).potentialV x)*w n x)
    ring
  have he(n:ℕ):(fun x=>L n x*(d n).sharpPotentialV (z n) x*w n x)=
      (fun x=>L n x*((d n).sharpPotentialV (z n) x-(d n).potentialV x)*w n x)+
      (fun x=>L n x*(d n).potentialV x*w n x):=by
    funext x
    dsimp only [Pi.add_apply]
    ring
  refine ⟨?_,?_⟩
  · filter_upwards [hi₀] with n hn
    change IntegrableOn (fun x=>L n x*(d n).sharpPotentialV (z n) x*w n x)
      (ball ((d n).ξ i) (3*ρ))
    rw [he]
    exact (hit n).add hn
  · have hlim₀:Tendsto (fun n=>∫x in ball ((d n).ξ i) (3*ρ),L n x*(d n).potentialV x*w n x)
        atTop (𝓝 (-8*Real.pi*b)):=by
      have hh:=hproj.2.2.2.2
      have heq:(fun y:E=>Real.log ‖y‖*
          (translationCoefficientV 1/translationCoefficientU 1*
            Real.exp ((globalSolution (massRatioParameter globalSolution 1)).u ‖y‖))*U y)=
          fun y=>Real.log ‖y‖*Real.exp (equalProfile ‖y‖)*U y := by
        funext y
        rw [scalar_limit_weight_eq]
      rw [heq,(scalar_bubble_kernel_log_moment b v).2] at hh
      exact hh
    have hd:Tendsto (fun n=>∫x in ball ((d n).ξ i) (3*ρ),
        L n x*((d n).sharpPotentialV (z n) x-(d n).potentialV x)*w n x) atTop (𝓝 0):=by
      apply hdiff.2.congr
      intro n
      apply integral_congr_ae
      exact ae_of_all _ (fun x=>by
        change L n x*(((d n).sharpPotentialV (z n) x-(d n).potentialV x)*w n x)=
          L n x*((d n).sharpPotentialV (z n) x-(d n).potentialV x)*w n x
        ring)
    have hh:=hd.add hlim₀
    simp only [zero_add] at hh
    apply hh.congr'
    filter_upwards [hi₀] with n hn
    rw [←integral_add (hit n) hn]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by change _=L n x*(d n).sharpPotentialV (z n) x*w n x; ring)

end PlanarArxiv.Construction
