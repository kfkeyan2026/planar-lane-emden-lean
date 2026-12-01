import PaperMorseOneOuter
import PaperMorseActualDilationMass
import PaperMorseSharpSourceEnvelope
import PaperMorseOneSourceWeak
import PaperSignedGreenContinuous
import LinearMovingSphereTrace
import PaperMorseConstantCoreCount
import PaperMorseMovingCoreTest
import PaperMorseOneModeZeroMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators NNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open RadialPower.ProjectionCell RadialPower.ReducedEquations
open GroundStateEnergy
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_threshold_dilation_masses {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr) (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (hκ:Tendsto (fun n=>(d n).κ) atTop (𝓝 (1:ℝ)))
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (a:Fin N→E) (haK:a∈K)
    (hξ:∀i,Tendsto (fun n=>(d n).ξ i) atTop (𝓝 (a i)))
    (w:ℕ→E→ℝ) (W:Fin N→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω))
    (hwb:∀n,∀x∈closure Ω,|w n x|≤M)
    (hW:∀i,ContDiff ℝ 2 (W i)) (hWb:∀i x,|W i x|≤M)
    (hWe:∀i x,-Laplacian.laplacian (W i) x=Real.exp (equalProfile ‖x‖)*W i x)
    (hw:∀i R,TendstoUniformlyOn
      (fun n y=>w n ((d n).ξ i+(d n).cellScale i • y)) (W i) atTop (closedBall 0 R))
    (lam:ℕ→ℝ) (hlam:Tendsto lam atTop (𝓝 (1:ℝ)))
    (hlamb:∀n,|lam n|≤1)
    (hweak:∀n,RadialPower.ProjectionWeak.IsH01Poisson Ω
      (fun x=>lam n*((d n).sharpPotentialV (z n) x*w n x)) (w n))
    (hκone:∀n,(d n).κ=1)
    (hreg:∀n,ContDiffOn ℝ 2 (w n) Ω)
    (hPDE:∀n,∀x∈Ω,-Laplacian.laplacian (w n) x=
      lam n*((d n).sharpPotentialV (z n) x*w n x)) :
    ∃b:Fin N→ℝ,∃v:Fin N→E,
      (∀i y,W i y=b i*(2+fderiv ℝ (fun x:E=>equalProfile ‖x‖) y y)+
        fderiv ℝ (fun x:E=>equalProfile ‖x‖) y (v i)) ∧
      ∀i,Tendsto (fun n=>(d n).p*(∫x in ball ((d n).ξ i) (3*ρ),
        (d n).sharpPotentialV (z n) x*w n x)) atTop (𝓝 (-16*Real.pi*b i)) := by
  classical
  choose b v hkernel using fun i=>
    MorseSphere.bounded_liouville_one_mode_classification (hW i) (hWb i) (hWe i)
  have hout:=actual_threshold_outer_zero ho hb hg hholder hα hα1 hJ hk₀ hk hσ hm
    hρ hH hCg hCr hη hMZ hK hinside hsep d hp hκ z hz a haK hξ w W hM hwc hwb
    hW hWb hWe hw lam hlam hlamb hweak
  obtain ⟨trace,_htn,htt,htr⟩:=hout.2
  refine ⟨b,v,hkernel,fun i=>?_⟩
  apply actual_dilation_core_mass_from_outer_trace ho hb hg hholder hα hα1
    hJ hk₀ hk hσ hm hρ hH hCg hCr hη hMZ hK hinside hsep d hp hκ z hz i w hM hwc hwb
    (b i) (v i) ?_ hκone lam trace hlam hreg hPDE htt (fun n θ=>htr n i θ)
  intro R
  have he:W i=(fun y=>b i*(2+fderiv ℝ (fun x:E=>equalProfile ‖x‖) y y)+
      fderiv ℝ (fun x:E=>equalProfile ‖x‖) y (v i)):=funext (hkernel i)
  rw [←he]
  exact hw i R

end PlanarArxiv.Construction
