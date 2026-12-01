import PaperMorseWeightedMass
import PaperMorseWeightedPerturbation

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
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal corrected linearized potential has the complete physical
weighted mass limit. Core and exterior estimates are consequences of the
same original construction, not additional spectral assumptions. -/
theorem actual_sharp_weighted_mass {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u κ₀ σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr) (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hdisj:∀ξ∈K,Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))))
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (hκ:Tendsto (fun n=>(d n).κ) atTop (𝓝 κ₀)) (hκ₀:0<κ₀)
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (side:Bool) (w:ℕ→E→ℝ) (W:Fin N→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω))
    (hwb:∀n,∀x∈closure Ω,|w n x|≤M)
    (hw:∀i R,TendstoUniformlyOn
      (fun n y=>w n ((d n).ξ i+(d n).cellScale i • y)) (W i) atTop (closedBall 0 R)) :
    let q:=fun n=>if side then (d n).sharpPotentialU (z n) else (d n).sharpPotentialV (z n)
    let Q:=if side then
      (fun y:E=>translationCoefficientU κ₀/translationCoefficientV κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖y‖))
      else (fun y:E=>translationCoefficientV κ₀/translationCoefficientU κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖y‖))
    Tendsto (fun n=>∫x in Ω,q n x*w n x) atTop (𝓝 (∑i,∫y:E,Q y*W i y)) := by
  intro q Q
  have hproj:=actual_projected_weighted_mass ho hb hg hholder hα hα1 hJ hk₀ hk
    (by linarith) hρ hH hCg hCr hK hinside hdisj d hp hκ hκ₀ side w W hM hwc hwb hw
  have hdiff:=actual_sharp_weighted_difference_zero ho hb hg hholder hα hα1 hJ hk₀ hk
    hσ hm hρ hH hCg hCr hη hMZ hK hinside d hp z hz side w hM hwc hwb
  have ht:=hproj.add hdiff
  simpa only [add_sub_cancel,add_zero] using ht

end PlanarArxiv.Construction
