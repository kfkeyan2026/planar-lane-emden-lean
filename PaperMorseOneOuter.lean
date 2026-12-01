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

theorem actual_threshold_outer_zero {N:ℕ} {Ω:Set E}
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
      (fun x=>lam n*((d n).sharpPotentialV (z n) x*w n x)) (w n)) :
    (∀T:Set E,IsClosed T→T⊆closure Ω→(∀i,a i∉T)→
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|w n x|+‖fderivWithin ℝ (w n) (closure Ω) x‖<ε) ∧
    ∃trace:ℕ→ℝ,(∀n,0≤trace n) ∧Tendsto trace atTop (𝓝 0) ∧
      ∀n i θ,|w n (physicalCircle ((d n).ξ i) (3*ρ) θ)|≤trace n := by
  have ha:∀i,a i∈Ω:=fun i=>hinside a haK i (mem_ball_self (by positivity))
  have hdisj:∀ξ∈K,Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))):=by
    intro ξ hξ i j hij
    exact (hsep ξ hξ i j hij).mono (ball_subset_ball (by linarith))
      (ball_subset_ball (by linarith))
  have hen:=actual_sharp_source_envelope ho hb hg hholder hα hα1 hJ hk₀ hk hσ hm
    hρ hH hCg hCr hη hMZ hK hinside d hp a hξ z hz false w hM hwc hwb lam hlamb
  have hwk:=actual_threshold_source_weak_zero ho hb hg hholder hα hα1 hJ hk₀ hk hσ hm
    hρ hH hCg hCr hη hMZ hK hinside hdisj d hp hκ z hz a ha hξ w W hM hwc hwb
    hW hWb hWe hw lam hlam
  obtain ⟨C,_hC,hmass⟩:=hen.2.2.1
  have hout:=signed_continuous_source_C1 ho hb hg a ha
    (fun n x=>lam n*((d n).sharpPotentialV (z n) x*w n x)) w
    hen.2.1 hen.1 hmass hwk (fun r hr=>(hen.2.2.2 r hr).1) hweak hwc
  refine ⟨hout,?_⟩
  obtain ⟨trace,htn,htt,htr⟩:=outer_zero_gives_moving_circle_trace hρ hM
    (fun n=>(d n).ξ) a hξ (fun n i=>hinside (d n).ξ (d n).hξ i)
    (hsep a haK) (u:=w) (v:=fun _ _=>0)
    (fun n x hx=>by simpa only [abs_zero,add_zero] using hwb n x (subset_closure hx))
    (fun T hTc hT hTa ε hε=>(hout T hTc hT hTa ε hε).mono fun n hn x hx=>by
      simpa only [abs_zero,add_zero] using
        (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hn x hx))
  exact ⟨trace,htn,htt,fun n i θ=>by simpa only [abs_zero,add_zero] using htr n i θ⟩

end PlanarArxiv.Construction
