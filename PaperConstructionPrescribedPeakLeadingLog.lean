import PaperConstructionPrescribedBallPeaks
import PaperConstructionAmplitudeLogPeak

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual attained core maxima have the canonical peak heights with a uniform logarithmic rate. -/
theorem actual_family_prescribed_ball_peak_leading_log_rate {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg η M Cc r : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hη : 0 < η) (hM : 0 < M)
    (hK : IsCompact K) (hinside : ∀ ξ ∈ K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hr : 0 < r) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p : ℝ,P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K,∀ i : Fin N,
        let d := a.d t
        ∀ ξstar:Fin N→E,
        (∀j,ball (ξstar j) (2*r)⊆Ω) →
        (∀j k,j≠k→Disjoint (ball (ξstar j) (2*r)) (ball (ξstar k) (2*r))) →
        (∀j,‖ξstar j-d.ξ j‖≤r/2) →
        ∃ xU ∈ ball (ξstar i) r,∃ xV ∈ ball (ξstar i) r,
          IsLocalMax (a.correctedU t) xU ∧ IsLocalMax (a.correctedV t) xV ∧
          (∀ y ∈ closedBall (ξstar i) r,a.correctedU t y ≤ a.correctedU t xU) ∧
          (∀ y ∈ closedBall (ξstar i) r,a.correctedV t y ≤ a.correctedV t xV) ∧
          |a.correctedU t xU-Real.exp (1/(1+d.κ))*(1-Real.log p/(d.κ*p))|+
            |a.correctedV t xV-Real.exp (d.κ/(1+d.κ))*(1-Real.log p/p)| ≤ C/p := by
  obtain ⟨P₁,C₁,hP₁,hC₁,hpeak⟩ := actual_family_prescribed_ball_peak_amplitude_rate
    (Cc := Cc) (χ := χ) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hη hM hK hinside hr
  obtain ⟨P₂,C₂,hP₂,hC₂,hamp⟩ := actual_amplitudes_leading_log_peak hk₀ hk hH
  refine ⟨P₁+P₂,C₁+C₂,by positivity,by positivity,?_⟩
  intro p hp a t i d ξstar hfixedinside hfixedsep hclose
  have hp₁:P₁≤p := by linarith
  have hp₂:P₂≤p := by linarith
  obtain ⟨xU,hxU,xV,hxV,hlocU,hlocV,hmaxU,hmaxV,herr⟩ := hpeak p hp₁ a t i ξstar hfixedinside hfixedsep hclose
  let L:=d.p*concentrationRate d.κ+(d.z i).1
  let AU:=amplitudeU d.p (d.κ*d.p) L
  let AV:=amplitudeV d.p (d.κ*d.p) L
  have ham :
      |AU-Real.exp (1/(1+d.κ))*(1-Real.log p/(d.κ*p))|+
      |AV-Real.exp (d.κ/(1+d.κ))*(1-Real.log p/p)| ≤ C₂/p := by
    simpa only [AU,AV,L,show d.p=p from a.hdp t] using
      (hamp p d.κ (d.z i).1 hp₂ d.hκ (d.hz i).1).2.2
  have her : |a.correctedU t xU-AU|+|a.correctedV t xV-AV|≤C₁/p := herr
  refine ⟨xU,hxU,xV,hxV,hlocU,hlocV,hmaxU,hmaxV,?_⟩
  have hu:=abs_sub_le (a.correctedU t xU) AU (Real.exp (1/(1+d.κ))*(1-Real.log p/(d.κ*p)))
  have hv:=abs_sub_le (a.correctedV t xV) AV (Real.exp (d.κ/(1+d.κ))*(1-Real.log p/p))
  calc
    _ ≤ C₁/p+C₂/p := by linarith only [hu,hv,ham,her]
    _ = (C₁+C₂)/p := by ring

end PlanarArxiv.Construction
