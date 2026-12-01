import PaperConstructionActualLocalPeaks
import PaperCentersActualScaleAmplitude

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
theorem actual_family_local_peak_canonical_rate {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg η M Cc : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hη : 0 < η) (hM : 0 < M)
    (hK : IsCompact K) (hinside : ∀ ξ ∈ K,∀ i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K,∀ i j,i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p : ℝ,P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K,∀ i : Fin N,
        let d := a.d t
        ∃ xU ∈ ball (d.ξ i) ρ,∃ xV ∈ ball (d.ξ i) ρ,
          IsLocalMax (a.correctedU t) xU ∧ IsLocalMax (a.correctedV t) xV ∧
          (∀ y ∈ closedBall (d.ξ i) ρ,a.correctedU t y ≤ a.correctedU t xU) ∧
          (∀ y ∈ closedBall (d.ξ i) ρ,a.correctedV t y ≤ a.correctedV t xV) ∧
          |a.correctedU t xU-Real.exp (1/(1+d.κ))|+
            |a.correctedV t xV-Real.exp (d.κ/(1+d.κ))| ≤ C*(1+Real.log p)/p := by
  obtain ⟨P₁,C₁,hP₁,hC₁,hpeak⟩ := actual_family_local_peak_amplitude_rate
    (Cc := Cc) (χ := χ) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hη hM hK hinside hsep
  obtain ⟨P₂,C₂,hP₂,hC₂,hamp⟩ := actual_amplitudes_uniform_log_rate hk₀ hk hH
  let P := max P₁ (max P₂ 2)
  refine ⟨P,C₁+C₂,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p hp a t i d
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hp
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp2 : 2 ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hp0 : 0 < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  obtain ⟨xU,hxU,xV,hxV,hlocalU,hlocalV,hmaxU,hmaxV,herr⟩ := hpeak p hp₁ a t i
  let L := d.p*concentrationRate d.κ+(d.z i).1
  let AU := amplitudeU d.p (d.κ*d.p) L
  let AV := amplitudeV d.p (d.κ*d.p) L
  have ham : |AU-Real.exp (1/(1+d.κ))|+|AV-Real.exp (d.κ/(1+d.κ))| ≤ C₂*(1+Real.log p)/p := by
    simpa only [AU,AV,L,show d.p = p from a.hdp t] using
      (hamp p d.κ (d.z i).1 hp₂ d.hκ (d.hz i).1).2.2
  have her : |a.correctedU t xU-AU|+|a.correctedV t xV-AV| ≤ C₁/p := herr
  have hr : C₁/p ≤ C₁*(1+Real.log p)/p := by
    apply div_le_div_of_nonneg_right _ hp0.le
    nlinarith [mul_nonneg hC₁.le hlog]
  refine ⟨xU,hxU,xV,hxV,hlocalU,hlocalV,hmaxU,hmaxV,?_⟩
  calc
    _ ≤ (|a.correctedU t xU-AU|+|a.correctedV t xV-AV|)+
        (|AU-Real.exp (1/(1+d.κ))|+|AV-Real.exp (d.κ/(1+d.κ))|) := by
      linarith [abs_sub_le (a.correctedU t xU) AU (Real.exp (1/(1+d.κ))),
        abs_sub_le (a.correctedV t xV) AV (Real.exp (d.κ/(1+d.κ)))]
    _ ≤ C₁/p+C₂*(1+Real.log p)/p := add_le_add her ham
    _ ≤ C₁*(1+Real.log p)/p+C₂*(1+Real.log p)/p := add_le_add hr le_rfl
    _ = (C₁+C₂)*(1+Real.log p)/p := by ring

end PlanarArxiv.Construction
