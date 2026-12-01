import PaperCentersActualScaleAmplitude
import PaperCentersActualInnerProfile

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exact scales and fixed-ball profiles of one already selected family.
The family and its centers are fixed before every radius and error tolerance. -/
structure SelectedInnerScale {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K) : Prop where
  exact_scales : ∀ p hp (κ : Icc k₀ k₁) (i : Fin N),
    let a := A p hp
    let L := p * concentrationRate κ + ((a.d (κ,Ξ p hp κ)).z i).1
    let δ := Real.exp (-L)
    let U := amplitudeU p ((κ : ℝ)*p) L
    let V := amplitudeV p ((κ : ℝ)*p) L
    0 < δ ∧ 0 < U ∧ 0 < V ∧ δ^2*((κ : ℝ)*p)*V^p/U = 1 ∧
      δ^2*p*U^((κ : ℝ)*p)/V = 1 ∧ |Real.log (1/δ)-p*concentrationRate κ| ≤ H
  amplitude_rate : ∃ Q C : ℝ, P ≤ Q ∧ 0 < C ∧ ∀ p hp, Q ≤ p → ∀ (κ : Icc k₀ k₁) (i : Fin N),
    let L := p * concentrationRate κ + (((A p hp).d (κ,Ξ p hp κ)).z i).1
    |amplitudeU p ((κ : ℝ)*p) L-Real.exp (1/(1+(κ : ℝ)))|+
      |amplitudeV p ((κ : ℝ)*p) L-Real.exp ((κ : ℝ)/(1+(κ : ℝ)))| ≤ C*(1+Real.log p)/p
  amplitude_limit : ∀ ε > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p hp, Q ≤ p → ∀ (κ : Icc k₀ k₁) (i : Fin N),
    let L := p * concentrationRate κ + (((A p hp).d (κ,Ξ p hp κ)).z i).1
    |amplitudeU p ((κ : ℝ)*p) L-Real.exp (1/(1+(κ : ℝ)))|+
      |amplitudeV p ((κ : ℝ)*p) L-Real.exp ((κ : ℝ)/(1+(κ : ℝ)))| < ε
  inner_C2 : ∀ R > 0, ∃ Q C : ℝ, P ≤ Q ∧ 0 < C ∧ ∀ p hp, Q ≤ p → ∀ (κ : Icc k₀ k₁) (i : Fin N),
    let a := A p hp
    let L := p * concentrationRate κ + ((a.d (κ,Ξ p hp κ)).z i).1
    let δ := Real.exp (-L)
    let U := amplitudeU p ((κ : ℝ)*p) L
    let V := amplitudeV p ((κ : ℝ)*p) L
    let b := globalSolution (massRatioParameter globalSolution κ)
    let eU := fun y : E => ((κ : ℝ)*p)*(a.correctedU (κ,Ξ p hp κ)
      ((Ξ p hp κ : Fin N → E) i+δ•y)/U-1)-b.u ‖y‖
    let eV := fun y : E => p*(a.correctedV (κ,Ξ p hp κ)
      ((Ξ p hp κ : Fin N → E) i+δ•y)/V-1)-b.v ‖y‖
    MapsTo (fun y : E => (Ξ p hp κ : Fin N → E) i+δ•y) (ball 0 (2*R)) Ω ∧
      ContDiffOn ℝ 2 eU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 eV (ball 0 (2*R)) ∧
      ∀ y ∈ closedBall (0 : E) R, ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDeriv ℝ n eU y‖+‖iteratedFDeriv ℝ n eV y‖ ≤ C/p

/-- The same selected matching branch satisfies the literal inner profile and
scale conclusions. No zero-force, positivity or convergence hypotheses enter. -/
theorem actual_selected_inner_scale {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η M Cc P : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1) (hcut : ∀ s, 3*ρ ≤ s → χ s = 0)
    (hM : 0 < M) (hCc : 0 ≤ Cc)
    (A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K) : SelectedInnerScale A Ξ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp κ i a L δ U V
    have hp1 : 1 < p := by simpa only [a.hdp] using (a.d (κ,Ξ p hp κ)).hp
    have hq1 : 1 < (κ : ℝ)*p := by simpa only [a.hdp,a.hdk] using (a.d (κ,Ξ p hp κ)).hq
    obtain ⟨hU,hV,hu,hv⟩ := actual_amplitude_balances hp1 hq1 L
    refine ⟨Real.exp_pos _,hU,hV,hu,hv,?_⟩
    dsimp only [δ,L]
    rw [one_div,Real.log_inv,Real.log_exp]
    simpa only [neg_neg,add_sub_cancel_left] using ((a.d (κ,Ξ p hp κ)).hz i).1
  · obtain ⟨Q,C,_hQ,hC,hbnd⟩ := actual_family_scale_amplitude_uniform
      (ρ := ρ) (Cg := Cg) (m := m) (η := η) (M := M) (Cc := Cc) (χ := χ) (K := K)
      hΩ hb hgraph hk₀ hk hH
    refine ⟨max P Q,C,le_max_left _ _,hC,?_⟩
    intro p hp hpQ κ i
    exact (hbnd p ((le_max_right _ _).trans hpQ) (A p hp) (κ,Ξ p hp κ) i).2.2.2.2.2.2
  · intro ε hε
    obtain ⟨Q,_hQ,hbnd⟩ := actual_family_amplitudes_uniform_convergence
      (ρ := ρ) (Cg := Cg) (m := m) (η := η) (M := M) (Cc := Cc) (χ := χ) (K := K)
      hΩ hb hgraph hk₀ hk hH ε hε
    refine ⟨max P Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ i
    exact hbnd p ((le_max_right _ _).trans hpQ) (A p hp) (κ,Ξ p hp κ) i
  · intro R hR
    obtain ⟨Q,C,_hQ,hC,hbnd⟩ := actual_family_inner_profile_C2_rate hΩ hb hgraph hholder hα₀ hα₀1
      hJ hk₀ hk hm hρ hH hCg hK hinside hsep hσ hσ2 hη hη1 hηm
      hχb hχ hnear hone hcut hM hCc hR
    refine ⟨max P Q,C,le_max_left _ _,hC,?_⟩
    intro p hp hpQ κ i
    simpa only [(A p hp).hdp,(A p hp).hdk,(A p hp).hdx] using
      hbnd p ((le_max_right _ _).trans hpQ) (A p hp) (κ,Ξ p hp κ) i

end PlanarArxiv.Construction
