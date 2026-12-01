import CorrectionActualSharpEstimate
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperSharpActualPrescribedSolution
import TransportCorrectionForcingBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open SharpInverse NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell
  Geometric Matching MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The true sharp prescribed-moment inverse bounds an already specified
solution and its same multipliers. Uniqueness supplies the identification;
neither an inverse nor either target estimate is a premise. -/
theorem actual_sharp_existing_solution_estimate {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l t ρ H Cg Cr σ η M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l t) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1)
    (hηm : η < m-2) (hM : 0 < M)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0:ℝ), χ s=1)
    (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s=1)
    (hcut : ∀ s, 3*ρ ≤ s → χ s=0) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →
      ∀ f g u v : E → ℝ, ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      ∀ c r : Fin N × Fin 2 → ℝ, d.SharpSolution z χ f g u v c r →
      starGauge Ω (fun _ => 1) u + starGauge Ω (fun _ => 1) v ≤
        C*d.p*(d.forcingSize σ f g + ∑ j, |r j|) ∧
      (∑ j, |c j|) ≤ C*(d.forcingSize σ f g + ∑ j, |r j|) ∧
      ∀ x ∈ Ω, |u x|+|v x| ≤ C*d.p*(d.forcingSize σ f g + ∑ j, |r j|) := by
  obtain ⟨P,C,hP,hC,hInv⟩ := actual_sharp_prescribed_moment_solution
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hM hχb hχ hnear hone hcut
  refine ⟨P,C,hP,hC,?_⟩
  intro d hd z hz f g u v hf hg c r hs
  obtain ⟨u₀,v₀,c₀,_,_,_,_,_,_,_,_,hBound,hCoeff,hUnique⟩ :=
    hInv d hd z hz f g hf hg r
  obtain ⟨hu,hv,hc⟩ := hUnique u v c hs
  have hgauge : starGauge Ω (fun _ => 1) u + starGauge Ω (fun _ => 1) v ≤
      C*d.p*(d.forcingSize σ f g + ∑ j, |r j|) := by
    rw [starGauge_eq_of_eqOn (hu.mono subset_closure),
      starGauge_eq_of_eqOn (hv.mono subset_closure)]
    exact hBound
  refine ⟨hgauge,by simpa only [hc] using hCoeff,?_⟩
  have hbu := (continuous_datum_starGauge hb hs.hu (fun _ _ => le_rfl : ∀ x ∈ Ω, (1:ℝ) ≤ 1)).1
  have hbv := (continuous_datum_starGauge hb hs.hv (fun _ _ => le_rfl : ∀ x ∈ Ω, (1:ℝ) ≤ 1)).1
  intro x hx
  have hh := pair_abs_le_starGauge_mul hbu hbv hx (by norm_num : (0:ℝ) < 1)
  simpa only [mul_one] using hh.trans (by simpa only [mul_one] using hgauge)

end PlanarArxiv.Construction
