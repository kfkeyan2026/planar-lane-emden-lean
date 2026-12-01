import CorrectionQuantitativeTransportBounds
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperCorrectionActualCircleC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open SharpInverse NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell
  Geometric Matching MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The quantitative end of Proposition 4.3: the genuine sharp equation and
retained moments imply both original rates and the fixed-neighbourhood C1
rate. The source and moment bounds are the only quantitative data inputs. -/
theorem actual_transport_quantitative_bounds {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l t ρ H Cg Cr σ η M Cc Cf Cm : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l t) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1)
    (hηm : η < m-2) (hM : 0 < M) (hCc : 0 ≤ Cc) (hCf : 0 ≤ Cf) (hCm : 0 ≤ Cm)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0:ℝ), χ s=1)
    (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s=1)
    (hcut : ∀ s, 3*ρ ≤ s → χ s=0) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ), ∀ c₀ : Fin N × Fin 2 → ℝ,
      let ε := (Real.exp (-(d.p*concentrationRate d.κ)))^η
      ‖z‖ ≤ M*ε → (∑j,|c₀ j|) ≤ Cc*ε/d.p →
      ∀ f g u v : E → ℝ, ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      Continuous u → Continuous v → ∀ c r : Fin N × Fin 2 → ℝ,
      d.SharpSolution z χ f g u v c r →
      d.forcingSize σ f g ≤ Cf*ε → (∑j,|r j|) ≤ Cm*ε →
      starGauge Ω (fun _ => 1) u+starGauge Ω (fun _ => 1) v ≤ C*d.p*ε ∧
      (∑j,|c j|) ≤ C*ε ∧
      (∀x∈Ω,|u x|+|v x| ≤ C*d.p*ε) ∧
      ∀ i : Fin N, ∀ x : E, |‖x-d.ξ i‖-3*ρ| < ρ/8 →
      ContDiffAt ℝ 1 u x ∧ ContDiffAt ℝ 1 v x ∧
        |u x|+‖fderiv ℝ u x‖+|v x|+‖fderiv ℝ v x‖ ≤ C*d.p*ε := by
  obtain ⟨PI,A,hPI,hA,hInv⟩ := actual_sharp_existing_solution_estimate
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hM hχb hχ hnear hone hcut
  let D := A*(Cf+Cm)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨PL,CL,hPL,hCL,hcircle⟩ := actual_sharp_circle_neighborhood_C1
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hρ hH hK hinside hsep
    hσ.le hσ2 hη hχb hχ.continuous hM hCc hD hCf hD
  refine ⟨max PI PL,max D CL,hPI.trans_le (le_max_left _ _),hCL.trans_le (le_max_right _ _),?_⟩
  intro d hd z c₀ ε hz hc₀ f g u v hf hg hu hv c r hs hforcing hr
  have hp0 : 0 ≤ d.p := by linarith [d.hp]
  have hε : 0 ≤ ε := Real.rpow_nonneg (Real.exp_pos _).le _
  have hdata : d.forcingSize σ f g+∑j,|r j| ≤ (Cf+Cm)*ε := by
    nlinarith only [hforcing,hr]
  obtain ⟨hSup,hCoeff,hPoint⟩ := hInv d ((le_max_left _ _).trans hd) z hz f g u v hf hg c r hs
  have hcoef : (∑j,|c j|) ≤ D*ε := by
    exact hCoeff.trans ((mul_le_mul_of_nonneg_left hdata hA.le).trans_eq (by dsimp [D]; ring))
  have hbound : A*d.p*(d.forcingSize σ f g+∑j,|r j|) ≤ D*d.p*ε := by
    exact (mul_le_mul_of_nonneg_left hdata (mul_nonneg hA.le hp0)).trans_eq (by dsimp [D]; ring)
  have hpoint : ∀x∈Ω,|u x|+|v x| ≤ D*d.p*ε := fun x hx => (hPoint x hx).trans hbound
  have hCbound : D*d.p*ε ≤ max D CL*d.p*ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0) hε
  refine ⟨hSup.trans (hbound.trans hCbound),
    hcoef.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε),
    fun x hx => (hpoint x hx).trans hCbound,?_⟩
  intro i x hx
  obtain ⟨huC,hvC,hgrad⟩ := hcircle d ((le_max_right _ _).trans hd) z c₀ hz hc₀
    f g u v hf hg hu hv c r hs hforcing hcoef hpoint i x hx
  exact ⟨huC,hvC,hgrad.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hp0) hε)⟩

end PlanarArxiv.Construction
