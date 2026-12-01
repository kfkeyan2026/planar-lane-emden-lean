import ReducedActualCorrectionCircleValueBound
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedActualCorrectionExteriorSupply
import CorrectionCircleNeighborhood
import ReducedGradientNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Matching MatchingGreen Geometric ProjectedLinear
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge TransportCorrection ReducedEquations ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Uniform smallness of the complete actual correction circle field. The
spatial gradient estimate is supplied by the actual nonlinear exterior jets. -/
theorem actual_correction_circle_value_gradient_bound {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η C₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2+σ < m)
    (hρ : 0<ρ) (hH : 0≤H) (hCg : 0≤Cg) (hCr : 0≤Cr)
    {K : Set (Fin N → Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0<σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀ s,|χ s|≤1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1) (hC₀ : 0<C₀) :
    ∃ P A : ℝ,0<P ∧ 0<A ∧
    ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p →
    ∀ a : ActualNonlinearCorrection d χ η C₀,∀ j:Fin N,∀ θ:ℝ,
      let x := d.ξ j+(3*ρ) • circleNormal θ
      ‖((a.φ x,a.ψ x),(DeGiorgi.smoothGradField a.φ x,DeGiorgi.smoothGradField a.ψ x))‖ ≤
        A*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
  obtain ⟨P,A,hP,hA,hj⟩ := actual_correction_exterior_spatial_jets hΩ hb hgraph hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hC₀ hρ (α:=((α₀:ℝ)/2)) (half_pos hα₀)
      (by linarith [hα₀1]) (half_le_self hα₀.le)
  refine ⟨P,A,hP,hA,?_⟩
  intro d hp a j θ x
  have hann : |‖x-d.ξ j‖-3*ρ|<ρ/8 := by
    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,circleNormal_norm,
      mul_one,abs_of_pos (by positivity : 0<3*ρ),sub_self,abs_zero]
    positivity
  obtain ⟨hb',hfar⟩ := integration_circle_neighborhood_geometry hρ d.ξ
    (hinside d.ξ d.hξ) (hsep d.ξ d.hξ) j hann
  have hx : x∈ball x (ρ/8) := mem_ball_self (by positivity)
  have hf i : ρ≤‖x-d.ξ i‖ := (show ρ≤2*ρ by linarith).trans ((hfar x hx).2 i)
  have h0 := (hj d hp a).ordinary_size x (hb' hx) hf 0 (by norm_num)
  have h1 := (hj d hp a).ordinary_size x (hb' hx) hf 1 (by norm_num)
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h0
  simp only [norm_iteratedFDeriv_one] at h1
  simp only [Prod.norm_mk,Real.norm_eq_abs,smoothGradField_norm_eq_fderiv]
  apply max_le <;> apply max_le <;>
    nlinarith only [h0,h1,abs_nonneg (a.φ x),abs_nonneg (a.ψ x),
      norm_nonneg (fderiv ℝ a.φ x),norm_nonneg (fderiv ℝ a.ψ x)]

end PlanarArxiv.Construction
