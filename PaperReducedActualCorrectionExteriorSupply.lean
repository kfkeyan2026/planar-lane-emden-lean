import PaperCorrectionClosedPair
import ReducedActualCorrectionExteriorSupply
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperTransportCorrectionActualSourcePoisson
import PaperNonlinearFixedPointForcing
import PaperNonlinearActualExteriorJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N→E)} {d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
  {χ : ℝ→ℝ} {η C : ℝ}

/-- Closed-domain agreement transfers all exterior jets to the original
representatives; ordinary jets are asserted only in the open domain. -/
theorem ActualExteriorC2Bound.congr_closed {ξ : Fin N→E} {r α A : ℝ}
    {u v u' v' : E→ℝ} (h : ActualExteriorC2Bound Ω ξ r α u v A)
    (hΩ : IsOpen Ω) (_hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (heU : EqOn u u' (closure Ω)) (heV : EqOn v v' (closure Ω)) :
    ActualExteriorC2Bound Ω ξ r α u' v' A := by
  apply actualExteriorC2Bound_of_closed hΩ (BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hg)
  · intro x hx hfar
    exact ⟨(h.hclosed x hx hfar).1.congr (fun y hy=>(heU hy).symm) (heU hx).symm,
      (h.hclosed x hx hfar).2.congr (fun y hy=>(heV hy).symm) (heV hx).symm⟩
  · intro x hx hfar n hn
    rw [←iteratedFDerivWithin_congr heU hx n,←iteratedFDerivWithin_congr heV hx n]
    exact h.closed_size x hx hfar n hn
  · intro x hx y hy hfar hfar' n hn
    rw [←iteratedFDerivWithin_congr heU hx n,←iteratedFDerivWithin_congr heV hx n,
      ←iteratedFDerivWithin_congr heU hy n,←iteratedFDerivWithin_congr heV hy n]
    exact h.closed_holder x hx y hy hfar hfar' n hn

/-- Uniform exterior spatial estimates for the same actual nonlinear
correction. Its projected forcing equation and norm inputs are derived. -/
theorem actual_correction_exterior_spatial_jets
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀ r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hC₀ : 0 < C₀) (hr : 0 < r)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (hαdomain : α ≤ (α₀:ℝ)) :
    ∃P A : ℝ,0 < P ∧ 0 < A ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀a : ActualNonlinearCorrection d χ η C₀,
      ActualExteriorC2Bound Ω d.ξ r α a.φ a.ψ
        (A*(Real.exp (-(d.p*concentrationRate d.κ)))^η) := by
  obtain ⟨P,A,hP,hA,ha⟩ := actual_nonlinear_exterior_spatial_jets
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hC₀ hC₀.le hr hα hα1 hαdomain
  refine ⟨P,A,hP,hA,?_⟩
  intro d hp a
  have hh := ha d hp a.closedPair a.c a.closedPair_solution a.closedPair_norm a.multiplierSmall
  exact PlanarArxiv.Construction.ActualExteriorC2Bound.congr_closed hh hΩ hb hgraph
    a.closedPair_eq.1 a.closedPair_eq.2

end PlanarArxiv.Construction
