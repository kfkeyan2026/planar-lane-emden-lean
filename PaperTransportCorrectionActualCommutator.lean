import TransportCorrectionActualCommutator
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import TransportCorrectionCommutatorBound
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
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity ProjectionBoundaryGeometry NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original correction equation and its already proved size give the
transport commutator bound. Its exterior Hessian estimate is derived from
that equation internally; no correction parameter derivative is assumed. -/
theorem actual_nonlinear_transport_commutator_bound {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ  <  m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc)
    (hζ : ContDiff ℝ 2 ζ) (hζone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1)
    (hζcut : ∀r,7*ρ/2 ≤ r → ζ r=0) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p → 
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2 → ℝ,
      let ε:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let G:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension G.1) (closedDatumExtension G.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c → 
      ‖z‖ ≤ M*ε → (∑j,|c j|) ≤ Cc*ε/d.p → 
      ∀i:Fin N,∀k:Fin 2,
      let w:=residualWeight σ (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
      let F:=transportCommutator (fun y=>ζ ‖y-d.ξ i‖) (closedDatumExtension z.1) k
      let G:=transportCommutator (fun y=>ζ ‖y-d.ξ i‖) (closedDatumExtension z.2) k
      BddAbove ((fun x=>|F x|/w x) '' Ω) ∧
        BddAbove ((fun x=>|G x|/w x) '' Ω) ∧
        starGauge Ω w F+starGauge Ω w G ≤ C*ε := by
  obtain ⟨P,A,hP,hA,hext⟩:=actual_nonlinear_exterior_spatial_jets
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hρ
    (α:=((α₀:ℝ)/2)) (by exact half_pos hα₀) (by linarith [hα₀1]) (by exact half_le_self hα₀.le)
  obtain ⟨B,hB,hcomm⟩:=radial_transport_commutator_star_bound (Ω:=Ω) hρ hζ hζone hζcut
  refine ⟨P,B*A,hP,mul_pos hB hA,?_⟩
  intro d hp z c ε G hsol hz hc i k
  dsimp only
  have he:=hext d hp z c hsol hz hc
  have hh:=hcomm N d.ξ (hsep d.ξ d.hξ) (closedDatumExtension z.1)
    (closedDatumExtension z.2) (A*ε) ((α₀:ℝ)/2) (by positivity) he i k σ
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) (fun _=>Real.exp_pos _)
  refine ⟨hh.1,hh.2.1,?_⟩
  exact hh.2.2.trans_eq (by ring)

end PlanarArxiv.Construction

