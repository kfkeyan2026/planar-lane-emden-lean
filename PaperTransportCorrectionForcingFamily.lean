import TransportCorrectionForcingFamily
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperTransportCorrectionForcingData
import PaperTransportCorrectionActualCommutator
import PaperSharpActualPotentialDifference

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open LinearInverse LinearInverse.ActualLinearBackground Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity ProjectionBoundaryGeometry NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The four literal types of forcing in the transported correction equation
have a common uniform starred bound. The potential difference and the
commutator are derived from the actual correction, and the remaining
derivatives are those of the same original projection family from Lemma 4.2. -/
theorem actual_nonlinear_transport_forcing_family_bound {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc Cd : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0  <  k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ  <  m) (hρ : 0  <  ρ) (hH : 0  ≤  H) (hCg : 0  ≤  Cg) (hCr : 0  ≤  Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0  <  σ) (hσ2 : σ ≤ 2) (hη : 0  <  η) (hη1 : η  <  1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0  <  M) (hCc : 0  ≤  Cc) (hCd : 0  ≤  Cd)
    (hζ : ContDiff ℝ 2 ζ) (hone : ∀r,0  ≤  r → r ≤ 13*ρ/4 → ζ r=1)
    (hcut : ∀r,7*ρ/2 ≤ r → ζ r=0) :
    ∃P C:ℝ,0  <  P ∧ 0  <  C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀a:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2 → ℝ,
      let ε:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let G:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU a
      d.Solution χ (closedDatumExtension G.1) (closedDatumExtension G.2)
        (closedDatumExtension a.1) (closedDatumExtension a.2) c →
      ‖a‖ ≤ M*ε → (∑j,|c j|) ≤ Cc*ε/d.p →
      ∀i:Fin N,∀k:Fin 2,
      ∀Z:(Fin N → E) → Fin N → ℝ×ℝ,
      ∀RU RV:(Fin N → E) → Fin N → E → ℝ,
      Z d.ξ=d.z →
      let v:Fin N → E:=Pi.single i (EuclideanSpace.single k 1)
      PlanarArxiv.Construction.TransportData.Estimates hΩ hb hgraph d.p d.κ d.hp d.hq
        Z RU RV ζ d.ξ v χ m σ η Cd →
      let w:=residualWeight σ (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
      let dU:=fun x=>deriv (PlanarArxiv.Construction.TransportData.projectionU hΩ hb hgraph d.p d.κ d.hp d.hq Z RU ζ d.ξ v x) 0
      let dV:=fun x=>deriv (PlanarArxiv.Construction.TransportData.projectionV hΩ hb hgraph d.p d.κ d.hp d.hq Z RV ζ d.ξ v x) 0
      let dR:=fun x=>deriv (PlanarArxiv.Construction.TransportData.residualU hΩ hb hgraph d.p d.κ d.hp d.hq Z RU RV ζ d.ξ v x) 0
      let dS:=fun x=>deriv (PlanarArxiv.Construction.TransportData.residualV hΩ hb hgraph d.p d.κ d.hp d.hq Z RU RV ζ d.ξ v x) 0
      let dQ:=actualTestingTransportDerivative χ ζ d.p d.κ Z d.ξ v
      let KU:=transportCommutator (fun x=>ζ ‖x-d.ξ i‖) (closedDatumExtension a.1) k
      let KV:=transportCommutator (fun x=>ζ ‖x-d.ξ i‖) (closedDatumExtension a.2) k
      let HU:=fun x=>(d.sharpPotentialU a x-d.potentialU x)*dV x-dR x-KU x+∑j,c j*dQ j x
      let HV:=fun x=>(d.sharpPotentialV a x-d.potentialV x)*dU x-dS x-KV x+∑j,c j*dQ j x
      BddAbove ((fun x=>|HU x|/w x) '' Ω) ∧
        BddAbove ((fun x=>|HV x|/w x) '' Ω) ∧
        starGauge Ω w HU+starGauge Ω w HV ≤ C*ε := by
  obtain ⟨P₁,A,hP₁,hA,hpot⟩ := actual_sharp_potential_difference
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hm.le hρ hH hCg hCr hη hM hK hinside
  obtain ⟨P₂,B,hP₂,hB,hcomm⟩ := actual_nonlinear_transport_commutator_bound
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hζ hone hcut
  refine ⟨max P₁ P₂,2*(A*Cd+Cd+B+2*Cd*Cc),hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro d hp a c ε G hsol ha hc i k Z RU RV hZ v hdata w dU dV dR dS dQ KU KV HU HV
  have hε : 0  ≤  ε := Real.rpow_nonneg (Real.exp_pos _).le _
  have hw (x:E) : 0  <  w x := zero_lt_one.trans_le
    (residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1
  have hd := transport_data_forcing_pointwise hdata
  have hew : residualWeight σ (fun j=>Real.exp (-physicalMatchingL d.p d.κ Z j d.ξ)) d.ξ=w := by
    simp only [physicalMatchingL,hZ,w]
  rw [hew] at hd
  have hco := hcomm d ((le_max_right _ _).trans hp) a c hsol ha hc i k
  have hcoPoint : ∀x∈Ω,|KU x|+|KV x| ≤ B*ε*w x := by
    intro x hx
    exact (pair_abs_le_starGauge_mul hco.1 hco.2.1 hx (hw x)).trans
      (mul_le_mul_of_nonneg_right hco.2.2 (hw x).le)
  exact correction_forcing_star_bound c dQ d.hp.le hε hA.le hCd hCd hB.le hCd hCc
    (fun x _=>hw x) (hpot d ((le_max_left _ _).trans hp) a ha).1
    hd.1 hd.2.1 hcoPoint hd.2.2 hc

end PlanarArxiv.Construction


