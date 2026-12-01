import PaperNonlinearActualFixedPoint
import PaperNonlinearFixedPointForcing
import PaperNonlinearCorrectedPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual small corrections of the physical projected nonlinear system.
All equations below use genuine H01 Poisson tests and the same multipliers. -/
structure ActualNonlinearCorrection {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ:ℝ→ℝ) (η C:ℝ) where
  φ : E→ℝ
  ψ : E→ℝ
  c : Fin N×Fin 2→ℝ
  hφ : ContDiffOn ℝ 1 φ (closure Ω)
  hψ : ContDiffOn ℝ 1 ψ (closure Ω)
  hφzero : EqOn φ (fun _=>0) (frontier Ω)
  hψzero : EqOn ψ (fun _=>0) (frontier Ω)
  horth : ∀j,(∫x in Ω,d.testingWeight χ j x*(φ x+ψ x))=0
  small : starGauge Ω (fun _=>1) φ+starGauge Ω (fun _=>1) ψ ≤
    C*(Real.exp (-(d.p*concentrationRate d.κ)))^η
  multiplierSmall : (∑j,|c j|) ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η/d.p
  poissonU : IsH01Poisson Ω
    (fun x=>(max (d.sumV x+ψ x) 0)^d.p+∑j,c j*d.testingWeight χ j x) (fun x=>d.sumU x+φ x)
  poissonV : IsH01Poisson Ω
    (fun x=>(max (d.sumU x+φ x) 0)^(d.κ*d.p)+∑j,c j*d.testingWeight χ j x) (fun x=>d.sumV x+ψ x)
  correctedU_C1 : ContDiffOn ℝ 1 (fun x=>d.sumU x+φ x) (closure Ω)
  correctedV_C1 : ContDiffOn ℝ 1 (fun x=>d.sumV x+ψ x) (closure Ω)
  correctedU_zero : EqOn (fun x=>d.sumU x+φ x) (fun _=>0) (frontier Ω)
  correctedV_zero : EqOn (fun x=>d.sumV x+ψ x) (fun _=>0) (frontier Ω)

theorem actual_background_nonlinear_correction {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → Nonempty (ActualNonlinearCorrection d χ η C) := by
  obtain ⟨P,M,C,hP,hM,hC,hall⟩:=actual_background_nonlinear_fixed_point
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨P,max (2*M) C,hP,hC.trans_le (le_max_right _ _),?_⟩
  intro d hd
  obtain ⟨S,z,_hz,hsmall,_hrad,_hfix,hs,hφ,hψ,hφ0,hψ0,hcoef,_hunique⟩:=hall d hd
  let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
  have hident:=actual_closed_nonlinear_forcing_identity d z
  obtain ⟨hU,hV,hUc,hVc,hU0,hV0⟩:=actual_corrected_projected_poisson hΩ hb hgraph d hχ.continuous hs
    hident.1 hident.2
  have ha:0 ≤ (Real.exp (-(d.p*concentrationRate d.κ)))^η:=Real.rpow_nonneg (Real.exp_pos _).le _
  refine ⟨{
    φ:=closedDatumExtension z.1
    ψ:=closedDatumExtension z.2
    c:=(S F).2
    hφ:=hφ
    hψ:=hψ
    hφzero:=hφ0
    hψzero:=hψ0
    horth:=hs.horth
    small:=?_
    multiplierSmall:=?_
    poissonU:=hU
    poissonV:=hV
    correctedU_C1:=hUc
    correctedV_C1:=hVc
    correctedU_zero:=hU0
    correctedV_zero:=hV0}⟩
  · rw [closedDatum_starGauge_one hb,closedDatum_starGauge_one hb]
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)
  · exact hcoef.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ha) (by linarith [d.hp]))

end PlanarArxiv.Construction
