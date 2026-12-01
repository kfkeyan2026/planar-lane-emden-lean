import PaperNonlinearActualIncrementW22
import PaperNonlinearActualResidualW22
import PaperNonlinearRescaledMultiplierCutoffThree

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The complete literal rescaled correction source has small genuine W22
size: original residual, nonlinear source increment and the same actual
multipliers are all bounded from the original background hypotheses. -/
theorem actual_nonlinear_inner_source_w22 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀ s,0 ≤ s → s ≤ ρ → χ s=1) (hcut:∀ s,3*ρ ≤ s → χ s=0) (hM:0 < M) (hCc:0 ≤ Cc) (hR:0 < R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      ∀i,
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      let v:=fun y:E=>closedDatumExtension z.1 (d.ξ i+δ•y)
      let w:=fun y:E=>closedDatumExtension z.2 (d.ξ i+δ•y)
      HasActualW22Bound
        (fun y=>-δ^2*d.residualU (d.ξ i+δ•y)+
          δ^2*((max (d.sumV (d.ξ i+δ•y)+w y) 0)^d.p-
          (max (d.sumV (d.ξ i+δ•y)) 0)^d.p)+
          δ^2*∑j,c j*d.testingWeight χ j (d.ξ i+δ•y)) (ball 0 R) (C*a) ∧
      HasActualW22Bound
        (fun y=>-δ^2*d.residualV (d.ξ i+δ•y)+
          δ^2*((max (d.sumU (d.ξ i+δ•y)+v y) 0)^(d.κ*d.p)-
          (max (d.sumU (d.ξ i+δ•y)) 0)^(d.κ*d.p))+
          δ^2*∑j,c j*d.testingWeight χ j (d.ξ i+δ•y)) (ball 0 R) (C*a) := by
  obtain ⟨PN,CN,hPN,hCN,hNon⟩ := actual_nonlinear_inner_increment_w22
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hR
  obtain ⟨PR,CR,hPR,hCR,hRes⟩ := uniform_actual_residual_w22
    hΩ hb hgraph hJ hk₀ hk (by linarith) hρ hH hCg hCr hinside hsep hR hη hη1.le (by linarith)
  obtain ⟨PQ,CQ,hPQ,hCQ,hQ⟩ := actual_rescaled_multiplier_w22_uniform_cutoff_three
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (H:=H) (Cg:=Cg) (Cr:=Cr) (m:=m) (K:=K)
    hk₀ hk hρ hR hone hcut
  refine ⟨PN+PR+PQ+1,CR+CN+CQ*Cc,by positivity,by positivity,?_⟩
  intro d hp z c a F hs hz hc i δ v w
  obtain ⟨hnU,hnV⟩ := hNon d (by linarith) z c hs hz hc i
  obtain ⟨hrU,hrV⟩ := hRes d (by linarith) i
  have hrU' := hrU.restrict isOpen_ball (ball_subset_ball (by linarith : R≤2*R))
  have hrV' := hrV.restrict isOpen_ball (ball_subset_ball (by linarith : R≤2*R))
  obtain ⟨wq,wqd,hwq⟩ := hQ d (by linarith) (hsep d.ξ d.hξ) c i
  have ha : 0≤a := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hcoef : (∑j,|c j|)≤Cc*a := hc.trans (div_le_self (mul_nonneg hCc ha) (by linarith [d.hp]))
  have hqW : HasActualW22Bound
      (fun y:E=>δ^2*∑j,c j*d.testingWeight χ j (d.ξ i+δ•y)) (ball 0 R) ((CQ*Cc)*a) :=
    ⟨wq,wqd,hwq.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcoef hCQ.le)⟩
  constructor
  · have hh := (hrU'.neg.add hnU).add hqW
    simpa only [neg_mul,add_mul] using hh
  · have hh := (hrV'.neg.add hnV).add hqW
    simpa only [neg_mul,add_mul] using hh

end PlanarArxiv.Construction

