import PaperActualReducedFamilyData
import PaperNonlinearActualInnerOrdinaryJets
import PaperNonlinearActualAnnularGradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open ReducedEquations LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Inner ordinary C2-alpha jets and the annular estimate hold on the
identical actual family, with all constants before p and the family. -/
theorem actual_family_inner_annular_uniform {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η M Cc R α:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hM:0 < M) (hCc:0 ≤ Cc) (hR:0 < R) (hα:0 < α) (hα1:α < 1) :
    ∃P Ci Ca:ℝ,0 < P ∧ 0 < Ci ∧ 0 < Ca ∧ ∀p:ℝ,P ≤ p→
      ∀a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      (∀t:Icc k₀ k₁ × K,∀i:Fin N,
        let δ:=Real.exp (-((a.d t).p*concentrationRate (a.d t).κ+((a.d t).z i).1))
        let ε:=Real.exp (-(p*concentrationRate t.1))
        let v:=fun y:E=>closedDatumExtension (a.z t).1 ((a.d t).ξ i+δ•y)
        let w:=fun y:E=>closedDatumExtension (a.z t).2 ((a.d t).ξ i+δ•y)
        ContDiffOn ℝ 2 v (ball 0 (3*R)) ∧ ContDiffOn ℝ 2 w (ball 0 (3*R)) ∧
        (∀y∈closedBall (0:E) R,∀n:ℕ,n ≤ 2→
          ‖iteratedFDeriv ℝ n v y‖+‖iteratedFDeriv ℝ n w y‖ ≤ Ci*ε^η) ∧
        (∀y∈closedBall (0:E) R,∀y'∈closedBall (0:E) R,∀n:ℕ,n ≤ 2→
          ‖iteratedFDeriv ℝ n v y-iteratedFDeriv ℝ n v y'‖+
          ‖iteratedFDeriv ℝ n w y-iteratedFDeriv ℝ n w y'‖ ≤ Ci*ε^η*‖y-y'‖^α)) ∧
      ∀t:Icc k₀ k₁ × K,∀i:Fin N,∀x:E,
        0 < ‖x-(a.d t).ξ i‖→‖x-(a.d t).ξ i‖ ≤ ρ→
        ‖x-(a.d t).ξ i‖*(‖fderiv ℝ (closedDatumExtension (a.z t).1:E→ℝ) x‖+
          ‖fderiv ℝ (closedDatumExtension (a.z t).2:E→ℝ) x‖) ≤
            Ca*(Real.exp (-(p*concentrationRate t.1)))^η := by
  obtain ⟨Pi,Ci,hPi,hCi,hInner⟩:=actual_nonlinear_inner_ordinary_jets
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hM hCc hR hα hα1
  obtain ⟨Pa,Ca,hPa,hCa,hAnn⟩:=actual_nonlinear_annular_gradient
    (Cr:=Cg) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb (hχ.of_le (by norm_num)) hnear hM hCc
  refine ⟨Pi+Pa,Ci,Ca,by positivity,hCi,hCa,?_⟩
  intro p hp a
  constructor
  · intro t i
    have hh:=hInner (a.d t) (by rw [a.hdp]; linarith) (a.z t) (a.c t)
      (a.solution t) (a.small t) (a.multiplierSmall t) i
    simpa only [a.hdp,a.hdk] using hh
  · intro t i x hx hxρ
    have hh:=hAnn (a.d t) (by rw [a.hdp]; linarith) (a.z t) (a.c t)
      (a.solution t) (a.small t) (a.multiplierSmall t) i x hx hxρ
    simpa only [a.hdp,a.hdk] using hh

end PlanarArxiv.Construction
