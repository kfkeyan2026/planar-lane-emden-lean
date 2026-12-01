import PaperActualContinuousBounds
import NonlinearClosedEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The function component of the genuine projected inverse on the complete
closed-domain space. Both estimates, the equation and the multipliers come
from the same inverse S; no complete Proposition 3.3 is assumed. -/
theorem actual_closed_inverse_weighted_bound {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm : η < m-2)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P≤d.p → ∃S:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
      ∃L:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)),
      L=(ContinuousLinearMap.fst ℝ _ _).comp S ∧
      ∀f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
        let w:=residualWeight σ
          (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
        let u:=closedDatumExtension (L f).1
        let v:=closedDatumExtension (L f).2
        d.Solution χ (closedDatumExtension f.1) (closedDatumExtension f.2) u v (S f).2 ∧
        ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
        EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
        ‖(L f).1‖+‖(L f).2‖ ≤ C*d.p*pairWeightedSize w f ∧
        ‖L f‖ ≤ C*d.p*pairWeightedSize w f ∧
        (∑j,|(S f).2 j|) ≤ C*(pairWeightedSize w f+
          (Real.exp (-(d.p*concentrationRate d.κ)))^η*(‖(L f).1‖+‖(L f).2‖)) ∧
        ∀u' v' c',d.Solution χ (closedDatumExtension f.1) (closedDatumExtension f.2) u' v' c' →
          EqOn u' u (closure Ω) ∧ EqOn v' v (closure Ω) ∧ c'=(S f).2 := by
  obtain ⟨P,C,hP,hC,hall⟩:=actual_continuous_solution_with_uniform_bounds hΩ hb hgraph hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨P,C,hP,hC,?_⟩
  intro d hdp
  obtain ⟨S,hS⟩:=hall d hdp
  let L:= (ContinuousLinearMap.fst ℝ
    ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (Fin N×Fin 2→ℝ)).comp S
  refine ⟨S,L,rfl,?_⟩
  intro f
  have hh:=hS (closedDatumExtension f.1) (closedDatumExtension f.2)
    (closedDatumExtension f.1).continuous.continuousOn
    (closedDatumExtension f.2).continuous.continuousOn
  simp only [closedContinuousDatum_extension] at hh
  rcases hh with ⟨hsol,hu,hv,huz,hvz,hsize,hcoef,hunique⟩
  have hLf : L f = (S f).1 := rfl
  have hsize' : ‖(L f).1‖+‖(L f).2‖ ≤ C*d.p*pairWeightedSize
      (residualWeight σ (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ) f := by
    rw [hLf]
    simpa only [closedDatum_starGauge_one hb, ActualLinearBackground.forcingSize, pairWeightedSize, closedWeightedSize, Prod.eta] using hsize
  have hn : ‖L f‖ ≤ ‖(L f).1‖+‖(L f).2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨hsol,hu,hv,huz,hvz,hsize',hn.trans hsize',?_,hunique⟩
  rw [hLf]
  simpa only [closedDatum_starGauge_one hb, ActualLinearBackground.forcingSize, pairWeightedSize, closedWeightedSize, Prod.eta] using hcoef

end PlanarArxiv.Construction
