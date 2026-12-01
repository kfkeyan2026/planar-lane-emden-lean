import PaperNonlinearBoundedPhysical
import NonlinearPhysicalWeighted
import PaperNonlinearActualSecondBound
import PaperActualLinearBackground
import PaperActualProjectedPotentialC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Metric
open scoped BigOperators
namespace PlanarArxiv.Construction
open LinearInverse ProjectionCell MatchingGreen Geometric Matching ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual projected background, rather than a presumed second derivative
majorant, supplies both original nonlinear bounds with a common threshold. -/
theorem actual_bounded_nonlinear_remainder_bounds {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ m l u σ ρ H Cg Cr C₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hσm:2+σ ≤ m) (hρ:0 < ρ) (hH:0 ≤ H)
    (hCg:0 ≤ Cg) (hCr:0 ≤ Cr) (hC₀:0 ≤ C₀)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      (∀x∈closure Ω,
        0 ≤ ∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV j x) ∧
      (∀x∈closure Ω,
        0 ≤ ∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU j x) ∧
      BoundedNonlinearRemainderEstimates Ω
        (residualWeight σ (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ)
        (fun x=>∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV j x)
        (fun x=>∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU j x)
        d.p (d.κ*d.p) C C₀ := by
  obtain ⟨P,D,hP,hD,hall⟩:=uniform_actual_second_derivative_bound (n:=N)
    hΩ hb hgraph hholder hα hα1 hJ hk₀ hk hm hσm hρ hH hCg hCr hC₀ hK hinside
  refine ⟨P,2*D,hP,by positivity,?_⟩
  intro d hd
  obtain ⟨hp2,hq2,hmain⟩:=hall d.p d.κ hd d.hκ
  have hnon:=actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  refine ⟨fun x hx=>(hnon x hx).2.1,fun x hx=>(hnon x hx).1,?_⟩
  apply boundedNonlinearRemainderEstimates_of_second_bound hp2 hq2 hD.le
    (fun x _=>lt_of_lt_of_le zero_lt_one
      (residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1)
  intro x hx t ht
  have hh:=hmain d.hp d.hq d.ξ d.hξ d.z d.hz d.RU d.RV d.hspec d.hmatch
    (fun i y hy=>⟨d.herr i y hy,d.hrem i y hy⟩) x hx t t ht ht
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hh,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hh⟩

end PlanarArxiv.Construction
