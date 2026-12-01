import PaperNonlinearExteriorCutoffSchauder
import PaperC2UniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen ProjectionWeak
open BoundaryGeometry BoundaryGeometry.HolderGeometry DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

/-- Original C2,alpha0 exterior regularity for the same actual nonlinear
correction. The only C4 objects in the proof are freely chosen cutoffs;
the physical domain retains precisely the manuscript boundary regularity. -/
theorem actual_nonlinear_exterior_spatial_jets {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r)
    {α:ℝ} (hα:0 < α) (hα1:α < 1) (hαdomain:α ≤ (α₀:ℝ)) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let ε:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let G:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension G.1) (closedDatumExtension G.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c→
      ‖z‖ ≤ M*ε→(∑j,|c j|) ≤ Cc*ε/d.p→
      ActualExteriorC2Bound Ω d.ξ r α (closedDatumExtension z.1)
        (closedDatumExtension z.2) (C*ε) := by
  by_cases hne : Ω.Nonempty
  · let αn : ℝ≥0 := ⟨α,hα.le⟩
    have hαn : 0 < αn := hα
    have hαn1 : αn < 1 := hα1
    have hαn0 : αn ≤ α₀ := hαdomain
    let r₀ := min r ρ
    have hr₀ : 0 < r₀ := lt_min hr hρ
    obtain ⟨P,A,hP,hA,hcut⟩ := actual_cutoff_correction_C2Holder hΩ hb hne hgraph
      hholder hα₀ hα₀1 hαn hαn1 hαn0 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hr₀ (min_le_right _ _)
    refine ⟨P,2*A,hP,by positivity,?_⟩
    intro d hp z c ε G hs hz hc
    obtain ⟨hu,hv⟩ := hcut d hp z c hs hz hc
    have hh := actual_exterior_bound_of_cutoff hΩ (finite_C2_uniqueDiffOn_closure hΩ hgraph)
      (fun x _ hfar=>finiteExteriorCutoff_far_germ hr₀ (min_le_left _ _) hfar) hu hv
    rw [show (αn:ℝ)=α from rfl] at hh
    simpa only [ε,mul_assoc] using hh
  · have hΩe : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro d _hp z c ε G _hs _hz _hc
    apply actualExteriorC2Bound_of_closed hΩ (finite_C2_uniqueDiffOn_closure hΩ hgraph)
    · intro x hx
      simp only [hΩe,closure_empty,mem_empty_iff_false] at hx
    · intro x hx
      simp only [hΩe,closure_empty,mem_empty_iff_false] at hx
    · intro x hx
      simp only [hΩe,closure_empty,mem_empty_iff_false] at hx

end PlanarArxiv.Construction
