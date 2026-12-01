import PaperActualKernelRegularity
import PaperConstructionProjectionClassical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry

open Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary

open LinearInverse Geometric ProjectionCell MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_matched_projection_harmonic_exists {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p) (hp2 : 2<p) (hq2 : 2<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (hξ : ∀ i, ξ i∈Ω) :
    ∃ RU RV : Fin n→Plane→ℝ,
      ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV ∧
      ∀ i, ContDiffOn ℝ 2 (RU i) (closure Ω) ∧ ContDiffOn ℝ 2 (RV i) (closure Ω) ∧
        HarmonicOnNhd (RU i) Ω ∧ HarmonicOnNhd (RV i) Ω ∧
        EqOn (RU i) (physicalRemainderU (matchedProfile p κ (z i).2 hp hq) (z i).1 (ξ i)) (frontier Ω) ∧
        EqOn (RV i) (physicalRemainderV (matchedProfile p κ (z i).2 hp hq) (z i).1 (ξ i)) (frontier Ω) := by
  classical
  have hradius : ∀ i : Fin n, ∃ d : ℝ, 0 < d ∧ Metric.ball (ξ i) d ⊆ Ω := by
    intro i
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hΩ (ξ i) (hξ i)
    exact ⟨d, hd, hball⟩
  choose d hd hball using hradius
  have hformula := fun i : Fin n =>
    actual_classical_projection_formula hΩ hb hgraph hholder hα₀ hα₀1
      (matchedProfile p κ (z i).2 hp hq) hp2 hq2
      (z i).1 (ξ i) (hd i) (hball i)
  dsimp only at hformula
  choose RU RV hR using hformula
  refine ⟨RU, RV, ?_, ?_⟩
  · unfold ActualProjectionSpec
    intro i
    obtain ⟨_hRU, _hRV, _hRUH, _hRVH, _hRUb, _hRVb,
      hPU, hPV, hPUreg, hPVreg, hPUz, hPVz, _hPUeq, _hPVeq⟩ := hR i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert! hPU using 1
      funext x
      simp only [matchedProjectionU, projectionLeadingU,
        regularPartJoint_eq_greenRegularPart hΩ hb hgraph (hξ i)]
    · convert! hPV using 1
      funext x
      simp only [matchedProjectionV, projectionLeadingV,
        regularPartJoint_eq_greenRegularPart hΩ hb hgraph (hξ i)]
    · convert! hPUreg using 1
      funext x
      simp only [matchedProjectionU, projectionLeadingU,
        regularPartJoint_eq_greenRegularPart hΩ hb hgraph (hξ i)]
    · convert! hPVreg using 1
      funext x
      simp only [matchedProjectionV, projectionLeadingV,
        regularPartJoint_eq_greenRegularPart hΩ hb hgraph (hξ i)]
    · convert! hPUz using 1
      funext x
      simp only [matchedProjectionU, projectionLeadingU,
        regularPartJoint_eq_greenRegularPart hΩ hb hgraph (hξ i)]
    · convert! hPVz using 1
      funext x
      simp only [matchedProjectionV, projectionLeadingV,
        regularPartJoint_eq_greenRegularPart hΩ hb hgraph (hξ i)]
  · intro i
    obtain ⟨hRU, hRV, hRUH, hRVH, hRUb, hRVb, _⟩ := hR i
    exact ⟨hRU, hRV, hRUH, hRVH, hRUb, hRVb⟩

end PlanarArxiv.Construction
