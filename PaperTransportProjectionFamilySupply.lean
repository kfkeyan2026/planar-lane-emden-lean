import TransportProjectionFamilySupply
import PaperTransportProjectionSupply

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open LinearInverse Geometric ProjectionCell MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A single family of actual projections exists for every configuration
whose centres lie in the domain. Parameter regularity is then obtained
from its literal harmonic traces, not postulated for a chosen family. -/
theorem actual_projection_family_exists {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p) (hp2 : 2<p) (hq2 : 2<κ*p)
    (z : (Fin n→Plane)→Fin n→ℝ×ℝ) :
    ∃ RU RV : (Fin n→Plane)→Fin n→Plane→ℝ,
      ∀ ξ : Fin n→Plane, (∀ i, ξ i∈Ω) →
        ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) (RV ξ) ∧
        ActualHarmonicTailSpec Ω p κ hp hq ξ (z ξ) (RU ξ) (RV ξ) := by
  classical
  have hall : ∀ ξ : Fin n→Plane, ∃ RU RV : Fin n→Plane→ℝ,
      (∀ i, ξ i∈Ω) →
        ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) RU RV ∧
        ActualHarmonicTailSpec Ω p κ hp hq ξ (z ξ) RU RV := by
    intro ξ
    by_cases hξ : ∀ i, ξ i∈Ω
    · obtain ⟨RU,RV,hP,hH⟩ := actual_matched_projection_harmonic_exists hΩ hb hgraph hholder hα₀ hα₀1 p κ hp hq hp2 hq2 ξ (z ξ) hξ
      exact ⟨RU,RV,fun _ => ⟨hP,hH⟩⟩
    · exact ⟨fun _ _ => 0,fun _ _ => 0,fun h => (hξ h).elim⟩
  choose RU RV h using hall
  exact ⟨RU,RV,h⟩

/-- The same selected projection family supplies the true Poisson and
harmonic trace data in a neighbourhood of every configuration direction. -/
theorem actual_projection_family_along_curve {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (z : (Fin n→Plane)→Fin n→ℝ×ℝ)
    (RU RV : (Fin n→Plane)→Fin n→Plane→ℝ)
    (hfamily : ∀ ξ : Fin n→Plane, (∀ i, ξ i∈Ω) →
      ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) (RV ξ) ∧
      ActualHarmonicTailSpec Ω p κ hp hq ξ (z ξ) (RU ξ) (RV ξ))
    (ξ v : Fin n→Plane) (hξ : ∀ i, ξ i∈Ω) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v))
        (RU (ξ+t • v)) (RV (ξ+t • v)) ∧
      ActualHarmonicTailSpec Ω p κ hp hq (ξ+t • v) (z (ξ+t • v))
        (RU (ξ+t • v)) (RV (ξ+t • v)) := by
  have hnear (i : Fin n) : ∀ᶠ t in 𝓝 (0:ℝ), (ξ+t • v) i∈Ω := by
    have hc : Continuous (fun t : ℝ => (ξ+t • v) i) := by fun_prop
    have hh : Tendsto (fun t : ℝ => (ξ+t • v) i) (𝓝 0) (𝓝 (ξ i)) := by
      simpa only [zero_smul,add_zero] using (hc.continuousAt (x := 0)).tendsto
    exact hh.eventually (hΩ.mem_nhds (hξ i))
  filter_upwards [eventually_all.mpr hnear] with t ht
  exact hfamily (ξ+t • v) ht

end PlanarArxiv.Construction
