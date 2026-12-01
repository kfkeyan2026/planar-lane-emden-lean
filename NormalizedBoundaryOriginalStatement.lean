import NormalizedBoundaryActualDensity
import NormalizedBoundaryClosureProbability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary

theorem solution_component_continuous {D : Domain} {p q : ℝ}
    (S : Solution D p q) {w : Plane → ℝ} (hw : w=S.u ∨ w=S.v) :
    ContinuousOn w (closure D.region) := by
  rcases hw with rfl | rfl
  · exact S.continuous_u
  · exact S.continuous_v

theorem solution_component_positive {D : Domain} {p q : ℝ}
    (S : Solution D p q) {w : Plane → ℝ} (hw : w=S.u ∨ w=S.v) :
    ∀x∈D.region,0<w x := by
  rcases hw with rfl | rfl
  · exact S.positive_u
  · exact S.positive_v

/-- The literal normalized positive power of either component, as a genuine
probability measure on the original domain closure. -/
def solutionPowerClosureProbability {D : Domain} {p q : ℝ}
    (S : Solution D p q) (w : Plane → ℝ) (hw : w=S.u ∨ w=S.v)
    (b : ℝ) (hb : 0<b) : ProbabilityMeasure (closure D.region) :=
  domainPowerClosureProbability D w (solution_component_continuous S hw)
    (solution_component_positive S hw) b hb

/-- Complete original lemma: domain-only constants control all solutions,
both components and every positive power; every actual weak limit on the
compact closure has zero boundary mass, even with all data varying. -/
theorem original_normalized_powers_boundary_tightness (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃δ γ C : ℝ,0<δ ∧ 0<γ ∧ 0<C ∧ 2*δ≤1 ∧
      (∀p q : ℝ,2≤p → 2≤q → ∀S : Solution D p q,
        ∀w : Plane → ℝ,(w=S.u ∨ w=S.v) → ∀b : ℝ,0<b →
          IntegrableOn (fun x=>(w x)^b) D.region ∧
          0<(∫x in D.region,(w x)^b) ∧
          (∀x∈interiorBoundaryLayer D.region (2*δ),
            (w x)^b/(∫y in D.region,(w y)^b)≤γ⁻¹) ∧
          ∀t : ℝ,0<t → t<2*δ →
            (∫x in interiorBoundaryLayer D.region t,(w x)^b)/(∫x in D.region,(w x)^b)≤C*t) ∧
      (∀p q : ℕ → ℝ,(∀n,2≤p n) → (∀n,2≤q n) →
        ∀S : (n : ℕ) → Solution D (p n) (q n),
        ∀w : ℕ → Plane → ℝ,∀hw : ∀n,w n=(S n).u ∨ w n=(S n).v,
        ∀b : ℕ → ℝ,∀hb : ∀n,0<b n,
        ∀μ : ProbabilityMeasure (closure D.region),
          Tendsto (fun n=>solutionPowerClosureProbability (S n) (w n) (hw n) (b n) (hb n))
            atTop (𝓝 μ) →
          (μ : Measure (closure D.region)) {x | (x : Plane)∈frontier D.region}=0) := by
  obtain ⟨δ,γ,C,hδ,hγ,hC,hδ1,hbounds⟩ := actual_normalized_power_boundary_bounds D hg
  refine ⟨δ,γ,C,hδ,hγ,hC,hδ1,hbounds,?_⟩
  intro p q hp hq S w hw b hb μ hweak
  exact domainPowerClosureProbability_weak_boundary_zero D w
    (fun n=>solution_component_continuous (S n) (hw n))
    (fun n=>solution_component_positive (S n) (hw n)) b hb hweak hC.le (by positivity)
    (fun n t ht htd=>(hbounds (p n) (q n) (hp n) (hq n) (S n) (w n) (hw n) (b n) (hb n)).2.2.2 t ht htd)

end PlanarPDE.NormalizedBoundary
