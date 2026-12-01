import ProjectionOriginalBoundaryHolder
import ProjectionClassicalInteriorEstimate
import ProjectionClassicalGlobalGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every point of the closed original finite-C4 domain has a quantitative
patch whose geometry, compact source set and constant precede all data. -/
theorem finite_C4_uniform_actual_patch_at {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x)
    {q : ℝ} (hq : 2 < q) {x : E} (hx : x ∈ closure Ω) :
    ∃ U : Set E,IsOpen U ∧ x ∈ U ∧ ∃ K : Set E,IsCompact K ∧
      ∃ C : ℝ,0 < C ∧ ∀ f P : E → ℝ,ContDiff ℝ 2 f → ∀ M : ℝ,0 ≤ M →
        (∀ y ∈ K,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M) →
        ProjectionWeak.IsH01Poisson Ω f P → ∀ hw : DeGiorgi.MemW1pWitness 2 P Ω,
        ∃ v : E → ℝ,Continuous v ∧ ContDiffOn ℝ 2 v (closure Ω ∩ U) ∧
          (v =ᵐ[volume.restrict (Ω ∩ U)] P) ∧
          (∀ y ∈ closure Ω ∩ U,∀ n : ℕ,n ≤ 2 →
            ‖iteratedFDerivWithin ℝ n v (closure Ω ∩ U) y‖ ≤ C*(M+w12Size hw)) ∧
          (∀ y ∈ closure Ω ∩ U,∀ z ∈ closure Ω ∩ U,∀ n : ℕ,n ≤ 2 →
            ‖iteratedFDerivWithin ℝ n v (closure Ω ∩ U) y-
              iteratedFDerivWithin ℝ n v (closure Ω ∩ U) z‖ ≤
                C*(M+w12Size hw)*dist y z^(1-2/q)) := by
  by_cases hxi : x ∈ Ω
  · obtain ⟨U,hU,hxU,_hUΩ,K,hK,C,hC,hrep⟩ := original_interior_classical_uniform_estimate hΩ hΩb hxi hq
    exact ⟨U,hU,hxU,K,hK,C,hC,hrep⟩
  · have hxb : x ∈ frontier Ω := by
      rw [frontier,hΩ.interior_eq]
      exact ⟨hx,hxi⟩
    obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,he,hdom⟩ := hgraph x hxb
    obtain ⟨U,hU,hxU,hunique,K,hK,C,hC,hrep⟩ := finite_C4_original_boundary_actual_holder e a
      hΩ hΩb hW hI hψ hc hbase hdom hq
    refine ⟨U,hU,he ▸ hxU,K,hK,C,hC,?_⟩
    intro f P hf M hM hb hP hw
    obtain ⟨v,hv,ha,hbound⟩ := hrep f P hf M hM hb hP hw
    have hj := hbound.iterated_jets hunique
    exact ⟨v,hv,hbound.1,ha,hj.1,hj.2⟩

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
