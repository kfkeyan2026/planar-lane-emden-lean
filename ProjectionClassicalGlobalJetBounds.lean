import ProjectionClassicalCompactHolder
import ProjectionClassicalPatchGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Equality of actual local representatives gives exact equality of their
genuine within-jets, with the local patch set correctly replaced by the full
closed domain using an open neighborhood. -/
theorem actual_local_within_jet_eq {S U : Set V} (hU : IsOpen U)
    {g v : V → ℝ} (he : EqOn g v (S∩U)) {x : V} (hx : x∈S∩U) (n : ℕ) :
    iteratedFDerivWithin ℝ n g S x=iteratedFDerivWithin ℝ n v (S∩U) x := by
  have hg : g =ᶠ[𝓝[S] x] v := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx.2)] with y hy hyU
    exact he ⟨hy,hyU⟩
  exact (hg.iteratedFDerivWithin_eq (he hx) n).trans
    (iteratedFDerivWithin_inter_open hU hx.2).symm

/-- The actual jets of a global representative inherit a single compact
Hölder bound from compatible actual local representatives. The common constant
is fixed before the representative, every local function, and data size. -/
theorem compact_actual_within_jets_bound {ι : Type*} {S : Set V} (hS : IsCompact S)
    (U : ι → Set V) (hU : ∀ i,IsOpen (U i)) (hc : S⊆⋃ i,U i)
    (A : ι → ℝ) {α : ℝ} (hα : 0≤α) :
    ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) (g : V → ℝ) (v : ι → V → ℝ) (M : ℝ),0≤M →
      (∀ i,EqOn g (v i) (S∩U i)) →
      (∀ i,∀ n : ℕ,n≤N → ∀ x∈S∩U i,
        ‖iteratedFDerivWithin ℝ n (v i) (S∩U i) x‖≤A i*M) →
      (∀ i,∀ n : ℕ,n≤N → ∀ x∈S∩U i,∀ y∈S∩U i,
        ‖iteratedFDerivWithin ℝ n (v i) (S∩U i) x-
          iteratedFDerivWithin ℝ n (v i) (S∩U i) y‖≤A i*M*dist x y^α) →
      ∀ n : ℕ,n≤N → (∀ x∈S,‖iteratedFDerivWithin ℝ n g S x‖≤C*M) ∧
        ∀ x∈S,∀ y∈S,‖iteratedFDerivWithin ℝ n g S x-
          iteratedFDerivWithin ℝ n g S y‖≤C*M*dist x y^α := by
  obtain ⟨C,hC,hb⟩ := compact_local_holder_bound hS U hU hc A hα
  refine ⟨C,hC,?_⟩
  intro N g v M hM he hs hh n hn
  apply hb (iteratedFDerivWithin ℝ n g S) M hM
  · intro i x hx
    rw [actual_local_within_jet_eq (hU i) (he i) hx n]
    exact hs i n hn x hx
  · intro i x hx y hy
    rw [actual_local_within_jet_eq (hU i) (he i) hx n,
      actual_local_within_jet_eq (hU i) (he i) hy n]
    exact hh i n hn x hx y hy

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
