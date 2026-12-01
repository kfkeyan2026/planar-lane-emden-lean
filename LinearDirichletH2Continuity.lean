import LinearDirichletH1Continuity
import LinearGlobalRoughH2Norm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine global H2 regularity and source-difference stability, valid
for every actual first- and second-weak-derivative witness of the same solution. -/
theorem closed_dirichlet_H2_stability {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x) :
    ∃ C : ℝ,0<C ∧ ∀ f g : closure Ω →ᵇ ℝ,∀ u v : E→ℝ,
      IsH01Poisson Ω (closedDatumExtension f) u →
      IsH01Poisson Ω (closedDatumExtension g) v →
      MemW2 (fun x=>u x-v x) Ω ∧
      ∀ w : DeGiorgi.MemW1pWitness 2 (fun x=>u x-v x) Ω,
      ∀ wd : ∀ j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x j) Ω,
        w22Size w wd≤C*‖f-g‖ := by
  obtain ⟨C,hC,hbound⟩ := finite_C4_poisson_global_H2_source_bound hΩ hb hgraph
  refine ⟨C,hC,?_⟩
  intro f g u v hu hv
  have hh := hbound (closedDatumExtension (f-g)) (fun x=>u x-v x)
    (continuous_memLp_two_bounded hΩ hb (closedDatumExtension (f-g)).continuous)
    (closed_dirichlet_difference_poisson hΩ f g u v hu hv)
  refine ⟨hh.1,?_⟩
  apply hh.2 ‖f-g‖ (norm_nonneg _)
  intro x _hx
  rw [←closedDatumExtension_norm (f-g)]
  exact (closedDatumExtension (f-g)).norm_coe_le_norm x

end RadialPower.ProjectedLinear
