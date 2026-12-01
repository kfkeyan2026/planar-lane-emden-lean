import SharpHolderNewtonPoisson
import SharpHolderCompactExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- A merely Holder right-hand side on an open region has a genuine local
C2 particular solution, constructed from the literal Newton integral. -/
theorem local_holder_poisson_particular {Ω : Set V} (hΩ : IsOpen Ω)
    {f : V → ℝ} {α K : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hf : HolderOnWith K α f Ω) {x : V} (hx : x∈Ω) :
    ∃ r>0, ball x r⊆Ω ∧ ∃ N : V → ℝ, ContDiff ℝ 2 N ∧
      EqOn (fun y => -Laplacian.laplacian N y) f (ball x r) := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  obtain ⟨g,C,hcg,hg,he⟩ := exists_compact_holder_extension
    (isCompact_closedBall x r) hα hα1.le (hf.mono hball)
  refine ⟨r,hr,ball_subset_closedBall.trans hball,newtonPotential g,
    compact_holder_newtonPotential_contDiff hcg hg hα hα1,?_⟩
  intro y hy
  dsimp only
  rw [compact_holder_newtonPotential_poisson hcg hg hα hα1]
  exact he (ball_subset_closedBall hy)

end RadialPower.SharpSchauder
