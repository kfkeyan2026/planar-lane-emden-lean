import AllPathSourceRobinHarmonicStress

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ReducedEquations RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem actual_green_translation_stress_regular (D : Domain)
    (hg : ∀ x∈frontier D.region,C4GraphBoundaryAt D.region x) {a : V}
    (ha : a∈D.region) (i : Fin 2) :
    let L := fun x => canonicalSpatialDerivative D.isOpen
      (D.compact.isBounded.subset subset_closure) hg (x,a)
    let F := fun x => covectorStress (L x) (L x) (EuclideanSpace.single i 1)
    ContinuousOn F (closure D.region \ {a}) ∧
      ContDiffOn ℝ 1 F (D.region \ {a}) ∧
      ∀ x∈D.region,x≠a → planarDivergence F x=0 := by
  let G := fun x => canonicalGreen D.isOpen
    (D.compact.isBounded.subset subset_closure) hg (x,a)
  let L := fun x => canonicalSpatialDerivative D.isOpen
    (D.compact.isBounded.subset subset_closure) hg (x,a)
  let F := fun x => covectorStress (L x) (L x) (EuclideanSpace.single i 1)
  have hL := actual_green_closed_derivative_continuous D hg ha
  have hpoint (x) (hx : x∈D.region) (hne : x≠a) :
      ContDiffAt ℝ 1 F x ∧ planarDivergence F x=0 := by
    have hG := canonical_green_harmonicAt D.isOpen
      (D.compact.isBounded.subset subset_closure) hg ha hx hne
    have he : F =ᶠ[𝓝 x] (fun y => covectorStress (fderiv ℝ G y) (fderiv ℝ G y)
        (EuclideanSpace.single i 1)) := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      dsimp only [F,L]
      rw [actual_green_closed_derivative_eq D hg a hy]
    refine ⟨(ordinary_covectorStress_contDiffAt hG.1 hG.1 contDiffAt_const).congr_of_eventuallyEq he,?_⟩
    dsimp only [planarDivergence]
    rw [he.fderiv_eq]
    change planarDivergence (fun y => covectorStress (fderiv ℝ G y) (fderiv ℝ G y)
      (EuclideanSpace.single i 1)) x=0
    rw [ordinary_covectorStress_row_divergence hG.1 hG.1 i,hG.2.eq_of_nhds]
    simp only [Pi.zero_apply,mul_zero,add_zero]
  exact ⟨covectorStress_continuousOn hL hL continuousOn_const,
    fun x hx => (hpoint x hx.1 hx.2).1.contDiffWithinAt,
    fun x hx hne => (hpoint x hx hne).2⟩

theorem actual_green_radial_stress_regular (D : Domain)
    (hg : ∀ x∈frontier D.region,C4GraphBoundaryAt D.region x) {a : V}
    (ha : a∈D.region) :
    let L := fun x => canonicalSpatialDerivative D.isOpen
      (D.compact.isBounded.subset subset_closure) hg (x,a)
    let F := fun x => covectorStress (L x) (L x) (x-a)
    ContinuousOn F (closure D.region \ {a}) ∧
      ContDiffOn ℝ 1 F (D.region \ {a}) ∧
      ∀ x∈D.region,x≠a → planarDivergence F x=0 := by
  let G := fun x => canonicalGreen D.isOpen
    (D.compact.isBounded.subset subset_closure) hg (x,a)
  let L := fun x => canonicalSpatialDerivative D.isOpen
    (D.compact.isBounded.subset subset_closure) hg (x,a)
  let F := fun x => covectorStress (L x) (L x) (x-a)
  have hL := actual_green_closed_derivative_continuous D hg ha
  have hpoint (x) (hx : x∈D.region) (hne : x≠a) :
      ContDiffAt ℝ 1 F x ∧ planarDivergence F x=0 := by
    have hG := canonical_green_harmonicAt D.isOpen
      (D.compact.isBounded.subset subset_closure) hg ha hx hne
    have he : F =ᶠ[𝓝 x] (fun y => covectorStress (fderiv ℝ G y) (fderiv ℝ G y) (y-a)) := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      dsimp only [F,L]
      rw [actual_green_closed_derivative_eq D hg a hy]
    refine ⟨(ordinary_covectorStress_contDiffAt hG.1 hG.1
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq he,?_⟩
    dsimp only [planarDivergence]
    rw [he.fderiv_eq]
    exact ordinary_covectorStress_radial_divergence_zero hG.1 hG.1
      hG.2.eq_of_nhds hG.2.eq_of_nhds a
  exact ⟨covectorStress_continuousOn hL hL (continuousOn_id.sub continuousOn_const),
    fun x hx => (hpoint x hx.1 hx.2).1.contDiffWithinAt,
    fun x hx hne => (hpoint x hx hne).2⟩

end PlanarPDE.AllPathSourceRobin
