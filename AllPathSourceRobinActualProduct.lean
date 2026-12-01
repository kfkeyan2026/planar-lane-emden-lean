import AllPathSourceRobinClosedStress
import AllPathSourceRobinDomainGauss

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open EnergyGrowth LeastEnergy.Actual NormalizedBoundary CommonConcentration RadialPower.ReducedEquations
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The true global source-mass product bound is derived for every actual
positive solution from the general-domain divergence theorem and the actual
closed-boundary gradient bound. No Pohozaev identity is an input. -/
theorem actual_source_product_bound (D : Domain)
    (hg : ∀ x ∈ frontier D.region,C4GraphBoundaryAt D.region x) :
    ∃ C : ℝ,0<C ∧ ∀ p q : ℝ,2≤p → 2≤q → ∀ Z : Solution D p q,
      (1/(p+1)+1/(q+1))*solutionEnergy Z ≤
        C*(∫x in D.region,(Z.v x)^p)*(∫x in D.region,(Z.u x)^q) := by
  obtain ⟨A,hA,hAB⟩ := actual_boundary_gradient_mass_bound D hg
  obtain ⟨G,hG,hGB⟩ := actual_domain_divergence_bound D hg
  obtain ⟨R,hR⟩ := D.compact.exists_bound_of_continuousOn continuousOn_id
  let B := |R|+1
  have hB : 0<B := by dsimp [B]; positivity
  let C := G*(16*B*A^2)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro p q hp hq Z
  let α := ∫x in D.region,(Z.v x)^p
  let β := ∫x in D.region,(Z.u x)^q
  have ha : 0<α := positive_domain_power_integral D (by linarith) Z.continuous_v Z.positive_v
  have hb : 0<β := positive_domain_power_integral D (by linarith) Z.continuous_u Z.positive_u
  obtain ⟨hu,hv,hbound⟩ := hAB p q hp hq Z
  let F := closedRadialStress D.region p q Z.u Z.v 0
  have hFc : ContinuousOn F (closure D.region) := closedRadialStress_continuousOn
    (finite_C4_uniqueDiffOn_closure D.isOpen (D.compact.isBounded.subset subset_closure) hg)
    (by linarith) (by linarith) hu hv 0
  have hi (x : Plane) (hx : x∈D.region) : ContDiffAt ℝ 1 F x ∧
      planarDivergence F x=2*nonlinearEnergy p q Z.u Z.v x := by
    apply closedRadialStress_interior D.isOpen (by linarith) (by linarith) 0 hx
      (Z.smooth_u x hx) (Z.smooth_v x hx)
    · simpa only [max_eq_left (Z.positive_v x hx).le] using Z.equation_u x hx
    · simpa only [max_eq_left (Z.positive_u x hx).le] using Z.equation_v x hx
  have hF1 : ContDiffOn ℝ 1 F D.region := fun x hx => (hi x hx).1.contDiffWithinAt
  obtain ⟨hVp,hUp,_hEi,hEV,hVU⟩ := classical_solution_energy_identity D hg
    (by linarith) (by linarith) Z
  have heq : (fun x=>2*((Z.u x)^(q+1)/(q+1)+(Z.v x)^(p+1)/(p+1))) =ᵐ[volume.restrict D.region]
      planarDivergence F := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [(hi x hx).2]
    simp only [nonlinearEnergy,max_eq_left (Z.positive_u x hx).le,max_eq_left (Z.positive_v x hx).le]
  have hfi : IntegrableOn (planarDivergence F) D.region :=
    ((hUp.div_const (q+1)).add (hVp.div_const (p+1))).const_mul 2 |>.congr heq
  have hI : (∫x in D.region,planarDivergence F x) =
      2*((1/(p+1)+1/(q+1))*solutionEnergy Z) := by
    rw [←integral_congr_ae heq,integral_const_mul,integral_add
      (hUp.div_const (q+1)) (hVp.div_const (p+1)),integral_div,integral_div,
      ←hVU,←hEV]
    dsimp [solutionEnergy]
    ring
  have hnorm (x : Plane) (hx : x∈frontier D.region) : ‖F x‖≤(16*B*A^2)*α*β := by
    have hxB : ‖x‖≤B := (hR x (frontier_subset_closure hx)).trans
      ((le_abs_self R).trans (by dsimp [B]; linarith))
    have hh := closedRadialStress_boundary_bound D.region (by linarith : 0<p) (by linarith : 0<q)
      Z.u Z.v 0 x (Z.boundary_u x hx) (Z.boundary_v x hx) (hbound x hx).1 (hbound x hx).2
    simp only [sub_zero] at hh
    change ‖F x‖≤_ at hh
    calc
      _ ≤ 16*‖x‖*(A*α)*(A*β) := hh
      _ ≤ 16*B*(A*α)*(A*β) := by gcongr
      _ = _ := by ring
  have hmain := hGB hFc hF1 hfi (by positivity : 0≤(16*B*A^2)*α*β) hnorm
  rw [hI] at hmain
  have hE : 0<solutionEnergy Z := (actual_normalized_energy_source D hg hp hq Z).1
  have hs : 0<(1/(p+1)+1/(q+1))*solutionEnergy Z := by
    have hpp : 0<p+1 := by linarith
    have hqp : 0<q+1 := by linarith
    positivity
  rw [abs_of_pos (mul_pos (by norm_num) hs)] at hmain
  change (1/(p+1)+1/(q+1))*solutionEnergy Z ≤ C*α*β
  dsimp only [C]
  nlinarith [hmain]

end PlanarPDE.AllPathSourceRobin
