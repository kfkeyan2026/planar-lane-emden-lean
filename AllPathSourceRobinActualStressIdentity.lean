import AllPathSourceRobinActualProduct
import AllPathSourceRobinStressAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open EnergyGrowth LeastEnergy.Actual NormalizedBoundary RadialPower.ReducedEquations
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The same actual boundary functional evaluates the original radial
nonlinear Pohozaev stress at any center. Only original PDE data is used. -/
theorem actual_radial_stress_flux_identity (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (Γ : BoundaryGaussFunctional D) {p q : ℝ} (hp : 2≤p) (hq : 2≤q)
    (Z : Solution D p q) (ξ : Plane) :
    Γ.flux (fun x=>covectorStress (fderivWithin ℝ Z.u (closure D.region) x)
      (fderivWithin ℝ Z.v (closure D.region) x) (x-ξ)) =
      2*((1/(p+1)+1/(q+1))*solutionEnergy Z) := by
  obtain ⟨_A,_hA,hAB⟩ := actual_boundary_gradient_mass_bound D hg
  obtain ⟨hu,hv,_hbound⟩ := hAB p q hp hq Z
  let F := closedRadialStress D.region p q Z.u Z.v ξ
  have hFc : ContinuousOn F (closure D.region) := closedRadialStress_continuousOn
    (finite_C4_uniqueDiffOn_closure D.isOpen (D.compact.isBounded.subset subset_closure) hg)
    (by linarith) (by linarith) hu hv ξ
  have hi (x : Plane) (hx : x∈D.region) : ContDiffAt ℝ 1 F x ∧
      planarDivergence F x=2*nonlinearEnergy p q Z.u Z.v x := by
    apply closedRadialStress_interior D.isOpen (by linarith) (by linarith) ξ hx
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
  rw [←hI,Γ.gauss hFc hF1 hfi]
  apply Γ.congr
  intro x hx
  exact (closedRadialStress_eq_covectorStress D.region (by linarith) (by linarith)
    Z.u Z.v ξ x (Z.boundary_u x hx) (Z.boundary_v x hx)).symm

theorem actual_normalized_radial_stress_flux_identity (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (Γ : BoundaryGaussFunctional D) {p q : ℝ} (hp : 2≤p) (hq : 2≤q)
    (Z : Solution D p q) (ξ : Plane) (a b : ℝ) :
    Γ.flux (fun x=>covectorStress
      (fderivWithin ℝ (fun y=>Z.u y/a) (closure D.region) x)
      (fderivWithin ℝ (fun y=>Z.v y/b) (closure D.region) x) (x-ξ)) =
      2*((1/(p+1)+1/(q+1))*solutionEnergy Z)/(a*b) := by
  obtain ⟨_A,_hA,hAB⟩ := actual_boundary_gradient_mass_bound D hg
  obtain ⟨hu,hv,_hbound⟩ := hAB p q hp hq Z
  have hL (x : Plane) (hx : x∈frontier D.region) :
      fderivWithin ℝ (fun y=>Z.u y/a) (closure D.region) x =
        a⁻¹ • fderivWithin ℝ Z.u (closure D.region) x := by
    have hud := finite_C4_uniqueDiffOn_closure D.isOpen
      (D.compact.isBounded.subset subset_closure) hg x (frontier_subset_closure hx)
    simp_rw [div_eq_mul_inv,mul_comm (Z.u _) a⁻¹]
    exact fderivWithin_const_mul hud (hu.differentiableOn one_ne_zero x (frontier_subset_closure hx)) a⁻¹
  have hM (x : Plane) (hx : x∈frontier D.region) :
      fderivWithin ℝ (fun y=>Z.v y/b) (closure D.region) x =
        b⁻¹ • fderivWithin ℝ Z.v (closure D.region) x := by
    have hud := finite_C4_uniqueDiffOn_closure D.isOpen
      (D.compact.isBounded.subset subset_closure) hg x (frontier_subset_closure hx)
    simp_rw [div_eq_mul_inv,mul_comm (Z.v _) b⁻¹]
    exact fderivWithin_const_mul hud (hv.differentiableOn one_ne_zero x (frontier_subset_closure hx)) b⁻¹
  have he := Γ.congr (F := fun x=>covectorStress
    (fderivWithin ℝ (fun y=>Z.u y/a) (closure D.region) x)
    (fderivWithin ℝ (fun y=>Z.v y/b) (closure D.region) x) (x-ξ))
    (G := fun x=>(a⁻¹*b⁻¹) • covectorStress (fderivWithin ℝ Z.u (closure D.region) x)
      (fderivWithin ℝ Z.v (closure D.region) x) (x-ξ))
    (by intro x hx; dsimp only; rw [hL x hx,hM x hx,covectorStress_smul])
  rw [he,Γ.smul,actual_radial_stress_flux_identity D hg Γ hp hq Z ξ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end PlanarPDE.AllPathSourceRobin
