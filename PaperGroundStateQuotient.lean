import PaperGreenEuler
import LeastEnergyLpPowerVariation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.GreenQuotient
open scoped Topology ENNReal
namespace PlanarArxiv.GroundStateIndex
open GreenOperator

/-- Norms and Green image of the genuine nonlinear source of any original
positive solution, in the complete signed source space. -/
theorem solution_source_norms (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2≤p) (hq : 2≤q) (Z : Solution D p q)
    [Fact (1≤ENNReal.ofReal ((p+1)/p))] [Fact (1≤ENNReal.ofReal (q+1))]
    (f : Lp ℝ (ENNReal.ofReal ((p+1)/p)) (volume.restrict D.region))
    (hf : f =ᵐ[volume.restrict D.region] fun x=>(Z.v x)^p) :
    ((operator D hg hp hq f : Lp ℝ (ENNReal.ofReal (q+1)) (volume.restrict D.region)) : Plane→ℝ)
        =ᵐ[volume.restrict D.region] Z.u ∧
      ‖f‖=(solutionEnergy Z)^(p/(p+1)) ∧
      ‖operator D hg hp hq f‖=(solutionEnergy Z)^(1/(q+1)) := by
  have hp0 : 0<p := by linarith
  have hpp : 0<p+1 := by linarith
  have hqp : 0<q+1 := by linarith
  have hvM : AEStronglyMeasurable Z.v (volume.restrict D.region) :=
    (Z.continuous_v.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have huM : AEStronglyMeasurable Z.u (volume.restrict D.region) :=
    (Z.continuous_u.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hv0 : 0 ≤ᵐ[volume.restrict D.region] Z.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (Z.positive_v x hx).le
  have hu0 : 0 ≤ᵐ[volume.restrict D.region] Z.u := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (Z.positive_u x hx).le
  have hsrc : ∀ᵐx ∂volume.restrict D.region,-Laplacian.laplacian Z.u x=f x := by
    filter_upwards [hf,ae_restrict_mem D.isOpen.measurableSet] with x hx hΩ
    exact (Z.equation_u x hΩ).trans hx.symm
  have hrep := classical_representation D hg hp f Z.continuous_u Z.boundary_u Z.smooth_u hsrc
  have heU : ((operator D hg hp hq f : Lp ℝ (ENNReal.ofReal (q+1)) (volume.restrict D.region)) : Plane→ℝ)
      =ᵐ[volume.restrict D.region] Z.u := by
    filter_upwards [operator_ae D hg hp hq f,ae_restrict_mem D.isOpen.measurableSet] with x hx hΩ
    exact hx.trans (hrep (subset_closure hΩ)).symm
  obtain ⟨_,hEV,hVU⟩ := PlanarArxiv.LevelTest.solution_energy D
    (by linarith : 1<p) (by linarith : 1<q) Z
  refine ⟨heU,?_,?_⟩
  · rw [Lp.norm_def,eLpNorm_congr_ae hf,positive_power_realLpNorm (div_pos hpp hp0) hvM hv0]
    have he : p*((p+1)/p)=p+1 := by field_simp
    have hi : 1/((p+1)/p)=p/(p+1) := by field_simp
    rw [he,hi,←hEV]
    rfl
  · rw [Lp.norm_def,eLpNorm_congr_ae heU]
    have hh := positive_power_realLpNorm (a:=1) hqp huM hu0
    simp only [Real.rpow_one,one_mul] at hh
    rw [hh,←hVU,←hEV]
    rfl

/-- The source of every least-energy solution actually attains the full
signed Green quotient. Minimality is supplied by the original physical
least-energy assumption, rather than imposed on the source. -/
theorem least_energy_source_attains_quotient (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    {p q : ℝ} (hp : 2≤p) (hq : 2≤q) (Z : Solution D p q) (hZ : IsLeastEnergy Z)
    [Fact (1≤ENNReal.ofReal ((p+1)/p))] [Fact (1≤ENNReal.ofReal (q+1))]
    (f : Lp ℝ (ENNReal.ofReal ((p+1)/p)) (volume.restrict D.region))
    (hf : f =ᵐ[volume.restrict D.region] fun x=>(Z.v x)^p) :
    f≠0 ∧ quotient D hg p q hp hq=‖f‖/‖operator D hg hp hq f‖ := by
  obtain ⟨_hrep,hnf,hnu⟩ := solution_source_norms D hg hp hq Z f hf
  have hE := (GreenOperator.positive_solution_quotient D hg hp hq Z).1
  obtain ⟨W,_hW,hWE⟩ := least_energy_attained D hg hp hq hconn
  have hEE : solutionEnergy Z=(quotient D hg p q hp hq)^(1/(1-(1/(p+1)+1/(q+1)))) :=
    le_antisymm ((hZ W).trans_eq hWE) (positive_solution_energy_lower D hg hp hq Z)
  have hS := ((lemma_2_3 D hg).choose_spec.2.1 p q hp hq).1
  have hd : 0<1-(1/(p+1)+1/(q+1)) := by
    have hh := (exponent_sigma_bounds hp hq).2
    linarith
  refine ⟨norm_pos_iff.mp (by rw [hnf];exact Real.rpow_pos_of_pos hE _),?_⟩
  rw [hnf,hnu,←Real.rpow_sub hE]
  have he : p/(p+1)-1/(q+1)=1-(1/(p+1)+1/(q+1)) := by
    have hp1 : p+1≠0 := by linarith
    field_simp
    ring
  rw [he,hEE,←Real.rpow_mul hS.le,one_div_mul_cancel hd.ne',Real.rpow_one]

end PlanarArxiv.GroundStateIndex
