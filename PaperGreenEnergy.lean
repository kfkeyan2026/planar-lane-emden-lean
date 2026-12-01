import PaperGreenRepresentation
import PaperQuotient
import PaperClassicalEnergy
import LeastEnergyActualPositiveQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace PlanarPDE PlanarPDE.NormalizedBoundary
open scoped Topology ENNReal
namespace PlanarArxiv.GreenOperator
open PlanarPDE.LeastEnergy.Actual PlanarPDE.GreenQuotient PlanarPDE.EnergyGrowth

theorem positive_solution_quotient (D : Domain)
    (hg : ∀x∈frontier D.region, C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (u : Solution D p q) :
    0 < solutionEnergy u ∧
      quotient D hg p q hp hq ≤
        (solutionEnergy u)^(1-(1/(p+1)+1/(q+1))) := by
  let hb : Bornology.IsBounded D.region := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1 ≤ ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  let : Fact (1 ≤ ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  have hp0 : 0 < p := by linarith
  have hpp : 0 < p+1 := by linarith
  have hqp : 0 < q+1 := by linarith
  have hvM : AEStronglyMeasurable u.v (volume.restrict D.region) :=
    (u.continuous_v.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have huM : AEStronglyMeasurable u.u (volume.restrict D.region) :=
    (u.continuous_u.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hv0 : 0 ≤ᵐ[volume.restrict D.region] u.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (u.positive_v x hx).le
  have hu0 : 0 ≤ᵐ[volume.restrict D.region] u.u := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (u.positive_u x hx).le
  have hvB : ∀ᵐ x ∂volume.restrict D.region, u.v x ≤ peak D u.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D u.continuous_v (subset_closure hx)
  have hf : MemLp (fun x => (u.v x)^p) ∞ (volume.restrict D.region) :=
    bounded_power_source_memLp hvM hv0 hvB hp0.le ∞
  have hr := hf.mono_exponent (le_top : ENNReal.ofReal ((p+1)/p) ≤ ∞)
  let f := hr.toLp (fun x => (u.v x)^p)
  let T := operator D hg hp hq
  have heF := hr.coeFn_toLp
  have hsrc : ∀ᵐ x ∂volume.restrict D.region, -Laplacian.laplacian u.u x = f x := by
    filter_upwards [heF,ae_restrict_mem D.isOpen.measurableSet] with x hx hΩ
    exact (u.equation_u x hΩ).trans hx.symm
  have hrep := classical_representation D hg hp f u.continuous_u u.boundary_u u.smooth_u hsrc
  have heU : ((T f : Lp ℝ (ENNReal.ofReal (q+1)) (volume.restrict D.region)) : Plane → ℝ)
      =ᵐ[volume.restrict D.region] u.u := by
    filter_upwards [operator_ae D hg hp hq f,ae_restrict_mem D.isOpen.measurableSet] with x hx hΩ
    exact hx.trans (hrep (subset_closure hΩ)).symm
  obtain ⟨_,hEV,hVU⟩ := PlanarArxiv.LevelTest.solution_energy D
    (by linarith : 1 < p) (by linarith : 1 < q) u
  have hE : 0 < solutionEnergy u := by
    change 0 < ∫ x in D.region, ⟪DeGiorgi.smoothGradField u.u x,DeGiorgi.smoothGradField u.v x⟫_ℝ
    rw [hEV]
    exact positive_domain_power_integral D hpp u.continuous_v u.positive_v
  have hnF : ‖f‖ =
      (solutionEnergy u)^(p/(p+1)) := by
    rw [Lp.norm_def,eLpNorm_congr_ae heF,
      positive_power_realLpNorm (div_pos hpp hp0) hvM hv0]
    have he : p*((p+1)/p) = p+1 := by field_simp
    have hi : 1/((p+1)/p) = p/(p+1) := by field_simp
    rw [he,hi,← hEV]
    rfl
  have hnU : ‖T f‖ =
      (solutionEnergy u)^(1/(q+1)) := by
    rw [Lp.norm_def,eLpNorm_congr_ae heU]
    have hh := positive_power_realLpNorm (a := 1) hqp huM hu0
    simp only [Real.rpow_one,one_mul] at hh
    rw [hh,← hVU,← hEV]
    rfl
  have hfne : f ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hnF]
    exact Real.rpow_pos_of_pos hE _
  have htrial := normQuotientInf_le_trial T hfne
  rw [hnF,hnU,← Real.rpow_sub hE] at htrial
  have he : p/(p+1)-1/(q+1) = 1-(1/(p+1)+1/(q+1)) := by field_simp; ring
  rw [he] at htrial
  exact ⟨hE,htrial⟩

/-- Every positive solution lies above the actual variational energy value.
No minimizer or least-energy existence is assumed here. -/
theorem positive_solution_energy_lower (D : Domain)
    (hg : ∀x∈frontier D.region, C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (u : Solution D p q) :
    (quotient D hg p q hp hq)^(1/(1-(1/(p+1)+1/(q+1)))) ≤
      solutionEnergy u := by
  obtain ⟨hE,he⟩ := positive_solution_quotient D hg hp hq u
  obtain ⟨_hσ,hσu⟩ := exponent_sigma_bounds hp hq
  have hd : 0 < 1-(1/(p+1)+1/(q+1)) := by linarith
  obtain ⟨_C,_hC,hqnt,_⟩ := lemma_2_3 D hg
  have hS := (hqnt p q hp hq).1
  have hh := Real.rpow_le_rpow hS.le he (by positivity : 0 ≤ 1/(1-(1/(p+1)+1/(q+1))))
  rw [← Real.rpow_mul hE.le] at hh
  simpa only [mul_one_div_cancel hd.ne',Real.rpow_one] using hh

end PlanarArxiv.GreenOperator
