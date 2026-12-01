import LeastEnergyActualPositiveQuotient
import CommonConcentrationLocalizedYoung

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PlanarPDE.CommonConcentration
open GreenQuotient EnergyGrowth LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem lpNorm_div_positive {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (r : ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    lpNorm (fun x => f x/c) r μ = lpNorm f r μ/c := by
  have heq : (fun x => f x/c) = c⁻¹ • f := by
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [heq,lpNorm_const_smul]
  simp only [coe_nnnorm,Real.norm_eq_abs,abs_inv,abs_of_pos hc,div_eq_mul_inv,mul_comm]

/-- The actual energy normalization has unit input Lr norm and the exact
output norm from the original PDE energy identity. The source is extended
by zero only outside the domain, so its global measurability is genuine. -/
theorem actual_normalized_energy_source (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (S : Solution D p q) :
    let E := solutionEnergy S
    let r := (p+1)/p
    let c := E^(p/(p+1))
    let f := D.region.indicator (fun x => (S.v x)^p/c)
    let U := fun x => S.u x/c
    0 < E ∧ Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      IntegrableOn f D.region ∧ MemLp f (ENNReal.ofReal r) (volume.restrict D.region) ∧
      lpNorm f (ENNReal.ofReal r) (volume.restrict D.region) = 1 ∧
      MemLp U (ENNReal.ofReal (q+1)) (volume.restrict D.region) ∧
      lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict D.region) =
        E^(-(1-(1/(p+1)+1/(q+1)))) ∧
      (∀ x ∈ D.region, (f x)^r = (S.v x)^(p+1)/E) := by
  classical
  dsimp only
  let E := solutionEnergy S
  let r := (p+1)/p
  let c := E^(p/(p+1))
  let f := D.region.indicator (fun x => (S.v x)^p/c)
  let U := fun x => S.u x/c
  let μ := volume.restrict D.region
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hpp : 0 < p+1 := by linarith
  have hqp : 0 < q+1 := by linarith
  have hr : 0 < r := div_pos hpp hp0
  obtain ⟨_,_,_,hEV,hVU⟩ := classical_solution_energy_identity D hg
    (by linarith : 1 < p) (by linarith : 1 < q) S
  have hEeq : E = ∫ x in D.region,(S.v x)^(p+1) := hEV
  have hE : 0 < E := by
    rw [hEeq]
    exact positive_domain_power_integral D hpp S.continuous_v S.positive_v
  have hc : 0 < c := Real.rpow_pos_of_pos hE _
  have hvM : AEStronglyMeasurable S.v μ :=
    (S.continuous_v.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have huM : AEStronglyMeasurable S.u μ :=
    (S.continuous_u.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hv0 : 0 ≤ᵐ[μ] S.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (S.positive_v x hx).le
  have hu0 : 0 ≤ᵐ[μ] S.u := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (S.positive_u x hx).le
  have hvB : ∀ᵐ x ∂μ, S.v x ≤ peak D S.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D S.continuous_v (subset_closure hx)
  have huB : ∀ᵐ x ∂μ, S.u x ≤ peak D S.u := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D S.continuous_u (subset_closure hx)
  have hvL (a : ℝ≥0∞) : MemLp (fun x => (S.v x)^p) a μ :=
    bounded_power_source_memLp hvM hv0 hvB hp0.le a
  have huL : MemLp S.u (ENNReal.ofReal (q+1)) μ := by
    simpa only [Real.rpow_one] using bounded_power_source_memLp huM hu0 huB
      (by norm_num : (0:ℝ) ≤ 1) (ENNReal.ofReal (q+1))
  have hfraw (a : ℝ≥0∞) : MemLp (fun x => (S.v x)^p/c) a μ := by
    convert! (hvL a).const_smul c⁻¹ using 1
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hfeq : f =ᵐ[μ] (fun x => (S.v x)^p/c) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact indicator_of_mem hx _
  have hfL (a : ℝ≥0∞) : MemLp f a μ := (memLp_congr_ae hfeq).mpr (hfraw a)
  have hfm : Measurable f := by
    change Measurable (D.region.piecewise (fun x => (S.v x)^p/c) (fun _ => 0))
    exact ((S.continuous_v.mono subset_closure).rpow_const
      (fun _ _ => Or.inr hp0.le)).div_const c |>.measurable_piecewise continuousOn_const D.isOpen.measurableSet
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ D.region
    · change 0 ≤ D.region.indicator _ x
      rw [indicator_of_mem hx]
      exact div_nonneg (Real.rpow_nonneg (S.positive_v x hx).le p) hc.le
    · simp only [f,indicator_of_notMem hx,le_refl]
  have hnV : lpNorm (fun x => (S.v x)^p) (ENNReal.ofReal r) μ = c := by
    rw [← toReal_eLpNorm (hvL (ENNReal.ofReal r)).aestronglyMeasurable,
      positive_power_realLpNorm hr hvM hv0]
    have hpr : p*r = p+1 := by dsimp [r]; field_simp
    have hinv : 1/r = p/(p+1) := by dsimp [r]; field_simp
    rw [hpr,hinv,← hEeq]
  have hfnorm : lpNorm f (ENNReal.ofReal r) μ = 1 := by
    rw [← toReal_eLpNorm (hfL (ENNReal.ofReal r)).aestronglyMeasurable,eLpNorm_congr_ae hfeq,
      toReal_eLpNorm (hfraw (ENNReal.ofReal r)).aestronglyMeasurable,lpNorm_div_positive μ _ _ hc,hnV,
      div_self hc.ne']
  have hUL : MemLp U (ENNReal.ofReal (q+1)) μ := by
    convert! huL.const_smul c⁻¹ using 1
    ext x
    simp only [U,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hnU : lpNorm U (ENNReal.ofReal (q+1)) μ =
      E^(-(1-(1/(p+1)+1/(q+1)))) := by
    rw [show U = (fun x => S.u x/c) from rfl,lpNorm_div_positive μ _ _ hc]
    have hh := positive_power_realLpNorm (a := 1) hqp huM hu0
    simp only [Real.rpow_one,one_mul,toReal_eLpNorm huM] at hh
    rw [hh,← hVU,← hEeq]
    change E^(1/(q+1))/E^(p/(p+1)) = _
    rw [← Real.rpow_sub hE]
    congr 1
    field_simp
    ring
  refine ⟨hE,hfm,hf0,(hfL 1).integrable le_rfl,hfL _,hfnorm,hUL,hnU,?_⟩
  intro x hx
  change (D.region.indicator (fun x => (S.v x)^p/c) x)^r = _
  rw [indicator_of_mem hx,Real.div_rpow (Real.rpow_nonneg (S.positive_v x hx).le _) hc.le,
    ← Real.rpow_mul (S.positive_v x hx).le]
  have hpr : p*r = p+1 := by dsimp [r]; field_simp
  have hcr : c^r = E := by
    dsimp only [c]
    rw [← Real.rpow_mul hE.le]
    have he : (p/(p+1))*r = 1 := by dsimp [r]; field_simp
    rw [he,Real.rpow_one]
  rw [hpr,hcr]

end PlanarPDE.CommonConcentration
