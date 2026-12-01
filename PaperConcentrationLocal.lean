import PaperClassicalPotential
import PaperClassicalEnergy
import CommonConcentrationActualLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open scoped ENNReal Topology
namespace PlanarArxiv.Concentration
open PlanarPDE.GreenQuotient PlanarPDE.EnergyGrowth PlanarPDE.LeastEnergy.Actual
open PlanarPDE.CommonConcentration

theorem actual_normalized_energy_source (D : Domain)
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
  obtain ⟨_,hEV,hVU⟩ := LevelTest.solution_energy D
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


theorem actual_normalized_source_potential (D : Domain)
    :
    ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ closure D.region, ∀ y ∈ closure D.region, ‖x-y‖ < R) ∧
      ∀ {p q : ℝ}, 2 ≤ p → 2 ≤ q → ∀ S : Solution D p q,
      let E := solutionEnergy S
      let c := E^(p/(p+1))
      let f := D.region.indicator (fun x => (S.v x)^p/c)
      let U := fun x => S.u x/c
      (∀ x ∈ D.region,
        IntegrableOn (fun y => f y*logKernel R (x-y)) D.region ∧
          |U x| ≤ ∫ y in D.region,f y*logKernel R (x-y)) ∧
      E^(-(1-(1/(p+1)+1/(q+1)))) ≤
        lpNorm (logKernel R) (ENNReal.ofReal (1/(1/(p+1)+1/(q+1)))) volume := by
  obtain ⟨R,hR,hdiam,hpotential⟩ := Regularity.actual_solution_logarithmic_potential_bound D
  refine ⟨R,hR,hdiam,?_⟩
  intro p q hp hq S
  dsimp only
  let E := solutionEnergy S
  let c := E^(p/(p+1))
  let f := D.region.indicator (fun x => (S.v x)^p/c)
  let U := fun x => S.u x/c
  obtain ⟨hE,hfm,hf0,_hfi,hfr,hfnorm,hUL,hnU,_hfpower⟩ :=
    actual_normalized_energy_source D hp hq S
  have hc : 0 < c := Real.rpow_pos_of_pos hE _
  have hfnonneg (y : Plane) : 0 ≤ f y := hf0 y
  have hraw (x : Plane) (hx : x ∈ D.region) :
      IntegrableOn (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*|f y|) D.region ∧
      |U x| ≤ ∫ y in D.region,(Real.log (R/‖x-y‖)/(2*Real.pi))*|f y| := by
    have ht := (hpotential (by linarith : 1 < p) (by linarith : 1 < q) S x (subset_closure hx)).1
    have heq : EqOn (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*|f y|)
        (fun y => ((Real.log (R/‖x-y‖)/(2*Real.pi))*(S.v y)^p)/c) D.region := by
      intro y hy
      dsimp only
      rw [abs_of_nonneg (hfnonneg y)]
      change _ * (D.region.indicator _ y) = _
      rw [indicator_of_mem hy]
      ring
    have hi : IntegrableOn (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*|f y|) D.region :=
      (ht.1.div_const c).congr (by
        filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
        exact (heq hy).symm)
    refine ⟨hi,?_⟩
    rw [setIntegral_congr_fun D.isOpen.measurableSet heq,integral_div]
    change |S.u x/c| ≤ _
    rw [abs_of_pos (div_pos (S.positive_u x hx) hc)]
    exact div_le_div_of_nonneg_right ht.2 hc.le
  have hk (x : Plane) (hx : x ∈ D.region) :
      EqOn (fun y => f y*logKernel R (x-y))
        (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*|f y|) D.region := by
    intro y hy
    dsimp only
    rw [logKernel,indicator_of_mem (mem_ball_zero_iff.mpr
      (hdiam x (subset_closure hx) y (subset_closure hy))),abs_of_nonneg (hfnonneg y),mul_comm]
  refine ⟨?_,?_⟩
  · intro x hx
    have ht := hraw x hx
    exact ⟨ht.1.congr (by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
      exact (hk x hx hy).symm),
      by rw [setIntegral_congr_fun D.isOpen.measurableSet (hk x hx)]; exact ht.2⟩
  · obtain ⟨hr,hs,hh,hrs,hhs,he⟩ := original_young_exponents hp hq
    have ht := logarithmic_potential_norm_bound D.isOpen.measurableSet hR
      (zero_lt_one.trans_le hr) hh hs hrs hhs he
      (fun x hx y hy => hdiam x (subset_closure hx) y (subset_closure hy))
      hfm hfr hUL.aestronglyMeasurable (fun x hx => (hraw x hx).2)
    rw [hfnorm,mul_one,hnU] at ht
    rw [logKernel_lpNorm hR hh]
    exact ht.2


theorem actual_normalized_source_mass (D : Domain)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (S : Solution D p q) :
    let c := (solutionEnergy S)^(p/(p+1))
    let f := D.region.indicator (fun x => (S.v x)^p/c)
    (∫ x in D.region, f x) ≤ max (volume.real D.region) 1 := by
  dsimp only
  let μ := volume.restrict D.region
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hpp : 0 < p+1 := by linarith
  have hvM : AEStronglyMeasurable S.v μ :=
    (S.continuous_v.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hv0 : 0 ≤ᵐ[μ] S.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (S.positive_v x hx).le
  have hvB : ∀ᵐ x ∂μ, S.v x ≤ peak D S.v := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D S.continuous_v (subset_closure hx)
  have hmass := source_mass_le_energy hp0 hvM hv0 hvB
  obtain ⟨_,hEeq,_⟩ := LevelTest.solution_energy D
    (by linarith : 1 < p) (by linarith : 1 < q) S
  change solutionEnergy S = _ at hEeq
  have hE := (actual_normalized_energy_source D hp hq S).1
  have hc : 0 < (solutionEnergy S)^(p/(p+1)) := Real.rpow_pos_of_pos hE _
  have heq : (∫ x in D.region,
      D.region.indicator (fun y => (S.v y)^p/(solutionEnergy S)^(p/(p+1))) x) =
      (∫ x in D.region,(S.v x)^p)/(solutionEnergy S)^(p/(p+1)) := by
    rw [← integral_div]
    apply setIntegral_congr_fun D.isOpen.measurableSet
    intro x hx
    exact indicator_of_mem hx _
  rw [heq]
  have hmass' : (∫ x in D.region,(S.v x)^p) ≤
      (volume.real D.region)^(1/(p+1))*(solutionEnergy S)^(p/(p+1)) := by
    simpa only [μ,Measure.real,Measure.restrict_apply_univ,← hEeq] using hmass
  have hdiv := (div_le_iff₀ hc).mpr hmass'
  exact hdiv.trans (fractional_power_le_max ENNReal.toReal_nonneg
    (by positivity) ((div_le_one hpp).mpr (by linarith)))


theorem actual_normalized_local_estimates (D : Domain)
    :
    ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ closure D.region, ∀ y ∈ closure D.region, ‖x-y‖ < R) ∧
      ∀ {p q : ℝ}, 2 ≤ p → 2 ≤ q → ∀ Z : Solution D p q,
      let E := solutionEnergy Z
      let c := E^(p/(p+1))
      let f := D.region.indicator (fun x => (Z.v x)^p/c)
      let U := fun x => Z.u x/c
      let C := lpNorm (logKernel R) (ENNReal.ofReal (1/(1/(p+1)+1/(q+1)))) volume
      E^(-(1-(1/(p+1)+1/(q+1)))) ≤ C ∧
      ∀ (A T : Set Plane), MeasurableSet A → MeasurableSet T → T ⊆ D.region →
      ∀ ρ > 0, (∀ x ∈ T, ∀ y ∈ D.region \ A, ρ ≤ ‖x-y‖) →
      lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict T) ≤
        C*lpNorm f (ENNReal.ofReal ((p+1)/p)) (volume.restrict (D.region ∩ A)) +
          localizationRemainder D.region R ρ := by
  obtain ⟨R,hR,hdiam,hactual⟩ := actual_normalized_source_potential D
  refine ⟨R,hR,hdiam,?_⟩
  intro p q hp hq Z
  dsimp only
  obtain ⟨hpot,hglobal⟩ := hactual hp hq Z
  refine ⟨hglobal,?_⟩
  intro A T hA hT hsub ρ hρ hfar
  obtain ⟨_hE,hfm,hf0,hfi,hfr,_hfnorm,hUL,_hnU,_hfpower⟩ :=
    actual_normalized_energy_source D hp hq Z
  obtain ⟨hr,hs,hh,hrs,hhs,he⟩ := original_young_exponents hp hq
  have hΩfin : volume D.region ≠ ∞ :=
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hTfin : volume T ≠ ∞ := ne_top_of_le_ne_top hΩfin (measure_mono hsub)
  have hULt := hUL.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hl := localized_logarithmic_potential_lpNorm D.isOpen.measurableSet hA hT hTfin
    hR hρ (zero_lt_one.trans_le hr) hh hs hrs hhs he hfm hfi
    (fun y _ => hf0 y) hfr hULt.aestronglyMeasurable hfar
    (fun x hx => (hpot x (hsub hx)).1) (fun x hx => (hpot x (hsub hx)).2)
  have hmass := actual_normalized_source_mass D hp hq Z
  have hfarbound := localization_far_term_uniform hΩfin hsub hs.le
    (show 0 ≤ max (Real.log (R/ρ)) 0/(2*Real.pi) by positivity) hmass
  dsimp only [localizationRemainder]
  linarith [hl.2]


end PlanarArxiv.Concentration
