import PaperConcentrationLocal
import CommonConcentrationDiracTails

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
open PlanarPDE PlanarPDE.GreenQuotient PlanarPDE.EnergyGrowth PlanarPDE.LeastEnergy.Actual PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

private theorem nonnegative_lpNorm_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {s : ℝ} (hs : 0 < s)
    (hm : AEStronglyMeasurable f μ) (hn : 0 ≤ᵐ[μ] f) :
    lpNorm f (ENNReal.ofReal s) μ = (∫x,(f x)^s ∂μ)^(1/s) := by
  have h := positive_power_realLpNorm (a := 1) hs hm hn
  simpa only [Real.rpow_one,one_mul,toReal_eLpNorm hm] using h

/-- Exact local norm identities for the actual energy-normalized source and
output. The integrals are over an arbitrary measurable physical subset. -/
theorem actual_normalized_energy_local_norms (D : Domain)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (S : Solution D p q)
    {A : Set Plane} (hA : MeasurableSet A) (hsub : A ⊆ D.region) :
    let E := solutionEnergy S
    let r := (p+1)/p
    let c := E^(p/(p+1))
    let f := D.region.indicator (fun x => (S.v x)^p/c)
    let U := fun x => S.u x/c
    lpNorm f (ENNReal.ofReal r) (volume.restrict A) =
      ((∫x in A,(S.v x)^(p+1))/E)^(1/r) ∧
    lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict A) /
        lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict D.region) =
      ((∫x in A,(S.u x)^(q+1))/E)^(1/(q+1)) ∧
    (lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict A) /
        lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict D.region))^(q+1) =
      (∫x in A,(S.u x)^(q+1))/E := by
  dsimp only
  let E := solutionEnergy S
  let r := (p+1)/p
  let c := E^(p/(p+1))
  let f := D.region.indicator (fun x => (S.v x)^p/c)
  let U := fun x => S.u x/c
  obtain ⟨hE,hfm,hf0,hfi,hfr,hfn,hUr,hUn,hpow⟩ :=
    actual_normalized_energy_source D hp hq S
  have hE' : 0 < E := hE
  have hc : 0 < c := Real.rpow_pos_of_pos hE' _
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hs : 0 < q+1 := by linarith
  have hfA : MemLp f (ENNReal.ofReal r) (volume.restrict A) :=
    hfr.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hnA : 0 ≤ᵐ[volume.restrict A] f := Eventually.of_forall hf0
  have hfirst : lpNorm f (ENNReal.ofReal r) (volume.restrict A) =
      ((∫x in A,(S.v x)^(p+1))/E)^(1/r) := by
    rw [nonnegative_lpNorm_integral hr hfA.aestronglyMeasurable hnA]
    have heq : (∫x in A,(f x)^r) = (∫x in A,(S.v x)^(p+1))/E := by
      rw [←integral_div]
      apply setIntegral_congr_fun hA
      intro x hx
      exact hpow x (hsub hx)
    rw [heq]
  obtain ⟨_,hEV,hVU⟩ := LevelTest.solution_energy D
    (by linarith : 1 < p) (by linarith : 1 < q) S
  have hEU : (∫x in D.region,(S.u x)^(q+1)) = E := hVU.symm.trans hEV.symm
  have huM : AEStronglyMeasurable S.u (volume.restrict D.region) :=
    (S.continuous_u.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have huA : AEStronglyMeasurable S.u (volume.restrict A) :=
    huM.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hu0 : 0 ≤ᵐ[volume.restrict D.region] S.u :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => (S.positive_u x hx).le
  have hu0A : 0 ≤ᵐ[volume.restrict A] S.u :=
    (ae_restrict_mem hA).mono fun x hx => (S.positive_u x (hsub hx)).le
  have hI : 0 ≤ ∫x in A,(S.u x)^(q+1) := integral_nonneg_of_ae
    (hu0A.mono fun x hx => Real.rpow_nonneg hx _)
  have hratio : lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict A) /
      lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict D.region) =
      ((∫x in A,(S.u x)^(q+1))/E)^(1/(q+1)) := by
    change lpNorm (fun x => S.u x/c) _ _ / lpNorm (fun x => S.u x/c) _ _ = _
    rw [lpNorm_div_positive _ _ _ hc,lpNorm_div_positive _ _ _ hc,
      nonnegative_lpNorm_integral hs huA hu0A,nonnegative_lpNorm_integral hs huM hu0,
      hEU,Real.div_rpow hI hE'.le]
    field_simp
  refine ⟨hfirst,hratio,?_⟩
  rw [hratio,←Real.rpow_mul (div_nonneg hI hE'.le),one_div_mul_cancel hs.ne',Real.rpow_one]

/-- The same identities in the exact probability-measure notation used by
the compactness and Dirac-tail lemmas. Any measurable physical set is allowed,
so balls and their complements require no new analytic estimate. -/
theorem actual_normalized_energy_local_probability_norms (D : Domain)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (S : Solution D p q)
    {B : Set Plane} (hB : MeasurableSet B) :
    let E := solutionEnergy S
    let r := (p+1)/p
    let c := E^(p/(p+1))
    let f := D.region.indicator (fun x => (S.v x)^p/c)
    let U := fun x => S.u x/c
    let μV := domainPowerClosureProbability D S.v S.continuous_v S.positive_v (p+1) (by linarith)
    let μU := domainPowerClosureProbability D S.u S.continuous_u S.positive_u (q+1) (by linarith)
    lpNorm f (ENNReal.ofReal r) (volume.restrict (D.region ∩ B)) =
      ((μV : Measure (closure D.region)).real (Subtype.val ⁻¹' B))^(1/r) ∧
    lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict (D.region ∩ B)) /
        lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict D.region) =
      ((μU : Measure (closure D.region)).real (Subtype.val ⁻¹' B))^(1/(q+1)) ∧
    (lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict (D.region ∩ B)) /
        lpNorm U (ENNReal.ofReal (q+1)) (volume.restrict D.region))^(q+1) =
      (μU : Measure (closure D.region)).real (Subtype.val ⁻¹' B) := by
  dsimp only
  have hpp : 0 < p+1 := by linarith
  have hqp : 0 < q+1 := by linarith
  obtain ⟨_,hEV,hVU⟩ := LevelTest.solution_energy D
    (by linarith : 1 < p) (by linarith : 1 < q) S
  have heq : (Subtype.val '' (Subtype.val ⁻¹' B : Set (closure D.region))) ∩ D.region =
      D.region ∩ B := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hx⟩
      exact ⟨hx,hy⟩
    · rintro ⟨hx,hxB⟩
      exact ⟨⟨⟨x,subset_closure hx⟩,hxB,rfl⟩,hx⟩
  have hPV := domainPowerClosureProbability_real_apply D S.continuous_v S.positive_v hpp
    (measurable_subtype_coe hB)
  rw [heq,←hEV] at hPV
  have hPU := domainPowerClosureProbability_real_apply D S.continuous_u S.positive_u hqp
    (measurable_subtype_coe hB)
  rw [heq,←hVU,←hEV] at hPU
  rw [hPV,hPU]
  exact actual_normalized_energy_local_norms D hp hq S
    (D.isOpen.measurableSet.inter hB) inter_subset_left

end PlanarArxiv.Concentration
