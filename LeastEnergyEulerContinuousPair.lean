import LeastEnergyGreenContinuousPoisson
import LeastEnergyUnitIntegral
import PDEEnergyDensityBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarPDE.LeastEnergy
open GreenQuotient RadialPower.ProjectedLinear RadialPower.ProjectionWeak
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual Lp Euler identity supplies bounded continuous representatives
and both all-H01 equations. Boundedness of the original minimizing source
is a consequence of the identity, not an extra premise. -/
theorem euler_identity_supplies_continuous_weak_pair
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D p q S : ℝ}
    [Fact (1 ≤ ENNReal.ofReal ((p+1)/p))] [Fact (1 ≤ ENNReal.ofReal (q+1))]
    [Fact (1 ≤ ENNReal.ofReal ((q+1)/q))] [Fact (1 ≤ ENNReal.ofReal (p+1))]
    (hD : 0 < D) (hp : 2 ≤ p) (hq : 2 ≤ q) (_hS : 0 < S)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ Ω, ‖x-y‖ < D)
    (f : Lp ℝ (ENNReal.ofReal ((p+1)/p)) (volume.restrict Ω))
    (g : Lp ℝ (ENNReal.ofReal ((q+1)/q)) (volume.restrict Ω))
    (hfn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x)
    (hun : ∀ᵐ x ∂volume.restrict Ω,
      0 ≤ greenLpOperator hΩ hb hg (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1)) f x)
    (hnorm : ‖greenLpOperator hΩ hb hg (ENNReal.ofReal ((p+1)/p))
      (ENNReal.ofReal (q+1)) f‖ = 1)
    (hgpow : (g : E → ℝ) =ᵐ[volume.restrict Ω] fun x =>
      (greenLpOperator hΩ hb hg (ENNReal.ofReal ((p+1)/p)) (ENNReal.ofReal (q+1)) f x)^q)
    (heuler : (fun x => (f x)^(1/p)) =ᵐ[volume.restrict Ω] fun x =>
      S^((p+1)/p) * greenLpOperator hΩ hb hg (ENNReal.ofReal ((q+1)/q))
        (ENNReal.ofReal (p+1)) g x) :
    ∃ U V : E → ℝ,
      ContinuousOn U (closure Ω) ∧ ContinuousOn V (closure Ω) ∧
      (∀ x ∈ Ω, 0 ≤ U x) ∧ (∀ x ∈ Ω, 0 ≤ V x) ∧
      IsH01Poisson Ω (fun x => (V x)^p) U ∧
      IsH01Poisson Ω (fun x => S^((p+1)/p)*(U x)^q) V ∧
      (∫ x in Ω, (U x)^(q+1)) = 1 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr : 1 < (p+1)/p := (lt_div_iff₀ hp0).mpr (by linarith)
  have hr2 : (p+1)/p ≤ 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have ht : 1 < (q+1)/q := (lt_div_iff₀ hq0).mpr (by linarith)
  have ht2 : (q+1)/q ≤ 2 := (div_le_iff₀ hq0).mpr (by linarith)
  let U := continuousGreenRep hΩ hb hg (ENNReal.ofReal ((p+1)/p)) f
  let W := continuousGreenRep hΩ hb hg (ENNReal.ofReal ((q+1)/q)) g
  let V : E →ᵇ ℝ := S^((p+1)/p) • W
  have hUe : (greenLpOperator hΩ hb hg (ENNReal.ofReal ((p+1)/p))
      (ENNReal.ofReal (q+1)) f : E → ℝ) =ᵐ[volume.restrict Ω] U :=
    continuousGreenRep_coeFn hΩ hb hg _ hD hr hr2 hdiam f
  have hWe : (greenLpOperator hΩ hb hg (ENNReal.ofReal ((q+1)/q))
      (ENNReal.ofReal (p+1)) g : E → ℝ) =ᵐ[volume.restrict Ω] W :=
    continuousGreenRep_coeFn hΩ hb hg _ hD ht ht2 hdiam g
  have hVe : (fun x => (f x)^(1/p)) =ᵐ[volume.restrict Ω] V := by
    filter_upwards [heuler,hWe] with x hx hy
    change (f x)^(1/p) = S^((p+1)/p)*W x
    rw [hx,hy]
  have hUn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ U x := by
    filter_upwards [hun,hUe] with x hx he
    exact he ▸ hx
  have hVn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ V x := by
    filter_upwards [hfn,hVe] with x hx he
    exact he ▸ Real.rpow_nonneg hx _
  have hgU : (g : E → ℝ) =ᵐ[volume.restrict Ω] fun x => (U x)^q := by
    filter_upwards [hgpow,hUe] with x hx he
    rw [hx,he]
  have hfV : (f : E → ℝ) =ᵐ[volume.restrict Ω] fun x => (V x)^p := by
    filter_upwards [hfn,hVe] with x hx he
    rw [←he,←Real.rpow_mul hx,one_div_mul_cancel hp0.ne',Real.rpow_one]
  have hUm : MemLp (fun x => (U x)^q) ∞ (volume.restrict Ω) :=
    EnergyGrowth.bounded_power_source_memLp U.continuous.aestronglyMeasurable hUn
      (Eventually.of_forall U.apply_le_norm) hq0.le ∞
  have hVm : MemLp (fun x => (V x)^p) ∞ (volume.restrict Ω) :=
    EnergyGrowth.bounded_power_source_memLp V.continuous.aestronglyMeasurable hVn
      (Eventually.of_forall V.apply_le_norm) hp0.le ∞
  have hPu := continuousGreenRep_isH01Poisson hΩ hb hg hD hr hr2 hdiam f hVm hfV
  have hPW := continuousGreenRep_isH01Poisson hΩ hb hg hD ht ht2 hdiam g hUm hgU
  have hPV : IsH01Poisson Ω (fun x => S^((p+1)/p)*(U x)^q) V :=
    isH01Poisson_smul hΩ hPW (S^((p+1)/p))
  refine ⟨U,V,U.continuous.continuousOn,V.continuous.continuousOn,
    continuousOn_nonneg_of_ae_nonneg hΩ U.continuous.continuousOn hUn,
    continuousOn_nonneg_of_ae_nonneg hΩ V.continuous.continuousOn hVn,
    hPu,hPV,?_⟩
  exact unit_lp_norm_power_integral (by linarith : 0 < q+1) _ hnorm hUe.symm hUn

end PlanarPDE.LeastEnergy
