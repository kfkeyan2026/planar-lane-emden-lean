import LeastEnergyActualPositiveQuotient
import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarPDE.LeastEnergy

/-- A unit real Ls norm gives the literal unit power integral for every
nonnegative almost-everywhere representative, without a finite-measure
assumption and without assuming integral normalization. -/
theorem unit_lp_norm_power_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : ℝ} (hs : 0 < s)
    (u : Lp ℝ (ENNReal.ofReal s) μ) (hnorm : ‖u‖ = 1)
    {U : X → ℝ} (hU : U =ᵐ[μ] u) (hUn : ∀ᵐ x ∂μ, 0 ≤ U x) :
    (∫ x, (U x)^s ∂μ) = 1 := by
  have hUm : AEStronglyMeasurable U μ := (Lp.memLp u).aestronglyMeasurable.congr hU.symm
  have he := Actual.positive_power_realLpNorm (a := 1) hs hUm hUn
  simp only [Real.rpow_one,one_mul] at he
  have hroot : (∫ x, (U x)^s ∂μ)^(1/s) = 1 := by
    rw [← he, eLpNorm_congr_ae hU, ← Lp.norm_def]
    exact hnorm
  have hn : 0 ≤ ∫ x, (U x)^s ∂μ :=
    integral_nonneg_of_ae (hUn.mono (fun x hx => Real.rpow_nonneg hx s))
  have hp := congrArg (fun t : ℝ => t^s) hroot
  rw [← Real.rpow_mul hn,one_div_mul_cancel hs.ne',Real.rpow_one,Real.one_rpow] at hp
  exact hp

/-- A continuous representative on an open set is pointwise nonnegative
when it is nonnegative almost everywhere for a measure positive on open
sets. Equality with its positive part is upgraded on the actual open set. -/
theorem continuousOn_nonneg_of_ae_nonneg {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) {U : X → ℝ} (hU : ContinuousOn U Ω)
    (hUn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ U x) :
    ∀ x ∈ Ω, 0 ≤ U x := by
  have he : (fun x => max (U x) 0) =ᵐ[μ.restrict Ω] U :=
    hUn.mono (fun x hx => max_eq_left hx)
  have hmax : ContinuousOn (fun x => max (U x) 0) Ω :=
    fun x hx => Filter.Tendsto.max (hU x hx) tendsto_const_nhds
  have hpoint := Measure.eqOn_open_of_ae_eq he hΩ hmax hU
  intro x hx
  exact (le_max_right (U x) 0).trans_eq (hpoint hx)

end PlanarPDE.LeastEnergy
