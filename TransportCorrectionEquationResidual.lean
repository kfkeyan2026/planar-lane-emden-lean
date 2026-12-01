import TransportCorrectionEquationCalculus
import CorrectionBCFMovingEvaluation
import NonlinearBCFAugmentedDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open Residual ProjectedLinear NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bcf_closed_fixed_hasDerivAt {Ω : Set E}
    {F : ℝ → closure Ω →ᵇ ℝ} {D : closure Ω →ᵇ ℝ} {t₀ : ℝ}
    (hF : HasDerivAt F D t₀) {x : E} (hx : x∈closure Ω) :
    HasDerivAt (fun t => closedDatumExtension (F t) x) (closedDatumExtension D x) t₀ := by
  have hh := (BoundedContinuousFunction.evalCLM ℝ (⟨x,hx⟩ : closure Ω)).hasFDerivAt.comp_hasDerivAt t₀ hF
  simpa only [closedDatumExtension_apply _ x hx,Function.comp_def,
    BoundedContinuousFunction.evalCLM_apply] using hh

/-- The ordinary derivative of the actual raw source is expressed using
the derivative of the literal residual. Only the raw-source/background
derivatives are inputs; the residual derivative is constructed. -/
theorem bcf_raw_source_residual_derivative {Ω : Set E} {p : ℝ} (hp : 1 < p)
    (S B : ℝ → closure Ω →ᵇ ℝ) (DS DB : closure Ω →ᵇ ℝ)
    (hS : HasDerivAt S DS 0) (hB : HasDerivAt B DB 0)
    (R : ℝ → E → ℝ)
    (hidentity : ∀ᶠt in 𝓝 (0:ℝ),∀x∈Ω,
      R t x=closedDatumExtension (S t) x-(max (closedDatumExtension (B t) x) 0)^p)
    {x : E} (hx : x∈Ω) (hB0 : 0 ≤ closedDatumExtension (B 0) x) :
    HasDerivAt (fun t => R t x)
      (closedDatumExtension DS x-p*(closedDatumExtension (B 0) x)^(p-1)*closedDatumExtension DB x) 0 ∧
      closedDatumExtension DS x=deriv (fun t => R t x) 0+
        p*(closedDatumExtension (B 0) x)^(p-1)*closedDatumExtension DB x := by
  exact raw_source_residual_curve_derivative hp (bcf_closed_fixed_hasDerivAt hS (subset_closure hx))
    (bcf_closed_fixed_hasDerivAt hB (subset_closure hx)) hB0 (hidentity.mono (fun _ ht => ht x hx))

/-- A true BCF residual derivative follows from the raw source and power
composition. This derivative can therefore be evaluated along any moving
space curve using the already proved uniform moving-evaluation theorem. -/
theorem bcf_raw_residual_hasDerivAt {Ω : Set E} [CompactSpace (closure Ω)]
    {p : ℝ} (hp : 1 < p) (S B : ℝ → closure Ω →ᵇ ℝ)
    (DS DB : closure Ω →ᵇ ℝ) (hS : HasDerivAt S DS 0) (hB : HasDerivAt B DB 0) :
    HasDerivAt (fun t => S t-bcfPositivePower p hp (B t))
      (DS-bcfPowerCoefficient p hp (B 0)*DB) 0 := by
  have hpow : HasDerivAt (fun t => bcfPositivePower p hp (B t))
      (bcfPowerCoefficient p hp (B 0)*DB) 0 := by
    convert! (hasFDerivAt_bcfComposition (fun t:ℝ => (max t 0)^p)
      (max_rpow_contDiff_one hp) (B 0)).comp_hasDerivAt 0 hB using 1
  exact hS.sub hpow

theorem bcf_raw_residual_moving_hasDerivAt {Ω : Set E} [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 < p)
    (S B : ℝ → closure Ω →ᵇ ℝ) (DS DB : closure Ω →ᵇ ℝ)
    (hS : HasDerivAt S DS 0) (hB : HasDerivAt B DB 0)
    (hR : ContDiffOn ℝ 1 (closedDatumExtension (S 0-bcfPositivePower p hp (B 0))) (closure Ω))
    (X : ℝ → E) (v : E) (hX : HasDerivAt X v 0) (hx : X 0∈Ω) :
    HasDerivAt (fun t => closedDatumExtension (S t-bcfPositivePower p hp (B t)) (X t))
      (closedDatumExtension (DS-bcfPowerCoefficient p hp (B 0)*DB) (X 0)+
        fderivWithin ℝ (closedDatumExtension (S 0-bcfPositivePower p hp (B 0)))
          (closure Ω) (X 0) v) 0 :=
  bcf_family_moving_hasDerivAt hΩ _ _ (bcf_raw_residual_hasDerivAt hp S B DS DB hS hB)
    hR X v hX hx

end RadialPower.TransportCorrection
