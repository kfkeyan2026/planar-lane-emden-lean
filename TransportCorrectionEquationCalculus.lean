import TransportCorrectionCommutator
import NonlinearPhysicalSecondDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace RadialPower.TransportCorrection

open Residual Residual.Spatial
open Set Filter
open scoped Topology ContDiff BigOperators

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem correction_source_partial {ι : Type*} [Fintype ι]
    {p : ℝ} (hp : 1 < p) {B w R : E → ℝ}
    (Q : ι → E → ℝ) (c : ι → ℝ)
    {x : E} (hB : ContDiffAt ℝ 1 B x)
    (hw : ContDiffAt ℝ 1 w x)
    (hR : ContDiffAt ℝ 1 R x)
    (hQ : ∀ j, ContDiffAt ℝ 1 (Q j) x)
    (hB0 : 0 ≤ B x) (i : Fin 2) :
    classicalPartial
        (fun y =>
          -R y + ((max (B y + w y) 0) ^ p - (max (B y) 0) ^ p) +
            ∑ j, c j * Q j y) i x =
      (p * (max (B x + w x) 0) ^ (p - 1)) * classicalPartial w i x +
        ((p * (max (B x + w x) 0) ^ (p - 1)) -
          p * (B x) ^ (p - 1)) * classicalPartial B i x -
        classicalPartial R i x +
        ∑ j, c j * classicalPartial (Q j) i x := by
  classical
  have hB' : HasFDerivAt B (fderiv ℝ B x) x :=
    (hB.differentiableAt (by norm_num)).hasFDerivAt
  have hw' : HasFDerivAt w (fderiv ℝ w x) x :=
    (hw.differentiableAt (by norm_num)).hasFDerivAt
  have hR' : HasFDerivAt R (fderiv ℝ R x) x :=
    (hR.differentiableAt (by norm_num)).hasFDerivAt
  have hQ' (j : ι) : HasFDerivAt (Q j) (fderiv ℝ (Q j) x) x :=
    ((hQ j).differentiableAt (by norm_num)).hasFDerivAt
  have hsum (s : Finset ι) :
      HasFDerivAt
        (fun y => ∑ j ∈ s, c j * Q j y)
        (∑ j ∈ s, c j • fderiv ℝ (Q j) x) x := by
    induction s using Finset.induction_on with
    | empty =>
        simpa using (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)
    | @insert j s hj ih =>
        have ht := ((hQ' j).const_mul (c j)).add ih
        change HasFDerivAt
          (fun y => c j * Q j y + ∑ j ∈ s, c j * Q j y) _ x at ht
        simpa only [Finset.sum_insert hj] using ht
  have hpowBW :=
    (Residual.positive_part_power_hasDerivAt hp (B x + w x)).comp_hasFDerivAt
      x (hB'.add hw')
  have hpowB :=
    (Residual.positive_part_power_hasDerivAt hp (B x)).comp_hasFDerivAt
      x hB'
  have hsource :=
    (hR'.neg.add (hpowBW.sub hpowB)).add (hsum Finset.univ)
  have hfd := hsource.fderiv
  change
    fderiv ℝ
      (fun y =>
        -R y + ((max (B y + w y) 0) ^ p - (max (B y) 0) ^ p) +
          ∑ j, c j * Q j y) x = _ at hfd
  unfold classicalPartial
  rw [hfd]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, sum_apply,
    smul_eq_mul, max_eq_left hB0]
  ring

theorem raw_source_residual_curve_derivative {p t₀ dS dB : ℝ}
    (hp : 1 < p) {S B R : ℝ → ℝ}
    (hS : HasDerivAt S dS t₀) (hB : HasDerivAt B dB t₀)
    (hB0 : 0 ≤ B t₀)
    (hidentity : ∀ᶠ t in 𝓝 t₀, R t = S t - (max (B t) 0) ^ p) :
    HasDerivAt R (dS - p * (B t₀) ^ (p - 1) * dB) t₀ ∧
      dS = deriv R t₀ + p * (B t₀) ^ (p - 1) * dB := by
  have hpower :
      HasDerivAt (fun t => (max (B t) 0) ^ p)
        (p * (B t₀) ^ (p - 1) * dB) t₀ := by
    simpa only [Function.comp_def, max_eq_left hB0] using
      (Residual.positive_part_power_hasDerivAt hp (B t₀)).comp t₀ hB
  have hR :
      HasDerivAt R (dS - p * (B t₀) ^ (p - 1) * dB) t₀ := by
    apply (hS.sub hpower).congr_of_eventuallyEq
    exact hidentity
  refine ⟨hR, ?_⟩
  rw [hR.deriv]
  ring

theorem correction_transport_source_algebra
    (A aB dw dB dr K dQ spatialB spatialW spatialR spatialQ ζ : ℝ) :
    (A * (dw + dB) - (dr + aB * dB) + dQ) +
        ζ * (A * spatialW + (A - aB) * spatialB - spatialR + spatialQ) - K =
      A * (dw + ζ * spatialW) +
        (A - aB) * (dB + ζ * spatialB) -
        (dr + ζ * spatialR) - K + (dQ + ζ * spatialQ) := by
  ring

end RadialPower.TransportCorrection
