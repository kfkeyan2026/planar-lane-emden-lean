import ReversePohozaevAnnularTraces
import ReversePohozaevTraceLimit
import ReducedHarmonicStressFlux

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff BigOperators

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def actualCrossFlux (U V : Plane → ℝ) (ξ : Plane) (r : ℝ) : ℝ :=
  ∫ θ in -Real.pi..Real.pi, r^2 *
    (circleNormalDerivative U (physicalCircle ξ r θ) θ *
       circleNormalDerivative V (physicalCircle ξ r θ) θ -
     circleTangentDerivative U (physicalCircle ξ r θ) θ *
       circleTangentDerivative V (physicalCircle ξ r θ) θ)

private theorem actual_circle_traces_continuous
    {u : Plane → ℝ} {ξ : Plane} {r : ℝ}
    (hu : ∀ θ, ContDiffAt ℝ 1 u (physicalCircle ξ r θ)) :
    Continuous (fun θ => circleNormalDerivative u (physicalCircle ξ r θ) θ) ∧
    Continuous (fun θ => circleTangentDerivative u (physicalCircle ξ r θ) θ) := by
  have hg :
      Continuous (fun θ => DeGiorgi.smoothGradField u (physicalCircle ξ r θ)) := by
    simpa only [physicalCircle_eq_circle] using
      (smoothGradField_circle_continuous_of_circle
        (u := u) (ξ := ξ) (R := r)
        (by simpa only [physicalCircle_eq_circle] using hu))
  have hp (i : Fin 2) :
      Continuous (fun θ => coordinatePartial u i (physicalCircle ξ r θ)) := by
    have hpi := (EuclideanSpace.proj i).continuous.comp hg
    change Continuous
      (fun θ => DeGiorgi.smoothGradField u (physicalCircle ξ r θ) i) at hpi
    simpa only [smoothGradField_coordinate] using hpi
  constructor
  · exact ((hp 0).mul Real.continuous_cos).add
      ((hp 1).mul Real.continuous_sin)
  · exact ((hp 0).neg.mul Real.continuous_sin).add
      ((hp 1).mul Real.continuous_cos)

theorem annular_gradients_flux_limit {r : ℝ} (hr : 0 < r)
    (W Z : ℕ → Plane → ℝ) (ξ : ℕ → Plane) (U V : Plane → ℝ)
    (hW : ∀ n θ, ContDiffAt ℝ 1 (W n) (physicalCircle (ξ n) r θ))
    (hZ : ∀ n θ, ContDiffAt ℝ 1 (Z n) (physicalCircle (ξ n) r θ))
    (hU : ∀ θ, ContDiffAt ℝ 1 U (physicalCircle 0 r θ))
    (hV : ∀ θ, ContDiffAt ℝ 1 V (physicalCircle 0 r θ))
    (hgW : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Plane, r/2 ≤ ‖x‖ → ‖x‖ ≤ r →
      ‖DeGiorgi.smoothGradField (W n) (ξ n+x)-DeGiorgi.smoothGradField U x‖ < ε)
    (hgZ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Plane, r/2 ≤ ‖x‖ → ‖x‖ ≤ r →
      ‖DeGiorgi.smoothGradField (Z n) (ξ n+x)-DeGiorgi.smoothGradField V x‖ < ε) :
    Tendsto (fun n => actualCrossFlux (W n) (Z n) (ξ n) r) atTop
      (𝓝 (actualCrossFlux U V 0 r)) := by
  let F : ℕ → Fin 4 → ℝ → ℝ := fun n =>
    ![fun θ => circleNormalDerivative (W n) (physicalCircle (ξ n) r θ) θ,
      fun θ => circleNormalDerivative (Z n) (physicalCircle (ξ n) r θ) θ,
      fun θ => circleTangentDerivative (W n) (physicalCircle (ξ n) r θ) θ,
      fun θ => circleTangentDerivative (Z n) (physicalCircle (ξ n) r θ) θ]
  let f : Fin 4 → ℝ → ℝ :=
    ![fun θ => circleNormalDerivative U (physicalCircle 0 r θ) θ,
      fun θ => circleNormalDerivative V (physicalCircle 0 r θ) θ,
      fun θ => circleTangentDerivative U (physicalCircle 0 r θ) θ,
      fun θ => circleTangentDerivative V (physicalCircle 0 r θ) θ]
  have hcW := fun n => actual_circle_traces_continuous (hW n)
  have hcZ := fun n => actual_circle_traces_continuous (hZ n)
  have hcU := actual_circle_traces_continuous hU
  have hcV := actual_circle_traces_continuous hV
  have hc : ∀ n j, ContinuousOn (F n j) (Icc (-Real.pi) Real.pi) := by
    intro n j
    fin_cases j
    · simpa [F] using (hcW n).1.continuousOn
    · simpa [F] using (hcZ n).1.continuousOn
    · simpa [F] using (hcW n).2.continuousOn
    · simpa [F] using (hcZ n).2.continuousOn
  have hcf : ∀ j, ContinuousOn (f j) (Icc (-Real.pi) Real.pi) := by
    intro j
    fin_cases j
    · simpa [f] using hcU.1.continuousOn
    · simpa [f] using hcV.1.continuousOn
    · simpa [f] using hcU.2.continuousOn
    · simpa [f] using hcV.2.continuousOn
  have hb : ∀ j : Fin 4, ∃ B : ℝ,
      ∀ t ∈ Icc (-Real.pi) Real.pi, ‖f j t‖ ≤ B := by
    intro j
    exact isCompact_Icc.exists_bound_of_continuousOn (hcf j)
  choose B hB using hb
  let K : ℝ := (∑ j : Fin 4, |B j|) + 1
  have hsum : 0 ≤ ∑ j : Fin 4, |B j| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg (B j))
  have hK : 0 ≤ K := by
    dsimp [K]
    linarith
  have hbound : ∀ j t, t ∈ Icc (-Real.pi) Real.pi → |f j t| ≤ K := by
    intro j t ht
    have hbjt : |f j t| ≤ B j := by
      simpa only [Real.norm_eq_abs] using hB j t ht
    have hj : |B j| ≤ ∑ i : Fin 4, |B i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_univ j)
    have habs : B j ≤ |B j| := le_abs_self (B j)
    dsimp [K]
    linarith
  have htW := annular_gradient_implies_circle_traces hr W ξ U hgW
  have htZ := annular_gradient_implies_circle_traces hr Z ξ V hgZ
  have hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j t,
      t ∈ Icc (-Real.pi) Real.pi → |F n j t - f j t| < ε := by
    intro ε hε
    filter_upwards [htW ε hε, htZ ε hε] with n hnW hnZ
    intro j t _ht
    fin_cases j
    · simpa [F, f] using (hnW t).1
    · simpa [F, f] using (hnZ t).1
    · simpa [F, f] using (hnW t).2
    · simpa [F, f] using (hnZ t).2
  simpa [actualCrossFlux, F, f] using
    cross_flux_integral_limit r K hK F f hc hbound hlim

end RadialPower.ReversePohozaev
