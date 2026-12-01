import MatchingShiftedSmallness
import MatchingAmplitudeRatios

set_option autoImplicit false
noncomputable section
open Set
namespace RadialPower.Geometric
open Matching ProjectionCell

/-- Common bounds for the actual shifted masses and both actual amplitude
ratios. No boundedness of these physical coefficients is assumed. -/
theorem uniform_geometric_coefficients {k₀ k₁ m l u E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hE : 0 ≤ E) :
    ∃ P D W : ℝ, 0 < P ∧ 0 < D ∧ 0 < W ∧
      ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
        1 < p ∧ 1 < κ*p ∧
        (∀ t : ℝ, |t| ≤ E →
          |(shiftedCoefficient p κ t).1.1| ≤ D ∧
          |(shiftedCoefficient p κ t).1.2| ≤ D) ∧
        (∀ L ell₁ ell₂ : ℝ, |ell₁| ≤ E → |ell₂| ≤ E →
          |amplitudeU p (κ*p) (L+ell₂)/amplitudeU p (κ*p) (L+ell₁)| ≤ W ∧
          |amplitudeV p (κ*p) (L+ell₂)/amplitudeV p (κ*p) (L+ell₁)| ≤ W) := by
  obtain ⟨P₁,D,hP₁,hD,hcoef⟩ :=
    Matching.ExpansionParameterInterval.uniform_shifted_coefficient_smallness hJ hk₀ hk hE
  obtain ⟨P₂,W,hP₂,hW,hratio⟩ := actual_amplitude_ratios_uniform_C1 hk₀ hk hE
  refine ⟨max P₁ P₂,D,W+1,hP₁.trans_le (le_max_left _ _),hD,by positivity,?_⟩
  intro p κ hp hκ
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hp
  have hp₂ : P₂ ≤ p := (le_max_right _ _).trans hp
  have hbase := hcoef p κ 0 hp₁ hκ (by simpa using hE)
  refine ⟨hbase.1,hbase.2.1,?_,?_⟩
  · intro t ht
    have htcoef := hcoef p κ t hp₁ hκ ht
    have hn : ‖shiftedCoefficient p κ t‖ ≤ D := by
      linarith [htcoef.2.2.2.2, norm_nonneg (deriv (shiftedCoefficient p κ) t)]
    have hfst := (norm_fst_le (shiftedCoefficient p κ t)).trans hn
    exact ⟨by simpa only [Real.norm_eq_abs] using
      (norm_fst_le (shiftedCoefficient p κ t).1).trans hfst,
      by simpa only [Real.norm_eq_abs] using
      (norm_snd_le (shiftedCoefficient p κ t).1).trans hfst⟩
  · intro L ell₁ ell₂ h₁ h₂
    have hr := hratio p κ L ell₁ ell₂ hp₂ hκ h₁ h₂
    have hf : W/p ≤ W := div_le_self hW.le hbase.1.le
    constructor
    · have hh := abs_add_le
        (amplitudeU p (κ*p) (L+ell₂)/amplitudeU p (κ*p) (L+ell₁)-1) 1
      simp only [sub_add_cancel,abs_one] at hh
      linarith [hr.1]
    · have hh := abs_add_le
        (amplitudeV p (κ*p) (L+ell₂)/amplitudeV p (κ*p) (L+ell₁)-1) 1
      simp only [sub_add_cancel,abs_one] at hh
      linarith [hr.2.1]

end RadialPower.Geometric
