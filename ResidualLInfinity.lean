import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.Residual

open MeasureTheory Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem linfty_bounds
    (f : Plane → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ b) :
    eLpNorm f ∞ volume ≤ ENNReal.ofReal b ∧
      eLpNorm f ∞ volume < ∞ ∧
      (eLpNorm f ∞ volume).toReal ≤ b := by
  have hae : ∀ᵐ x ∂volume, ‖f x‖ ≤ b :=
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
      exact (hf x).2
  have hbound : eLpNorm f ∞ volume ≤ ENNReal.ofReal b := by
    simpa using
      (eLpNorm_le_of_ae_bound (p := ∞) (μ := volume) hae)
  have hfinite : eLpNorm f ∞ volume < ∞ :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  have hreal : (eLpNorm f ∞ volume).toReal ≤ b := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    simpa only [ENNReal.toReal_ofReal hb] using h
  exact ⟨hbound, hfinite, hreal⟩

theorem uniform_linfty_smallness
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ Q : ℝ, 0 < Q ∧
      ∀ (p : ℝ), Q ≤ p →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (M : ℝ) (f : Plane → ℝ),
        (∀ x, 0 ≤ f x ∧
          f x ≤ epsilon ^ M * Real.exp (-p)) →
        eLpNorm f ∞ volume < ∞ ∧
          (eLpNorm f ∞ volume).toReal / epsilon ^ M ≤ τ := by
  refine ⟨max 1 (-Real.log τ),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro p hp epsilon hepsilon M f hf
  have hpower : 0 < epsilon ^ M :=
    Real.rpow_pos_of_pos hepsilon M
  have hb : 0 ≤ epsilon ^ M * Real.exp (-p) :=
    le_of_lt (mul_pos hpower (Real.exp_pos _))
  obtain ⟨_, hfinite, hreal⟩ :=
    linfty_bounds f (epsilon ^ M * Real.exp (-p)) hb hf
  have hlog : -Real.log τ ≤ p :=
    le_trans (le_max_right _ _) hp
  have hexp : Real.exp (-p) ≤ τ := by
    calc
      Real.exp (-p) ≤ Real.exp (Real.log τ) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = τ := Real.exp_log hτ
  refine ⟨hfinite, (div_le_iff₀ hpower).mpr ?_⟩
  calc
    (eLpNorm f ∞ volume).toReal
        ≤ epsilon ^ M * Real.exp (-p) := hreal
    _ ≤ epsilon ^ M * τ :=
      mul_le_mul_of_nonneg_left hexp (le_of_lt hpower)
    _ = τ * epsilon ^ M := mul_comm _ _

end RadialPower.Residual
