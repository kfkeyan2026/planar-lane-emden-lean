import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Rescaling
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionSpatial

/-- Exact scaling of actual iterated derivatives by a nonzero dilation.
No global regularity assumption is required. -/
theorem iteratedDeriv_comp_div_exact (f : ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (n : ℕ) (r : ℝ) :
    iteratedDeriv n (fun t => f (t/δ)) r =
      (δ⁻¹)^n * iteratedDeriv n f (r/δ) := by
  have h := DifferentialGeometry.Analysis.iteratedFDeriv_smul_comp_smul_of_ne_zero
    f δ⁻¹ 1 (inv_ne_zero hδ) one_ne_zero n r
  have hh := congrArg (fun F : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ) ℝ =>
    F (fun _ => 1)) h
  simpa only [one_smul,one_mul,mul_one,smul_apply,smul_eq_mul,
    ←iteratedDeriv_eq_iteratedFDeriv,div_eq_mul_inv,mul_comm] using hh

theorem dilation_decay_factor {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (m : ℝ) (n : ℕ) :
    (δ⁻¹)^n * (r/δ)^(2-m-(n : ℝ)) =
      δ^(m-2)*r^(2-m-(n : ℝ)) := by
  have hpow : (δ⁻¹)^n = δ^(-(n : ℝ)) := by
    rw [Real.rpow_neg hδ.le,Real.rpow_natCast,inv_pow]
  have hdiv : (r/δ)^(2-m-(n : ℝ)) =
      r^(2-m-(n : ℝ))*δ^(-(2-m-(n : ℝ))) := by
    rw [Real.div_rpow hr.le hδ.le,Real.rpow_neg hδ.le,div_eq_mul_inv]
  rw [hpow,hdiv]
  calc
    _ = (δ^(-(n : ℝ))*δ^(-(2-m-(n : ℝ))))*r^(2-m-(n : ℝ)) := by ring
    _ = δ^(-(n : ℝ)+(-(2-m-(n : ℝ))))*r^(2-m-(n : ℝ)) := by
      rw [Real.rpow_add hδ]
    _ = δ^(m-2)*r^(2-m-(n : ℝ)) := by congr 2; ring

/-- The n-th decay bound retains the exact inverse-scale factor, which
cancels the n-dependent power of delta. -/
theorem iteratedDeriv_comp_div_decay {f : ℝ → ℝ} {δ r C m : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (n : ℕ)
    (hf : |iteratedDeriv n f (r/δ)| ≤ C*(r/δ)^(2-m-(n : ℝ))) :
    |iteratedDeriv n (fun t => f (t/δ)) r| ≤
      C*δ^(m-2)*r^(2-m-(n : ℝ)) := by
  rw [iteratedDeriv_comp_div_exact f hδ.ne',abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) n)]
  calc
    _ ≤ (δ⁻¹)^n*(C*(r/δ)^(2-m-(n : ℝ))) :=
      mul_le_mul_of_nonneg_left hf (pow_nonneg (inv_nonneg.mpr hδ.le) n)
    _ = C*((δ⁻¹)^n*(r/δ)^(2-m-(n : ℝ))) := by ring
    _ = C*(δ^(m-2)*r^(2-m-(n : ℝ))) := by rw [dilation_decay_factor hδ hr]
    _ = C*δ^(m-2)*r^(2-m-(n : ℝ)) := by ring

/-- Local regularity at the scaled point is sufficient for both the true
local smoothness and all of the derivative bounds at the original point. -/
theorem local_scalar_rescaling (N : ℕ) {f : ℝ → ℝ} {δ r C m : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hf : ContDiffAt ℝ N f (r/δ))
    (hb : ∀ n : ℕ, n ≤ N →
      |iteratedDeriv n f (r/δ)| ≤ C*(r/δ)^(2-m-(n : ℝ))) :
    ContDiffAt ℝ N (fun t => f (t/δ)) r ∧
    ∀ n : ℕ, n ≤ N → |iteratedDeriv n (fun t => f (t/δ)) r| ≤
      C*δ^(m-2)*r^(2-m-(n : ℝ)) := by
  refine ⟨hf.comp r (contDiffAt_id.div_const δ),?_⟩
  intro n hn
  exact iteratedDeriv_comp_div_decay hδ hr n (hb n hn)

theorem local_scalar_rescaling_three {f : ℝ → ℝ} {δ r C m : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hf : ContDiffAt ℝ 3 f (r/δ))
    (hb : ∀ n : ℕ, n ≤ 3 →
      |iteratedDeriv n f (r/δ)| ≤ C*(r/δ)^(2-m-(n : ℝ))) :
    ContDiffAt ℝ 3 (fun t => f (t/δ)) r ∧
    ∀ n : ℕ, n ≤ 3 → |iteratedDeriv n (fun t => f (t/δ)) r| ≤
      C*δ^(m-2)*r^(2-m-(n : ℝ)) :=
  local_scalar_rescaling 3 hδ hr hf hb

/-- The same genuine estimates in operator norm, ready for composition
with the spatial distance map. -/
theorem local_scalar_rescaling_frechet_jets (N : ℕ) {f : ℝ → ℝ} {δ r C m : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hf : ContDiffAt ℝ N f (r/δ))
    (hb : ∀ n : ℕ, n ≤ N →
      |iteratedDeriv n f (r/δ)| ≤ C*(r/δ)^(2-m-(n : ℝ))) :
    ContDiffAt ℝ N (fun t => f (t/δ)) r ∧
    ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n (fun t => f (t/δ)) r‖ ≤
      C*δ^(m-2)*r^(2-m-(n : ℝ)) := by
  obtain ⟨hc,hjets⟩ := local_scalar_rescaling N hδ hr hf hb
  refine ⟨hc,?_⟩
  intro n hn
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using hjets n hn

end RadialPower.ProjectionSpatial

#print axioms RadialPower.ProjectionSpatial.iteratedDeriv_comp_div_exact
#print axioms RadialPower.ProjectionSpatial.dilation_decay_factor
#print axioms RadialPower.ProjectionSpatial.iteratedDeriv_comp_div_decay
#print axioms RadialPower.ProjectionSpatial.local_scalar_rescaling
#print axioms RadialPower.ProjectionSpatial.local_scalar_rescaling_three
#print axioms RadialPower.ProjectionSpatial.local_scalar_rescaling_frechet_jets
