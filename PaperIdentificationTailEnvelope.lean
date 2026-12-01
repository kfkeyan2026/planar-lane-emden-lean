import PaperIdentificationPotentialEnvelope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Spending a strict part of the decay exponent yields a quantitative
tail bound without an extra logarithm in the final estimate. -/
theorem decay_tail_exponent_gain {m γ R C : ℝ} (hγ : 0 ≤ γ)
    (hR : 1 ≤ R) (hC : 0 ≤ C) {g : Plane → ℝ}
    (hzero : ∀z, ‖z‖ < R → g z = 0)
    (hd : ∀z, |g z| ≤ C*(1+‖z‖)^(-m)) :
    ∀z, |g z| ≤ (C*R^(-γ))*(1+‖z‖)^(-(m-γ)) := by
  intro z
  have hx : 0 < (1:ℝ)+‖z‖ := by positivity
  by_cases hz : ‖z‖ < R
  · rw [hzero z hz,abs_zero]
    positivity
  · have hR0 : 0 < R := by linarith
    have hp : (1+‖z‖)^(-γ) ≤ R^(-γ) :=
      Real.rpow_le_rpow_of_nonpos hR0 (by linarith [le_of_not_gt hz]) (by linarith)
    calc
      |g z| ≤ C*(1+‖z‖)^(-m) := hd z
      _ = C*((1+‖z‖)^(-γ)*(1+‖z‖)^(-(m-γ))) := by
        rw [← Real.rpow_add hx]
        congr 2
        ring
      _ ≤ (C*R^(-γ))*(1+‖z‖)^(-(m-γ)) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx.le _)) hC

/-- A decaying source supported beyond R has a genuinely small global
centered potential, its logarithmic moment, and its gradient at zero.
The common constant precedes R and the source. -/
theorem centered_power_tail_small {m γ : ℝ} (hγ : 0 ≤ γ) (hm : 2 < m-γ) :
    ∃ K > 0, ∀ (R C : ℝ), 1 ≤ R → 0 ≤ C → ∀g:Plane→ℝ,
      AEStronglyMeasurable g volume →
      (∀z, ‖z‖ < R → g z = 0) →
      (∀z, |g z| ≤ C*(1+‖z‖)^(-m)) →
      Integrable g ∧
      Integrable (fun z => (1+|Real.log ‖z‖|)*|g z|) ∧
      (∫z,(1+|Real.log ‖z‖|)*|g z|) ≤ K*C*R^(-γ) ∧
      (∀y, |bridgePotential g y| ≤ K*C*R^(-γ)*ell y) ∧
      ‖bridgeGradient g‖ ≤ K*C*R^(-γ) := by
  obtain ⟨K,hK,hbound⟩ := power_envelope_potential_bound hm
  refine ⟨K,hK,?_⟩
  intro R C hR hC g hg hz hd
  have hA : 0 ≤ C*R^(-γ) := by positivity
  simpa only [mul_assoc] using hbound (C*R^(-γ)) g hA hg
    (Eventually.of_forall (decay_tail_exponent_gain hγ hR hC hz hd))

/-- Physical truncation R=r/δ converts the tail estimate to δ^γ with
a fixed constant depending only on the prescribed physical radius. -/
theorem centered_physical_tail_small {m γ r : ℝ} (hγ : 0 ≤ γ)
    (hm : 2 < m-γ) (hr : 0 < r) :
    ∃ K > 0, ∀ (δ C : ℝ), 0 < δ → δ ≤ r → 0 ≤ C → ∀g:Plane→ℝ,
      AEStronglyMeasurable g volume →
      (∀z, ‖z‖ < r/δ → g z = 0) →
      (∀z, |g z| ≤ C*(1+‖z‖)^(-m)) →
      Integrable g ∧
      Integrable (fun z => (1+|Real.log ‖z‖|)*|g z|) ∧
      (∫z,(1+|Real.log ‖z‖|)*|g z|) ≤ K*C*δ^γ ∧
      (∀y, |bridgePotential g y| ≤ K*C*δ^γ*ell y) ∧
      ‖bridgeGradient g‖ ≤ K*C*δ^γ := by
  obtain ⟨K,hK,hbound⟩ := centered_power_tail_small hγ hm
  refine ⟨K*r^(-γ),by positivity,?_⟩
  intro δ C hδ hδr hC g hg hz hd
  have hR : 1 ≤ r/δ := (le_div_iff₀ hδ).mpr (by simpa using hδr)
  have he : (r/δ)^(-γ)=r^(-γ)*δ^γ := by
    rw [Real.div_rpow hr.le hδ.le,Real.rpow_neg hδ.le,div_inv_eq_mul]
  simpa only [he,mul_assoc,mul_left_comm,mul_comm] using hbound (r/δ) C hR hC g hg hz hd

end PlanarArxiv.Multicore
