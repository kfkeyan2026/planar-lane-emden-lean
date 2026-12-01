import ProjectionTangentialSecondDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators

namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual vector-forcing weak equation yields tangential second weak
derivatives. Its uniform quotient bound is proved from the PDE and the actual
global Sobolev derivatives of the compact forcing, rather than assumed. -/
theorem forcing_tangential_second_weak_derivative {Ω : Set E} (hΩ : IsOpen Ω)
    {A : E → (E →L[ℝ] E)} {K : ℝ≥0} (hA : LipschitzWith K A)
    {M lam : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ x∈Ω, ∀ v : E, lam*‖v‖^2 ≤ ⟪A x v,v⟫_ℝ)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) {F : E → E} {g : E → ℝ}
    (hc : ∀ j : Fin d, HasCompactSupport (fun x => F x j))
    (wF : ∀ j : Fin d, DeGiorgi.MemW1pWitness 2 (fun x => F x j) univ)
    (hg : MemLp g 2 (volume.restrict Ω))
    (heq : ∀ (φ : E → ℝ), DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        (∫ x in Ω, ⟪F x,wφ.weakGrad x⟫_ℝ) + ∫ x in Ω, g x*φ x)
    (i : Fin d)
    (hΩa : ∀ h : ℝ, ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω)
    (j : Fin d) :
    ∃ G : E → ℝ, MemLp G 2 (volume.restrict Ω) ∧
      DeGiorgi.HasWeakPartialDeriv i G (fun x => w.weakGrad x j) Ω ∧
      eLpNorm G 2 (volume.restrict Ω) ≤ ENNReal.ofReal
        (((∑ k, l2Size univ (fun x => (wF k).weakGrad x i)) +
          (K : ℝ)*l2Size Ω w.weakGrad + l2Size Ω g)/lam) := by
  have hC : 0 ≤ ((∑ k, l2Size univ (fun x => (wF k).weakGrad x i)) +
      (K : ℝ)*l2Size Ω w.weakGrad + l2Size Ω g)/lam := by
    apply div_nonneg _ hlam.le
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => l2Size_nonneg _ _)
      (mul_nonneg K.coe_nonneg (l2Size_nonneg _ _))) (l2Size_nonneg _ _)
  apply weakPartialDeriv_of_invariant_difference_bound hΩ i hΩa
    (w.weakGrad_component_memLp j) hC (by norm_num : (0 : ℝ) < 1)
  intro h hh _
  have hDF := fieldDifference_memLp (hΩa h) w.weakGrad_memLp h
  have hb := weak_equation_uniform_difference_gradient_bound hΩ hA hM hlam hell hu w
    hc wF hg heq i hΩa h (abs_pos.mp hh)
  refine (differenceQuotient_component_eLpNorm_le i j h w.weakGrad).trans ?_
  exact (ENNReal.le_ofReal_iff_toReal_le hDF.eLpNorm_ne_top hC).mpr hb

end RadialPower.ProjectionBoundaryRegularity
