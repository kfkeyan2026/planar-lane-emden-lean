import ProjectionUniformDifferenceEnergy
import ProjectionTangentialWeakDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators

namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem differenceQuotient_component_eLpNorm_le {Ω : Set E}
    (i j : Fin d) (h : ℝ) (G : E → E) :
    eLpNorm (differenceQuotient i h (fun x => G x j)) 2 (volume.restrict Ω) ≤
      eLpNorm (fieldDifference (h • EuclideanSpace.single i 1) h G) 2 (volume.restrict Ω) := by
  have he : differenceQuotient i h (fun x => G x j) =
      (fun x => fieldDifference (h • EuclideanSpace.single i 1) h G x j) := by
    funext x
    simp only [fieldDifference, differenceQuotient, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he]
  exact eLpNorm_mono (fun x => PiLp.norm_apply_le _ j)

/-- The weak PDE itself supplies the quotient bound, and Riesz reconstruction
then produces true tangential second weak derivatives of the original u.
No difference-quotient bound or second derivative is an input. -/
theorem poisson_tangential_second_weak_derivative {Ω : Set E} (hΩ : IsOpen Ω)
    {A : E → (E →L[ℝ] E)} {K : ℝ≥0} (hA : LipschitzWith K A)
    {M lam : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ x∈Ω, ∀ v : E, lam*‖v‖^2 ≤ ⟪A x v,v⟫_ℝ)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) {g : E → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω))
    (heq : ∀ (φ : E → ℝ), DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) = ∫ x in Ω, g x*φ x)
    (i : Fin d)
    (hΩa : ∀ h : ℝ, ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω)
    (j : Fin d) :
    ∃ G : E → ℝ, MemLp G 2 (volume.restrict Ω) ∧
      DeGiorgi.HasWeakPartialDeriv i G (fun x => w.weakGrad x j) Ω ∧
      eLpNorm G 2 (volume.restrict Ω) ≤
        ENNReal.ofReal (((K : ℝ)*l2Size Ω w.weakGrad + l2Size Ω g)/lam) := by
  have hC : 0 ≤ ((K : ℝ)*l2Size Ω w.weakGrad + l2Size Ω g)/lam :=
    div_nonneg (add_nonneg (mul_nonneg K.coe_nonneg (l2Size_nonneg _ _))
      (l2Size_nonneg _ _)) hlam.le
  apply weakPartialDeriv_of_invariant_difference_bound hΩ i hΩa
    (w.weakGrad_component_memLp j) hC (by norm_num : (0 : ℝ) < 1)
  intro h hh _
  have hDF := fieldDifference_memLp (hΩa h) w.weakGrad_memLp h
  have hb := poisson_uniform_difference_gradient_bound hΩ hA hM hlam hell hu w hg
    heq i hΩa h (abs_pos.mp hh)
  refine (differenceQuotient_component_eLpNorm_le i j h w.weakGrad).trans ?_
  exact (ENNReal.le_ofReal_iff_toReal_le hDF.eLpNorm_ne_top hC).mpr hb

/-- On the upper half-plane both tangential derivatives of the actual weak
gradient exist in L2 with one finite bound determined by the actual PDE data. -/
theorem halfPlane_poisson_tangential_second_weak_derivatives
    {A : (EuclideanSpace ℝ (Fin 2)) →
      ((EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)))}
    {K : ℝ≥0} (hA : LipschitzWith K A) {M lam : ℝ}
    (hM : ∀ x, ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ x∈UpperHalfPlane, ∀ v, lam*‖v‖^2 ≤ ⟪A x v,v⟫_ℝ)
    {u : (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hu : DeGiorgi.MemH01 u UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
    {g : (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hg : MemLp g 2 (volume.restrict UpperHalfPlane))
    (heq : ∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
      (∫ x in UpperHalfPlane, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) :
    ∃ C ≥ 0, ∀ j : Fin 2, ∃ G : (EuclideanSpace ℝ (Fin 2)) → ℝ,
      MemLp G 2 (volume.restrict UpperHalfPlane) ∧
      DeGiorgi.HasWeakPartialDeriv 0 G (fun x => w.weakGrad x j) UpperHalfPlane ∧
      eLpNorm G 2 (volume.restrict UpperHalfPlane) ≤ ENNReal.ofReal C := by
  refine ⟨((K : ℝ)*l2Size UpperHalfPlane w.weakGrad + l2Size UpperHalfPlane g)/lam, ?_, ?_⟩
  · exact div_nonneg (add_nonneg (mul_nonneg K.coe_nonneg (l2Size_nonneg _ _))
      (l2Size_nonneg _ _)) hlam.le
  · intro j
    apply poisson_tangential_second_weak_derivative
      (isOpen_lt continuous_const (by fun_prop)) hA hM hlam hell hu w hg heq 0 _ j
    intro h x
    simp

end RadialPower.ProjectionBoundaryRegularity
