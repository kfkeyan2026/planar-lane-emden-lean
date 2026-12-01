import ProjectionDifferenceForcing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators

namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Genuine uniform tangential energy bound derived from the weak equation.
The constant consists only of the actual Sobolev norms of the data and the
coefficient ellipticity/Lipschitz constants, and is independent of the step. -/
theorem weak_equation_uniform_difference_gradient_bound {Ω : Set E} (hΩ : IsOpen Ω)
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
    (hΩa : ∀ h : ℝ, ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω) :
    ∀ h : ℝ, h ≠ 0 →
      l2Size Ω (fieldDifference (h • EuclideanSpace.single i 1) h w.weakGrad) ≤
        ((∑ j, l2Size univ (fun x => (wF j).weakGrad x i)) +
          (K : ℝ)*l2Size Ω w.weakGrad + l2Size Ω g)/lam := by
  intro h hh
  have hF : MemLp F 2 (volume.restrict Ω) := by
    apply MemLp.of_eval_piLp
    intro j
    have hj : MemLp (fun x => F x j) 2 volume := by
      simpa only [Measure.restrict_univ] using (wF j).memLp
    exact hj.restrict Ω
  have hb := weak_equation_difference_gradient_bound hΩ hA hM hlam hell hu w
    hF hg heq i hh (hΩa h)
  have hf := compact_sobolev_forcing_difference_bound (Ω := Ω) hc wF i hh
  exact hb.trans ((div_le_div_iff_of_pos_right hlam).mpr (by linarith))

/-- The half-plane endpoint has a single actual finite constant before all
nonzero tangential steps. This is a differentiated-PDE estimate, not an assumed
uniform quotient bound. -/
theorem halfPlane_weak_equation_uniform_difference_gradient_bound
    {A : (EuclideanSpace ℝ (Fin 2)) →
      ((EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)))}
    {K : ℝ≥0} (hA : LipschitzWith K A) {M lam : ℝ}
    (hM : ∀ x, ‖A x‖ ≤ M) (hlam : 0 < lam)
    (hell : ∀ x∈UpperHalfPlane, ∀ v, lam*‖v‖^2 ≤ ⟪A x v,v⟫_ℝ)
    {u : (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hu : DeGiorgi.MemH01 u UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
    {F : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))}
    {g : (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hc : ∀ j : Fin 2, HasCompactSupport (fun x => F x j))
    (wF : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => F x j) univ)
    (hg : MemLp g 2 (volume.restrict UpperHalfPlane))
    (heq : ∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
      (∫ x in UpperHalfPlane, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        (∫ x in UpperHalfPlane, ⟪F x,wφ.weakGrad x⟫_ℝ) +
          ∫ x in UpperHalfPlane, g x*φ x) :
    ∃ C ≥ 0, ∀ h : ℝ, h ≠ 0 →
      l2Size UpperHalfPlane (fieldDifference (h • EuclideanSpace.single 0 1) h w.weakGrad) ≤ C := by
  refine ⟨((∑ j, l2Size univ (fun x => (wF j).weakGrad x 0)) +
    (K : ℝ)*l2Size UpperHalfPlane w.weakGrad + l2Size UpperHalfPlane g)/lam, ?_, ?_⟩
  · apply div_nonneg _ hlam.le
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => l2Size_nonneg _ _)
      (mul_nonneg K.coe_nonneg (l2Size_nonneg _ _))) (l2Size_nonneg _ _)
  · apply weak_equation_uniform_difference_gradient_bound
      (isOpen_lt continuous_const (by fun_prop)) hA hM hlam hell hu w hc wF hg heq 0
    intro h x
    simp

/-- For a scalar Poisson right-hand side, the uniform differentiated energy
bound needs only its actual L2 norm; no differentiated forcing is required. -/
theorem poisson_uniform_difference_gradient_bound {Ω : Set E} (hΩ : IsOpen Ω)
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
    (hΩa : ∀ h : ℝ, ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω) :
    ∀ h : ℝ, h ≠ 0 →
      l2Size Ω (fieldDifference (h • EuclideanSpace.single i 1) h w.weakGrad) ≤
        ((K : ℝ)*l2Size Ω w.weakGrad + l2Size Ω g)/lam := by
  intro h hh
  have hweak : ∀ (φ : E → ℝ), DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        (∫ x in Ω, ⟪(0 : E),wφ.weakGrad x⟫_ℝ) + ∫ x in Ω, g x*φ x := by
    intro φ hφ wφ
    simpa only [inner_zero_left, integral_zero, zero_add] using heq φ hφ wφ
  have hb := weak_equation_difference_gradient_bound hΩ hA hM hlam hell hu w
    (by simp : MemLp (fun _ : E => (0 : E)) 2 (volume.restrict Ω)) hg hweak i hh (hΩa h)
  have hz : fieldDifference (h • EuclideanSpace.single i 1) h (fun _ : E => (0 : E)) =
      (fun _ : E => (0 : E)) := by
    funext x
    change h⁻¹ • ((0 : E) - 0) = 0
    simp
  rw [hz] at hb
  simpa only [l2Size, eLpNorm_zero', ENNReal.toReal_zero, zero_add] using hb

end RadialPower.ProjectionBoundaryRegularity
