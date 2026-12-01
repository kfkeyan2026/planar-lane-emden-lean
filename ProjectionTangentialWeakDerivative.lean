import ProjectionDifferenceWeakLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Zero extension commutes with a true domain-preserving difference.
No zero-trace condition on the differentiated function is required. -/
theorem differenceQuotient_indicator {Ω : Set E} (i : Fin d) (h : ℝ)
    (hΩv : ∀ x : E, x+h • EuclideanSpace.single i 1 ∈ Ω ↔ x ∈ Ω)
    (w : E → ℝ) :
    differenceQuotient i h (Ω.indicator w) = Ω.indicator (differenceQuotient i h w) := by
  funext x
  by_cases hx : x ∈ Ω
  · have hxt := (hΩv x).mpr hx
    simp only [differenceQuotient,Set.indicator_of_mem hx,Set.indicator_of_mem hxt]
  · have hxt : x+h • EuclideanSpace.single i 1 ∉ Ω := fun ht => hx ((hΩv x).mp ht)
    simp only [differenceQuotient,Set.indicator_of_notMem hx,Set.indicator_of_notMem hxt,
      sub_self,zero_div]

/-- A uniform tangential difference estimate constructs the actual weak
partial derivative by the Riesz theorem after zero extension. This is a
conditional analytic tool; the PDE must still supply the estimate. -/
theorem weakPartialDeriv_of_invariant_difference_bound {Ω : Set E}
    (hΩ : IsOpen Ω) (i : Fin d)
    (hΩv : ∀ h : ℝ, ∀ x : E, x+h • EuclideanSpace.single i 1 ∈ Ω ↔ x ∈ Ω)
    {w : E → ℝ} (hw : MemLp w 2 (volume.restrict Ω))
    {M h₀ : ℝ} (hM : 0 ≤ M) (hh₀ : 0 < h₀)
    (hbound : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (differenceQuotient i h w) 2 (volume.restrict Ω) ≤ ENNReal.ofReal M) :
    ∃ g : E → ℝ, MemLp g 2 (volume.restrict Ω) ∧
      DeGiorgi.HasWeakPartialDeriv i g w Ω ∧
      eLpNorm g 2 (volume.restrict Ω) ≤ ENNReal.ofReal M := by
  have hw₀ : MemLp (Ω.indicator w) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hw
  have hb : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (differenceQuotient i h (Ω.indicator w)) 2 volume ≤ ENNReal.ofReal M := by
    intro h hh hhh
    rw [differenceQuotient_indicator i h (hΩv h),eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet]
    exact hbound h hh hhh
  obtain ⟨g,hg,hder,hgM⟩ :=
    RieszReconstruction.hasWeakPartialDeriv_of_differenceQuotient_uniform_bound_univ hw₀ i hM hh₀ hb
  have hlocal := hder.restrict hΩ (subset_univ Ω)
  refine ⟨g,hg.restrict Ω,?_,(eLpNorm_restrict_le _ _ _ _).trans hgM⟩
  intro φ hφ hφc hφs
  have he : (∫ x in Ω, w x*(fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      ∫ x in Ω, Ω.indicator w x*(fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [Set.indicator_of_mem hx]
  exact he.trans (hlocal φ hφ hφc hφs)

theorem halfPlane_tangential_weakDerivative_of_difference_bound
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : MemLp w 2 (volume.restrict UpperHalfPlane))
    {M h₀ : ℝ} (hM : 0 ≤ M) (hh₀ : 0 < h₀)
    (hbound : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (differenceQuotient 0 h w) 2 (volume.restrict UpperHalfPlane) ≤ ENNReal.ofReal M) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, MemLp g 2 (volume.restrict UpperHalfPlane) ∧
      DeGiorgi.HasWeakPartialDeriv 0 g w UpperHalfPlane ∧
      eLpNorm g 2 (volume.restrict UpperHalfPlane) ≤ ENNReal.ofReal M := by
  apply weakPartialDeriv_of_invariant_difference_bound
    (isOpen_lt continuous_const (by fun_prop)) 0 _ hw hM hh₀ hbound
  intro h x
  simp

end RadialPower.ProjectionBoundaryRegularity

#print axioms RadialPower.ProjectionBoundaryRegularity.differenceQuotient_indicator
#print axioms RadialPower.ProjectionBoundaryRegularity.weakPartialDeriv_of_invariant_difference_bound
#print axioms RadialPower.ProjectionBoundaryRegularity.halfPlane_tangential_weakDerivative_of_difference_bound
