import ProjectionTangentialGlobalDerivative
import ProjectionH01Closure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

def scalarDifferenceWitness {Ω : Set E} (i : Fin d) (h : ℝ)
    (hΩa : ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) :
    DeGiorgi.MemW1pWitness 2 (differenceQuotient i h u) Ω where
  memLp := memLp_differenceQuotient i h hΩa w.memLp
  weakGrad := fieldDifference (h • EuclideanSpace.single i 1) h w.weakGrad
  weakGrad_component_memLp j := by
    convert! memLp_differenceQuotient i h hΩa (w.weakGrad_component_memLp j) using 1
    funext x
    simp [fieldDifference,differenceQuotient,div_eq_mul_inv,mul_comm]
  isWeakGrad := by
    have hw := (differenceWitness hΩa w h).isWeakGrad
    convert! hw using 1
    funext x
    simp [fieldDifference,differenceQuotient,div_eq_mul_inv,mul_comm]

@[simp] theorem scalarDifferenceWitness_component {Ω : Set E} (i : Fin d) (h : ℝ)
    (hΩa : ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) (x : E) (j : Fin d) :
    (scalarDifferenceWitness i h hΩa w).weakGrad x j =
      differenceQuotient i h (fun y => w.weakGrad y j) x := by
  simp [scalarDifferenceWitness,fieldDifference,differenceQuotient,div_eq_mul_inv,mul_comm]

omit [NeZero d] in
theorem difference_error_restrict_le_global {Ω : Set E} (hΩ : MeasurableSet Ω)
    (i : Fin d) (h : ℝ)
    (hΩa : ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω)
    (f g : E → ℝ) :
    eLpNorm (fun x => differenceQuotient i h f x-g x) 2 (volume.restrict Ω) ≤
      eLpNorm (fun x => differenceQuotient i h (Ω.indicator f) x-g x) 2 volume := by
  calc
    _ = eLpNorm (fun x => differenceQuotient i h (Ω.indicator f) x-g x) 2 (volume.restrict Ω) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hΩ] with x hx
      rw [differenceQuotient_indicator i h hΩa,Set.indicator_of_mem hx]
    _ ≤ _ := eLpNorm_restrict_le _ _ _ _

omit [NeZero d] in
theorem difference_error_indicator_norm {Ω : Set E} (hΩ : MeasurableSet Ω)
    (i : Fin d) (h : ℝ)
    (hΩa : ∀ x : E, x+h • EuclideanSpace.single i 1∈Ω ↔ x∈Ω)
    (f g : E → ℝ) :
    eLpNorm (fun x => differenceQuotient i h f x-g x) 2 (volume.restrict Ω) =
      eLpNorm (fun x => differenceQuotient i h (Ω.indicator f) x-Ω.indicator g x) 2 volume := by
  rw [differenceQuotient_indicator i h hΩa]
  have he : (fun x => Ω.indicator (differenceQuotient i h f) x-Ω.indicator g x) =
      Ω.indicator (fun x => differenceQuotient i h f x-g x) := by
    funext x
    by_cases hx : x∈Ω <;> simp [hx]
  rw [he,eLpNorm_indicator_eq_eLpNorm_restrict hΩ]

end RadialPower.ProjectionBoundaryRegularity
