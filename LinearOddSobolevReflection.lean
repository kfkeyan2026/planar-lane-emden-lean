import ProjectionHalfPlaneSobolevReflection
import ProjectionTangentialGlobalDerivative
import ProjectionRigidSobolev
import LinearCompactH2Representatives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry.Rigid
local notation "E" => EuclideanSpace ℝ (Fin 2)

def reflectedFullWitness {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u univ) :
    DeGiorgi.MemW1pWitness 2 (u ∘ normalReflection) univ where
  memLp := by
    have hu : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using w.memLp
    simpa only [Measure.restrict_univ, Function.comp_def] using
      hu.comp_measurePreserving normalReflection_measurePreserving
  weakGrad := fun x => normalReflection (w.weakGrad (normalReflection x))
  weakGrad_component_memLp i := by
    have h := (pullbackWitness normalReflection 0 w).weakGrad_component_memLp i
    simpa only [preimage_univ, pullbackWitness_gradient, chart_apply, add_zero,
      normalReflection_symm_apply, normalReflection_apply] using h
  isWeakGrad := by
    have h := (pullbackWitness normalReflection 0 w).isWeakGrad
    change DeGiorgi.HasWeakGrad (fun x => normalReflection.symm (w.weakGrad (chart normalReflection 0 x)))
      (u ∘ chart normalReflection 0) ((chart normalReflection 0) ⁻¹' univ) at h
    simpa only [preimage_univ, chart_apply, add_zero, Function.comp_def,
      normalReflection_symm_apply, normalReflection_apply] using h

theorem oddExtension_eq_zeroExtension_difference (u : E → ℝ) :
    oddExtension u = fun x => UpperHalfPlane.indicator u x -
      UpperHalfPlane.indicator u (normalReflection x) := by
  funext x
  rw [oddExtension_eq_indicators]
  by_cases hx : x ∈ LowerHalfPlane
  · have hr : normalReflection x ∈ ProjectionBoundaryRegularity.UpperHalfPlane := by
      change 0 < -x 1
      exact neg_pos.mpr hx
    simp only [indicator_of_mem hx, indicator_of_mem hr, Function.comp_apply]
  · have hr : normalReflection x ∉ ProjectionBoundaryRegularity.UpperHalfPlane := by
      change ¬0 < -x 1
      exact not_lt.mpr (neg_nonpos.mpr (not_lt.mp hx))
    simp only [indicator_of_notMem hx, indicator_of_notMem hr]

/-- Genuine odd reflection of zero-trace H1 data. Its existence is derived
from actual zero extension and the volume-preserving reflection. -/
def oddReflectionWitness {u : E → ℝ} (hu : DeGiorgi.MemH01 u UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane) :
    DeGiorgi.MemW1pWitness 2 (oddExtension u) univ := by
  let we := zeroExtendedWitness (isOpen_lt continuous_const (by fun_prop)) hu w
  let wr := reflectedFullWitness we
  let wo := we.add (wr.smul (-1))
  apply sobolevRepresentativeWitness wo
  apply Eventually.of_forall
  intro x
  change UpperHalfPlane.indicator u x+(-1)*UpperHalfPlane.indicator u (normalReflection x) = _
  rw [oddExtension_eq_zeroExtension_difference]
  ring

theorem oddReflectionWitness_gradient_zero {u : E → ℝ}
    (hu : DeGiorgi.MemH01 u UpperHalfPlane) (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane)
    (x : E) :
    (oddReflectionWitness hu w).weakGrad x 0 = oddExtension (fun y => w.weakGrad y 0) x := by
  change UpperHalfPlane.indicator (fun y => w.weakGrad y 0) x +
    (-1)*UpperHalfPlane.indicator (fun y => w.weakGrad y 0) (normalReflection x) = _
  rw [oddExtension_eq_zeroExtension_difference]
  ring

theorem oddReflectionWitness_gradient_one {u : E → ℝ}
    (hu : DeGiorgi.MemH01 u UpperHalfPlane) (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane) :
    (fun x => (oddReflectionWitness hu w).weakGrad x 1) =ᵐ[volume]
      evenExtension (fun y => w.weakGrad y 1) := by
  have he := evenExtension_eq_ae_indicators (fun y => w.weakGrad y 1)
  filter_upwards [he] with x hx
  rw [hx]
  change UpperHalfPlane.indicator (fun y => w.weakGrad y 1) x +
    (-1)*(-UpperHalfPlane.indicator (fun y => w.weakGrad y 1) (normalReflection x)) = _
  have hi : UpperHalfPlane.indicator (fun y => w.weakGrad y 1) (normalReflection x) =
      LowerHalfPlane.indicator ((fun y => w.weakGrad y 1) ∘ normalReflection) x := by
    by_cases hx : x ∈ LowerHalfPlane
    · have hr : normalReflection x ∈ ProjectionBoundaryRegularity.UpperHalfPlane := by
        change 0 < -x 1
        exact neg_pos.mpr hx
      simp only [indicator_of_mem hx, indicator_of_mem hr, Function.comp_apply]
    · have hr : normalReflection x ∉ ProjectionBoundaryRegularity.UpperHalfPlane := by
        change ¬0 < -x 1
        exact not_lt.mpr (neg_nonpos.mpr (not_lt.mp hx))
      simp only [indicator_of_notMem hx, indicator_of_notMem hr]
  rw [hi]
  ring

end RadialPower.ProjectedLinear
