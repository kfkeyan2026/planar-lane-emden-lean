import CentersConfigurationCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Equiv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology
namespace RadialPower.CenterSelection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extend only to express a map on a closed ball in ambient coordinates.
Continuity is asserted only on sets mapped into K. -/
def coordinatePullback (e : E ≃L[ℝ] F) {K : Set F} (base : K)
    (g : K → F) (x : E) : E := by
  classical
  exact e.symm (g (if h : e x ∈ K then ⟨e x,h⟩ else base))

theorem coordinatePullback_apply (e : E ≃L[ℝ] F) {K : Set F} (base : K)
    (g : K → F) {x : E} (hx : e x ∈ K) :
    coordinatePullback e base g x = e.symm (g ⟨e x,hx⟩) := by
  simp only [coordinatePullback, dif_pos hx]

theorem coordinatePullback_continuousOn (e : E ≃L[ℝ] F) {K : Set F} (base : K)
    {g : K → F} (hg : Continuous g) {S : Set E} (hS : e '' S ⊆ K) :
    ContinuousOn (coordinatePullback e base g) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  let lift : S → K := fun x => ⟨e x,hS ⟨x,x.property,rfl⟩⟩
  have hlift : Continuous lift :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  have h := e.symm.continuous.comp (hg.comp hlift)
  convert! h using 1
  funext x
  exact coordinatePullback_apply e base g (hS ⟨x,x.property,rfl⟩)

theorem coordinatePullback_error_bound (e : E ≃L[ℝ] F) {K : Set F} (base : K)
    (g : K → F) (f : F → F) {x : E} (hx : e x ∈ K) {ε : ℝ}
    (hclose : ‖g ⟨e x,hx⟩-f (e x)‖ ≤ ε) :
    ‖coordinatePullback e base g x-e.symm (f (e x))‖ ≤
      ‖e.symm.toContinuousLinearMap‖*ε := by
  rw [coordinatePullback_apply e base g hx, ← map_sub]
  exact (e.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hclose (norm_nonneg _))

theorem coordinatePullback_eq_zero_iff (e : E ≃L[ℝ] F) {K : Set F} (base : K)
    (g : K → F) {x : E} (hx : e x ∈ K) :
    coordinatePullback e base g x = 0 ↔ g ⟨e x,hx⟩ = 0 := by
  rw [coordinatePullback_apply e base g hx]
  exact e.symm.map_eq_zero_iff

theorem coordinateConjugate_hasFDerivAt (e : E ≃L[ℝ] F) (A : F ≃L[ℝ] F)
    {f : F → F} {a : E} (hf : HasFDerivAt f A.toContinuousLinearMap (e a)) :
    HasFDerivAt (fun x => e.symm (f (e x)))
      ((e.trans A).trans e.symm).toContinuousLinearMap a := by
  exact e.symm.hasFDerivAt.comp a (hf.comp a e.hasFDerivAt)

end RadialPower.CenterSelection
