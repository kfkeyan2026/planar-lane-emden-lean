import ProjectionAmplitudes
import MatchingConfiguration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.Matching
open ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual inner variable uses delta=exp(-L). -/
def physicalInnerCoordinate {n : ℕ} (L : (Fin n → Plane) → ℝ) (j : Fin n)
    (ξ : Fin n → Plane) (x : Plane) : Plane := Real.exp (L ξ) • (x-ξ j)

/-- Simultaneous translation of a core and its evaluation point cancels
exactly. This proves the genuine derivative of the resulting curve. -/
theorem transported_inner_coordinate_hasDerivAt {n : ℕ}
    {L : (Fin n → Plane) → ℝ} {L' : (Fin n → Plane) →L[ℝ] ℝ}
    {ξ : Fin n → Plane} (hL : HasFDerivAt L L' ξ)
    (j : Fin n) (v : Fin n → Plane) (x : Plane) :
    HasDerivAt (fun t : ℝ => physicalInnerCoordinate L j (ξ+t • v) (x+t • v j))
      ((L' v) • physicalInnerCoordinate L j ξ x) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => ξ+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hcomp : HasDerivAt (fun t : ℝ => L (ξ+t • v)) (L' v) 0 := by
    exact hL.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have heq : (fun t : ℝ => physicalInnerCoordinate L j (ξ+t • v) (x+t • v j)) =
      (fun t : ℝ => Real.exp (L (ξ+t • v)) • (x-ξ j)) := by
    funext t
    simp only [physicalInnerCoordinate, Pi.add_apply, Pi.smul_apply]
    congr 1
    abel
  rw [heq]
  simpa [physicalInnerCoordinate, smul_smul, mul_comm] using hcomp.exp.smul_const (x-ξ j)

/-- The exact positive amplitude formulas give the two logarithmic
derivative identities, without assuming a derivative of the amplitude. -/
theorem amplitude_log_hasFDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {L : X → ℝ} {L' : X →L[ℝ] ℝ} {ξ : X}
    (hL : HasFDerivAt L L' ξ) (p q : ℝ) :
    HasFDerivAt (fun η => Real.log (amplitudeU p q (L η)))
      ((2*(p+1)/(p*q-1)) • L') ξ ∧
    HasFDerivAt (fun η => Real.log (amplitudeV p q (L η)))
      ((2*(q+1)/(p*q-1)) • L') ξ := by
  constructor
  · simp only [amplitudeU, Real.log_exp]
    simp only [div_eq_mul_inv]
    simpa only [smul_smul, mul_comm] using
      (((hL.const_mul (2*(p+1))).sub_const (p*Real.log p)).sub_const
        (Real.log q)).mul_const (p*q-1)⁻¹
  · simp only [amplitudeV, Real.log_exp]
    simp only [div_eq_mul_inv]
    simpa only [smul_smul, mul_comm] using
      (((hL.const_mul (2*(q+1))).sub_const (q*Real.log q)).sub_const
        (Real.log p)).mul_const (p*q-1)⁻¹

end RadialPower.Matching
