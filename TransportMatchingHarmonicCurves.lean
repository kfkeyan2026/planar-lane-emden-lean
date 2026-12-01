import TransportActualFarTailIdentity
import TransportMatchingAlgebra

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting
namespace RadialPower.Matching
open Geometric ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The velocities used by the harmonic trace are derivatives of the actual
matching branch. The weighted matching differential supplies their bound. -/
theorem matched_harmonic_transport_curves {n : ℕ} {p κ M : ℝ} (hp : 1<p)
    (z : (Fin n → Plane) → Fin n → ℝ×ℝ) (ξ : Fin n → Plane)
    (hz : DifferentiableAt ℝ z ξ) (j : Fin n)
    (hvel : ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+
      p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤M)
    (v : Fin n → Plane) (hv : ‖v‖≤1) :
    let L := physicalMatchingL p κ z j
    let S := physicalMatchingS p κ z j
    let path := fun t : ℝ => ξ+t • v
    HasDerivAt (fun t => L (path t)) (fderiv ℝ L ξ v) 0 ∧
    HasDerivAt (fun t => S (path t)) (fderiv ℝ S ξ v) 0 ∧
    HasDerivAt (fun t => (path t) j) (v j) 0 ∧
    |fderiv ℝ L ξ v|+‖v j‖+|fderiv ℝ S ξ v|≤2*M+1 := by
  dsimp only
  let L := physicalMatchingL p κ z j
  let S := physicalMatchingS p κ z j
  let Q₁ : (Fin n → ℝ×ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  let Q₂ : (Fin n → ℝ×ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  have hL : DifferentiableAt ℝ L ξ := (Q₁.differentiableAt.comp ξ hz).const_add (p*concentrationRate κ)
  have hS : DifferentiableAt ℝ S ξ := by
    have hh := ((Q₂.differentiableAt.comp ξ hz).mul_const p⁻¹).const_add (massRatioParameter globalSolution κ)
    change DifferentiableAt ℝ (fun η => massRatioParameter globalSolution κ+(z η j).2*p⁻¹) ξ at hh
    change DifferentiableAt ℝ (fun η => massRatioParameter globalSolution κ+(z η j).2/p) ξ
    simpa only [div_eq_mul_inv] using hh
  let path := fun t : ℝ => ξ+t • v
  have hpath : HasDerivAt path v 0 := by
    simpa only [path,zero_smul,add_zero,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
  refine ⟨hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp),
    hS.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp),?_,?_⟩
  · simpa only [path,Pi.add_apply,Pi.smul_apply,zero_smul,add_zero,one_smul,id_eq] using
      ((hasDerivAt_id (0:ℝ)).smul_const (v j)).const_add (ξ j)
  · have happly (T : (Fin n → Plane) →L[ℝ] ℝ) : |T v|≤‖T‖ :=
      (T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
    have hsq : 1≤p^2 := by nlinarith
    have hSN : ‖fderiv ℝ S ξ‖≤M := by
      have hh := mul_le_mul_of_nonneg_right hsq (norm_nonneg (fderiv ℝ S ξ))
      dsimp only [L,S] at *
      nlinarith [norm_nonneg (fderiv ℝ (physicalMatchingL p κ z j) ξ)]
    have hLN : ‖fderiv ℝ L ξ‖≤M := by
      have hh := mul_nonneg (sq_nonneg p) (norm_nonneg (fderiv ℝ S ξ))
      dsimp only [L,S] at *
      linarith
    have hj := (norm_le_pi_norm v j).trans hv
    have hl := (happly (fderiv ℝ L ξ)).trans hLN
    have hs := (happly (fderiv ℝ S ξ)).trans hSN
    linarith

end RadialPower.Matching
