import PaperGroundStateSchurAuxiliary

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set ContinuousLinearMap
namespace PlanarArxiv.GroundStateIndex
open PaperRelativeIndex ProjectedSchur
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- A factorization of the actual Schur form into two positive-block
eliminations. The identities are checked on the factors themselves;
neither a negative-index value nor a spectral splitting is an input. -/
theorem schur_factor_negativeDimensions
    (U V : H →L[ℝ] X)
    (hC : U.adjoint.comp U=V.adjoint.comp V)
    (hD : U.adjoint.comp V=V.adjoint.comp U) :
    negativeDimensions (fun s=>inner ℝ
      (schur (U.adjoint.comp U) (U.adjoint.comp V) s) s)=
      negativeDimensions (fun x=>‖x‖^2+‖U.adjoint x‖^2-‖V.adjoint x‖^2) := by
  let C := U.adjoint.comp U
  let D := U.adjoint.comp V
  let S := Ring.inverse (1+C)
  let G : X →L[ℝ] X := 1+U.comp U.adjoint
  let Z : H →L[ℝ] X := V-U.comp (S.comp D)
  have hc (s:H) : 0 ≤ inner ℝ (C s) s := by
    change 0 ≤ inner ℝ (U.adjoint (U s)) s
    rw [adjoint_inner_left]
    exact real_inner_self_nonneg
  have hG (x:X) : 0 ≤ inner ℝ (G x) x := by
    change 0 ≤ inner ℝ (x+U (U.adjoint x)) x
    rw [inner_add_left,←adjoint_inner_right]
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  have hGs (x y:X) : inner ℝ (G x) y=inner ℝ x (G y) := by
    change inner ℝ (x+U (U.adjoint x)) y=inner ℝ x (y+U (U.adjoint y))
    rw [inner_add_left,inner_add_right,←adjoint_inner_right]
    exact congrArg (inner ℝ x y+·) (adjoint_inner_left U (U.adjoint y) x)
  have hZ (s:H) : G (Z s)=V s := by
    change V s-U (S (D s))+U (U.adjoint (V s-U (S (D s))))=V s
    rw [map_sub]
    change V s-U (S (D s))+U (D s-C (S (D s)))=V s
    rw [←eq_sub_of_add_eq (positive_inverse_equation C hc (D s))]
    abel
  have he := negativeDimensions_schur_auxiliary V G Z hG hGs hZ
  have hform (s:H) : ‖s‖^2-inner ℝ (V s) (Z s)=inner ℝ (schur C D s) s := by
    have hVV : inner ℝ (V s) (V s)=inner ℝ (C s) s := by
      change _=inner ℝ ((U.adjoint.comp U) s) s
      rw [hC]
      exact (adjoint_inner_left V s (V s)).symm
    have hcross (t:H) : inner ℝ (V s) (U t)=inner ℝ (D t) s := by
      rw [←adjoint_inner_right]
      change inner ℝ s ((V.adjoint.comp U) t)=_
      rw [←hD]
      exact real_inner_comm _ _
    change ‖s‖^2-inner ℝ (V s) (V s-U (S (D s)))=
      inner ℝ (s-C s+D (S (D s))) s
    rw [inner_sub_right,hVV,hcross,inner_add_left,inner_sub_left,real_inner_self_eq_norm_sq]
    ring
  have haux (x:X) : inner ℝ (G x) x-‖V.adjoint x‖^2=
      ‖x‖^2+‖U.adjoint x‖^2-‖V.adjoint x‖^2 := by
    change inner ℝ (x+U (U.adjoint x)) x-_= _
    rw [inner_add_left,←adjoint_inner_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  simpa only [hform,haux,C,D] using he

end PlanarArxiv.GroundStateIndex
