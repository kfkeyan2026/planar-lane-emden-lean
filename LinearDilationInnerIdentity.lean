import LinearPhysicalTranslationIdentity
import LinearActualDilationPDE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarRadial RadialShooting
namespace RadialPower.LinearInverse

/-- The exact inner-coordinate identity for a physical dilation, including
the actual Frechet derivative and the center. -/
theorem physical_dilation_inner_identity {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0=0)
    (p A q α : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ y : GramPlane) :
    p*(α*physicalRadialComponent A q δ ξ w (ξ+δ • y)+
      fderiv ℝ (physicalRadialComponent A q δ ξ w) (ξ+δ • y) ((ξ+δ • y)-ξ)) =
      (p*A/q)*(α*(q+w ‖y‖)+fderiv ℝ (fun z : GramPlane => w ‖z‖) y y) := by
  have ht := physical_translation_identity eqn hd0 p A q hδ ξ y y
  have hvalue : physicalRadialComponent A q δ ξ w (ξ+δ • y) = (A/q)*(q+w ‖y‖) := by
    simp only [physicalRadialComponent,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hδ]
    rw [←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
  rw [hvalue,add_sub_cancel_left,map_smul]
  simp only [smul_eq_mul]
  calc
    _ = (p*A/q)*(α*(q+w ‖y‖))+
        (p*δ)*fderiv ℝ (physicalRadialComponent A q δ ξ w) (ξ+δ • y) y := by ring
    _ = _ := by rw [ht]; ring

end RadialPower.LinearInverse
