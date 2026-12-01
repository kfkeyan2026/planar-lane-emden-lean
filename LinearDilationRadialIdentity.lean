import LinearDilationFixedAnnulus
import LinearDilationInnerIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.ProjectedLinear
open ProjectionCell LinearInverse Geometric
local notation "Plane" => RadialLaplacian.Plane

theorem radial_euler_value {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0=0) (y : Plane) :
    fderiv ℝ (fun z : Plane => w ‖z‖) y y = ‖y‖*dw ‖y‖ := by
  rw [(radial_hasFDerivAt eqn.derivative hd0 y).fderiv]
  simp only [radialDerivative,smul_apply,smul_eq_mul,innerSL_apply_apply,
    real_inner_self_eq_norm_sq]
  by_cases hy : y=0
  · simp [hy]
  · field_simp [norm_ne_zero_iff.mpr hy]

theorem physical_dilation_radial_identity {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0=0)
    (p A q α : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ x : Plane) :
    p*(α*physicalRadialComponent A q δ ξ w x+
      fderiv ℝ (physicalRadialComponent A q δ ξ w) x (x-ξ)) =
      (p*A/q)*(α*(q+w (δ⁻¹*‖x-ξ‖))+(δ⁻¹*‖x-ξ‖)*dw (δ⁻¹*‖x-ξ‖)) := by
  let y : Plane := δ⁻¹ • (x-ξ)
  have hy : ξ+δ • y=x := by
    dsimp [y]
    rw [smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
    abel
  have hn : ‖y‖=δ⁻¹*‖x-ξ‖ := by
    simp only [y,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
  have hh := physical_dilation_inner_identity eqn hd0 p A q α hδ ξ y
  rw [hy,radial_euler_value eqn hd0,hn] at hh
  exact hh

/-- The genuine finite-p dilation pair is exactly constant on each physical
sphere, not merely asymptotically radial. -/
theorem matched_dilations_radial (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (t ell : ℝ) (ξ x y : Plane) (hxy : ‖x-ξ‖=‖y-ξ‖) :
    matchedDilationU p κ hp hq t ell ξ x=matchedDilationU p κ hp hq t ell ξ y ∧
    matchedDilationV p κ hp hq t ell ξ x=matchedDilationV p κ hp hq t ell ξ y := by
  let a := matchedProfile p κ t hp hq
  let L := p*concentrationRate κ+ell
  constructor
  · dsimp only [matchedDilationU]
    rw [physical_dilation_radial_identity a.equation_u a.initial_du _ _ _ _ (Real.exp_pos _) ξ x,
      physical_dilation_radial_identity a.equation_u a.initial_du _ _ _ _ (Real.exp_pos _) ξ y,hxy]
  · dsimp only [matchedDilationV]
    rw [physical_dilation_radial_identity a.equation_v a.initial_dv _ _ _ _ (Real.exp_pos _) ξ x,
      physical_dilation_radial_identity a.equation_v a.initial_dv _ _ _ _ (Real.exp_pos _) ξ y,hxy]

end RadialPower.ProjectedLinear
