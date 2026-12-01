import PlaneLogBarrier
import LaplacianPower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.LinearBarrier
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The exact exterior radial bracket of the manuscript. -/
def radialBracket (σ a : ℝ) (ξ x : Plane) : ℝ :=
  1 - (a / ‖x-ξ‖)^σ

theorem radialBracket_contDiffAt {σ a : ℝ} (ha : 0<a) {ξ x : Plane}
    (hx : x≠ξ) : ContDiffAt ℝ 2 (radialBracket σ a ξ) x := by
  have hn : x-ξ≠0 := sub_ne_zero.mpr hx
  have hr := norm_pos_iff.mpr hn
  have hc : ContDiffAt ℝ 2 (fun y : Plane => a/‖y-ξ‖) x :=
    contDiffAt_const.div ((contDiffAt_norm ℝ hn).comp x
      (contDiffAt_id.sub contDiffAt_const)) hr.ne'
  have hp : ContDiffAt ℝ 2 (fun t : ℝ => t^σ) (a/‖x-ξ‖) :=
    Real.contDiffAt_rpow_const_of_ne (div_pos ha hr).ne'
  change ContDiffAt ℝ 2 (fun y : Plane => 1-(a/‖y-ξ‖)^σ) x
  apply ContDiffAt.sub contDiffAt_const
  exact hp.comp x hc

theorem radialBracket_bounds {σ a : ℝ} (hσ : 0≤σ) (ha : 0<a)
    {ξ x : Plane} (hx : a≤‖x-ξ‖) :
    0≤radialBracket σ a ξ x ∧ radialBracket σ a ξ x≤1 := by
  have hr : 0<‖x-ξ‖ := ha.trans_le hx
  have hn : 0≤(a/‖x-ξ‖)^σ := Real.rpow_nonneg (div_nonneg ha.le hr.le) _
  have hh : (a/‖x-ξ‖)^σ≤1 := Real.rpow_le_one (div_nonneg ha.le hr.le)
    ((div_le_one hr).mpr hx) hσ
  dsimp [radialBracket]
  constructor <;> linarith

theorem laplacian_norm_rpow {x : Plane} (hx : x≠0) (b : ℝ) :
    Laplacian.laplacian (fun y : Plane => ‖y‖^b) x = b^2*‖x‖^(b-2) := by
  have hr := norm_pos_iff.mpr hx
  rw [RadialLaplacian.laplacian_radial hx (Real.contDiffAt_rpow_const_of_ne hr.ne'),
    (PlanarPDE.second_deriv_rpow hr).deriv,
    (Real.hasDerivAt_rpow_const (p:=b) (Or.inl hr.ne')).deriv]
  have hp : ‖x‖^(b-1)=‖x‖^(b-2)*‖x‖ := by
    rw [←Real.rpow_add_one hr.ne']
    congr 1
    ring
  rw [hp]
  field_simp
  ring

/-- Genuine Euclidean Laplacian, with no assumed jet formula. -/
theorem radialBracket_negative_laplacian {σ a : ℝ} (ha : 0<a)
    {ξ x : Plane} (hx : x≠ξ) :
    -Laplacian.laplacian (radialBracket σ a ξ) x =
      σ^2*a^σ*‖x-ξ‖^(-2-σ) := by
  have hn : x-ξ≠0 := sub_ne_zero.mpr hx
  have hr := norm_pos_iff.mpr hn
  have hc : ContDiffAt ℝ 2 (fun y : Plane => ‖y-ξ‖^(-σ)) x :=
    (Real.contDiffAt_rpow_const_of_ne hr.ne').comp x
      ((contDiffAt_norm ℝ hn).comp x (contDiffAt_id.sub contDiffAt_const))
  have he : radialBracket σ a ξ = fun y : Plane => 1-a^σ*‖y-ξ‖^(-σ) := by
    funext y
    dsimp [radialBracket]
    rw [Real.div_rpow ha.le (norm_nonneg _),Real.rpow_neg (norm_nonneg _),div_eq_mul_inv]
  rw [he]
  have hs := (contDiffAt_const (c:=(1:ℝ))).laplacian_sub
    ((contDiffAt_const (c:=a^σ)).mul hc)
  change Laplacian.laplacian (fun y : Plane => 1-a^σ*‖y-ξ‖^(-σ)) x = _ at hs
  rw [hs,laplacian_const,Pi.zero_apply,zero_sub,neg_neg]
  have hscale : Laplacian.laplacian (fun y : Plane => a^σ*‖y-ξ‖^(-σ)) x =
      a^σ*Laplacian.laplacian (fun y : Plane => ‖y-ξ‖^(-σ)) x :=
    laplacian_smul (a^σ) hc
  rw [hscale,
    PlaneLiouville.laplacian_translate (fun y : Plane => ‖y‖^(-σ)) ξ x,
    laplacian_norm_rpow hn]
  rw [show -σ-2 = -2-σ by ring]
  ring

end RadialPower.LinearBarrier
