import TransportCorrectionEquationResidual
import TransportCoordinateIdentification
import NonlinearSpatialClassicalSobolev

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open ProjectedLinear Residual.Spatial Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform differentiation of the closed-domain function and a local spatial
derivative suffice for the actual moving evaluation. -/
theorem bcf_family_moving_hasDerivAt_interior {Ω : Set E} (hΩ : IsOpen Ω)
    (F : ℝ → closure Ω →ᵇ ℝ) (D : closure Ω →ᵇ ℝ)
    (hF : HasDerivAt F D 0) (X : ℝ → E) (v : E)
    (hX : HasDerivAt X v 0) (hx : X 0∈Ω)
    (hbase : DifferentiableAt ℝ (closedDatumExtension (F 0)) (X 0)) :
    HasDerivAt (fun t => closedDatumExtension (F t) (X t))
      (closedDatumExtension D (X 0)+fderiv ℝ (closedDatumExtension (F 0)) (X 0) v) 0 := by
  have hn : closure Ω∈𝓝 (X 0) := mem_of_superset (hΩ.mem_nhds hx) subset_closure
  have hXS : ∀ᶠ t in 𝓝 (0 : ℝ), X t∈closure Ω := hX.continuousAt.eventually hn
  have hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x∈closure Ω,
      |closedDatumExtension (F t) x-closedDatumExtension (F 0) x-
        t*closedDatumExtension D x| ≤ ε*|t| := by
    intro ε hε
    have hr := (hasDerivAt_iff_isLittleO.mp hF).bound hε
    filter_upwards [hr] with t ht
    intro x hx'
    have hv := (F t-F 0-t • D).norm_coe_le_norm ⟨x,hx'⟩
    have he : |closedDatumExtension (F t) x-closedDatumExtension (F 0) x-
        t*closedDatumExtension D x| ≤ ‖F t-F 0-t • D‖ := by
      simpa only [closedDatumExtension_apply _ x hx',BoundedContinuousFunction.sub_apply,
        BoundedContinuousFunction.smul_apply,smul_eq_mul,Real.norm_eq_abs] using hv
    exact he.trans (by simpa only [sub_zero,Real.norm_eq_abs] using ht)
  exact Transport.uniform_taylor_moving_evaluation (closure Ω)
    (fun t => closedDatumExtension (F t)) (closedDatumExtension D) X v hX hXS
    hbase (closedDatumExtension D).continuous.continuousWithinAt hT

/-- A literal representative on the original open domain inherits the moving
derivative; no joint parameter-space differentiability is required. -/
theorem bcf_literal_moving_hasDerivAt {Ω : Set E} (hΩ : IsOpen Ω)
    (F : ℝ → closure Ω →ᵇ ℝ) (D : closure Ω →ᵇ ℝ) (hF : HasDerivAt F D 0)
    (f : ℝ → E → ℝ)
    (heq : ∀ᶠ t in 𝓝 (0:ℝ),EqOn (f t) (closedDatumExtension (F t)) Ω)
    (hf : ContDiffOn ℝ 1 (f 0) Ω)
    (X : ℝ → E) (v : E) (hX : HasDerivAt X v 0) (hx : X 0∈Ω) :
    HasDerivAt (fun t => f t (X t))
      (closedDatumExtension D (X 0)+fderiv ℝ (f 0) (X 0) v) 0 := by
  have he0 : f 0 =ᶠ[𝓝 (X 0)] closedDatumExtension (F 0) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact heq.self_of_nhds hy
  have hbase : DifferentiableAt ℝ (closedDatumExtension (F 0)) (X 0) :=
    ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).congr_of_eventuallyEq he0.symm
  have hh := bcf_family_moving_hasDerivAt_interior hΩ F D hF X v hX hx hbase
  rw [← he0.fderiv_eq] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [heq,hX.continuousAt.eventually (hΩ.mem_nhds hx)] with t ht hxt
  exact ht hxt

/-- The BCF derivative is identified with the manuscript's exact coordinate
transport path and the actual classical coordinate partial. -/
theorem bcf_coordinate_transport_hasDerivAt {N : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    (F : ℝ → closure Ω →ᵇ ℝ) (D : closure Ω →ᵇ ℝ) (hF : HasDerivAt F D 0)
    (f : (Fin N → E) → E → ℝ) (ξ : Fin N → E) (ζ : ℝ → ℝ)
    (i : Fin N) (k : Fin 2)
    (heq : ∀ᶠ t in 𝓝 (0:ℝ),EqOn
      (f (ξ+t • configurationCoordinateDirection i k)) (closedDatumExtension (F t)) Ω)
    (hf : ContDiffOn ℝ 1 (f ξ) Ω) {x : E} (hx : x∈Ω) :
    HasDerivAt (fun t : ℝ => f (ξ+t • configurationCoordinateDirection i k)
      (x+t • configurationTransportVelocity ζ ξ (configurationCoordinateDirection i k) x))
      (closedDatumExtension D x+ζ ‖x-ξ i‖*classicalPartial (f ξ) k x) 0 := by
  let v := configurationTransportVelocity ζ ξ (configurationCoordinateDirection i k) x
  have hX : HasDerivAt (fun t:ℝ => x+t • v) v 0 := by
    convert! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x using 1
    simp only [one_smul]
  have hh := bcf_literal_moving_hasDerivAt hΩ F D hF
    (fun t => f (ξ+t • configurationCoordinateDirection i k)) heq
    (by simpa only [zero_smul,add_zero] using hf) _ v hX
    (by simpa only [zero_smul,add_zero] using hx)
  simpa only [zero_smul,add_zero,v,configurationTransportVelocity_coordinate,
    map_smul,smul_eq_mul,EuclideanSpace.basisFun_apply,classicalPartial] using hh

end RadialPower.TransportCorrection
