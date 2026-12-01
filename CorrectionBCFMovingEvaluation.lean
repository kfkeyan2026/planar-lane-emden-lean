import TransportUniformMovingEvaluation
import LinearDirichletData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction

namespace RadialPower.TransportCorrection
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine supremum-norm parameter derivative and the existing spatial
derivative identify the actual moving-coordinate derivative on the domain.
No joint parameter/spatial differentiability is postulated. -/
theorem bcf_family_moving_hasDerivAt {Ω : Set E} (hΩ : IsOpen Ω)
    (F : ℝ → closure Ω →ᵇ ℝ) (D : closure Ω →ᵇ ℝ)
    (hF : HasDerivAt F D 0)
    (hF₀ : ContDiffOn ℝ 1 (closedDatumExtension (F 0)) (closure Ω))
    (X : ℝ → E) (v : E) (hX : HasDerivAt X v 0) (hx : X 0∈Ω) :
    HasDerivAt (fun t => closedDatumExtension (F t) (X t))
      (closedDatumExtension D (X 0)+
        fderivWithin ℝ (closedDatumExtension (F 0)) (closure Ω) (X 0) v) 0 := by
  have hn : closure Ω∈𝓝 (X 0) := mem_of_superset (hΩ.mem_nhds hx) subset_closure
  have hXS : ∀ᶠ t in 𝓝 (0 : ℝ), X t∈closure Ω := hX.continuousAt.eventually hn
  have hbase : DifferentiableAt ℝ (closedDatumExtension (F 0)) (X 0) :=
    (hF₀.differentiableOn (by norm_num) (X 0) (subset_closure hx)).differentiableAt hn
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
  rw [fderivWithin_of_mem_nhds hn]
  exact Transport.uniform_taylor_moving_evaluation (closure Ω)
    (fun t => closedDatumExtension (F t)) (closedDatumExtension D) X v hX hXS
    hbase (closedDatumExtension D).continuous.continuousWithinAt hT

end RadialPower.TransportCorrection
