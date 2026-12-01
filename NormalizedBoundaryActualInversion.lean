import NormalizedBoundaryInvertedDomain

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace EuclideanGeometry
open scoped Topology ContDiff
namespace PlanarPDE.NormalizedBoundary
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The full centered inversion of an actual C2 domain, together with its
genuine inward defining derivative at the unique sphere-contact point. -/
structure CenteredInvertedBoundaryData (Ω : Set V) (x : V) where
  center : V
  radius : ℝ
  radius_pos : 0<radius
  contact_radius : ‖x-center‖=radius
  open_domain : IsOpen (centeredKelvinDomain Ω center radius)
  compact_closure : IsCompact (closure (centeredKelvinDomain Ω center radius))
  zero_outside : 0∉closure (centeredKelvinDomain Ω center radius)
  contact_mem : x-center∈closure (centeredKelvinDomain Ω center radius)
  containing_ball : closure (centeredKelvinDomain Ω center radius)⊆closedBall 0 radius
  strict_contact : ∀y∈closure (centeredKelvinDomain Ω center radius),y≠x-center → ‖y‖<radius
  f : V → ℝ
  smooth_at : ContDiffAt ℝ 2 f (x-center)
  zero : f (x-center)=0
  domain_germ : ∀ᶠy in 𝓝 (x-center),
    y∈centeredKelvinDomain Ω center radius ↔ 0<f y
  direction_unit : ‖(-radius⁻¹) • (x-center)‖=1
  direction_contact : ⟪(-radius⁻¹) • (x-center),x-center⟫_ℝ = -radius
  direction_positive : 0<fderiv ℝ f (x-center) ((-radius⁻¹) • (x-center))

theorem C2GraphBoundaryAt.centered_inverted_data {Ω : Set V}
    (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) {x : V}
    (hx : x∈closure Ω) (hgraph : C2GraphBoundaryAt Ω x) :
    Nonempty (CenteredInvertedBoundaryData Ω x) := by
  obtain ⟨F⟩ := hgraph.defining_function
  obtain ⟨a,ha,hstrict⟩ := F.normal_strict_exterior_ball
  let v := F.inwardGradient
  let c : V := x-a • v
  let y₀ : V := x-c
  let R : ℝ := dist x c
  have hyv : y₀=a • v := sub_sub_cancel x (a • v)
  have hR : 0<R := by
    change 0<‖x-(x-a • v)‖
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_pos ha (norm_pos_iff.mpr F.inwardGradient_ne_zero)
  have hgeometry := strict_exterior_ball_inverted_geometry hΩ hK hx hR hstrict
  change IsOpen (centeredKelvinDomain Ω c R) ∧
    IsCompact (closure (centeredKelvinDomain Ω c R)) ∧
    0∉closure (centeredKelvinDomain Ω c R) ∧
    y₀∈closure (centeredKelvinDomain Ω c R) ∧ ‖y₀‖=R ∧
    closure (centeredKelvinDomain Ω c R)⊆closedBall 0 R ∧
    (∀y∈closure (centeredKelvinDomain Ω c R),y≠y₀ → ‖y‖<R) at hgeometry
  obtain ⟨hopen,hcompact,hzero,hcontact,hnorm,hball,hunique⟩ := hgeometry
  have hyne : y₀≠0 := norm_pos_iff.mp (by rw [hnorm]; exact hR)
  have hback : centeredKelvinBackward c R y₀=x := by
    have hi : inversion 0 R y₀=y₀ := by
      simpa only [dist_zero_right,hnorm] using inversion_dist_center (0 : V) y₀
    change c+inversion 0 R y₀=x
    rw [hi]
    dsimp [y₀]
    abel
  let g : V → ℝ := fun y => F.f (centeredKelvinBackward c R y)
  let e₀ : V := (-R⁻¹) • y₀
  have hg : ContDiffAt ℝ 2 g y₀ :=
    F.smooth.contDiffAt.comp y₀
      (contDiffAt_const.add (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hyne))
  have hgzero : g y₀=0 := by change F.f (centeredKelvinBackward c R y₀)=0; rw [hback,F.zero]
  have hdomain : ∀ᶠy in 𝓝 y₀,y∈centeredKelvinDomain Ω c R ↔ 0<g y := by
    have hcont : Tendsto (centeredKelvinBackward c R) (𝓝 y₀) (𝓝 x) := by
      simpa only [ContinuousAt,hback] using centeredKelvinBackward_continuousAt c R hyne
    filter_upwards [hcont F.domain_germ] with y hy
    rw [centeredKelvinDomain_eq_preimage Ω c hR.ne']
    exact hy
  have hunit : ‖e₀‖=1 := by
    dsimp [e₀]
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hR),hnorm,
      inv_mul_cancel₀ hR.ne']
  have hcoord : ⟪e₀,y₀⟫_ℝ = -R := by
    dsimp [e₀]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hnorm]
    field_simp
  let J : V →L[ℝ] V := ((ℝ ∙ y₀)ᗮ.reflection : V →L[ℝ] V)
  have hI : HasFDerivAt (inversion (0 : V) R) J y₀ := by
    simpa only [dist_zero_right,hnorm,div_self hR.ne',one_pow,one_smul,sub_zero] using
      (hasFDerivAt_inversion (R := R) hyne)
  have hJ : J e₀ = -e₀ := by
    change ((ℝ ∙ y₀)ᗮ.reflection) ((-R⁻¹) • y₀) = -((-R⁻¹) • y₀)
    rw [map_smul,Submodule.reflection_orthogonalComplement_singleton_eq_neg,smul_neg]
  have hgb : HasFDerivAt g ((fderiv ℝ F.f x).comp J) y₀ := by
    have hf : HasFDerivAt F.f (fderiv ℝ F.f x) (centeredKelvinBackward c R y₀) := by
      simpa only [hback] using (F.smooth.differentiable (by norm_num) x).hasFDerivAt
    exact hf.comp y₀ (hI.const_add c)
  have hpositive : 0<fderiv ℝ g y₀ e₀ := by
    rw [hgb.fderiv,ContinuousLinearMap.comp_apply,hJ,F.fderiv_apply]
    have he : -e₀=R⁻¹ • y₀ := by simp [e₀]
    rw [he,hyv,smul_smul,inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_pos (mul_pos (inv_pos.mpr hR) ha)
      (sq_pos_of_pos (norm_pos_iff.mpr F.inwardGradient_ne_zero))
  exact ⟨⟨c,R,hR,hnorm,hopen,hcompact,hzero,hcontact,hball,hunique,g,hg,hgzero,
    hdomain,hunit,hcoord,hpositive⟩⟩

end PlanarPDE.NormalizedBoundary
