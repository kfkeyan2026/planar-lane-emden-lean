import RefinedVectorNormalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations

/-- An equality on a genuine neighbourhood transfers the normalized flux
error and its full derivative to the explicit weighted reduced field. -/
theorem normalized_target_error_of_germ
    {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g G:X→Y} {b:X→ℝ} {x:X} {B δ₀ δ₁:ℝ}
    (hf:ContDiffAt ℝ 1 f x) (hg:ContDiffAt ℝ 1 g x) (hb:ContDiffAt ℝ 1 b x)
    (heq:(fun y=>b y • g y) =ᶠ[𝓝 x] G)
    (hB:0≤B) (hbv:|b x|≤B) (hbd:‖fderiv ℝ b x‖≤B)
    (hev:‖f x-g x‖≤δ₀) (hed:‖fderiv ℝ f x-fderiv ℝ g x‖≤δ₁) :
    let F:=fun y=>b y • f y
    let e:=fun y=>F y-G y
    ContDiffAt ℝ 1 F x ∧ ContDiffAt ℝ 1 G x ∧ ContDiffAt ℝ 1 e x ∧
      ‖e x‖≤B*δ₀ ∧ ‖fderiv ℝ e x‖≤B*(δ₀+δ₁) := by
  intro F e
  have hG:ContDiffAt ℝ 1 G x:=(hb.smul hg).congr_of_eventuallyEq heq.symm
  have hh:=normalizing_scalar_preserves_vector_error hf hg hb hB hbv hbd hev hed
  have he:(fun y=>b y • (f y-g y)) =ᶠ[𝓝 x] e:=by
    filter_upwards [heq] with y hy
    dsimp only [e,F]
    rw [smul_sub,hy]
  refine ⟨hb.smul hf,hG,hh.1.congr_of_eventuallyEq he.symm,?_,?_⟩
  · rw [←he.eq_of_nhds]
    exact hh.2.1
  · rw [←he.fderiv_eq]
    exact hh.2.2

end RadialPower.ReducedEquations
