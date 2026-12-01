import PaperRelativeIndex

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace PlanarArxiv.GroundStateIndex
open PaperRelativeIndex

/-- Adding and eliminating a nonnegative block preserves all attained
strictly negative dimensions, including at a degenerate endpoint. -/
theorem negativeDimensions_positive_block
    {H X : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup X] [Module ℝ X]
    (q : H → ℝ) (p : X → ℝ) (B : H →ₗ[ℝ] X) (Q : H × X → ℝ)
    (hq0 : q 0=0) (hp0 : p 0=0) (hp : ∀x,0≤p x)
    (hQ : ∀z,Q z=q z.1+p (z.2+B z.1)) :
    negativeDimensions Q=negativeDimensions q := by
  apply Subset.antisymm
  · apply negativeDimensions_subset_of_le Q q (LinearMap.fst ℝ H X) hq0
    intro z
    rw [hQ]
    exact le_add_of_nonneg_right (hp _)
  · let T : H →ₗ[ℝ] H × X := (LinearMap.id).prod (-B)
    apply negativeDimensions_subset_of_le q Q T
    · rw [hQ]
      simp [hq0,hp0]
    · intro x
      rw [hQ]
      change q x+p (-B x+B x)≤q x
      simp only [neg_add_cancel,hp0,add_zero,le_refl]

/-- A negative test direction and nonnegativity on the kernel of one
linear functional give index one without any spectral-gap hypothesis. -/
theorem negative_index_one_of_codimension_one
    {H : Type*} [AddCommGroup H] [Module ℝ H]
    (q : H → ℝ) (L : H →ₗ[ℝ] ℝ) (e : H)
    (hq0 : q 0=0) (hscale : ∀t x,q (t • x)=t^2*q x)
    (he : q e<0) (hker : ∀x,L x=0 → 0≤q x) :
    IsGreatest (negativeDimensions q) 1 := by
  have he0 : e≠0 := by
    intro hz
    rw [hz,hq0] at he
    exact (lt_irrefl 0) he
  refine ⟨⟨Submodule.span ℝ {e},?_,finrank_span_singleton he0⟩,?_⟩
  · intro x hx hx0
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have ht : t≠0 := by
      intro hz
      exact hx0 (by rw [hz,zero_smul])
    rw [hscale]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) he
  · rintro d ⟨V,hV,rfl⟩
    let T : V →ₗ[ℝ] ℝ := L.comp V.subtype
    have hz (v : V) (hv : T v=0) : v=0 := by
      apply Subtype.ext
      by_contra hn
      exact (not_lt_of_ge (hker v hv)) (hV v v.property hn)
    have hi : Function.Injective T := by
      intro v w hvw
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub,hvw,sub_self]
    simpa only [Module.finrank_self] using T.finrank_le_finrank_of_injective hi

section Hilbert
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A single expanding direction together with contraction on its
orthogonal hyperplane gives one negative direction for I minus B*B. -/
theorem contraction_hyperplane_negative_index_one
    (B : H →L[ℝ] X) (e : H)
    (hexpand : ‖e‖<‖B e‖)
    (hcontract : ∀x,inner ℝ e x=0 → ‖B x‖≤‖x‖) :
    IsGreatest (negativeDimensions (fun x=>‖x‖^2-‖B x‖^2)) 1 := by
  apply negative_index_one_of_codimension_one _ (innerSL ℝ e).toLinearMap e
  · simp
  · intro t x
    rw [map_smul,norm_smul,norm_smul,Real.norm_eq_abs]
    simp only [mul_pow,sq_abs]
    ring
  · nlinarith [norm_nonneg e,norm_nonneg (B e)]
  · intro x hx
    have hh := hcontract x hx
    nlinarith [norm_nonneg x,norm_nonneg (B x)]
end Hilbert
end PlanarArxiv.GroundStateIndex
