import KnownEntireFlatHopf
import KnownEntireStrictAlternative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary

theorem reflection_difference_normal_derivative {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) {e x : Plane} {s : ℝ}
    (he : ‖e‖=1) (hx : ⟪e,x⟫_ℝ=s) :
    fderiv ℝ (fun y => u (planeReflection e s y)-u y) x e = -2*fderiv ℝ u x e := by
  let R : Plane →L[ℝ] Plane := (ℝ ∙ e)ᗮ.reflection.toContinuousLinearEquiv.toContinuousLinearMap
  have hr : HasFDerivAt (planeReflection e s) R x :=
    R.hasFDerivAt.const_add ((2*s) • e)
  have hu' := (hu.differentiable (by norm_num) x).hasFDerivAt
  have huc : HasFDerivAt (fun y => u (planeReflection e s y)) ((fderiv ℝ u x).comp R) x := by
    have hf := (hu.differentiable (by norm_num) (planeReflection e s x)).hasFDerivAt.comp x hr
    rw [planeReflection_fixed he hx] at hf
    exact hf
  have hd := huc.fun_sub hu'
  rw [hd.fderiv]
  simp only [sub_apply,ContinuousLinearMap.comp_apply]
  have hre : R e = -e := Submodule.reflection_orthogonalComplement_singleton_eq_neg e
  rw [hre,map_neg]
  ring

/-- Strict actual reflected order forces both original components to have
positive normal derivative on the comparison plane. -/
theorem strict_reflection_positive_normal {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hpv : ∀x,-Laplacian.laplacian v x=Real.exp (u x))
    {e : Plane} {s : ℝ} (he : ‖e‖=1)
    (hs : ∀x,⟪e,x⟫_ℝ<s → u x<u (planeReflection e s x) ∧ v x<v (planeReflection e s x)) :
    ∀x,⟪e,x⟫_ℝ=s → 0<fderiv ℝ u x e ∧ 0<fderiv ℝ v x e := by
  have step {f g:Plane→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
      (hpf:∀x,-Laplacian.laplacian f x=Real.exp (g x))
      (hpg:∀x,-Laplacian.laplacian g x=Real.exp (f x))
      (hstrict:∀x,⟪e,x⟫_ℝ<s → f x<f (planeReflection e s x) ∧ g x<g (planeReflection e s x)) :
      ∀x,⟪e,x⟫_ℝ=s → 0<fderiv ℝ f x e := by
    let w : Plane→ℝ := fun y => f (planeReflection e s y)-f y
    have hr : ContDiff ℝ 2 (planeReflection e s) := (planeReflection_contDiff e s).of_le (by norm_cast)
    have hw : ContDiff ℝ 2 w := (hf.comp hr).sub hf
    have hp (x:Plane) (hx:⟪e,x⟫_ℝ<s) : 0<w x := sub_pos.mpr (hstrict x hx).1
    have hl (x:Plane) (hx:⟪e,x⟫_ℝ<s) : Laplacian.laplacian w x≤0 := by
      have hh := (reflection_cooperative_inequalities hf hg hpf hpg e s x).1
      have hm := mul_pos (Real.exp_pos (g x)) (sub_pos.mpr (hstrict x hx).2)
      change Real.exp (g x)*(g (planeReflection e s x)-g x)≤-Laplacian.laplacian w x at hh
      linarith
    have hz (x:Plane) (hx:⟪e,x⟫_ℝ=s) : w x=0 := by
      dsimp only [w]
      rw [planeReflection_fixed he hx,sub_self]
    intro x hx
    have hh := flat_halfplane_hopf hw he hp hl hz x hx
    change fderiv ℝ (fun y => f (planeReflection e s y)-f y) x e<0 at hh
    rw [reflection_difference_normal_derivative hf he hx] at hh
    linarith
  intro x hx
  exact ⟨step hu hv hpu hpv hs x hx,
    step hv hu hpv hpu (fun y hy => ⟨(hs y hy).2,(hs y hy).1⟩) x hx⟩

end PlanarPDE.KnownEntire
