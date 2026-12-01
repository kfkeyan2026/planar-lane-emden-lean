import NormalizedBoundaryNonlinearComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.NormalizedBoundary

def planeReflection (e : Plane) (s : ℝ) (x : Plane) : Plane :=
  (2 * s) • e + (ℝ ∙ e)ᗮ.reflection x

theorem planeReflection_contDiff (e : Plane) (s : ℝ) :
    ContDiff ℝ ⊤ (planeReflection e s) :=
  contDiff_const.add (ℝ ∙ e)ᗮ.reflection.contDiff

theorem planeReflection_formula {e : Plane} (he : ‖e‖ = 1) (s : ℝ) (x : Plane) :
    planeReflection e s x = x + (2 * (s - ⟪e, x⟫_ℝ)) • e := by
  have hp : x - ⟪e, x⟫_ℝ • e ∈ (ℝ ∙ e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [inner_sub_right, inner_smul_right, he]
  have hr := Submodule.reflection_mem_subspace_eq_self hp
  rw [map_sub, map_smul, Submodule.reflection_orthogonalComplement_singleton_eq_neg] at hr
  dsimp [planeReflection]
  rw [smul_neg, sub_neg_eq_add] at hr
  have hf : (ℝ ∙ e)ᗮ.reflection x = x - (2 * ⟪e, x⟫_ℝ) • e := by
    rw [mul_smul, two_smul]
    have hh := congrArg (fun z : Plane => z - ⟪e, x⟫_ℝ • e) hr
    simpa only [add_sub_cancel_right, sub_sub] using hh
  rw [hf]
  module

theorem planeReflection_fixed {e : Plane} (he : ‖e‖ = 1) {s : ℝ} {x : Plane}
    (hx : ⟪e, x⟫_ℝ = s) : planeReflection e s x = x := by
  rw [planeReflection_formula he, hx]
  simp

theorem planeReflection_coordinate {e : Plane} (he : ‖e‖ = 1) (s : ℝ) (x : Plane) :
    ⟪e, planeReflection e s x⟫_ℝ = 2 * s - ⟪e, x⟫_ℝ := by
  rw [planeReflection_formula he]
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
    mul_one]
  ring

theorem planeReflection_involutive {e : Plane} (he : ‖e‖ = 1) (s : ℝ) :
    Function.Involutive (planeReflection e s) := by
  intro x
  rw [planeReflection_formula he, planeReflection_coordinate he, planeReflection_formula he]
  module

theorem planeReflection_laplacian (e : Plane) (s : ℝ) (u : Plane → ℝ) (x : Plane) :
    Laplacian.laplacian (fun y => u (planeReflection e s y)) x =
      Laplacian.laplacian u (planeReflection e s x) := by
  have he := ((ℝ ∙ e)ᗮ.reflection).laplacian_comp
    (fun y : Plane => u ((2 * s) • e + y)) x
  change Laplacian.laplacian (fun y => u (planeReflection e s y)) x = _ at he
  rw [he]
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_add_left]
  rfl

/-- Reflection preserves the actual two Lane--Emden equations wherever the
reflected points lie in the original domain. -/
theorem Solution.reflected_equations {Ω : Domain} {p q : ℝ} (S : Solution Ω p q)
    (e : Plane) (s : ℝ) {x : Plane} (hx : planeReflection e s x ∈ Ω.region) :
    -Laplacian.laplacian (fun y => S.u (planeReflection e s y)) x =
        (S.v (planeReflection e s x)) ^ p ∧
      -Laplacian.laplacian (fun y => S.v (planeReflection e s y)) x =
        (S.u (planeReflection e s x)) ^ q := by
  simp only [planeReflection_laplacian]
  exact ⟨S.equation_u _ hx, S.equation_v _ hx⟩

end PlanarPDE.NormalizedBoundary
