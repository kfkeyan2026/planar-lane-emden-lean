import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Defs

set_option autoImplicit false
noncomputable section
open Set

namespace RadialPower.CenterSelection

/-- The literal canonical conversion between the 4.33 finite-coordinate
simplex used by singular homology and the finitely-supported barycentric
simplex used by the pinned 4.35 user library. -/
def simplexCoordinateEquiv (ι : Type*) [Fintype ι] :
    stdSimplex ℝ ι ≃ Convexity.StdSimplex ℝ ι where
  toFun x := {
    weights := Finsupp.equivFunOnFinite.symm x.val
    nonneg i := by simpa using x.property.1 i
    total := by simpa [Finsupp.sum_fintype] using x.property.2 }
  invFun x := ⟨x.weights, x.weights_nonneg, by
    simpa [Finsupp.sum_fintype] using x.total⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by ext i; simp

@[simp]
theorem simplexCoordinateEquiv_weights {ι : Type*} [Fintype ι]
    (x : stdSimplex ℝ ι) (i : ι) :
    (simplexCoordinateEquiv ι x).weights i = x.val i := by
  simp [simplexCoordinateEquiv]

/-- The topology used on the new simplex is exactly its barycentric
coordinate topology, whose embedding characterizes the upstream topology. -/
abbrev barycentricCoordinateTopology (ι : Type*) [Fintype ι] :
    TopologicalSpace (Convexity.StdSimplex ℝ ι) :=
  TopologicalSpace.induced (fun x : Convexity.StdSimplex ℝ ι =>
    (x.weights : ι → ℝ)) inferInstance

def simplexCoordinateHomeomorph (ι : Type*) [Fintype ι] :
    letI := barycentricCoordinateTopology ι
    stdSimplex ℝ ι ≃ₜ Convexity.StdSimplex ℝ ι := by
  letI := barycentricCoordinateTopology ι
  exact {
    toEquiv := simplexCoordinateEquiv ι
    continuous_toFun := by
      apply continuous_induced_rng.mpr
      have he : (fun x : stdSimplex ℝ ι =>
          ((simplexCoordinateEquiv ι x).weights : ι → ℝ)) = Subtype.val := by
        funext x i
        simp
      change Continuous (fun x : stdSimplex ℝ ι =>
        ((simplexCoordinateEquiv ι x).weights : ι → ℝ))
      rw [he]
      exact continuous_subtype_val
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact continuous_induced_dom }

/-- Every actual affine barycentric combination is unchanged. -/
theorem simplexCoordinateEquiv_affine {ι E : Type*} [Fintype ι]
    [AddCommMonoid E] [Module ℝ E] (x : stdSimplex ℝ ι) (v : ι → E) :
    (∑ i, (simplexCoordinateEquiv ι x).weights i • v i) =
      ∑ i, x.val i • v i := by simp

theorem simplexCoordinateEquiv_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) (x : stdSimplex ℝ ι) :
    simplexCoordinateEquiv κ (stdSimplex.map f x) =
      Convexity.StdSimplex.map f (simplexCoordinateEquiv ι x) := by
  ext j
  rfl

end RadialPower.CenterSelection
