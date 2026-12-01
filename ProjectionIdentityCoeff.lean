import DifferentialGeometry.External.DeGiorgi.WeakFormulation.BilinearForm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

noncomputable section

namespace RadialPower.ProjectionWeak

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem matMulE_identity (ζ : Plane) :
    DeGiorgi.matMulE (1 : Matrix (Fin 2) (Fin 2) ℝ) ζ = ζ := by
  simp [DeGiorgi.matMulE]

def identityCoeff (Ω : Set Plane) : DeGiorgi.EllipticCoeff 2 Ω where
  a := fun _ => 1
  lam := 1
  Λ := 1
  measurable_comp := by
    intro i j
    exact measurable_const
  hlam := by
    norm_num
  hΛ := le_rfl
  coercive := by
    filter_upwards [] with x
    intro ξ
    simp [matMulE_identity]
  coercive_inv := by
    filter_upwards [] with x
    intro ξ
    simp [matMulE_identity]

theorem identityCoeff_action (Ω : Set Plane) (x ζ : Plane) :
    DeGiorgi.matMulE ((identityCoeff Ω).a x) ζ = ζ := by
  change DeGiorgi.matMulE (1 : Matrix (Fin 2) (Fin 2) ℝ) ζ = ζ
  exact matMulE_identity ζ

theorem identityCoeff_bilinear {Ω : Set Plane} {u v : Plane → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hv : DeGiorgi.MemW1pWitness 2 v Ω) :
    DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hu hv =
      ∫ x in Ω, ⟪hu.weakGrad x, hv.weakGrad x⟫_ℝ := by
  simp only [DeGiorgi.bilinFormOfCoeff,
    DeGiorgi.bilinFormIntegrandOfCoeff, identityCoeff_action]

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.matMulE_identity
#print axioms RadialPower.ProjectionWeak.identityCoeff
#print axioms RadialPower.ProjectionWeak.identityCoeff_action
#print axioms RadialPower.ProjectionWeak.identityCoeff_bilinear
