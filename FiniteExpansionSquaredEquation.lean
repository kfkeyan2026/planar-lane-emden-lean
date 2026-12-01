import FiniteExpansionRealLinearization
import RadialComplexImplicitEquation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

abbrev SquaredBranchParameter := (ℝ × ℝ) × ℝ

/-- Independent signed square roots of the two reciprocal exponents,
together with the real change in the first central value. -/
def squaredImplicitEquation (dU dV : ComplexPotentialData)
    (z : SquaredBranchParameter × ComplexProfilePair) : ComplexProfilePair :=
  (z.2.1+dV.squaredPotential (z.1.1.1,z.2.2)-dV.squaredPotential 0-
      z.1.2 • dU.reciprocalWeight,
    z.2.2+dU.squaredPotential (z.1.1.2,z.2.1)-dU.squaredPotential 0)

theorem squaredImplicitEquation_zero (dU dV : ComplexPotentialData) :
    squaredImplicitEquation dU dV 0 = 0 := by
  change ((0:LogProfileSpace)+dV.squaredPotential 0-dV.squaredPotential 0-
    (0:ℝ) • dU.reciprocalWeight,
    (0:LogProfileSpace)+dU.squaredPotential 0-dU.squaredPotential 0) = 0
  simp

theorem squaredImplicitEquation_zero_slice (dU dV : ComplexPotentialData) :
    (fun y => squaredImplicitEquation dU dV (0,y)) = squaredZeroSliceEquation dU dV := by
  funext y
  simp [squaredImplicitEquation,squaredZeroSliceEquation]

theorem squaredImplicitEquation_even_first (dU dV : ComplexPotentialData)
    (t u τ : ℝ) (y : ComplexProfilePair) :
    squaredImplicitEquation dU dV (((-t,u),τ),y) =
      squaredImplicitEquation dU dV (((t,u),τ),y) := by
  simp only [squaredImplicitEquation,dV.squaredPotential_even (t,y.2)]

theorem squaredImplicitEquation_even_second (dU dV : ComplexPotentialData)
    (t u τ : ℝ) (y : ComplexProfilePair) :
    squaredImplicitEquation dU dV (((t,-u),τ),y) =
      squaredImplicitEquation dU dV (((t,u),τ),y) := by
  simp only [squaredImplicitEquation,dU.squaredPotential_even (u,y.1)]

theorem squaredImplicitEquation_contDiffAt (dU dV : ComplexPotentialData) (N : ℕ)
    (hU : ContDiffAt ℝ N dU.squaredPotential 0)
    (hV : ContDiffAt ℝ N dV.squaredPotential 0) :
    ContDiffAt ℝ N (squaredImplicitEquation dU dV) 0 := by
  have h1 : ContDiffAt ℝ N
      (fun z : SquaredBranchParameter × ComplexProfilePair => z.2.1) 0 :=
    contDiffAt_snd.fst
  have h2 : ContDiffAt ℝ N
      (fun z : SquaredBranchParameter × ComplexProfilePair => z.2.2) 0 :=
    contDiffAt_snd.snd
  have ht : ContDiffAt ℝ N
      (fun z : SquaredBranchParameter × ComplexProfilePair => z.1.1.1) 0 :=
    contDiffAt_fst.fst.fst
  have hu : ContDiffAt ℝ N
      (fun z : SquaredBranchParameter × ComplexProfilePair => z.1.1.2) 0 :=
    contDiffAt_fst.fst.snd
  have hτ : ContDiffAt ℝ N
      (fun z : SquaredBranchParameter × ComplexProfilePair => z.1.2) 0 :=
    contDiffAt_fst.snd
  exact (((h1.add (hV.comp (f := fun z : SquaredBranchParameter × ComplexProfilePair =>
      (z.1.1.1,z.2.2)) 0 (ht.prodMk h2))).sub contDiffAt_const).sub
      (hτ.smul contDiffAt_const)).prodMk
    ((h2.add (hU.comp (f := fun z : SquaredBranchParameter × ComplexProfilePair =>
      (z.1.1.2,z.2.1)) 0 (hu.prodMk h1))).sub contDiffAt_const)

theorem squaredImplicitEquation_partial (dU dV : ComplexPotentialData)
    (hc : DifferentiableAt ℝ (squaredImplicitEquation dU dV) 0) :
    fderiv ℝ (squaredImplicitEquation dU dV) 0 ∘L
      ContinuousLinearMap.inr ℝ SquaredBranchParameter ComplexProfilePair =
      fderiv ℝ (squaredZeroSliceEquation dU dV) 0 := by
  have h := hc.hasFDerivAt.comp 0
    (ContinuousLinearMap.inr ℝ SquaredBranchParameter ComplexProfilePair).hasFDerivAt
  have he : squaredImplicitEquation dU dV ∘ Prod.mk 0 =
      squaredZeroSliceEquation dU dV := squaredImplicitEquation_zero_slice dU dV
  rw [he] at h
  exact h.fderiv.symm

theorem Solution.actual_squaredImplicitEquation_partial_invertible {s : ℝ}
    (sol : Solution s) (hs : FiniteMass sol)
    (hc : DifferentiableAt ℝ (squaredImplicitEquation (sol.complexPotentialDataU hs)
      (sol.complexPotentialDataV hs)) 0) :
    (fderiv ℝ (squaredImplicitEquation (sol.complexPotentialDataU hs)
      (sol.complexPotentialDataV hs)) 0 ∘L
      ContinuousLinearMap.inr ℝ SquaredBranchParameter ComplexProfilePair).IsInvertible := by
  rw [squaredImplicitEquation_partial _ _ hc]
  exact sol.actual_squared_zero_slice_invertible hs

end RadialShooting

#print axioms RadialShooting.squaredImplicitEquation_contDiffAt
#print axioms RadialShooting.squaredImplicitEquation_partial
#print axioms RadialShooting.Solution.actual_squaredImplicitEquation_partial_invertible
