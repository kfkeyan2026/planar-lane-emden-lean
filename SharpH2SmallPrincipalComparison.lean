import SharpH2SmallPrincipalUniqueness
import SignedGreenPoissonAddition
import LinearDirichletData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open MeasureTheory Set Filter

namespace RadialPower.SharpSchauder

open ProjectionBoundaryRegularity
open ProjectionBoundaryRegularity.ClassicalBridge
open ProjectionWeak SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- H2 solutions with common forcing and small measurable principal
coefficients agree almost everywhere. The threshold depends only on Ω. -/
theorem small_principal_H2_solutions_unique {Ω : Set E}
    (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (u v g a b : E → ℝ)
        (wu : DeGiorgi.MemW1pWitness 2 u Ω)
        (wdu : ∀ j : Fin 2,
          DeGiorgi.MemW1pWitness 2 (fun x => wu.weakGrad x j) Ω)
        (wv : DeGiorgi.MemW1pWitness 2 v Ω)
        (wdv : ∀ j : Fin 2,
          DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) Ω),
        AEStronglyMeasurable a (volume.restrict Ω) →
        AEStronglyMeasurable b (volume.restrict Ω) →
        (∀ᵐ x ∂volume.restrict Ω, |a x| ≤ ε ∧ |b x| ≤ ε) →
        IsH01Poisson Ω
          (fun x =>
            g x + a x * (wdu 1).weakGrad x 0 +
              b x * (wdu 1).weakGrad x 1) u →
        IsH01Poisson Ω
          (fun x =>
            g x + a x * (wdv 1).weakGrad x 0 +
              b x * (wdv 1).weakGrad x 1) v →
        u =ᵐ[volume.restrict Ω] v := by
  obtain ⟨ε, hε, hzero⟩ :=
    small_principal_H2_solution_eq_zero hΩ hb hgraph
  refine ⟨ε, hε, ?_⟩
  intro u v g a b wu wdu wv wdv ha hb' hab hu hv

  let wDiff :
      DeGiorgi.MemW1pWitness 2
        (fun x => u x + (-1 : ℝ) * v x) Ω :=
    wu.add (wv.smul (-1))

  let wdDiff :
      ∀ j : Fin 2,
        DeGiorgi.MemW1pWitness 2
          (fun x => wDiff.weakGrad x j) Ω := by
    intro j
    change DeGiorgi.MemW1pWitness 2
      (fun x => wu.weakGrad x j + (-1 : ℝ) * wv.weakGrad x j) Ω
    exact (wdu j).add ((wdv j).smul (-1))

  have hDiff :
      IsH01Poisson Ω
        (fun x =>
          a x * (wdDiff 1).weakGrad x 0 +
            b x * (wdDiff 1).weakGrad x 1)
        (fun x => u x + (-1 : ℝ) * v x) := by
    have hAdd :=
      isH01Poisson_add hΩ hu
        (ProjectedLinear.isH01Poisson_smul hΩ hv (-1))
    convert hAdd using 1
    ext x
    change
      a x * ((wdu 1).weakGrad x 0 +
        (-1 : ℝ) * (wdv 1).weakGrad x 0) +
      b x * ((wdu 1).weakGrad x 1 +
        (-1 : ℝ) * (wdv 1).weakGrad x 1) =
      (g x + a x * (wdu 1).weakGrad x 0 +
        b x * (wdu 1).weakGrad x 1) +
      (-1 : ℝ) * (g x + a x * (wdv 1).weakGrad x 0 +
        b x * (wdv 1).weakGrad x 1)
    ring

  have hz :
      (fun x => u x + (-1 : ℝ) * v x)
        =ᵐ[volume.restrict Ω] 0 :=
    hzero _ a b wDiff wdDiff ha hb' hab hDiff
  filter_upwards [hz] with x hx
  change u x + (-1 : ℝ) * v x = 0 at hx
  linarith

end RadialPower.SharpSchauder
