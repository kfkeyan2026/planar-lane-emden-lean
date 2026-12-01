import SharpOriginalSmallPrincipalRegularity
import SharpCompactGraphPrincipalEquation

set_option warningAsError true
set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace RadialPower.SharpSchauder

open ProjectedLinear ProjectionBoundaryRegularity ProjectionBoundaryGeometry
  ProjectionWeak SignedGreen DifferentialGeometry.Analysis

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem compact_graph_weak_holder_regularity
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (a b k : FlatHolderData α 1),
        ‖a‖ + ‖b‖ ≤ ε →
        ∀ {χ : ℝ → ℝ},
          ContDiff ℝ 2 χ →
          HasCompactSupport χ →
          ∀ {u g : E → ℝ},
            DeGiorgi.MemH01 u HP →
            HasCompactSupport u →
            ∀ w : DeGiorgi.MemW1pWitness 2 u HP,
              MemLp g 2 (volume.restrict HP) →
              (∀ φ, DeGiorgi.MemH01 φ HP →
                ∀ wφ : DeGiorgi.MemW1pWitness 2 φ HP,
                  (∫ x in HP,
                    ⟪graphCoefficientField χ x (w.weakGrad x),
                      wφ.weakGrad x⟫_ℝ) =
                    ∫ x in HP, g x * φ x) →
              tsupport (oddExtension u) ⊆ ball (0 : E) 3 →
              ContinuousOn (oddExtension u) (closedBall (0 : E) 3) →
              (oddExtension
                (fun y =>
                  g y - deriv (deriv χ) (y 0) * w.weakGrad y 1)
                =ᵐ[volume]
                (oddReflection (fun z => k.1 z) ∘ planeComplex)) →
              (∀ x ∈ tsupport (oddExtension u),
                oddReflection (fun z => a.1 z) (planeComplex x) =
                  graphOddMixedCoefficient (deriv χ) x) →
              (∀ x ∈ tsupport (oddExtension u), x 1 ≠ 0 →
                evenZeroReflection (fun z => b.1 z) (planeComplex x) =
                  graphOddNormalCoefficient (deriv χ) x) →
              (∀ x ∈ flatHalfDisk 2,
                ContDiffWithinAt ℝ 2 (oddExtension u ∘ planeComplex.symm)
                  {z : ℂ | 0 ≤ z.im} x) ∧
              (∀ x ∈ flatHalfDisk 2,
                |(oddExtension u ∘ planeComplex.symm) x| +
                    ‖fderivWithin ℝ (oddExtension u ∘ planeComplex.symm)
                      {z : ℂ | 0 ≤ z.im} x‖ +
                    ‖iteratedFDerivWithin ℝ 2
                      (oddExtension u ∘ planeComplex.symm)
                      {z : ℂ | 0 ≤ z.im} x‖ ≤
                  C * ‖k‖) ∧
              (∀ x ∈ flatHalfDisk 2, ∀ y ∈ flatHalfDisk 2,
                ‖iteratedFDerivWithin ℝ 2
                    (oddExtension u ∘ planeComplex.symm)
                    {z : ℂ | 0 ≤ z.im} x -
                  iteratedFDerivWithin ℝ 2
                    (oddExtension u ∘ planeComplex.symm)
                    {z : ℂ | 0 ≤ z.im} y‖ ≤
                  C * ‖k‖ * ‖x - y‖ ^ (α : ℝ)) := by
  obtain ⟨ε, C, hε, hC, hreg⟩ :=
    original_small_principal_disk_regularity hα hα1
  refine ⟨ε, C, hε, hC, ?_⟩
  intro a b k hab χ hχ hcχ u g hu huc w hg heq hs hc hF hA hB
  have ht := compact_graph_poisson_tangential_memH01 hχ hcχ hu w hg heq
  have hd := compact_graph_poisson_H2 hχ hcχ hu w hg heq
  let wd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP :=
    fun i => (hd i).someWitness
  let wo := oddReflectionWitness hu w
  let wdo := oddH2DerivativeWitnesses hu w ht wd
  let wr : DeGiorgi.MemW1pWitness 2
      (oddExtension u) (ball (0 : E) 3) :=
    wo.restrict isOpen_ball (subset_univ _)
  let wdr : ∀ j : Fin 2,
      DeGiorgi.MemW1pWitness 2
        (fun x => wr.weakGrad x j) (ball (0 : E) 3) :=
    fun j => (wdo j).restrict isOpen_ball (subset_univ _)
  have hp :=
    compact_graph_odd_principal_disk_poisson
      hχ hcχ hu huc w ht wd hg heq hs
      (oddReflection (fun z => k.1 z) ∘ planeComplex)
      (oddReflection (fun z => a.1 z) ∘ planeComplex)
      (evenZeroReflection (fun z => b.1 z) ∘ planeComplex)
      hF hA hB
  exact hreg a b k hab (oddExtension u) wr wdr hc hp

end RadialPower.SharpSchauder
