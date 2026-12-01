import SharpCompactDiskPoisson
import LinearGraphOddEquation
import LinearCompactH2Representatives

set_option warningAsError true
set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace

namespace RadialPower.SharpSchauder

open ProjectedLinear ProjectionBoundaryRegularity ProjectionBoundaryGeometry ProjectionWeak

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem compact_graph_odd_principal_disk_poisson
    {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ)
    (hcχ : HasCompactSupport χ)
    {u g : E → ℝ}
    (hu : DeGiorgi.MemH01 u HP)
    (huc : HasCompactSupport u)
    (w : DeGiorgi.MemW1pWitness 2 u HP)
    (ht : DeGiorgi.MemH01 (fun x => w.weakGrad x 0) HP)
    (wd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) HP)
    (hg : MemLp g 2 (volume.restrict HP))
    (heq : ∀ φ, DeGiorgi.MemH01 φ HP →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ HP,
        (∫ x in HP,
          ⟪graphCoefficientField χ x (w.weakGrad x), wφ.weakGrad x⟫_ℝ) =
          ∫ x in HP, g x * φ x)
    {R : ℝ}
    (hs : tsupport (oddExtension u) ⊆ ball (0 : E) R)
    (F A B : E → ℝ)
    (hF : oddExtension
      (fun y => g y - deriv (deriv χ) (y 0) * w.weakGrad y 1)
        =ᵐ[volume] F)
    (hA : ∀ x ∈ tsupport (oddExtension u),
      A x = graphOddMixedCoefficient (deriv χ) x)
    (hB : ∀ x ∈ tsupport (oddExtension u), x 1 ≠ 0 →
      B x = graphOddNormalCoefficient (deriv χ) x) :
    let _wo := oddReflectionWitness hu w
    let wdo := oddH2DerivativeWitnesses hu w ht wd
    IsH01Poisson (ball (0 : E) R)
      (fun x =>
        F x + A x * (wdo 1).weakGrad x 0 +
          B x * (wdo 1).weakGrad x 1)
      (oddExtension u) := by
  dsimp only
  let wo := oddReflectionWitness hu w
  let wdo := oddH2DerivativeWitnesses hu w ht wd
  have hcompact := oddExtension_hasCompactSupport huc
  have actualEquation :=
    graph_oddH2_actual_equation hχ hcχ hu w ht wd hg heq
  have h10 :=
    compactH2Second_ae (tsupport (oddExtension u)) wo wdo hcompact
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) 1 0
  have h11 :=
    compactH2Second_ae (tsupport (oddExtension u)) wo wdo hcompact
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) 1 1
  have htrace :
      (fun x =>
        F x + A x * (wdo 1).weakGrad x 0 +
          B x * (wdo 1).weakGrad x 1)
        =ᵐ[volume]
      (fun x =>
        -((wdo 0).weakGrad x 0 + (wdo 1).weakGrad x 1)) := by
    filter_upwards [actualEquation, hF, h10, h11] with x he hf h10x h11x
    change
      -((wdo 0).weakGrad x 0 + (wdo 1).weakGrad x 1) =
        oddExtension
          (fun y => g y - deriv (deriv χ) (y 0) * w.weakGrad y 1) x +
          graphOddMixedCoefficient (deriv χ) x * (wdo 1).weakGrad x 0 +
          graphOddNormalCoefficient (deriv χ) x * (wdo 1).weakGrad x 1
      at he
    rw [hf] at he
    have hp :
        F x + A x * (wdo 1).weakGrad x 0 +
            B x * (wdo 1).weakGrad x 1 =
          F x +
            graphOddMixedCoefficient (deriv χ) x * (wdo 1).weakGrad x 0 +
            graphOddNormalCoefficient (deriv χ) x * (wdo 1).weakGrad x 1 := by
      by_cases hx : x ∈ tsupport (oddExtension u)
      · rw [hA x hx]
        by_cases haxis : x 1 = 0
        · have hz : (wdo 1).weakGrad x 1 = 0 := by
            dsimp only [wdo]
            rw [oddH2DerivativeWitnesses_one_one hu w ht wd x]
            simp [oddExtension, haxis]
          simp only [hz, mul_zero, add_zero]
        · rw [hB x hx haxis]
      · unfold compactH2Second at h10x h11x
        rw [indicator_of_notMem hx] at h10x h11x
        simp only [h10x, h11x, mul_zero, add_zero]
    exact hp.trans he.symm
  apply compactH2_isH01Poisson_of_trace isOpen_ball hcompact hs wo wdo
  have hr :
      (fun x =>
        F x + A x * (wdo 1).weakGrad x 0 +
          B x * (wdo 1).weakGrad x 1)
        =ᵐ[volume.restrict (ball (0 : E) R)]
      (fun x =>
        -((wdo 0).weakGrad x 0 + (wdo 1).weakGrad x 1)) :=
    ae_restrict_of_ae htrace
  filter_upwards [hr] with x hx
  simpa only [Fin.sum_univ_two, wdo] using hx

end RadialPower.SharpSchauder
