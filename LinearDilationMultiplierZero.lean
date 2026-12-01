import LinearMatchedDilationFlux
import LinearRadialWeightZero
import LinearActualKernelRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The own-bubble multiplier vanishes by genuine radial oddness; each
other-bubble multiplier is pointwise zero by its actual cutoff support. -/
theorem physical_all_multiplier_radial_zero {n : ℕ} {χ : ℝ → ℝ}
    (hχ : Continuous χ) {T R : ℝ} (hcut : ∀r,T ≤ r → χ r=0)
    (δ : Fin n → ℝ) (ξ : Fin n → Plane) (i : Fin n)
    (hdis : ∀j : Fin n,j≠i → Disjoint (Metric.closedBall (ξ i) R) (Metric.ball (ξ j) T))
    (c : Fin n×Fin 2 → ℝ) {S : Plane → ℝ}
    (hS : ContinuousOn S (Metric.closedBall (ξ i) R))
    (hrad : ∀x y : Plane,‖x-ξ i‖=‖y-ξ i‖ → S x=S y) :
    IntegrableOn (fun x => (∑j : Fin n×Fin 2,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x)*S x)
      (Metric.closedBall (ξ i) R) ∧
    (∫x in Metric.closedBall (ξ i) R,
      (∑j : Fin n×Fin 2,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x)*S x)=0 := by
  classical
  have hqi (j : Fin n×Fin 2) : IntegrableOn
      (fun x => translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x*S x) (Metric.closedBall (ξ i) R) :=
    ((translationTestingWeight_continuous hχ _ _ _).continuousOn.mul hS).integrableOn_compact
      (isCompact_closedBall _ _)
  have hqzero (j : Fin n×Fin 2) :
      (∫x in Metric.closedBall (ξ i) R,translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x*S x)=0 := by
    by_cases hj : j.1=i
    · simpa only [hj] using (physical_radial_translation_weight_zero hχ (δ i) (ξ i) j.2 R hS hrad).2
    · have he (x : Plane) (hx : x∈Metric.closedBall (ξ i) R) :
          translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x*S x=0 := by
        have hn : x∉Metric.ball (ξ j.1) T := fun hz => Set.disjoint_left.mp (hdis j.1 hj) hx hz
        have hd : T ≤ ‖x-ξ j.1‖ := le_of_not_gt (by simpa only [Metric.mem_ball,dist_eq_norm] using hn)
        simp only [translationTestingWeight,hcut _ hd,zero_mul]
      calc
        _ = ∫_x in Metric.closedBall (ξ i) R,(0:ℝ) := setIntegral_congr_fun measurableSet_closedBall he
        _ = 0 := integral_zero _ _
  have hi : IntegrableOn
      (fun x => ∑j : Fin n×Fin 2,c j*(translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x*S x))
      (Metric.closedBall (ξ i) R) := integrable_finsetSum _ (fun j _ => (hqi j).const_mul (c j))
  constructor
  · simpa only [Finset.sum_mul,mul_assoc] using hi
  · simp_rw [Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum Finset.univ (fun j _ => (hqi j).const_mul (c j))]
    simp only [integral_const_mul,hqzero,mul_zero,Finset.sum_const_zero]

/-- Every literal multiplier paired with either actual matched finite-p
dilation has a genuine integral equal to zero. -/
theorem matched_dilation_all_multiplier_zero {n : ℕ} (p κ : ℝ)
    (hp : 1 < p) (hq : 1 < κ*p) (hp2 : 2 < p) (hq2 : 2 < κ*p)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {T R : ℝ} (hcut : ∀r,T ≤ r → χ r=0)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (i : Fin n)
    (hdis : ∀j : Fin n,j≠i → Disjoint (Metric.closedBall (ξ i) R) (Metric.ball (ξ j) T))
    (c : Fin n×Fin 2 → ℝ) :
    let Su := matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i)
    let Sv := matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i)
    IntegrableOn (fun x => matchedMultiplierSource χ p κ ξ z c x*Su x) (Metric.closedBall (ξ i) R) ∧
    IntegrableOn (fun x => matchedMultiplierSource χ p κ ξ z c x*Sv x) (Metric.closedBall (ξ i) R) ∧
    (∫x in Metric.closedBall (ξ i) R,matchedMultiplierSource χ p κ ξ z c x*Su x)=0 ∧
    (∫x in Metric.closedBall (ξ i) R,matchedMultiplierSource χ p κ ξ z c x*Sv x)=0 := by
  have hC := actual_matched_dilation_equations p κ hp hq hp2 hq2 ξ z i
  have hRad := matched_dilations_radial p κ hp hq (z i).2 (z i).1 (ξ i)
  have hU := physical_all_multiplier_radial_zero hχ hcut
    (fun j => Real.exp (-(p*concentrationRate κ+(z j).1))) ξ i hdis c hC.1.continuous.continuousOn
    (fun x y he => (hRad x y he).1)
  have hV := physical_all_multiplier_radial_zero hχ hcut
    (fun j => Real.exp (-(p*concentrationRate κ+(z j).1))) ξ i hdis c hC.2.1.continuous.continuousOn
    (fun x y he => (hRad x y he).2)
  exact ⟨hU.1,hV.1,hU.2,hV.2⟩

end RadialPower.ProjectedLinear
