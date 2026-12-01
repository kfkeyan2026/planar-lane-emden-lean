import LinearPoissonScaling
import LinearActualCommonDilation
import LinearStarGaugeScaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem matchedMultiplierSource_const_mul {N:ℕ} (χ:ℝ→ℝ) (p κ:ℝ)
    (ξ:Fin N→E) (z:Fin N→ℝ×ℝ) (c:Fin N×Fin 2→ℝ) (a:ℝ) (x:E) :
    matchedMultiplierSource χ p κ ξ z (fun j=>a*c j) x =
      a*matchedMultiplierSource χ p κ ξ z c x := by
  simp only [matchedMultiplierSource,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The original physical coefficients and matching data remain fixed when
both solutions, both forcing functions and every multiplier are scaled. -/
theorem actual_projected_system_const_mul {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ:ℝ) (hp:1<p) (hq:1<κ*p) (ξ:Fin N→E) (z:Fin N→ℝ×ℝ)
    (RU RV:Fin N→E→ℝ) (χ:ℝ→ℝ) (c:Fin N×Fin 2→ℝ) (u v f g:E→ℝ)
    (hu:IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*v x+
      (f x+matchedMultiplierSource χ p κ ξ z c x)) u)
    (hv:IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*u x+
      (g x+matchedMultiplierSource χ p κ ξ z c x)) v) (a:ℝ) :
    IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV x*(a*v x)+
      (a*f x+matchedMultiplierSource χ p κ ξ z (fun j=>a*c j) x)) (fun x=>a*u x) ∧
    IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU x*(a*u x)+
      (a*g x+matchedMultiplierSource χ p κ ξ z (fun j=>a*c j) x)) (fun x=>a*v x) := by
  constructor
  · convert hu.const_mul hΩ a using 1
    funext x
    rw [matchedMultiplierSource_const_mul]
    ring
  · convert hv.const_mul hΩ a using 1
    funext x
    rw [matchedMultiplierSource_const_mul]
    ring

/-- Every literal finite-domain orthogonality integral stays zero under
the same common scalar multiplication of the two unknowns. -/
theorem actual_finite_orthogonality_const_mul {N:ℕ} (Ω:Set E) (χ:ℝ→ℝ)
    (δ:Fin N→ℝ) (ξ:Fin N→E) (u v:E→ℝ)
    (ho:∀(i:Fin N) (j:Fin 2),(∫x in Ω,
      translationTestingWeight χ (δ i) (ξ i) j x*(u x+v x))=0) (a:ℝ) :
    ∀(i:Fin N) (j:Fin 2),(∫x in Ω,
      translationTestingWeight χ (δ i) (ξ i) j x*(a*u x+a*v x))=0 := by
  intro i j
  have he:(fun x=>translationTestingWeight χ (δ i) (ξ i) j x*(a*u x+a*v x))=
      (fun x=>a*(translationTestingWeight χ (δ i) (ξ i) j x*(u x+v x))) := by
    funext x
    ring
  rw [he,integral_const_mul,ho,mul_zero]

theorem pair_abs_const_mul (a u v:ℝ) : |a*u|+|a*v|=|a| * (|u|+|v|) := by
  rw [abs_mul,abs_mul]
  ring

theorem multiplier_abs_sum_const_mul {I:Type*} [Fintype I] (c:I→ℝ) (a:ℝ) :
    (∑j,|a*c j|)=|a| * (∑j,|c j|) := by
  simp only [abs_mul,Finset.mul_sum]

end RadialPower.LinearInverse
