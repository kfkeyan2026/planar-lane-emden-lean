import LinearDilationFixedAnnulus
import LinearPhysicalDiskGreen
import LinearActualCommonDilation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- These are the actual finite-p sphere weights at a fixed physical
radius, evaluated directly from the uniform annulus theorem. -/
theorem actual_dilation_sphere_weights_limit {k₀ k₁ m l r H κ₀ R : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l r) (hk₀ : 0<k₀)
    (hk : k₀≤k₁) (hm : 2 < m) (hH : 0≤H) (hR : 0<R)
    {p κ t ell : ℕ→ℝ} (hp : Tendsto p atTop atTop)
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hκI : ∀n,κ n∈Icc k₀ k₁)
    (hκ₀ : 0<κ₀) (ht : ∀n,|t n|≤H) (hell : ∀n,|ell n|≤H)
    (hp1 : ∀n,1<p n) (hq1 : ∀n,1<κ n*p n) (ξ : ℕ→E) :
    Tendsto (fun n=>matchedDilationU (p n) (κ n) (hp1 n) (hq1 n)
      (t n) (ell n) (ξ n) (physicalCircle (ξ n) R 0)) atTop
      (𝓝 (-translationCoefficientU κ₀*radialA κ₀)) ∧
    Tendsto (fun n=>matchedDilationV (p n) (κ n) (hp1 n) (hq1 n)
      (t n) (ell n) (ξ n) (physicalCircle (ξ n) R 0)) atTop
      (𝓝 (-translationCoefficientV κ₀*radialB κ₀)) := by
  have hh := actual_dilations_fixed_annulus_limit (d:=R) (R:=R) hJ hk₀ hk hm hH hR
    hp hκ hκI hκ₀ ht hell hp1 hq1 ξ
  let y : E := complexPlaneIsometry (Complex.polarCoord.symm (R,0))
  have hy : ‖y‖=R := by
    dsimp [y]
    rw [complexPlaneIsometry.norm_map]
    simp [Complex.polarCoord_symm_apply,abs_of_pos hR]
  have hmem : y∈{y:E | R≤‖y‖ ∧ ‖y‖≤R} := ⟨hy.ge,hy.le⟩
  constructor
  · simpa only [physicalCircle,physicalComplexChart,y,neg_mul] using hh.1.tendsto_at hmem
  · simpa only [physicalCircle,physicalComplexChart,y,neg_mul] using hh.2.tendsto_at hmem

/-- Evaluating the same physical blowup limit at the actual center gives
the factor 2 in both components, including the original origin. -/
theorem actual_bubble_center_values {N : ℕ} {p κ : ℕ→ℝ} {κ₀ M γ : ℝ}
    {ξ : ℕ→Fin N→E} {z : ℕ→Fin N→ℝ×ℝ} {u v : ℕ→E→ℝ}
    {i : Fin N} {φ : ℕ→ℕ} {U V : E→ℝ}
    (hlim : ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ U V)
    (hdil : ∀x,
      U x=translationCoefficientU κ₀*γ*(2+fderiv ℝ
        (fun y:E=>(RadialShooting.globalSolution (massRatioParameter RadialShooting.globalSolution κ₀)).u ‖y‖) x x) ∧
      V x=translationCoefficientV κ₀*γ*(2+fderiv ℝ
        (fun y:E=>(RadialShooting.globalSolution (massRatioParameter RadialShooting.globalSolution κ₀)).v ‖y‖) x x)) :
    Tendsto (fun n=>u (φ n) (ξ (φ n) i)) atTop (𝓝 (2*translationCoefficientU κ₀*γ)) ∧
    Tendsto (fun n=>v (φ n) (ξ (φ n) i)) atTop (𝓝 (2*translationCoefficientV κ₀*γ)) := by
  have hz : (0:E)∈Metric.closedBall 0 1 := Metric.mem_closedBall_self (by norm_num)
  have hU := (hlim.2.2.2.2.2 1).1.tendsto_at hz
  have hV := (hlim.2.2.2.2.2 1).2.1.tendsto_at hz
  rw [(hdil 0).1] at hU
  rw [(hdil 0).2] at hV
  simpa only [map_zero,add_zero,smul_zero,mul_comm,mul_left_comm,mul_assoc] using And.intro hU hV

end RadialPower.LinearInverse
