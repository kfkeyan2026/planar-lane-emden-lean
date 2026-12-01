import ReducedVectorPohozaev
import LinearTestingWeightIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem other_core_weight_zero_closed {ρ : ℝ} (hρ : 0 < ρ) {χ : ℝ → ℝ}
    (hcut : ∀ s,2*ρ ≤ s → χ s=0) {ξ ζ x : E}
    (hsep : Disjoint (ball ξ (4*ρ)) (ball ζ (4*ρ)))
    (hx : x∈closedBall ξ (3*ρ)) (δ : ℝ) (j : Fin 2) :
    translationTestingWeight χ δ ζ j x=0 := by
  have hx' : x∈ball ξ (4*ρ) :=
    closedBall_subset_ball (by linarith) hx
  have hn : x∉ball ζ (4*ρ) := fun hh => Set.disjoint_left.mp hsep hx' hh
  have hr : 4*ρ ≤ ‖x-ζ‖ := le_of_not_gt (by simpa only [mem_ball,dist_eq_norm] using hn)
  simp only [translationTestingWeight,hcut _ (by linarith),zero_mul]

theorem projected_source_eq_own_core {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {χ : ℝ → ℝ} (hcut : ∀ s,2*ρ ≤ s → χ s=0) {ξ : Fin N → E}
    (hsep : ∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (δ : Fin N → ℝ) (c : Fin N×Fin 2 → ℝ) (i : Fin N) {x : E}
    (hx : x∈closedBall (ξ i) (3*ρ)) :
    (∑ j : Fin N×Fin 2,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x)=
      ∑ l : Fin 2,c (i,l)*translationTestingWeight χ (δ i) (ξ i) l x := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_single i
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro l _
    rw [other_core_weight_zero_closed hρ hcut (hsep i j (Ne.symm hji)) hx,mul_zero]
  · simp

/-- The original rho/2rho cutoff and 4rho geometric separation eliminate
all other centers, retaining exactly the original two multipliers. -/
theorem local_force_multiplier {N : ℕ} {p q ρ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hρ : 0 < ρ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hcut : ∀ s,2*ρ ≤ s → χ s=0) {ξ : Fin N → E}
    (hsep : ∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (δ : Fin N → ℝ) (c : Fin N×Fin 2 → ℝ) (i : Fin N) {u v : E → ℝ}
    (hu : ∀ x∈closedBall (ξ i) (3*ρ),ContDiffAt ℝ 2 u x)
    (hv : ∀ x∈closedBall (ξ i) (3*ρ),ContDiffAt ℝ 2 v x)
    (hpu : ∀ x∈closedBall (ξ i) (3*ρ),-Laplacian.laplacian u x=(max (v x) 0)^p+
      ∑ j,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x)
    (hpv : ∀ x∈closedBall (ξ i) (3*ρ),-Laplacian.laplacian v x=(max (u x) 0)^q+
      ∑ j,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x) :
    nonlinearForce p q u v (ξ i) (3*ρ)=
      -(∑ l : Fin 2,c (i,l) • ∫ x in closedBall (ξ i) (3*ρ),
        translationTestingWeight χ (δ i) (ξ i) l x •
          (DeGiorgi.smoothGradField u x+DeGiorgi.smoothGradField v x)) := by
  have hQ : Continuous (fun x:E =>
      ∑ j : Fin N×Fin 2,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x) :=
    continuous_finsetSum _ (fun j _ =>
      (translationTestingWeight_continuous hχ (δ j.1) (ξ j.1) j.2).const_mul (c j))
  rw [local_cross_pohozaev_vector hp hq (by positivity) hu hv hQ.continuousOn hpu hpv]
  congr 1
  have hDu : ContinuousOn (DeGiorgi.smoothGradField u) (closedBall (ξ i) (3*ρ)) :=
    fun x hx => (smoothGradField_continuousAt_of_contDiffAt
      ((hu x hx).of_le (by norm_num))).continuousWithinAt
  have hDv : ContinuousOn (DeGiorgi.smoothGradField v) (closedBall (ξ i) (3*ρ)) :=
    fun x hx => (smoothGradField_continuousAt_of_contDiffAt
      ((hv x hx).of_le (by norm_num))).continuousWithinAt
  have hi (l : Fin 2) : IntegrableOn (fun x => c (i,l) •
      (translationTestingWeight χ (δ i) (ξ i) l x •
        (DeGiorgi.smoothGradField u x+DeGiorgi.smoothGradField v x)))
      (closedBall (ξ i) (3*ρ)) :=
    (((translationTestingWeight_continuous hχ (δ i) (ξ i) l).continuousOn.smul
      (hDu.add hDv)).const_smul (c (i,l))).integrableOn_compact (isCompact_closedBall _ _)
  calc
    _ = ∫ x in closedBall (ξ i) (3*ρ),∑ l : Fin 2,c (i,l) •
        (translationTestingWeight χ (δ i) (ξ i) l x •
          (DeGiorgi.smoothGradField u x+DeGiorgi.smoothGradField v x)) := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      dsimp only
      rw [projected_source_eq_own_core hρ hcut hsep δ c i hx,Finset.sum_smul]
      simp only [smul_smul]
    _ = _ := by
      rw [integral_finsetSum _ (fun l _ => hi l)]
      simp only [integral_smul]

end RadialPower.ReducedEquations
