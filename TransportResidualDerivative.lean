import ResidualProjectionIdentity
import NonlinearPhysicalSecondDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace RadialPower.Residual
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exact differentiation of the literal cell-source residual, including
positive-part thresholds of individual cells. -/
theorem finite_source_residual_hasDerivAt {n : ℕ} {p t₀ : ℝ} (hp : 1 < p)
    {u : Fin n → ℝ → ℝ} {v : ℝ → ℝ} {du : Fin n → ℝ} {dv : ℝ}
    (hu : ∀ j, HasDerivAt (u j) (du j) t₀) (hv : HasDerivAt v dv t₀) :
    HasDerivAt (fun t => (∑ j, (max (u j t) 0)^p) - (v t)^p)
      ((∑ j, p*(max (u j t₀) 0)^(p-1)*du j) - p*(v t₀)^(p-1)*dv) t₀ := by
  have hd (j : Fin n) := (positive_part_power_hasDerivAt hp (u j t₀)).comp t₀ (hu j)
  have hs := HasDerivAt.sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hd j)
  convert! hs.sub (hv.rpow_const (Or.inr hp.le)) using 1
  · ext t
    simp only [Pi.sub_apply, Finset.sum_apply, Function.comp_apply]
  · ring

/-- Differentiating the original Laplacian residual uses the actual weak
projection equations at nearby parameters. No derivative of the Laplacian
or of the residual is an input. The evaluation point may move. -/
theorem weak_projection_residual_hasDerivAt {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) {p t₀ : ℝ} (hp : 1 < p)
    (u P : Fin n → ℝ → E → ℝ) (v : ℝ → E → ℝ) (x : ℝ → E)
    (hnear : ∀ᶠ t in 𝓝 t₀, x t ∈ Ω ∧ ∀ j,
      ContinuousOn (fun y => (max (u j t y) 0)^p) Ω ∧
      IsH01Poisson Ω (fun y => (max (u j t y) 0)^p) (P j t) ∧
      ContDiffOn ℝ 2 (P j t) (closure Ω))
    (du : Fin n → ℝ) (dv : ℝ)
    (hu : ∀ j, HasDerivAt (fun t => u j t (x t)) (du j) t₀)
    (hv : HasDerivAt (fun t => v t (x t)) dv t₀) :
    HasDerivAt (fun t => -Laplacian.laplacian (fun y => ∑ j, P j t y) (x t) -
      (v t (x t))^p)
      ((∑ j, p*(max (u j t₀ (x t₀)) 0)^(p-1)*du j) -
        p*(v t₀ (x t₀))^(p-1)*dv) t₀ := by
  have he : (fun t => -Laplacian.laplacian (fun y => ∑ j, P j t y) (x t) -
      (v t (x t))^p) =ᶠ[𝓝 t₀]
      (fun t => (∑ j, (max (u j t (x t)) 0)^p) - (v t (x t))^p) := by
    filter_upwards [hnear] with t ht
    rw [classical_weak_poisson_sum hΩ (fun j y => (max (u j t y) 0)^p)
      (fun j => P j t) (fun j => (ht.2 j).1) (fun j => (ht.2 j).2.1)
      (fun j => (ht.2 j).2.2) (x t) ht.1]
  exact (finite_source_residual_hasDerivAt hp hu hv).congr_of_eventuallyEq he

/-- Core cancellation for the derivative, separating the small difference
of the two potentials from the difference of the transported functions. -/
theorem transported_residual_core_split {n : ℕ} (A : Fin n → ℝ)
    (B : ℝ) (du : Fin n → ℝ) (dv : ℝ) (i : Fin n) :
    (∑ j, A j*du j)-B*dv =
      (A i-B)*du i+B*(du i-dv)+∑ j ∈ Finset.univ.erase i, A j*du j := by
  classical
  rw [finite_source_difference_split (fun j => A j*du j) (B*dv) i]
  ring

end RadialPower.Residual
