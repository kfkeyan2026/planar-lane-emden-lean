import NonlinearScaledGradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Quantitative interior gradient control from value and actual Laplacian
bounds only, with a constant fixed before the function and the target set. -/
theorem interior_gradient_bound_from_values {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω S : Set Plane),
      (∀ x ∈ S, ball x (2*r) ⊆ Ω) →
      ∀ (u : Plane → ℝ), ContDiffOn ℝ 2 u Ω →
      ∀ M : ℝ, 0 ≤ M → (∀ y ∈ Ω, |u y| ≤ M) →
      (∀ y ∈ Ω, |Laplacian.laplacian u y| ≤ M) →
      ∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ C*M := by
  obtain ⟨C,hC,hest⟩ := RadialPower.NonlinearFixedPoint.actual_scaled_interior_gradient_bound
  refine ⟨C*(1+r^2)/r,by positivity,?_⟩
  intro Ω S hS u hu M hM hv hΔ x hx
  have hball : ball x r ⊆ Ω := (ball_subset_ball (by linarith : r ≤ 2*r)).trans (hS x hx)
  have hMle : M ≤ (1+r^2)*M := by nlinarith [sq_nonneg r]
  have hb := hest u x r ((1+r^2)*M) hr (by positivity) (hu.mono (hS x hx))
    (fun y hy => (hv y (hball hy)).trans hMle) (by
      intro y hy
      have hd := mul_le_mul_of_nonneg_left (hΔ y (hball hy)) (sq_nonneg r)
      nlinarith)
  have hg : r*‖fderiv ℝ u x‖ ≤ C*((1+r^2)*M) := by linarith [abs_nonneg (u x)]
  have hdiv := (le_div_iff₀ hr).mpr (by simpa only [mul_comm r] using hg)
  exact hdiv.trans_eq (by ring)

/-- Uniform convergence of values and Laplacians on a fixed larger region
implies uniform convergence of the actual interior derivatives. -/
theorem uniform_interior_gradient_decay {Ω S : Set Plane} {r : ℝ} (hr : 0 < r)
    (hS : ∀ x ∈ S, ball x (2*r) ⊆ Ω)
    (u : ℕ → Plane → ℝ) (hu : ∀ n, ContDiffOn ℝ 2 (u n) Ω)
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω, |u n x| < ε)
    (hΔ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Ω, |Laplacian.laplacian (u n) x| < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, ‖fderiv ℝ (u n) x‖ < ε := by
  obtain ⟨C,hC,hest⟩ := interior_gradient_bound_from_values hr
  intro ε hε
  have he : 0 < ε/(2*C) := by positivity
  filter_upwards [hv _ he,hΔ _ he] with n hn hm x hx
  have hb := hest Ω S hS (u n) (hu n) (ε/(2*C)) he.le
    (fun y hy => (hn y hy).le) (fun y hy => (hm y hy).le) x hx
  have hq : C*(ε/(2*C))=ε/2 := by field_simp
  rw [hq] at hb
  exact hb.trans_lt (by linarith)

end PlanarArxiv.Concentration
