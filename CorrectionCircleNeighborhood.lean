import CorrectionWeakBallC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.TransportCorrection
open ProjectedLinear ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem integration_circle_neighborhood_geometry {N : ℕ} {Ω : Set E}
    {ρ : ℝ} (hρ : 0 < ρ) (ξ : Fin N → E)
    (hinside : ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i : Fin N) {x : E} (hx : |‖x-ξ i‖-3*ρ| < ρ/8) :
    ball x (ρ/8) ⊆ Ω ∧
      ∀ y ∈ ball x (ρ/8), ‖y-ξ i‖ < 13*ρ/4 ∧ ∀ j, 2*ρ ≤ ‖y-ξ j‖ := by
  have hlo := (abs_lt.mp hx).1
  have hhi := (abs_lt.mp hx).2
  have hown (y:E) (hy:y∈ball x (ρ/8)) :
      11*ρ/4 < ‖y-ξ i‖ ∧ ‖y-ξ i‖ < 13*ρ/4 := by
    have hyd : ‖y-x‖ < ρ/8 := by simpa only [mem_ball,dist_eq_norm] using hy
    have h1 := norm_sub_le_norm_sub_add_norm_sub y x (ξ i)
    have h2 := norm_sub_le_norm_sub_add_norm_sub x y (ξ i)
    rw [norm_sub_rev x y] at h2
    constructor <;> linarith
  have hball : ball x (ρ/8) ⊆ ball (ξ i) (4*ρ) := by
    intro y hy
    have hh := (hown y hy).2
    apply mem_ball.mpr
    rw [dist_eq_norm]
    linarith
  refine ⟨hball.trans (hinside i),?_⟩
  intro y hy
  refine ⟨(hown y hy).2,?_⟩
  intro j
  by_cases he : j=i
  · subst j
    have hh := (hown y hy).1
    linarith
  · have hn : y ∉ ball (ξ j) (4*ρ) := fun hj =>
      Set.disjoint_left.mp (hsep i j (Ne.symm he)) (hball hy) hj
    have hh : 4*ρ ≤ ‖y-ξ j‖ := by
      simpa only [mem_ball,dist_eq_norm,not_lt] using hn
    linarith

/-- A whole fixed open annulus around each integration circle, not merely
points on that circle. The C1 constant depends only on the fixed radius. -/
theorem weak_poisson_circle_neighborhood_C1 {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {Ω : Set E},
      IsOpen Ω → Bornology.IsBounded Ω → ∀ ξ : Fin N → E,
      (∀ i, ball (ξ i) (4*ρ) ⊆ Ω) →
      (∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) →
      ∀ u f : E → ℝ, Continuous u → ContinuousOn f Ω → IsH01Poisson Ω f u →
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ Ω, |u x| ≤ M) →
      (∀ x ∈ Ω, (∀ j, 2*ρ ≤ ‖x-ξ j‖) → |f x| ≤ M) →
      ∀ i : Fin N, ∀ x : E, |‖x-ξ i‖-3*ρ| < ρ/8 →
      ContDiffAt ℝ 1 u x ∧ |u x|+‖fderiv ℝ u x‖ ≤ C*M := by
  obtain ⟨C,hC,hlocal⟩ := weak_poisson_fixed_ball_C1 (show 0 < ρ/8 by positivity)
  refine ⟨C,hC,?_⟩
  intro N Ω hΩ hb ξ hinside hsep u f hu hf hPoisson M hM hub hfb i x hx
  obtain ⟨hball,hfar⟩ := integration_circle_neighborhood_geometry hρ ξ hinside hsep i hx
  exact hlocal hΩ hb u f hu hf hPoisson x hball M hM
    (fun y hy => hub y (hball hy))
    (fun y hy => hfb y (hball hy) (hfar y hy).2)

end RadialPower.TransportCorrection
