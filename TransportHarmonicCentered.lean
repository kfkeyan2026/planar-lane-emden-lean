import NonlinearHarmonicTranslatedJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.Transport
open NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A uniform interior harmonic estimate for values and the centered spatial
gradient, obtained from the actual C0 harmonic bound. -/
theorem harmonic_centered_interior_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (ξ : E) (f : E → ℝ) (M : ℝ),
    0 ≤ M → ball ξ (4*ρ) ⊆ Ω → HarmonicOnNhd f Ω →
    (∀ y ∈ Ω, |f y| ≤ M) → ∀ x ∈ ball ξ (3*ρ),
      ContDiffAt ℝ 2 f x ∧ ‖fderiv ℝ f x‖ ≤ C*M ∧
      |f x-f ξ| ≤ C*M*‖x-ξ‖ ∧
      ‖fderiv ℝ f x-fderiv ℝ f ξ‖ ≤ C*M*‖x-ξ‖ := by
  obtain ⟨C,hC,hjets⟩ := physical_harmonic_uniform_two_jet_bound hρ
  refine ⟨C,hC,?_⟩
  intro Ω ξ f M hM hball hf hbound
  have hlocal (y : E) (hy : y ∈ ball ξ (3*ρ)) :
      ContDiffAt ℝ 2 f y ∧ ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ C*M := by
    have hin : ball y ρ ⊆ Ω := by
      intro z hz
      apply hball
      have hz' := mem_ball.mp hz
      have hy' := mem_ball.mp hy
      apply mem_ball.mpr
      have hh := dist_triangle z y ξ
      linarith
    exact hjets y f M hM (fun z hz => hf z (hin hz))
      (fun z hz => hbound z (hin hz)) y (mem_closedBall_self (by positivity))
  have hfd (y : E) (hy : y ∈ ball ξ (3*ρ)) : ‖fderiv ℝ f y‖ ≤ C*M := by
    simpa only [norm_iteratedFDeriv_one] using (hlocal y hy).2 1 (by omega)
  have hsecond (y : E) (hy : y ∈ ball ξ (3*ρ)) :
      ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C*M := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (hlocal y hy).2 2 (by omega)
  intro x hx
  have hξ : ξ ∈ ball ξ (3*ρ) := mem_ball_self (by positivity)
  refine ⟨(hlocal x hx).1,hfd x hx,?_,?_⟩
  · exact (convex_ball ξ (3*ρ)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun y hy => (hlocal y hy).1.differentiableAt (by norm_num)) hfd hξ hx
  · exact (convex_ball ξ (3*ρ)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun y hy => (show ContDiffAt ℝ 1 (fderiv ℝ f) y from
        (hlocal y hy).1.fderiv_right (by norm_num)).differentiableAt (by norm_num))
      hsecond hξ hx

end RadialPower.Transport
