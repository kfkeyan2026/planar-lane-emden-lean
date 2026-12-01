import ReversePohozaevOuterInequality
import ReversePohozaevPhysicalMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RadialPower.ReversePohozaev

open RadialPower.LocalDefects RadialPower.ReducedEquations

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_sequence_outer_mass_inequality {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) {a b : ℝ}
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (helim : Tendsto e atTop (𝓝 0))
    (hupper : ∀ᶠ n in atTop, ∀ x ∈ ball (s.ξ n) s.ρ,
      (s.solution n).u x / s.A n ≤ 1 + e n ∧
        (s.solution n).v x / s.B n ≤ 1 + e n)
    (hmu : ∀ r ∈ Ioc 0 s.ρ, Tendsto
      (fun n => (s.q n / s.A n) *
        (∫ x in ball (s.ξ n) r, ((s.solution n).v x) ^ (s.p n)))
      atTop (𝓝 (2 * Real.pi * a)))
    (hnu : ∀ r ∈ Ioc 0 s.ρ, Tendsto
      (fun n => (s.p n / s.B n) *
        (∫ x in ball (s.ξ n) r, ((s.solution n).u x) ^ (s.q n)))
      atTop (𝓝 (2 * Real.pi * b)))
    (H J : E → ℝ)
    (hregular : ∃ η : ℝ, 0 < η ∧
      ContDiffOn ℝ 1 H (ball 0 η) ∧ ContDiffOn ℝ 1 J (ball 0 η))
    (hgU : ∀ r ∈ Ioo 0 s.ρ, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x : E, r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
        ‖DeGiorgi.smoothGradField
            (fun y => s.q n / s.A n * (s.solution n).u y) (s.ξ n + x) -
          DeGiorgi.smoothGradField
            (logPolePotential 0 (2 * Real.pi * a) H) x‖ < ε)
    (hgV : ∀ r ∈ Ioo 0 s.ρ, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x : E, r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
        ‖DeGiorgi.smoothGradField
            (fun y => s.p n / s.B n * (s.solution n).v y) (s.ξ n + x) -
          DeGiorgi.smoothGradField
            (logPolePotential 0 (2 * Real.pi * b) J) x‖ < ε) :
    a * b ≤ 2 * (a + b) := by
  obtain ⟨η, hη, hHη, hJη⟩ := hregular
  let R : ℝ := min (s.ρ / 2) (η / 3)
  have hR : 0 < R := by
    dsimp [R]
    exact lt_min (by linarith [s.ρ_pos]) (by linarith)
  have hRhalf : R ≤ s.ρ / 2 := min_le_left _ _
  have hRthird : R ≤ η / 3 := min_le_right _ _
  have hRrho : R < s.ρ := by
    linarith [s.ρ_pos]
  have hRη : 2 * R < η := by
    linarith
  have hregion : ∀ n, closedBall (s.ξ n) R ⊆ D.region := by
    intro n
    exact
      (closedBall_subset_closedBall hRrho.le).trans (s.local_interior n)
  have hopen : ∀ n, closedBall (s.ξ n) R ⊆ ball (s.ξ n) s.ρ := by
    intro n x hx
    exact mem_ball.mpr
      (lt_of_le_of_lt (mem_closedBall.mp hx) hRrho)
  have hH : ContDiffOn ℝ 1 H (ball 0 (2 * R)) :=
    hHη.mono (ball_subset_ball hRη.le)
  have hJ : ContDiffOn ℝ 1 J (ball 0 (2 * R)) :=
    hJη.mono (ball_subset_ball hRη.le)
  have hupperR : ∀ᶠ n in atTop, ∀ x ∈ closedBall (s.ξ n) R,
      (s.solution n).u x / s.A n ≤ 1 + e n ∧
        (s.solution n).v x / s.B n ≤ 1 + e n := by
    filter_upwards [hupper] with n hn
    intro x hx
    exact hn x (hopen n hx)
  have hmuR : ∀ r ∈ Ioc 0 R, Tendsto
      (fun n => (s.q n / s.A n) *
        (∫ x in closedBall (s.ξ n) r, ((s.solution n).v x) ^ (s.p n)))
      atTop (𝓝 (2 * Real.pi * a)) := by
    intro r hr
    simpa only [plane_closedBall_integral_eq_ball] using
      hmu r ⟨hr.1, hr.2.trans hRrho.le⟩
  have hnuR : ∀ r ∈ Ioc 0 R, Tendsto
      (fun n => (s.p n / s.B n) *
        (∫ x in closedBall (s.ξ n) r, ((s.solution n).u x) ^ (s.q n)))
      atTop (𝓝 (2 * Real.pi * b)) := by
    intro r hr
    simpa only [plane_closedBall_integral_eq_ball] using
      hnu r ⟨hr.1, hr.2.trans hRrho.le⟩
  exact actual_outer_pohozaev_mass_inequality hR
    s.p s.q s.A s.B e
    (fun n => (s.solution n).u)
    (fun n => (s.solution n).v)
    s.ξ s.p_pos s.q_pos s.A_pos s.B_pos he helim
    (fun n x hx => (s.solution n).smooth_u x (hregion n hx))
    (fun n x hx => (s.solution n).smooth_v x (hregion n hx))
    (fun n x hx => (s.solution n).positive_u x (hregion n hx))
    (fun n x hx => (s.solution n).positive_v x (hregion n hx))
    (fun n x hx => (s.solution n).equation_u x (hregion n hx))
    (fun n x hx => (s.solution n).equation_v x (hregion n hx))
    hupperR hmuR hnuR H J hH hJ
    (fun r hr ε hε => hgU r ⟨hr.1, lt_of_le_of_lt hr.2 hRrho⟩ ε hε)
    (fun r hr ε hε => hgV r ⟨hr.1, lt_of_le_of_lt hr.2 hRrho⟩ ε hε)

end RadialPower.ReversePohozaev
