import PaperCoreLogBackground
import PaperCoreLogLocalL1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.LinearInverse RadialPower.ProjectionCell
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The last assertion of Lemma 4.5 for either actual coefficient on the
same matching backgrounds. Only the manuscript's local L1 coefficient limit
is assumed. Uniform decay and logarithmic integrability are derived. -/
theorem actual_core_log_moment_of_local_L1 {N : ℕ} {Ω : Set E}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u : ℝ} {K : Set (Fin N→E)}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (3*ρ) ⊆ Ω)
    (d : ℕ → ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp : Tendsto (fun n => (d n).p) atTop atTop) (i : Fin N) (side : Bool)
    (Q W : E→ℝ) (hQm : AEStronglyMeasurable Q)
    (hQ : ∀ R : ℝ,0 < R →
      Tendsto (fun n => eLpNorm (fun y =>
        (if side then (d n).innerPotentialU i y else (d n).innerPotentialV i y)-Q y)
        1 (volume.restrict (ball (0:E) R))) atTop (𝓝 0))
    (w : ℕ→E→ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hwm : ∀ n,AEStronglyMeasurable (w n) (volume.restrict (ball ((d n).ξ i) (3*ρ))))
    (hwb : ∀ n,∀ x∈ball ((d n).ξ i) (3*ρ),|w n x| ≤ M)
    (hw : ∀ R : ℝ,TendstoUniformlyOn
      (fun n y => w n ((d n).ξ i+(d n).cellScale i • y)) W atTop (closedBall 0 R)) :
    let q := fun n => if side then (d n).potentialU else (d n).potentialV
    (∀ᶠ n in atTop,IntegrableOn
      (fun x => Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*q n x*w n x)
      (ball ((d n).ξ i) (3*ρ))) ∧
    Integrable (fun y => Real.log ‖y‖*Q y*W y) ∧
    Tendsto (fun n => ∫ x in ball ((d n).ξ i) (3*ρ),
      Real.log (‖x-(d n).ξ i‖/(d n).cellScale i)*q n x*w n x) atTop
      (𝓝 (∫ y:E,Real.log ‖y‖*Q y*W y)) := by
  dsimp only
  let q := fun n => if side then (d n).potentialU else (d n).potentialV
  have hqc (n : ℕ) : ContinuousOn (q n) (ball ((d n).ξ i) (3*ρ)) := by
    have hh := (d n).potentials_continuous
    cases side
    · exact hh.2.mono ((hinside (d n).ξ (d n).hξ i).trans subset_closure)
    · exact hh.1.mono ((hinside (d n).ξ (d n).hξ i).trans subset_closure)
  obtain ⟨P,C,_hP,hC,hmajor⟩ := ActualLinearBackground.inner_potentials_uniform_majorant
    hJ hk₀ hk hm hρ hH hCg hCr hinside
  have hqb : ∀ᶠ n in atTop,∀ y∈ball (0:E) (3*ρ/(d n).cellScale i),
      |(d n).cellScale i^2*q n ((d n).ξ i+(d n).cellScale i • y)| ≤ C*(1+‖y‖)^(-m) := by
    filter_upwards [hp.eventually (eventually_ge_atTop P)] with n hn y hy
    have hh := hmajor (d n) hn i y hy
    cases side
    · exact hh.2
    · exact hh.1
  have hq : ∀ R : ℝ,0 < R → Tendsto (fun n => eLpNorm
      (fun y => (d n).cellScale i^2*q n ((d n).ξ i+(d n).cellScale i • y)-Q y)
      1 (volume.restrict (ball (0:E) R))) atTop (𝓝 0) := by
    cases side <;> exact hQ
  have hwp (y : E) : Tendsto
      (fun n => w n ((d n).ξ i+(d n).cellScale i • y)) atTop (𝓝 (W y)) :=
    (hw (‖y‖+1)).tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  exact physical_core_log_moment_of_local_L1 hm (by positivity) hC.le hM
    (fun n => (d n).cellScale_pos i) (ActualLinearBackground.cellScale_tendsto hk₀ d hp i)
    (fun n => (d n).ξ i) q w Q W hqc hwm hqb hwb hQm hq hwp

end PlanarArxiv.Construction
