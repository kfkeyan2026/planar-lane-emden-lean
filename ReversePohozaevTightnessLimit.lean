import NecessaryMassTightness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Local integral convergence and convergence to the full limiting mass
give ordinary tail tightness. All tail integrals are actual integrals. -/
theorem ordinary_tightness_of_local_total_convergence
    (f : ℕ → E → ℝ) (F : E → ℝ)
    (hfi : ∀ n, Integrable (f n))
    (hF : Integrable F)
    (hloc : ∀ K : ℝ, 0 < K → Tendsto
      (fun n => ∫ x in closedBall (0 : E) K, f n x) atTop
      (𝓝 (∫ x in closedBall (0 : E) K, F x)))
    (ht : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 (∫ x, F x))) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop,
      (∫ x in (closedBall (0 : E) K)ᶜ, f n x) < ε := by
  let r : ℕ → ℝ := fun n => (n : ℝ)+1
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hcover : AECover volume atTop (fun n => closedBall (0 : E) (r n)) :=
    aecover_closedBall hr
  have hcorelim := hcover.integral_tendsto_of_countably_generated hF
  intro ε hε
  obtain ⟨j,hj⟩ := ((Metric.tendsto_nhds.mp hcorelim) (ε/3) (by positivity)).exists
  refine ⟨r j,by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) j],?_⟩
  have htotal := (Metric.tendsto_nhds.mp ht) (ε/3) (by positivity)
  have hcore := (Metric.tendsto_nhds.mp (hloc (r j) (by dsimp [r]; positivity)))
    (ε/3) (by positivity)
  filter_upwards [htotal,hcore] with n hn hc
  have hsplit := integral_add_compl (s := closedBall (0 : E) (r j))
    measurableSet_closedBall (hfi n)
  rw [Real.dist_eq] at hj hn hc
  have h1 := (abs_lt.mp hj).1
  have h2 := (abs_lt.mp hn).2
  have h3 := (abs_lt.mp hc).1
  linarith

end RadialPower.ReversePohozaev
