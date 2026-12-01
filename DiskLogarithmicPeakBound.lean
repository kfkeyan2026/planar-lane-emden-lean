import DiskLogPeakBounds
import DiskPeakNormalized

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

theorem disk_peak_normalized_every_annulus_u {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 ≤ q n) (hpTop : Tendsto p atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun n x => (s n).u x/(s n).u 0) (fun _ => 0) atTop
      (Metric.closedBall (0:Plane) 1 \ Metric.ball 0 ε) := by
  have hε' : 0 < min ε (1/2:ℝ) := lt_min hε (by norm_num)
  have hε1 : min ε (1/2:ℝ) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  apply (disk_peak_normalized_annulus_u s hp hq hpTop hru hrv hε' hε1).mono
  intro x hx
  exact ⟨hx.1,fun h => hx.2 (Metric.ball_subset_ball (min_le_left _ _) h)⟩

theorem disk_peak_normalized_every_annulus_v {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 < q n) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun n x => (s n).v x/(s n).v 0) (fun _ => 0) atTop
      (Metric.closedBall (0:Plane) 1 \ Metric.ball 0 ε) :=
  disk_peak_normalized_every_annulus_u (fun n => (s n).exchange) hq hp hqTop hrv hru hε

/-- Proposition 6.6. The outer C1 assertion is expressed by actual C1 regularity
and uniform convergence of both normalized functions and their within-interval
derivatives on each nondegenerate [ε,1]. The derivative at 1 is the interior trace.
The sharp lower limits are extended-valued and require no upper boundedness.
The o(1) term is replaced by an explicit coefficient tending to 1/2. -/
theorem disk_logarithmic_peak_bound {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpTop : Tendsto p atTop atTop) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) :
    let U := fun n => rayProfile (s n).u e
    let V := fun n => rayProfile (s n).v e
    let A := fun n => radialMass (fun t => (V n t)^(p n)) 1
    let B := fun n => radialMass (fun t => (U n t)^(q n)) 1
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ n, ContDiffOn ℝ 1 (fun r => U n r/A n) (Icc ε 1)) ∧
      (∀ n, ContDiffOn ℝ 1 (fun r => V n r/B n) (Icc ε 1)) ∧
      TendstoUniformlyOn (fun n r => U n r/A n) (fun r => Real.log (1/r)) atTop (Icc ε 1) ∧
      TendstoUniformlyOn (fun n r => derivWithin (fun t => U n t/A n) (Icc ε 1) r)
        (fun r => -1/r) atTop (Icc ε 1) ∧
      TendstoUniformlyOn (fun n r => V n r/B n) (fun r => Real.log (1/r)) atTop (Icc ε 1) ∧
      TendstoUniformlyOn (fun n r => derivWithin (fun t => V n t/B n) (Icc ε 1) r)
        (fun r => -1/r) atTop (Icc ε 1)) ∧
    (Tendsto (fun n => diskMomentCoefficient (p n)) atTop (𝓝 (1/2:ℝ)) ∧
      ∀ᶠ n in atTop, diskMomentCoefficient (p n)*Real.log (p n) ≤ (s n).u 0/A n) ∧
    (Tendsto (fun n => diskMomentCoefficient (q n)) atTop (𝓝 (1/2:ℝ)) ∧
      ∀ᶠ n in atTop, diskMomentCoefficient (q n)*Real.log (q n) ≤ (s n).v 0/B n) ∧
    (∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun n x => (s n).u x/(s n).u 0) (fun _ => 0) atTop
        (Metric.closedBall (0:Plane) 1 \ Metric.ball 0 ε) ∧
      TendstoUniformlyOn (fun n x => (s n).v x/(s n).v 0) (fun _ => 0) atTop
        (Metric.closedBall (0:Plane) 1 \ Metric.ball 0 ε)) ∧
    ((ENNReal.ofReal (Real.exp 1) ≤ liminf (fun n => ENNReal.ofReal
      (p n*(s n).v 0/Real.log (q n))) atTop) ∧
    (ENNReal.ofReal (Real.exp 1) ≤ liminf (fun n => ENNReal.ofReal
      (q n*(s n).u 0/Real.log (p n))) atTop)) ∧
    ((BddAbove (range (fun n => (s n).u 0)) ∧ BddAbove (range (fun n => (s n).v 0))) →
      (fun n => Real.log (q n)) =O[atTop] p ∧ (fun n => Real.log (p n)) =O[atTop] q) := by
  dsimp only
  refine ⟨?_,disk_moment_growth_u s hpTop (fun n => (hq n).le) hru hrv he,
    disk_moment_growth_u (fun n => (s n).exchange) hqTop (fun n => (hp n).le) hrv hru he,
    ?_,disk_peak_log_liminf s (fun n => (hp n).le) (fun n => (hq n).le) hpTop hqTop hru hrv he,?_⟩
  · intro ε hε hε1
    have hu := disk_outer_fields_C1_uniform_u s hp (fun n => (hq n).le) hpTop hru hrv he hε hε1
    have hv := disk_outer_fields_C1_uniform_v s (fun n => (hp n).le) hq hqTop hru hrv he hε hε1
    refine ⟨?_,?_,hu.1,hu.2,hv.1,hv.2⟩
    · intro n
      exact ((s n).disk_profile_C1_u (hp n).le (hru n) (hrv n) he hε hε1).div_const _
    · intro n
      exact ((s n).exchange.disk_profile_C1_u (hq n).le (hrv n) (hru n) he hε hε1).div_const _
  · intro ε hε
    exact ⟨disk_peak_normalized_every_annulus_u s hp (fun n => (hq n).le) hpTop hru hrv hε,
      disk_peak_normalized_every_annulus_v s (fun n => (hp n).le) hq hqTop hru hrv hε⟩
  · intro hbounded
    exact ⟨disk_bounded_v_log_bigO s (fun n => (hp n).le) hpTop hqTop hru hrv he hbounded.2,
      disk_bounded_u_log_bigO s (fun n => (hq n).le) hpTop hqTop hru hrv he hbounded.1⟩

end PlanarPDE

#print axioms PlanarPDE.disk_peak_normalized_every_annulus_u
#print axioms PlanarPDE.disk_peak_normalized_every_annulus_v
#print axioms PlanarPDE.disk_logarithmic_peak_bound
