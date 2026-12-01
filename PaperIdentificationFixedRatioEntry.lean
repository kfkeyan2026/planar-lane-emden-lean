import PaperMulticoreOriginalEntry
import LinearFinitePotentialConvergence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
local notation "Plane" => PlanarPDE.Plane

theorem pairJetDistance_values_le (u v U V:Plane→ℝ) (x:Plane) :
    |u x-U x|+|v x-V x|≤pairJetDistance u v U V x := by
  unfold pairJetDistance
  linarith [norm_nonneg (fderiv ℝ u x-fderiv ℝ U x),norm_nonneg (fderiv ℝ v x-fderiv ℝ V x),
    norm_nonneg (iteratedFDeriv ℝ 2 u x-iteratedFDeriv ℝ 2 U x),
    norm_nonneg (iteratedFDeriv ℝ 2 v x-iteratedFDeriv ℝ 2 V x)]

/-- On a ratio-convergent subsequence the already proved moving-ratio
entry gives actual local limits and the true central shooting datum. -/
theorem MulticoreEntry.fixed_ratio_values {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) (hk:0<κ) {a:closure D.region} (ha:a∈F) :
    (∀R:ℝ,TendstoUniformlyOn (peakNormalizedU Z (ξ a)) (canonicalU κ) atTop (closedBall 0 R)) ∧
    (∀R:ℝ,TendstoUniformlyOn (peakNormalizedV Z (ξ a)) (canonicalV κ) atTop (closedBall 0 R)) ∧
    Tendsto (fun n=>peakNormalizedU Z (ξ a) n 0) atTop
      (𝓝 (massRatioParameter globalSolution κ)) := by
  have hh (R:ℝ) : ∀ε>0,∀ᶠn in atTop,∀y∈closedBall (0:Plane) R,
      |peakNormalizedU Z (ξ a) n y-canonicalU κ y|+
      |peakNormalizedV Z (ξ a) n y-canonicalV κ y|<ε := by
    intro ε hε
    have hc := canonical_C2_uniform_convergence hκ hk (R:=max R 1) (by positivity)
    filter_upwards [H.profile a ha R (ε/2) (half_pos hε),hc (ε/2) (half_pos hε)] with n hn hc y hy
    have hy' := closedBall_subset_closedBall (le_max_left R 1) hy
    have ht := pairJetDistance_triangle (peakNormalizedU Z (ξ a) n) (peakNormalizedV Z (ξ a) n)
      (canonicalU (q n/p n)) (canonicalV (q n/p n)) (canonicalU κ) (canonicalV κ) y
    exact (pairJetDistance_values_le _ _ _ _ y).trans_lt (ht.trans_lt (by linarith [hn y hy,hc y hy']))
  have hU : ∀R:ℝ,TendstoUniformlyOn (peakNormalizedU Z (ξ a)) (canonicalU κ) atTop (closedBall 0 R) := by
    intro R
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hh R ε hε] with n hn y hy
    simpa only [Real.dist_eq,abs_sub_comm] using
      (le_add_of_nonneg_right (abs_nonneg _)).trans_lt (hn y hy)
  have hV : ∀R:ℝ,TendstoUniformlyOn (peakNormalizedV Z (ξ a)) (canonicalV κ) atTop (closedBall 0 R) := by
    intro R
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hh R ε hε] with n hn y hy
    simpa only [Real.dist_eq,abs_sub_comm] using
      (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hn y hy)
  refine ⟨hU,hV,?_⟩
  have ht := (hU 1).tendsto_at (show (0:Plane)∈closedBall 0 1 by simp)
  simpa only [canonicalU,norm_zero,(globalSolution (massRatioParameter globalSolution κ)).initial_u] using ht

def sameCenterRadial {D:Domain} {p q:ℕ→ℝ} (Z:∀n,Solution D (p n) (q n))
    (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n) (n:ℕ) :
    PowerSolution (p n) (q n) (peakNormalizedU Z ξ n 0) :=
  globalPowerSolution (p n) (q n) (peakNormalizedU Z ξ n 0) (hp n) (hq n)

/-- Radial profiles are the true finite-exponent IVPs with the actual
central values. Their source derivatives converge to the same canonical
coefficients as the given solution. -/
theorem MulticoreEntry.radial_slope_limits {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) (hk:0<κ) {a:closure D.region} (ha:a∈F) :
    ∀R:ℝ,
    TendstoUniformlyOn (fun n y=>(max (1+(sameCenterRadial Z (ξ a) hp hq n).v ‖y‖/p n) 0)^(p n-1))
      (fun y=>Real.exp (canonicalV κ y)) atTop (closedBall (0:Plane) R) ∧
    TendstoUniformlyOn (fun n y=>(max (1+(sameCenterRadial Z (ξ a) hp hq n).u ‖y‖/q n) 0)^(q n-1))
      (fun y=>Real.exp (canonicalU κ y)) atTop (closedBall (0:Plane) R) := by
  have hs := (H.fixed_ratio_values hκ hk ha).2.2
  intro R
  have hh := ProjectedLinear.finite_potential_tendsto_locally_uniform
    (sameCenterRadial Z (ξ a) hp hq) hpt hqt hs R
  simpa only [Residual.deriv_powerSource (hp _),Residual.deriv_powerSource (hq _),canonicalU,canonicalV] using hh

end PlanarArxiv.Multicore
