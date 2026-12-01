import DiskPrescribedHeightRate
import DiskEndpointInnerHeightLaw

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter DiskRadialFamily DiskEndpointInner
open scoped Topology
namespace PlanarPDE.DiskPrescribedHeight

/-- Every exact-height selection satisfies the original logarithmic rate.
The actual logarithmic-moment bound is filled internally, and the original
solution path is restored after only a finite shift. -/
theorem actual_exact_height_log_rate {H : ℝ} (hH : Real.exp 1 ≤ H)
    (p q : ℕ → ℝ) (hp : Tendsto p atTop atTop)
    (S : ∀n,Solution unitDisk (p n) (q n))
    (horder : ∀ᶠn in atTop,p n ≤ q n)
    (hheight : ∀ᶠn in atTop,(S n).v 0=H) :
    Tendsto (fun n => Real.log (q n)/p n) atTop (𝓝 (H/Real.exp 1-Real.log H)) := by
  have hq : Tendsto q atTop atTop := tendsto_atTop_mono' atTop horder hp
  have hr := actual_exact_height_ratio_tendsto hH p q hp S horder hheight
  obtain ⟨N,hN⟩ := CommonConcentration.eventual_exponents_above_two hp hq
  have hs : StrictMono (fun n : ℕ => n+N) := fun _ _ h => Nat.add_lt_add_right h N
  have hps (n : ℕ) : 1 < p (n+N) := by linarith [(hN _ (Nat.le_add_left N n)).1]
  have hqs (n : ℕ) : 1 < q (n+N) := by linarith [(hN _ (Nat.le_add_left N n)).2]
  let z := fun n => (⟨(p (n+N),q (n+N)),hps n,hqs n⟩:Exponents)
  have hpz : Tendsto (fun n => exponentP (z n)) atTop atTop := hp.comp hs.tendsto_atTop
  have hqz : Tendsto (fun n => exponentQ (z n)) atTop atTop := hq.comp hs.tendsto_atTop
  have hrz : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop := hr.comp hs.tendsto_atTop
  have hHz : ∀ᶠn in atTop,centerN (z n)=H := by
    filter_upwards [hs.tendsto_atTop.eventually hheight] with n hn
    have heq := (DiskAllPositive.actual_solution_eq_selected (hps n) (hqs n) (S (n+N)) 0
      (subset_closure (by change dist (0:Plane) 0 < 1; simp))).2
    have heq' : (S (n+N)).v 0 = centerN (z n) := by
      simpa only [selectedSolution,selectedPlaneV,norm_zero,centerN,z] using heq
    exact heq'.symm.trans hn
  apply (tendsto_add_atTop_iff_nat N).mp
  exact exact_height_log_rate_of_error z hpz hqz hrz hHz
    (actual_height_error_tendsto z hpz hqz hrz)

end PlanarPDE.DiskPrescribedHeight
