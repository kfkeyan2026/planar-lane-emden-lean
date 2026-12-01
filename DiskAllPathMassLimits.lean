import DiskAllPathMassCompact
import DiskAllPathMassCompactification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarPDE.DiskAllPath

def diskSourceMassError (p q : ℝ) (S : Solution unitDisk p q) : ℝ :=
  |(2*p*q/(p+q))*(∫x in unitDisk.region,(S.v x)^p)-8*Real.pi*Real.exp (1/(1+q/p))|+
  |(2*p*q/(p+q))*(∫x in unitDisk.region,(S.u x)^q)-8*Real.pi*Real.exp ((q/p)/(1+q/p))|

private def withSecond {p q q' : ℝ} (h : q=q') (S : Solution unitDisk p q) :
    Solution unitDisk p q' := h ▸ S

private theorem withSecond_u {p q q' : ℝ} (h : q=q') (S : Solution unitDisk p q) :
    (withSecond h S).u = S.u := by subst q'; rfl

private theorem withSecond_v {p q q' : ℝ} (h : q=q') (S : Solution unitDisk p q) :
    (withSecond h S).v = S.v := by subst q'; rfl

theorem actual_disk_source_error_positive_ratio {p q : ℕ → ℝ}
    (hp : ∀ n, 0 < p n) (hpt : Tendsto p atTop atTop) {k : ℝ} (hk : 0 < k)
    (hr : Tendsto (fun n => q n/p n) atTop (𝓝 k))
    (S : ∀ n, Solution unitDisk (p n) (q n)) :
    Tendsto (fun n => diskSourceMassError (p n) (q n) (S n)) atTop (𝓝 0) := by
  let κ := fun n => q n/p n
  have hqe (n : ℕ) : κ n*p n=q n := div_mul_cancel₀ _ (hp n).ne'
  let T := fun n => withSecond (hqe n).symm (S n)
  have hT := actual_compact_ratio_source_masses p κ hpt hk hr T
  have hu := hT.1.abs
  have hv := hT.2.abs
  have ht := hu.add hv
  simpa only [T,withSecond_u,withSecond_v,hqe,κ,abs_zero,zero_add,
    diskSourceMassError] using ht

theorem actual_disk_source_error_infinite_ratio (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n))
    (hr : Tendsto (fun n => q n/p n) atTop atTop) :
    Tendsto (fun n => diskSourceMassError (p n) (q n) (S n)) atTop (𝓝 0) := by
  have hm := actual_disk_endpoint_source_masses p q hp hq S hr
  have ha := EndpointExhaustion.reference_amplitudes_ratio_atTop hr
  have hu := (hm.1.sub (ha.1.const_mul (8*Real.pi))).abs
  have hv := (hm.2.sub (ha.2.const_mul (8*Real.pi))).abs
  have ht := hu.add hv
  simpa only [mul_one,sub_self,abs_zero,zero_add,diskSourceMassError,
    Pi.add_apply,Pi.sub_apply] using ht

theorem actual_disk_source_error_zero_ratio (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n))
    (hr : Tendsto (fun n => q n/p n) atTop (𝓝 0)) :
    Tendsto (fun n => diskSourceMassError (p n) (q n) (S n)) atTop (𝓝 0) := by
  have hm := actual_disk_opposite_source_masses p q hp hq S hr
  have ha := EndpointExhaustion.reference_amplitudes_ratio_zero hr
  have hu := (hm.1.sub (ha.1.const_mul (8*Real.pi))).abs
  have hv := (hm.2.sub (ha.2.const_mul (8*Real.pi))).abs
  have ht := hu.add hv
  simpa only [mul_one,sub_self,abs_zero,zero_add,diskSourceMassError,
    Pi.add_apply,Pi.sub_apply] using ht

/-- No ratio condition survives: all three limiting ratio regimes are
filled by actual disk theorems, and true compactness controls oscillations. -/
theorem actual_disk_source_mass_error_above_two (p q : ℕ → ℝ)
    (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n)) :
    Tendsto (fun n => diskSourceMassError (p n) (q n) (S n)) atTop (𝓝 0) := by
  apply ratio_compactification_zero (p := p) (q := q)
    (fun n => by linarith [hp n]) (fun n => by linarith [hq n]) hpt hqt
  · intro j hj hr
    exact actual_disk_source_error_zero_ratio (p ∘ j) (q ∘ j) (hpt.comp hj) (hqt.comp hj)
      (fun n => S (j n)) hr
  · intro j hj hr
    exact actual_disk_source_error_infinite_ratio (p ∘ j) (q ∘ j) (hpt.comp hj) (hqt.comp hj)
      (fun n => S (j n)) hr
  · intro j hj k hk hr
    exact actual_disk_source_error_positive_ratio (fun n => by
      dsimp only [Function.comp_def]
      linarith [hp (j n)])
      (hpt.comp hj) hk hr (fun n => S (j n))

/-- The arbitrary original real exponent path is restored after a finite
shift. In particular no all-index positivity or prescribed ratio is added. -/
theorem actual_disk_source_mass_error (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n)) :
    Tendsto (fun n => diskSourceMassError (p n) (q n) (S n)) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := CommonConcentration.eventual_exponents_above_two hp hq
  have hs : StrictMono (fun n : ℕ => n+N) := fun _ _ h => Nat.add_lt_add_right h N
  apply (tendsto_add_atTop_iff_nat N).mp
  exact actual_disk_source_mass_error_above_two (fun n => p (n+N)) (fun n => q (n+N))
    (fun n => (hN _ (Nat.le_add_left N n)).1) (fun n => (hN _ (Nat.le_add_left N n)).2)
    (hp.comp hs.tendsto_atTop) (hq.comp hs.tendsto_atTop) (fun n => S (n+N))

end PlanarPDE.DiskAllPath
