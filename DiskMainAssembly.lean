import DiskBoundedPeakOriginalStatement
import DiskPrescribedHeightOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.DiskMain
open DiskAllPath DiskPrescribedHeight

theorem actual_closed_C2_annulus_tendsto (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀n,Solution unitDisk (p n) (q n)) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) :
    ∀ᶠn in atTop,ContDiffOn ℝ 2 (S n).u (closure unitDisk.region) ∧
      ContDiffOn ℝ 2 (S n).v (closure unitDisk.region) ∧
      ∀x:Plane,ρ ≤ ‖x‖ → ‖x‖ ≤ 1 → diskClosedC2Size (S n).u (S n).v x < ε := by
  obtain ⟨C,_hC,hb⟩ := actual_disk_closed_exterior_C2 hρ hρ1
  have hmin : Tendsto (fun n => min (p n) (q n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hp.eventually_ge_atTop b,hq.eventually_ge_atTop b] with n hn hqn
    exact le_min hn hqn
  have ht : Tendsto (fun n => C/min (p n) (q n)) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop hmin
  filter_upwards [hp.eventually_ge_atTop 2,hq.eventually_ge_atTop 2,
    ht.eventually (gt_mem_nhds hε)] with n hpn hqn hn
  have hh := hb (p n) (q n) hpn hqn (S n)
  exact ⟨hh.1,hh.2.1,fun x hx hx1 => (hh.2.2 x hx hx1).trans_lt hn⟩

/-- Uniform convergence of both actual fields and their full within
gradient/Hessian operators on every compact exterior set, including the boundary. -/
theorem actual_closed_C2_compact_tendsto (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀n,Solution unitDisk (p n) (q n))
    (K : Set Plane) (hK : IsCompact K) (hsub : K⊆closure unitDisk.region) (hzero : (0:Plane)∉K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠn in atTop,ContDiffOn ℝ 2 (S n).u (closure unitDisk.region) ∧
      ContDiffOn ℝ 2 (S n).v (closure unitDisk.region) ∧
      ∀x∈K,diskClosedC2Size (S n).u (S n).v x < ε := by
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hzero)
  have hρ0 : 0 < min ρ 1 := lt_min hρ zero_lt_one
  filter_upwards [actual_closed_C2_annulus_tendsto p q hp hq S hρ0 (min_le_right _ _) hε] with n hn
  refine ⟨hn.1,hn.2.1,?_⟩
  intro x hx
  have hlo : ρ ≤ ‖x‖ := by
    by_contra hnot
    have hh : x∈Metric.ball (0:Plane) ρ := by
      simpa only [Metric.mem_ball,dist_zero_right] using lt_of_not_ge hnot
    exact (hball hh) hx
  have hhi : ‖x‖ ≤ 1 := by
    simpa only [unitDisk_closure,Metric.mem_closedBall,dist_zero_right] using hsub hx
  exact hn.2.2 x ((min_le_left _ _).trans hlo) hhi

/-- One actual selection function of the real first exponent realizes
every height. Its rates hold on every divergent real input path. -/
theorem actual_prescribed_height_selection {H : ℝ} (hH : Real.exp 1 ≤ H) :
    ∃P : ℝ,2 ≤ P ∧ ∃qH : ℝ → ℝ,
      (∀p≥P,p ≤ qH p ∧ qH p ≤ Real.exp (p^2) ∧ ∀S:Solution unitDisk p (qH p),S.v 0=H) ∧
      (∀p:ℕ→ℝ,Tendsto p atTop atTop → ∀S:∀n,Solution unitDisk (p n) (qH (p n)),
        (∀ᶠn in atTop,(S n).v 0=H) ∧
        Tendsto (fun n => qH (p n)/p n) atTop atTop ∧
        Tendsto (fun n => (S n).u 0) atTop (𝓝 1) ∧
        Tendsto (fun n => Real.log (qH (p n))/p n) atTop (𝓝 (H/Real.exp 1-Real.log H))) := by
  classical
  obtain ⟨P,hP,hex,hpath⟩ := original_disk_prescribed_height hH
  let qH := fun p:ℝ => if h:P≤p then Classical.choose (hex p h) else p
  have hchoice (p:ℝ) (hp:P≤p) : p ≤ qH p ∧ qH p ≤ Real.exp (p^2) ∧
      ∀S:Solution unitDisk p (qH p),S.v 0=H := by
    dsimp only [qH]
    rw [dif_pos hp]
    have hh := Classical.choose_spec (hex p hp)
    exact ⟨hh.1.1,hh.1.2,hh.2⟩
  refine ⟨P,hP,qH,hchoice,?_⟩
  intro p hp S
  have horder : ∀ᶠn in atTop,p n ≤ qH (p n) :=
    (hp.eventually_ge_atTop P).mono fun n hn => (hchoice (p n) hn).1
  have hh : ∀ᶠn in atTop,(S n).v 0=H :=
    (hp.eventually_ge_atTop P).mono fun n hn => (hchoice (p n) hn).2.2 (S n)
  have hc := hpath p (fun n => qH (p n)) hp S horder hh
  exact ⟨hh,hc.ratio,hc.first_peak,hc.logarithmic_rate⟩

end PlanarPDE.DiskMain
