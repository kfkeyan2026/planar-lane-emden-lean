import DiskMainAssembly

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.DiskMain
open DiskAllPath DiskPrescribedHeight

/-- Complete original disk main theorem on unrestricted divergent real
exponent paths. All bounds, measures and derivatives concern the given
positive classical solution; the prescribed-height function is constructed. -/
theorem original_disk_main :
    (∀p q:ℝ,1<p → 1<q → ∃S:Solution unitDisk p q,
      ∀T:Solution unitDisk p q,∀x∈closure unitDisk.region,S.u x=T.u x ∧ S.v x=T.v x) ∧
    (∀p q:ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop → ∀S:∀n,Solution unitDisk (p n) (q n),
      (∀K:Set Plane,IsCompact K → K⊆closure unitDisk.region → (0:Plane)∉K → ∀ε>0,
        ∀ᶠn in atTop,ContDiffOn ℝ 2 (S n).u (closure unitDisk.region) ∧
          ContDiffOn ℝ 2 (S n).v (closure unitDisk.region) ∧ ∀x∈K,diskClosedC2Size (S n).u (S n).v x < ε) ∧
      (∀ψ:Plane→ℝ,ContinuousOn ψ (closure unitDisk.region) →
        Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).u x^(q n+1))) atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0)) ∧
        Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,ψ x*(S n).v x^(p n+1))) atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0))) ∧
      ((BddAbove (range (fun n => (S n).u 0)) ∧ BddAbove (range (fun n => (S n).v 0))) ↔
        (fun n => Real.log (max (p n) (q n))) =O[atTop] (fun n => min (p n) (q n)))) ∧
    (∃c C:ℝ,0<c ∧ c<C ∧
      (∀p q:ℝ,2≤p → p≤q → ∀S:Solution unitDisk p q,
        (1<S.u 0 ∧ S.u 0≤C) ∧ c*(1+Real.log q/p)≤S.v 0 ∧ S.v 0≤C*(1+Real.log q/p)) ∧
      (∀p q:ℝ,2≤q → q≤p → ∀S:Solution unitDisk p q,
        (1<S.v 0 ∧ S.v 0≤C) ∧ c*(1+Real.log p/q)≤S.u 0 ∧ S.u 0≤C*(1+Real.log p/q))) ∧
    (∀H:ℝ,Real.exp 1≤H → ∃P:ℝ,2≤P ∧ ∃qH:ℝ→ℝ,
      (∀p≥P,p≤qH p ∧ qH p≤Real.exp (p^2) ∧ ∀S:Solution unitDisk p (qH p),S.v 0=H) ∧
      (∀p:ℕ→ℝ,Tendsto p atTop atTop → ∀S:∀n,Solution unitDisk (p n) (qH (p n)),
        (∀ᶠn in atTop,(S n).v 0=H) ∧ Tendsto (fun n => qH (p n)/p n) atTop atTop ∧
        Tendsto (fun n => (S n).u 0) atTop (𝓝 1) ∧
        Tendsto (fun n => Real.log (qH (p n))/p n) atTop (𝓝 (H/Real.exp 1-Real.log H)))) := by
  refine ⟨?_,?_,?_,fun _ hH => actual_prescribed_height_selection hH⟩
  · intro p q hp hq
    let z : DiskRadialFamily.Exponents := ⟨(p,q),hp,hq⟩
    exact ⟨DiskRadialFamily.selectedSolution z,fun T => DiskAllPositive.disk_all_positive_uniqueness hp hq _ T⟩
  · intro p q hp hq S
    exact ⟨fun K hK hs h0 _ hε => actual_closed_C2_compact_tendsto p q hp hq S K hK hs h0 hε,
      actual_disk_scaled_energy_tests p q hp hq S,actual_disk_bounded_peaks_iff p q hp hq S⟩
  · obtain ⟨c,C,hc,hcC,hb⟩ := actual_disk_uniform_peak_bounds
    refine ⟨c,C,hc,hcC,hb,?_⟩
    intro p q hq hqp S
    exact hb q p hq hqp S.exchange

end PlanarPDE.DiskMain
