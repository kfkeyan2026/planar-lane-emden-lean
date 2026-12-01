import DiskEndpointInnerActualPathTransfer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner.ActualPath

/-- Full endpoint proposition for arbitrary original real exponent paths.
Only divergence is required: finite inadmissible exponents are neither
restricted nor removed from the concluding original sequence. -/
theorem original_disk_endpoint_actual_inner_real_path (p q:ℕ→ℝ)
    (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (hr:Tendsto (fun n=>q n/p n) atTop atTop)
    (S:∀n,PlanarPDE.Solution PlanarPDE.unitDisk (p n) (q n)) :
    Conclusions p q S := by
  obtain ⟨N,hN⟩ := PlanarPDE.CommonConcentration.eventual_exponents_above_two hp hq
  have hs : StrictMono (fun n:ℕ=>n+N) := fun _ _ h=>Nat.add_lt_add_right h N
  have hps (n:ℕ) : 1<p (n+N) := by linarith [(hN _ (Nat.le_add_left N n)).1]
  have hqs (n:ℕ) : 1<q (n+N) := by linarith [(hN _ (Nat.le_add_left N n)).2]
  let z := fun n=>(⟨(p (n+N),q (n+N)),hps n,hqs n⟩:Exponents)
  have hpz : Tendsto (fun n=>exponentP (z n)) atTop atTop := hp.comp hs.tendsto_atTop
  have hqz : Tendsto (fun n=>exponentQ (z n)) atTop atTop := hq.comp hs.tendsto_atTop
  have hrz : Tendsto (fun n=>exponentQ (z n)/exponentP (z n)) atTop atTop := hr.comp hs.tendsto_atTop
  exact conclusions_of_shift p q S N (conclusions_of_exponents z (fun n=>S (n+N))
    (DiskEndpointInner.original_disk_endpoint_actual_inner z hpz hqz hrz (fun n=>S (n+N))))

end DiskEndpointInner.ActualPath
