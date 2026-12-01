import PaperIdentificationQuantizedFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem compact_inner_configuration_path {N:ℕ} {K:Set (Fin N→Plane)}
    {a:Fin N→Plane} (ha:a∈interior K) {x:ℕ→Fin N→Plane}
    (hx:Tendsto x atTop (𝓝 a)) :
    ∃K₀:Set (Fin N→Plane),IsCompact K₀ ∧ K₀⊆interior K ∧
      ∃y:ℕ→K,Tendsto (fun n=>(y n:Fin N→Plane)) atTop (𝓝 a) ∧
        ∀ᶠn in atTop,(y n:Fin N→Plane)=x n ∧ (y n:Fin N→Plane)∈K₀ := by
  classical
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ha)
  let K₀:=closedBall a (r/2)
  have hK₀:K₀⊆interior K:=by
    intro z hz
    exact hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))
  let y:=fun n=>if h:x n∈K then (⟨x n,h⟩:K) else ⟨a,interior_subset ha⟩
  have hy:∀ᶠn in atTop,(y n:Fin N→Plane)=x n ∧ (y n:Fin N→Plane)∈K₀:=by
    filter_upwards [hx.eventually (closedBall_mem_nhds a (half_pos hr))] with n hn
    have hnK:=interior_subset (hK₀ hn)
    simp only [y,dif_pos hnK]
    exact ⟨trivial,hn⟩
  refine ⟨K₀,isCompact_closedBall _ _,hK₀,y,?_,hy⟩
  exact hx.congr' (hy.mono (fun _ hn=>hn.1.symm))

theorem center_sequence_of_eventual_representation {N:ℕ} {K:Set (Fin N→Plane)}
    {a:Fin N→Plane} (ha:a∈K) {p:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    (x:ℕ→K) (hx:Tendsto (fun n=>(x n:Fin N→Plane)) atTop (𝓝 a))
    (R:ℕ→K→Prop)
    (hR:∃C>0,∀ᶠn in atTop,∃y:K,
      ‖(y:Fin N→Plane)-(x n:Fin N→Plane)‖≤C/p n ∧ R n y) :
    ∃y:ℕ→K,Tendsto (fun n=>(y n:Fin N→Plane)) atTop (𝓝 a) ∧
      ∀ᶠn in atTop,R n (y n) := by
  classical
  obtain ⟨C,_hC,hR⟩:=hR
  let P:=fun (n:ℕ) (y:K)=>‖(y:Fin N→Plane)-(x n:Fin N→Plane)‖≤C/p n ∧ R n y
  let y:=fun n=>if h:∃z:K,P n z then Classical.choose h else ⟨a,ha⟩
  have hy:∀ᶠn in atTop,P n (y n):=by
    filter_upwards [hR] with n hn
    dsimp only [y]
    rw [dif_pos hn]
    exact Classical.choose_spec hn
  have ht:Tendsto (fun n=>C/p n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp hp).const_mul C
  have hd:Tendsto (fun n=>(y n:Fin N→Plane)-(x n:Fin N→Plane)) atTop (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) (hy.mono (fun _ hn=>hn.1)) ht)
  refine ⟨y,?_,hy.mono (fun _ hn=>hn.2)⟩
  simpa only [sub_add_cancel,zero_add] using hd.add hx

end PlanarArxiv.Multicore
