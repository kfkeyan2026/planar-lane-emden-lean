import PaperMulticoreEnergyData
import NonlinearExteriorPowerJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.Residual
local notation "Plane" => PlanarPDE.Plane

theorem EnergyAtoms.moving_exterior_value_bound {D:Domain} {p q:ℕ→ℝ}
    {hp:∀n,0<p n} {hq:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    (A:EnergyAtoms D p q hp hq Z) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    {k₀:ℝ} (hk₀:0<k₀) (hratio:∀n,k₀≤q n/p n)
    (ξ:closure D.region→ℕ→Plane) (hξ:∀a∈A.points,Tendsto (ξ a) atTop (𝓝 (a:Plane)))
    {r:ℝ} (hr:0<r) :
    ∃C>0,∀ᶠn in atTop,∀x∈closure D.region,(∀a∈A.points,r≤dist x (ξ a n))→
      |(Z n).u x|+|(Z n).v x|≤C/p n := by
  classical
  let U:=⋃a∈A.points,ball (a:Plane) (r/2)
  have hU:IsOpen U:=isOpen_iUnion (fun a=>isOpen_iUnion (fun _=>isOpen_ball))
  have hS:IsCompact (closure D.region\U):=D.compact.diff hU
  have hdis:∀a∈A.points,(a:Plane)∉closure D.region\U:=by
    intro a ha h
    exact h.2 (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,mem_ball_self (by positivity)⟩⟩)
  obtain ⟨C,hC,hbound⟩:=A.off_atoms_compact_bound hpt hqt hk₀ hratio hS sdiff_subset hdis
  have hc:∀a:{a // a∈A.points},∀ᶠn in atTop,ξ a n∈ball (a:Plane) (r/2):=
    fun a=>(hξ a a.property).eventually (ball_mem_nhds _ (by positivity))
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,Filter.eventually_all.mpr hc] with n hn hcenter x hx hout
  apply hn x ⟨hx,?_⟩
  intro hxU
  obtain ⟨a,ha⟩:=mem_iUnion.mp hxU
  obtain ⟨ha,hxa⟩:=mem_iUnion.mp ha
  have ht:=dist_triangle x (a:Plane) (ξ a n)
  have hc':dist (a:Plane) (ξ a n)<r/2:=by
    simpa only [mem_ball,dist_comm] using hcenter ⟨a,ha⟩
  have hxa':dist x (a:Plane)<r/2:=mem_ball.mp hxa
  linarith [hout a ha]

/-- Away from the finitely many moving cores, the two genuine ordinary
sources decay faster than any prescribed exponential in p. -/
theorem EnergyAtoms.moving_exterior_source_decay {D:Domain} {p q:ℕ→ℝ}
    {hp:∀n,0<p n} {hq:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    (A:EnergyAtoms D p q hp hq Z) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (ξ:closure D.region→ℕ→Plane) (hξ:∀a∈A.points,Tendsto (ξ a) atTop (𝓝 (a:Plane)))
    {r:ℝ} (hr:0<r) {M:ℝ} (hM:0≤M) :
    ∀ᶠn in atTop,∀x∈closure D.region,(∀a∈A.points,r≤dist x (ξ a n))→
      ((Z n).v x)^(p n)+((Z n).u x)^(q n)≤Real.exp (-M*p n) := by
  obtain ⟨C,hC,hbound⟩:=A.moving_exterior_value_bound hpt hqt hk₀ (fun n=>(hratio n).1) ξ hξ hr
  obtain ⟨P,_hP,hjets⟩:=uniform_small_power_two_jets (C₀:=0) (k₁:=k₁) hC.le (by norm_num) hk₀ hM
  filter_upwards [hbound,hpt.eventually_ge_atTop P] with n hn hpn x hx hout
  have hpos:0≤(Z n).u x ∧ 0≤(Z n).v x:=by
    by_cases hi:x∈D.region
    · exact ⟨((Z n).positive_u x hi).le,((Z n).positive_v x hi).le⟩
    · have hf:=PlanarPDE.mem_frontier_of_not_mem D hx hi
      rw [(Z n).boundary_u x hf,(Z n).boundary_v x hf]
      exact ⟨le_rfl,le_rfl⟩
  have hh:=(hjets (p n) (q n/p n) hpn (hratio n)).2.2
    ((Z n).u x) ((Z n).v x) 0 0 (hn x hx hout) (by simp) (by simp)
  have hqeq:q n/p n*p n=q n:=div_mul_cancel₀ _ (hp n).ne'
  simp only [add_zero,hqeq,max_eq_left hpos.1,max_eq_left hpos.2,
    abs_of_nonneg (Real.rpow_nonneg hpos.1 _),abs_of_nonneg (Real.rpow_nonneg hpos.2 _)] at hh
  linarith [abs_nonneg (deriv (fun t:ℝ=>(max t 0)^(p n)) ((Z n).v x)),
    abs_nonneg (deriv (fun t:ℝ=>(max t 0)^(q n)) ((Z n).u x)),
    abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^(p n))) ((Z n).v x)),
    abs_nonneg (deriv (deriv (fun t:ℝ=>(max t 0)^(q n))) ((Z n).u x))]

end PlanarArxiv.Multicore
