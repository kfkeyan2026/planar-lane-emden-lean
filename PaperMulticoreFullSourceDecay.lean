import PaperMulticoreFullLogTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem powerSource_bound_of_log {p z C m : ℝ} (hp : 0<p) (y : Plane)
    (hz : z≤C-m*Real.log (1+‖y‖)) :
    RadialPower.powerSource p z≤Real.exp C*(1+‖y‖)^(-m) := by
  apply (RadialPower.powerSource_le_exp hp z).trans
  apply (Real.exp_le_exp.mpr hz).trans_eq
  rw [Real.rpow_def_of_pos (by positivity),←Real.exp_add]
  congr 1
  ring

/-- The actual ordinary positive-base powers, rather than auxiliary
positive-part extensions, have the stated uniform polynomial decay. -/
theorem actual_v_peak_full_source_decay (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) (2*R)⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n))
    {m : ℝ} (hm : 2 < m)
    (hmass : ∀κ∈Icc k₀ k₁,m<2*(1+κ) ∧ m<2*(1+κ⁻¹)) :
    ∃C>0,∀ᶠn in atTop,∀y:Plane,‖y‖≤(R/4)/peakScale Z ξ n→
      (1+peakNormalizedV Z ξ n y/p n)^(p n)≤C*(1+‖y‖)^(-m) ∧
      (1+peakNormalizedU Z ξ n y/q n)^(q n)≤C*(1+‖y‖)^(-m) := by
  obtain ⟨C,hC,ht⟩ := actual_v_peak_full_log_tail D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
    ha hR hball hsep ξ hξ hmax hm hmass
  have hbR : closedBall (a:Plane) R⊆D.region :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  obtain ⟨M,hM,hbase⟩ := actual_normalized_source_density_bound D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
    ha hR hbR hsep ξ hξ hmax
  have hscale := actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hbR hsep ξ hξ hmax
  refine ⟨Real.exp C,Real.exp_pos C,?_⟩
  filter_upwards [ht,hbase] with n hn hb y hy
  have hδ : 0<peakScale Z ξ n := (hscale.2 n).2.1
  have hy' : y∈closedBall (0:Plane) ((R/2)/peakScale Z ξ n) := by
    rw [mem_closedBall,dist_zero_right]
    exact hy.trans (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hpos := hb.2.2 y hy'
  have hu := powerSource_bound_of_log (hq n) y (hn y hy).1
  have hv := powerSource_bound_of_log (hp n) y (hn y hy).2
  simpa only [RadialPower.powerSource,max_eq_left hpos.1.le,max_eq_left hpos.2.1.le] using And.intro hv hu

end PlanarArxiv.Multicore
