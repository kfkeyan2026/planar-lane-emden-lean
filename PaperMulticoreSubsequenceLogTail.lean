import PaperMulticoreFieldLogDecay
import PaperMulticoreTightSourceExcess
import PaperMulticoreActualLogRepresentation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

/-- The actual extracted pair satisfies every strict subcritical
logarithmic slope on the prescribed smaller physical core. -/
theorem TightPeakLimit.pointwise_log_tail {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn : IsPreconnected D.region) {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁)
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R)
    {a : closure D.region} (ha : a∈A.points) (hR : 0<R)
    (hball : closedBall (a:Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n))
    {m : ℝ} (hm : 0 ≤ m) (hmU : m<2*(1+T.κ)) (hmV : m<2*(1+T.κ⁻¹)) :
    ∃C>0,∀ᶠn in atTop,∀y:Plane,‖y‖≤(R/4)/peakScale Z ξ (T.j n)→
      peakNormalizedU Z ξ (T.j n) y≤C-m*Real.log (1+‖y‖) ∧
      peakNormalizedV Z ξ (T.j n) y≤C-m*Real.log (1+‖y‖) := by
  obtain ⟨M₀,hM₀,hbase⟩ := actual_normalized_source_density_bound D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
    ha hR hball hsep ξ hξ hmax
  obtain ⟨M₁,hM₁,hdensity⟩ := actual_truncated_source_bounds D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
    ha hR hball hsep ξ hξ hmax
  obtain ⟨C₁,hC₁,hcomp⟩ := actual_v_peak_normalized_comparison D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
    ha hR hball hsep ξ hξ hmax
  obtain ⟨E,hE,hrep⟩ := actual_centered_log_representation D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
    ha hR hball hsep ξ hξ hmax
  have hscale := actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hloc := (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax).1
  let M := M₀+M₁+C₁+1
  have hM : 0<M := by dsimp [M]; positivity
  let B := 2*Real.pi*(2*(1+T.κ))+2*Real.pi*(2*(1+T.κ⁻¹))+1
  have hB : 0<B := by dsimp [B]; have hk:=T.ratio_pos; positivity
  have hbU : 2*Real.pi*(2*(1+T.κ))<B := by
    have hk:=T.ratio_pos
    have hh : 0<2*Real.pi*(2*(1+T.κ⁻¹)) := by positivity
    dsimp [B]
    linarith
  have hbV : 2*Real.pi*(2*(1+T.κ⁻¹))<B := by
    have hk:=T.ratio_pos
    have hh : 0<2*Real.pi*(2*(1+T.κ)) := by positivity
    dsimp [B]
    linarith
  obtain ⟨K,hK,hcore⟩ := T.core_excess_mass hmU hmV
  obtain ⟨C,hC,hdec⟩ := field_log_decay_from_core_mass hM.le hB.le hE.le (by linarith : 0≤K) hm
  have hju := T.total_source_limits.1.eventually (gt_mem_nhds hbU)
  have hjv := T.total_source_limits.2.eventually (gt_mem_nhds hbV)
  refine ⟨C,hC,?_⟩
  filter_upwards [T.strictMono.tendsto_atTop.eventually hbase,
    T.strictMono.tendsto_atTop.eventually hdensity,T.strictMono.tendsto_atTop.eventually hcomp,
    T.strictMono.tendsto_atTop.eventually hrep,
    T.strictMono.tendsto_atTop.eventually (center_ball_eventually_inside hloc hR),hcore,hju,hjv]
    with n hn hd hc he hinside hmass hmu hmv
  let d := (R/2)/peakScale Z ξ (T.j n)
  have hδ : 0<peakScale Z ξ (T.j n) := (hscale.2 (T.j n)).2.1
  have hdpos : 0<d := by dsimp [d]; positivity
  have hhalf : d/2=(R/4)/peakScale Z ξ (T.j n) := by dsimp [d]; ring
  have heU := (T.truncated_source_eq n).1
  have heV := (T.truncated_source_eq n).2
  simp only [heU,heV] at hmass hmu hmv
  have hupper y (hy:‖y‖≤d/2) :
      peakNormalizedU Z ξ (T.j n) y≤M ∧ peakNormalizedV Z ξ (T.j n) y≤M := by
    have hx : ξ (T.j n)+peakScale Z ξ (T.j n) • y∈closedBall (a:Plane) R := by
      apply hinside
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hhalf] at hy
      nlinarith [(le_div_iff₀ hδ).mp hy]
    exact ⟨(hc.1 _ hx).1.trans (by dsimp [M]; linarith),
      (hc.1 _ hx).2.trans hM.le⟩
  have hsU z (hz:d<‖z‖) : peakSourceU Z ξ (R/2) (T.j n) z=0 := by
    apply indicator_of_notMem
    simpa only [mem_ball,dist_zero_right] using (not_lt_of_ge hz.le)
  have hsV z (hz:d<‖z‖) : peakSourceV Z ξ (R/2) (T.j n) z=0 := by
    apply indicator_of_notMem
    simpa only [mem_ball,dist_zero_right] using (not_lt_of_ge hz.le)
  have hrepU y (hy:‖y‖≤d/2) :
      |peakNormalizedU Z ξ (T.j n) y-peakNormalizedU Z ξ (T.j n) 0-
        (1/(2*Real.pi))*(∫z,(Real.log ‖z‖-Real.log ‖y-z‖)*peakSourceU Z ξ (R/2) (T.j n) z)|≤E := by
    rw [(peakSource_log_integrals Z ξ (R/2) (T.j n) y).1]
    exact (he y (hhalf ▸ hy)).1
  have hrepV y (hy:‖y‖≤d/2) :
      |peakNormalizedV Z ξ (T.j n) y-peakNormalizedV Z ξ (T.j n) 0-
        (1/(2*Real.pi))*(∫z,(Real.log ‖z‖-Real.log ‖y-z‖)*peakSourceV Z ξ (R/2) (T.j n) z)|≤E := by
    rw [(peakSource_log_integrals Z ξ (R/2) (T.j n) y).2]
    exact (he y (hhalf ▸ hy)).2
  have hu := hdec hd.1 (peakSource_nonnegative Z ξ (R/2) (T.j n)).1
    (fun z=>(hd.2.2 z).1.trans (by dsimp [M]; linarith)) hmu.le hdpos.le hsU hmass.1
    (hn.1.trans (by dsimp [M]; linarith)) (fun y hy=>(hupper y hy).1) hrepU
  have hv := hdec hd.2.1 (peakSource_nonnegative Z ξ (R/2) (T.j n)).2
    (fun z=>(hd.2.2 z).2.trans (by dsimp [M]; linarith)) hmv.le hdpos.le hsV hmass.2
    (by rw [hn.2.1,abs_zero]; exact hM.le) (fun y hy=>(hupper y hy).2) hrepV
  intro y hy
  exact ⟨hu y (hhalf.symm ▸ hy),hv y (hhalf.symm ▸ hy)⟩

end PlanarArxiv.Multicore
