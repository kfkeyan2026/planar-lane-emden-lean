import PaperMulticoreSourceDensityBound
import PaperMulticoreFullTightness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

def peakSourceU {D : Domain} {p q : ℕ→ℝ} (Z : ∀n,Solution D (p n) (q n))
    (ξ : ℕ→Plane) (r : ℝ) (n : ℕ) : Plane→ℝ :=
  (ball (0:Plane) (r/peakScale Z ξ n)).indicator
    (fun y=>RadialPower.powerSource (p n) (peakNormalizedV Z ξ n y))

def peakSourceV {D : Domain} {p q : ℕ→ℝ} (Z : ∀n,Solution D (p n) (q n))
    (ξ : ℕ→Plane) (r : ℝ) (n : ℕ) : Plane→ℝ :=
  (ball (0:Plane) (r/peakScale Z ξ n)).indicator
    (fun y=>RadialPower.powerSource (q n) (peakNormalizedU Z ξ n y))

theorem normalized_source_core_continuous {D : Domain} {w : Plane→ℝ}
    (hw : ContinuousOn w (closure D.region)) {p δ B r : ℝ} (hp : 0<p) (hδ : 0<δ)
    {ξ : Plane} (hball : closedBall ξ r⊆D.region) :
    ContinuousOn (fun y=>RadialPower.powerSource p (p*(w (ξ+δ • y)/B-1)))
      (closedBall (0:Plane) (r/δ)) := by
  have hm : MapsTo (fun y:Plane=>ξ+δ • y) (closedBall 0 (r/δ)) (closure D.region) := by
    intro y hy
    apply subset_closure (hball ?_)
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    have hyN : ‖y‖≤r/δ := by simpa only [mem_closedBall,dist_zero_right] using hy
    nlinarith [(le_div_iff₀ hδ).mp hyN]
  have hc := hw.comp (by fun_prop : ContinuousOn (fun y:Plane=>ξ+δ • y) (closedBall 0 (r/δ))) hm
  exact (RadialPower.powerSource_continuous hp).comp_continuousOn
    (((hc.div_const B).sub continuousOn_const).const_mul p)

theorem truncated_normalized_source_integrable {D : Domain} {w : Plane→ℝ}
    (hw : ContinuousOn w (closure D.region)) {p δ B r : ℝ} (hp : 0<p) (hδ : 0<δ)
    {ξ : Plane} (hball : closedBall ξ r⊆D.region) :
    Integrable ((ball (0:Plane) (r/δ)).indicator
      (fun y=>RadialPower.powerSource p (p*(w (ξ+δ • y)/B-1)))) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  exact ((normalized_source_core_continuous hw hp hδ hball).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem peakSource_nonnegative {D : Domain} {p q : ℕ→ℝ}
    (Z : ∀n,Solution D (p n) (q n)) (ξ : ℕ→Plane) (r : ℝ) (n : ℕ) :
    (∀y,0≤peakSourceU Z ξ r n y) ∧ (∀y,0≤peakSourceV Z ξ r n y) := by
  constructor <;> intro y
  · exact indicator_nonneg (fun z _=>Real.rpow_nonneg (le_max_right _ _) _) y
  · exact indicator_nonneg (fun z _=>Real.rpow_nonneg (le_max_right _ _) _) y

/-- All actual truncated sources are integrable and uniformly bounded
on the entire plane after one common finite prefix. -/
theorem actual_truncated_source_bounds (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n)) :
    ∃M>0,∀ᶠn in atTop,Integrable (peakSourceU Z ξ (R/2) n) ∧
      Integrable (peakSourceV Z ξ (R/2) n) ∧
      (∀y,peakSourceU Z ξ (R/2) n y≤M ∧ peakSourceV Z ξ (R/2) n y≤M) := by
  obtain ⟨M,hM,hb⟩ := actual_normalized_source_density_bound D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
    ha hR hball hsep ξ hξ hmax
  have hscale := actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hloc := (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax).1
  refine ⟨M,hM,?_⟩
  filter_upwards [hb,center_ball_eventually_inside hloc hR] with n hn hc
  have hδp : 0<peakScale Z ξ n := (hscale.2 n).2.1
  refine ⟨truncated_normalized_source_integrable (Z n).continuous_v (hp n) hδp (hc.trans hball),
    truncated_normalized_source_integrable (Z n).continuous_u (hq n) hδp (hc.trans hball),?_⟩
  intro y
  by_cases hy : y∈ball (0:Plane) ((R/2)/peakScale Z ξ n)
  · simp only [peakSourceU,peakSourceV,indicator_of_mem hy]
    exact (hn.2.2 y (ball_subset_closedBall hy)).2.2
  · simp only [peakSourceU,peakSourceV,indicator_of_notMem hy]
    exact ⟨hM.le,hM.le⟩

end PlanarArxiv.Multicore
