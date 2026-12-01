import PaperMulticoreEnergyData
import ArxivCoreData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Actual local maximizers exist on each prescribed physical core. -/
theorem actual_v_peak_points_exist {D : Domain} {p q : ℕ→ℝ}
    (Z : ∀n,Solution D (p n) (q n)) {a : Plane} {R : ℝ} (hR : 0<R)
    (hball : closedBall a R⊆D.region) :
    ∃ξ : ℕ→Plane,∀n,ξ n∈closedBall a R ∧ IsMaxOn (Z n).v (closedBall a R) (ξ n) := by
  have he n := (isCompact_closedBall a R).exists_isMaxOn
    ⟨a,mem_closedBall_self hR.le⟩ ((Z n).continuous_v.mono (hball.trans subset_closure))
  choose ξ hξ hm using he
  exact ⟨ξ,fun n=>⟨hξ n,hm n⟩⟩

/-- Every actual local v maximum at a positive energy atom has diverging
source density. The sole bound used here is the proved comparable-peak
estimate on the original C² domain. -/
theorem actual_v_peak_density_diverges (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a : Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a : Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a : Plane) R) (ξ n)) :
    Tendsto (fun n=>p n*((Z n).v (ξ n))^(p n)) atTop atTop := by
  obtain ⟨M,hM,hm⟩ := comparable_sequence_peaks_bounded D hg hconn p q hp hpt hqt Z hk₀ hratio
  have hP n : 0≤P (p n) (q n) := by
    have hpn := hp n
    have hqn := hq n
    unfold P
    positivity
  have hPp n : P (p n) (q n)≤2*p n := by
    unfold P
    apply (div_le_iff₀ (add_pos (hp n) (hq n))).mpr
    nlinarith [sq_nonneg (p n)]
  apply atomic_energy_forces_peak_density_divergence D (fun n=>(Z n).v)
    (fun n=>(Z n).continuous_v) (fun n=>(Z n).positive_v)
    p (fun n=>P (p n) (q n)) (fun n=>(Z n).v (ξ n)) hp hP (by norm_num : (0:ℝ)<2) hM hPp
    (hm.mono fun n hn=>(le_peak D (Z n).continuous_v (subset_closure (hball (hξ n)))).trans hn.2)
    A.limitV A.points A.weightV A.atomicV ha (A.positiveV a ha) hR hball hsep
    (fun n _ hx=>hmax n hx)

/-- All choices of local v maximizers converge to the specified atom,
become interior, and have the exact zero value and gradient of V at zero. -/
theorem actual_v_peak_locations (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a : Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a : Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a : Plane) R) (ξ n)) :
    Tendsto ξ atTop (𝓝 (a : Plane)) ∧
      ∀ᶠn in atTop,ξ n∈ball (a : Plane) R ∧ IsLocalMax (Z n).v (ξ n) ∧
        ∀δ : ℝ,let V := fun y : Plane=>p n*((Z n).v (ξ n+δ • y)/(Z n).v (ξ n)-1)
          V 0=0 ∧ fderiv ℝ V 0=0 := by
  have hdiv := actual_v_peak_density_diverges D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hpos n := (Z n).positive_v (ξ n) (hball (hξ n))
  have hfloor := peak_lower_of_density_divergence hp hpt (fun n=>(hpos n).le) hdiv
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)
  have hloc : Tendsto ξ atTop (𝓝 (a : Plane)) := by
    apply locations_tendsto_of_exterior_smallness (isCompact_closedBall _ _) ξ hξ
      (fun n=>(Z n).v) (by norm_num : (0:ℝ)<1/2) (hfloor.mono fun _ h=>h.le)
    intro S hS hSB haS ε hε
    have hdis : ∀b∈A.points,(b : Plane)∉S := by
      intro b hb hbs
      by_cases hba : b=a
      · exact haS (hba ▸ hbs)
      · exact (not_le_of_gt (hsep b hb hba)) (mem_closedBall.mp (hSB hbs))
    have hs := A.off_atoms_compact_vanish hpt hqt hk₀ (fun n=>(hratio n).1) hS
      (hSB.trans (hball.trans subset_closure)) hdis ε hε
    filter_upwards [hs] with n hn x hx
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hn x hx)
  refine ⟨hloc,?_⟩
  filter_upwards [hloc.eventually (ball_mem_nhds _ hR)] with n hn
  have hl := (hmax n).isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hn) ball_subset_closedBall)
  exact ⟨hn,hl,fun δ=>core_maximum_jet (Z n).v (hp n) (hpos n) hl⟩

end PlanarArxiv.Multicore
