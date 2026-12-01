import PaperMulticoreTotalSourceBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The ordinary normalized sources are uniformly bounded on the whole
moving 2rho core, not merely on each fixed rescaled compact. -/
theorem actual_normalized_source_density_bound (D : Domain)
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
    ∃M>0,∀ᶠn in atTop,|peakNormalizedU Z ξ n 0|≤M ∧ peakNormalizedV Z ξ n 0=0 ∧
      ∀y∈closedBall (0:Plane) ((R/2)/peakScale Z ξ n),
        0<1+peakNormalizedV Z ξ n y/p n ∧ 0<1+peakNormalizedU Z ξ n y/q n ∧
        RadialPower.powerSource (p n) (peakNormalizedV Z ξ n y)≤M ∧
        RadialPower.powerSource (q n) (peakNormalizedU Z ξ n y)≤M := by
  obtain ⟨C,hC,hcomp⟩ := actual_v_peak_normalized_comparison D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
    ha hR hball hsep ξ hξ hmax
  have hscale := actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hloc := (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax).1
  let M := C+Real.exp C+1
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  filter_upwards [hcomp,center_ball_eventually_inside hloc hR] with n hn hc
  have hBp : 0<peakB Z ξ n := (Z n).positive_v (ξ n) (hball (hξ n))
  have hAp : 0<peakA Z ξ n := (hscale.2 n).1
  have hδp : 0<peakScale Z ξ n := (hscale.2 n).2.1
  refine ⟨?_,?_,?_⟩
  · simpa only [peakNormalizedU,peakA,peakB,smul_zero,add_zero] using
      hn.2.trans (show C≤M by dsimp [M]; linarith [Real.exp_pos C])
  · simp only [peakNormalizedV,smul_zero,add_zero,peakB]
    rw [div_self (show (Z n).v (ξ n)≠0 from hBp.ne'),sub_self,mul_zero]
  · intro y hy
    have hyN : ‖y‖≤(R/2)/peakScale Z ξ n := by simpa only [mem_closedBall,dist_zero_right] using hy
    have hx : ξ n+peakScale Z ξ n • y∈closedBall (a:Plane) R := by
      apply hc
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδp]
      nlinarith [(le_div_iff₀ hδp).mp hyN]
    have hU : 1+peakNormalizedU Z ξ n y/q n=(Z n).u (ξ n+peakScale Z ξ n • y)/peakA Z ξ n := by
      dsimp [peakNormalizedU]
      field_simp [(hq n).ne']
      ring
    have hV : 1+peakNormalizedV Z ξ n y/p n=(Z n).v (ξ n+peakScale Z ξ n • y)/peakB Z ξ n := by
      dsimp [peakNormalizedV]
      field_simp [(hp n).ne']
      ring
    refine ⟨by rw [hV]; exact div_pos ((Z n).positive_v _ (hball hx)) hBp,
      by rw [hU]; exact div_pos ((Z n).positive_u _ (hball hx)) hAp,?_,?_⟩
    · have hb := (RadialPower.powerSource_le_exp (hp n) (peakNormalizedV Z ξ n y)).trans
        (Real.exp_le_exp.mpr (hn.1 _ hx).2)
      rw [Real.exp_zero] at hb
      exact hb.trans (by dsimp [M]; linarith [Real.exp_pos C])
    · have hb := (RadialPower.powerSource_le_exp (hq n) (peakNormalizedU Z ξ n y)).trans
        (Real.exp_le_exp.mpr (hn.1 _ hx).1)
      exact hb.trans (by dsimp [M]; linarith)

end PlanarArxiv.Multicore
