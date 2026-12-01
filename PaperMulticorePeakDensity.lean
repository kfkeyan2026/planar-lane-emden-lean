import PaperPowerBallLimit
import PaperFiniteSuperlevelSourceBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- A bound for a true local peak controls the scaled energy on every
smaller physical disk, with its actual planar area. -/
theorem scaled_energy_ball_peak_bound (D : Domain) {w : Plane→ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀x∈D.region,0<w x)
    {p t C M N r : ℝ} (hp : 0<p) (ht : 0≤t) (htp : t≤C*p)
    (_hC : 0≤C) (hM : 0≤M) (hN : 0≤N) {a : Plane} (hr : 0<r)
    (hball : closedBall a r⊆D.region)
    (hmax : ∀x∈closedBall a r,w x≤N) (hNM : N≤M) :
    t*(∫x in closedBall a r,(w x)^(p+1))≤C*M*Real.pi*r^2*(p*N^p) := by
  have hi := (domain_positive_power_integrable D hw (by linarith : 0<p+1)).mono_set hball
  have hI : (∫x in closedBall a r,(w x)^(p+1))≤volume.real (closedBall a r)*(N^p*M) := by
    calc
      _ ≤ ∫_x in closedBall a r,N^p*M := by
        apply setIntegral_mono_on hi (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne) measurableSet_closedBall
        intro x hx
        rw [Real.rpow_add_one (hpos x (hball hx)).ne']
        exact mul_le_mul (Real.rpow_le_rpow (hpos x (hball hx)).le (hmax x hx) hp.le)
          ((hmax x hx).trans hNM) (hpos x (hball hx)).le (Real.rpow_nonneg hN _)
      _ = _ := by rw [setIntegral_const,smul_eq_mul]
  have hvol : volume.real (closedBall a r)=Real.pi*r^2 := by
    rw [Measure.real,EuclideanSpace.volume_closedBall_fin_two]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]
  calc
    _ ≤ t*(volume.real (closedBall a r)*(N^p*M)) := mul_le_mul_of_nonneg_left hI ht
    _ ≤ (C*p)*(volume.real (closedBall a r)*(N^p*M)) :=
      mul_le_mul_of_nonneg_right htp (by positivity)
    _ = _ := by rw [hvol]; ring

/-- A positive energy atom forces p times the pth power of every true
local peak to diverge. In particular a nonvanishing blow-up scale cannot
hide in a subsequence of bounded source densities. -/
theorem atomic_energy_forces_peak_density_divergence (D : Domain)
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x)
    (p t N : ℕ→ℝ) (hp : ∀n,0<p n) (ht : ∀n,0≤t n)
    {C M : ℝ} (hC : 0<C) (hM : 0<M) (htp : ∀n,t n≤C*p n)
    (hNM : ∀ᶠn in atTop,N n≤M)
    {μ : FiniteMeasure (closure D.region)}
    (hweak : Tendsto (fun n=>Real.toNNReal (t n) •
      domainPowerClosureFinite D (w n) (hw n) (p n+1) (by linarith [hp n])) atTop (𝓝 μ))
    (F : Finset (closure D.region)) (c : closure D.region→ℝ)
    (hμ : (μ : Measure (closure D.region))=∑a∈F,ENNReal.ofReal (c a) • Measure.dirac a)
    {a : closure D.region} (ha : a∈F) (hc : 0<c a)
    {R : ℝ} (hR : 0<R) (hball : closedBall (a : Plane) R⊆D.region)
    (hsep : ∀b∈F,b≠a → R<dist b a)
    (hmax : ∀n,∀x∈closedBall (a : Plane) R,w n x≤N n) :
    Tendsto (fun n=>p n*(N n)^(p n)) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro L
  let B := max L 1
  have hB : 0<B := zero_lt_one.trans_le (le_max_right _ _)
  let r := min (R/2) (min 1 (c a/(4*C*M*Real.pi*B)))
  have hr : 0<r := lt_min (half_pos hR) (lt_min zero_lt_one (by positivity))
  have hrR : r≤R := (min_le_left _ _).trans (by linarith)
  have hr1 : r≤1 := (min_le_left _ _).trans' (min_le_right _ _)
  have hrr : r≤c a/(4*C*M*Real.pi*B) := (min_le_right _ _).trans' (min_le_right _ _)
  have hlim := scaled_power_closedBall_limit D w hw hpos (fun n=>p n+1) t
    (fun n=>by linarith [hp n]) ht hweak F c hμ ha hc.le hr
    ((closedBall_subset_closedBall hrR).trans hball)
    (fun b hb hba=>hrR.trans_lt (hsep b hb hba))
  have hfloor := hlim.eventually (lt_mem_nhds (show c a/2<c a by linarith))
  filter_upwards [hfloor,hNM] with n hn hNMn
  have hN : 0<N n := (hpos n a (hball (mem_closedBall_self hR.le))).trans_le
    (hmax n a (mem_closedBall_self hR.le))
  by_contra hbad
  have hnb : p n*(N n)^(p n)≤B := (not_le.mp hbad).le.trans (le_max_left _ _)
  have hbnd := scaled_energy_ball_peak_bound D (hw n) (hpos n) (hp n) (ht n) (htp n)
    hC.le hM.le hN.le hr ((closedBall_subset_closedBall hrR).trans hball)
    (fun x hx=>hmax n x (closedBall_subset_closedBall hrR hx)) hNMn
  have hterm : C*M*Real.pi*r^2*(p n*(N n)^(p n))≤c a/4 := by
    have hrr' := (le_div_iff₀ (by positivity : 0<4*C*M*Real.pi*B)).mp hrr
    have hsq : r^2≤r := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hnb (show 0≤C*M*Real.pi*r^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsq (show 0≤C*M*Real.pi*B by positivity)
    nlinarith
  exact (not_lt_of_ge (hbnd.trans hterm)) (by linarith)

end PlanarArxiv.Multicore
