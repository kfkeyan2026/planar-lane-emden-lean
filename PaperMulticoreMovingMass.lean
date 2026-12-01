import PaperPowerBallLimit
import FinitePowerSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarArxiv.Concentration RadialPower.ReversePohozaev
local notation "Plane" => PlanarPDE.Plane

/-- Atomic weak convergence controls the physical source or energy mass
in a disk about its actual moving maximum. The moving disk is squeezed
between two fixed continuity disks of the given atomic measure. -/
theorem scaled_power_movingBall_limit (D : Domain)
    (w : ℕ → Plane → ℝ) (hw : ∀ n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n,∀ x∈D.region,0<w n x)
    (b t : ℕ → ℝ) (hb : ∀ n,0<b n) (ht : ∀ n,0≤t n)
    {μ : FiniteMeasure (closure D.region)}
    (hweak : Tendsto (fun n => Real.toNNReal (t n) • domainPowerClosureFinite D (w n) (hw n) (b n) (hb n))
      atTop (𝓝 μ))
    (F : Finset (closure D.region)) (c : closure D.region → ℝ)
    (hμ : (μ : Measure (closure D.region))=∑ a∈F,ENNReal.ofReal (c a) • Measure.dirac a)
    {a : closure D.region} (ha : a∈F) (hc : 0≤c a) {r : ℝ} (hr : 0<r)
    (hball : closedBall (a:Plane) (2*r)⊆D.region)
    (hsep : ∀ z∈F,z≠a → 2*r<dist z a)
    (ξ : ℕ → Plane) (hξ : Tendsto ξ atTop (𝓝 (a:Plane))) :
    Tendsto (fun n => t n*(∫ x in ball (ξ n) r,(w n x)^(b n))) atTop (𝓝 (c a)) := by
  have hsmall := scaled_power_closedBall_limit D w hw hpos b t hb ht hweak F c hμ ha hc
    (by linarith : 0<r/2) ((closedBall_subset_closedBall (by linarith : r/2≤2*r)).trans hball)
    (fun z hz hza => (by linarith : r/2<2*r).trans (hsep z hz hza))
  have hlarge := scaled_power_closedBall_limit D w hw hpos b t hb ht hweak F c hμ ha hc
    (by linarith : 0<2*r) hball hsep
  simp_rw [plane_closedBall_integral_eq_ball] at hsmall hlarge
  have hclose : ∀ᶠ n in atTop,dist (ξ n) (a:Plane)<r/2 :=
    hξ.eventually (ball_mem_nhds (a:Plane) (by linarith : 0<r/2))
  have hbounds : ∀ᶠ n in atTop,
      t n*(∫ x in ball (a:Plane) (r/2),(w n x)^(b n)) ≤
        t n*(∫ x in ball (ξ n) r,(w n x)^(b n)) ∧
      t n*(∫ x in ball (ξ n) r,(w n x)^(b n)) ≤
        t n*(∫ x in ball (a:Plane) (2*r),(w n x)^(b n)) := by
    filter_upwards [hclose] with n hn
    have hsm : ball (a:Plane) (r/2) ⊆ ball (ξ n) r := by
      intro x hx
      have hh := dist_triangle x (a:Plane) (ξ n)
      have hx' : dist x (a:Plane)<r/2 := hx
      have hn' : dist (a:Plane) (ξ n)<r/2 := by simpa only [dist_comm] using hn
      change dist x (ξ n)<r
      linarith
    have hlg : ball (ξ n) r ⊆ ball (a:Plane) (2*r) := by
      intro x hx
      have hh := dist_triangle x (ξ n) (a:Plane)
      have hx' : dist x (ξ n)<r := hx
      change dist x (a:Plane)<2*r
      linarith
    have hdom : ball (a:Plane) (2*r)⊆D.region := ball_subset_closedBall.trans hball
    have hi := domain_positive_power_integrable D (hw n) (hb n)
    have hposlg : ∀ᵐ x ∂volume.restrict (ball (a:Plane) (2*r)),0≤(w n x)^(b n) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact Real.rpow_nonneg (hpos n x (hdom hx)).le _
    have hposmv : ∀ᵐ x ∂volume.restrict (ball (ξ n) r),0≤(w n x)^(b n) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact Real.rpow_nonneg (hpos n x (hdom (hlg hx))).le _
    constructor
    · apply mul_le_mul_of_nonneg_left _ (ht n)
      exact setIntegral_mono_set (hi.mono_set (hlg.trans hdom)) hposmv (Eventually.of_forall hsm)
    · apply mul_le_mul_of_nonneg_left _ (ht n)
      exact setIntegral_mono_set (hi.mono_set hdom) hposlg (Eventually.of_forall hlg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsmall hlarge
    (by filter_upwards [hbounds] with n hn; exact hn.1)
    (by filter_upwards [hbounds] with n hn; exact hn.2)

end PlanarArxiv.Multicore
