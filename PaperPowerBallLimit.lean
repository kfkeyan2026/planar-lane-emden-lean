import PaperAtomicBallLimit
import ReversePohozaevPhysicalMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The weak atomic limit of the original scaled power density gives the
literal physical closed-disk integral, without any subsequence-dependent radius. -/
theorem scaled_power_closedBall_limit (D : Domain)
    (w : ℕ → Plane → ℝ) (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n, ∀ x ∈ D.region, 0 < w n x)
    (b t : ℕ → ℝ) (hb : ∀ n, 0 < b n) (ht : ∀ n, 0 ≤ t n)
    {μ : FiniteMeasure (closure D.region)}
    (hweak : Tendsto (fun n => Real.toNNReal (t n) • domainPowerClosureFinite D (w n) (hw n) (b n) (hb n))
      atTop (𝓝 μ))
    (F : Finset (closure D.region)) (c : closure D.region → ℝ)
    (hμ : (μ : Measure (closure D.region))=∑ a ∈ F, ENNReal.ofReal (c a) • Measure.dirac a)
    {a : closure D.region} (ha : a ∈ F) (hc : 0 ≤ c a) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (a : Plane) r ⊆ D.region)
    (hsep : ∀ z ∈ F, z ≠ a → r < dist z a) :
    Tendsto (fun n => t n*(∫ x in closedBall (a : Plane) r, (w n x)^(b n)))
      atTop (𝓝 (c a)) := by
  have hlim := finite_weak_atomic_ball_limit hweak F c hμ ha hc hr hsep
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [scaled_domain_power_real_ball D (hw n) (hpos n) (hb n) (ht n) a r,
    inter_eq_right.mpr (ball_subset_closedBall.trans hball)]
  rw [RadialPower.ReversePohozaev.plane_closedBall_integral_eq_ball]

end PlanarArxiv.Concentration
