import LinearActualCutoffCommutator
import LinearTestingWeightSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionCell LinearInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The fixed scalar cutoffs required by the actual testing construction
exist; this is the genuine smooth bump, not a derivative-bound certificate. -/
theorem exists_smooth_radial_testing_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℝ→ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ᶠr in 𝓝 (0:ℝ),χ r=1) ∧ (∀r,R≤r→χ r=0) ∧
      (∀r,0≤χ r ∧ χ r≤1) := by
  let b : ContDiffBump (0:ℝ) :=
    { rIn := R/2, rOut := R, rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  refine ⟨b,b.contDiff,b.eventuallyEq_one,?_,?_⟩
  · intro r hr
    apply b.zero_of_le_dist
    change R≤dist r 0
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hR.le.trans hr)]
    exact hr
  · intro r
    exact ⟨b.nonneg,b.le_one⟩

/-- The literal scalar radial cutoff of the manuscript has actual paired
commutator L1 size O(epsilon), without any assumed cutoff-derivative or
commutator bound. All constants precede the physical parameters and centres. -/
theorem actual_radial_cutoff_commutator_integral {Ω : Set Plane}
    (hb : Bornology.IsBounded Ω) {χ : ℝ→ℝ} (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠr in 𝓝 (0:ℝ),χ r=1) {R : ℝ} (hout : ∀r,R≤r→χ r=0)
    {k₀ k₁ m l u E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤E →
      2 < p ∧ 2 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s, ∀ ξ e : Plane,
      ‖e‖≤1 →
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
      let V := physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
      let Tu := fun x => (p*δ)*fderiv ℝ U x e
      let Tv := fun x => (p*δ)*fderiv ℝ V x e
      IntegrableOn (fun x=>|cutoffCommutator (fun y=>χ ‖y-ξ‖) Tu x|+
        |cutoffCommutator (fun y=>χ ‖y-ξ‖) Tv x|) Ω ∧
      (∫x in Ω,|cutoffCommutator (fun y=>χ ‖y-ξ‖) Tu x|+
        |cutoffCommutator (fun y=>χ ‖y-ξ‖) Tv x|) ≤
          C*Real.exp (-(p*concentrationRate κ)) := by
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hc : ContDiff ℝ 2 (fun y : Plane=>χ ‖y‖) := by
    simpa using radial_cutoff_contDiff (n:=2) hχ hnear (0:Plane)
  have hin (y : Plane) (hy : ‖y‖<d) : χ ‖y‖=1 := by
    apply hball
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_norm] using hy
  exact actual_physical_cutoff_commutator_integral hb hc hin
    (fun y hy=>hout ‖y‖ hy) hJ hk₀ hk hm hd hE

end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.exists_smooth_radial_testing_cutoff
#print axioms RadialPower.ProjectedLinear.actual_radial_cutoff_commutator_integral

