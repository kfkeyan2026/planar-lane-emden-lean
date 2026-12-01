import GreenQuotientPositiveTests
import GreenQuotientPositivePairing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal BoundedContinuousFunction
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectionWeak RadialPower.ProjectedLinear RadialPower.SignedGreen
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Weak Dirichlet positivity for a continuous representative and measurable
 nonnegative forcing. The proof tests against true nonnegative classical
 adjoint solutions; it imposes no C2 regularity on the original solution. -/
theorem weak_dirichlet_nonneg {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : ∀ᵐx∂volume.restrict Ω,0≤f x)
    (hP : IsH01Poisson Ω f u) (hu : ContinuousOn u (closure Ω)) :
    ∀x∈closure Ω,0≤u x := by
  let U := closedDatumExtension (closedContinuousDatum hb u hu)
  have hUeq (x : E) (hx : x∈closure Ω) : U x=u x :=
    closedDatumExtension_apply _ x hx
  have hUn : ∀x∈Ω,0≤U x := by
    apply continuous_nonneg_of_smooth_nonnegative_tests hΩ U.continuous
    intro φ hφ hφc _hφΩ hφn
    have hi := weak_poisson_nonnegative_smooth_pairing hΩ hb hg hf hP hφ hφc hφn
    convert hi using 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [hUeq x (subset_closure hx)]
  have hclosed : IsClosed {x : E | 0≤U x} := isClosed_le continuous_const U.continuous
  have hcl := closure_minimal hUn hclosed
  intro x hx
  rw [← hUeq x hx]
  exact hcl hx

/-- Comparison for the same actual weak Dirichlet problem, with only
 continuous representatives and an almost-everywhere source order. -/
theorem weak_dirichlet_mono {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {f g u v : E → ℝ} (hfg : ∀ᵐx∂volume.restrict Ω,f x≤g x)
    (hu : IsH01Poisson Ω f u) (hv : IsH01Poisson Ω g v)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω)) :
    ∀x∈closure Ω,u x≤v x := by
  have hdiff : IsH01Poisson Ω (fun x=>g x-f x) (fun x=>v x-u x) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using
      isH01Poisson_add hΩ hv (isH01Poisson_smul hΩ hu (-1))
  have hn := weak_dirichlet_nonneg hΩ hb hg
    (hfg.mono (fun x hx => sub_nonneg.mpr hx)) hdiff (hvc.sub huc)
  intro x hx
  exact sub_nonneg.mp (hn x hx)

/-- Positivity of the genuinely constructed bounded-data inverse. -/
theorem boundedDirichletRep_nonneg {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {f : E → ℝ} (hf : MemLp f ∞ (volume.restrict Ω))
    (hfn : ∀ᵐx∂volume.restrict Ω,0≤f x) :
    ∀x∈closure Ω,0≤boundedDirichletRep hΩ hb hg f hf x :=
  weak_dirichlet_nonneg hΩ hb hg hfn (boundedDirichletRep_spec hΩ hb hg f hf).2.1
    (boundedDirichletRep_spec hΩ hb hg f hf).1.continuousOn

/-- Absolute-value domination for the actual bounded-data Dirichlet inverse. -/
theorem boundedDirichletRep_abs_le {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {f : E → ℝ} (hf : MemLp f ∞ (volume.restrict Ω)) :
    ∀x∈closure Ω,|boundedDirichletRep hΩ hb hg f hf x|≤
      boundedDirichletRep hΩ hb hg (fun x=>|f x|) hf.norm x := by
  have hF := boundedDirichletRep_spec hΩ hb hg f hf
  have hA := boundedDirichletRep_spec hΩ hb hg (fun x=>|f x|) hf.norm
  have hhi := weak_dirichlet_mono hΩ hb hg (Eventually.of_forall (fun x=>le_abs_self (f x)))
    hF.2.1 hA.2.1 hF.1.continuousOn hA.1.continuousOn
  have hneg : IsH01Poisson Ω (fun x=>-f x)
      (fun x=>-boundedDirichletRep hΩ hb hg f hf x) := by
    simpa only [neg_one_mul] using isH01Poisson_smul hΩ hF.2.1 (-1)
  have hlo := weak_dirichlet_mono hΩ hb hg (Eventually.of_forall (fun x=>neg_le_abs (f x)))
    hneg hA.2.1 hF.1.continuousOn.neg hA.1.continuousOn
  intro x hx
  exact abs_le.mpr ⟨neg_le.mp (hlo x hx),hhi x hx⟩

end PlanarPDE.GreenQuotient
