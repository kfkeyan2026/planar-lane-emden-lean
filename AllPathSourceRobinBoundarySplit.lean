import AllPathSourceRobinCutoffGradient
import LinearDirichletData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.SignedGreen RadialPower.MatchingGreen RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A real interior Green integral and the actual residual Dirichlet solution
control the boundary derivative. The source's individual global bound H is
used for existence only and does not enter the uniform estimate. -/
theorem boundary_gradient_of_cutoff_residual {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω) :
    ∃C : ℝ,0<C ∧ ∀f : E→ℝ,AEStronglyMeasurable f (volume.restrict Ω) →
      ∀H : ℝ,0≤H → (∀ᵐx∂volume.restrict Ω,|f x|≤H) →
      ∀M : ℝ,0≤M → (∀ᵐx∂volume.restrict Ω,|(1-χ x)*f x|≤M) →
      ∀Q : E→ℝ,IsH01Poisson Ω f Q → ContinuousOn Q (closure Ω) →
        ContDiffOn ℝ 1 Q (closure Ω) ∧
        ∀x∈frontier Ω,‖fderivWithin ℝ Q (closure Ω) x‖≤C*(M+∫y in Ω,|f y|) := by
  obtain ⟨A,hA,hlocal⟩ := localized_green_boundary_gradient_bound hΩ hb hg χ hχ hs
  obtain ⟨B,hB,hresidual⟩ := bounded_forcing_dirichlet_C1 hΩ hb hg
  refine ⟨A+B,by positivity,?_⟩
  intro f hf H hH hfb M hM hmb Q hQ hQc
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hfi : IntegrableOn f Ω := memLp_one_iff_integrable.mp
    (MemLp.of_bound hf H (by simpa only [Real.norm_eq_abs] using hfb))
  let P : E→ℝ := fun x=>∫y in Ω,(χ y*canonicalGreen hΩ hb hg (x,y))*f y
  have hPc : ContDiffOn ℝ 1 P (closure Ω) :=
    localized_canonicalGreen_contDiffOn hΩ hb hg χ hχ hc hs hf hH hfb
  have hP : IsH01Poisson Ω (fun y=>χ y*f y) P :=
    localized_canonicalGreen_isH01Poisson hΩ hb hg χ hχ hc hs hf hH hfb
  have hgm : AEStronglyMeasurable (fun x=>(1-χ x)*f x) (volume.restrict Ω) :=
    (continuous_const.sub hχ).aestronglyMeasurable.restrict.mul hf
  obtain ⟨T,hTc,hT,_hTb,hTb,_hunique⟩ := hresidual _ hgm M hM hmb
  have hsum : IsH01Poisson Ω f (fun x=>P x+T x) :=
    isH01Poisson_source_congr hΩ (isH01Poisson_add hΩ hP hT) (by intro x _; dsimp; ring)
  have he : EqOn Q (fun x=>P x+T x) (closure Ω) :=
    continuous_dirichlet_representatives_unique hΩ hb hQ hsum hQc (hPc.add hTc).continuousOn
  refine ⟨(hPc.add hTc).congr he,?_⟩
  intro x hx
  have hxcl := frontier_subset_closure hx
  have hu := finite_C4_uniqueDiffOn_closure hΩ hb hg x hxcl
  have hd : fderivWithin ℝ Q (closure Ω) x =
      fderivWithin ℝ P (closure Ω) x+fderivWithin ℝ T (closure Ω) x := by
    rw [fderivWithin_congr he (he hxcl)]
    exact ((hPc.differentiableOn (by norm_num) x hxcl).hasFDerivWithinAt.add
      (hTc.differentiableOn (by norm_num) x hxcl).hasFDerivWithinAt).fderivWithin hu
  rw [hd]
  have h1 := hlocal f hfi x hx
  have h2 : ‖fderivWithin ℝ T (closure Ω) x‖≤B*M :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hTb x hxcl)
  have hI : 0≤∫y in Ω,|f y| := integral_nonneg (fun _=>abs_nonneg _)
  calc
    _ ≤ ‖fderivWithin ℝ P (closure Ω) x‖+‖fderivWithin ℝ T (closure Ω) x‖ := norm_add_le _ _
    _ ≤ A*(∫y in Ω,|f y|)+B*M := add_le_add h1 h2
    _ ≤ (A+B)*(M+∫y in Ω,|f y|) := by nlinarith

end PlanarPDE.AllPathSourceRobin
