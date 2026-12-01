import AllPathSourceRobinBoundarySplit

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

/-- A genuine same-source decomposition, with a residual C1 estimate whose
constant precedes every source and every residual bound. -/
theorem cutoff_residual_decomposition {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) :
    ∃C : ℝ,0<C ∧ ∀(χ : E→ℝ),Continuous χ → HasCompactSupport χ → tsupport χ⊆Ω →
      ∀f : E→ℝ,AEStronglyMeasurable f (volume.restrict Ω) →
      ∀H : ℝ,0≤H → (∀ᵐx∂volume.restrict Ω,|f x|≤H) →
      ∀M : ℝ,0≤M → (∀ᵐx∂volume.restrict Ω,|(1-χ x)*f x|≤M) →
      ∀Q : E→ℝ,IsH01Poisson Ω f Q → ContinuousOn Q (closure Ω) →
        ∃T : E→ℝ,ContDiffOn ℝ 1 T (closure Ω) ∧
          (∀x∈closure Ω,|T x|+‖fderivWithin ℝ T (closure Ω) x‖≤C*M) ∧
          EqOn Q (fun x=>(∫y in Ω,(χ y*canonicalGreen hΩ hb hg (x,y))*f y)+T x) (closure Ω) := by
  obtain ⟨C,hC,hresidual⟩ := bounded_forcing_dirichlet_C1 hΩ hb hg
  refine ⟨C,hC,?_⟩
  intro χ hχ hc hs f hf H hH hfb M hM hmb Q hQ hQc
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
  exact ⟨T,hTc,hTb,continuous_dirichlet_representatives_unique hΩ hb hQ hsum hQc (hPc.add hTc).continuousOn⟩

/-- The literal localized Green potential on any compact separated target
is controlled by actual source L1 mass, uniformly before choosing the source. -/
theorem localized_green_compact_value_bound {Ω K : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K⊆closure Ω)
    (χ : E→ℝ) (hχ : Continuous χ) (hs : tsupport χ⊆Ω) (hsep : Disjoint K (tsupport χ)) :
    ∃C : ℝ,0<C ∧ ∀f : E→ℝ,IntegrableOn f Ω → ∀x∈K,
      |∫y in Ω,(χ y*canonicalGreen hΩ hb hg (x,y))*f y|≤C*(∫y in Ω,|f y|) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let k : C(K × closure Ω,ℝ) := ⟨fun z=>χ z.2*canonicalGreen hΩ hb hg (z.1,z.2),
    localized_canonicalGreen_continuous hΩ hb hg hK χ hχ hs hsep⟩
  refine ⟨‖k‖+1,by positivity,?_⟩
  intro f hf x hx
  have hmajor : IntegrableOn (fun y=>(‖k‖+1)*|f y|) Ω := hf.abs.const_mul _
  have hpoint : ∀ᵐy∂volume.restrict Ω,
      ‖(χ y*canonicalGreen hΩ hb hg (x,y))*f y‖≤(‖k‖+1)*|f y| := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    have hh := ContinuousMap.norm_coe_le_norm k (⟨x,hx⟩,⟨y,subset_closure hy⟩)
    change ‖χ y*canonicalGreen hΩ hb hg (x,y)‖≤‖k‖ at hh
    rw [norm_mul,Real.norm_eq_abs (f y)]
    exact mul_le_mul_of_nonneg_right (hh.trans (by linarith)) (abs_nonneg _)
  simpa only [Real.norm_eq_abs,integral_const_mul] using norm_integral_le_of_norm_le hmajor hpoint

/-- The true solution stays bounded on a separated compact boundary strip,
from the source mass and its bounded boundary remainder. -/
theorem solution_value_on_separated_compact {Ω K : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K⊆closure Ω)
    (χ : E→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ⊆Ω) (hsep : Disjoint K (tsupport χ)) :
    ∃C : ℝ,0<C ∧ ∀f : E→ℝ,AEStronglyMeasurable f (volume.restrict Ω) →
      ∀H : ℝ,0≤H → (∀ᵐx∂volume.restrict Ω,|f x|≤H) →
      ∀M : ℝ,0≤M → (∀ᵐx∂volume.restrict Ω,|(1-χ x)*f x|≤M) →
      ∀Q : E→ℝ,IsH01Poisson Ω f Q → ContinuousOn Q (closure Ω) →
        ∀x∈K,|Q x|≤C*(M+∫y in Ω,|f y|) := by
  obtain ⟨A,hA,hlocal⟩ := localized_green_compact_value_bound hΩ hb hg hKc hK χ hχ hs hsep
  obtain ⟨B,hB,hdec⟩ := cutoff_residual_decomposition hΩ hb hg
  refine ⟨A+B,by positivity,?_⟩
  intro f hf H hH hfb M hM hmb Q hQ hQc x hx
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hfi : IntegrableOn f Ω := memLp_one_iff_integrable.mp
    (MemLp.of_bound hf H (by simpa only [Real.norm_eq_abs] using hfb))
  obtain ⟨T,_hTc,hTb,he⟩ := hdec χ hχ hc hs f hf H hH hfb M hM hmb Q hQ hQc
  have h1 := hlocal f hfi x hx
  have h2 : |T x|≤B*M := (le_add_of_nonneg_right (norm_nonneg _)).trans (hTb x (hK hx))
  have hI : 0≤∫y in Ω,|f y| := integral_nonneg (fun _=>abs_nonneg _)
  rw [he (hK hx)]
  calc
    _ ≤ |∫y in Ω,(χ y*canonicalGreen hΩ hb hg (x,y))*f y|+|T x| := abs_add_le _ _
    _ ≤ A*(∫y in Ω,|f y|)+B*M := add_le_add h1 h2
    _ ≤ (A+B)*(M+∫y in Ω,|f y|) := by nlinarith

end PlanarPDE.AllPathSourceRobin
