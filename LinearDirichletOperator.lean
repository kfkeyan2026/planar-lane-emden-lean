import LinearDirichletData
import LinearC1Compactness
import Mathlib.Analysis.Normed.Operator.Compact.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory Metric
open scoped BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine Dirichlet solution map on continuous data on the actual closure
is bounded linear and compact in the uniform norm. Its range consists of true
zero-trace weak solutions with C1 representatives up to the curved boundary. -/
theorem exists_compact_dirichlet_operator {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) :
    ∃ T : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ), IsCompactOperator T ∧
      ∃ C : ℝ, 0<C ∧ ∀ f : closure Ω →ᵇ ℝ, ∃ P : E → ℝ,
        ContDiffOn ℝ 1 P (closure Ω) ∧ IsH01Poisson Ω (closedDatumExtension f) P ∧
        EqOn P (fun _ => 0) (frontier Ω) ∧ (∀x : closure Ω,P x=T f x) ∧
        (∀x∈closure Ω, |P x|+‖fderivWithin ℝ P (closure Ω) x‖≤C*‖f‖) ∧
        ∀g Q, EqOn g (closedDatumExtension f) Ω → IsH01Poisson Ω g Q →
          ContinuousOn Q (closure Ω) → ∀x : closure Ω,Q x=T f x := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨C,hC,hmain⟩ := closed_datum_dirichlet_C1 hΩ hb hgraph
  choose P hPc hP hPb hbound using hmain
  let F (f : closure Ω →ᵇ ℝ) : closure Ω →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => P f x, continuousOn_iff_continuous_domRestrict.mp (hPc f).continuousOn⟩
  have hadd (f g : closure Ω →ᵇ ℝ) : F (f+g)=F f+F g := by
    have hs : IsH01Poisson Ω (closedDatumExtension (f+g)) (fun x => P f x+P g x) :=
      isH01Poisson_source_congr hΩ (isH01Poisson_add hΩ (hP f) (hP g)) (by
        intro x hx
        simp only [closedDatumExtension_apply _ x (subset_closure hx)]
        rfl)
    have he := continuous_dirichlet_representatives_unique hΩ hb (hP (f+g)) hs
      (hPc (f+g)).continuousOn ((hPc f).continuousOn.add (hPc g).continuousOn)
    ext x
    exact he x.property
  have hsmul (c : ℝ) (f : closure Ω →ᵇ ℝ) : F (c•f)=c•F f := by
    have hs : IsH01Poisson Ω (closedDatumExtension (c•f)) (fun x => c*P f x) :=
      isH01Poisson_source_congr hΩ (isH01Poisson_smul hΩ (hP f) c) (by
        intro x hx
        simp only [closedDatumExtension_apply _ x (subset_closure hx)]
        rfl)
    have he := continuous_dirichlet_representatives_unique hΩ hb (hP (c•f)) hs
      (hPc (c•f)).continuousOn (continuousOn_const.mul (hPc f).continuousOn)
    ext x
    exact he x.property
  let L : (closure Ω →ᵇ ℝ) →ₗ[ℝ] (closure Ω →ᵇ ℝ) :=
    { toFun := F, map_add' := hadd, map_smul' := hsmul }
  have hn (f : closure Ω →ᵇ ℝ) : ‖L f‖≤C*‖f‖ := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hC.le (norm_nonneg _))).mpr
    intro x
    change |P f x|≤C*‖f‖
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hbound f x x.property)
  let T := L.mkContinuous C hn
  have hcompact : IsCompactOperator T := by
    apply (isCompactOperator_iff_isCompact_closure_image_closedBall L (by norm_num : (0:ℝ)<1)).mpr
    apply closed_domain_C1_precompact hΩ hb hgraph _ (M := C)
    rintro g ⟨f,hf,rfl⟩
    refine ⟨P f,hPc f,fun _ => rfl,?_⟩
    intro x hx
    have hf' : ‖f‖≤1 := by simpa using hf
    exact (hbound f x hx).trans (by nlinarith)
  refine ⟨T,hcompact,C,hC,?_⟩
  intro f
  refine ⟨P f,hPc f,hP f,hPb f,fun _ => rfl,hbound f,?_⟩
  intro g Q hg hQ hQc x
  exact continuous_dirichlet_representatives_unique hΩ hb
    (isH01Poisson_source_congr hΩ hQ hg) (hP f) hQc (hPc f).continuousOn x.property

end RadialPower.ProjectedLinear
