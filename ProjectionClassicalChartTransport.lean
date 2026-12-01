import ProjectionRigidBoundary
import ProjectionClassicalH4Trace
import Mathlib.Analysis.Calculus.FDeriv.Equiv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The actual oriented graph map, with inverse given by rigid coordinates
followed by flattening. -/
def orientedGraphChart (e : V ≃ₗᵢ[ℝ] V) (a : V) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) : V ≃ₜ V :=
  (euclideanGraphHomeomorph hχ).trans (Rigid.chart e a)

theorem orientedGraphChart_contDiff (e : V ≃ₗᵢ[ℝ] V) (a : V) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) :
    ContDiff ℝ 2 (orientedGraphChart e a (hχ.of_le (by norm_num))) ∧
      ContDiff ℝ 2 (orientedGraphChart e a (hχ.of_le (by norm_num))).symm := by
  exact ⟨(Rigid.chart_contDiff e a).comp (euclideanGraphLift_contDiff hχ),
    (euclideanGraphFlatten_contDiff hχ).comp (Rigid.chart_symm_contDiff e a)⟩

theorem orientedGraphChart_measurePreserving (e : V ≃ₗᵢ[ℝ] V) (a : V) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) :
    MeasurePreserving (orientedGraphChart e a hχ) volume volume :=
  (Rigid.chart_measurePreserving e a).comp (euclideanGraphLift_measurePreserving hχ)

/-- A genuine C1 diffeomorphism carries unique differentiability to its image.
Surjectivity of its actual differential is derived by differentiating the
actual inverse identity, rather than assumed as a separate chart field. -/
theorem diffeomorph_uniqueDiffOn_image (T : V ≃ₜ V)
    (hT : Differentiable ℝ T) (hTi : Differentiable ℝ T.symm)
    {S : Set V} (hS : UniqueDiffOn ℝ S) : UniqueDiffOn ℝ (T '' S) := by
  apply hS.image (fun x _ => (hT x).hasFDerivAt.hasFDerivWithinAt)
  intro x _
  apply Function.Surjective.denseRange
  intro z
  refine ⟨fderiv ℝ T.symm (T x) z,?_⟩
  have hh := ((hT (T.symm (T x))).hasFDerivAt.comp (T x) (hTi (T x)).hasFDerivAt)
  have he : (T : V → V) ∘ T.symm = id := by ext y; simp
  rw [he] at hh
  have heq := hh.unique (hasFDerivAt_id (T x))
  simpa only [Homeomorph.symm_apply_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using congrArg (fun L : V →L[ℝ] V => L z) heq

/-- Actual C2 regularity and first within derivative of the returned chart
representative. The derivative is the genuine within derivative of v∘T⁻¹. -/
theorem classical_return_contDiff_and_fderiv (T : V ≃ₜ V)
    (hT : ContDiff ℝ 2 T) (hTi : ContDiff ℝ 2 T.symm)
    {S : Set V} (hS : UniqueDiffOn ℝ S) {v : V → ℝ} (hv : ContDiffOn ℝ 2 v S) :
    ContDiffOn ℝ 2 (v ∘ T.symm) (T '' S) ∧
      UniqueDiffOn ℝ (T '' S) ∧
      ∀ y ∈ T '' S,
        fderivWithin ℝ (v ∘ T.symm) (T '' S) y =
          (fderivWithin ℝ v S (T.symm y)).comp (fderiv ℝ T.symm y) := by
  have hmap : MapsTo T.symm (T '' S) S := by
    rintro y ⟨x,hx,rfl⟩
    simpa using hx
  have hu := diffeomorph_uniqueDiffOn_image T
    (hT.differentiable (by norm_num)) (hTi.differentiable (by norm_num)) hS
  refine ⟨hv.comp hTi.contDiffOn hmap,hu,?_⟩
  intro y hy
  have hder := (hv.differentiableOn (by norm_num) (T.symm y) (hmap hy)).hasFDerivWithinAt
  exact (hder.comp y ((hTi.differentiable (by norm_num) y).hasFDerivAt.hasFDerivWithinAt)
    hmap).fderivWithin (hu y hy)

/-- A.e. equality of the actual representative transports back through the
actual volume-preserving chart, on its image, without a new AE assumption. -/
theorem classical_return_ae (T : V ≃ₜ V) (hm : MeasurePreserving T volume volume)
    {S : Set V} {v P : V → ℝ}
    (ha : v =ᵐ[volume.restrict S] P ∘ T) :
    (v ∘ T.symm) =ᵐ[volume.restrict (T '' S)] P := by
  have hmi : MeasurePreserving T.symm volume volume :=
    MeasurePreserving.symm T.toMeasurableEquiv hm
  have he : T.symm ⁻¹' S = T '' S := by
    ext y
    constructor
    · intro hy; exact ⟨T.symm y,hy,T.apply_symm_apply y⟩
    · rintro ⟨x,hx,rfl⟩; simpa using hx
  have hh := (hmi.restrict_preimage_emb T.symm.measurableEmbedding S).quasiMeasurePreserving.ae ha
  rw [he] at hh
  change ∀ᵐ x ∂volume.restrict (T '' S), v (T.symm x) = P x
  simpa only [Function.comp_apply,Homeomorph.apply_symm_apply] using hh

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
