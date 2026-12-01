import PaperBoundedGreenHolder
import PaperBoundedDirichletC1
import PaperC2HolderGreenInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower RadialPower.SharpSchauder RadialPower.ProjectionWeak RadialPower.SignedGreen
open GreenOperator DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

/-- A bounded source controls the entire closed-domain value Holder norm
of every actual continuous weak solution, with the constant fixed first. -/
theorem bounded_poisson_closed_holder (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {α : ℝ≥0} (hα : 0<α) (hα1 : α<1) :
    ∃C>0,∀f u : E→ℝ,AEStronglyMeasurable f (volume.restrict D.region) →
      ∀M : ℝ,0≤M → (∀ᵐx ∂volume.restrict D.region,|f x|≤M) →
      IsH01Poisson D.region f u → ContinuousOn u (closure D.region) →
      ∃F : SchauderBridge.OriginalHolderData D α,
        (∀x : closure D.region,F x=u x) ∧ ‖F‖≤C*M := by
  let μ := volume.restrict D.region
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  obtain ⟨T,hT⟩ := boundedGreenOperator_holder D hg hα hα1
  obtain ⟨_,_,hmain⟩ := bounded_potential_closed_C1_bound D hg
  refine ⟨‖T‖+1,by positivity,?_⟩
  intro f u hf M hM hfM hP huc
  have hfTop : MemLp f ∞ μ := MemLp.of_bound hf M (by simpa only [Real.norm_eq_abs] using hfM)
  let k : Lp ℝ ∞ μ := hfTop.toLp f
  have hk : k =ᵐ[μ] f := hfTop.coeFn_toLp
  obtain ⟨hc,_,hPf,_,_⟩ := hmain f hfTop
  have he : EqOn u (potential D hg f) (closure D.region) :=
    continuous_dirichlet_representatives_unique D.isOpen
      (D.compact.isBounded.subset subset_closure) hP hPf huc hc.continuousOn
  have hkn : ‖k‖≤M := by
    rw [Lp.norm_toLp]
    have hn : ∀ᵐy ∂μ,‖f y‖≤M := by simpa only [Real.norm_eq_abs] using hfM
    have hh := ENNReal.toReal_mono (ENNReal.ofReal_ne_top : ENNReal.ofReal M≠(∞:ENNReal))
      (eLpNormEssSup_le_of_ae_bound hn)
    simpa only [eLpNorm_exponent_top,ENNReal.toReal_ofReal hM] using hh
  refine ⟨T k,?_,?_⟩
  · intro x
    exact (hT k x).trans ((potential_congr D hg hk x).trans (he x.property).symm)
  · exact (T.le_opNorm k).trans
      ((mul_le_mul_of_nonneg_left hkn (norm_nonneg T)).trans (by nlinarith))

end PlanarArxiv.Construction
