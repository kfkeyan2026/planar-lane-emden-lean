import GreenQuotientOperator
import LinearClosedDatumLpOperator
import ProjectionPoissonAETransfer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarPDE.GreenQuotient
open RadialPower.SignedGreen RadialPower.ProjectionWeak
  RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def boundedGreenLinearMap {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x) :
    Lp ℝ ∞ (volume.restrict Ω) →ₗ[ℝ] (closure Ω →ᵇ ℝ) where
  toFun f := boundedGreen hΩ hb hg f (Lp.memLp f)
  map_add' f g := by
    exact (boundedGreen_congr_ae hΩ hb hg (Lp.memLp (f+g))
      ((Lp.memLp f).add (Lp.memLp g)) (Lp.coeFn_add f g)).trans
      (boundedGreen_add hΩ hb hg (Lp.memLp f) (Lp.memLp g))
  map_smul' c f := by
    exact (boundedGreen_congr_ae hΩ hb hg (Lp.memLp (c • f))
      ((Lp.memLp f).const_mul c) (Lp.coeFn_smul c f)).trans
      (boundedGreen_smul hΩ hb hg (Lp.memLp f) c)

/-- The actual bounded-source Dirichlet inverse on the L-infinity quotient.
Its continuity follows from the proved PDE estimate, rather than a chosen
representative or an assumed Green bound. -/
def boundedGreenOperator {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x) :
    Lp ℝ ∞ (volume.restrict Ω) →L[ℝ] (closure Ω →ᵇ ℝ) :=
  (boundedGreenLinearMap hΩ hb hg).mkContinuous (boundedGreenConstant hΩ hb hg)
    (fun f => by
      change ‖boundedGreen hΩ hb hg f (Lp.memLp f)‖ ≤ boundedGreenConstant hΩ hb hg * ‖f‖
      rw [Lp.norm_def]
      exact boundedGreen_norm_le hΩ hb hg f (Lp.memLp f))

theorem boundedGreenOperator_apply {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    (f : Lp ℝ ∞ (volume.restrict Ω)) :
    boundedGreenOperator hΩ hb hg f = boundedGreen hΩ hb hg f (Lp.memLp f) := rfl

theorem boundedGreenOperator_graph {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    (f : Lp ℝ ∞ (volume.restrict Ω)) {g u : E → ℝ}
    (hgEq : g =ᵐ[volume.restrict Ω] f) (hu : ContinuousOn u (closure Ω)) :
    (∀x : closure Ω, u x = boundedGreenOperator hΩ hb hg f x) ↔
      IsH01Poisson Ω g u := by
  have hF := boundedDirichletRep_spec hΩ hb hg f (Lp.memLp f)
  constructor
  · intro he
    apply poisson_source_ae_congr (hF.2.1.congr_ae ?_) hgEq.symm
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact (he ⟨x,subset_closure hx⟩).symm
  · intro hP
    have hEq := boundedDirichletRep_eq_of_poisson hΩ hb hg f (Lp.memLp f) hu
      (poisson_source_ae_congr hP hgEq)
    intro x
    exact (hEq x.property).symm

theorem boundedGreenOperator_representation {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    {f : E → ℝ} (hf : MemLp f ∞ (volume.restrict Ω)) (x : closure Ω) :
    boundedGreenOperator hΩ hb hg (hf.toLp f) x = boundedDirichletRep hΩ hb hg f hf x := by
  have he := boundedGreen_congr_ae hΩ hb hg (Lp.memLp (hf.toLp f)) hf hf.coeFn_toLp
  exact congrArg (fun F : closure Ω →ᵇ ℝ => F x) he

/-- Restriction of the same actual inverse to every finite target Ls. The
domain is still L-infinity here; no full-Lr extension is claimed. -/
def boundedGreenToLp {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (s : ℝ≥0∞) [Fact (1 ≤ s)] :
    Lp ℝ ∞ (volume.restrict Ω) →L[ℝ] Lp ℝ s (volume.restrict Ω) :=
  (closedDatumLpOperator hΩ s).comp (boundedGreenOperator hΩ hb hg)

theorem boundedGreenToLp_poisson {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (s : ℝ≥0∞) [Fact (1 ≤ s)]
    (f : Lp ℝ ∞ (volume.restrict Ω)) :
    IsH01Poisson Ω f (boundedGreenToLp hΩ hb hg s f) := by
  have hF := boundedDirichletRep_spec hΩ hb hg f (Lp.memLp f)
  apply hF.2.1.congr_ae
  have he := closedDatumLpOperator_coeFn hΩ s (boundedGreenOperator hΩ hb hg f)
  filter_upwards [he,self_mem_ae_restrict hΩ.measurableSet] with x hx hxΩ
  rw [closedDatumExtension_apply _ x (subset_closure hxΩ)] at hx
  exact hx.symm

end PlanarPDE.GreenQuotient
