import SignedGreenLinftyDirichlet
import LinearFiniteClosedMaps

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

/-- The domain constant is chosen from the proved bounded-data Dirichlet theorem. -/
def boundedGreenConstant {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x) : ℝ :=
  (linfty_dirichlet_C1 hΩ hb hg).choose

theorem boundedGreenConstant_pos {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x) :
    0 < boundedGreenConstant hΩ hb hg := (linfty_dirichlet_C1 hΩ hb hg).choose_spec.1

/-- The genuine zero-trace weak Dirichlet solution for every bounded measurable
source, including indicator sources. Equality outside the domain is immaterial. -/
def boundedDirichletRep {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    (f : E → ℝ) (hf : MemLp f ∞ (volume.restrict Ω)) : E → ℝ :=
  ((linfty_dirichlet_C1 hΩ hb hg).choose_spec.2 f hf).choose

theorem boundedDirichletRep_spec {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    (f : E → ℝ) (hf : MemLp f ∞ (volume.restrict Ω)) :
    ContDiffOn ℝ 1 (boundedDirichletRep hΩ hb hg f hf) (closure Ω) ∧
    IsH01Poisson Ω f (boundedDirichletRep hΩ hb hg f hf) ∧
    EqOn (boundedDirichletRep hΩ hb hg f hf) (fun _ => 0) (frontier Ω) ∧
    (∀x∈closure Ω, |boundedDirichletRep hΩ hb hg f hf x| +
      ‖fderivWithin ℝ (boundedDirichletRep hΩ hb hg f hf) (closure Ω) x‖ ≤
      boundedGreenConstant hΩ hb hg * (eLpNorm f ∞ (volume.restrict Ω)).toReal) := by
  obtain ⟨hc,hP,hz,hbnd,_⟩ :=
    ((linfty_dirichlet_C1 hΩ hb hg).choose_spec.2 f hf).choose_spec
  exact ⟨hc,hP,hz,hbnd⟩

/-- Source representatives can change on null sets without changing the actual
all-H01 equation. This is needed before passing to a genuine Lp operator. -/
theorem poisson_source_ae_congr {Ω : Set E} {f g u : E → ℝ}
    (hP : IsH01Poisson Ω f u) (he : f =ᵐ[volume.restrict Ω] g) :
    IsH01Poisson Ω g u := by
  refine ⟨hP.1,?_⟩
  intro wu v hv wv
  obtain ⟨hi,hvEq⟩ := hP.2 wu v hv wv
  have hprod : (fun x => f x*v x) =ᵐ[volume.restrict Ω] (fun x => g x*v x) := by
    filter_upwards [he] with x hx
    rw [hx]
  exact ⟨hi.congr hprod,hvEq.trans (integral_congr_ae hprod)⟩

theorem boundedDirichletRep_eq_of_poisson {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    (f : E → ℝ) (hf : MemLp f ∞ (volume.restrict Ω))
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) (hP : IsH01Poisson Ω f u) :
    EqOn (boundedDirichletRep hΩ hb hg f hf) u (closure Ω) :=
  continuous_dirichlet_representatives_unique hΩ hb
    (boundedDirichletRep_spec hΩ hb hg f hf).2.1 hP
    (boundedDirichletRep_spec hΩ hb hg f hf).1.continuousOn hu

def boundedGreen {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    (f : E → ℝ) (hf : MemLp f ∞ (volume.restrict Ω)) : closure Ω →ᵇ ℝ :=
  closedContinuousDatum hb (boundedDirichletRep hΩ hb hg f hf)
    (boundedDirichletRep_spec hΩ hb hg f hf).1.continuousOn

theorem boundedGreen_apply {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    (f : E → ℝ) (hf : MemLp f ∞ (volume.restrict Ω)) (x : closure Ω) :
    boundedGreen hΩ hb hg f hf x = boundedDirichletRep hΩ hb hg f hf x := rfl

theorem boundedGreen_congr_ae {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    {f g : E → ℝ} (hf : MemLp f ∞ (volume.restrict Ω))
    (hg' : MemLp g ∞ (volume.restrict Ω)) (he : f =ᵐ[volume.restrict Ω] g) :
    boundedGreen hΩ hb hg f hf = boundedGreen hΩ hb hg g hg' := by
  have hPf := (boundedDirichletRep_spec hΩ hb hg f hf).2.1
  have hPg := (boundedDirichletRep_spec hΩ hb hg g hg').2.1
  have hEq := continuous_dirichlet_representatives_unique hΩ hb
    (poisson_source_ae_congr hPf he) hPg
    (boundedDirichletRep_spec hΩ hb hg f hf).1.continuousOn
    (boundedDirichletRep_spec hΩ hb hg g hg').1.continuousOn
  ext x
  exact hEq x.property

theorem boundedGreen_add {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    {f g : E → ℝ} (hf : MemLp f ∞ (volume.restrict Ω))
    (hg' : MemLp g ∞ (volume.restrict Ω)) :
    boundedGreen hΩ hb hg (fun x => f x+g x) (hf.add hg') =
      boundedGreen hΩ hb hg f hf + boundedGreen hΩ hb hg g hg' := by
  have hF := boundedDirichletRep_spec hΩ hb hg f hf
  have hG := boundedDirichletRep_spec hΩ hb hg g hg'
  have hEq := boundedDirichletRep_eq_of_poisson hΩ hb hg _ (hf.add hg')
    (hF.1.continuousOn.add hG.1.continuousOn) (isH01Poisson_add hΩ hF.2.1 hG.2.1)
  ext x
  exact hEq x.property

theorem boundedGreen_smul {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    {f : E → ℝ} (hf : MemLp f ∞ (volume.restrict Ω)) (c : ℝ) :
    boundedGreen hΩ hb hg (fun x => c*f x) (hf.const_mul c) =
      c • boundedGreen hΩ hb hg f hf := by
  have hF := boundedDirichletRep_spec hΩ hb hg f hf
  have hEq := boundedDirichletRep_eq_of_poisson hΩ hb hg _ (hf.const_mul c)
    (continuousOn_const.mul hF.1.continuousOn) (isH01Poisson_smul hΩ hF.2.1 c)
  ext x
  exact hEq x.property

theorem boundedGreen_norm_le {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    (f : E → ℝ) (hf : MemLp f ∞ (volume.restrict Ω)) :
    ‖boundedGreen hΩ hb hg f hf‖ ≤
      boundedGreenConstant hΩ hb hg * (eLpNorm f ∞ (volume.restrict Ω)).toReal := by
  apply (BoundedContinuousFunction.norm_le (by
    exact mul_nonneg (boundedGreenConstant_pos hΩ hb hg).le ENNReal.toReal_nonneg)).mpr
  intro x
  have he := (boundedDirichletRep_spec hΩ hb hg f hf).2.2.2 x x.property
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans he

end PlanarPDE.GreenQuotient
