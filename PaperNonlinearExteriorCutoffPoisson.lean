import PaperC2HarmonicLiftC1
import PaperC2UniqueDiff
import LinearCutoffCommutatorBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane

def closedCutoffCommutator (Ω : Set E) (η u : E→ℝ) (x : E) : ℝ :=
  -(2*fderivWithin ℝ u (closure Ω) x (gradient η x)+Laplacian.laplacian η x*u x)

def closedCutoffSource (Ω : Set E) (η f u : E→ℝ) (x : E) : ℝ :=
  η x*f x+closedCutoffCommutator Ω η u x

theorem closedCutoffCommutator_interior {Ω : Set E} (hΩ : IsOpen Ω)
    (η u : E→ℝ) {x : E} (hx : x∈Ω) :
    closedCutoffCommutator Ω η u x=cutoffCommutator η u x := by
  have hn : closure Ω∈𝓝 x := mem_of_superset (hΩ.mem_nhds hx) subset_closure
  simp only [closedCutoffCommutator,cutoffCommutator,fderivWithin_of_mem_nhds hn]

theorem closedCutoffSource_continuous {Ω : Set E}
    (hUD : UniqueDiffOn ℝ (closure Ω)) {η f u : E→ℝ}
    (hη : ContDiff ℝ 2 η) (hf : ContinuousOn f (closure Ω))
    (hu : ContDiffOn ℝ 1 u (closure Ω)) :
    ContinuousOn (closedCutoffSource Ω η f u) (closure Ω) := by
  have hgrad : Continuous (gradient η) := by
    unfold gradient
    exact (toDual ℝ E).symm.continuous.comp (hη.continuous_fderiv (by norm_num))
  have hlap : Continuous (Laplacian.laplacian η) :=
    continuous_iff_continuousAt.mpr (fun _=>hη.contDiffAt.continuousAt_laplacian)
  have hdu := hu.continuousOn_fderivWithin hUD (by norm_num)
  exact (hη.continuous.continuousOn.mul hf).add
    (((hdu.clm_apply hgrad.continuousOn).const_mul 2).add (hlap.continuousOn.mul hu.continuousOn)).neg

/-- Multiplication by a smooth cutoff gives the actual original-domain
Dirichlet solution with its commutator source. Only closed C1 and interior
C2 of the original function are used. -/
theorem closed_cutoff_isH01Poisson (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {η f u : E→ℝ} (hη : ContDiff ℝ 2 η)
    (hu : ContDiffOn ℝ 1 u (closure D.region)) (hz : EqOn u 0 (frontier D.region))
    (hui : ContDiffOn ℝ 2 u D.region) (hf : ContinuousOn f (closure D.region))
    (he : ∀x∈D.region,-Laplacian.laplacian u x=f x) :
    IsH01Poisson D.region (closedCutoffSource D.region η f u) (fun x=>η x*u x) := by
  apply BoundaryRegularity.signed_C2_isH01Poisson D hg
    (hη.continuous.continuousOn.mul hu.continuousOn)
  · intro x hx
    change η x*u x=0
    simp only [hz hx,Pi.zero_apply,mul_zero]
  · intro x hx
    exact hη.contDiffAt.mul ((hui x hx).contDiffAt (D.isOpen.mem_nhds hx))
  · exact closedCutoffSource_continuous
      (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg) hη hf hu
  · intro x hx
    change -Laplacian.laplacian (fun y=>η y*u y) x=closedCutoffSource D.region η f u x
    have hUi := (hui x hx).contDiffAt (D.isOpen.mem_nhds hx)
    have hh := hη.contDiffAt.laplacian_fun_smul hUi
    simp only [smul_eq_mul] at hh
    rw [hh,closedCutoffSource,closedCutoffCommutator_interior D.isOpen η u hx]
    dsimp only [cutoffCommutator]
    rw [←he x hx]
    ring

theorem closedCutoffCommutator_bound (Ω : Set E) (η u : E→ℝ) (x : E) :
    |closedCutoffCommutator Ω η u x|≤
      (2*‖fderiv ℝ η x‖+|Laplacian.laplacian η x|)*
        (|u x|+‖fderivWithin ℝ u (closure Ω) x‖) := by
  have hd : |fderivWithin ℝ u (closure Ω) x (gradient η x)|≤
      ‖fderiv ℝ η x‖*‖fderivWithin ℝ u (closure Ω) x‖ := by
    simpa only [gradient,LinearIsometryEquiv.norm_map,Real.norm_eq_abs,mul_comm] using
      (fderivWithin ℝ u (closure Ω) x).le_opNorm (gradient η x)
  have hh := abs_add_le (2*fderivWithin ℝ u (closure Ω) x (gradient η x))
    (Laplacian.laplacian η x*u x)
  simp only [abs_mul] at hh
  norm_num at hh
  dsimp only [closedCutoffCommutator]
  rw [abs_neg]
  nlinarith [mul_nonneg (norm_nonneg (fderiv ℝ η x)) (abs_nonneg (u x)),
    mul_nonneg (abs_nonneg (Laplacian.laplacian η x)) (norm_nonneg (fderivWithin ℝ u (closure Ω) x))]

end PlanarArxiv.Construction
