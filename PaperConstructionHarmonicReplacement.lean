import PaperConstructionDirichlet
import PaperConstructionGreenLift
import ProjectionWeakFormula
import ProjectionLaplacianTwoJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal NNReal
namespace PlanarArxiv.Construction
open RadialPower.ProjectionWeak RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The actual weak harmonic replacement of smooth data on the original C2,alpha domain has a genuine classical
representative up to the actual boundary. Its Laplacian is proved from the
original all-H01 equation, and its trace is obtained from the actual zero trace
of the Dirichlet representative. -/
theorem classical_harmonic_replacement {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgeometry : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hgraph : ∀ x ∈ frontier Ω, C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {g h : V → ℝ} (hg : ContDiff ℝ 4 g) (hh : IsWeakHarmonic Ω h)
    (htrace : DeGiorgi.MemH01 (fun x => h x-g x) Ω) :
    ∃ H : V → ℝ, ContDiffOn ℝ 2 H (closure Ω) ∧
      (H =ᵐ[volume.restrict Ω] h) ∧ EqOn H g (frontier Ω) ∧
      HarmonicOnNhd H Ω ∧
      ∀ K : V → ℝ, ContinuousOn K (closure Ω) → HarmonicOnNhd K Ω →
        EqOn K g (frontier Ω) → EqOn H K (closure Ω) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hP := isH01Poisson_of_harmonic_replacement hΩ hΩb hg2 hh htrace
  obtain ⟨v,hv,hva,hvz,hvP⟩ := classical_Dirichlet_solution hΩ hΩb hgeometry hgraph hα hα1
    ((contDiff_negative_laplacian_of_four hg).of_le (by norm_num)) hP
  let H : V → ℝ := fun x => g x-v x
  have hH : ContDiffOn ℝ 2 H (closure Ω) := hg2.contDiffOn.sub hv
  have ha : H =ᵐ[volume.restrict Ω] h := by
    filter_upwards [hva] with x hx
    dsimp [H]
    rw [hx]
    ring
  have hb : EqOn H g (frontier Ω) := by
    intro x hx
    dsimp [H]
    rw [hvz hx,sub_zero]
  have hLap : ∀ x ∈ Ω, Laplacian.laplacian H x=0 := by
    intro x hx
    have hvAt : ContDiffAt ℝ 2 v x :=
      ((hv.mono subset_closure) x hx).contDiffAt (hΩ.mem_nhds hx)
    change Laplacian.laplacian (g-v) x=0
    rw [hg2.contDiffAt.laplacian_sub hvAt]
    have he := hvP x hx
    linarith
  have hHH : HarmonicOnNhd H Ω := by
    intro x hx
    refine ⟨((hH.mono subset_closure) x hx).contDiffAt (hΩ.mem_nhds hx),?_⟩
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hLap y hy
  refine ⟨H,hH,ha,hb,hHH,?_⟩
  intro K hK hKH hKb
  exact harmonic_unique_on_closure hΩ hΩb hH.continuousOn hK hHH hKH
    (fun x hx => (hb hx).trans (hKb hx).symm)

end PlanarArxiv.Construction
