import PaperConstructionDirichlet
import ResidualProjectionPositiveBase
import SignedGreenRoughPoissonEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak RadialPower.SignedGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => PlanarPDE.Plane

/-- Actual torsion on the original C2,alpha domain. Weak existence and the
proved classical Dirichlet bridge supply the representative; positivity and
a finite bound follow from comparison and compactness. -/
theorem exists_classical_torsion {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1) :
    ∃(w : E→ℝ) (C : ℝ),0<C ∧ ContDiffOn ℝ 2 w (closure Ω) ∧
      IsH01Poisson Ω (fun _=>1) w ∧ EqOn w (fun _=>0) (frontier Ω) ∧
      (∀x∈Ω,-Laplacian.laplacian w x=1) ∧
      ∀x∈closure Ω,0≤w x ∧ w x≤C := by
  obtain ⟨P,hP,_hunique⟩ := l2_poisson_exists_unique hΩ hb
    (continuous_memLp_two_bounded hΩ hb (continuous_const : Continuous (fun _ : E=>(1:ℝ))))
  obtain ⟨w,hw,ha,hz,hLap⟩ := classical_Dirichlet_solution hΩ hb hg hholder hα hα1
    (contDiff_const : ContDiff ℝ 1 (fun _ : E=>(1:ℝ))) hP
  have hn := RadialPower.Residual.classical_zero_dirichlet_nonneg hΩ hb hw hz
    (fun x hx => by rw [hLap x hx]; norm_num)
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨w,|M|+1,by positivity,hw,hP.congr_ae ha.symm,hz,hLap,?_⟩
  intro x hx
  refine ⟨hn x hx,?_⟩
  have hm := hM x hx
  rw [Real.norm_eq_abs] at hm
  linarith [le_abs_self (w x),le_abs_self M]

end PlanarArxiv.Construction
