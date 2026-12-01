import PaperGroundStatePhysicalOperators
import PaperContinuousDirichletRegularity
import LinearPoissonC1Regularity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectedLinear Construction

/-- The original classical Dirichlet nondegeneracy predicate. No weak
regularity or finite-dimensional spectral hypothesis is included. -/
def ClassicalNondegenerate (D:Domain) {p q:ℝ} (Z:Solution D p q):Prop:=
  ∀u v:PlanarPDE.Plane→ℝ,ContDiffOn ℝ 2 u D.region→ ContDiffOn ℝ 2 v D.region→
    ContinuousOn u (closure D.region)→ ContinuousOn v (closure D.region)→
    EqOn u 0 (frontier D.region)→EqOn v 0 (frontier D.region)→
    (∀x∈D.region,-Laplacian.laplacian u x=p*(Z.v x)^(p-1)*v x ∧
      -Laplacian.laplacian v x=q*(Z.u x)^(q-1)*u x)→
    EqOn u 0 (closure D.region) ∧EqOn v 0 (closure D.region)

/-- Original classical nondegeneracy controls every H01 weak kernel
representative, after constructing actual simultaneous C1 representatives. -/
theorem classical_nondegenerate_weak_kernel (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q:ℝ} (hp:2≤p) (hq:2≤q) (Z:Solution D p q) (hker:ClassicalNondegenerate D Z)
    {u v:PlanarPDE.Plane→ℝ}
    (hu:IsH01Poisson D.region (fun x=>p*(Z.v x)^(p-1)*v x) u)
    (hv:IsH01Poisson D.region (fun x=>q*(Z.u x)^(q-1)*u x) v):
    u=ᵐ[volume.restrict D.region]0 ∧v=ᵐ[volume.restrict D.region]0:=by
  let μ:=volume.restrict D.region
  let a:=fun x=>p*(Z.v x)^(p-1)
  let b:=fun x=>q*(Z.u x)^(q-1)
  have ha:ContinuousOn a (closure D.region):=
    (Z.continuous_v.rpow_const (fun _ _=>Or.inr (by linarith))).const_mul p
  have hb:ContinuousOn b (closure D.region):=
    (Z.continuous_u.rpow_const (fun _ _=>Or.inr (by linarith))).const_mul q
  have hba:=D.compact.isBounded.subset subset_closure
  have hF:MemLp (fun x=>a x*v x) 2 μ:=
    hv.1.1.someWitness.memLp.mul' (ClassicalH01.continuous_closed_memLp D ha ∞)
  have hG:MemLp (fun x=>b x*u x) 2 μ:=
    hu.1.1.someWitness.memLp.mul' (ClassicalH01.continuous_closed_memLp D hb ∞)
  obtain ⟨U,hU,hUc,hUw⟩:=L2_weak_continuous_representative D.isOpen hba hg hF hu
  obtain ⟨V,hV,hVc,hVw⟩:=L2_weak_continuous_representative D.isOpen hba hg hG hv
  have hUw':IsH01Poisson D.region (fun x=>a x*V x) U:=
    poisson_source_congr_ae hUw (hV.symm.mono fun x hx=>congrArg (a x*·) hx)
  have hVw':IsH01Poisson D.region (fun x=>b x*U x) V:=
    poisson_source_congr_ae hVw (hU.symm.mono fun x hx=>congrArg (b x*·) hx)
  obtain ⟨hUC1,hUz⟩:=continuous_forcing_weak_solution_C1 D.isOpen hba hg (ha.mul hVc) hUw' hUc
  obtain ⟨hVC1,hVz⟩:=continuous_forcing_weak_solution_C1 D.isOpen hba hg (hb.mul hUc) hVw' hVc
  have hzv1:ContDiffOn ℝ 1 Z.v D.region:=fun x hx=>
    ((Z.smooth_v x hx).of_le (by norm_num)).contDiffWithinAt
  have hzu1:ContDiffOn ℝ 1 Z.u D.region:=fun x hx=>
    ((Z.smooth_u x hx).of_le (by norm_num)).contDiffWithinAt
  have ha1:ContDiffOn ℝ 1 a D.region:=
    contDiffOn_const.mul (hzv1.rpow_const_of_ne (fun x hx=>(Z.positive_v x hx).ne'))
  have hb1:ContDiffOn ℝ 1 b D.region:=
    contDiffOn_const.mul (hzu1.rpow_const_of_ne (fun x hx=>(Z.positive_u x hx).ne'))
  obtain ⟨hU2,hUeq⟩:=isH01Poisson_C1_interior_classical D.isOpen hba hUw'
    (hUC1.mono subset_closure) (ha1.mul (hVC1.mono subset_closure))
  obtain ⟨hV2,hVeq⟩:=isH01Poisson_C1_interior_classical D.isOpen hba hVw'
    (hVC1.mono subset_closure) (hb1.mul (hUC1.mono subset_closure))
  obtain ⟨hU0,hV0⟩:=hker U V hU2 hV2 hUc hVc hUz hVz (fun x hx=>⟨hUeq x hx,hVeq x hx⟩)
  constructor
  · exact hU.symm.trans ((ae_restrict_mem D.isOpen.measurableSet).mono
      (fun x hx=>hU0 (subset_closure hx)))
  · exact hV.symm.trans ((ae_restrict_mem D.isOpen.measurableSet).mono
      (fun x hx=>hV0 (subset_closure hx)))

end PlanarArxiv.GroundStateEnergy
