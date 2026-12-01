import PaperDirichletKernelRegularity
import ConstructedNondegenerateBCFKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge RadialPower.Nondegenerate
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bcf_weighted_equation_iff_weak {Ω:Set E}
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (hG:ClosedDirichletGraph G)
    (A u v:closure Ω →ᵇ ℝ) (a:E→ℝ)
    (hA:∀x (hx:x∈Ω),a x=A ⟨x,subset_closure hx⟩) :
    u=G (A*v) ↔ IsH01Poisson Ω
      (fun x=>a x*closedDatumExtension v x) (closedDatumExtension u) := by
  have hsrc : ∀x (hx:x∈Ω),a x*closedDatumExtension v x=(A*v) ⟨x,subset_closure hx⟩ := by
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx),hA x hx]
    rfl
  have he:=hG (A*v) _ (closedDatumExtension u) hsrc
    (closedDatumExtension u).continuous.continuousOn
  constructor
  · intro hu
    apply he.mp
    intro x
    rw [closedDatumExtension_apply _ x x.property,hu]
  · intro hu
    ext x
    simpa only [closedDatumExtension_apply _ x x.property] using he.mpr hu x

/-- The fixed-point kernel is exactly the original classical Dirichlet
solution space; this is an equivalence, not merely a zero-kernel implication. -/
theorem bcf_coupled_kernel_iff_classical {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (hG:ClosedDirichletGraph G)
    (A B:closure Ω →ᵇ ℝ) (a b:E→ℝ)
    (hA:∀x (hx:x∈Ω),a x=A ⟨x,subset_closure hx⟩)
    (hB:∀x (hx:x∈Ω),b x=B ⟨x,subset_closure hx⟩)
    (ha:ContinuousOn a (closure Ω)) (hb':ContinuousOn b (closure Ω))
    (ha1:ContDiffOn ℝ 1 a Ω) (hb1:ContDiffOn ℝ 1 b Ω)
    (w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    (w.1=G (A*w.2) ∧ w.2=G (B*w.1)) ↔
      (ContDiffOn ℝ 2 (closedDatumExtension w.1) Ω ∧
       ContDiffOn ℝ 2 (closedDatumExtension w.2) Ω ∧
       EqOn (closedDatumExtension w.1) 0 (frontier Ω) ∧
       EqOn (closedDatumExtension w.2) 0 (frontier Ω) ∧
       ∀x∈Ω,-Laplacian.laplacian ((closedDatumExtension w.1):E→ℝ) x=a x*closedDatumExtension w.2 x ∧
         -Laplacian.laplacian ((closedDatumExtension w.2):E→ℝ) x=b x*closedDatumExtension w.1 x) := by
  rw [bcf_weighted_equation_iff_weak G hG A w.1 w.2 a hA,
    bcf_weighted_equation_iff_weak G hG B w.2 w.1 b hB]
  exact continuous_coupled_kernel_iff_classical hΩ hb hg ha hb' ha1 hb1
    (closedDatumExtension w.1).continuous.continuousOn
    (closedDatumExtension w.2).continuous.continuousOn

/-- All H01 weak classes are represented in the same bounded Dirichlet
kernel. Values of arbitrary AE representatives on the boundary are not used. -/
theorem weak_coupled_kernel_has_bcf_representative {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (hG:ClosedDirichletGraph G)
    (A B:closure Ω →ᵇ ℝ) (a b:E→ℝ)
    (hA:∀x (hx:x∈Ω),a x=A ⟨x,subset_closure hx⟩)
    (hB:∀x (hx:x∈Ω),b x=B ⟨x,subset_closure hx⟩)
    (ha:ContinuousOn a (closure Ω)) (hb':ContinuousOn b (closure Ω))
    (ha1:ContDiffOn ℝ 1 a Ω) (hb1:ContDiffOn ℝ 1 b Ω)
    {f g:E→ℝ} (hf:IsH01Poisson Ω (fun x=>a x*g x) f)
    (hgg:IsH01Poisson Ω (fun x=>b x*f x) g) :
    ∃w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      closedDatumExtension w.1=ᵐ[volume.restrict Ω]f ∧
      closedDatumExtension w.2=ᵐ[volume.restrict Ω]g ∧
      w.1=G (A*w.2) ∧ w.2=G (B*w.1) := by
  obtain ⟨F,V,hF,hV,hF1,hV1,_,_,_,_,hFw,hVw,_⟩:=
    coupled_weak_classical_representatives hΩ hb hg ha hb' ha1 hb1 hf hgg
  let u:=closedContinuousDatum hb F hF1.continuousOn
  let v:=closedContinuousDatum hb V hV1.continuousOn
  have hu:closedDatumExtension u=ᵐ[volume.restrict Ω]F := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    rfl
  have hv:closedDatumExtension v=ᵐ[volume.restrict Ω]V := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    rfl
  refine ⟨(u,v),hu.trans hF,hv.trans hV,?_,?_⟩
  · apply (bcf_weighted_equation_iff_weak G hG A u v a hA).mpr
    exact poisson_source_congr_ae (hFw.congr_ae hu.symm)
      (hv.symm.mono fun x hx=>congrArg (a x*·) hx)
  · apply (bcf_weighted_equation_iff_weak G hG B v u b hB).mpr
    exact poisson_source_congr_ae (hVw.congr_ae hv.symm)
      (hu.symm.mono fun x hx=>congrArg (b x*·) hx)

end PlanarArxiv.Construction
