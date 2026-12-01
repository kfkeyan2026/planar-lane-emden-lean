import LinearActualRescaledSources
import LinearLocalRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.ProjectedLinear
open Residual ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Continuous representatives of genuine coupled weak solutions become
classical for C1 additive data. No C2 claim is made for merely continuous data. -/
theorem coupled_continuous_weak_C1_data_classical {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {u v A B F G : Plane→ℝ}
    (hA : ContDiffOn ℝ 1 A (closure Ω)) (hB : ContDiffOn ℝ 1 B (closure Ω))
    (hFc : ContinuousOn F (closure Ω)) (hGc : ContinuousOn G (closure Ω))
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω)
    (hu : IsH01Poisson Ω (fun x => A x*v x+F x) u)
    (hv : IsH01Poisson Ω (fun x => B x*u x+G x) v)
    (huc : ContinuousOn u (closure Ω)) (hvc : ContinuousOn v (closure Ω)) :
    ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
    EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
    ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 2 v Ω ∧
    ∀x∈Ω, -Laplacian.laplacian u x=A x*v x+F x ∧
      -Laplacian.laplacian v x=B x*u x+G x := by
  obtain ⟨hu1,huz⟩ := continuous_forcing_weak_solution_C1 hΩ hb hgraph
    ((hA.continuousOn.mul hvc).add hFc) hu huc
  obtain ⟨hv1,hvz⟩ := continuous_forcing_weak_solution_C1 hΩ hb hgraph
    ((hB.continuousOn.mul huc).add hGc) hv hvc
  exact ⟨hu1,hv1,huz,hvz,coupled_C1_poisson_interior_classical hΩ hb hu hv
    (hu1.mono subset_closure) (hv1.mono subset_closure)
    (hA.mono subset_closure) (hB.mono subset_closure) hF hG⟩

/-- The same classical pair, with its actual forcing, has the literal
rescaled equations used by the local C1 compactness theorem. -/
theorem rescaled_coupled_classical_equations {Ω : Set Plane}
    {u v A B F G : Plane→ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (he : ∀x∈Ω, -Laplacian.laplacian u x=A x*v x+F x ∧
      -Laplacian.laplacian v x=B x*u x+G x)
    (ξ : Plane) {δ R : ℝ} (hδ : 0<δ)
    (hm : MapsTo (fun y : Plane => ξ+δ•y) (Metric.ball 0 R) Ω) :
    ContDiffOn ℝ 2 (fun y : Plane => u (ξ+δ•y)) (Metric.ball 0 R) ∧
    ContDiffOn ℝ 2 (fun y : Plane => v (ξ+δ•y)) (Metric.ball 0 R) ∧
    ∀y∈Metric.ball (0:Plane) R,
      -Laplacian.laplacian (fun z : Plane => u (ξ+δ•z)) y=
        δ^2*(A (ξ+δ•y)*v (ξ+δ•y)+F (ξ+δ•y)) ∧
      -Laplacian.laplacian (fun z : Plane => v (ξ+δ•z)) y=
        δ^2*(B (ξ+δ•y)*u (ξ+δ•y)+G (ξ+δ•y)) := by
  obtain ⟨hu',heu⟩ := rescaled_classical_poisson hu (fun x hx => (he x hx).1) ξ hδ hm
  obtain ⟨hv',hev⟩ := rescaled_classical_poisson hv (fun x hx => (he x hx).2) ξ hδ hm
  exact ⟨hu',hv',fun y hy => ⟨heu y hy,hev y hy⟩⟩

/-- An actual pointwise pair equation converts the already-proved literal
forcing estimate to a bound for the genuine rescaled Laplacians. -/
theorem rescaled_classical_laplacians_bound {Ω : Set Plane}
    {u v F G : Plane→ℝ}
    (he : ∀x∈Ω,-Laplacian.laplacian u x=F x ∧ -Laplacian.laplacian v x=G x)
    (ξ : Plane) {δ L R : ℝ} (hδ : 0<δ)
    (hm : MapsTo (fun y : Plane => ξ+δ•y) (Metric.ball 0 R) Ω)
    (hf : ∀x∈Ω,δ^2*(|F x|+|G x|)≤L) :
    ∀y∈Metric.ball (0:Plane) R,
      |Laplacian.laplacian (fun z : Plane => u (ξ+δ•z)) y|+
      |Laplacian.laplacian (fun z : Plane => v (ξ+δ•z)) y|≤L := by
  intro y hy
  rw [laplacian_translate_rescale u ξ hδ.ne',laplacian_translate_rescale v ξ hδ.ne',
    abs_mul,abs_mul,abs_of_nonneg (sq_nonneg δ),←mul_add]
  have h := he _ (hm hy)
  simpa only [←h.1,←h.2,abs_neg] using hf _ (hm hy)

end RadialPower.ProjectedLinear
