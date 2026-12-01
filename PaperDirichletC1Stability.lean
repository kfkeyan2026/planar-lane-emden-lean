import PaperBoundedDirichletC1
import PaperC2UniqueDiff
import LinearDirichletData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ProjectedLinear RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Sup-norm convergence of actual sources controls the true value and
within derivative of the same continuous Dirichlet representatives. -/
theorem closed_dirichlet_C1_stability {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ∃ C : ℝ,0<C ∧ ∀ f g : closure Ω →ᵇ ℝ,∀ u v : E→ℝ,
      IsH01Poisson Ω (closedDatumExtension f) u →
      IsH01Poisson Ω (closedDatumExtension g) v →
      ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
      ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
      ∀ x∈closure Ω,|u x-v x|+
        ‖fderivWithin ℝ u (closure Ω) x-fderivWithin ℝ v (closure Ω) x‖≤C*‖f-g‖ := by
  obtain ⟨C,hC,hmain⟩ := bounded_forcing_existing_solution_C1 hΩ hb hgraph
  have hbound (f : closure Ω →ᵇ ℝ) (u : E→ℝ)
      (hp : IsH01Poisson Ω (closedDatumExtension f) u) (hu : ContinuousOn u (closure Ω)) :=
    hmain (closedDatumExtension f) (closedDatumExtension f).continuous.aestronglyMeasurable
      ‖f‖ (norm_nonneg _) (ae_of_all _ (fun x=>by
        rw [←closedDatumExtension_norm f]
        exact (closedDatumExtension f).norm_coe_le_norm x)) u hp hu
  refine ⟨C,hC,?_⟩
  intro f g u v hu hv huc hvc
  have hu1 := (hbound f u hu huc).1
  have hv1 := (hbound g v hv hvc).1
  have hsub : IsH01Poisson Ω (closedDatumExtension (f-g)) (fun x=>u x-v x) := by
    have hs := isH01Poisson_add hΩ hu (isH01Poisson_smul hΩ hv (-1))
    have hs' : IsH01Poisson Ω
        (fun x=>closedDatumExtension f x-closedDatumExtension g x) (fun x=>u x-v x) := by
      simpa only [neg_one_mul,sub_eq_add_neg] using hs
    exact isH01Poisson_source_congr hΩ hs' (by
      intro x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx)]
      rfl)
  have hs := (hbound (f-g) (fun x=>u x-v x) hsub (huc.sub hvc)).2.2
  refine ⟨hu1,hv1,?_⟩
  intro x hx
  have he : fderivWithin ℝ (fun y=>u y-v y) (closure Ω) x=
      fderivWithin ℝ u (closure Ω) x-fderivWithin ℝ v (closure Ω) x :=
    (((hu1.differentiableOn (by norm_num) x hx).hasFDerivWithinAt).sub
      (hv1.differentiableOn (by norm_num) x hx).hasFDerivWithinAt).fderivWithin
        (BoundaryGeometry.finite_C2_uniqueDiffOn_closure hΩ hgraph x hx)
  simpa only [he] using hs x hx

theorem closed_dirichlet_family_C1_continuousAt {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {T : Type*} [TopologicalSpace T] (F : T→closure Ω →ᵇ ℝ) (u : T→E→ℝ)
    (hP : ∀ t,IsH01Poisson Ω (closedDatumExtension (F t)) (u t))
    (hu : ∀ t,ContinuousOn (u t) (closure Ω)) {t₀ : T} (hF : ContinuousAt F t₀) :
    (∀ t,ContDiffOn ℝ 1 (u t) (closure Ω)) ∧
    ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ x∈closure Ω,|u t x-u t₀ x|+
      ‖fderivWithin ℝ (u t) (closure Ω) x-fderivWithin ℝ (u t₀) (closure Ω) x‖<ε := by
  obtain ⟨C,hC,hbound⟩ := closed_dirichlet_C1_stability hΩ hb hgraph
  refine ⟨fun t=>(hbound (F t) (F t) (u t) (u t) (hP t) (hP t) (hu t) (hu t)).1,?_⟩
  intro ε hε
  have ht : Tendsto (fun t=>C*‖F t-F t₀‖) (𝓝 t₀) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (tendsto_const_nhds (x:=C)).mul ((hF.tendsto.sub (tendsto_const_nhds (x:=F t₀))).norm)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with t hsmall
  intro x hx
  exact ((hbound (F t) (F t₀) (u t) (u t₀) (hP t) (hP t₀) (hu t) (hu t₀)).2.2 x hx).trans_lt hsmall

end PlanarArxiv.Construction
