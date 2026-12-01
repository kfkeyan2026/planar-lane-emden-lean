import PaperAnnulusGreenIsometry
import PaperClosedDirichletGraph

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarPDE.AnnulusNonuniqueness GreenOperator
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane

theorem kernel_isometry (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region) (x y:E):
    K D hg (e x,e y)=K D hg (x,y):=by
  have h:(e x,e y)∈offDiagonal D ↔ (x,y)∈offDiagonal D:=by
    change (e x∈D.region ∧ e y∈D.region ∧ e x≠e y) ↔ x∈D.region ∧ y∈D.region ∧ x≠y
    rw [←he,←he,e.injective.ne_iff]
  by_cases hm:(x,y)∈offDiagonal D
  · simp only [K,indicator_of_mem hm,indicator_of_mem (h.mpr hm)]
    exact green_isometry D hg e he hm.2.1 (subset_closure hm.1)
  · simp only [K,indicator_of_notMem hm,indicator_of_notMem (fun hx=>hm (h.mp hx))]

theorem potential_isometry (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region) (f g:E→ℝ)
    (hf:EqOn (g∘e) f D.region) (x:E):
    potential D hg g (e x)=potential D hg f x:=by
  unfold potential
  rw [←(symmetry_preserves_domain e he).integral_comp e.toHomeomorph.measurableEmbedding
    (fun y=>K D hg (e x,y)*g y)]
  apply setIntegral_congr_fun D.isOpen.measurableSet
  intro y hy
  change K D hg (e x,e y)*g (e y)=_
  rw [kernel_isometry D hg e he]
  exact congrArg (_ * ·) (hf hy)

/-- Covariance of the actual all-H¹₀ Dirichlet graph, including arbitrary
closed-domain continuous representatives. No smooth extension of the
weak solution or a change-of-variables rule for its gradient is assumed. -/
theorem poisson_isometry (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region)
    {f g u v:E→ℝ} (hf:ContinuousOn f (closure D.region)) (hg':ContinuousOn g (closure D.region))
    (hu:ContinuousOn u (closure D.region)) (hv:ContinuousOn v (closure D.region))
    (hfg:EqOn (g∘e) f D.region) (huv:EqOn (v∘e) u (closure D.region))
    (hP:IsH01Poisson D.region g v):IsH01Poisson D.region f u:=by
  let hb:=D.compact.isBounded.subset subset_closure
  let F:=closedContinuousDatum hb f hf
  let G:=closedContinuousDatum hb g hg'
  have hG:∀x:closure D.region,v x=closedGreenOperator D hg G x:=
    (closedGreenOperator_graph D hg G g v (fun _ _=>rfl) hv).mpr hP
  apply (closedGreenOperator_graph D hg F f u (fun _ _=>rfl) hu).mp
  intro x
  let y:closure D.region:=⟨e x,symmetry_closure_maps e he x.property⟩
  have htransport:EqOn ((closedDatumExtension G)∘e) (closedDatumExtension F) D.region:=by
    intro t ht
    simp only [Function.comp_apply,closedDatumExtension_apply G _ (subset_closure ((he t).mp ht)),
      closedDatumExtension_apply F _ (subset_closure ht)]
    exact hfg ht
  calc
    u x = v y := (huv x.property).symm
    _ = closedGreenOperator D hg G y := hG y
    _ = potential D hg (closedDatumExtension G) (e x) := closedGreenOperator_apply D hg G y
    _ = potential D hg (closedDatumExtension F) x := potential_isometry D hg e he _ _ htransport x
    _ = closedGreenOperator D hg F x := (closedGreenOperator_apply D hg F x).symm

end PlanarArxiv.AnnularGreen
