import PaperBoundedDirichletC1
import ReducedCorrectionGradientOperator
import LinearFiniteClosedMaps

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry
open RadialPower RadialPower.ReducedC1
open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace PlanarArxiv.Construction
open ProjectedLinear SignedGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The true spatial gradient of the fixed Dirichlet solution is itself a
bounded linear operator on the actual closed source data. This upgrades
BCF parameter differentiation to uniform closed-domain first jets. -/
theorem exists_closed_dirichlet_gradient_operator {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ))
    (hG : ∀f,IsH01Poisson Ω (closedDatumExtension f) (closedDatumExtension (G f))) :
    ∃J : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ (E →L[ℝ] ℝ)),
      ∀f:closure Ω →ᵇ ℝ,∀x:closure Ω,
        J f x=fderivWithin ℝ (closedDatumExtension (G f)) (closure Ω) x := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨C,hC,hmain⟩ := bounded_forcing_existing_solution_C1 hΩ hb hgraph
  have hr (f : closure Ω →ᵇ ℝ) := hmain (closedDatumExtension f)
    (closedDatumExtension f).continuous.aestronglyMeasurable ‖f‖ (norm_nonneg _) (ae_of_all _ (fun x => by
      rw [←closedDatumExtension_norm f]
      exact (closedDatumExtension f).norm_coe_le_norm x))
    (closedDatumExtension (G f)) (hG f) (closedDatumExtension (G f)).continuous.continuousOn
  have hud : UniqueDiffOn ℝ (closure Ω) := finite_C2_uniqueDiffOn_closure hΩ hgraph
  let L : (closure Ω →ᵇ ℝ) →ₗ[ℝ] (closure Ω →ᵇ (E →L[ℝ] ℝ)) := {
    toFun := fun f => BoundedContinuousFunction.mkOfCompact
      ⟨fun x => fderivWithin ℝ (closedDatumExtension (G f)) (closure Ω) x,
        continuousOn_iff_continuous_domRestrict.mp ((hr f).1.continuousOn_fderivWithin hud (by norm_num))⟩
    map_add' := by
      intro f g
      apply BoundedContinuousFunction.ext
      intro x
      change fderivWithin ℝ (closedDatumExtension (G (f+g))) (closure Ω) x =
        fderivWithin ℝ (closedDatumExtension (G f)) (closure Ω) x+
        fderivWithin ℝ (closedDatumExtension (G g)) (closure Ω) x
      have he : EqOn (closedDatumExtension (G (f+g)))
          (fun y => closedDatumExtension (G f) y+closedDatumExtension (G g) y) (closure Ω) := by
        intro y hy
        simp only [map_add,closedDatumExtension_apply _ y hy,BoundedContinuousFunction.add_apply]
      rw [fderivWithin_congr' he x.property]
      exact fderivWithin_fun_add (hud x x.property)
        ((hr f).1.differentiableOn (by norm_num) x x.property)
        ((hr g).1.differentiableOn (by norm_num) x x.property)
    map_smul' := by
      intro c f
      apply BoundedContinuousFunction.ext
      intro x
      change fderivWithin ℝ (closedDatumExtension (G (c • f))) (closure Ω) x =
        c • fderivWithin ℝ (closedDatumExtension (G f)) (closure Ω) x
      have he : EqOn (closedDatumExtension (G (c • f)))
          (fun y => c • closedDatumExtension (G f) y) (closure Ω) := by
        intro y hy
        simp only [map_smul,closedDatumExtension_apply _ y hy,BoundedContinuousFunction.smul_apply]
      rw [fderivWithin_congr' he x.property]
      exact fderivWithin_fun_const_smul (hud x x.property)
        ((hr f).1.differentiableOn (by norm_num) x x.property) c }
  have hn (f : closure Ω →ᵇ ℝ) : ‖L f‖ ≤ C*‖f‖ := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hC.le (norm_nonneg f))).mpr
    intro x
    change ‖fderivWithin ℝ (closedDatumExtension (G f)) (closure Ω) x‖ ≤ C*‖f‖
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans ((hr f).2.2 x x.property)
  let J := LinearMap.mkContinuous (𝕜 := ℝ) («E» := closure Ω →ᵇ ℝ)
    (F := closure Ω →ᵇ (E →L[ℝ] ℝ)) L C hn
  exact ⟨J,fun _ _ => rfl⟩

end PlanarArxiv.Construction
