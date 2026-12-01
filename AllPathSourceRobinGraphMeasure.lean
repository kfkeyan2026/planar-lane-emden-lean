import AllPathSourceRobinGraphGauss
import Mathlib.MeasureTheory.Group.Prod

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace PlanarPDE.AllPathSourceRobin

def graphGaussHomeomorph {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := graphGaussLift ψ
  invFun z := (z.1,z.2-ψ z.1)
  left_inv z := by simp [graphGaussLift]
  right_inv z := by simp [graphGaussLift]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hψ.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hψ.comp continuous_fst))

/-- Vertical graph straightening preserves the actual product Lebesgue
measure, independently of slope; this is a real skew-product argument. -/
theorem graphGaussLift_measurePreserving {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    MeasurePreserving (graphGaussLift ψ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y : ℝ => y+ψ x)
    (measurable_snd.add (hψ.measurable.comp measurable_fst))
    (Eventually.of_forall fun x => (measurePreserving_add_right volume (ψ x)).map_eq)

theorem integral_graphGaussLift_image {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    (∫ z in graphGaussLift ψ '' S,f z) = ∫ z in S,f (graphGaussLift ψ z) :=
  (graphGaussLift_measurePreserving hψ).setIntegral_image_emb
    (graphGaussHomeomorph hψ).measurableEmbedding f S

/-- Local graph Gauss in the original coordinates. Only the total divergence
is assumed integrable; the vector field need only be continuous at the boundary. -/
theorem physical_graph_rectangle_gauss {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {P Q : ℝ × ℝ → ℝ} {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hPc : ContinuousOn P (graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h)))
    (hQc : ContinuousOn Q (graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h)))
    (hPd : ∀ z∈Ioo a b ×ˢ Ioo 0 h,DifferentiableAt ℝ P (graphGaussLift ψ z))
    (hQd : ∀ z∈Ioo a b ×ˢ Ioo 0 h,DifferentiableAt ℝ Q (graphGaussLift ψ z))
    (hi : IntegrableOn (fun z => fderiv ℝ P z (1,0)+fderiv ℝ Q z (0,1))
      (graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h))) :
    (∫ z in graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h),
      fderiv ℝ P z (1,0)+fderiv ℝ Q z (0,1)) =
      ((∫ x in a..b,Q (x,h+ψ x)-deriv ψ x*P (x,h+ψ x)) -
       (∫ x in a..b,Q (x,ψ x)-deriv ψ x*P (x,ψ x))) +
       (∫ y in (0:ℝ)..h,P (b,y+ψ b)) - (∫ y in (0:ℝ)..h,P (a,y+ψ a)) := by
  rw [integral_graphGaussLift_image hψ.continuous]
  apply graph_rectangle_gauss hψ hab hh hPc hQc hPd hQd
  exact ((graphGaussLift_measurePreserving hψ.continuous).restrict_image_emb
    (graphGaussHomeomorph hψ.continuous).measurableEmbedding _).integrable_comp_of_integrable hi

end PlanarPDE.AllPathSourceRobin
