import PaperIdentificationCoreTestEstimate
import LinearCoreMeasurableMoment
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Signed physical sources with the actual rescaled algebraic envelope
admit a quantitative center-mass test without requiring a first moment. -/
theorem signed_physical_core_test_bound {m γ:ℝ}
    (hγ:0≤γ) (hγ1:γ≤1) (hm:2 < m-γ) :
    ∃K>0,∀δ C B R:ℝ,0<δ→0≤C→0≤B→0<R→
      ∀ξ:E,∀f θ:E→ℝ,ContinuousOn f (ball ξ R)→
      (∀y∈ball (0:E) (R/δ),|δ^2*f (ξ+δ • y)|≤C*(1+‖y‖)^(-m))→
      ContinuousOn θ (closedBall ξ R)→
      (∀x∈closedBall ξ R,|θ x|≤B)→
      (∀x∈closedBall ξ R,|θ x-θ ξ|≤B*‖x-ξ‖)→
      |(∫x in ball ξ R,θ x*f x)-θ ξ*(∫x in ball ξ R,f x)|≤K*C*B*δ^γ := by
  obtain ⟨K,hK,hest⟩:=Multicore.localized_source_test_estimate hγ hγ1 hm
  refine ⟨K,hK,?_⟩
  intro δ C B R hδ hC hB hR ξ f θ hf hb hθ hθb hθL
  let S:Set E:=ball 0 (R/δ)
  let c:E→ℝ:=S.indicator (fun y=>δ^2*f (ξ+δ • y))
  have hmap:MapsTo (fun y:E=>ξ+δ • y) S (ball ξ R):=fun y hy=>
    (affine_core_mem_iff hδ ξ y R).mpr hy
  have hc:AEStronglyMeasurable c volume:=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      (((hf.comp (continuous_const.add (continuous_id.const_smul δ)).continuousOn hmap).const_mul
        (δ^2)).aestronglyMeasurable measurableSet_ball)
  have hcb:∀y,|c y|≤C*(1+‖y‖)^(-m):=by
    intro y
    by_cases hy:y∈S
    · simpa only [c,indicator_of_mem hy] using hb y hy
    · rw [show c y=0 from indicator_of_notMem hy _,abs_zero]
      positivity
  have hh:=hest δ C B R hδ hC hB hR ξ c θ hc hcb
    (fun y hy=>indicator_of_notMem hy _) hθ hθb hθL
  have hmass:(∫y:E,c y)=∫x in ball ξ R,f x:=by
    rw [show c=S.indicator (fun y=>δ^2*f (ξ+δ • y)) from rfl,
      integral_indicator measurableSet_ball]
    rw [plane_core_integral_affine f hδ ξ R,integral_const_mul]
  have htest:(∫y:E,θ (ξ+δ • y)*c y)=∫x in ball ξ R,θ x*f x:=by
    have he:(fun y:E=>θ (ξ+δ • y)*c y)=
        S.indicator (fun y=>δ^2*(θ (ξ+δ • y)*f (ξ+δ • y))):=by
      funext y
      by_cases hy:y∈S
      · simp only [c,indicator_of_mem hy]
        ring
      · simp only [c,indicator_of_notMem hy,mul_zero]
    rw [he,integral_indicator measurableSet_ball,
      plane_core_integral_affine (fun x=>θ x*f x) hδ ξ R,integral_const_mul]
  simpa only [hmass,htest] using hh.2.2

end PlanarArxiv.GroundStateEnergy
