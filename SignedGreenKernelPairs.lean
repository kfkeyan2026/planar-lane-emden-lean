import SignedGreenHarmonicIntegral
import SignedGreenRegularIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

def coordinateGradient (D : E →L[ℝ] ℝ) : E :=
  WithLp.toLp 2 (fun i=>D (EuclideanSpace.single i 1))

theorem coordinateGradient_continuous : Continuous coordinateGradient :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp
    (continuous_pi fun _=>continuous_id.clm_apply continuous_const)

theorem coordinateGradient_integral {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {D : A → E →L[ℝ] ℝ} (hD : Integrable D μ)
    (hG : Integrable (fun y=>coordinateGradient (D y)) μ) :
    coordinateGradient (∫y,D y ∂μ)=∫y,coordinateGradient (D y) ∂μ := by
  ext i
  change (∫y,D y ∂μ) (EuclideanSpace.single i 1)=(∫y,coordinateGradient (D y) ∂μ) i
  rw [ContinuousLinearMap.integral_apply hD]
  exact (EuclideanSpace.proj i).integral_comp_comm hG

/-- A jointly continuous kernel on compact spaces, multiplied by actual L1
forcing, is Bochner integrable as a continuous-function-valued family. -/
theorem weighted_continuous_kernel_integrable
    {X Y F : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Y) {f : Y → ℝ} (hf : Integrable f μ)
    (K : Y → C(X,F)) (hK : Continuous (Function.uncurry fun y x=>K y x)) :
    Integrable (fun y=>f y • K y) μ := by
  let ψ : C(Y,C(X,F)) := ⟨K,ContinuousMap.continuous_of_continuous_uncurry K hK⟩
  exact hf.smul_bdd ‖ψ‖ ψ.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y=>ψ.norm_coe_le_norm y)

end RadialPower.SignedGreen
