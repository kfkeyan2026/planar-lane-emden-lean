import SharpFlatNewtonJetMap
import SharpComplexNewtonNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder

theorem flatNewton_lower_jets_bound {α : ℝ≥0} (hα : 0<α) (hα1 : α<1)
    (S R : ℝ) : ∃ C : ℝ, 0<C ∧ ∀ f : FlatHolderData α S,
      ∀ x ∈ flatHalfDisk R,
        |flatNewtonPotential f x|+
          ‖fderivWithin ℝ (flatNewtonPotential f) {z : ℂ | 0≤z.im} x‖≤C*‖f‖ := by
  let T := |S|+|R|+1
  have hT : 0<T := by dsimp [T]; positivity
  obtain ⟨C,hC,hB⟩ := complex_bounded_newton_C1_norm_extension
    (a:=(1/2:ℝ)) hT (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro f
  let g := oddReflection (fun z=>f.1 z)
  have hf := (supportedHolder_holderWith f).continuous hα
  have hi := hf.integrable_of_hasCompactSupport
    (supportedHolder_hasCompactSupport (isCompact_closedBall _ _) f) (μ:=volume)
  have hig : Integrable g := by
    unfold g oddReflection
    exact (hi.indicator ((isOpen_lt continuous_const Complex.continuous_im).measurableSet)).sub
      ((Complex.conjLIE.measurePreserving.integrable_comp_of_integrable hi).indicator
        ((isOpen_lt Complex.continuous_im continuous_const).measurableSet))
  have hs : ∀ᵐ y ∂volume,y∉closedBall (0:ℂ) T → g y=0 := by
    apply Eventually.of_forall
    intro y hy
    have hyS : y∉closedBall (0:ℂ) S := by
      intro h
      apply hy
      simp only [mem_closedBall,dist_zero_right] at h ⊢
      dsimp [T]
      linarith [le_abs_self S,abs_nonneg R]
    have hcS : Complex.conjLIE y∉closedBall (0:ℂ) S := by
      simpa only [mem_closedBall,dist_zero_right,Complex.conjLIE.norm_map] using hyS
    have hfy := f.2 y hyS
    have hfc := f.2 (Complex.conjLIE y) hcS
    change f.1 ((starRingEnd ℂ) y)=0 at hfc
    by_cases hp : 0<y.im <;> by_cases hn : y.im<0 <;>
      simp [g,oddReflection,Set.indicator,hp,hn,hfy,hfc]
  have hb : ∀ᵐ y ∂volume,|g y|≤‖f‖ := Eventually.of_forall fun y=>by
    simpa only [Real.norm_eq_abs] using
      oddReflection_norm_le_of_bound (fun z _=>norm_supportedHolder_apply_le f z) y
  obtain ⟨N,hN,he,hbound⟩ := hB g hig hs ‖f‖ (norm_nonneg _) hb
  intro x hx
  have hxT : ‖x‖<T := by dsimp [T]; linarith [hx.1,le_abs_self R,abs_nonneg S]
  have heq : flatNewtonPotential f =ᶠ[𝓝 x] N := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hxT] with y hy
    exact (he (by simpa only [mem_closedBall,dist_zero_right] using hy.le)).symm
  rw [heq.self_of_nhds,heq.fderivWithin_eq_of_nhds,
    (hN.differentiable (by norm_num)).differentiableAt.fderivWithin
      (complex_upper_uniqueDiff x hx.2)]
  exact hbound x

def flatNewtonFirstJetCLM {α : ℝ≥0} {S : ℝ} (hα : 0<α) (hα1 : α<1)
    (R : ℝ) : FlatHolderData α S →L[ℝ]
      C(flatHalfDisk R,ContinuousMultilinearMap ℝ (fun _ : Fin 1=>ℂ) ℝ) := by
  let L := flatNewtonJetLinear (S:=S) hα hα1 R 1 (by norm_num)
  let C := (flatNewton_lower_jets_bound hα hα1 S R).choose
  have hC := (flatNewton_lower_jets_bound hα hα1 S R).choose_spec.1
  have hB := (flatNewton_lower_jets_bound hα hα1 S R).choose_spec.2
  exact LinearMap.mkContinuous (𝕜:=ℝ) (E:=FlatHolderData α S)
    (F:=C(flatHalfDisk R,ContinuousMultilinearMap ℝ (fun _ : Fin 1=>ℂ) ℝ)) L C (fun f=>by
    change ‖L f‖≤C*‖f‖
    apply (ContinuousMap.norm_le (L f) (by positivity)).mpr
    intro x
    change ‖iteratedFDerivWithin ℝ 1 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x‖≤_
    rw [norm_iteratedFDerivWithin_one _ (complex_upper_uniqueDiff x x.2.2)]
    have hb := hB f x x.2
    linarith [abs_nonneg (flatNewtonPotential f x)])

@[simp] theorem flatNewtonFirstJetCLM_apply {α : ℝ≥0} {S : ℝ}
    (hα : 0<α) (hα1 : α<1) (R : ℝ) (f : FlatHolderData α S) (x : flatHalfDisk R) :
    flatNewtonFirstJetCLM hα hα1 R f x=
      iteratedFDerivWithin ℝ 1 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x := by
  unfold flatNewtonFirstJetCLM
  rfl

end RadialPower.SharpSchauder
