import SharpPlaneNewtonHolder
import SignedGreenNewtonHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen DifferentialGeometry.Analysis
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual bounded-density Newton potential, in the complex plane used by the
flat boundary theory. The same literal integral is retained on the whole ball. -/
theorem complex_bounded_newton_C1_holder_extension {R a : ℝ}
    (hR : 0<R) (ha : 0<a) (ha1 : a<1) :
    ∃ C : ℝ,0<C ∧ ∀ (g : ℂ → ℝ), Integrable g →
      (∀ᵐ y ∂volume,y∉closedBall 0 R → g y=0) → ∀ M : ℝ,0≤M →
      (∀ᵐ y ∂volume,|g y|≤M) →
      ∃ N : ℂ → ℝ, ContDiff ℝ 1 N ∧ EqOn N (logarithmicPotential g) (closedBall 0 R) ∧
        ∀ x y, ‖x‖≤R → ‖y‖≤R →
          ‖fderiv ℝ N x-fderiv ℝ N y‖≤C*M*‖x-y‖^a := by
  obtain ⟨C,hC,hN⟩ := bounded_newtonPotential_C1_holder_extension hR ha ha1
  refine ⟨C,hC,?_⟩
  intro g hg hs M hM hb
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have hg' : Integrable (g ∘ planeComplex) := hm.integrable_comp_of_integrable hg
  have hs' : ∀ᵐ y ∂volume,y∉closedBall (0:V) R → (g ∘ planeComplex) y=0 := by
    filter_upwards [hm.quasiMeasurePreserving.ae hs] with y hy
    intro hyR
    exact hy (by simpa only [mem_closedBall,dist_zero_right,planeComplex.norm_map] using hyR)
  have hb' : ∀ᵐ y ∂volume,|(g ∘ planeComplex) y|≤M := hm.quasiMeasurePreserving.ae hb
  obtain ⟨N,hN1,he,_,hD⟩ := hN (g ∘ planeComplex) hg' hs' M hM hb'
  let e := planeComplex.symm
  have heC : ContDiff ℝ 1 (N ∘ e) := hN1.comp e.toContinuousLinearEquiv.contDiff
  have hd (x : ℂ) : fderiv ℝ (N ∘ e) x =
      (fderiv ℝ N (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    simpa only [e.fderiv] using fderiv_comp x (hN1.differentiable (by norm_num)).differentiableAt e.differentiableAt
  refine ⟨N ∘ e,heC,?_,?_⟩
  · intro x hx
    change N (e x)=_
    rw [he (by simpa only [mem_closedBall,dist_zero_right,e.norm_map] using hx),
      plane_newtonPotential_eq_complex]
    simp only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply,e]
  · intro x y hx hy
    rw [hd x,hd y,← ContinuousLinearMap.sub_comp]
    calc
      _ ≤ ‖fderiv ℝ N (e x)-fderiv ℝ N (e y)‖*
          ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ N (e x)-fderiv ℝ N (e y)‖ := by
        simp only [LinearIsometryEquiv.norm_toContinuousLinearMap, mul_one, le_refl]
      _ ≤ C*M*‖x-y‖^a := by
        simpa only [← map_sub,e.norm_map] using hD (e x) (e y)
          (by simpa only [e.norm_map] using hx) (by simpa only [e.norm_map] using hy)

end RadialPower.SharpSchauder
