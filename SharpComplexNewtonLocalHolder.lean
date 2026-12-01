import SharpNewtonLocalHolder
import SharpComplexBoundedNewton

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen DifferentialGeometry.Analysis
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Isometric transport preserves the same Newton potential and its actual
Poisson equation; no assumption on classical second derivatives is used. -/
theorem complex_newton_extension_holder_interior {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {R : ℝ} (hR : 0<R) (hΩR : Ω⊆closedBall 0 R)
    {g N : ℂ → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume,y∉closedBall 0 R → g y=0)
    (hN : ContDiff ℝ 1 N) (he : EqOn N (logarithmicPotential g) (closedBall 0 R))
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1) (hf : HolderOnWith K α g Ω) :
    ContDiffOn ℝ 2 N Ω ∧ EqOn (fun x=>-Laplacian.laplacian N x) g Ω := by
  let D := planeComplex ⁻¹' Ω
  have hD : IsOpen D := hΩ.preimage planeComplex.continuous
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have hg' : Integrable (g ∘ planeComplex) := hm.integrable_comp_of_integrable hg
  have hs' : ∀ᵐ y ∂volume,y∉closedBall (0:V) R → (g ∘ planeComplex) y=0 := by
    filter_upwards [hm.quasiMeasurePreserving.ae hs] with y hy
    intro hyR
    exact hy (by simpa only [mem_closedBall,dist_zero_right,planeComplex.norm_map] using hyR)
  have hDR : D⊆closedBall 0 R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,planeComplex.norm_map] using hΩR hx
  have hN' : ContDiff ℝ 1 (N ∘ planeComplex) := hN.comp planeComplex.toContinuousLinearEquiv.contDiff
  have he' : EqOn (N ∘ planeComplex) (newtonPotential (g ∘ planeComplex)) (closedBall 0 R) := by
    intro x hx
    rw [plane_newtonPotential_eq_complex]
    simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
      he (by simpa only [mem_closedBall,dist_zero_right,planeComplex.norm_map] using hx)
  have hf' : HolderOnWith K α (g ∘ planeComplex) D := by
    convert! hf.comp (planeComplex.isometry.lipschitz.holderWith.holderOnWith D)
      (fun _ hx=>hx) using 1 <;> simp
  obtain ⟨hC2,hPDE⟩ := newton_extension_holder_interior hD hR hDR hg' hs' hN' he' hα hα1 hf'
  have heq : (N ∘ planeComplex) ∘ planeComplex.symm=N := by funext x; simp
  constructor
  · rw [← heq]
    exact hC2.comp planeComplex.symm.toContinuousLinearEquiv.contDiff.contDiffOn
      (fun x hx=>by change planeComplex (planeComplex.symm x)∈Ω; simpa using hx)
  · intro x hx
    have hp := hPDE (show planeComplex.symm x∈D from by change planeComplex (planeComplex.symm x)∈Ω; simpa using hx)
    dsimp only at hp
    rw [planeComplex.laplacian_comp] at hp
    simpa only [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] using hp

end RadialPower.SharpSchauder
