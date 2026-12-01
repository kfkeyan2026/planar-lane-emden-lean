import LinearCompactH2Fourier
import LinearHessianRieszSymbol
import LinearDirectionalHilbertL2Multiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Filter
open scoped FourierTransform ENNReal
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local instance : Fact (1 ≤ ((2*1 : ℕ):ℝ≥0∞)) := ⟨by norm_num⟩

theorem actualPlaneFourier_euclidean_pullback (u : E → ℂ) (ξ : P) :
    actualPlaneFourier (u ∘ euclideanPlaneEquiv.symm) ξ =
      𝓕 u (euclideanPlaneEquiv.symm ξ) := by
  have h := actualPlaneFourier_eq_euclidean (u ∘ euclideanPlaneEquiv.symm)
    (euclideanPlaneEquiv.symm ξ)
  have hξ : ((euclideanPlaneEquiv.symm ξ) 0,(euclideanPlaneEquiv.symm ξ) 1) = ξ := by
    rw [← euclideanPlaneEquiv_apply,euclideanPlaneEquiv.apply_symm_apply]
  have he : (fun x : E => (u ∘ euclideanPlaneEquiv.symm) (x 0,x 1)) = u := by
    funext x
    simp only [Function.comp_def,← euclideanPlaneEquiv_apply,
      euclideanPlaneEquiv.symm_apply_apply]
  simpa only [hξ,he] using h

theorem euclideanPlaneEquiv_symm_coordinate (ξ : P) (i : Fin 2) :
    (euclideanPlaneEquiv.symm ξ) i = if i=0 then ξ.1 else ξ.2 := by
  rw [euclideanPlaneEquiv_symm_apply]
  fin_cases i <;> simp

theorem planeOfRealL2_injective : Function.Injective planeOfRealL2 := by
  intro f g h
  apply Lp.ext
  filter_upwards [planeOfRealL2_coeFn f,planeOfRealL2_coeFn g] with ξ hf hg
  apply Complex.ofReal_injective
  calc
    (f ξ : ℂ) = planeOfRealL2 f ξ := hf.symm
    _ = planeOfRealL2 g ξ := congrArg (fun z : Lp ℂ 2 μ => z ξ) h
    _ = (g ξ : ℂ) := hg

theorem planeFourierL2_ofReal_toLp_coeFn {f : P → ℝ}
    (hf1 : Integrable f μ) (hf2 : MemLp f 2 μ) :
    (planeFourierL2 (planeOfRealL2 (hf2.toLp f)) : P → ℂ) =ᵐ[μ]
      actualPlaneFourier (fun x => (f x : ℂ)) := by
  apply planeFourierL2_coeFn_of_ae hf1.ofReal
  filter_upwards [planeOfRealL2_coeFn (hf2.toLp f),hf2.coeFn_toLp] with x h₁ h₂
  rw [h₁,h₂]
  rfl

theorem directionalHilbertAverageL2_double_multiplier (i j : Fin 2) (f : Lp ℝ 2 μ) :
    (planeFourierL2 (planeOfRealL2 (directionalHilbertAverageLp 1 (by omega) j
      (directionalHilbertAverageLp 1 (by omega) i f))) : P → ℂ) =ᵐ[μ]
      fun ξ => (directionalRieszSymbol j ξ * directionalRieszSymbol i ξ) *
        planeFourierL2 (planeOfRealL2 f) ξ := by
  filter_upwards [directionalHilbertAverageL2_fourier_multiplier j
    (directionalHilbertAverageLp 1 (by omega) i f),
    directionalHilbertAverageL2_fourier_multiplier i f] with ξ hj hi
  rw [hj,hi,mul_assoc]

/-- The actual compact H2 Hessian equals the composition of the actual
directional Hilbert averages. All Fourier and source identities are derived
from the same weak Sobolev witnesses. -/
theorem compactH2Second_eq_directionalRiesz
    {u : E → ℝ} (K : Set E)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hK : IsCompact K) (hu : ∀ x, x ∉ K → u x = 0) (i j : Fin 2) :
    let f : P → ℝ := compactH2NegativeLaplacian K w wd ∘ euclideanPlaneEquiv.symm
    let h : P → ℝ := compactH2Second K w wd i j ∘ euclideanPlaneEquiv.symm
    let hf2 : MemLp f 2 μ :=
      (compactH2NegativeLaplacian_memLp K w wd hK).comp_measurePreserving
        planeEuclidean_measurePreserving
    let hh2 : MemLp h 2 μ :=
      (compactH2Second_memLp K w wd hK i j).comp_measurePreserving
        planeEuclidean_measurePreserving
    hh2.toLp h = directionalHilbertAverageLp 1 (by omega) j
      (directionalHilbertAverageLp 1 (by omega) i (hf2.toLp f)) := by
  dsimp only
  let f : P → ℝ := compactH2NegativeLaplacian K w wd ∘ euclideanPlaneEquiv.symm
  let h : P → ℝ := compactH2Second K w wd i j ∘ euclideanPlaneEquiv.symm
  have hf1 : Integrable f μ := planeEuclidean_measurePreserving.integrable_comp_of_integrable
    (compactH2NegativeLaplacian_integrable K w wd hK)
  have hh1 : Integrable h μ := planeEuclidean_measurePreserving.integrable_comp_of_integrable
    (compactH2Second_integrable K w wd hK i j)
  have hf2 : MemLp f 2 μ := (compactH2NegativeLaplacian_memLp K w wd hK).comp_measurePreserving
    planeEuclidean_measurePreserving
  have hh2 : MemLp h 2 μ := (compactH2Second_memLp K w wd hK i j).comp_measurePreserving
    planeEuclidean_measurePreserving
  change hh2.toLp h = directionalHilbertAverageLp 1 (by omega) j
    (directionalHilbertAverageLp 1 (by omega) i (hf2.toLp f))
  apply planeOfRealL2_injective
  apply planeFourierL2.injective
  apply Lp.ext
  filter_upwards [planeFourierL2_ofReal_toLp_coeFn hh1 hh2,
    planeFourierL2_ofReal_toLp_coeFn hf1 hf2,
    directionalHilbertAverageL2_double_multiplier i j (hf2.toLp f)] with ξ hh hf hm
  rw [hh,hm,hf]
  change actualPlaneFourier ((fun x => (compactH2Second K w wd i j x : ℂ)) ∘
    euclideanPlaneEquiv.symm) ξ = _
  rw [actualPlaneFourier_euclidean_pullback,compactH2Second_fourier K w wd hK hu]
  change _ = (directionalRieszSymbol j ξ * directionalRieszSymbol i ξ) *
    actualPlaneFourier ((fun x => (compactH2NegativeLaplacian K w wd x : ℂ)) ∘
      euclideanPlaneEquiv.symm) ξ
  rw [actualPlaneFourier_euclidean_pullback,compactH2NegativeLaplacian_fourier K w wd hK hu]
  simp only [euclideanPlaneEquiv_symm_coordinate]
  simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [← mul_assoc,directionalRieszSymbol_hessian]
  ring

end RadialPower.ProjectedLinear
