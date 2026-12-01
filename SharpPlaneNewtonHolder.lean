import SharpNewtonHolder
import SignedGreenNewtonPotential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen DifferentialGeometry.Analysis
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem plane_newtonPotential_eq_complex (f : V → ℝ) (x : V) :
    newtonPotential f x = logarithmicPotential (f ∘ planeComplex.symm) (planeComplex x) := by
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have he := hm.integral_comp planeComplex.toHomeomorph.measurableEmbedding
    (fun z : ℂ => f (planeComplex.symm z) * (-(2 * Real.pi)⁻¹ * Real.log ‖planeComplex x-z‖))
  unfold newtonPotential logarithmicPotential
  rw [← integral_const_mul]
  calc
    _ = ∫ z : ℂ, f (planeComplex.symm z) *
        (-(2 * Real.pi)⁻¹ * Real.log ‖planeComplex x-z‖) := by
      simpa only [LinearIsometryEquiv.symm_apply_apply, ← map_sub, planeComplex.norm_map] using he
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp only [Function.comp_apply, one_div]; ring

/-- The same Euclidean Newton integral, with merely Holder density, has a true
global C2 Holder-Hessian extension on every prescribed bounded set. -/
theorem plane_newtonPotential_C2_holder_extension {S : Set V}
    (hS : Bornology.IsBounded S) {f : V → ℝ} (hcf : HasCompactSupport f)
    {α K : ℝ≥0} (hf : HolderWith K α f) (hα : 0 < α) (hα1 : α < 1) :
    ∃ N : V → ℝ, ∃ C : ℝ≥0, ContDiff ℝ 2 N ∧
      HolderWith C α (iteratedFDeriv ℝ 2 N) ∧ EqOn N (newtonPotential f) S := by
  have hc : HasCompactSupport (f ∘ planeComplex.symm) :=
    hcf.comp_homeomorph planeComplex.symm.toHomeomorph
  have hh : HolderWith K α (f ∘ planeComplex.symm) := by
    simpa using hf.comp planeComplex.symm.isometry.lipschitz.holderWith
  have hs : Bornology.IsBounded (planeComplex '' S) :=
    planeComplex.isometry.lipschitz.isBounded_image hS
  obtain ⟨N,C,hN,hH,he⟩ := logarithmicPotential_C2_holder_extension hs hc hh hα hα1
  let L : (ℂ [×2]→L[ℝ] ℝ) →L[ℝ] (V [×2]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin 2 => planeComplex.toContinuousLinearEquiv.toContinuousLinearMap)
  have hid : iteratedFDeriv ℝ 2 (N ∘ planeComplex) =
      fun x => L (iteratedFDeriv ℝ 2 N (planeComplex x)) := by
    funext x
    exact planeComplex.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right
      hN x le_rfl
  have hh' : HolderWith (‖L‖₊ * C) α (iteratedFDeriv ℝ 2 (N ∘ planeComplex)) := by
    rw [hid]
    convert! L.lipschitz.holderWith.comp (hH.comp planeComplex.isometry.lipschitz.holderWith) using 1 <;> simp
  refine ⟨N ∘ planeComplex, ‖L‖₊*C, hN.comp planeComplex.toContinuousLinearEquiv.contDiff, hh', ?_⟩
  intro x hx
  change N (planeComplex x) = _
  rw [he (mem_image_of_mem _ hx), plane_newtonPotential_eq_complex]

end RadialPower.SharpSchauder
