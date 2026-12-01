import ReducedTranslationKernelDerivative
import NonlinearSpatialClassicalNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ReducedEquations
open ProjectionBoundaryRegularity Residual.Spatial
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem continuous_memLp_ball {X : Type*} [NormedAddCommGroup X]
    {f : E → X} (hf : Continuous f) (R : ℝ) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (ball (0:E) R)) := by
  let : IsFiniteMeasure (volume.restrict (ball (0:E) R)) :=
    isFiniteMeasure_restrict.mpr (isBounded_ball.measure_lt_top.ne)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_ball).mono fun x hx => hC x (ball_subset_closedBall hx))

theorem normalizedTranslationKernel_memW2 (R : ℝ) (l : Fin 2) :
    MemW2 (normalizedTranslationKernel l) (ball (0:E) R) := by
  have hf := normalizedTranslationKernel_contDiff l
  have hf2 : ContDiff ℝ 2 (normalizedTranslationKernel l) :=
    hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  apply memW2_of_classical_L2 isOpen_ball hf2.contDiffOn
  · exact continuous_memLp_ball hf.continuous R 2
  · exact continuous_memLp_ball (hf.continuous_fderiv (by simp)) R 2
  · exact continuous_memLp_ball (hf2.continuous_iteratedFDeriv (by norm_num)) R 2

/-- A genuine first/second witness is transported by equality of the function
on the measured open domain, retaining the original weak gradient. -/
def sameFunctionL2Witness {Ω : Set E} {u v : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (he : u =ᵐ[volume.restrict Ω] v) :
    DeGiorgi.MemW1pWitness 2 v Ω where
  memLp := w.memLp.ae_eq he
  weakGrad := w.weakGrad
  weakGrad_component_memLp := w.weakGrad_component_memLp
  isWeakGrad := by
    intro i φ hφ hc hs
    refine (integral_congr_ae ?_).trans (w.isWeakGrad i φ hφ hc hs)
    filter_upwards [he] with x hx
    rw [hx]

/-- The two literal rational kernels have a fixed-ball Sobolev bound, with
one constant before both coefficients and any equal representative. -/
theorem normalizedTranslationKernel_combination_w22_uniform (R : ℝ) :
    ∃ C : ℝ,0 < C ∧ ∀ (c : Fin 2 → ℝ) (f : E → ℝ),
      (∀ x∈ball (0:E) R,f x=∑l:Fin 2,c l*normalizedTranslationKernel l x) →
      ∃ w : DeGiorgi.MemW1pWitness 2 f (ball (0:E) R),
      ∃ wd : ∀ j:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) (ball (0:E) R),
        w22Size w wd ≤ C*(∑l:Fin 2,|c l|) := by
  obtain ⟨w₀,hd₀⟩ := normalizedTranslationKernel_memW2 R 0
  obtain ⟨w₁,hd₁⟩ := normalizedTranslationKernel_memW2 R 1
  let wd₀ := fun i => (hd₀ i).someWitness
  let wd₁ := fun i => (hd₁ i).someWitness
  let C := w22Size w₀ wd₀+w22Size w₁ wd₁+1
  have hC : 0 < C := by dsimp only [C]; linarith [w22Size_nonneg w₀ wd₀,w22Size_nonneg w₁ wd₁]
  refine ⟨C,hC,?_⟩
  intro c f he
  let w := (w₀.smul (c 0)).add (w₁.smul (c 1))
  let wd := fun i => ((wd₀ i).smul (c 0)).add ((wd₁ i).smul (c 1))
  have he' : (fun x => c 0*normalizedTranslationKernel 0 x+c 1*normalizedTranslationKernel 1 x)
      =ᵐ[volume.restrict (ball (0:E) R)] f := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simpa only [Fin.sum_univ_two] using (he x hx).symm
  let v := sameFunctionL2Witness w he'
  refine ⟨v,wd,?_⟩
  have hsize : w22Size v wd=w22Size w wd :=
    w22Size_congr_ae isOpen_ball v wd w wd he'.symm
  rw [hsize]
  have hsum := w22Size_add_le (w₀.smul (c 0)) (fun i => (wd₀ i).smul (c 0))
    (w₁.smul (c 1)) (fun i => (wd₁ i).smul (c 1))
  have h₀ := w22Size_smul_le w₀ wd₀ (c 0)
  have h₁ := w22Size_smul_le w₁ wd₁ (c 1)
  have hC₀ : w22Size w₀ wd₀ ≤ C := by dsimp only [C]; linarith [w22Size_nonneg w₁ wd₁]
  have hC₁ : w22Size w₁ wd₁ ≤ C := by dsimp only [C]; linarith [w22Size_nonneg w₀ wd₀]
  have hh₀ := mul_le_mul_of_nonneg_left hC₀ (abs_nonneg (c 0))
  have hh₁ := mul_le_mul_of_nonneg_left hC₁ (abs_nonneg (c 1))
  simp only [Fin.sum_univ_two]
  dsimp only [w,wd]
  nlinarith

end RadialPower.ReducedEquations
