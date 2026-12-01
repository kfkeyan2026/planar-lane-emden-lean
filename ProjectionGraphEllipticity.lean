import ProjectionGraphFlattening
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Set
open scoped ContDiff Matrix

namespace RadialPower.ProjectionBoundaryGeometry

/-- The pullback covector is the transpose of the actual inverse chart derivative. -/
def graphCovector (a : ℝ) (v : Coordinates) : Coordinates := (v.1-a*v.2,v.2)

def coordinateCovector (v : Coordinates) : Coordinates →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem inverse_chart_covector (a : ℝ) (v : Coordinates) :
    (coordinateCovector v).comp (flattenDerivative a) = coordinateCovector (graphCovector a v) := by
  apply ContinuousLinearMap.ext
  intro z
  simp [coordinateCovector, flattenDerivative, graphCovector]
  ring

/-- Concrete divergence-form coefficient produced by the graph pullback. -/
def graphCoefficient (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1,-a; -a,1+a^2]

theorem graphCoefficient_symmetric_det (a : ℝ) :
    (graphCoefficient a).transpose = graphCoefficient a ∧ (graphCoefficient a).det = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [graphCoefficient]
  · simp [graphCoefficient, Matrix.det_fin_two]
    ring

theorem graphCoefficient_actual_energy (a : ℝ) (v : Coordinates) :
    v.1^2 - 2*a*v.1*v.2 + (1+a^2)*v.2^2 =
      (graphCovector a v).1^2 + (graphCovector a v).2^2 := by
  simp only [graphCovector]
  ring

theorem graphCoefficient_matrix_energy (a : ℝ) (v : Coordinates) :
    dotProduct ![v.1,v.2] ((graphCoefficient a).mulVec ![v.1,v.2]) =
      (graphCovector a v).1^2+(graphCovector a v).2^2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, graphCoefficient, graphCovector]
  ring

/-- The covector formula is attached to the genuine derivative of a composed scalar function. -/
theorem graph_composed_scalar_hasFDerivAt {ψ : ℝ → ℝ} {f : Coordinates → ℝ}
    {z v : Coordinates} {a : ℝ} (hψ : HasDerivAt ψ a z.1)
    (hf : HasFDerivAt f (coordinateCovector v) (graphFlatten ψ z)) :
    HasFDerivAt (fun w => f (graphFlatten ψ w))
      (coordinateCovector (graphCovector a v)) z := by
  rw [← inverse_chart_covector]
  exact hf.comp z (graphFlatten_hasFDerivAt hψ z.2)

/-- Finite C4 geometry supplies the actual finite C3 principal coefficients. -/
theorem graphCoefficient_contDiffOn_three {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I) (i j : Fin 2) :
    ContDiffOn ℝ 3 (fun z : Coordinates => graphCoefficient (deriv ψ z.1) i j)
      (graphSlab I) := by
  have hd : ContDiffOn ℝ 3 (fun z : Coordinates => deriv ψ z.1) (graphSlab I) :=
    (hψ.deriv_of_isOpen hI (by norm_num : (3 : ℕ∞ω)+1 ≤ 4)).comp
      contDiffOn_fst (fun _ hz => hz)
  fin_cases i <;> fin_cases j
  · simpa [graphCoefficient] using
      (contDiffOn_const : ContDiffOn ℝ 3 (fun _ : Coordinates => (1 : ℝ)) (graphSlab I))
  · simpa [graphCoefficient] using hd.neg
  · simpa [graphCoefficient] using hd.neg
  · simpa [graphCoefficient] using (contDiffOn_const.add (hd.pow 2))

/-- Quantitative ellipticity for the actual coefficient; constants depend only on the graph slope. -/
theorem graphCoefficient_uniform_ellipticity {K a : ℝ} (hK : 0 ≤ K) (ha : |a| ≤ K)
    (v : Coordinates) :
    (1/(2*(1+K^2)))*(v.1^2+v.2^2) ≤
      (graphCovector a v).1^2+(graphCovector a v).2^2 ∧
    (graphCovector a v).1^2+(graphCovector a v).2^2 ≤
      (2*(1+K^2))*(v.1^2+v.2^2) := by
  have ha2 : a^2 ≤ K^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hK).mpr ha
  have hterm : 0 ≤ (K^2-a^2)*v.2^2 := mul_nonneg (sub_nonneg.mpr ha2) (sq_nonneg _)
  have hKx : 0 ≤ K^2*v.1^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hKy : 0 ≤ K^2*v.2^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hKs : 0 ≤ K^2*(v.1-a*v.2)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hden : 0 < 2*(1+K^2) := by positivity
  constructor
  · rw [one_div_mul_eq_div, div_le_iff₀ hden]
    simp only [graphCovector]
    nlinarith [sq_nonneg (v.1-2*a*v.2),sq_nonneg v.2]
  · simp only [graphCovector]
    nlinarith [sq_nonneg (v.1+a*v.2),sq_nonneg v.2]

/-- The required slope bound is obtained from genuine C4 regularity on each compact subchart. -/
theorem graphCoefficient_compact_uniform {ψ : ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I) (hJ : IsCompact J) (hJI : J ⊆ I) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ J, ∀ v : Coordinates,
      c*(v.1^2+v.2^2) ≤ (graphCovector (deriv ψ x) v).1^2+
        (graphCovector (deriv ψ x) v).2^2 ∧
      (graphCovector (deriv ψ x) v).1^2+(graphCovector (deriv ψ x) v).2^2 ≤
        C*(v.1^2+v.2^2) := by
  have hc : ContinuousOn (deriv ψ) J :=
    (hψ.continuousOn_deriv_of_isOpen hI (by norm_num : (1 : ℕ∞ω) ≤ 4)).mono hJI
  obtain ⟨K, hK⟩ := hJ.exists_bound_of_continuousOn hc
  let L := max K 0
  have hL : 0 ≤ L := le_max_right _ _
  refine ⟨1/(2*(1+L^2)),2*(1+L^2),by positivity,by positivity,?_⟩
  intro x hx v
  apply graphCoefficient_uniform_ellipticity hL
  have hxbound : |deriv ψ x| ≤ K := by simpa only [Real.norm_eq_abs] using hK x hx
  exact hxbound.trans (le_max_left _ _)

end RadialPower.ProjectionBoundaryGeometry
