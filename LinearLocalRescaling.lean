import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Rescaling
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set InnerProductSpace
open scoped ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual second derivatives under a nonzero scalar blow-up give the exact
Laplacian scale; no global differentiability assumption is smuggled in. -/
theorem laplacian_translate_rescale (u:E→ℝ) (ξ:E) {δ:ℝ} (hd:δ≠0) (y:E) :
    Laplacian.laplacian (fun x=>u (ξ+δ•x)) y = δ^2*Laplacian.laplacian u (ξ+δ•y) := by
  have hj := DifferentialGeometry.Analysis.iteratedFDeriv_smul_comp_smul_of_ne_zero
    (fun x:E=>u (ξ+x)) δ 1 hd one_ne_zero 2 y
  simp only [one_smul,one_mul,iteratedFDeriv_comp_add_left] at hj
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [hj]
  simp only [smul_apply,smul_eq_mul,Finset.mul_sum]

/-- The original local classical equation supplies the actual rescaled one.
Only the rescaled ball must lie in the original domain. -/
theorem rescaled_classical_poisson {Ω:Set E}
    {u f:E→ℝ} (hu:ContDiffOn ℝ 2 u Ω)
    (he:∀x∈Ω,-Laplacian.laplacian u x=f x)
    (ξ:E) {δ R:ℝ} (hd:0<δ)
    (hm:MapsTo (fun y:E=>ξ+δ•y) (Metric.ball 0 R) Ω) :
    ContDiffOn ℝ 2 (fun y:E=>u (ξ+δ•y)) (Metric.ball 0 R) ∧
    ∀y∈Metric.ball (0:E) R,
      -Laplacian.laplacian (fun x=>u (ξ+δ•x)) y=δ^2*f (ξ+δ•y) := by
  have ht : ContDiff ℝ 2 (fun y:E=>ξ+δ•y) := by fun_prop
  refine ⟨hu.comp ht.contDiffOn hm,?_⟩
  intro y hy
  rw [laplacian_translate_rescale u ξ hd.ne',←mul_neg,he _ (hm hy)]

end RadialPower.ProjectedLinear

