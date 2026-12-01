import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

open Filter InnerProductSpace
open scoped Topology

namespace RadialLaplacian
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem second_comp
    {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A → E} {g : E → F} {x : A}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (v w : A) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x v w =
      fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x v w) +
        fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have hdf := hf.differentiableAt (by norm_num)
  have hddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x]
      (fun q => (fderiv ℝ g (f q)).comp (fderiv ℝ f q)) := by
    filter_upwards [hf.eventually (by norm_num),
      hdf.continuousAt (hg.eventually (by norm_num))] with q hq hgq
    change ContDiffAt ℝ 2 g (f q) at hgq
    exact fderiv_comp q (hgq.differentiableAt (by norm_num)) (hq.differentiableAt (by norm_num))
  rw [hnear.fderiv_eq, fderiv_clm_comp (c := fun q => fderiv ℝ g (f q)) (d := fderiv ℝ f)
    (hddg.comp x hdf) hddf]
  rw [fderiv_fun_comp x hddg hdf]
  rfl

private lemma scalar_hessian {g : ℝ → ℝ} {r : ℝ} (hg : ContDiffAt ℝ 2 g r)
    (a b : ℝ) :
    fderiv ℝ (fderiv ℝ g) r a b = deriv (deriv g) r * a * b := by
  have hddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (deriv g) r a = fderiv ℝ (fderiv ℝ g) r a 1 := by
    change fderiv ℝ (fun y => fderiv ℝ g y 1) r a = _
    rw [fderiv_clm_apply hddg (differentiableAt_const 1)]
    simp
  calc
    fderiv ℝ (fderiv ℝ g) r a b = b * (fderiv ℝ (fderiv ℝ g) r a 1) := by
      simpa using (fderiv ℝ (fderiv ℝ g) r a).map_smul b (1 : ℝ)
    _ = deriv (deriv g) r * a * b := by rw [← he, fderiv_eq_deriv_mul]; ring

/-- Scalar chain rule for the genuine Euclidean Laplacian, expressed in an orthonormal basis. -/
theorem laplacian_scalar_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} {g : ℝ → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) :
    Laplacian.laplacian (g ∘ f) x =
      deriv g (f x) * Laplacian.laplacian f x +
      deriv (deriv g) (f x) * ∑ i, (fderiv ℝ f x (b i)) ^ 2 := by
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, second_comp hf hg, scalar_hessian hg,
    fderiv_eq_deriv_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma fderiv_norm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (fun y : E => ‖y‖) x v = ⟪x, v⟫_ℝ / ‖x‖ := by
  have hsq := (hasFDerivAt_id x).norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [id_eq, Real.sqrt_sq (norm_nonneg x)] at hsq
  have he : (fun y : E => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [he] at hsq
  rw [hsq.fderiv]
  simp [innerSL_apply_apply]
  ring

lemma norm_derivative_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {x : E} (hx : x ≠ 0) :
    ∑ i, (fderiv ℝ (fun y : E => ‖y‖) x (b i)) ^ 2 = 1 := by
  simp_rw [fderiv_norm_apply hx, div_pow]
  rw [← Finset.sum_div]
  rw [b.sum_sq_inner_left]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

lemma laplacian_norm_sq_plane (x : Plane) :
    Laplacian.laplacian (fun y : Plane => ‖y‖ ^ 2) x = 4 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_norm_sq]
  simp only [fderiv_const_smul (innerSL ℝ).differentiableAt (2 : ℕ), ContinuousLinearMap.fderiv]
  simp only [two_smul]
  change ∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ + ⟪EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ) = 4
  norm_num


lemma laplacian_norm_plane {x : Plane} (hx : x ≠ 0) :
    Laplacian.laplacian (fun y : Plane => ‖y‖) x = 1 / ‖x‖ := by
  have hn : ContDiffAt ℝ 2 (fun y : Plane => ‖y‖) x := contDiffAt_norm ℝ hx
  have hs : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 2) ‖x‖ := contDiffAt_id.pow 2
  have hc := laplacian_scalar_comp (EuclideanSpace.basisFun (Fin 2) ℝ) hn hs
  have d1 : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
    funext t
    simp
  have d2 : deriv (fun t : ℝ => 2 * t) = fun _ => 2 := by
    funext t
    simp
  change Laplacian.laplacian (fun y : Plane => ‖y‖ ^ 2) x = _ at hc
  rw [laplacian_norm_sq_plane, d1, d2, norm_derivative_energy _ hx] at hc
  apply (eq_div_iff (norm_ne_zero_iff.mpr hx)).2
  nlinarith

/-- The radial formula is derived from the genuine two-dimensional Laplacian.
Only local C² regularity of the one-dimensional profile is required away from the origin. -/
theorem laplacian_radial {W : ℝ → ℝ} {x : Plane} (hx : x ≠ 0)
    (hW : ContDiffAt ℝ 2 W ‖x‖) :
    Laplacian.laplacian (fun y : Plane => W ‖y‖) x =
      deriv (deriv W) ‖x‖ + deriv W ‖x‖ / ‖x‖ := by
  have hn : ContDiffAt ℝ 2 (fun y : Plane => ‖y‖) x := contDiffAt_norm ℝ hx
  have hc := laplacian_scalar_comp (EuclideanSpace.basisFun (Fin 2) ℝ) hn hW
  change Laplacian.laplacian (fun y : Plane => W ‖y‖) x = _ at hc
  rw [laplacian_norm_plane hx, norm_derivative_energy _ hx] at hc
  rw [hc]
  ring

#print axioms laplacian_radial
end RadialLaplacian









