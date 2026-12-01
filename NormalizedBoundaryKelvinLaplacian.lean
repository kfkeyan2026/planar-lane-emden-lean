import PlanarPDE
import RadialLaplacian
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.NormalizedBoundary

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma affine_laplacian (c x : Plane) :
    Laplacian.laplacian (fun y : Plane => y - c) x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply]
  have hd :
      fderiv ℝ (fun y : Plane => y - c) =
        fun _ => ContinuousLinearMap.id ℝ Plane := by
    funext y
    exact ((hasFDerivAt_id y).sub_const c).fderiv
  rw [hd]
  simp

private lemma square_distance_derivative (c x v : Plane) :
    fderiv ℝ (fun y : Plane => ‖y - c‖ ^ 2) x v =
      2 * ⟪x - c, v⟫_ℝ := by
  have hd :
      fderiv ℝ (fun y : Plane => ‖y - c‖ ^ 2) x =
        (2 : ℝ) • innerSL ℝ (x - c) := by
    convert! (((hasFDerivAt_id x).sub_const c).norm_sq).fderiv using 1
    ext w
    simp [id_eq, ContinuousLinearMap.comp_id]
  rw [hd]
  simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply]

private lemma square_distance_laplacian (c x : Plane) :
    Laplacian.laplacian (fun y : Plane => ‖y - c‖ ^ 2) x = 4 := by
  have hc : ContDiffAt ℝ 2 (fun y : Plane => y - c) x :=
    contDiffAt_id.sub contDiffAt_const
  have hd :
      fderiv ℝ (fun y : Plane => y - c) x =
        ContinuousLinearMap.id ℝ Plane := by
    exact ((hasFDerivAt_id x).sub_const c).fderiv
  have h := hc.laplacian_norm_sq
  rw [affine_laplacian, hd] at h
  simpa [ContinuousLinearMap.hilbertSchmidtInner,
    show (2 : ℝ) * 2 = 4 by norm_num] using h

private lemma reciprocal_profile (r : ℝ) (hr : r ≠ 0) :
    deriv (fun t : ℝ => t⁻¹) r = -(r ^ 2)⁻¹ ∧
      deriv (deriv (fun t : ℝ => t⁻¹)) r = 2 / r ^ 3 := by
  have hfirst (t : ℝ) (ht : t ≠ 0) :
      deriv (fun s : ℝ => s⁻¹) t = -(t ^ 2)⁻¹ := by
    convert! (hasDerivAt_inv ht).deriv using 1
  refine ⟨hfirst r hr, ?_⟩
  have he :
      deriv (fun t : ℝ => t⁻¹) =ᶠ[𝓝 r]
        fun t => -(t ^ 2)⁻¹ := by
    filter_upwards [eventually_ne_nhds hr] with t ht
    exact hfirst t ht
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id' r).pow 2).inv (pow_ne_zero 2 hr)).neg
  have hd :
      deriv (fun t : ℝ => -(t ^ 2)⁻¹) r =
        -(-(2 * r ^ (2 - 1) * 1) / (r ^ 2) ^ 2) := by
    convert! h.deriv using 1
  rw [hd]
  field_simp [hr]
  ring

private lemma inverse_square_distance_calculus
    (c : Plane) {x : Plane} (hx : x ≠ c) :
    ContDiffAt ℝ 2 (fun y : Plane => (‖y - c‖ ^ 2)⁻¹) x ∧
      gradient (fun y : Plane => (‖y - c‖ ^ 2)⁻¹) x =
        (-(2 : ℝ) / ‖x - c‖ ^ 4) • (x - c) ∧
      Laplacian.laplacian (fun y : Plane => (‖y - c‖ ^ 2)⁻¹) x =
        4 / ‖x - c‖ ^ 4 := by
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr hx
  have hn : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr hxc
  have hq : ‖x - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have hs : ContDiffAt ℝ 2 (fun y : Plane => ‖y - c‖ ^ 2) x :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq (ℝ)
  have hi : ContDiffAt ℝ 2 (fun t : ℝ => t⁻¹) (‖x - c‖ ^ 2) :=
    contDiffAt_id.inv hq
  have ha : ContDiffAt ℝ 2 (fun y : Plane => (‖y - c‖ ^ 2)⁻¹) x :=
    hi.comp x hs
  refine ⟨ha, ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left]
    have hsq :
        HasFDerivAt (fun y : Plane => ‖y - c‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ (x - c)) x := by
      convert! ((hasFDerivAt_id x).sub_const c).norm_sq using 1
      ext w
      simp [id_eq, ContinuousLinearMap.comp_id]
    have hd := (hasDerivAt_inv hq).comp_hasFDerivAt x hsq
    have he :
        fderiv ℝ (fun y : Plane => (‖y - c‖ ^ 2)⁻¹) x =
          (-((‖x - c‖ ^ 2) ^ 2)⁻¹) •
            ((2 : ℝ) • innerSL ℝ (x - c)) := by
      convert! hd.fderiv using 1
    rw [he]
    simp only [_root_.smul_apply, smul_eq_mul, inner_smul_left,
      innerSL_apply_apply, conj_trivial]
    field_simp [hn, hq]
  · have hc := RadialLaplacian.laplacian_scalar_comp
      (EuclideanSpace.basisFun (Fin 2) ℝ) hs hi
    change Laplacian.laplacian (fun y : Plane => (‖y - c‖ ^ 2)⁻¹) x = _ at hc
    have he :
        ∑ i : Fin 2,
          (fderiv ℝ (fun y : Plane => ‖y - c‖ ^ 2) x
            (EuclideanSpace.basisFun (Fin 2) ℝ i)) ^ 2 =
          4 * ‖x - c‖ ^ 2 := by
      simp_rw [square_distance_derivative, mul_pow]
      rw [← Finset.mul_sum,
        (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left]
      norm_num
    rw [hc, square_distance_laplacian, he,
      (reciprocal_profile _ hq).1, (reciprocal_profile _ hq).2]
    field_simp [hn, hq]
    ring

theorem planar_inversion_laplacian (c : Plane) (R : ℝ) {x : Plane}
    (hx : x ≠ c) :
    Laplacian.laplacian (EuclideanGeometry.inversion c R) x = 0 := by
  obtain ⟨ha, hg, hl⟩ := inverse_square_distance_calculus c hx
  have hf : ContDiffAt ℝ 2 (fun y : Plane => y - c) x :=
    contDiffAt_id.sub contDiffAt_const
  have hp := ha.laplacian_fun_smul hf
  rw [affine_laplacian, hg, hl] at hp
  have hid :
      fderiv ℝ (fun y : Plane => y - c) x =
        ContinuousLinearMap.id ℝ Plane := by
    exact ((hasFDerivAt_id x).sub_const c).fderiv
  rw [hid] at hp
  have hz :
      Laplacian.laplacian
        (fun y : Plane => (‖y - c‖ ^ 2)⁻¹ • (y - c)) x = 0 := by
    rw [hp]
    simp only [smul_zero, zero_add, ContinuousLinearMap.id_apply,
      smul_smul, ← add_smul]
    have he :
        (2 : ℝ) * (-(2 : ℝ) / ‖x - c‖ ^ 4) +
          4 / ‖x - c‖ ^ 4 = 0 := by ring
    rw [he, zero_smul]
  have he :
      EuclideanGeometry.inversion c R =
        fun y : Plane =>
          (R ^ 2) • ((‖y - c‖ ^ 2)⁻¹ • (y - c)) + c := by
    funext y
    simp only [EuclideanGeometry.inversion, dist_eq_norm,
      vsub_eq_sub, vadd_eq_add, div_eq_mul_inv,
      smul_smul, mul_pow, inv_pow]
  rw [he]
  have hb : ContDiffAt ℝ 2
      (fun y : Plane => (‖y - c‖ ^ 2)⁻¹ • (y - c)) x :=
    ha.smul hf
  change Laplacian.laplacian
    ((fun y : Plane => R ^ 2 • ((‖y - c‖ ^ 2)⁻¹ • (y - c))) +
      (fun _ : Plane => c)) x = 0
  have hadd :
      Laplacian.laplacian
          ((fun y : Plane => R ^ 2 • ((‖y - c‖ ^ 2)⁻¹ • (y - c))) +
            (fun _ : Plane => c)) x =
        Laplacian.laplacian
            (fun y : Plane => R ^ 2 • ((‖y - c‖ ^ 2)⁻¹ • (y - c))) x +
          Laplacian.laplacian (fun _ : Plane => c) x := by
    convert! (hb.const_smul (R ^ 2)).laplacian_add
      (contDiffAt_const (c := c)) using 1
  rw [hadd]
  have hscale :
      Laplacian.laplacian
          (fun y : Plane => R ^ 2 • ((‖y - c‖ ^ 2)⁻¹ • (y - c))) x =
        R ^ 2 •
          Laplacian.laplacian
            (fun y : Plane => (‖y - c‖ ^ 2)⁻¹ • (y - c)) x := by
    convert! InnerProductSpace.laplacian_smul (R ^ 2) hb using 1
  rw [hscale, hz]
  simp

theorem laplacian_comp_planar_inversion (c : Plane) (R : ℝ) {x : Plane}
    (hx : x ≠ c) {u : Plane → ℝ}
    (hu : ContDiffAt ℝ 2 u (EuclideanGeometry.inversion c R x)) :
    Laplacian.laplacian (fun y => u (EuclideanGeometry.inversion c R y)) x =
      (R / dist x c) ^ 4 *
        Laplacian.laplacian u (EuclideanGeometry.inversion c R x) := by
  have hf : ContDiffAt ℝ 2 (EuclideanGeometry.inversion c R) x :=
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx
  let b := stdOrthonormalBasis ℝ Plane
  let e : Plane ≃ₗᵢ[ℝ] Plane := (ℝ ∙ (x - c))ᗮ.reflection
  have hd :
      fderiv ℝ (EuclideanGeometry.inversion c R) x =
        (R / dist x c) ^ 2 • (e : Plane →L[ℝ] Plane) := by
    convert! (EuclideanGeometry.hasFDerivAt_inversion hx).fderiv using 1
  have hc := hf.laplacian_comp hu
  change Laplacian.laplacian
    (fun y => u (EuclideanGeometry.inversion c R y)) x = _ at hc
  rw [planar_inversion_laplacian c R hx, map_zero, zero_add, hd] at hc
  rw [hc]
  have ht :
      Laplacian.laplacian u (EuclideanGeometry.inversion c R x) =
        ∑ i : Fin (Module.finrank ℝ Plane),
          fderiv ℝ (fderiv ℝ u) (EuclideanGeometry.inversion c R x)
            (e (b i)) (e (b i)) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map e)]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, OrthonormalBasis.map_apply]
  rw [ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [b]
  simp only [_root_.smul_apply, map_smul, smul_eq_mul]
  change
    (R / dist x c) ^ 2 *
        ((R / dist x c) ^ 2 *
          (fderiv ℝ (fderiv ℝ u) (EuclideanGeometry.inversion c R x)
            (e (stdOrthonormalBasis ℝ Plane i)))
            (e (stdOrthonormalBasis ℝ Plane i))) =
      (R / dist x c) ^ 4 *
        (fderiv ℝ (fderiv ℝ u) (EuclideanGeometry.inversion c R x)
          (e (stdOrthonormalBasis ℝ Plane i)))
          (e (stdOrthonormalBasis ℝ Plane i))
  ring

end PlanarPDE.NormalizedBoundary
