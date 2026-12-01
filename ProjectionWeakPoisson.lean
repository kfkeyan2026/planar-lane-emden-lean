import ProjectionWeakPhysicalDirichlet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionWeak

/-- A concrete Sobolev witness whose gradient is the actual classical gradient. -/
def contDiffWitness {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) :
    DeGiorgi.MemW1pWitness 2 u Ω where
  memLp := continuous_memLp_two_bounded hΩ hΩb hu.continuous
  weakGrad := DeGiorgi.smoothGradField u
  weakGrad_component_memLp := by
    intro i
    simpa only [DeGiorgi.smoothGradField, PiLp.toLp_apply] using
      continuous_memLp_two_bounded hΩ hΩb
        ((hu.continuous_fderiv one_ne_zero).clm_apply
          (continuous_const : Continuous (fun _ : Plane => EuclideanSpace.single i (1 : ℝ))))
  isWeakGrad := by
    intro i
    simpa only [DeGiorgi.smoothGradField, PiLp.toLp_apply] using
      DeGiorgi.HasWeakPartialDeriv.of_contDiff (i := i) hΩ hu

/-- The coordinate formula follows from the actual basis trace of the Hessian.
The short proof specializes the fixed library's WeakDerivative.Laplacian formula,
without importing its unverified closure. -/
theorem laplacian_eq_coordinate_sum {u : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian u x = ∑ j : Fin 2,
      fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 2) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)) (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply]

/-- Actual classical integration by parts against every smooth compact test. -/
theorem classical_laplacian_test {Ω : Set Plane} (hΩ : IsOpen Ω)
    {u φ : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, ⟪DeGiorgi.smoothGradField u x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
      ∫ x in Ω, (-Laplacian.laplacian u x) * φ x := by
  let D (j : Fin 2) (x : Plane) := fderiv ℝ u x (EuclideanSpace.single j 1)
  have hD (j : Fin 2) : ContDiff ℝ 1 (D j) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hweak (j : Fin 2) :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff (i := j) hΩ (hD j)
      φ hφ.1 hφ.2.1 hφ.2.2
  have hleftI (j : Fin 2) : IntegrableOn
      (fun x => D j x * fderiv ℝ φ x (EuclideanSpace.single j 1)) Ω := by
    exact (((hD j).continuous.mul
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hφ.2.1.fderiv_apply ℝ _).mul_left).integrableOn
  have hrightI (j : Fin 2) : IntegrableOn
      (fun x => fderiv ℝ (D j) x (EuclideanSpace.single j 1) * φ x) Ω := by
    exact ((((hD j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left |>.integrableOn
  calc
    _ = ∫ x in Ω, ∑ j : Fin 2, D j x * fderiv ℝ φ x (EuclideanSpace.single j 1) := by
      apply integral_congr_ae
      filter_upwards with x
      simp [DeGiorgi.smoothGradField, PiLp.inner_apply, RCLike.inner_apply, D, mul_comm]
    _ = ∑ j : Fin 2, ∫ x in Ω, D j x * fderiv ℝ φ x (EuclideanSpace.single j 1) :=
      integral_finsetSum _ (fun j _ => hleftI j)
    _ = -∑ j : Fin 2, ∫ x in Ω, fderiv ℝ (D j) x (EuclideanSpace.single j 1) * φ x := by
      simp_rw [hweak]
      rw [Finset.sum_neg_distrib]
    _ = -∫ x in Ω, ∑ j : Fin 2, fderiv ℝ (D j) x (EuclideanSpace.single j 1) * φ x := by
      rw [integral_finsetSum _ (fun j _ => hrightI j)]
    _ = ∫ x in Ω, (-Laplacian.laplacian u x) * φ x := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      rw [laplacian_eq_coordinate_sum hu.contDiffAt]
      simp only [Finset.sum_mul, neg_mul, D]

/-- Any Sobolev witness of a C2 function satisfies its actual Poisson equation. -/
theorem witness_laplacian_test {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {u φ : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hw : DeGiorgi.MemW1pWitness 2 u Ω)
    (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, ⟪hw.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
      ∫ x in Ω, (-Laplacian.laplacian u x) * φ x := by
  have he := DeGiorgi.MemW1pWitness.ae_eq hΩ hw
    (contDiffWitness hΩ hΩb (hu.of_le (by norm_num)))
  calc
    _ = ∫ x in Ω, ⟪DeGiorgi.smoothGradField u x, DeGiorgi.smoothGradField φ x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
      rfl
    _ = _ := classical_laplacian_test hΩ hu hφ

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.classical_laplacian_test
#print axioms RadialPower.ProjectionWeak.witness_laplacian_test
