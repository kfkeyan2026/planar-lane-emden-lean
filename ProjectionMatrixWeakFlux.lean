import ProjectionWeakC1Multiplier
import ProjectionNormalFluxRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

lemma matrixWeakFlux_coordinate_bound (v : E) (j : Fin 2) :
    |v j| ≤ ‖v‖ := by
  simpa [EuclideanSpace.inner_single_left] using
    abs_real_inner_le_norm (EuclideanSpace.single j (1 : ℝ)) v

lemma matrixWeakFlux_entry_bound (B : E →L[ℝ] E) (j k : Fin 2) :
    |(B (EuclideanSpace.single k 1)) j| ≤ ‖B‖ := by
  calc
    |(B (EuclideanSpace.single k 1)) j| ≤
        ‖B (EuclideanSpace.single k 1)‖ :=
      matrixWeakFlux_coordinate_bound _ j
    _ ≤ ‖B‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ := B.le_opNorm _
    _ = ‖B‖ := by simp

lemma matrixWeakFlux_coordinate_formula (B : E →L[ℝ] E) (v : E)
    (j : Fin 2) :
    (B v) j =
      (B (EuclideanSpace.single 0 1)) j * v 0 +
      (B (EuclideanSpace.single 1 1)) j * v 1 := by
  have hv : v =
      v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext k
    fin_cases k <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma matrixWeakFlux_entry_contDiff
    {A : E → (E →L[ℝ] E)} (hA : ContDiff ℝ 1 A) (j k : Fin 2) :
    ContDiff ℝ 1 (fun x => (A x (EuclideanSpace.single k 1)) j) := by
  exact (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.comp
    (hA.clm_apply contDiff_const)

lemma matrixWeakFlux_entry_fderiv
    {A : E → (E →L[ℝ] E)} (hA : ContDiff ℝ 1 A)
    (x : E) (i j k : Fin 2) :
    (fderiv ℝ (fun y => (A y (EuclideanSpace.single k 1)) j) x)
        (EuclideanSpace.single i 1) =
      (((fderiv ℝ A x) (EuclideanSpace.single i 1))
        (EuclideanSpace.single k 1)) j := by
  have hd := ((hA.differentiable (by simp)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (EuclideanSpace.single k (1 : ℝ)) x)
  have hp := (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp x hd
  simpa [Function.comp_def] using congrArg
    (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hp.fderiv

/-- The actual matrix weak product rule, together with componentwise L2
membership of the flux and its weak derivative. -/
theorem matrix_weak_product_rule_L2
    {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin 2} {A : E → (E →L[ℝ] E)} {G H : E → E}
    (hA : ContDiff ℝ 1 A)
    (hG : ∀ k : Fin 2, MemLp (fun x => G x k) 2 (volume.restrict Ω))
    (hH : ∀ k : Fin 2, MemLp (fun x => H x k) 2 (volume.restrict Ω))
    (hweak : ∀ k : Fin 2,
      DeGiorgi.HasWeakPartialDeriv i (fun x => H x k) (fun x => G x k) Ω)
    {M D : ℝ}
    (hM : ∀ x, ‖A x‖ ≤ M)
    (hD : ∀ x, ‖(fderiv ℝ A x) (EuclideanSpace.single i 1)‖ ≤ D) :
    ∀ j : Fin 2,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x =>
          (A x (H x) +
            ((fderiv ℝ A x) (EuclideanSpace.single i 1)) (G x)) j)
        (fun x => (A x (G x)) j) Ω ∧
      MemLp (fun x => (A x (G x)) j) 2 (volume.restrict Ω) ∧
      MemLp
        (fun x =>
          (A x (H x) +
            ((fderiv ℝ A x) (EuclideanSpace.single i 1)) (G x)) j)
        2 (volume.restrict Ω) := by
  intro j
  let a : Fin 2 → E → ℝ :=
    fun k x => (A x (EuclideanSpace.single k 1)) j
  let b : Fin 2 → E → ℝ :=
    fun k x =>
      (((fderiv ℝ A x) (EuclideanSpace.single i 1))
        (EuclideanSpace.single k 1)) j
  have ha (k : Fin 2) : ContDiff ℝ 1 (a k) :=
    matrixWeakFlux_entry_contDiff hA j k
  have hab (k : Fin 2) (x : E) :
      (fderiv ℝ (a k) x) (EuclideanSpace.single i 1) = b k x :=
    matrixWeakFlux_entry_fderiv hA x i j k
  have hb (k : Fin 2) : Continuous (b k) := by
    have hc : Continuous
        (fun x => (fderiv ℝ (a k) x) (EuclideanSpace.single i 1)) :=
      ((ha k).continuous_fderiv (by simp)).clm_apply continuous_const
    simpa only [hab] using hc
  have ha_bound (k : Fin 2) (x : E) : |a k x| ≤ M :=
    (matrixWeakFlux_entry_bound (A x) j k).trans (hM x)
  have hb_bound (k : Fin 2) (x : E) : |b k x| ≤ D :=
    (matrixWeakFlux_entry_bound
      ((fderiv ℝ A x) (EuclideanSpace.single i 1)) j k).trans (hD x)
  have haG (k : Fin 2) :
      MemLp (fun x => a k x * G x k) 2 (volume.restrict Ω) :=
    bounded_continuous_multiplier_memLp (ha k).continuous
      (ha_bound k) (hG k)
  have haH (k : Fin 2) :
      MemLp (fun x => a k x * H x k) 2 (volume.restrict Ω) :=
    bounded_continuous_multiplier_memLp (ha k).continuous
      (ha_bound k) (hH k)
  have hbG (k : Fin 2) :
      MemLp (fun x => b k x * G x k) 2 (volume.restrict Ω) :=
    bounded_continuous_multiplier_memLp (hb k) (hb_bound k) (hG k)
  have hderivLp (k : Fin 2) :
      MemLp (fun x => a k x * H x k + b k x * G x k)
        2 (volume.restrict Ω) :=
    (haH k).add (hbG k)
  have hw (k : Fin 2) :
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => a k x * H x k + b k x * G x k)
        (fun x => a k x * G x k) Ω := by
    simpa only [hab] using
      weakPartial_mul_C1 hΩ (hweak k) (ha k) (hG k) (hH k)
  have hsum := weakPartial_add_L2 (hw 0) (hw 1)
    (haG 0) (haG 1) (hderivLp 0) (hderivLp 1)
  have hflux :
      (fun x => (A x (G x)) j) =
        (fun x => a 0 x * G x 0 + a 1 x * G x 1) := by
    funext x
    exact matrixWeakFlux_coordinate_formula (A x) (G x) j
  have hdflux :
      (fun x =>
        (A x (H x) +
          ((fderiv ℝ A x) (EuclideanSpace.single i 1)) (G x)) j) =
      (fun x =>
        (a 0 x * H x 0 + b 0 x * G x 0) +
        (a 1 x * H x 1 + b 1 x * G x 1)) := by
    funext x
    change (A x (H x)) j +
        (((fderiv ℝ A x) (EuclideanSpace.single i 1)) (G x)) j = _
    rw [matrixWeakFlux_coordinate_formula (A x) (H x) j,
      matrixWeakFlux_coordinate_formula
        ((fderiv ℝ A x) (EuclideanSpace.single i 1)) (G x) j]
    change
      (a 0 x * H x 0 + a 1 x * H x 1) +
        (b 0 x * G x 0 + b 1 x * G x 1) = _
    ring
  constructor
  · rw [hdflux, hflux]
    exact hsum
  constructor
  · rw [hflux]
    exact (haG 0).add (haG 1)
  · rw [hdflux]
    exact (hderivLp 0).add (hderivLp 1)

end RadialPower.ProjectionBoundaryRegularity
