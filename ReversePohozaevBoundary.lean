import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace RadialPower.ReversePohozaev

theorem singular_cross_flux_error
    {a b r K un vn ut vt : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (hu : |un| ≤ K) (hv : |vn| ≤ K)
    (hut : |ut| ≤ K) (hvt : |vt| ≤ K) :
    |r ^ 2 * ((-a / r + un) * (-b / r + vn) - ut * vt) - a * b| ≤
      r * (|a| + |b|) * K + 2 * r ^ 2 * K ^ 2 := by
  have hexpand :
      r ^ 2 * ((-a / r + un) * (-b / r + vn) - ut * vt) - a * b =
        (-r * a * vn) + (-r * b * un) +
          (r ^ 2 * un * vn) + (-(r ^ 2 * ut * vt)) := by
    field_simp [ne_of_gt hr]
    ring
  calc
    |r ^ 2 * ((-a / r + un) * (-b / r + vn) - ut * vt) - a * b| =
        |(-r * a * vn) + (-r * b * un) +
          (r ^ 2 * un * vn) + (-(r ^ 2 * ut * vt))| := by
            rw [hexpand]
    _ ≤ |(-r * a * vn)| + |(-r * b * un)| +
          |r ^ 2 * un * vn| + |-(r ^ 2 * ut * vt)| := by
      exact le_trans (abs_add_le _ _)
        (add_le_add
          (le_trans (abs_add_le _ _)
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ = r * |a| * |vn| + r * |b| * |un| +
          r ^ 2 * |un| * |vn| + r ^ 2 * |ut| * |vt| := by
      simp only [abs_mul, abs_neg, abs_pow, abs_of_pos hr]
    _ ≤ r * |a| * K + r * |b| * K +
          r ^ 2 * K * K + r ^ 2 * K * K := by
      gcongr
    _ = r * (|a| + |b|) * K + 2 * r ^ 2 * K ^ 2 := by
      ring

theorem integrated_singular_cross_flux_error
    {a b r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (un vn ut vt : ℝ → ℝ)
    (hu : ContinuousOn un (Set.Icc (-Real.pi) Real.pi))
    (hv : ContinuousOn vn (Set.Icc (-Real.pi) Real.pi))
    (hut : ContinuousOn ut (Set.Icc (-Real.pi) Real.pi))
    (hvt : ContinuousOn vt (Set.Icc (-Real.pi) Real.pi))
    (hbound : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      |un t| ≤ K ∧ |vn t| ≤ K ∧ |ut t| ≤ K ∧ |vt t| ≤ K) :
    |(∫ t in -Real.pi..Real.pi,
        r ^ 2 * ((-a / r + un t) * (-b / r + vn t) - ut t * vt t)) -
        2 * Real.pi * a * b| ≤
      2 * Real.pi * (r * (|a| + |b|) * K + 2 * r ^ 2 * K ^ 2) := by
  let F : ℝ → ℝ :=
    fun t => r ^ 2 * ((-a / r + un t) * (-b / r + vn t) - ut t * vt t)
  let E : ℝ → ℝ := fun t => F t - a * b
  let C : ℝ := r * (|a| + |b|) * K + 2 * r ^ 2 * K ^ 2
  have hpi : -Real.pi ≤ Real.pi := by
    linarith [Real.pi_pos]
  have hFcont : ContinuousOn F (Set.Icc (-Real.pi) Real.pi) := by
    exact continuousOn_const.mul
      (((continuousOn_const.add hu).mul
        (continuousOn_const.add hv)).sub (hut.mul hvt))
  have hEcont : ContinuousOn E (Set.Icc (-Real.pi) Real.pi) :=
    hFcont.sub continuousOn_const
  have hFu : ContinuousOn F (Set.uIcc (-Real.pi) Real.pi) := by
    simpa only [Set.uIcc_of_le hpi] using hFcont
  have hEu : ContinuousOn E (Set.uIcc (-Real.pi) Real.pi) := by
    simpa only [Set.uIcc_of_le hpi] using hEcont
  have hFi : IntervalIntegrable F MeasureTheory.volume (-Real.pi) Real.pi :=
    hFu.intervalIntegrable
  have hEi : IntervalIntegrable E MeasureTheory.volume (-Real.pi) Real.pi :=
    hEu.intervalIntegrable
  have hconst :
      IntervalIntegrable (fun _ : ℝ => a * b)
        MeasureTheory.volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hpoint : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, |E t| ≤ C := by
    intro t ht
    obtain ⟨hun, hvn, hut', hvt'⟩ := hbound t ht
    exact singular_cross_flux_error hr hK hun hvn hut' hvt'
  have hnorm :
      ‖∫ t in -Real.pi..Real.pi, E t‖ ≤
        C * |Real.pi - (-Real.pi)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Set.Icc (-Real.pi) Real.pi := by
      rw [Set.uIoc_of_le hpi] at ht
      exact ⟨ht.1.le, ht.2⟩
    simpa only [Real.norm_eq_abs] using hpoint t ht'
  have hlength : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
    rw [abs_of_nonneg (by linarith [Real.pi_pos])]
    ring
  have hidentity :
      (∫ t in -Real.pi..Real.pi, E t) =
        (∫ t in -Real.pi..Real.pi, F t) - 2 * Real.pi * a * b := by
    change (∫ t in -Real.pi..Real.pi, F t - a * b) = _
    rw [intervalIntegral.integral_sub hFi hconst]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have habs :
      |∫ t in -Real.pi..Real.pi, E t| ≤ 2 * Real.pi * C := by
    simpa only [Real.norm_eq_abs, hlength, mul_comm C (2 * Real.pi)] using hnorm
  rw [hidentity] at habs
  change |(∫ t in -Real.pi..Real.pi, F t) - 2 * Real.pi * a * b| ≤
    2 * Real.pi * C
  exact habs

end RadialPower.ReversePohozaev
