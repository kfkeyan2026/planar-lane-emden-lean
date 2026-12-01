import ProjectionBoundedC1SobolevMultiplier
import ProjectionNormalL2Bound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem boundedC1MultiplyWitness_value_l2Size_le
    {Ω : Set E} {u η : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ 1 η) {K : ℝ}
    (hK_nonneg : 0 ≤ K) (hK : ∀ x, |η x| ≤ K) :
    l2Size Ω (fun x => η x * u x) ≤ K * l2Size Ω u :=
  (continuous_multiplier_memLp_l2Size_le
    hη.continuous hK_nonneg hK w.memLp).2

theorem boundedC1MultiplyWitness_gradient_l2Size_le
    {Ω : Set E} (hΩ : IsOpen Ω) {u η : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ 1 η) {K D : ℝ}
    (hK_nonneg : 0 ≤ K) (hD_nonneg : 0 ≤ D)
    (hK : ∀ x, |η x| ≤ K)
    (hD : ∀ i : Fin 2, ∀ x,
      |(fderiv ℝ η x) (EuclideanSpace.single i 1)| ≤ D)
    (i : Fin 2) :
    l2Size Ω
        (fun x => (boundedC1MultiplyWitness hΩ w hη hK hD).weakGrad x i) ≤
      K * l2Size Ω (fun x => w.weakGrad x i) +
        D * l2Size Ω u := by
  have hleft := continuous_multiplier_memLp_l2Size_le
    hη.continuous hK_nonneg hK (w.weakGrad_component_memLp i)
  have hright := continuous_multiplier_memLp_l2Size_le
    ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
    hD_nonneg (hD i) w.memLp
  have hsum := l2Size_add_le hleft.1 hright.1
  have hbound :
      l2Size Ω
          (fun x => η x * w.weakGrad x i +
            (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) ≤
        K * l2Size Ω (fun x => w.weakGrad x i) +
          D * l2Size Ω u :=
    hsum.trans (add_le_add hleft.2 hright.2)
  simpa only [boundedC1MultiplyWitness_gradient] using hbound

theorem coordinateCompactC1MultiplyWitness_uniform_l2Size_le
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hc : HasCompactSupport a) (j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set E) (hΩ : IsOpen Ω) (u : E → ℝ)
        (w : DeGiorgi.MemW1pWitness 2 u Ω),
        l2Size Ω (fun x => a (x j) * u x) ≤ C * l2Size Ω u ∧
        ∀ i : Fin 2,
          l2Size Ω
              (fun x =>
                (coordinateCompactC1MultiplyWitness hΩ w ha hc j).weakGrad x i) ≤
            C * (l2Size Ω u + l2Size Ω (fun x => w.weakGrad x i)) := by
  obtain ⟨K₀, hK₀⟩ :=
    ha.continuous.bounded_above_of_compact_support hc
  obtain ⟨D₀, hD₀⟩ :=
    ha.continuous_deriv_one.bounded_above_of_compact_support hc.deriv
  let K : ℝ := max K₀ 0
  let D : ℝ := max D₀ 0
  have hKn : 0 ≤ K := le_max_right _ _
  have hDn : 0 ≤ D := le_max_right _ _
  have hK : ∀ x : E, |a (x j)| ≤ K := by
    intro x
    have hx : |a (x j)| ≤ K₀ := by
      simpa only [Real.norm_eq_abs] using hK₀ (x j)
    exact hx.trans (le_max_left _ _)
  have hD : ∀ i : Fin 2, ∀ x : E,
      |(fderiv ℝ (fun y : E => a (y j)) x)
        (EuclideanSpace.single i 1)| ≤ D := by
    intro i x
    rw [fderiv_coordinate_C1 ha]
    split_ifs
    · have hx : |deriv a (x j)| ≤ D₀ := by
        simpa only [Real.norm_eq_abs] using hD₀ (x j)
      exact hx.trans (le_max_left _ _)
    · simpa only [abs_zero] using hDn
  have hη : ContDiff ℝ 1 (fun x : E => a (x j)) :=
    ha.comp (by fun_prop)
  let C : ℝ := K + D + 1
  have hCp : 0 < C := by
    dsimp [C]
    linarith
  have hKC : K ≤ C := by
    dsimp [C]
    linarith
  have hDC : D ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hCp, ?_⟩
  intro Ω hΩ u w
  have hu_nonneg : 0 ≤ l2Size Ω u := by
    unfold l2Size
    exact ENNReal.toReal_nonneg
  constructor
  · exact
      (boundedC1MultiplyWitness_value_l2Size_le w hη hKn hK).trans
        (mul_le_mul_of_nonneg_right hKC hu_nonneg)
  · intro i
    have hg_nonneg : 0 ≤ l2Size Ω (fun x => w.weakGrad x i) := by
      unfold l2Size
      exact ENNReal.toReal_nonneg
    have heq :
        (fun x =>
          (coordinateCompactC1MultiplyWitness hΩ w ha hc j).weakGrad x i) =
        (fun x =>
          (boundedC1MultiplyWitness hΩ w hη hK hD).weakGrad x i) := by
      funext x
      rfl
    rw [heq]
    have hb := boundedC1MultiplyWitness_gradient_l2Size_le
      hΩ w hη hKn hDn hK hD i
    calc
      l2Size Ω
          (fun x => (boundedC1MultiplyWitness hΩ w hη hK hD).weakGrad x i) ≤
          K * l2Size Ω (fun x => w.weakGrad x i) +
            D * l2Size Ω u := hb
      _ ≤ C * l2Size Ω (fun x => w.weakGrad x i) +
            C * l2Size Ω u :=
        add_le_add
          (mul_le_mul_of_nonneg_right hKC hg_nonneg)
          (mul_le_mul_of_nonneg_right hDC hu_nonneg)
      _ = C * (l2Size Ω u + l2Size Ω (fun x => w.weakGrad x i)) := by
        ring

end RadialPower.ProjectionBoundaryRegularity
