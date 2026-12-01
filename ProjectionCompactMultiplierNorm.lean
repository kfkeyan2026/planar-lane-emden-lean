import ProjectionSobolevSecondNorm
import ProjectionCompactThirdOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The constant is fixed by the actual compact multiplier before the domain
and the Sobolev datum are chosen. -/
theorem compactC1MultiplyWitness_uniform_w12Size_le
    {η : E → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (hΩ : IsOpen Ω) (u : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω),
      w12Size (compactC1MultiplyWitness hΩ w hη hc) ≤ C * w12Size w := by
  obtain ⟨K₀,hK₀⟩ := hη.continuous.bounded_above_of_compact_support hc
  obtain ⟨D₀,hD₀⟩ := (hη.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  let K := max K₀ 0
  let D := max D₀ 0
  have hK : ∀ x : E, |η x| ≤ K := by
    intro x
    have hx : |η x| ≤ K₀ := by simpa only [Real.norm_eq_abs] using hK₀ x
    exact hx.trans (le_max_left _ _)
  have hD : ∀ i : Fin 2, ∀ x : E,
      |fderiv ℝ η x (EuclideanSpace.single i 1)| ≤ D := by
    intro i x
    calc
      _ = ‖fderiv ℝ η x (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ η x‖ * ‖EuclideanSpace.single i 1‖ := (fderiv ℝ η x).le_opNorm _
      _ = ‖fderiv ℝ η x‖ := by simp
      _ ≤ D₀ := hD₀ x
      _ ≤ D := le_max_left _ _
  have hKn : 0 ≤ K := le_max_right _ _
  have hDn : 0 ≤ D := le_max_right _ _
  refine ⟨K+2*D+1,by positivity,?_⟩
  intro Ω hΩ u w
  have hv := boundedC1MultiplyWitness_value_l2Size_le w hη hKn hK
  have hp (i : Fin 2) :
      l2Size Ω (fun x => (compactC1MultiplyWitness hΩ w hη hc).weakGrad x i) ≤
        K*l2Size Ω (fun x => w.weakGrad x i)+D*l2Size Ω u :=
    boundedC1MultiplyWitness_gradient_l2Size_le hΩ w hη hKn hDn hK hD i
  have h0 := hp 0
  have h1 := hp 1
  have hu := l2Size_nonneg Ω u
  have hw0 := l2Size_nonneg Ω (fun x => w.weakGrad x 0)
  have hw1 := l2Size_nonneg Ω (fun x => w.weakGrad x 1)
  unfold w12Size
  simp only [Fin.sum_univ_two]
  nlinarith

/-- A compact C2 multiplier has a uniform bound on genuine second-order
Sobolev sizes, including arbitrary actual product derivative witnesses. -/
theorem compactC2MultiplyWitness_uniform_w22Size_le
    {η : E → ℝ} (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (hΩ : IsOpen Ω) (u : E → ℝ)
      (w : DeGiorgi.MemW1pWitness 2 u Ω)
      (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
      (wMd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2
        (fun x => (compactC1MultiplyWitness hΩ w (hη.of_le (by norm_num)) hc).weakGrad x i) Ω),
      w22Size (compactC1MultiplyWitness hΩ w (hη.of_le (by norm_num)) hc) wMd ≤
        C * w22Size w wd := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hd (i : Fin 2) : ContDiff ℝ 1
      (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) :=
    (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  obtain ⟨A,hA,hAb⟩ := compactC1MultiplyWitness_uniform_w12Size_le hη1 hc
  have hb (i : Fin 2) := compactC1MultiplyWitness_uniform_w12Size_le (hd i)
    (hc.fderiv_apply (𝕜 := ℝ) _)
  choose B hB hBb using hb
  have hB0 := hB 0
  have hB1 := hB 1
  refine ⟨3*A+B 0+B 1,by positivity,?_⟩
  intro Ω hΩ u w wd wMd
  have hpart (i : Fin 2) : w12Size (wMd i) ≤ (A+B i)*w22Size w wd := by
    let wa := compactC1MultiplyWitness hΩ (wd i) hη1 hc
    let wb := compactC1MultiplyWitness hΩ w (hd i) (hc.fderiv_apply (𝕜 := ℝ) _)
    have he : w12Size (wMd i) = w12Size (wa.add wb) :=
      w12Size_congr_ae hΩ (wMd i) (wa.add wb) (Filter.Eventually.of_forall (fun _ => rfl))
    rw [he]
    have hfirst := (hAb Ω hΩ _ (wd i)).trans
      (mul_le_mul_of_nonneg_left (w22Size_partial_le w wd i) hA.le)
    have hsecond := (hBb i Ω hΩ _ w).trans
      (mul_le_mul_of_nonneg_left (w22Size_first_le w wd) (hB i).le)
    have hs := w12Size_add_le wa wb
    nlinarith only [hs,hfirst,hsecond]
  have hv := (hAb Ω hΩ u w).trans
    (mul_le_mul_of_nonneg_left (w22Size_first_le w wd) hA.le)
  have h0 := hpart 0
  have h1 := hpart 1
  unfold w22Size
  simp only [Fin.sum_univ_two]
  dsimp [w22Size] at hv h0 h1
  simp only [Fin.sum_univ_two] at hv h0 h1
  nlinarith only [hv,h0,h1]

end RadialPower.ProjectionBoundaryRegularity
