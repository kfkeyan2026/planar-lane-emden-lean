import ProjectionSobolevNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem graph_normal_formula_uniform_w12Size_le
    {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hc : HasCompactSupport a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (g XX V XY : E → ℝ)
        (wg : DeGiorgi.MemW1pWitness 2 g Ω)
        (wXX : DeGiorgi.MemW1pWitness 2 XX Ω)
        (wV : DeGiorgi.MemW1pWitness 2 V Ω)
        (wXY : DeGiorgi.MemW1pWitness 2 XY Ω)
        (wYY : DeGiorgi.MemW1pWitness 2
          (fun x =>
            (-g x - XX x + deriv a (x 0) * V x + 2 * a (x 0) * XY x) /
              (1 + a (x 0) ^ 2)) Ω),
        w12Size wYY ≤
          C * (w12Size wg + w12Size wXX + w12Size wV + w12Size wXY) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv a) := ha.deriv'
  let b : ℝ → ℝ := fun t => (1 + a t ^ 2)⁻¹ - 1
  have hb : ContDiff ℝ 1 b :=
    ((contDiff_const.add (ha1.pow 2)).inv
      (fun _ => by positivity)).sub contDiff_const
  have hbC : HasCompactSupport b := by
    exact hc.comp_left (g := fun t : ℝ => (1 + t ^ 2)⁻¹ - 1) (by norm_num)
  obtain ⟨Ca, hCa, hCaBound⟩ :=
    coordinateCompactC1MultiplyWitness_uniform_w12Size_le ha1 hc 0
  obtain ⟨Cd, hCd, hCdBound⟩ :=
    coordinateCompactC1MultiplyWitness_uniform_w12Size_le hd hc.deriv 0
  obtain ⟨Cb, hCb, hCbBound⟩ :=
    coordinateCompactC1MultiplyWitness_uniform_w12Size_le hb hbC 0
  refine ⟨(1 + Cb) * (2 + Cd + 2 * Ca), by positivity, ?_⟩
  intro Ω hΩ g XX V XY wg wXX wV wXY wYY
  let wdV := coordinateCompactC1MultiplyWitness hΩ wV hd hc.deriv 0
  let waXY := coordinateCompactC1MultiplyWitness hΩ wXY ha1 hc 0
  let wN := (((wg.smul (-1)).add (wXX.smul (-1))).add wdV).add
    (waXY.smul 2)
  let wbN := coordinateCompactC1MultiplyWitness hΩ wN hb hbC 0
  let wNormal := wN.add wbN
  have hdV : w12Size wdV ≤ Cd * w12Size wV :=
    hCdBound Ω hΩ V wV
  have haXY : w12Size waXY ≤ Ca * w12Size wXY :=
    hCaBound Ω hΩ XY wXY
  have hnegG : w12Size (wg.smul (-1)) ≤ w12Size wg := by
    simpa using w12Size_smul_le wg (-1)
  have hnegXX : w12Size (wXX.smul (-1)) ≤ w12Size wXX := by
    simpa using w12Size_smul_le wXX (-1)
  have htwice : w12Size (waXY.smul 2) ≤ 2 * w12Size waXY := by
    simpa using w12Size_smul_le waXY 2
  have hN :
      w12Size wN ≤
        w12Size wg + w12Size wXX + Cd * w12Size wV +
          2 * Ca * w12Size wXY := by
    have h₁ := w12Size_add_le (wg.smul (-1)) (wXX.smul (-1))
    have h₂ := w12Size_add_le
      ((wg.smul (-1)).add (wXX.smul (-1))) wdV
    have h₃ := w12Size_add_le
      (((wg.smul (-1)).add (wXX.smul (-1))).add wdV) (waXY.smul 2)
    dsimp only [wN]
    nlinarith
  let S := w12Size wg + w12Size wXX + w12Size wV + w12Size wXY
  let K := 2 + Cd + 2 * Ca
  have hg0 := w12Size_nonneg wg
  have hXX0 := w12Size_nonneg wXX
  have hV0 := w12Size_nonneg wV
  have hXY0 := w12Size_nonneg wXY
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hKd : Cd ≤ K := by dsimp [K]; linarith
  have hKa : 2 * Ca ≤ K := by dsimp [K]; linarith
  have hgK := mul_le_mul_of_nonneg_right hK1 hg0
  have hXXK := mul_le_mul_of_nonneg_right hK1 hXX0
  have hVK := mul_le_mul_of_nonneg_right hKd hV0
  have hXYK := mul_le_mul_of_nonneg_right hKa hXY0
  have hNK : w12Size wN ≤ K * S := by
    dsimp only [S]
    nlinarith [hgK, hXXK, hVK, hXYK]
  have hbN : w12Size wbN ≤ Cb * w12Size wN :=
    hCbBound Ω hΩ _ wN
  have hNormal : w12Size wNormal ≤ (1 + Cb) * w12Size wN := by
    have hadd := w12Size_add_le wN wbN
    dsimp only [wNormal]
    nlinarith
  have hEq : w12Size wNormal = w12Size wYY := by
    apply w12Size_congr_ae hΩ wNormal wYY
    filter_upwards [] with x
    change
      (((-1) * g x + (-1) * XX x + deriv a (x 0) * V x) +
          2 * (a (x 0) * XY x)) +
        b (x 0) *
          (((-1) * g x + (-1) * XX x + deriv a (x 0) * V x) +
            2 * (a (x 0) * XY x)) =
      (-g x - XX x + deriv a (x 0) * V x + 2 * a (x 0) * XY x) /
        (1 + a (x 0) ^ 2)
    dsimp only [b]
    rw [div_eq_mul_inv]
    ring
  rw [← hEq]
  calc
    w12Size wNormal ≤ (1 + Cb) * w12Size wN := hNormal
    _ ≤ (1 + Cb) * (K * S) :=
      mul_le_mul_of_nonneg_left hNK (by linarith)
    _ = ((1 + Cb) * (2 + Cd + 2 * Ca)) *
        (w12Size wg + w12Size wXX + w12Size wV + w12Size wXY) := by
      dsimp only [K, S]
      ring

end RadialPower.ProjectionBoundaryRegularity
