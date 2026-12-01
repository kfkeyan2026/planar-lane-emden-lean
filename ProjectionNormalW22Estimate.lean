import ProjectionSobolevSecondNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem graph_normal_formula_uniform_w22Size_le
    {a : ℝ → ℝ} (ha : ContDiff ℝ 3 a) (hc : HasCompactSupport a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (g XX V XY : E → ℝ)
        (wg : DeGiorgi.MemW1pWitness 2 g Ω)
        (wXX : DeGiorgi.MemW1pWitness 2 XX Ω)
        (wV : DeGiorgi.MemW1pWitness 2 V Ω)
        (wXY : DeGiorgi.MemW1pWitness 2 XY Ω)
        (wgd : ∀ i : Fin 2,
          DeGiorgi.MemW1pWitness 2 (fun x => wg.weakGrad x i) Ω)
        (wXXd : ∀ i : Fin 2,
          DeGiorgi.MemW1pWitness 2 (fun x => wXX.weakGrad x i) Ω)
        (wVd : ∀ i : Fin 2,
          DeGiorgi.MemW1pWitness 2 (fun x => wV.weakGrad x i) Ω)
        (wXYd : ∀ i : Fin 2,
          DeGiorgi.MemW1pWitness 2 (fun x => wXY.weakGrad x i) Ω)
        (wYY : DeGiorgi.MemW1pWitness 2
          (fun x =>
            (-g x - XX x + deriv a (x 0) * V x + 2 * a (x 0) * XY x) /
              (1 + a (x 0) ^ 2)) Ω)
        (wYYd : ∀ i : Fin 2,
          DeGiorgi.MemW1pWitness 2 (fun x => wYY.weakGrad x i) Ω),
        w22Size wYY wYYd ≤
          C * (w22Size wg wgd + w22Size wXX wXXd +
            w22Size wV wVd + w22Size wXY wXYd) := by
  have ha2 : ContDiff ℝ 2 a := ha.of_le (by norm_num)
  have hd2 : ContDiff ℝ 2 (deriv a) := ha.deriv'
  have ha1 : ContDiff ℝ 1 a := ha2.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv a) := hd2.of_le (by norm_num)
  let b : ℝ → ℝ := fun t => (1 + a t ^ 2)⁻¹ - 1
  have hb2 : ContDiff ℝ 2 b :=
    ((contDiff_const.add (ha2.pow 2)).inv
      (fun _ => by positivity)).sub contDiff_const
  have hb1 : ContDiff ℝ 1 b := hb2.of_le (by norm_num)
  have hbC : HasCompactSupport b := by
    exact hc.comp_left (g := fun t : ℝ => (1 + t ^ 2)⁻¹ - 1) (by norm_num)
  obtain ⟨Ca, hCa, hCaBound⟩ :=
    coordinateCompactC2MultiplyWitness_uniform_w22Size_le ha2 hc 0
  obtain ⟨Cd, hCd, hCdBound⟩ :=
    coordinateCompactC2MultiplyWitness_uniform_w22Size_le hd2 hc.deriv 0
  obtain ⟨Cb, hCb, hCbBound⟩ :=
    coordinateCompactC2MultiplyWitness_uniform_w22Size_le hb2 hbC 0
  refine ⟨(1 + Cb) * (2 + Cd + 2 * Ca), by positivity, ?_⟩
  intro Ω hΩ g XX V XY wg wXX wV wXY wgd wXXd wVd wXYd wYY wYYd
  let wdV := coordinateCompactC1MultiplyWitness hΩ wV hd1 hc.deriv 0
  let waXY := coordinateCompactC1MultiplyWitness hΩ wXY ha1 hc 0
  have hdVmem : ∀ i : Fin 2,
      DeGiorgi.MemW1p 2 (fun x => wdV.weakGrad x i) Ω :=
    coordinateCompactC2MultiplyWitness_gradient_memW12 hΩ wV
      (fun i => (wVd i).memW1p) hd2 hc.deriv 0
  have haXYmem : ∀ i : Fin 2,
      DeGiorgi.MemW1p 2 (fun x => waXY.weakGrad x i) Ω :=
    coordinateCompactC2MultiplyWitness_gradient_memW12 hΩ wXY
      (fun i => (wXYd i).memW1p) ha2 hc 0
  let wdVd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => wdV.weakGrad x i) Ω :=
    fun i => (hdVmem i).someWitness
  let waXYd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => waXY.weakGrad x i) Ω :=
    fun i => (haXYmem i).someWitness
  let wN := (((wg.smul (-1)).add (wXX.smul (-1))).add wdV).add
    (waXY.smul 2)
  let wNd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => wN.weakGrad x i) Ω :=
    fun i => ((((wgd i).smul (-1)).add ((wXXd i).smul (-1))).add
      (wdVd i)).add ((waXYd i).smul 2)
  let wbN := coordinateCompactC1MultiplyWitness hΩ wN hb1 hbC 0
  have hbNmem : ∀ i : Fin 2,
      DeGiorgi.MemW1p 2 (fun x => wbN.weakGrad x i) Ω :=
    coordinateCompactC2MultiplyWitness_gradient_memW12 hΩ wN
      (fun i => (wNd i).memW1p) hb2 hbC 0
  let wbNd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => wbN.weakGrad x i) Ω :=
    fun i => (hbNmem i).someWitness
  let wNormal := wN.add wbN
  let wNormald : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => wNormal.weakGrad x i) Ω :=
    fun i => (wNd i).add (wbNd i)
  have hdV : w22Size wdV wdVd ≤ Cd * w22Size wV wVd :=
    hCdBound Ω hΩ V wV wVd wdVd
  have haXY : w22Size waXY waXYd ≤ Ca * w22Size wXY wXYd :=
    hCaBound Ω hΩ XY wXY wXYd waXYd
  have hnegG :
      w22Size (wg.smul (-1)) (fun i => (wgd i).smul (-1)) ≤
        w22Size wg wgd := by
    simpa using w22Size_smul_le wg wgd (-1)
  have hnegXX :
      w22Size (wXX.smul (-1)) (fun i => (wXXd i).smul (-1)) ≤
        w22Size wXX wXXd := by
    simpa using w22Size_smul_le wXX wXXd (-1)
  have htwice :
      w22Size (waXY.smul 2) (fun i => (waXYd i).smul 2) ≤
        2 * w22Size waXY waXYd := by
    simpa using w22Size_smul_le waXY waXYd 2
  have hN :
      w22Size wN wNd ≤
        w22Size wg wgd + w22Size wXX wXXd +
          Cd * w22Size wV wVd + 2 * Ca * w22Size wXY wXYd := by
    have h₁ := w22Size_add_le
      (wg.smul (-1)) (fun i => (wgd i).smul (-1))
      (wXX.smul (-1)) (fun i => (wXXd i).smul (-1))
    have h₂ := w22Size_add_le
      ((wg.smul (-1)).add (wXX.smul (-1)))
      (fun i => ((wgd i).smul (-1)).add ((wXXd i).smul (-1)))
      wdV wdVd
    have h₃ := w22Size_add_le
      (((wg.smul (-1)).add (wXX.smul (-1))).add wdV)
      (fun i => (((wgd i).smul (-1)).add ((wXXd i).smul (-1))).add
        (wdVd i))
      (waXY.smul 2) (fun i => (waXYd i).smul 2)
    dsimp only [wN, wNd]
    nlinarith
  let S := w22Size wg wgd + w22Size wXX wXXd +
    w22Size wV wVd + w22Size wXY wXYd
  let K := 2 + Cd + 2 * Ca
  have hg0 := w22Size_nonneg wg wgd
  have hXX0 := w22Size_nonneg wXX wXXd
  have hV0 := w22Size_nonneg wV wVd
  have hXY0 := w22Size_nonneg wXY wXYd
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hKd : Cd ≤ K := by dsimp [K]; linarith
  have hKa : 2 * Ca ≤ K := by dsimp [K]; linarith
  have hgK := mul_le_mul_of_nonneg_right hK1 hg0
  have hXXK := mul_le_mul_of_nonneg_right hK1 hXX0
  have hVK := mul_le_mul_of_nonneg_right hKd hV0
  have hXYK := mul_le_mul_of_nonneg_right hKa hXY0
  have hNK : w22Size wN wNd ≤ K * S := by
    dsimp only [S]
    nlinarith [hgK, hXXK, hVK, hXYK]
  have hbN : w22Size wbN wbNd ≤ Cb * w22Size wN wNd :=
    hCbBound Ω hΩ _ wN wNd wbNd
  have hNormal :
      w22Size wNormal wNormald ≤ (1 + Cb) * w22Size wN wNd := by
    have hadd := w22Size_add_le wN wNd wbN wbNd
    dsimp only [wNormal, wNormald]
    nlinarith
  have hEq : w22Size wNormal wNormald = w22Size wYY wYYd := by
    apply w22Size_congr_ae hΩ wNormal wNormald wYY wYYd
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
    w22Size wNormal wNormald ≤ (1 + Cb) * w22Size wN wNd := hNormal
    _ ≤ (1 + Cb) * (K * S) :=
      mul_le_mul_of_nonneg_left hNK (by linarith)
    _ = ((1 + Cb) * (2 + Cd + 2 * Ca)) *
        (w22Size wg wgd + w22Size wXX wXXd +
          w22Size wV wVd + w22Size wXY wXYd) := by
      dsimp only [K, S]
      ring

end RadialPower.ProjectionBoundaryRegularity
