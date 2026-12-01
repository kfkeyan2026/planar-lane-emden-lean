import PaperLogInversePotentialBound
import PaperLogInverseUniformTail
import PaperLogInverseEquicontinuity
import PaperLogInfinityCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Topology BoundedContinuousFunction

namespace PlanarArxiv.LogInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem PaperActualLogPotentialCompactness {ι : Type*}
    (m : ℝ) (hm : 2 < m) (g : ι → E → ℝ)
    (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hEnvelope : ∀ i, ∀ᵐ z : E ∂volume,
      |g i z| ≤ (1 + ‖z‖) ^ (-m) * ell z) :
    ∃ F : ι → (E →ᵇ ℝ),
      (∀ i y, F i y = bridgePotential (g i) y / ell y) ∧
        IsCompact (closure (Set.range F)) := by
  have hell_pos (y : E) : 0 < ell y :=
    lt_of_lt_of_le zero_lt_one (one_le_ell y)
  have hell_ne (y : E) : ell y ≠ 0 := ne_of_gt (hell_pos y)
  let g₀ : E → ℝ := fun z => (1 + ‖z‖) ^ (-m) * ell z
  have hg₀_nonneg (z : E) : 0 ≤ g₀ z := by
    dsimp [g₀]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (hell_pos z).le
  have hg₀_cont : Continuous g₀ := by
    have hbase : Continuous (fun z : E => (1 : ℝ) + ‖z‖) :=
      continuous_const.add continuous_norm
    have hbase_ne (z : E) : (1 : ℝ) + ‖z‖ ≠ 0 := by positivity
    have hpow : Continuous (fun z : E => ((1 : ℝ) + ‖z‖) ^ (-m)) := by
      apply hbase.rpow_const
      intro z
      exact Or.inl (hbase_ne z)
    exact hpow.mul continuous_ell
  have hEnvelope₀ : ∀ᵐ z : E ∂volume,
      |g₀ z| ≤ 1 * (1 + ‖z‖) ^ (-m) * ell z :=
    Filter.Eventually.of_forall (fun z => by
      rw [abs_of_nonneg (hg₀_nonneg z), one_mul])
  have hEnvelope₁ (i : ι) : ∀ᵐ z : E ∂volume,
      |g i z| ≤ 1 * (1 + ‖z‖) ^ (-m) * ell z := by
    simpa only [one_mul] using hEnvelope i

  obtain ⟨K, hK, hPrereq⟩ := PaperLogInverseUniformTailPrerequisites m hm
  obtain ⟨_, hw₀, hb₀⟩ :=
    hPrereq 1 g₀ zero_le_one hg₀_cont.aestronglyMeasurable hEnvelope₀
  have hSource (i : ι) :
      Integrable (g i) ∧
        Integrable (fun z : E => (1 + |Real.log ‖z‖|) * |g i z|) ∧
        (∀ᵐ z : E ∂volume, |g i z| ≤ K) := by
    simpa only [one_mul] using hPrereq 1 (g i) zero_le_one (hg i) (hEnvelope₁ i)
  have hb (i : ι) : ∀ᵐ z : E ∂volume, |g i z| ≤ K := by
    filter_upwards [hEnvelope i, hb₀] with z hz hz₀
    rw [one_mul, abs_of_nonneg (hg₀_nonneg z)] at hz₀
    exact (show |g i z| ≤ g₀ z from hz).trans hz₀
  let J : ℝ := ∫ z : E, (1 + |Real.log ‖z‖|) * |g₀ z|
  have hJ : 0 ≤ J := by
    apply integral_nonneg
    intro z
    positivity
  have hMoment (i : ι) :
      (∫ z : E, (1 + |Real.log ‖z‖|) * |g i z|) ≤ J := by
    apply integral_mono_ae (hSource i).2.1 hw₀
    filter_upwards [hEnvelope i] with z hz
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (show |g i z| ≤ g₀ z from hz).trans (le_abs_self _)
  have hMass (i : ι) : (∫ z : E, |g i z|) ≤ J := by
    have hAbs : Integrable (fun z : E => |g i z|) := (hSource i).1.abs
    refine le_trans (integral_mono_ae hAbs (hSource i).2.1 ?_) (hMoment i)
    exact Filter.Eventually.of_forall (fun z => by
      calc
        |g i z| = 1 * |g i z| := (one_mul _).symm
        _ ≤ (1 + |Real.log ‖z‖|) * |g i z| :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.log ‖z‖)])
            (abs_nonneg _))
  have hIntegral (i : ι) : |∫ z : E, g i z| ≤ J := by
    refine le_trans ?_ (hMass i)
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (f := g i) (μ := volume))

  obtain ⟨C, hC, hPotential⟩ := PaperLogInversePotentialBound
  let M₀ : ℝ := K + J
  have hKM : K ≤ M₀ := by dsimp [M₀]; linarith
  have hJM : J ≤ M₀ := by dsimp [M₀]; linarith
  have hM₀ : 0 ≤ M₀ := hK.le.trans hKM
  let c : ℝ := 1 / (2 * Real.pi)
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  let B : ℝ := C * M₀ + c * J
  have hCB : C * M₀ ≤ B := by
    dsimp [B]
    linarith [mul_nonneg hc hJ]
  have hB : 0 ≤ B := (mul_nonneg hC.le hM₀).trans hCB
  have hG (i : ι) (y : E) : |bridgePotential (g i) y| ≤ B * ell y := by
    refine (hPotential K (g i) hK.le (hg i) (hb i) (hSource i).2.1 y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hell_pos y).le
    refine (mul_le_mul_of_nonneg_left ?_ hC.le).trans hCB
    exact add_le_add le_rfl (hMoment i)

  let N : ι → E → ℝ := fun i y => bridgePotential (g i) y / ell y
  have hN (i : ι) (y : E) : |N i y| ≤ B := by
    change |bridgePotential (g i) y / ell y| ≤ B
    rw [abs_div, abs_of_pos (hell_pos y)]
    exact (div_le_iff₀ (hell_pos y)).mpr (hG i y)
  have hN_cont (i : ι) : Continuous (N i) :=
    (continuous_bridgePotential (hg i) ⟨K, hb i⟩ (hSource i).2.1).div
      continuous_ell hell_ne
  let F : ι → (E →ᵇ ℝ) := fun i =>
    { toContinuousMap := ⟨N i, hN_cont i⟩
      map_bounded' := by
        refine ⟨B + B, fun y w => ?_⟩
        obtain ⟨hyLower, hyUpper⟩ := abs_le.mp (hN i y)
        obtain ⟨hwLower, hwUpper⟩ := abs_le.mp (hN i w)
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith, by linarith⟩ }
  have hF (i : ι) (y : E) : F i y = N i y := rfl

  have hEqui : Equicontinuous (fun i y => F i y) := by
    intro y₀
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    let P : ℝ := B * ell y₀
    have hP : 0 ≤ P := mul_nonneg hB (hell_pos y₀).le
    let D : ℝ := M₀ + P + 1
    have hD : 0 < D := by dsimp [D]; linarith
    let t : ℝ := ε / D
    have ht : 0 < t := div_pos hε hD
    have htD : t * D = ε := div_mul_cancel₀ ε (ne_of_gt hD)
    obtain ⟨δ, hδ, hδG⟩ := bridgePotential_uniform_equicontinuity t ht
    let q : E → ℝ := fun y => 1 / ell y
    have hq_cont : Continuous q := continuous_const.div continuous_ell hell_ne
    have hq (y : E) : |q y| ≤ 1 := by
      change |(1 : ℝ) / ell y| ≤ 1
      rw [abs_div, abs_one, abs_of_pos (hell_pos y)]
      exact (div_le_iff₀ (hell_pos y)).mpr (by simpa using one_le_ell y)
    have hq_event : ∀ᶠ y in 𝓝 y₀, |q y - q y₀| < t := by
      have hT : Tendsto q (𝓝 y₀) (𝓝 (q y₀)) := hq_cont.continuousAt
      filter_upwards [hT (Metric.ball_mem_nhds (q y₀) ht)] with y hy
      simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hy
    filter_upwards [Metric.ball_mem_nhds y₀ hδ, hq_event] with y hy hyq
    intro i
    have hyδ : ‖y - y₀‖ ≤ δ :=
      le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)
    have hiM : ∀ᵐ z : E ∂volume, |g i z| ≤ M₀ :=
      (hb i).mono (fun _ hz => hz.trans hKM)
    have hDiff := hδG M₀ (g i) hM₀ (hg i) hiM (hSource i).2.1
      ((hMass i).trans hJM) y y₀ hyδ
    have hSplit :
        N i y - N i y₀ =
          (bridgePotential (g i) y - bridgePotential (g i) y₀) * q y +
            bridgePotential (g i) y₀ * (q y - q y₀) := by
      simp only [N, q, div_eq_mul_inv, one_mul]
      ring
    rw [dist_comm, Real.dist_eq, hF, hF, hSplit]
    calc
      |(bridgePotential (g i) y - bridgePotential (g i) y₀) * q y +
          bridgePotential (g i) y₀ * (q y - q y₀)| ≤
          |(bridgePotential (g i) y - bridgePotential (g i) y₀) * q y| +
            |bridgePotential (g i) y₀ * (q y - q y₀)| := abs_add_le _ _
      _ ≤ t * M₀ + P * t := by
        rw [abs_mul, abs_mul]
        apply add_le_add
        · calc
            _ ≤ |bridgePotential (g i) y - bridgePotential (g i) y₀| * 1 :=
              mul_le_mul_of_nonneg_left (hq y) (abs_nonneg _)
            _ ≤ t * M₀ := by simpa only [mul_one] using hDiff
        · exact mul_le_mul (hG i y₀) hyq.le (abs_nonneg _) hP
      _ < ε := by
        rw [← htD]
        dsimp only [D]
        linarith [mul_add t (M₀ + P) 1, mul_add t M₀ P, mul_comm t P]

  let L : ι → ℝ := fun i => -c * (∫ z : E, g i z)
  have hL (i : ι) : |L i| ≤ B := by
    change |-c * (∫ z : E, g i z)| ≤ B
    rw [abs_mul, abs_neg, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (hIntegral i) hc).trans (by
      dsimp [B]
      linarith [mul_nonneg hC.le hM₀])
  have hTail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ i y, R ≤ ‖y‖ → |F i y - L i| ≤ ε := by
    intro ε hε
    obtain ⟨R, hR, hFar⟩ := PaperLogInverseUniformTail m hm ε hε
    refine ⟨R, hR, fun i y hy => ?_⟩
    simpa only [hF, N, L, c, neg_mul, sub_neg_eq_add, mul_one] using
      hFar 1 (g i) zero_le_one (hg i) (hEnvelope₁ i) y hy

  exact ⟨F, hF, PaperLogInfinityCompactness F L B hB
    (fun i y => by simpa only [hF] using hN i y) hL hEqui hTail⟩

end PlanarArxiv.LogInverse
