import PaperLogInverseUniformTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace PlanarArxiv.LogInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def operatorDecay (p : ℝ) (z : E) : ℝ :=
  (1 + ‖z‖) ^ (-p) * ell z

private def operatorLogWeight (z : E) : ℝ :=
  1 + |Real.log ‖z‖|

private theorem operatorEll_pos (z : E) : 0 < ell z :=
  lt_of_lt_of_le zero_lt_one (one_le_ell z)

private theorem operatorLogWeight_pos (z : E) : 0 < operatorLogWeight z := by
  unfold operatorLogWeight
  positivity

private theorem operatorLogWeight_measurable : Measurable operatorLogWeight := by
  unfold operatorLogWeight
  exact measurable_const.add (continuous_norm.measurable.log.abs)

private theorem operatorDecay_nonneg (p : ℝ) (z : E) :
    0 ≤ operatorDecay p z := by
  unfold operatorDecay
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (operatorEll_pos z).le

private theorem operatorDecay_measurable (p : ℝ) : Measurable (operatorDecay p) := by
  have h :
      operatorDecay p =
        fun z : E => Real.exp (Real.log (1 + ‖z‖) * (-p)) * ell z := by
    funext z
    unfold operatorDecay
    rw [Real.rpow_def_of_pos (by positivity : 0 < (1 : ℝ) + ‖z‖)]
  rw [h]
  exact (((measurable_const.add continuous_norm.measurable).log.mul
    measurable_const).exp).mul continuous_ell.measurable

private theorem operatorDecay_prerequisites (p : ℝ) (hp : 2 < p) :
    Integrable (fun z : E => operatorLogWeight z * operatorDecay p z) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᵐ z : E ∂volume, operatorDecay p z ≤ K := by
  obtain ⟨K, hK, h⟩ := PaperLogInverseUniformTailPrerequisites p hp
  have hbound : ∀ᵐ z : E ∂volume,
      |operatorDecay p z| ≤ 1 * (1 + ‖z‖) ^ (-p) * ell z :=
    ae_of_all _ (fun z => by
      rw [abs_of_nonneg (operatorDecay_nonneg p z), one_mul]
      rfl)
  obtain ⟨_, hw, hb⟩ :=
    h 1 (operatorDecay p) zero_le_one
      (operatorDecay_measurable p).aestronglyMeasurable hbound
  refine ⟨?_, K, hK, ?_⟩
  · simpa only [operatorLogWeight, abs_of_nonneg (operatorDecay_nonneg p _)] using hw
  · simpa only [one_mul, abs_of_nonneg (operatorDecay_nonneg p _)] using hb

theorem bridgePotential_mul_integrable_of_decay
    (m C A : ℝ) (hm : 2 < m) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (d f : E → ℝ)
    (hd : AEStronglyMeasurable d volume) (hf : AEStronglyMeasurable f volume)
    (hdecay : ∀ z : E, |d z| ≤ C * (1 + ‖z‖) ^ (-m))
    (hfbound : ∀ z : E, |f z| ≤ A * ell z)
    (y : E) :
    Integrable (fun z : E => Real.log (‖y - z‖ / ‖z‖) * (d z * f z)) := by
  obtain ⟨K, _, hK⟩ := PaperLogInverseUniformTailPrerequisites m hm
  have hg : AEStronglyMeasurable (fun z : E => d z * f z) volume := hd.mul hf
  have hb : ∀ᵐ z : E ∂volume,
      |d z * f z| ≤ (C * A) * (1 + ‖z‖) ^ (-m) * ell z :=
    ae_of_all _ (fun z => by
      rw [abs_mul]
      calc
        |d z| * |f z| ≤ (C * (1 + ‖z‖) ^ (-m)) * (A * ell z) :=
          mul_le_mul (hdecay z) (hfbound z) (abs_nonneg _)
            (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
        _ = _ := by ring)
  obtain ⟨_, hw, hs⟩ := hK (C * A) (fun z => d z * f z) (mul_nonneg hC hA) hg hb
  exact bridgePotential_integrable (fun z => d z * f z) ((C * A) * K) hg hs hw y

theorem bridgePotential_sub_mul
    (d b f : E → ℝ) (y : E)
    (hd : Integrable (fun z : E => Real.log (‖y - z‖ / ‖z‖) * (d z * f z)))
    (hb : Integrable (fun z : E => Real.log (‖y - z‖ / ‖z‖) * (b z * f z))) :
    bridgePotential (fun z => d z * f z) y -
        bridgePotential (fun z => b z * f z) y =
      bridgePotential (fun z => (d z - b z) * f z) y := by
  have hkernel :
      (fun z : E => Real.log (‖y - z‖ / ‖z‖) * ((d z - b z) * f z)) =
        (fun z : E => Real.log (‖y - z‖ / ‖z‖) * (d z * f z)) -
          (fun z : E => Real.log (‖y - z‖ / ‖z‖) * (b z * f z)) := by
    funext z
    simp only [Pi.sub_apply, sub_mul, mul_sub]
  unfold bridgePotential
  rw [hkernel,←mul_sub]
  congr 1
  exact (integral_sub hd hb).symm

private theorem operator_difference_measurable {f g : E → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun z : E => |f z-g z| * ell z) volume := by
  have hs : AEStronglyMeasurable (fun z : E => f z-g z) volume := hf.sub hg
  have hn : AEStronglyMeasurable (fun z : E => |f z-g z|) volume := by
    simpa only [Real.norm_eq_abs] using hs.norm
  have he : AEStronglyMeasurable ell volume := continuous_ell.aestronglyMeasurable
  exact hn.mul he

theorem PaperLogInverseOperatorConvergence
    (m C : ℝ) (hm : 2 < m) (hC : 0 ≤ C)
    (c : ℕ → E → ℝ) (b : E → ℝ)
    (hc : ∀ n, AEStronglyMeasurable (c n) volume)
    (hb : AEStronglyMeasurable b volume)
    (hcdecay : ∀ (n : ℕ) (z : E), |c n z| ≤ C * (1 + ‖z‖) ^ (-m))
    (hbdecay : ∀ z : E, |b z| ≤ C * (1 + ‖z‖) ^ (-m))
    (hlocal : ∀ (R η : ℝ), 0 < R → 0 < η →
      ∀ᶠ n in atTop, ∀ z : E, ‖z‖ ≤ R → |c n z - b z| ≤ η) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ (A : ℝ) (f : E → ℝ), 0 ≤ A →
        AEStronglyMeasurable f volume →
        (∀ z : E, |f z| ≤ A * ell z) →
        ∀ y : E,
          |bridgePotential (fun z => c n z * f z) y -
              bridgePotential (fun z => b z * f z) y| ≤ ε * A * ell y := by
  let e : ℕ → E → ℝ := fun n z => |c n z - b z| * ell z
  let W : ℕ → E → ℝ := fun n z => operatorLogWeight z * e n z
  have he_nonneg (n : ℕ) (z : E) : 0 ≤ e n z :=
    mul_nonneg (abs_nonneg _) (operatorEll_pos z).le
  have hW_nonneg (n : ℕ) (z : E) : 0 ≤ W n z :=
    mul_nonneg (operatorLogWeight_pos z).le (he_nonneg n z)
  have he_meas (n : ℕ) : AEStronglyMeasurable (e n) volume :=
    operator_difference_measurable (hc n) hb
  have hW_meas (n : ℕ) : AEStronglyMeasurable (W n) volume :=
    operatorLogWeight_measurable.aestronglyMeasurable.mul (he_meas n)
  have he_decay (n : ℕ) (z : E) : e n z ≤ (2 * C) * operatorDecay m z := by
    have hdiff : |c n z - b z| ≤ (2 * C) * (1 + ‖z‖) ^ (-m) := by
      calc
        |c n z - b z| ≤ |c n z| + |b z| := abs_sub _ _
        _ ≤ C * (1 + ‖z‖) ^ (-m) + C * (1 + ‖z‖) ^ (-m) :=
          add_le_add (hcdecay n z) (hbdecay z)
        _ = _ := by ring
    calc
      e n z ≤ ((2 * C) * (1 + ‖z‖) ^ (-m)) * ell z :=
        mul_le_mul_of_nonneg_right hdiff (operatorEll_pos z).le
      _ = _ := by unfold operatorDecay; ring
  let B : E → ℝ := fun z => (2 * C) * (operatorLogWeight z * operatorDecay m z)
  have hB : Integrable B :=
    (operatorDecay_prerequisites m hm).1.const_mul (2 * C)
  have hdom (n : ℕ) : ∀ᵐ z : E ∂volume, ‖W n z‖ ≤ B z :=
    ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW_nonneg n z)]
      change operatorLogWeight z * e n z ≤
        (2 * C) * (operatorLogWeight z * operatorDecay m z)
      calc
        _ ≤ operatorLogWeight z * ((2 * C) * operatorDecay m z) :=
          mul_le_mul_of_nonneg_left (he_decay n z) (operatorLogWeight_pos z).le
        _ = _ := by ring)
  have hW_int (n : ℕ) : Integrable (W n) :=
    hB.mono' (hW_meas n) (hdom n)
  have hW_point : ∀ᵐ z : E ∂volume,
      Tendsto (fun n => W n z) atTop (𝓝 ((fun _ : E => (0 : ℝ)) z)) := by
    apply ae_of_all
    intro z
    apply Metric.tendsto_nhds.2
    intro η hη
    let D : ℝ := operatorLogWeight z * ell z
    have hD : 0 < D := mul_pos (operatorLogWeight_pos z) (operatorEll_pos z)
    filter_upwards [hlocal (1 + ‖z‖) ((η / 2) / D) (by positivity)
      (div_pos (by positivity) hD)] with n hn
    have hz : ‖z‖ ≤ 1 + ‖z‖ := by linarith
    have hsmall := (le_div_iff₀ hD).mp (hn z hz)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hW_nonneg n z)]
    calc
      W n z = |c n z - b z| * D := by dsimp [W, e, D]; ring
      _ ≤ η / 2 := hsmall
      _ < η := by linarith
  have hW_limit : Tendsto (fun n => ∫ z : E, W n z) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ∫ z : E, W n z) atTop
        (𝓝 (∫ _z : E, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence B ?_ ?_ ?_ ?_ <;>
        first | exact hW_meas | exact hdom | exact hB | exact hW_point
    simpa using h
  have he_small (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ᵐ z : E ∂volume, e n z ≤ δ := by
    let a : ℝ := (m - 2) / 2
    let p : ℝ := m - a
    have ha : 0 < a := by dsimp [a]; linarith
    have hp : 2 < p := by dsimp [p, a]; linarith
    obtain ⟨K, hK, hsup⟩ := (operatorDecay_prerequisites p hp).2
    let T : ℝ := (2 * C * K) / δ + 1
    have hT : 0 < T := by dsimp [T]; positivity
    let R : ℝ := T ^ (1 / a)
    have hR : 0 < R := Real.rpow_pos_of_pos hT _
    have hRa : R ^ a = T := by
      dsimp [R]
      rw [← Real.rpow_mul hT.le, one_div_mul_cancel ha.ne', Real.rpow_one]
    let L : ℝ := 1 + Real.log (1 + R)
    have hL : 0 < L := by
      dsimp [L]
      have hlog : 0 ≤ Real.log (1 + R) :=
        Real.log_nonneg (by linarith)
      linarith
    filter_upwards [hlocal R (δ / L) hR (div_pos hδ hL)] with n hn
    filter_upwards [hsup] with z hzK
    by_cases hz : ‖z‖ ≤ R
    · have hell : ell z ≤ L := by
        change 1+Real.log (1+‖z‖) ≤ 1+Real.log (1+R)
        exact add_le_add le_rfl (Real.log_le_log (by positivity) (add_le_add le_rfl hz))
      calc
        e n z ≤ (δ / L) * L :=
          mul_le_mul (hn z hz) hell (operatorEll_pos z).le (div_nonneg hδ.le hL.le)
        _ = δ := div_mul_cancel₀ _ hL.ne'
    · let t : ℝ := 1 + ‖z‖
      have ht : 0 < t := by dsimp [t]; positivity
      have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht _
      have hRt : R ≤ t := by dsimp [t]; linarith [lt_of_not_ge hz]
      have hTt : T ≤ t ^ a := by
        rw [← hRa]
        exact Real.rpow_le_rpow hR.le hRt ha.le
      have hpow : t ^ (-m) = t ^ (-p) / t ^ a := by
        rw [show -m = -p + -a by dsimp [p]; ring,Real.rpow_add ht]
        simp only [Real.rpow_neg ht.le,div_eq_mul_inv]
      have hmass : 2 * C * K ≤ δ * t ^ a := by
        have hquot : (2 * C * K) / δ ≤ t ^ a :=
          le_trans (by dsimp [T]; linarith) hTt
        have hmul := (div_le_iff₀ hδ).mp hquot
        simpa only [mul_comm] using hmul
      calc
        e n z ≤ (2 * C) * operatorDecay m z := he_decay n z
        _ = ((2 * C) * operatorDecay p z) / t ^ a := by
          change (2 * C) * (t ^ (-m) * ell z) =
            ((2 * C) * (t ^ (-p) * ell z)) / t ^ a
          rw [hpow]
          simp only [div_eq_mul_inv]
          ring
        _ ≤ (2 * C * K) / t ^ a :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hzK (mul_nonneg (by norm_num) hC)) hta.le
        _ ≤ δ := (div_le_iff₀ hta).mpr hmass
  obtain ⟨P, hP, hPotential⟩ := PaperLogInversePotentialBound
  intro ε hε
  let δ : ℝ := ε / (2 * P)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hmass : ∀ᶠ n in atTop, (∫ z : E, W n z) ≤ δ := by
    filter_upwards [Metric.tendsto_nhds.1 hW_limit δ hδ] with n hn
    rw [dist_zero_right, Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans hn.le
  filter_upwards [he_small δ hδ, hmass] with n hn_sup hn_mass
  intro A f hA hf hfbound y
  let g : E → ℝ := fun z => (c n z - b z) * f z
  have hg : AEStronglyMeasurable g volume := ((hc n).sub hb).mul hf
  have hg_point (z : E) : |g z| ≤ A * e n z := by
    change |(c n z - b z) * f z| ≤ A * (|c n z - b z| * ell z)
    rw [abs_mul]
    calc
      _ ≤ |c n z - b z| * (A * ell z) :=
        mul_le_mul_of_nonneg_left (hfbound z) (abs_nonneg _)
      _ = _ := by ring
  have hg_sup : ∀ᵐ z : E ∂volume, |g z| ≤ A * δ := by
    filter_upwards [hn_sup] with z hz
    exact (hg_point z).trans (mul_le_mul_of_nonneg_left hz hA)
  let U : E → ℝ := fun z => operatorLogWeight z * |g z|
  have hU_nonneg (z : E) : 0 ≤ U z :=
    mul_nonneg (operatorLogWeight_pos z).le (abs_nonneg _)
  have hU_le (z : E) : U z ≤ A * W n z := by
    calc
      U z ≤ operatorLogWeight z * (A * e n z) :=
        mul_le_mul_of_nonneg_left (hg_point z) (operatorLogWeight_pos z).le
      _ = A * W n z := by dsimp [W]; ring
  have hscaled : Integrable (fun z : E => A * W n z) :=
    (hW_int n).const_mul A
  have hU_int : Integrable U := by
    have hga : AEStronglyMeasurable (fun z : E => |g z|) volume := by
      simpa only [Real.norm_eq_abs] using hg.norm
    apply hscaled.mono' (operatorLogWeight_measurable.aestronglyMeasurable.mul hga)
    apply ae_of_all
    intro z
    change ‖U z‖ ≤ A * W n z
    rw [Real.norm_eq_abs,abs_of_nonneg (hU_nonneg z)]
    exact hU_le z
  have hU_mass : (∫ z : E, U z) ≤ A * δ := by
    calc
      (∫ z : E, U z) ≤ ∫ z : E, A * W n z :=
        integral_mono_ae hU_int hscaled (ae_of_all _ hU_le)
      _ = A * (∫ z : E, W n z) := integral_const_mul _ _
      _ ≤ A * δ := mul_le_mul_of_nonneg_left hn_mass hA
  have hi_c := bridgePotential_mul_integrable_of_decay m C A hm hC hA
    (c n) f (hc n) hf (hcdecay n) hfbound y
  have hi_b := bridgePotential_mul_integrable_of_decay m C A hm hC hA
    b f hb hf hbdecay hfbound y
  rw [bridgePotential_sub_mul (c n) b f y hi_c hi_b]
  change |bridgePotential g y| ≤ ε * A * ell y
  have hδeq : δ * (2 * P) = ε := div_mul_cancel₀ _ (by positivity)
  calc
    |bridgePotential g y| ≤ P * (A * δ + ∫ z : E, U z) * ell y :=
      hPotential (A * δ) g (mul_nonneg hA hδ.le) hg hg_sup hU_int y
    _ ≤ P * (A * δ + A * δ) * ell y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hU_mass) hP.le)
        (operatorEll_pos y).le
    _ = (δ * (2 * P)) * A * ell y := by ring
    _ = ε * A * ell y := by rw [hδeq]

end PlanarArxiv.LogInverse
