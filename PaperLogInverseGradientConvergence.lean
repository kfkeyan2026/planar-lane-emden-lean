import PaperLogInverseUniformTail
import ReversePohozaevInverseBall

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace PlanarArxiv.LogInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

def bridgeGradient (g : E → ℝ) : E :=
  (1 / (2 * Real.pi)) •
    ∫ z : E, (g z * (‖z‖ ^ 2)⁻¹) • z

private theorem norm_bridgeGradient_integrand (a : ℝ) (z : E) :
    ‖(a * (‖z‖ ^ 2)⁻¹) • z‖ = |a| * ‖z‖⁻¹ := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖)), mul_assoc]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · congr 1
    field_simp [hz]

private theorem integrable_gradient_envelope (m : ℝ) (hm : 2 < m) :
    Integrable (fun z : E => (1 + ‖z‖) ^ (-m) * ell z * ‖z‖⁻¹) := by
  let w : E → ℝ := fun z => (1 + ‖z‖) ^ (-m) * ell z
  let D : E → ℝ := fun z => w z * ‖z‖⁻¹
  let s : Set E := ball 0 1
  have hwpos (z : E) : 0 ≤ w z := by
    have he : 0 ≤ ell z := le_trans zero_le_one (one_le_ell z)
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) he
  have hwmeas : Measurable w := by
    have hbase : Continuous (fun z : E => (1 : ℝ) + ‖z‖) :=
      continuous_const.add continuous_norm
    have hp : Continuous (fun z : E => ((1 : ℝ) + ‖z‖) ^ (-m)) :=
      hbase.rpow_const (fun z => Or.inl (by positivity))
    exact (hp.mul continuous_ell).measurable
  have hDmeas : Measurable D := hwmeas.mul measurable_norm.inv
  obtain ⟨_, _, htail⟩ := PaperLogInverseUniformTailPrerequisites m hm
  have hwint : Integrable w := by
    apply (htail 1 w zero_le_one hwmeas.aestronglyMeasurable ?_).1
    exact Eventually.of_forall fun z => by
      simpa only [abs_of_nonneg (hwpos z), one_mul] using (le_refl (w z))
  have hs : MeasurableSet s := measurableSet_ball
  obtain ⟨_, _, hinv⟩ :=
    RadialPower.ReversePohozaev.inverse_distance_ball_integral
  have hinvint : IntegrableOn (fun z : E => ‖z‖⁻¹) s := by
    simpa only [s, zero_sub, norm_neg] using
      (hinv (0 : E) 1 zero_lt_one).1
  have hin : IntegrableOn D s := by
    apply (hinvint.const_mul (1 + Real.log 2)).mono'
      hDmeas.aestronglyMeasurable
    apply (ae_restrict_iff' hs).2
    exact Eventually.of_forall fun z hz => by
      have hzlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hd : (1 + ‖z‖) ^ (-m) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [norm_nonneg z]) (by linarith)
      have he : ell z ≤ 1 + Real.log 2 := by
        unfold ell
        exact add_le_add le_rfl
          (Real.log_le_log (by positivity) (by linarith))
      have hw : w z ≤ 1 + Real.log 2 := by
        calc
          w z ≤ 1 * ell z :=
            mul_le_mul_of_nonneg_right hd
              (le_trans zero_le_one (one_le_ell z))
          _ ≤ 1 + Real.log 2 := by simpa only [one_mul] using he
      simpa only [D, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hwpos z) (inv_nonneg.mpr (norm_nonneg z)))] using
        mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr (norm_nonneg z))
  have hout : IntegrableOn D sᶜ := by
    apply hwint.integrableOn.mono' hDmeas.aestronglyMeasurable
    apply (ae_restrict_iff' hs.compl).2
    exact Eventually.of_forall fun z hz => by
      have hzge : 1 ≤ ‖z‖ := by
        apply le_of_not_gt
        intro h
        exact hz (mem_ball_zero_iff.mpr h)
      have hi : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hzge
      simpa only [D, Real.norm_eq_abs, mul_one,
        abs_of_nonneg (mul_nonneg (hwpos z) (inv_nonneg.mpr (norm_nonneg z)))] using
        mul_le_mul_of_nonneg_left hi (hwpos z)
  have hu : IntegrableOn D (s ∪ sᶜ) := hin.union hout
  simpa only [union_compl_self, integrableOn_univ] using hu

theorem integrable_bridgeGradient (m A : ℝ) (hm : 2 < m) (_hA : 0 ≤ A)
    (g : E → ℝ) (hg : AEStronglyMeasurable g volume)
    (hdecay : ∀ᵐ z : E ∂volume, |g z| ≤ A * (1 + ‖z‖) ^ (-m) * ell z) :
    Integrable (fun z : E => (g z * (‖z‖ ^ 2)⁻¹) • z) := by
  have hk : AEStronglyMeasurable (fun z : E => (‖z‖ ^ 2)⁻¹) volume :=
    ((continuous_norm.pow 2 : Continuous (fun z : E => ‖z‖ ^ 2)).measurable.inv).aestronglyMeasurable
  have hid : AEStronglyMeasurable (fun z : E => z) volume :=
    continuous_id.aestronglyMeasurable
  apply ((integrable_gradient_envelope m hm).const_mul A).mono'
    ((hg.mul hk).smul hid)
  filter_upwards [hdecay] with z hz
  change ‖(g z * (‖z‖ ^ 2)⁻¹) • z‖ ≤ _
  rw [norm_bridgeGradient_integrand]
  calc
    |g z| * ‖z‖⁻¹ ≤ (A * (1 + ‖z‖) ^ (-m) * ell z) * ‖z‖⁻¹ :=
      mul_le_mul_of_nonneg_right hz (inv_nonneg.mpr (norm_nonneg z))
    _ = A * ((1 + ‖z‖) ^ (-m) * ell z * ‖z‖⁻¹) := by
      simp only [mul_assoc]

theorem bridgeGradient_norm_bound (m : ℝ) (hm : 2 < m) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (A : ℝ) (g : E → ℝ), 0 ≤ A →
        AEStronglyMeasurable g volume →
        (∀ᵐ z : E ∂volume, |g z| ≤ A * (1 + ‖z‖) ^ (-m) * ell z) →
        ‖bridgeGradient g‖ ≤ K * A := by
  let D : E → ℝ := fun z => (1 + ‖z‖) ^ (-m) * ell z * ‖z‖⁻¹
  let k : ℝ := 1 / (2 * Real.pi)
  have hI : 0 ≤ ∫ z : E, D z := by
    apply integral_nonneg
    intro z
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (le_trans zero_le_one (one_le_ell z)))
      (inv_nonneg.mpr (norm_nonneg z))
  refine ⟨|k| * (∫ z : E, D z) + 1, by positivity, ?_⟩
  intro A g hA hg hdecay
  have hi := integrable_bridgeGradient m A hm hA g hg hdecay
  have hD : Integrable D := integrable_gradient_envelope m hm
  have hbound :
      (∫ z : E, ‖(g z * (‖z‖ ^ 2)⁻¹) • z‖) ≤ ∫ z : E, A * D z := by
    apply integral_mono_ae hi.norm (hD.const_mul A)
    filter_upwards [hdecay] with z hz
    rw [norm_bridgeGradient_integrand]
    simpa only [D, mul_assoc] using
      mul_le_mul_of_nonneg_right hz (inv_nonneg.mpr (norm_nonneg z))
  rw [integral_const_mul] at hbound
  calc
    ‖bridgeGradient g‖ = |k| * ‖∫ z : E, (g z * (‖z‖ ^ 2)⁻¹) • z‖ := by
      rw [bridgeGradient, norm_smul, Real.norm_eq_abs]
    _ ≤ |k| * (A * ∫ z : E, D z) :=
      mul_le_mul_of_nonneg_left
        ((norm_integral_le_integral_norm _).trans hbound) (abs_nonneg k)
    _ ≤ (|k| * (∫ z : E, D z) + 1) * A := by
      rw [add_mul, one_mul]
      calc
        |k| * (A * ∫ z : E, D z) = (|k| * (∫ z : E, D z)) * A := by ring
        _ ≤ (|k| * (∫ z : E, D z)) * A + A := le_add_of_nonneg_right hA

theorem PaperLogInverseGradientConvergence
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
        ‖bridgeGradient (fun z => c n z * f z) -
          bridgeGradient (fun z => b z * f z)‖ ≤ ε * A := by
  let D : E → ℝ := fun z => (1 + ‖z‖) ^ (-m) * ell z * ‖z‖⁻¹
  let F : ℕ → E → ℝ := fun n z => |c n z - b z| * ell z * ‖z‖⁻¹
  let k : ℝ := 1 / (2 * Real.pi)
  have he (z : E) : 0 ≤ ell z := le_trans zero_le_one (one_le_ell z)
  have hFpos (n : ℕ) (z : E) : 0 ≤ F n z :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (he z)) (inv_nonneg.mpr (norm_nonneg z))
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hd : AEStronglyMeasurable (fun z : E => c n z - b z) volume :=
      (hc n).sub hb
    have ha : AEStronglyMeasurable (fun z : E => |c n z - b z|) volume := by
      simpa only [Real.norm_eq_abs] using hd.norm
    have hl : AEStronglyMeasurable ell volume := continuous_ell.aestronglyMeasurable
    have hv : AEStronglyMeasurable (fun z : E => ‖z‖⁻¹) volume :=
      measurable_norm.inv.aestronglyMeasurable
    exact (ha.mul hl).mul hv
  have hdom (n : ℕ) : ∀ᵐ z : E ∂volume, ‖F n z‖ ≤ (2 * C) * D z := by
    exact Eventually.of_forall fun z => by
      have hd : |c n z - b z| ≤ (2 * C) * (1 + ‖z‖) ^ (-m) := calc
        |c n z - b z| ≤ |c n z| + |b z| := abs_sub _ _
        _ ≤ C * (1 + ‖z‖) ^ (-m) + C * (1 + ‖z‖) ^ (-m) :=
          add_le_add (hcdecay n z) (hbdecay z)
        _ = _ := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (hFpos n z)]
      simpa only [F, D, mul_assoc] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hd (he z))
          (inv_nonneg.mpr (norm_nonneg z))
  have hpoint (z : E) : Tendsto (fun n => F n z) atTop (𝓝 0) := by
    have hd : Tendsto (fun n => c n z - b z) atTop (𝓝 (0 : ℝ)) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      have hR : 0 < ‖z‖ + 1 := by positivity
      filter_upwards [hlocal (‖z‖ + 1) (η / 2) hR (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero]
      exact (hn z (by linarith)).trans_lt (by linarith)
    have ha : Tendsto (fun n => |c n z - b z|) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Real.norm_eq_abs, abs_zero] using hd.norm
    simpa only [F, zero_mul] using (ha.mul_const (ell z)).mul_const (‖z‖⁻¹)
  have hD : Integrable D := integrable_gradient_envelope m hm
  have hmajor : Integrable (fun z => (2 * C) * D z) :=
    hD.const_mul (2 * C)
  have hlim : Tendsto (fun n => ∫ z : E, F n z) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (fun z => (2 * C) * D z)
        hFmeas hmajor hdom (Eventually.of_forall hpoint))
  intro ε hε
  have hδ : 0 < ε / (1 + |k|) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / (1 + |k|)) hδ] with n hn
  intro A f hA hf hfbound
  have hproduct (a : E → ℝ) (ha : ∀ z, |a z| ≤ C * (1 + ‖z‖) ^ (-m)) :
      ∀ᵐ z : E ∂volume, |a z * f z| ≤ (C * A) * (1 + ‖z‖) ^ (-m) * ell z :=
    Eventually.of_forall fun z => by
      rw [abs_mul]
      calc
        |a z| * |f z| ≤ (C * (1 + ‖z‖) ^ (-m)) * (A * ell z) :=
          mul_le_mul (ha z) (hfbound z) (abs_nonneg _)
            (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
        _ = _ := by ring
  let u : E → E := fun z => ((c n z * f z) * (‖z‖ ^ 2)⁻¹) • z
  let v : E → E := fun z => ((b z * f z) * (‖z‖ ^ 2)⁻¹) • z
  have hu : Integrable u :=
    integrable_bridgeGradient m (C * A) hm (mul_nonneg hC hA) _
      ((hc n).mul hf) (hproduct (c n) (hcdecay n))
  have hv : Integrable v :=
    integrable_bridgeGradient m (C * A) hm (mul_nonneg hC hA) _
      (hb.mul hf) (hproduct b hbdecay)
  have hFn : Integrable (F n) := hmajor.mono' (hFmeas n) (hdom n)
  have herr : (∫ z : E, ‖u z - v z‖) ≤ ∫ z : E, A * F n z := by
    apply integral_mono_ae (hu.sub hv).norm (hFn.const_mul A)
    exact Eventually.of_forall fun z => by
      change ‖u z - v z‖ ≤ A * F n z
      have hz : u z - v z = (((c n z - b z) * f z) * (‖z‖ ^ 2)⁻¹) • z := by
        simp only [u, v, sub_mul, sub_smul]
      rw [hz, norm_bridgeGradient_integrand, abs_mul]
      calc
        |c n z - b z| * |f z| * ‖z‖⁻¹ ≤
            |c n z - b z| * (A * ell z) * ‖z‖⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hfbound z) (abs_nonneg _))
            (inv_nonneg.mpr (norm_nonneg z))
        _ = A * F n z := by unfold F; ring
  rw [integral_const_mul] at herr
  let I : ℝ := ∫ z : E, F n z
  have hI : 0 ≤ I := integral_nonneg (hFpos n)
  have hsmall : I ≤ ε / (1 + |k|) := by
    change dist I 0 < ε / (1 + |k|) at hn
    have hs : I < ε / (1 + |k|) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hI] using hn
    exact hs.le
  have hkI : |k| * I ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + |k|)).mp hsmall
    nlinarith
  have hrewrite :
      bridgeGradient (fun z => c n z * f z) -
          bridgeGradient (fun z => b z * f z) =
        k • (∫ z : E, u z - v z) := by
    rw [integral_sub hu hv, smul_sub]
    rfl
  rw [hrewrite, norm_smul, Real.norm_eq_abs]
  calc
    |k| * ‖∫ z : E, u z - v z‖ ≤ |k| * (A * I) :=
      mul_le_mul_of_nonneg_left
        ((norm_integral_le_integral_norm _).trans herr) (abs_nonneg k)
    _ = (|k| * I) * A := by ring
    _ ≤ ε * A := mul_le_mul_of_nonneg_right hkI hA

end PlanarArxiv.LogInverse
