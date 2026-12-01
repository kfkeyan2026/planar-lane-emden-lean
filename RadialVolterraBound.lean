import RadialIntegralGronwall

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

noncomputable def radialSourceWeight (t : ℝ) := t+|t*Real.log t|

lemma radialSourceWeight_eq {t : ℝ} (ht : 0 ≤ t) :
    radialSourceWeight t = t*(1+|Real.log t|) := by
  simp only [radialSourceWeight,abs_mul,abs_of_nonneg ht]
  ring

lemma radialSourceWeight_continuous : Continuous radialSourceWeight :=
  continuous_id.add Real.continuous_mul_log.abs

lemma radialSourceWeight_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ radialSourceWeight t := by
  rw [radialSourceWeight_eq ht]
  positivity

lemma radial_log_kernel_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (fun t : ℝ => t*Real.log (r/t)) := by
  have h : (fun t : ℝ => t*Real.log (r/t)) =
      (fun t => t*Real.log r-t*Real.log t) := by
    ext t
    by_cases ht : t=0
    · simp [ht]
    · rw [Real.log_div hr.ne' ht]
      ring
  rw [h]
  exact (continuous_id.mul continuous_const).sub Real.continuous_mul_log

lemma radialLogWeight_continuousOn : ContinuousOn radialLogWeight (Ici 0) := by
  apply continuousOn_const.add
  exact (continuousOn_const.add continuousOn_id).log (fun t ht => by
    change 0 ≤ t at ht
    dsimp
    linarith)

/-- A vector-valued Volterra solution has a global logarithmic bound whenever
the coefficient's logarithmic kernel and the forcing weight are integrable.
No growth conclusion is supplied as a premise. -/
theorem volterra_log_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z f : ℝ → E} {b g : ℝ → ℝ}
    (hz : ContinuousOn z (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hb : ContinuousOn b (Ici 0)) (hb0 : ∀ t ≥ 0, 0 ≤ b t) (hg0 : ∀ t > 0, 0 ≤ g t)
    (hg : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0))
    (hk : IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*b t) (Ioi 0))
    (hsource : ∀ t > 0, ‖f t‖ ≤ b t*‖z t‖+g t)
    (hvolterra : ∀ r > 0, z r=z 0+∫ t in 0..r, (t*Real.log (r/t)) • f t)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖z r‖/radialLogWeight r ≤
      (‖z 0‖+∫ t in Ioi 0, radialSourceWeight t*g t)*
        Real.exp (∫ t in Ioi 0, radialSourceWeight t*radialLogWeight t*b t) := by
  let u : ℝ → ℝ := fun t => ‖z t‖/radialLogWeight t
  let k : ℝ → ℝ := fun t => radialSourceWeight t*radialLogWeight t*b t
  let H : ℝ := ∫ t in Ioi 0, radialSourceWeight t*g t
  let C : ℝ := ‖z 0‖+H
  have hH0 : 0 ≤ H := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (radialSourceWeight_nonneg (le_of_lt ht)) (hg0 t ht))
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) hH0
  have hu : ContinuousOn u (Ici 0) :=
    hz.norm.div radialLogWeight_continuousOn (fun t ht => (radialLogWeight_pos ht).ne')
  have hkc : ContinuousOn k (Ici 0) :=
    (radialSourceWeight_continuous.continuousOn.mul radialLogWeight_continuousOn).mul hb
  have hk0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ k t :=
    mul_nonneg (mul_nonneg (radialSourceWeight_nonneg ht) (radialLogWeight_pos ht).le) (hb0 t ht)
  have hineq (R : ℝ) (hR : 0 ≤ R) : u R ≤ C+∫ t in 0..R, k t*u t := by
    by_cases hR0 : R=0
    · subst R
      simp only [intervalIntegral.integral_same,add_zero]
      exact (div_le_self (norm_nonneg _) (radialLogWeight_ge_one le_rfl)).trans
        (le_add_of_nonneg_right hH0)
    have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hgI : IntervalIntegrable (fun t => radialSourceWeight t*g t) volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact hg.mono_set (fun t ht => ht.1)
    have hkuI : IntervalIntegrable (fun t => k t*u t) volume 0 R :=
      ((hkc.mul hu).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hR
    have hkernel := radial_log_kernel_continuous hRp
    have hnormI : IntervalIntegrable (fun t => (t*Real.log (R/t))*‖f t‖) volume 0 R :=
      ((hkernel.continuousOn.mul hf.norm).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hR
    have hnorm : ‖z R‖ ≤ ‖z 0‖+∫ t in 0..R, (t*Real.log (R/t))*‖f t‖ := by
      rw [hvolterra R hRp]
      apply (norm_add_le _ _).trans
      apply add_le_add_right
      apply (intervalIntegral.norm_integral_le_integral_norm hR).trans_eq
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hR] at ht
      change ‖(t*Real.log (R/t)) • f t‖ = (t*Real.log (R/t))*‖f t‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (radial_log_kernel_bound hRp ht).1]
    have hpoint : ∀ t ∈ Icc 0 R,
        ((t*Real.log (R/t))*‖f t‖)/radialLogWeight R ≤ k t*u t+radialSourceWeight t*g t := by
      intro t ht
      by_cases ht0 : t=0
      · subst t
        simp [k,radialSourceWeight]
      have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hwt : 0 ≤ radialSourceWeight t := radialSourceWeight_nonneg ht.1
      have hker : (t*Real.log (R/t))/radialLogWeight R ≤ radialSourceWeight t := by
        simpa only [radialSourceWeight_eq ht.1] using (radial_log_kernel_bound hRp ht).2
      have h1 := mul_le_mul_of_nonneg_right hker (norm_nonneg (f t))
      have h2 := mul_le_mul_of_nonneg_left (hsource t htp) hwt
      have he : k t*u t = radialSourceWeight t*b t*‖z t‖ := by
        dsimp [k,u]
        field_simp [(radialLogWeight_pos ht.1).ne']
      rw [he]
      calc
        _ = ((t*Real.log (R/t))/radialLogWeight R)*‖f t‖ := by ring
        _ ≤ radialSourceWeight t*(b t*‖z t‖+g t) := h1.trans h2
        _ = _ := by ring
    have hint := intervalIntegral.integral_mono_on hR (hnormI.div_const _) (hkuI.add hgI) hpoint
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add hkuI hgI] at hint
    have hHbound : (∫ t in 0..R, radialSourceWeight t*g t) ≤ H := by
      rw [intervalIntegral.integral_of_le hR]
      exact setIntegral_mono_set hg (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (radialSourceWeight_nonneg (le_of_lt ht)) (hg0 t ht))
        (Filter.Eventually.of_forall (fun t ht => ht.1))
    have hnormdiv := div_le_div_of_nonneg_right hnorm (radialLogWeight_pos hR).le
    have hzero := div_le_self (norm_nonneg (z 0)) (radialLogWeight_ge_one hR)
    dsimp [u,C]
    rw [add_div] at hnormdiv
    linarith
  have hfin := integral_gronwall hr (hu.mono (fun t ht => ht.1))
    (hkc.mono (fun t ht => ht.1)) (fun t ht => hk0 t ht.1) (fun t ht => hineq t ht.1)
  have hKbound : (∫ t in 0..r, k t) ≤ ∫ t in Ioi 0, k t := by
    rw [intervalIntegral.integral_of_le hr]
    exact setIntegral_mono_set hk (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hk0 t (le_of_lt ht)) (Filter.Eventually.of_forall (fun t ht => ht.1))
  exact hfin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKbound) hC)

end PlanarRadial

#print axioms PlanarRadial.volterra_log_bound
