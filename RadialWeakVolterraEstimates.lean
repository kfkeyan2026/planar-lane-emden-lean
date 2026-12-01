import RadialVolterraFarField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

/-- A vector-valued Volterra solution has a global logarithmic bound whenever
the coefficient's logarithmic kernel and the forcing weight are integrable.
No growth conclusion is supplied as a premise. -/
theorem weak_volterra_log_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z f : ℝ → E} {b g : ℝ → ℝ}
    (hz : ContinuousOn z (Ici 0)) (hf : LocallyIntegrableOn f (Ici 0))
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
    have hfI : IntervalIntegrable f volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact (hf.integrableOn_compact_subset (fun t (ht : t ∈ Icc 0 R) => ht.1)
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hnormI : IntervalIntegrable (fun t => (t*Real.log (R/t))*‖f t‖) volume 0 R :=
      hfI.norm.continuousOn_mul hkernel.continuousOn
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

/-- The actual source has an integrable logarithmic moment, as a consequence
of the established growth bound and the coefficient/forcing majorants. -/
theorem weak_weighted_source_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z f : ℝ → E} {b g : ℝ → ℝ} {D : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hb0 : ∀ t ≥ 0, 0 ≤ b t)
    (hg : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0))
    (hk : IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*b t) (Ioi 0))
    (hsource : ∀ t > 0, ‖f t‖ ≤ b t*‖z t‖+g t)
    (hgrowth : ∀ t ≥ 0, ‖z t‖ ≤ D*radialLogWeight t) :
    IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0) ∧
    (∫ t in Ioi 0, radialSourceWeight t*‖f t‖) ≤
      D*(∫ t in Ioi 0, radialSourceWeight t*radialLogWeight t*b t)+
        ∫ t in Ioi 0, radialSourceWeight t*g t := by
  have hdom : IntegrableOn (fun t => D*(radialSourceWeight t*radialLogWeight t*b t)+
      radialSourceWeight t*g t) (Ioi 0) := (hk.const_mul D).add hg
  have hpoint (t : ℝ) (ht : 0 < t) : radialSourceWeight t*‖f t‖ ≤
      D*(radialSourceWeight t*radialLogWeight t*b t)+radialSourceWeight t*g t := by
    have h1 := hsource t ht
    have h2 := mul_le_mul_of_nonneg_left (hgrowth t ht.le) (hb0 t ht.le)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 (g t)))
      (radialSourceWeight_nonneg ht.le)
    nlinarith only [h3]
  have hfi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0) := by
    apply hdom.mono' (radialSourceWeight_continuous.measurable.aestronglyMeasurable.mul hf.norm)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖radialSourceWeight t*‖f t‖‖ ≤ D*(radialSourceWeight t*radialLogWeight t*b t)+radialSourceWeight t*g t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (radialSourceWeight_nonneg (le_of_lt ht)) (norm_nonneg _))]
    exact hpoint t ht
  refine ⟨hfi,?_⟩
  have hi := integral_mono_ae hfi hdom (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hpoint t ht)
  rw [integral_add (hk.const_mul D) hg,integral_const_mul] at hi
  exact hi

theorem weak_radial_flux_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f d : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0))
    (hflux : ∀ r ≥ 0, r • d r = ∫ t in 0..r, t • f t)
    {r : ℝ} (hr : 0 ≤ r) :
    r*‖d r‖ ≤ ∫ t in Ioi 0, radialSourceWeight t*‖f t‖ := by
  have hreal : r*‖d r‖=‖∫ t in 0..r,t • f t‖ := by
    rw [←hflux r hr,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  rw [hreal]
  apply (intervalIntegral.norm_integral_le_integral_norm hr).trans
  have h1 : IntervalIntegrable (fun t => ‖t • f t‖) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
    have hn : IntegrableOn (fun t => ‖t • f t‖) (Ioi 0) :=
      (radial_source_moments_integrable hf hi).1.norm
    exact hn.mono_set (fun t ht => ht.1)
  have h2 : IntervalIntegrable (fun t => radialSourceWeight t*‖f t‖) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
    exact hi.mono_set (fun t ht => ht.1)
  calc
    _ ≤ ∫ t in 0..r,radialSourceWeight t*‖f t‖ := by
      apply intervalIntegral.integral_mono_on hr h1 h2
      intro t ht
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_right radialSourceWeight_ge_self (norm_nonneg _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hr]
      exact setIntegral_mono_set hi (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (radialSourceWeight_nonneg (le_of_lt ht)) (norm_nonneg _))
        (Filter.Eventually.of_forall (fun t ht => ht.1))

/-- The full logarithmic norm estimate, for actual Volterra and flux
identities. The coefficient constant is explicit and independent of the solution. -/
theorem weak_volterra_log_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z f : ℝ → E} {b g : ℝ → ℝ}
    (hz : ContinuousOn z (Ici 0)) (hf : LocallyIntegrableOn f (Ici 0))
    (hb : ContinuousOn b (Ici 0)) (hb0 : ∀ t ≥ 0, 0 ≤ b t) (hg0 : ∀ t > 0, 0 ≤ g t)
    (hg : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0))
    (hk : IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*b t) (Ioi 0))
    (hsource : ∀ t > 0, ‖f t‖ ≤ b t*‖z t‖+g t)
    (hvolterra : ∀ r > 0, z r=z 0+∫ t in 0..r, (t*Real.log (r/t)) • f t)
    (hflux : ∀ r ≥ 0, r • deriv z r=∫ t in 0..r,t • f t) :
    let K := ∫ t in Ioi 0, radialSourceWeight t*radialLogWeight t*b t
    radialLogNorm z ≤ (Real.exp K*(1+K)+1)*
      (‖z 0‖+∫ t in Ioi 0,radialSourceWeight t*g t) := by
  let K := ∫ t in Ioi 0, radialSourceWeight t*radialLogWeight t*b t
  let H := ∫ t in Ioi 0,radialSourceWeight t*g t
  let C := ‖z 0‖+H
  have hval (r : ℝ) (hr : 0 ≤ r) : ‖z r‖/radialLogWeight r ≤ C*Real.exp K :=
    weak_volterra_log_bound hz hf hb hb0 hg0 hg hk hsource hvolterra hr
  have hgrowth (t : ℝ) (ht : 0 ≤ t) : ‖z t‖ ≤ (C*Real.exp K)*radialLogWeight t :=
    (div_le_iff₀ (radialLogWeight_pos ht)).mp (hval t ht)
  have hfm := (hf.mono_set Ioi_subset_Ici_self).aestronglyMeasurable
  have hsf := weak_weighted_source_bound hfm hb0 hg hk hsource hgrowth
  have hd (r : ℝ) (hr : 0 ≤ r) : r*‖deriv z r‖ ≤ C*Real.exp K*K+H :=
    (weak_radial_flux_norm_bound hfm hsf.1 hflux hr).trans hsf.2
  have hvSup : sSup ((fun r => ‖z r‖/radialLogWeight r) '' Ici 0) ≤ C*Real.exp K := by
    apply csSup_le (Set.Nonempty.image _ (nonempty_Ici))
    rintro _ ⟨r,hr,rfl⟩
    exact hval r hr
  have hdSup : sSup ((fun r => r*‖deriv z r‖) '' Ici 0) ≤ C*Real.exp K*K+H := by
    apply csSup_le (Set.Nonempty.image _ (nonempty_Ici))
    rintro _ ⟨r,hr,rfl⟩
    exact hd r hr
  have hHC : H ≤ C := le_add_of_nonneg_left (norm_nonneg _)
  change sSup ((fun r => ‖z r‖/radialLogWeight r) '' Ici 0)+
    sSup ((fun r => r*‖deriv z r‖) '' Ici 0) ≤ (Real.exp K*(1+K)+1)*C
  nlinarith only [hvSup,hdSup,hHC]

end PlanarRadial

#print axioms PlanarRadial.weak_volterra_log_bound
#print axioms PlanarRadial.weak_weighted_source_bound
#print axioms PlanarRadial.weak_radial_flux_norm_bound
#print axioms PlanarRadial.weak_volterra_log_norm_bound
