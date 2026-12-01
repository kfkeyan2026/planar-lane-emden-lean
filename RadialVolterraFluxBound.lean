import RadialCoefficientMajorant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

lemma radialSourceWeight_ge_self {t : ℝ} : t ≤ radialSourceWeight t :=
  le_add_of_nonneg_right (abs_nonneg _)

/-- The actual source has an integrable logarithmic moment, as a consequence
of the established growth bound and the coefficient/forcing majorants. -/
theorem weighted_source_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z f : ℝ → E} {b g : ℝ → ℝ} {D : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hb0 : ∀ t ≥ 0, 0 ≤ b t)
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
    apply hdom.mono' (((radialSourceWeight_continuous.continuousOn.mul hf.norm).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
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

theorem radial_flux_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f d : ℝ → E} (hf : ContinuousOn f (Ici 0))
    (hi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0))
    (hflux : ∀ r ≥ 0, r • d r = ∫ t in 0..r, t • f t)
    {r : ℝ} (hr : 0 ≤ r) :
    r*‖d r‖ ≤ ∫ t in Ioi 0, radialSourceWeight t*‖f t‖ := by
  have hreal : r*‖d r‖=‖∫ t in 0..r,t • f t‖ := by
    rw [←hflux r hr,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  rw [hreal]
  apply (intervalIntegral.norm_integral_le_integral_norm hr).trans
  have h1 : IntervalIntegrable (fun t => ‖t • f t‖) volume 0 r :=
    ((continuousOn_id.smul hf).norm.mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hr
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

noncomputable def radialLogNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℝ → E) : ℝ :=
  sSup ((fun r => ‖z r‖/radialLogWeight r) '' Ici 0)+
    sSup ((fun r => r*‖deriv z r‖) '' Ici 0)

/-- The full logarithmic norm estimate, for actual Volterra and flux
identities. The coefficient constant is explicit and independent of the solution. -/
theorem volterra_log_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {z f : ℝ → E} {b g : ℝ → ℝ}
    (hz : ContinuousOn z (Ici 0)) (hf : ContinuousOn f (Ici 0))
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
    volterra_log_bound hz hf hb hb0 hg0 hg hk hsource hvolterra hr
  have hgrowth (t : ℝ) (ht : 0 ≤ t) : ‖z t‖ ≤ (C*Real.exp K)*radialLogWeight t :=
    (div_le_iff₀ (radialLogWeight_pos ht)).mp (hval t ht)
  have hsf := weighted_source_bound hf hb0 hg hk hsource hgrowth
  have hd (r : ℝ) (hr : 0 ≤ r) : r*‖deriv z r‖ ≤ C*Real.exp K*K+H :=
    (radial_flux_norm_bound hf hsf.1 hflux hr).trans hsf.2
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

#print axioms PlanarRadial.weighted_source_bound
#print axioms PlanarRadial.radial_flux_norm_bound
#print axioms PlanarRadial.volterra_log_norm_bound
