import DiskEndpointInnerLimitSources
import DiskEndpointInnerInputsBound
import EndpointRadialSmallMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology ENNReal
namespace DiskEndpointInner

/-- Fatou's inequality applied to the actual finite-exponent sources.
Only the original source integrals are bounded; the target mass bound is
derived, including when the limit parameter vanishes. -/
theorem limit_massB_le_two (p q τ : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hτ : ∀n,0 ≤ τ n) {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto τ atTop (𝓝 σ))
    (a : ∀n,PowerSolution (p n) (q n) (τ n)) (b : EndpointRadial.Solution σ)
    (hi : ∀n,IntegrableOn (fun r => r*(τ n*powerSource (q n) ((a n).z r))) (Ioi 0))
    (hB : ∀B>2,∀ᶠn in atTop,(∫r in Ioi 0,r*(τ n*powerSource (q n) ((a n).z r))) < B) :
    EndpointRadial.massB b ≤ 2 := by
  let f := fun n r => ENNReal.ofReal (r*(τ n*powerSource (q n) ((a n).z r)))
  have hf : ∀n,AEMeasurable (f n) (volume.restrict (Ioi 0)) := by
    intro n
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hi n).aemeasurable
  have hpoint : ∀ᵐr ∂volume.restrict (Ioi 0),
      liminf (fun n => f n r) atTop = ENNReal.ofReal (r*(σ*Real.exp (b.z r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((joint_source_tendsto p q τ hp hq hτ hσ ht a b hr.le).2.const_mul r)).liminf_eq
  have hfatou : EndpointRadial.massB b ≤
      liminf (fun n => ∫⁻r in Ioi 0,f n r) atTop := by
    calc
      EndpointRadial.massB b = ∫⁻r in Ioi 0,liminf (fun n => f n r) atTop :=
        lintegral_congr_ae (hpoint.mono fun _ hr => hr.symm)
      _ ≤ _ := lintegral_liminf_le' hf
  have hidentity (n : ℕ) : (∫⁻r in Ioi 0,f n r) =
      ENNReal.ofReal (∫r in Ioi 0,r*(τ n*powerSource (q n) ((a n).z r))) := by
    apply (ofReal_integral_eq_lintegral_ofReal (hi n) _).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg hr.le (mul_nonneg (hτ n) (powerSource_nonneg _ _))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεr : 0 < (ε:ℝ) := by exact_mod_cast hε
  have hevent : ∀ᶠn in atTop,(∫⁻r in Ioi 0,f n r) ≤ (2:ℝ≥0∞)+ε := by
    filter_upwards [hB (2+(ε:ℝ)) (by linarith)] with n hn
    rw [hidentity]
    have hh := ENNReal.ofReal_le_ofReal hn.le
    simpa only [ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 2) ε.coe_nonneg,
      ENNReal.ofReal_ofNat,ENNReal.ofReal_coe_nnreal] using hh
  exact hfatou.trans (liminf_le_of_frequently_le' hevent.frequently)

/-- The Gaussian endpoint also has an infinite companion mass. -/
theorem zero_companion_mass_infinite (b : EndpointRadial.Solution 0) :
    extendedRadialMass b.w = ⊤ := by
  by_contra hn
  have hi := (extended_radial_mass_ne_top_iff b.equation_w.continuous).mp hn
  let I := ∫r in Ioi 0,r*Real.exp (b.w r)
  let R := 2*(|I|+1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hb := (radial_mass_bounded (Real.continuous_exp.comp_continuousOn b.equation_w.continuous)
    (fun r _ => (Real.exp_pos _).le) hi hR).2
  have hval : radialMass (fun r => Real.exp (b.w r)) R = R^2/2 := by
    change (∫r in 0..R,r*Real.exp (b.w r)) = R^2/2
    calc
      _ = ∫r in 0..R,r := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hR] at hr
        change r*Real.exp (b.w r) = r
        rw [(EndpointRadial.solution_zero b r hr.1).2,Real.exp_zero,mul_one]
      _ = _ := by rw [integral_id]; ring
  change radialMass (fun r => Real.exp (b.w r)) R ≤ I at hb
  rw [hval] at hb
  change R^2/2 ≤ I at hb
  dsimp only [R] at hb
  nlinarith [abs_nonneg I,le_abs_self I,sq_nonneg |I|]

theorem companion_mass_infinite_of_massB_le_two {σ : ℝ}
    (b : EndpointRadial.Solution σ) (hσ : 0 ≤ σ) (hB : EndpointRadial.massB b ≤ 2) :
    extendedRadialMass b.w = ⊤ := by
  rcases hσ.eq_or_lt with he | hp
  · subst σ
    exact zero_companion_mass_infinite b
  · exact b.companion_mass_infinite hp hB

/-- A positive radius with genuinely large limiting flux, enlarged to at
least one so the finite-power tail estimate can use the very same radius. -/
theorem exists_large_companion_flux {σ : ℝ}
    (b : EndpointRadial.Solution σ) (hσ : 0 ≤ σ) (hB : EndpointRadial.massB b ≤ 2) :
    ∃R:ℝ,1 ≤ R ∧ 4 < radialMass (fun r => Real.exp (b.w r)) R := by
  have hc := Real.continuous_exp.comp_continuousOn b.equation_w.continuous
  have hnot : ¬IntegrableOn (fun r => r*Real.exp (b.w r)) (Ioi 0) := by
    intro hi
    exact ((extended_radial_mass_ne_top_iff b.equation_w.continuous).mpr hi)
      (companion_mass_infinite_of_massB_le_two b hσ hB)
  obtain ⟨R,hR,hflux⟩ := radial_mass_unbounded hc (fun r _ => (Real.exp_pos _).le) hnot 4
  refine ⟨max R 1,le_max_right _ _,hflux.trans_le ?_⟩
  apply intervalIntegral.integral_mono_interval le_rfl hR.le (le_max_left R 1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg hr.1.le (Real.exp_pos _).le
  · exact ((continuousOn_id.mul hc).mono (fun _ hr => hr.1)).intervalIntegrable_of_Icc (by positivity)

/-- The canonical disk family supplies all integrability and mass bounds
in the preceding generic Fatou lemma internally. -/
theorem actual_limit_massB_le_two (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto (fun n => centralTau (z n)) atTop (𝓝 σ))
    (b : EndpointRadial.Solution σ) : EndpointRadial.massB b ≤ 2 := by
  apply limit_massB_le_two _ _ _ hp hq (fun n => (centralTau_pos (z n)).le) hσ ht
    (fun n => actualNormalizedSolution (z n)) b
  · intro n
    change Integrable (fun r => r*(centralTau (z n)*powerSource (exponentQ (z n)) (centralZ (z n) r)))
      (volume.restrict (Ioi 0))
    have he : (fun r => r*(centralTau (z n)*powerSource (exponentQ (z n)) (centralZ (z n) r))) =
        (fun r => centralTau (z n)*(r*powerSource (exponentQ (z n)) (centralZ (z n) r))) := by funext r; ring
    rw [he]
    exact (actual_central_source_integrable (z n)).1.const_mul (centralTau (z n))
  · intro B hB
    filter_upwards [actual_central_second_mass_eventually_lt z hp hq hr hB] with n hn
    change (∫r in Ioi 0,r*(centralTau (z n)*powerSource (exponentQ (z n)) (centralZ (z n) r))) < B
    rw [show (fun r => r*(centralTau (z n)*powerSource (exponentQ (z n)) (centralZ (z n) r))) =
      (fun r => centralTau (z n)*(r*powerSource (exponentQ (z n)) (centralZ (z n) r))) by funext r; ring,
      integral_const_mul]
    exact hn

/-- A single fixed radius transfers the limiting infinite companion mass
to a strict integrability-producing flux of the finite equations. -/
theorem eventually_large_flux_of_massB_le_two (p q τ : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hτ : ∀n,0 ≤ τ n) {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto τ atTop (𝓝 σ))
    (a : ∀n,PowerSolution (p n) (q n) (τ n)) (b : EndpointRadial.Solution σ)
    (hB : EndpointRadial.massB b ≤ 2) :
    ∃R:ℝ,1 ≤ R ∧ 4 < radialMass (fun r => Real.exp (b.w r)) R ∧
      ∀ᶠn in atTop,3 ≤ -R*(a n).dz R := by
  obtain ⟨R,hR,hflux⟩ := exists_large_companion_flux b hσ hB
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hlim := (joint_radial_sources_tendsto p q τ hp hq hτ hσ ht a b hR0).1
  refine ⟨R,hR,hflux,?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds (by linarith :
    (3:ℝ) < radialMass (fun r => Real.exp (b.w r)) R))] with n hn
  have heq : RegularEquation (fun r => -(a n).z r) (fun r => -(a n).dz r)
      (fun r => powerSource (p n) ((a n).w r)) := by
    simpa only [neg_neg] using (a n).equation_z.neg
  have hh := heq.flux hR0
  change R*(-(a n).dz R) = radialMass (fun r => powerSource (p n) ((a n).w r)) R at hh
  nlinarith

theorem actual_limit_mass_and_large_flux (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {σ : ℝ} (hσ : 0 ≤ σ) (ht : Tendsto (fun n => centralTau (z n)) atTop (𝓝 σ))
    (b : EndpointRadial.Solution σ) :
    EndpointRadial.massB b ≤ 2 ∧ extendedRadialMass b.w = ⊤ ∧
    ∃R:ℝ,1 ≤ R ∧ 4 < radialMass (fun r => Real.exp (b.w r)) R ∧
      ∀ᶠn in atTop,3 ≤ -R*(actualNormalizedSolution (z n)).dz R := by
  have hB := actual_limit_massB_le_two z hp hq hr hσ ht b
  exact ⟨hB,companion_mass_infinite_of_massB_le_two b hσ hB,
    eventually_large_flux_of_massB_le_two _ _ _ hp hq
      (fun n => (centralTau_pos (z n)).le) hσ ht
      (fun n => actualNormalizedSolution (z n)) b hB⟩

end DiskEndpointInner
