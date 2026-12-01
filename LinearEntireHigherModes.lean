import LinearEntireTranslationEnds
import LinearEntireRatioMaximum
import LinearEntireModeContact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

/-- Actual radial ODE of a nonzero angular Fourier frequency, with ordinary
derivatives. Fourier projection into this structure is a separate obligation. -/
structure EntireAngularMode {s : ℝ} (sol : Solution s) (lam : ℝ)
    (phi psi : ℝ → ℝ) : Prop where
  smooth_phi : ∀ r > 0, ContDiffAt ℝ 2 phi r
  smooth_psi : ∀ r > 0, ContDiffAt ℝ 2 psi r
  equation_phi : ∀ r > 0, deriv (deriv phi) r =
    -Real.exp (sol.v r) * psi r - deriv phi r / r + lam * phi r / r ^ 2
  equation_psi : ∀ r > 0, deriv (deriv psi) r =
    -Real.exp (sol.u r) * phi r - deriv psi r / r + lam * psi r / r ^ 2

theorem EntireAngularMode.neg {s lam : ℝ} {sol : Solution s} {phi psi : ℝ → ℝ}
    (h : EntireAngularMode sol lam phi psi) : EntireAngularMode sol lam (-phi) (-psi) where
  smooth_phi := fun r hr => (h.smooth_phi r hr).neg
  smooth_psi := fun r hr => (h.smooth_psi r hr).neg
  equation_phi := by
    intro r hr
    rw [show deriv (-phi) = -(deriv phi) from funext (fun _ => deriv.neg)]
    rw [deriv.neg, h.equation_phi r hr]
    simp only [Pi.neg_apply]
    ring
  equation_psi := by
    intro r hr
    rw [show deriv (-psi) = -(deriv psi) from funext (fun _ => deriv.neg)]
    rw [deriv.neg, h.equation_psi r hr]
    simp only [Pi.neg_apply]
    ring

/-- No positive component survives for a higher angular mode whose genuine
ground-state ratios vanish at both ends. The maximum is constructed internally. -/
theorem higher_angular_mode_nonpositive {s lam : ℝ} (sol : Solution s)
    {phi psi : ℝ → ℝ} (h : EntireAngularMode sol lam phi psi) (hlam : 1 < lam)
    (hu0 : Tendsto (fun r => phi r / entireTranslationU sol r) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hv0 : Tendsto (fun r => psi r / entireTranslationV sol r) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (huI : Tendsto (fun r => phi r / entireTranslationU sol r) atTop (𝓝 0))
    (hvI : Tendsto (fun r => psi r / entireTranslationV sol r) atTop (𝓝 0)) :
    ∀ r > 0, phi r ≤ 0 ∧ psi r ≤ 0 := by
  let f : ℝ → ℝ := fun r => max (phi r / entireTranslationU sol r)
    (psi r / entireTranslationV sol r)
  have hpos (r : ℝ) (hr : 0 < r) := (entire_translation_actual_positive sol hr).2.2
  have hcp : ContinuousOn phi (Ioi 0) :=
    fun r hr => (h.smooth_phi r hr).continuousAt.continuousWithinAt
  have hcq : ContinuousOn psi (Ioi 0) :=
    fun r hr => (h.smooth_psi r hr).continuousAt.continuousWithinAt
  have hcf : ContinuousOn f (Ioi 0) := by
    apply ContinuousOn.sup
    · exact hcp.div
        (fun r hr => ((entire_translation_contDiffAt sol 0 hr).1).continuousAt.continuousWithinAt)
        (fun r hr => (hpos r hr).1.ne')
    · exact hcq.div
        (fun r hr => ((entire_translation_contDiffAt sol 0 hr).2).continuousAt.continuousWithinAt)
        (fun r hr => (hpos r hr).2.ne')
  have hf0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [max_self] using hu0.max hv0
  have hfI : Tendsto f atTop (𝓝 0) := by
    simpa only [max_self] using huI.max hvI
  have hnonpos : ∀ r > 0, f r ≤ 0 := by
    intro x hx
    by_contra hn
    obtain ⟨r, hr, hc, hm⟩ := positive_halfline_maximum hcf hf0 hfI hx (lt_of_not_ge hn)
    let c := f r
    have hU (t : ℝ) (ht : 0 < t) : phi t ≤ c * entireTranslationU sol t :=
      (div_le_iff₀ (hpos t ht).1).mp ((le_max_left _ _).trans (hm t ht))
    have hV (t : ℝ) (ht : 0 < t) : psi t ≤ c * entireTranslationV sol t :=
      (div_le_iff₀ (hpos t ht).2).mp ((le_max_right _ _).trans (hm t ht))
    rcases le_total (phi r / entireTranslationU sol r) (psi r / entireTranslationV sol r) with hle | hle
    · have he : psi r = c * entireTranslationV sol r := by
        apply (div_eq_iff (hpos r hr).2.ne').mp
        exact (max_eq_right hle).symm
      have hmV : IsLocalMax (fun t => psi t-c*entireTranslationV sol t) r := by
        filter_upwards [Ioi_mem_nhds hr] with t ht
        rw [he, sub_self]
        exact sub_nonpos.mpr (hV t ht)
      exact higher_mode_no_positive_contact hr hc (hpos r hr).2 (Real.exp_pos _).le hlam
        (h.smooth_psi r hr) (entire_translation_contDiffAt sol 2 hr).2
        (h.equation_psi r hr) (entire_translation_mode_one sol hr).2.2.2.deriv
        he (hU r hr) hmV
    · have he : phi r = c * entireTranslationU sol r := by
        apply (div_eq_iff (hpos r hr).1.ne').mp
        exact (max_eq_left hle).symm
      have hmU : IsLocalMax (fun t => phi t-c*entireTranslationU sol t) r := by
        filter_upwards [Ioi_mem_nhds hr] with t ht
        rw [he, sub_self]
        exact sub_nonpos.mpr (hU t ht)
      exact higher_mode_no_positive_contact hr hc (hpos r hr).1 (Real.exp_pos _).le hlam
        (h.smooth_phi r hr) (entire_translation_contDiffAt sol 2 hr).1
        (h.equation_phi r hr) (entire_translation_mode_one sol hr).2.2.1.deriv
        he (hV r hr) hmU
  intro r hr
  constructor
  · have hh := (div_le_iff₀ (hpos r hr).1).mp ((le_max_left _ _).trans (hnonpos r hr))
    simpa only [zero_mul] using hh
  · have hh := (div_le_iff₀ (hpos r hr).2).mp ((le_max_right _ _).trans (hnonpos r hr))
    simpa only [zero_mul] using hh

theorem higher_angular_mode_vanishes {s lam : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) {phi psi : ℝ → ℝ}
    (h : EntireAngularMode sol lam phi psi) (hlam : 1 < lam)
    (hphi0 : Tendsto (fun r => phi r / r) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hpsi0 : Tendsto (fun r => psi r / r) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hphiInf : Tendsto (fun r => r * phi r) atTop (𝓝 0))
    (hpsiInf : Tendsto (fun r => r * psi r) atTop (𝓝 0)) :
    ∀ r > 0, phi r = 0 ∧ psi r = 0 := by
  have he := entire_translation_ratio_ends sol hfin hphi0 hpsi0 hphiInf hpsiInf
  have hp := higher_angular_mode_nonpositive sol h hlam he.1 he.2.1 he.2.2.1 he.2.2.2
  have hn := higher_angular_mode_nonpositive sol h.neg hlam
    (by simpa only [neg_zero, neg_div, Pi.neg_apply] using he.1.neg)
    (by simpa only [neg_zero, neg_div, Pi.neg_apply] using he.2.1.neg)
    (by simpa only [neg_zero, neg_div, Pi.neg_apply] using he.2.2.1.neg)
    (by simpa only [neg_zero, neg_div, Pi.neg_apply] using he.2.2.2.neg)
  intro r hr
  exact ⟨le_antisymm (hp r hr).1 (neg_nonpos.mp (hn r hr).1),
    le_antisymm (hp r hr).2 (neg_nonpos.mp (hn r hr).2)⟩

end RadialPower.LinearInverse
