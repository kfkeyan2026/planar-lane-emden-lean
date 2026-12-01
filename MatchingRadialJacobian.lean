import MatchingBlockAlgebra
import RadialMassCoordinateComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching

def radialA (κ : ℝ) : ℝ := shootingMassA globalSolution (massRatioParameter globalSolution κ)
def radialB (κ : ℝ) : ℝ := shootingMassB globalSolution (massRatioParameter globalSolution κ)
def radialAP (κ : ℝ) : ℝ := deriv (shootingMassA globalSolution) (massRatioParameter globalSolution κ)
def radialBP (κ : ℝ) : ℝ := deriv (shootingMassB globalSolution) (massRatioParameter globalSolution κ)
def radialDet (κ : ℝ) : ℝ := matchingDet (radialA κ) (radialB κ) (radialAP κ) (radialBP κ)
def radialData (κ : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) := ((radialA κ,radialB κ),(radialAP κ,radialBP κ))

theorem radial_coefficients_signs {κ : ℝ} (hκ : 0<κ) :
    0<radialA κ ∧ 0<radialB κ ∧ radialAP κ<0 ∧ 0<radialBP κ ∧ 0<radialDet κ := by
  have hs := (massRatioParameter_spec globalSolution hκ).1
  have hm := shooting_masses_identity globalSolution hs
  have hd := (shooting_mass_derivatives globalSolution hs).2.2
  have ha : 0<radialA κ := by dsimp [radialA]; linarith [hm.1]
  have hb : 0<radialB κ := by dsimp [radialB]; linarith [hm.2.1]
  have hap : radialAP κ<0 := hd.1
  have hbp : 0<radialBP κ := hd.2
  refine ⟨ha,hb,hap,hbp,?_⟩
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg hb hap).trans (mul_pos ha hbp))

theorem radial_coefficients_smooth {κ : ℝ} (hκ : 0<κ) :
    ContDiffAt ℝ ∞ radialData κ ∧ ContDiffAt ℝ ∞ radialDet κ := by
  have hs := (massRatioParameter_spec globalSolution hκ).1
  have hm := shooting_masses_contDiffAt globalSolution hs
  have hg := massRatioParameter_contDiffAt globalSolution hκ
  have ha : ContDiffAt ℝ ∞ radialA κ := hm.1.comp κ hg
  have hb : ContDiffAt ℝ ∞ radialB κ := hm.2.comp κ hg
  have hap : ContDiffAt ℝ ∞ radialAP κ := (hm.1.derivWithin (by simp)).comp κ hg
  have hbp : ContDiffAt ℝ ∞ radialBP κ := (hm.2.derivWithin (by simp)).comp κ hg
  exact ⟨(ha.prodMk hb).prodMk (hap.prodMk hbp),(ha.mul hbp).sub (hb.mul hap)⟩

theorem radial_jacobian_uniform {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁) :
    ∃ d K : ℝ,0<d ∧ 0<K ∧ ∀ κ∈Icc k₀ k₁,
      d≤radialDet κ ∧ |radialA κ|≤K ∧ |radialB κ|≤K ∧
      |radialAP κ|≤K ∧ |radialBP κ|≤K := by
  have hne : (Icc k₀ k₁).Nonempty := ⟨k₀,le_rfl,hk⟩
  have hd : ContinuousOn radialDet (Icc k₀ k₁) :=
    fun κ hκ => (radial_coefficients_smooth (hk₀.trans_le hκ.1)).2.continuousAt.continuousWithinAt
  have hv : ContinuousOn radialData (Icc k₀ k₁) :=
    fun κ hκ => (radial_coefficients_smooth (hk₀.trans_le hκ.1)).1.continuousAt.continuousWithinAt
  obtain ⟨ξ,hξ,hmin⟩ := isCompact_Icc.exists_isMinOn hne hd
  obtain ⟨ζ,hζ,hmax⟩ := isCompact_Icc.exists_isMaxOn hne hv.norm
  refine ⟨radialDet ξ,‖radialData ζ‖+1,
    (radial_coefficients_signs (hk₀.trans_le hξ.1)).2.2.2.2,by positivity,?_⟩
  intro κ hκ
  have hn : ‖radialData κ‖≤‖radialData ζ‖+1 := (hmax hκ).trans (by linarith)
  have ha := (norm_fst_le (radialData κ).1).trans ((norm_fst_le (radialData κ)).trans hn)
  have hb := (norm_snd_le (radialData κ).1).trans ((norm_fst_le (radialData κ)).trans hn)
  have hap := (norm_fst_le (radialData κ).2).trans ((norm_snd_le (radialData κ)).trans hn)
  have hbp := (norm_snd_le (radialData κ).2).trans ((norm_snd_le (radialData κ)).trans hn)
  exact ⟨hmin hκ,ha,hb,hap,hbp⟩

theorem actual_radial_inverse_uniform {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁) :
    ∃ C : ℝ,0<C ∧ ∀ κ∈Icc k₀ k₁,∀ e₁ e₂ x y : ℝ,
      radialA κ*x+(radialAP κ/radialB κ)*y=e₁ →
      radialB κ*x+(radialBP κ/radialB κ)*y=e₂ →
      |x|+|y|≤C*(|e₁|+|e₂|) := by
  obtain ⟨d,K,hd,hK,hbound⟩ := radial_jacobian_uniform hk₀ hk
  refine ⟨(K+K*K)/d,by positivity,?_⟩
  intro κ hκ e₁ e₂ x y h₁ h₂
  obtain ⟨hdD,ha,hb,hap,hbp⟩ := hbound κ hκ
  have hs := radial_coefficients_signs (hk₀.trans_le hκ.1)
  exact (inverse_uniform_bound _ _ _ _ e₁ e₂ x y d K hs.2.1.ne'
    hs.2.2.2.2.ne' h₁ h₂ hd (hdD.trans (le_abs_self _)) hK.le ha hb hap hbp).2.2

end RadialPower.Matching
